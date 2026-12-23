/-
Automorphisms keep the signs of the framings of critical connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedPaths
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.CarriedBorders
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlowFramings
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.KeptEndSigns

/-!
# Automorphisms keep the signs of framings

An automorphism of the bundle of a slice which keeps the signs of all limits acts on the slow paths
of pairs.  It carries a framing of a critical connection to a framing of its image, and both have
the same sign.

## Main result

* `FurtherProofs.Orbifold.SlowOperators.HasSign.transport`: **automorphisms keep the signs of
  framings.**
-/

open Filter MeasureTheory Set UniformSpace
open FurtherProofs.InstantonKnot (BorderFunction CarriesTerm ImaginaryForm IsMultiple IsSlowSpace
  fasterPart fasterPaths forall_conj hasRates_mul)
open SingularInstanton (Border)
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open SliceDatum

variable {N : SliceDatum (𝓡 3)}

section Action

variable {u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (hu : N.bundle.IsTurn N.bundle u c)
  {a : N.bundle.cylinder.imaginaryForms.jets ≃L[ℝ] N.bundle.cylinder.imaginaryForms.jets}
  {b : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume ≃L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume} (hab : N.IsCylinderAction u a b)
include hab

/-- The action on pairs of class `L²_1` is that on square integrable ones. -/
private theorem jetValue_conj (K : N.bundle.imaginaryPairs.cylinder.jets) :
    N.bundle.imaginaryPairs.cylinder.jetValue
      (N.bundle.toPairJets.symm.trans (a.trans N.bundle.toPairJets) K) =
        (toPairs N.frame).symm.trans (b.trans (toPairs N.frame))
          (N.bundle.imaginaryPairs.cylinder.jetValue K) := by
  have h1 : N.bundle.imaginaryPairs.cylinder.jetValue K =
      toPairs N.frame (N.bundle.cylinder.imaginaryForms.jetValue (N.bundle.toPairJets.symm K)) :=
    (congrArg _ (N.bundle.toPairJets.apply_symm_apply K).symm).trans
      (QuaternionBundle.jetValue_toPairJets _)
  refine (QuaternionBundle.jetValue_toPairJets _).trans (congrArg (toPairs N.frame) ?_)
  refine (hab.jetValue_apply _).trans (congrArg b ?_)
  exact (congrArg (toPairs N.frame).symm h1).trans ((toPairs N.frame).symm_apply_apply _) |>.symm

end Action

/-- The operators which orient critical connections are carried along. -/
private theorem carriesTerm_switch {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : Module.End ℝ S} {U : S ≃ₗᵢ[ℝ] S} {b b' c c' : Completion S →L[ℝ] Completion S}
    (h : CarriesTerm T U b b') (h' : CarriesTerm T U c c') (s : ℝ) :
    CarriesTerm T U ((1 - s) • b + s • c) ((1 - s) • b' + s • c') := fun u => by
  have h1 (x y z : Completion S) :
      (1 - s) • x + s • y + z = (1 - s) • (x + z) + s • (y + z) := by module
  refine (h1 (b' (U u)) (c' (U u)) (T (U u))).trans ?_
  rw [h u, h' u, ← map_smul, ← map_smul, ← map_add]
  exact congrArg _ (h1 (b u) (c u) (T u)).symm

/-- The operator which orients a critical connection, with a weight. -/
private theorem line_switch_mem {v : N.UnitForm} (A : {B // N.term.IsCritical B}) (δ : ℝ) :
    N.line (v.switch (N.term.limitTerm A.2.1) - .const ℝ (δ • .id ℝ _)) ∈
      endLines v δ (.inl A) (.inr A) := by
  refine Eq.mp (congrArg (· ∈ endLines v δ (.inl A) (.inr A)) ?_) (pairLine_switch_mem (A := A) δ)
  exact ContinuousLinearMap.ext fun K => (toPairs N.frame).symm_apply_eq.2
    (toPairs_line_eq _ K).symm

namespace SlowOperators

variable {v : N.UnitForm} {hv : v.IsSmooth} {X : Type*} [AddCommGroup X] [Module ℝ X]
  {𝒮 : SlowOperators hv X}

section Weight

variable {u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (hu : N.bundle.IsTurn N.bundle u c)
  {a : N.bundle.cylinder.imaginaryForms.jets ≃L[ℝ] N.bundle.cylinder.imaginaryForms.jets}
  {a' : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume ≃L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume} (hab : N.IsCylinderAction u a a')
  {Φ : SmoothSection N.bundle.imaginaryPairs ≃ₗᵢ[ℝ] SmoothSection N.bundle.imaginaryPairs}
  (hΦ : ∀ v y, (Φ v y).1.fst = (u y).symm (v y).1.fst ∧
    ∀ i, (Φ v y).1.snd i = (u y).symm ((v y).1.snd i))
include hu hab hΦ

/-- The automorphism acts on the faster paths. -/
private theorem isCarried_fasterSpaces {τ τ' : X → X}
    (hτ : ∀ x : 𝒮.space, ∃ y : 𝒮.space, y = τ x ∧ ∀ t, 𝒮.path y t = Φ (𝒮.path x t))
    (hτ' : ∀ y : 𝒮.space, ∃ x : 𝒮.space, x = τ' y ∧ ∀ t, 𝒮.path y t = Φ (𝒮.path x t)) {δ : ℝ}
    (hδ : 0 < δ) : (𝒮.fasterSpaces hδ).IsCarried (𝒮.fasterSpaces hδ) τ τ'
      (N.bundle.toPairJets.symm.trans (a.trans N.bundle.toPairJets))
      ((toPairs N.frame).symm.trans (a'.trans (toPairs N.frame))) := by
  have hs := 𝒮.isSlowSpace N.solvableOperator
  refine (IsSlowSpace.isSquareSpace (hs.faster hδ.le) hδ (hasRates_mul δ)).isCarried
    (hasRates_mul δ).contDiff (jetValue_conj hab) (forall_conj (hab.sliceEquiv_apply hu hΦ))
    (hs.exists_fasterPart (A := Φ.toLinearEquiv.toLinearMap) hτ) fun y => ?_
  exact (hs.exists_fasterPart (A := Φ.symm.toLinearEquiv.toLinearMap) (fun y =>
    (hτ' y).imp fun x hx => ⟨hx.1, fun t => (Φ.symm_apply_eq.2 (hx.2 t)).symm⟩) y).imp
      fun x hx => ⟨hx.1, fun t => Φ.symm_apply_eq.1 (hx.2 t).symm⟩

end Weight

/-- **Automorphisms keep the signs of framings.** -/
theorem HasSign.transport {D : N.NormalSigns} (hDv : D.unitForm = v) {ε₀ : ℝ}
    {ς : ℝ → N.EndLabel → N.EndLabel → BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)} (hς : AreContinuedSigns D.signs ε₀ ς)
    (hN : N.term.IsRegular) {u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {c : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {hu : N.bundle.IsTurn N.bundle u c}
    (hk : hu.Keeps N.term.toFun) (hD : D.IsKeptBy u) {B B' : {B // N.term.IsCritical B}}
    (hB : hu.carry B.1 = B'.1) {τ τ' : X → X}
    (hτ : ∀ x : 𝒮.space, ∃ y : 𝒮.space, y = τ x ∧ ∀ t z,
      (𝒮.path y t z).1.fst = (u z).symm (𝒮.path x t z).1.fst ∧
        ∀ i, (𝒮.path y t z).1.snd i = (u z).symm ((𝒮.path x t z).1.snd i))
    (hτ' : ∀ y : 𝒮.space, ∃ x : 𝒮.space, x = τ' y ∧ ∀ t z,
      (𝒮.path y t z).1.fst = (u z).symm (𝒮.path x t z).1.fst ∧
        ∀ i, (𝒮.path y t z).1.snd i = (u z).symm ((𝒮.path x t z).1.snd i))
    {l : Ultrafilter ℝ} (hl : (l : Filter ℝ) ≤ 𝓝[>] 0) {b : Border X X} {s : ℤ}
    (hb : 𝒮.HasSign l (v.switch (N.term.limitTerm B.2.1)) (fun ε => ς ε (.inl B) (.inr B)) b s) :
    𝒮.HasSign l (v.switch (N.term.limitTerm B'.2.1)) (fun ε => ς ε (.inl B') (.inr B'))
      (b.transport τ τ') s := by
  subst hDv
  obtain ⟨Φ, hΦ, hΦ'⟩ := hu.exists_carriesTerm hk
  obtain ⟨a, a', hab⟩ := exists_isCylinderAction hu
  have h1 {x y : 𝒮.space} (h : ∀ t z, (𝒮.path y t z).1.fst = (u z).symm (𝒮.path x t z).1.fst ∧
      ∀ i, (𝒮.path y t z).1.snd i = (u z).symm ((𝒮.path x t z).1.snd i)) (t : ℝ) :
      𝒮.path y t = Φ (𝒮.path x t) := by
    refine DFunLike.ext _ _ fun z => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
    · exact (h t z).1.trans (hΦ _ z).1.symm
    · exact PiLp.ext fun i => ((h t z).2 i).trans ((hΦ _ z).2 i).symm
  have h2 : CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator Φ
      (N.term.limitTerm B.2.1) (N.term.limitTerm B'.2.1) := by
    have h3 := hΦ' B.2.1
    simpa only [hB] using h3
  have h3 := hab.carriesTerm_complexPart hu hΦ D.unitForm h2
  exact (hb.and (hl (Ioc_mem_nhdsGT hς.pos))).mono fun δ h => ⟨h.1.1, h.1.2.carried_conj
    (isCarried_fasterSpaces hu hab hΦ (fun x => (hτ x).imp fun y hy => ⟨hy.1, h1 hy.2⟩)
      (fun y => (hτ' y).imp fun x hx => ⟨hx.1, h1 hx.2⟩) h.1.1)
    (fun K => (toPairs_line_eq _ K).symm) (fun K => (toPairs_line_eq _ K).symm)
    (hab.line_apply hu hΦ fun t => (carriesTerm_switch h2 h3 _).sub_smul_id δ)
    (line_switch_mem B δ) (hς.isMultiple_carried h.2 hN hk hD hab hB)⟩

end SlowOperators

end FurtherProofs.Orbifold
