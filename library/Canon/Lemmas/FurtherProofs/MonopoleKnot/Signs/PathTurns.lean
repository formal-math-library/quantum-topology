/-
Gauge transformations and the complex structure of the linearised monopole equations on paths.
-/
import Canon.Lemmas.MonopoleFloer.Signs.GreenLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Linear
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedValues

/-!
# Gauge transformations of paths

The linearised monopole equations over a cylinder are operators on paths of triples over its slice.
Gauge transformations of the slice and the complex structure of triples act on the values of such
paths.  They commute with the inverse of the Green operator up to constant terms.  The coherent
signs of the equations are kept by gauge transformations, and they are the complex ones between
complex linear limits.  So the same is true for the signs on paths.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.turnValues`: gauge transformations of the values.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isTurn_turnValues`: **gauge transformations** are turns.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isComplexFor_green`: **the complex structure.**
* `FurtherProofs.MonopoleKnot.SliceDatum.IsPathLine.eq_of_turned`: gauge transformations keep the
  signs.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsPathLine.isMultiple_complexSigns`: the signs between
  complex linear limits are the complex ones.
-/

open MeasureTheory UniformSpace
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)
open FurtherProofs.PropertyP (IsAlmostComplex)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Symmetries

variable {X F H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : F → SquarePaths H}
  {L : (H →L[ℝ] H) → X → F} {v : X → F} {R : PathOperator H} {β U c : H →L[ℝ] H} {a : X → X}
  {b : F → F}

/-- Symmetries of operators `L γ` with constant terms `γ`, on paths. -/
private theorem eq_onPaths {β₁ β₂ : H →L[ℝ] H} (hR : ∀ x, R (Φ (L β x)) = Φ (v x))
    (hL : ∀ γ x, Φ (L γ x) = greenOperator R (.const ℝ γ - .const ℝ β) (Φ (L β x)))
    (ha : ∀ x, v (a x) = b (v x)) (hb : ∀ f, Φ (b f) = U.compLpL 2 volume (Φ f))
    (hl : ∀ x, L β₂ (a x) = b (L β₁ x)) (hc : c + (β₂ - β) ∘L U = U ∘L (β₁ - β)) (x : X) :
    Φ (L β (a x)) = U.compLpL 2 volume (Φ (L β x)) + c.compLpL 2 volume (R (Φ (L β x))) := by
  have h1 (γ : H →L[ℝ] H) (x : X) :
      Φ (L γ x) = Φ (L β x) + (γ - β).compLpL 2 volume (Φ (v x)) := by
    rw [hL, ← hR, ← fibreMul_const]
    rfl
  have h2 := h1 β₂ (a x)
  rw [hl, hb, ha, hb, h1 β₁ x, map_add, compLpL_compLpL, compLpL_compLpL, ← hc,
    ContinuousLinearMap.add_compLpL] at h2
  rw [hR]
  exact (add_right_cancel ((add_assoc _ _ _).trans h2)).symm

variable (hR : ∀ x, R (Φ (L β x)) = Φ (v x)) (hΦ : ∀ f, ∃ x, Φ (L β x) = f)
  (ha : ∀ x, v (a x) = b (v x)) (hb : ∀ f, Φ (b f) = U.compLpL 2 volume (Φ f))
  (h : ∀ x, Φ (L β (a x)) =
    U.compLpL 2 volume (Φ (L β x)) + c.compLpL 2 volume (R (Φ (L β x))))

include hR hΦ ha hb h

/-- Symmetries commute with the inverse of `R` up to a term. -/
private theorem comm_onPaths (f : SquarePaths H) :
    U.compLpL 2 volume (R f) = R (U.compLpL 2 volume f + c.compLpL 2 volume (R f)) := by
  obtain ⟨x, rfl⟩ := hΦ f
  rw [← h, hR, hR, ha, hb]

/-- Symmetries are turns which do not depend on the time. -/
private theorem isTurn_onPaths {U' : H →L[ℝ] H} (h1 : U ∘L U' = .id ℝ H) (h2 : U' ∘L U = .id ℝ H)
    (hs : Function.Surjective a) : IsTurn R (.const ℝ U) (.const ℝ c) where
  comm f := by
    rw [fibreMul_const, fibreMul_const, fibreMul_const, comm_onPaths hR hΦ ha hb h]
  exists_inverse := by
    refine ⟨.const ℝ U', .const ℝ (-(U' ∘L c ∘L U')), fun _ => h1, fun _ => h2, fun _ => ?_,
      fun f => ?_⟩
    · change U ∘L (-(U' ∘L c ∘L U')) + c ∘L U' = 0
      rw [ContinuousLinearMap.comp_neg, ← ContinuousLinearMap.comp_assoc, h1,
        ContinuousLinearMap.id_comp, neg_add_cancel]
    · have h3 (f : SquarePaths H) : U'.compLpL 2 volume (U.compLpL 2 volume f) = f := by
        rw [compLpL_compLpL, h2]
        exact Lp.ext ((ContinuousLinearMap.id ℝ H).coeFn_compLpL f)
      obtain ⟨x, rfl⟩ := hΦ f
      obtain ⟨x, rfl⟩ := hs x
      rw [fibreMul_const, fibreMul_const, fibreMul_const, hR, ha, hb, ← hR, h3]
      refine congrArg R ?_
      rw [h, map_add, h3, neg_compLpL, ← compLpL_compLpL, ← compLpL_compLpL, h3,
        add_neg_cancel_right]

omit hR hΦ ha hb h

variable {J β₀ γ : H →L[ℝ] H}

private theorem turnUnknowns_const (R : PathOperator H) (U c : H →L[ℝ] H) (f : SquarePaths H) :
    turnUnknowns R (.const ℝ U) (.const ℝ c) f =
      U.compLpL 2 volume f + c.compLpL 2 volume (R f) := by
  rw [turnUnknowns_apply, fibreMul_const, fibreMul_const]

omit [InnerProductSpace ℝ H] in
private theorem sub_comp_add_sub_comp [NormedSpace ℝ H] (β γ U : H →L[ℝ] H) :
    (β - γ) ∘L U + (γ - β) ∘L U = U ∘L (β - β) := by
  rw [← ContinuousLinearMap.add_comp, sub_add_sub_cancel, sub_self, ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_zero]

/-- The term of the complex structure. -/
private theorem sub_comp_add_comp :
    (β - β₀) ∘L J - J ∘L (β - β₀) + (β₀ - β) ∘L J = J ∘L (β₀ - β) := by
  rw [← neg_sub β₀ β, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg]
  abel

/-- The complex structure as a symmetry. -/
private theorem isComplexFor_of_comm (hJ : J ∘L J = -.id ℝ H)
    (h : ∀ f, J.compLpL 2 volume (R f) = R (J.compLpL 2 volume f +
      ((β - β₀) ∘L J - J ∘L (β - β₀)).compLpL 2 volume (R f))) :
    IsComplexFor R J ((β - β₀) ∘L J - J ∘L (β - β₀)) where
  comp_self := hJ
  comp_comm := by
    have h1 (x : H) : J (J x) = -x := DFunLike.congr_fun hJ x
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [ContinuousLinearMap.comp_apply, sub_apply, neg_apply, h1, map_neg, map_sub]
    abel
  comm f := by rw [h, map_add, add_sub_cancel_left]

/-- Complex linear terms. -/
private theorem conjugateTerm_sub (hJ : J ∘L J = -.id ℝ H)
    (h : ∀ x, (γ - β₀) (J x) = J ((γ - β₀) x)) :
    conjugateTerm J ((β - β₀) ∘L J - J ∘L (β - β₀)) (γ - β) = γ - β := by
  have h1 (x : H) : J (J x) = -x := DFunLike.congr_fun hJ x
  refine ContinuousLinearMap.ext fun x => ?_
  have h2 := congrArg J (h x)
  simp only [conjugateTerm, ContinuousLinearMap.comp_apply, add_apply, sub_apply, neg_apply, h1,
    map_sub] at h2 ⊢
  linear_combination (norm := module) -h2

include hR ha in
/-- The complex structure of the unknowns. -/
private theorem onUnknowns_onPaths (hb : ∀ f, Φ (b f) = J.compLpL 2 volume (Φ f))
    (hc : IsComplexFor R J c) (hRi : Function.Injective R) (x : X) :
    onUnknowns R J c (Φ (L β x)) = Φ (L β (a x)) :=
  hRi (by rw [hc.apply_onUnknowns, hR, hR, ha, hb])

end Symmetries

/-- Operators whose limits are equal to their conjugates are almost complex linear. -/
private theorem isAlmostComplex_of_mem_greenHull {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {R : PathOperator H} {J C β₀ β₁ : H →L[ℝ] H} {σ : ℝ}
    {T : PathOperator H} (hJ : IsComplexFor R J C) (h : IsOperatorClass (greenHull σ R β₀ β₁))
    (h₀ : conjugateTerm J C β₀ = β₀) (h₁ : conjugateTerm J C β₁ = β₁)
    (hT : T ∈ greenHull σ R β₀ β₁) :
    IsAlmostComplex (onUnknowns R J C) (J.compLpL 2 volume) T := by
  have h1 := hJ.neg_comp_comp_mem_greenHull hT
  rw [h₀, h₁] at h1
  have h2 := FurtherProofs.PropertyP.comp_mem_approximable (J.compLpL 2 volume)
    (h.sub_mem hT h1)
  have h3 : J.compLpL 2 volume ∘L (-(J.compLpL 2 volume ∘L T ∘L onUnknowns R J C) - T) =
      T ∘L onUnknowns R J C - J.compLpL 2 volume ∘L T := by
    refine ContinuousLinearMap.ext fun f => ?_
    change J.compLpL 2 volume (-J.compLpL 2 volume (T (onUnknowns R J C f)) - T f) =
      T (onUnknowns R J C f) - J.compLpL 2 volume (T f)
    rw [map_sub, map_neg, hJ.apply_apply, neg_neg]
  rwa [h3] at h2

section Signs

variable {E F G K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup K]
  [NormedSpace ℝ K] {A : E ≃L[ℝ] G} {B : F ≃L[ℝ] K}

private theorem carried_apply_mk {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (S : E × U →L[ℝ] F × W) (x : E) (c : U) :
    carried A B S (A x, c) = (B (S (x, c)).1, (S (x, c)).2) :=
  congrArg (fun y => (B (S (y, c)).1, (S (y, c)).2)) (A.symm_apply_apply x)

variable {𝒟 𝒟₁ : Set (E →L[ℝ] F)} {𝒟' 𝒟₁' : Set (G →L[ℝ] K)} {σ σ₁ : BorderFunction E F}
  {τ τ₁ : BorderFunction G K}

variable (A B 𝒟 𝒟' σ τ) in
/-- The signs `τ` of operators of the class `𝒟'` are the signs `σ` of those of the class `𝒟`, which
isomorphisms carry over. -/
private structure AreSignsOf : Prop where
  isOperatorClass : IsOperatorClass 𝒟
  isOperatorClass' : IsOperatorClass 𝒟'
  orients : Orients 𝒟 σ
  orients' : Orients 𝒟' τ
  mem {T : E →L[ℝ] F} : T ∈ 𝒟 → B.toContinuousLinearMap ∘L T ∘L A.symm.toContinuousLinearMap ∈ 𝒟'
  apply_carried {p q : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} : corner S ∈ 𝒟 →
    S.IsInvertible → τ (carried A B S) = σ S

/-- These signs are determined. -/
private theorem AreSignsOf.isMultiple (h : AreSignsOf A B 𝒟 𝒟' σ τ) (hτ₁ : Orients 𝒟' τ₁)
    (h₁ : ∀ {p q : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}, corner S ∈ 𝒟 → S.IsInvertible →
      τ₁ (carried A B S) = σ S) : IsMultiple 1 𝒟' τ₁ τ := by
  obtain ⟨c, -, h2⟩ := hτ₁.exists_isMultiple h.orients' h.isOperatorClass'
  obtain ⟨p, q, S, hS, i⟩ := h.isOperatorClass.exists_isInvertible
  have h3 := h2 (carried A B S) (by rw [corner_carried]; exact h.mem hS) (isInvertible_carried i)
  rw [h.apply_carried hS i, h₁ hS i] at h3
  have h4 : c = 1 := by linear_combination -σ S * h3 + (1 - c) * h.orients.mul_self hS i
  exact h4 ▸ h2

variable [CompleteSpace G] [CompleteSpace K]

/-- Complex signs are carried to such signs. -/
private theorem AreSignsOf.isMultiple_complexSigns [CompleteSpace E] [CompleteSpace F]
    (h : AreSignsOf A B 𝒟 𝒟' σ τ) {J : E →L[ℝ] E} {J' : F →L[ℝ] F} {I : G →L[ℝ] G} {I' : K →L[ℝ] K}
    (hI : I ∘L I = -.id ℝ G) (hI' : I' ∘L I' = -.id ℝ K) (hA : ∀ x, I (A x) = A (J x))
    (hB : ∀ y, I' (B y) = B (J' y)) (hc : ∀ T ∈ 𝒟', IsAlmostComplex I I' T)
    (hσ : IsMultiple 1 𝒟 σ (complexSigns J J')) : IsMultiple 1 𝒟' (complexSigns I I') τ := by
  refine h.isMultiple (h.isOperatorClass'.orients_complexSigns hI hI' hc) fun {p q S} hS i => ?_
  have h1 := complexSigns_carried A.symm B.symm hI hI' (fun T hT => hc _ (h.mem hT)) S hS i
  have h2 : A.symm.toContinuousLinearMap ∘L I ∘L A.symm.symm.toContinuousLinearMap = J :=
    ContinuousLinearMap.ext fun x => (A.symm_apply_eq.2 (hA x) :)
  have h3 : B.symm.toContinuousLinearMap ∘L I' ∘L B.symm.symm.toContinuousLinearMap = J' :=
    ContinuousLinearMap.ext fun x => (B.symm_apply_eq.2 (hB x) :)
  rw [h2, h3, hσ S hS i, one_mul, one_mul] at h1
  exact h1.symm

/-- Signs which a symmetry keeps are carried to such signs. -/
private theorem AreSignsOf.eq_of_isKept (h : AreSignsOf A B 𝒟 𝒟' σ τ)
    (h₁ : AreSignsOf A B 𝒟₁ 𝒟₁' σ₁ τ₁) {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F} {u : G →L[ℝ] G}
    {w : K →L[ℝ] K} (hu : ∀ x, u (A x) = A (a x)) (hw : ∀ y, w (B y) = B (b y))
    (ha : ∀ T ∈ 𝒟, b.toContinuousLinearMap ∘L T ∘L a.symm.toContinuousLinearMap ∈ 𝒟₁)
    (hm : ∀ {T T' : G →L[ℝ] K}, T ∈ 𝒟' → w ∘L T = T' ∘L u → T' ∈ 𝒟₁')
    (hσ : IsMultiple 1 𝒟 σ (σ₁.carried a.symm b.symm)) {p q : ℕ}
    {S S' : G × (Fin p → ℝ) →L[ℝ] K × (Fin q → ℝ)} (hS : corner S ∈ 𝒟') (hi : S.IsInvertible)
    (hS' : w.prodMap (.id ℝ _) ∘L S = S' ∘L u.prodMap (.id ℝ _)) : τ₁ S' = τ S := by
  let V := A.symm.trans (a.trans A)
  let W := B.symm.trans (b.trans B)
  have hV (x : E) : V (A x) = A (a x) := by simp [V]
  have hW (y : F) : W (B y) = B (b y) := by simp [W]
  have hu' (x : G) : u x = V x := by
    obtain ⟨x, rfl⟩ := A.surjective x
    rw [hu, hV]
  have hw' (y : K) : w y = W y := by
    obtain ⟨y, rfl⟩ := B.surjective y
    rw [hw, hW]
  have h2 {T : G →L[ℝ] K} (hT : T ∈ 𝒟') :
      W.toContinuousLinearMap ∘L T ∘L V.symm.toContinuousLinearMap ∈ 𝒟₁' :=
    hm hT (ContinuousLinearMap.ext fun x => by simp [hu', hw'])
  have h3 := h₁.orients'.carried (a := V.symm) (b := W.symm) h₁.isOperatorClass'
  have h4 : IsMultiple 1 𝒟' (τ₁.carried V.symm W.symm) τ := h.isMultiple
    ⟨fun hS hS' => h3.mul_eq_sign (h2 hS) (h2 hS')⟩ fun {m n S} hS i => by
      have h5 : carried V W (carried A B S) = carried A B (carried a b S) := by
        refine ContinuousLinearMap.ext fun ⟨x, c⟩ => ?_
        obtain ⟨x, rfl⟩ := (a.trans A).surjective x
        rw [ContinuousLinearEquiv.trans_apply, carried_apply_mk, carried_apply_mk, ← hV,
          carried_apply_mk, carried_apply_mk, hW]
      refine (congrArg (fun S => τ₁ S) h5).trans ((h₁.apply_carried ?_
        (isInvertible_carried i)).trans ((hσ S hS i).trans (one_mul _)))
      rw [corner_carried]
      exact ha _ hS
  have h5 : carried V W S = S' := by
    refine ContinuousLinearMap.ext fun ⟨x, c⟩ => ?_
    obtain ⟨x, rfl⟩ := V.surjective x
    rw [carried_apply_mk, ← hu', ← hw']
    exact DFunLike.congr_fun hS' (x, c)
  rw [h4 S hS hi, one_mul, ← h5]
  rfl

end Signs

namespace SliceDatum

variable {D : SliceDatum} {β : D.ZeroTerm}

/-- The gauge transformation `g` acts on the values of paths. -/
def turnValues (g : D.turns) : D.ZeroTerm :=
  (completionCongr (D.turnSection g)).toContinuousLinearEquiv.toContinuousLinearMap

/-- The complex structure commutes with gauge transformations. -/
theorem term_comp_turnValues (g : D.turns) :
    D.isComplexField.term ∘L turnValues g = turnValues g ∘L D.isComplexField.term := by
  have h1 (v : SmoothSection D.pairs) : turnValues g v = (D.turnSection g v : Completion _) :=
    completionCongr_coe _ _
  refine ContinuousLinearMap.ext fun x => ?_
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih v =>
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1,
      D.isComplexField.term_coe, D.isComplexField.term_coe, h1]
    exact congrArg _ (DFunLike.congr_fun (commute_turnSection g) v).symm

/-- Gauge transformations carry the limits to each other. -/
theorem turnValues_comp (g : D.turns) (s : D.Limit) :
    turnValues g ∘L (s.term - β) =
      (β - turnTerm g β) ∘L turnValues g + (Limit.term (g • s) - β) ∘L turnValues g := by
  rw [← ContinuousLinearMap.add_comp, sub_add_sub_comm, add_comm, add_sub_add_right_eq_sub]
  exact ContinuousLinearMap.ext fun x =>
    ((Limit.carriesTerm_smul g s).sub_apply (carriesTerm_turnTerm g β) x).symm

/-- Gauge transformations of fields over the cylinder as paths. -/
private theorem paths_lpTurns (g : D.turns) (f : Lp PairSpace 2 D.metric.cylinder.volume) :
    D.paths (D.lpTurns g f) = (turnValues g).compLpL 2 volume (D.paths f) := by
  have h := sliceEquiv_compLpL (Ψ := D.metric.cylinderEnd 1 (by norm_num)) (F := D.pairs)
    (F' := D.spinc.pairs) (ρ := slicePair.toContinuousLinearEquiv)
    (σ := slicePair.toContinuousLinearEquiv) D.isParallel_slicePair
    (U := D.turnSection g) (Z := fun y => turnTriple (g.1 y)) (turnSection_apply g)
    (A := fun y => turnPair (g.1 y)) (fun y p => (turnTriple_slicePair (g.1 y) p).symm)
    (B := fun y => turnPair (g.1 y)) (fun y p => (turnTriple_slicePair (g.1 y) p).symm)
    (a := (D.jetTurns g).toContinuousLinearMap) (isJet_jetTurns g)
    (b := (D.lpTurns g).toContinuousLinearMap) (coeFn_lpTurns g) f
  exact (paths_apply (D.lpTurns g f)).trans (h.trans (congrArg _ (paths_apply f).symm))

/-- The complex structure of fields over the cylinder as paths. -/
private theorem paths_lpI (f : Lp PairSpace 2 D.metric.cylinder.volume) :
    D.paths (D.lpI f) = D.isComplexField.term.compLpL 2 volume (D.paths f) := by
  have h : D.pairs.sliceEquiv (D.isComplexField.lpI (D.pairLp f)) =
      D.isComplexField.term.compLpL 2 volume (D.pairs.sliceEquiv (D.pairLp f)) := by
    refine Lp.ext ?_
    filter_upwards [D.isComplexField.coeFn_sliceEquiv_lpI (D.pairLp f),
      D.isComplexField.term.coeFn_compLpL (p := 2) (D.pairs.sliceEquiv (D.pairLp f))] with t h1 h2
    exact h1.trans h2.symm
  exact (paths_apply (D.lpI f)).trans ((congrArg D.pairs.sliceEquiv (lpI_pairLp f).symm).trans
    (h.trans (congrArg _ (paths_apply f).symm)))

variable (hβ : (D.line (.const ℝ β)).IsInvertible)

include hβ

/-- Each path belongs to a field over the cylinder. -/
private theorem exists_paths_line_eq (f : SquarePaths (Completion (SmoothSection D.pairs))) :
    ∃ J, D.paths (D.line (.const ℝ β) J) = f := by
  obtain ⟨J, hJ⟩ := hβ.surjective (D.paths.symm f)
  exact ⟨J, hJ ▸ D.paths.apply_symm_apply f⟩

theorem injective_green : Function.Injective (D.green β) := fun f f' h => by
  obtain ⟨J, rfl⟩ := exists_paths_line_eq hβ f
  obtain ⟨J', rfl⟩ := exists_paths_line_eq hβ f'
  rw [green_paths hβ, green_paths hβ] at h
  rw [D.spinc.pairs.injective_jetValue (D.paths.injective h)]

theorem denseRange_green : DenseRange (D.green β) := by
  have h1 : DenseRange fun J => D.paths (D.spinc.pairs.jetValue J) :=
    D.paths.surjective.denseRange.comp D.spinc.pairs.denseRange_jetValue D.paths.continuous
  refine h1.mono ?_
  rintro _ ⟨J, rfl⟩
  exact ⟨_, green_paths hβ J⟩

/-- Gauge transformations of the unknowns. -/
private theorem paths_line_jetTurns (g : D.turns) (J : D.spinc.pairs.jets) :
    D.paths (D.line (.const ℝ β) (D.jetTurns g J)) =
      (turnValues g).compLpL 2 volume (D.paths (D.line (.const ℝ β) J)) +
        ((β - turnTerm g β) ∘L turnValues g).compLpL 2 volume
          (D.green β (D.paths (D.line (.const ℝ β) J))) := by
  have h := eq_onPaths (H := Completion (SmoothSection D.pairs)) (Φ := D.paths)
    (L := fun γ => D.line (.const ℝ γ)) (v := D.spinc.pairs.jetValue) (R := D.green β) (β := β)
    (β₁ := β) (β₂ := turnTerm g β) (U := turnValues g) (a := D.jetTurns g) (b := D.lpTurns g)
    (c := (β - turnTerm g β) ∘L turnValues g)
    (green_paths hβ) (fun γ J => (greenOperator_green hβ (.const ℝ γ) J).symm)
    (jetValue_jetTurns g) (fun f => paths_lpTurns g f)
    (fun J => line_jetTurns g (c := .const ℝ β) (c' := .const ℝ (turnTerm g β))
      (fun _ => carriesTerm_turnTerm g β) J) (sub_comp_add_sub_comp _ _ _) J
  exact h

/-- **Gauge transformations** are turns for the Green operators over the cylinder. -/
theorem isTurn_turnValues (g : D.turns) :
    IsTurn (H := Completion (SmoothSection D.pairs)) (D.green β) (.const ℝ (turnValues g))
      (.const ℝ ((β - turnTerm g β) ∘L turnValues g)) := by
  have h := isTurn_onPaths (H := Completion (SmoothSection D.pairs)) (Φ := D.paths)
    (L := fun γ => D.line (.const ℝ γ)) (v := D.spinc.pairs.jetValue) (R := D.green β) (β := β)
    (U := turnValues g) (a := D.jetTurns g) (b := D.lpTurns g)
    (c := (β - turnTerm g β) ∘L turnValues g) (green_paths hβ) (exists_paths_line_eq hβ)
    (jetValue_jetTurns g) (fun f => paths_lpTurns g f) (fun J => paths_line_jetTurns hβ g J)
    (U' := (completionCongr (D.turnSection g)).symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (ContinuousLinearMap.ext (completionCongr (D.turnSection g)).apply_symm_apply)
    (ContinuousLinearMap.ext (completionCongr (D.turnSection g)).symm_apply_apply)
    (D.jetTurns g).surjective
  exact h

/-- **The complex structure** for the Green operators over the cylinder. -/
theorem exists_isComplexFor_green :
    ∃ C, IsComplexFor (H := Completion (SmoothSection D.pairs)) (D.green β)
        D.isComplexField.term C ∧
      ∀ s : D.ComplexTerm, conjugateTerm D.isComplexField.term C (s.1 - β) = s.1 - β := by
  obtain ⟨β₀⟩ := (inferInstance : Nonempty D.ComplexTerm)
  have h1 (J : D.spinc.pairs.jets) := eq_onPaths (H := Completion (SmoothSection D.pairs))
    (Φ := D.paths) (L := fun γ => D.line (.const ℝ γ)) (v := D.spinc.pairs.jetValue)
    (R := D.green β) (β := β) (β₁ := β₀.1) (β₂ := β₀.1) (U := D.isComplexField.term) (a := D.jetsI)
    (b := D.lpI) (green_paths hβ) (fun γ J => (greenOperator_green hβ (.const ℝ γ) J).symm)
    jetValue_jetsI (fun f => paths_lpI f)
    (fun J => DFunLike.congr_fun (line_comp_jetsI β₀.2.1) J) sub_comp_add_comp J
  have h2 := comm_onPaths (H := Completion (SmoothSection D.pairs)) (Φ := D.paths)
    (L := fun γ => D.line (.const ℝ γ)) (v := D.spinc.pairs.jetValue) (R := D.green β) (β := β)
    (U := D.isComplexField.term) (a := D.jetsI) (b := D.lpI) (green_paths hβ)
    (exists_paths_line_eq hβ) jetValue_jetsI (fun f => paths_lpI f) h1
  exact ⟨_, isComplexFor_of_comm (H := Completion (SmoothSection D.pairs))
    D.isComplexField.term_comp_term h2, fun s => conjugateTerm_sub
      (H := Completion (SmoothSection D.pairs)) D.isComplexField.term_comp_term fun x =>
        CarriesTerm.sub_apply s.2.1 β₀.2.1 x⟩

variable {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  {τ : D.Limit → D.Limit → BorderFunction (SquarePaths (Completion (SmoothSection D.pairs)))
    (SquarePaths (Completion (SmoothSection D.pairs)))}

/-- The signs on paths are those of the equations. -/
private theorem IsPathLine.areSignsOf (h : IsPathLine β ρ τ) (hρ : D.IsLimitLine ρ)
    (s t : D.Limit) : AreSignsOf (jetPaths hβ) D.valuePaths
      (D.lines (-1) (by norm_num) s.term t.term)
      (greenHull (H := Completion (SmoothSection D.pairs)) (-1) (D.green β) (s.term - β)
        (t.term - β)) (ρ s t) (τ s t) where
  isOperatorClass := (isGlueing_limits 0 s s t).second
  isOperatorClass' := h.isGreenLine.isSignedLine.isOperatorClass s t
  orients := hρ.orients s t
  orients' := h.isGreenLine.isSignedLine.orients s t
  mem {T} hT := by
    refine subset_hull _ ?_
    rw [← carriedClass_lines hβ (by norm_num)]
    have h1 : D.valuePaths.symm.toContinuousLinearMap ∘L (D.valuePaths.toContinuousLinearMap ∘L
        T ∘L (jetPaths hβ).symm.toContinuousLinearMap) ∘L
          (jetPaths hβ).toContinuousLinearMap = T := by
      ext x
      simp
    exact (congrArg (· ∈ D.lines (-1) (by norm_num) s.term t.term) h1).mpr hT
  apply_carried {p q S} hS i := by
    refine (h.apply_eq hS i fun J c => ?_).2
    have h1 := carried_apply_mk (A := jetPaths hβ) (B := D.valuePaths) S J c
    rw [jetPaths_apply] at h1
    exact h1

private theorem turnUnknowns_jetPaths (g : D.turns) (J : D.spinc.pairs.jets) :
    turnUnknowns (H := Completion (SmoothSection D.pairs)) (D.green β) (.const ℝ (turnValues g))
      (.const ℝ ((β - turnTerm g β) ∘L turnValues g)) (jetPaths hβ J) =
        jetPaths hβ (D.jetTurns g J) := by
  rw [jetPaths_apply, jetPaths_apply]
  exact (turnUnknowns_const (H := Completion (SmoothSection D.pairs)) _ _ _ _).trans
    (paths_line_jetTurns hβ g J).symm

private theorem mem_greenHull_smul (g : D.turns) {s t : D.Limit}
    {T T' : PathOperator (Completion (SmoothSection D.pairs))}
    (hT : T ∈ greenHull (-1) (D.green β) (s.term - β) (t.term - β))
    (hT' : (turnValues g).compLpL 2 volume ∘L T =
      T' ∘L turnUnknowns (H := Completion (SmoothSection D.pairs)) (D.green β)
        (.const ℝ (turnValues g)) (.const ℝ ((β - turnTerm g β) ∘L turnValues g))) :
    T' ∈ greenHull (-1) (D.green β) (Limit.term (g • s) - β) (Limit.term (g • t) - β) :=
  IsTurn.comp_mem_greenHull (H := Completion (SmoothSection D.pairs)) (isTurn_turnValues hβ g)
    (turnValues_comp g s) (turnValues_comp g t) hT hT'

/-- **Gauge transformations keep the signs** on paths. -/
theorem IsPathLine.eq_of_turned (h : IsPathLine β ρ τ) (hρ : D.IsLimitLine ρ) (g : D.turns)
    {s t : D.Limit} {p q : ℕ}
    {S S' : SquarePaths (Completion (SmoothSection D.pairs)) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection D.pairs)) × (Fin q → ℝ)}
    (hS : corner S ∈ greenHull (-1) (D.green β) (s.term - β) (t.term - β)) (hSi : S.IsInvertible)
    (hSS' : ((turnValues g).compLpL 2 volume).prodMap (.id ℝ _) ∘L S =
      S' ∘L (turnUnknowns (H := Completion (SmoothSection D.pairs)) (D.green β)
        (.const ℝ (turnValues g)) (.const ℝ ((β - turnTerm g β) ∘L turnValues g))).prodMap
          (.id ℝ _)) :
    τ (g • s) (g • t) S' = τ s t S :=
  (h.areSignsOf hβ hρ s t).eq_of_isKept (h.areSignsOf hβ hρ (g • s) (g • t))
    (turnUnknowns_jetPaths hβ g) (fun f => (paths_lpTurns g f).symm)
    (fun _ hT => (isLineAction (-1) (by norm_num) Limit.carriesTerm_smul).mem g hT)
    (fun hT hT' => mem_greenHull_smul hβ g hT hT') (hρ.isKept g s t) hS hSi hSS'

/-- The complex structure of the unknowns. -/
private theorem onUnknowns_jetPaths {C : D.ZeroTerm} (hC : IsComplexFor
      (H := Completion (SmoothSection D.pairs)) (D.green β) D.isComplexField.term C)
    (J : D.spinc.pairs.jets) : onUnknowns (H := Completion (SmoothSection D.pairs)) (D.green β)
      D.isComplexField.term C (jetPaths hβ J) = jetPaths hβ (D.jetsI J) := by
  rw [jetPaths_apply, jetPaths_apply]
  exact onUnknowns_onPaths (H := Completion (SmoothSection D.pairs)) (Φ := D.paths)
    (L := fun γ => D.line (.const ℝ γ)) (v := D.spinc.pairs.jetValue) (a := D.jetsI) (b := D.lpI)
    (green_paths hβ) jetValue_jetsI (fun f => paths_lpI f) hC (injective_green hβ) J

private theorem IsPathLine.isAlmostComplex (h : IsPathLine β ρ τ) {C : D.ZeroTerm}
    (hC : IsComplexFor (H := Completion (SmoothSection D.pairs)) (D.green β)
      D.isComplexField.term C) (s t : D.ComplexTerm)
    {T : PathOperator (Completion (SmoothSection D.pairs))}
    (hT : T ∈ greenHull (-1) (D.green β) (s.1 - β) (t.1 - β)) :
    IsAlmostComplex (onUnknowns (H := Completion (SmoothSection D.pairs)) (D.green β)
      D.isComplexField.term C) (D.isComplexField.term.compLpL 2 volume) T := by
  obtain ⟨C₀, h₀, h1⟩ := exists_isComplexFor_green hβ
  have h2 : onUnknowns (H := Completion (SmoothSection D.pairs)) (D.green β)
      D.isComplexField.term C = onUnknowns (H := Completion (SmoothSection D.pairs)) (D.green β)
        D.isComplexField.term C₀ := by
    refine ContinuousLinearMap.ext fun f => ?_
    obtain ⟨J, rfl⟩ := (jetPaths hβ).surjective f
    rw [onUnknowns_jetPaths hβ hC, onUnknowns_jetPaths hβ h₀]
  rw [h2]
  exact isAlmostComplex_of_mem_greenHull (H := Completion (SmoothSection D.pairs)) h₀
    (h.isGreenLine.isSignedLine.isOperatorClass (.inr s) (.inr t)) (h1 s) (h1 t) hT

/-- **The signs between complex linear limits** are the complex ones. -/
theorem IsPathLine.isMultiple_complexSigns (h : IsPathLine β ρ τ) (hρ : D.IsLimitLine ρ)
    {C : D.ZeroTerm} (hC : IsComplexFor (H := Completion (SmoothSection D.pairs)) (D.green β)
      D.isComplexField.term C) (s t : D.ComplexTerm) :
    IsMultiple 1 (greenHull (H := Completion (SmoothSection D.pairs)) (-1) (D.green β) (s.1 - β)
        (t.1 - β)) (complexSigns (onUnknowns (H := Completion (SmoothSection D.pairs)) (D.green β)
          D.isComplexField.term C) (D.isComplexField.term.compLpL 2 volume))
            (τ (.inr s) (.inr t)) :=
  (h.areSignsOf hβ hρ (.inr s) (.inr t)).isMultiple_complexSigns
    (ContinuousLinearMap.ext hC.onUnknowns_onUnknowns) (ContinuousLinearMap.ext hC.apply_apply)
    (onUnknowns_jetPaths hβ hC) (fun f => (paths_lpI f).symm)
    (fun _ hT => h.isAlmostComplex hβ hC s t hT) (hρ.eq_given ⟨s, rfl⟩ ⟨t, rfl⟩)

end SliceDatum

end FurtherProofs.MonopoleKnot
