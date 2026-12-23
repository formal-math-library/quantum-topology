/-
Comparisons of complexes with the labelled states of relabelled diagrams.
-/
import Canon.Bridge.Proofs.KhRTwo.RelabelledStates
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CarriedStates
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.IntegralParts

/-!
# Comparisons with relabelled diagrams

A comparison of a complex of closed smoothings with the labelled states of a diagram gives one with
the labelled states of every relabelling of the diagram, with the same crossings and points.

## Main definitions

* `FoamCat.relabelComparison`: the comparison with the relabelled diagram.

## Main results

* `FoamCat.IsStateComparison.relabel`, `FoamCat.IsCrossingAt.relabel`,
  `FoamCat.IsPointUnder.relabel`.
-/

open CategoryTheory BarNatan
open Canon (LinkDiagram VirtualTangleDiagram)
open Canon.LinkHomology
open KhRTwo (exists_stateEquiv khovanovDifferential_comp_relabelChains relabelChains_apply)

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {K K' : TangleKom k 0} {D D' : LinkDiagram} {d : ℤ}
  {φ : ∀ i, EmptyChains K i →ₗ[k] Chains k D} (M : D.Relabelling D')

variable (k) in
/-- The labelled states of a relabelled diagram over the ring `k`. -/
abbrev relabelStates : Chains k D →ₗ[k] Chains k D' := extendStates k (relabelChains ℤ M)

/-- The comparison with a relabelled diagram. -/
def relabelComparison (φ : ∀ i, EmptyChains K i →ₗ[k] Chains k D) (i : ℤ) :
    EmptyChains K i →ₗ[k] Chains k D' :=
  relabelStates k M ∘ₗ φ i

variable (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
include hD hD'

/-- The labelled states correspond, with signs. -/
theorem exists_relabelStates : ∃ (τ : KhovanovGenerator D.toUnorientedDiagram ≃
    KhovanovGenerator D'.toUnorientedDiagram) (ε : KhovanovGenerator D.toUnorientedDiagram → ℤˣ),
    (∀ g, (τ g).homologicalDegree = g.homologicalDegree ∧
      (τ g).quantumDegree = g.quantumDegree ∧ ∀ x, M.crossing x ∈ (τ g).state ↔ x ∈ g.state) ∧
      ∀ (v : Chains k D) g, relabelStates k M v (τ g) = (ε g : ℤ) • v g := by
  obtain ⟨τ, hτ⟩ := exists_stateEquiv M hD hD'
  refine ⟨τ, fun g => (-1) ^ inversionsOn M.crossing g.state, fun g => ⟨(hτ g).2.1, (hτ g).2.2.1,
    fun x => by rw [(hτ g).1, M.crossing.injective.mem_finset_image]⟩, fun v g => ?_⟩
  have e : LinearMap.proj (τ g) ∘ₗ relabelStates k M =
      ((((-1) ^ inversionsOn M.crossing g.state : ℤˣ) : ℤ) •
        LinearMap.proj g : Chains k D →ₗ[k] k) := hom_ext_castStates fun v => by
    rw [LinearMap.comp_apply, extendStates_castStates]
    simp only [LinearMap.proj_apply, castStates_apply, LinearMap.smul_apply]
    rw [relabelChains_apply M (hτ g).1 (hτ g).2.2.2]
    simp
  exact LinearMap.congr_fun e v

/-- Relabelled states have the relabelled differentials. -/
theorem khovanovDifferential_comp_relabelStates : khovanovDifferential k D' ∘ₗ relabelStates k M =
    relabelStates k M ∘ₗ khovanovDifferential k D := hom_ext_castStates fun v => by
  simp only [LinearMap.comp_apply, extendStates_castStates, khovanovDifferential_castStates]
  exact congrArg _ (LinearMap.congr_fun (khovanovDifferential_comp_relabelChains M hD hD') v)

/-- Dots are carried to the relabelled points. -/
theorem pointDot_comp_relabelStates (q : MarkedPoint D.toUnorientedDiagram) :
    pointDot k D' (M.point q) ∘ₗ relabelStates k M = relabelStates k M ∘ₗ pointDot k D q :=
  hom_ext_castStates fun v => by
    simp only [LinearMap.comp_apply, extendStates_castStates, pointDot_castStates]
    exact congrArg _ (LinearMap.congr_fun (relabelChains_comp_pointDot M hD hD' q) v).symm

/-- **Comparisons with relabelled diagrams.** -/
theorem IsStateComparison.relabel (h : IsStateComparison K D d φ) :
    IsStateComparison K D' d (relabelComparison M φ) := by
  obtain ⟨τ, ε, hτ, hv⟩ := exists_relabelStates (k := k) M hD hD'
  have hv' : ∀ (v : Chains k D) g, relabelStates k M v (τ g) = 0 ↔ v g = 0 := fun v g => by
    rw [hv]
    rcases Int.units_eq_one_or (ε g) with h | h <;> simp [h]
  refine ⟨fun i => ?_, fun i => ?_, fun i v => ?_, fun i j v hj g' hg' => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun v h0 => h.injective i ?_
    refine (funext fun g => ?_ : φ i v = 0).trans (map_zero _).symm
    exact (hv' _ g).1 (congrFun h0 (τ g))
  · refine le_antisymm ?_ fun z hz => ?_
    · rintro _ ⟨v, rfl⟩ g' hg'
      obtain ⟨g, rfl⟩ := τ.surjective g'
      exact (hv' _ g).2 ((h.range_eq i ▸ LinearMap.mem_range_self (φ i) v :
        φ i v ∈ heightChains k D i) g fun e => hg' ((hτ g).1.trans e))
    · let u : Chains k D := fun g => (ε g : ℤ) • z (τ g)
      obtain ⟨v, hv₀⟩ : u ∈ LinearMap.range (φ i) := h.range_eq i ▸ fun g hg => by
        show (ε g : ℤ) • z (τ g) = 0
        rw [hz (τ g) fun e => hg ((hτ g).1.symm.trans e), smul_zero]
      refine ⟨v, funext fun g' => ?_⟩
      obtain ⟨g, rfl⟩ := τ.surjective g'
      show relabelStates k M (φ i v) (τ g) = z (τ g)
      rw [hv₀, hv]
      show (ε g : ℤ) • (ε g : ℤ) • z (τ g) = z (τ g)
      rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  · refine (LinearMap.congr_fun (khovanovDifferential_comp_relabelStates M hD hD') (φ i v)).trans ?_
    rw [LinearMap.comp_apply, h.comm]
    rfl
  · obtain ⟨g, rfl⟩ := τ.surjective g'
    rw [(hτ g).2.1]
    exact h.quantumDegree i j v hj g fun h0 => hg' ((hv' _ g).2 h0)

/-- The crossings of a comparison with a relabelled diagram. -/
theorem IsCrossingAt.relabel {t : SpotState K} {c : Fin D.numCrossings} (h : IsCrossingAt φ t c) :
    IsCrossingAt (relabelComparison M φ) t (M.crossing c) := fun i x v g' hg' => by
  obtain ⟨τ, ε, hτ, hv⟩ := exists_relabelStates (k := k) M hD hD'
  obtain ⟨g, rfl⟩ := τ.surjective g'
  rw [(hτ g).2.2]
  refine h i x v g fun h0 => hg' ((hv _ g).trans ?_)
  convert smul_zero _

/-- The points of a comparison with a relabelled diagram. -/
theorem IsPointUnder.relabel {A : SpotDot K} {q : MarkedPoint D.toUnorientedDiagram}
    (h : IsPointUnder φ A q) : IsPointUnder (relabelComparison M φ) A (M.point q) := fun i v => by
  show relabelStates k M (φ i (spotMap A i v)) = _
  rw [h i v]
  exact (LinearMap.congr_fun (pointDot_comp_relabelStates M hD hD' q) (φ i v)).symm

omit hD hD' in
/-- The map of labelled states out of a relabelled diagram. -/
theorem carryStates_comp_relabelStates (h : IsStateComparison K D d φ)
    (h' : IsStateComparison K D' d (relabelComparison M φ)) {D'' : LinkDiagram}
    (φ'' : ∀ i, EmptyChains K' i →ₗ[k] Chains k D'') (F : K.1 ⟶ K'.1) :
    carryStates h' φ'' F.f ∘ₗ relabelStates k M = carryStates h φ'' F.f :=
  h.hom_ext fun i v => by
    rw [carryStates_apply]
    exact carryStates_apply h' F.f i v

end FoamCat

end
