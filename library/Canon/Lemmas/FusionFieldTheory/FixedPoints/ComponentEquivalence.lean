/-
Homotopy fixed points along equivariant maps that are weak equivalences onto some components.
-/
import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion
import Canon.Lemmas.FusionFieldTheory.FixedPoints.HomotopyFibres
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Shift
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# Fixed points along weak equivalences onto components

An equivariant map that is a weak equivalence onto a union of components of its target reflects
homotopy fixed points in these components.

* `FusionFieldTheory.exists_componentEquivalence`: recognition after composition with a weak
  equivalence of the target.
* `FusionFieldTheory.liftsFrom_one_of_componentEquivalence`: the associated fibration lifts
  against the boundaries of every positive dimension.
* `FusionFieldTheory.exists_fixedPoint_of_componentEquivalence`: fixed points lift.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HomotopicalAlgebra CobordismLow.DualLink

open scoped SSet.modelCategoryQuillen

namespace FusionFieldTheory

variable {G Y R : SSet.{u}}

/-- A map that becomes a weak equivalence onto a union of components after a weak equivalence of
its target is one onto a union of components itself. -/
theorem exists_componentEquivalence {R' K' : SSet.{u}} [SSet.KanComplex Y] [SSet.KanComplex R]
    [SSet.KanComplex R'] (r : Y ⟶ R) {φ : R ⟶ R'} (hφ : IsWeakEquivalence φ) {j : K' ⟶ R'}
    (hj : IsComponentInclusion j) {ψ : Y ⟶ K'} (hψ : IsWeakEquivalence ψ)
    (h : ψ ≫ j = r ≫ φ) :
    ∃ (K : SSet.{u}) (i : K ⟶ R) (f : Y ⟶ K),
      IsComponentInclusion i ∧ IsWeakEquivalence f ∧ f ≫ i = r := by
  let S : Set (R _⦋0⦌) := {x | φ.app _ x ∈ Set.range (j.app (op ⦋0⦌))}
  have hS : ∀ x y, SSet.π₀.mk x = SSet.π₀.mk y → x ∈ S → y ∈ S := fun x y e hx => by
    refine (hj.mem_range_of_π₀_eq ?_).1 hx
    rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, e]
  have hi := isComponentInclusion_fullSubcomplex S hS
  have hmem : ∀ x : R _⦋0⦌, x ∈ S ↔
      x ∈ Set.range ((InfinityCat.fullSubcomplex R S).ι.app (op ⦋0⦌)) := fun x =>
    ⟨fun hx => ⟨⟨x, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hx⟩, rfl⟩,
      fun ⟨a, ha⟩ => ha ▸ (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 a.2⟩
  obtain ⟨f, hf⟩ := hi.exists_lift r fun y => (hmem _).1
    ⟨ψ.app _ y, congrArg (fun k : Y ⟶ R' => k.app (op ⦋0⦌) y) h⟩
  obtain ⟨φ', hφ'⟩ := hj.exists_lift ((InfinityCat.fullSubcomplex R S).ι ≫ φ)
    fun a => (hmem ((InfinityCat.fullSubcomplex R S).ι.app _ a)).2 ⟨a, rfl⟩
  have hw := hi.isWeakEquivalence hj hφ' (fun x hx => (hmem x).1 hx) hφ
  have := hj.mono
  refine ⟨_, _, f, hi, IsWeakEquivalence.of_comp_right hw ?_, hf⟩
  rwa [show f ≫ φ' = ψ from (cancel_mono j).1 (by
    rw [Category.assoc, hφ', ← Category.assoc, hf, h])]

/-- For a weak equivalence onto a union of components, the associated fibration lifts against the
boundaries of positive dimension: such a boundary determines the component. -/
theorem liftsFrom_one_of_componentEquivalence [SSet.KanComplex Y] [SSet.KanComplex R] {K : SSet.{u}}
    {i : K ⟶ R} (hi : IsComponentInclusion i) {f : Y ⟶ K} (hf : IsWeakEquivalence f) :
    LiftsFrom (hoPullback.snd (f ≫ i) (𝟙 R)) 1 := by
  intro m hm
  refine ⟨fun {a σ} sq => ?_⟩
  have := hi.kanComplex
  have hv : ∀ t : (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).toSSet _⦋0⦌,
      (a ≫ hoPullback.snd (f ≫ i) (𝟙 R)).app (op ⦋0⦌) t ∈ Set.range (i.app (op ⦋0⦌)) := by
    intro t
    let s : Δ[0] ⟶ hoPullback (f ≫ i) (𝟙 R) := SSet.const t ≫ a
    have hs : ∀ {W : SSet.{u}} (k : hoPullback (f ≫ i) (𝟙 R) ⟶ W),
        s ≫ k = SSet.const (k.app (op ⦋0⦌) (a.app _ t)) := fun k => by
      rw [show s ≫ k = SSet.const t ≫ a ≫ k from Category.assoc _ _ _, SSet.const_comp]; rfl
    obtain ⟨ed⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).1
      ⟨s ≫ hoPullback.path (f ≫ i) (𝟙 R),
        by rw [Category.assoc, ← hoPullback.condition₀]; exact hs _,
        by rw [Category.assoc, ← hoPullback.condition₁]; exact hs _⟩
    exact (hi.mem_range_of_π₀_eq (SSet.π₀.sound ed)).1
      ⟨f.app _ ((hoPullback.fst (f ≫ i) (𝟙 R)).app _ (a.app _ t)), rfl⟩
  obtain ⟨σ', hσ'⟩ := hi.exists_lift σ fun v => by
    have hmem : v ∈ (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      simp [SSet.boundary_obj_eq_univ 0 m (by omega)]
    rw [show σ.app _ v = (a ≫ hoPullback.snd (f ≫ i) (𝟙 R)).app (op ⦋0⦌) ⟨v, hmem⟩ from
      (congrArg (fun k => k.app (op ⦋0⦌) ⟨v, hmem⟩) sq.w).symm]
    exact hv _
  have ef : f ≫ i = 𝟙 Y ≫ f ≫ i := (Category.id_comp _).symm
  have eg : 𝟙 K ≫ i = i ≫ 𝟙 R := by simp
  obtain ⟨a', ha'⟩ := (IsComponentInclusion.of_isIso (𝟙 Y)).exists_lift_hoPullback hi hi ef eg a
    (fun t => ⟨_, rfl⟩) hv
  have := fibration_hoPullback_snd f (𝟙 K)
  have := kanComplex_hoPullback f (𝟙 K)
  have := hi.mono
  have hlift := hasLiftingProperty_of_fibration_of_isWeakEquivalence
    (isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence hf (𝟙 K))
    (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι
  have sq' : CommSq a' (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι (hoPullback.snd f (𝟙 K)) σ' := by
    refine ⟨(cancel_mono i).1 ?_⟩
    rw [Category.assoc, Category.assoc, hσ', ← sq.w, ← ha', Category.assoc, hoPullback.map_snd]
  exact CommSq.HasLift.mk'
    { l := sq'.lift ≫ hoPullback.map (𝟙 Y) i i ef eg
      fac_left := by rw [sq'.fac_left_assoc, ha']
      fac_right := by rw [Category.assoc, hoPullback.map_snd, sq'.fac_right_assoc, hσ'] }

variable [GrpObj G] [ModObj G Y] [ModObj G R]

/-- **Fixed points lift along an equivariant weak equivalence onto components**: a homotopy fixed
point of the target in the component of `r y` gives one of the source in that of `y`. -/
theorem exists_fixedPoint_of_componentEquivalence [SSet.KanComplex Y] [SSet.KanComplex R]
    (r : Y ⟶ R) [IsModHom G r] {K : SSet.{u}} {i : K ⟶ R} (hi : IsComponentInclusion i)
    {f : Y ⟶ K} (hf : IsWeakEquivalence f) (h : f ≫ i = r)
    (hG : ∀ g : G _⦋0⦌, ∃ e : G _⦋1⦌, G.δ 1 e = oneApp G _ ∧ G.δ 0 e = g)
    (y : Y _⦋0⦌) (s : (homotopyFixedPoints G R) _⦋0⦌)
    (hs : SSet.π₀.mk ((homotopyFixedPoints.forget G R).app (op ⦋0⦌) s) =
      SSet.π₀.mk (r.app _ y)) :
    ∃ t : (homotopyFixedPoints G Y) _⦋0⦌,
      SSet.π₀.mk ((homotopyFixedPoints.forget G Y).app (op ⦋0⦌) t) = SSet.π₀.mk y := by
  subst h
  exact exists_fixedPoint_lift_of_π₀ (f ≫ i) hG
    (fun n hn => liftsFrom_one_of_componentEquivalence hi hf n (by omega)) y s hs

end FusionFieldTheory
