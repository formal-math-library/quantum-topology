import Canon.Lemmas.InfinityCat.PullbackCoproductClasses
import Canon.Lemmas.LanglandsTheory.BaseColourChains

/-!
# Over base colours the sheaves on the local Hecke spaces are the crystals on tuples

Over base outputs a point of the local Hecke spaces is its tuple.  So over a chain of tuples of
base colours the sheaves on the local Hecke spaces are the sheaves on tuples, each in one way.

## Main results

* `LanglandsTheory.existsUnique_toTuples_app`: points over base outputs are tuples.
* `LanglandsTheory.existsUnique_automorphicPullback_eq`: sheaves over base colours come from exactly
  one sheaf on tuples.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.FactorisationOperation

noncomputable section

namespace LanglandsTheory

/-- A map of fibre products lifts a simplex in exactly one way if the maps of the factors do. -/
theorem existsUnique_pullback_app {A A' B B' C : SSet.{u}} {f : A ⟶ C} {f' : A' ⟶ C} {h : B ⟶ C}
    {h' : B' ⟶ C} {g₁ : A' ⟶ A} {g₂ : B' ⟶ B} (hg₁ : g₁ ≫ f = f') (hg₂ : g₂ ≫ h = h')
    {φ : pullback f' h' ⟶ pullback f h} (h₁ : φ ≫ pullback.fst f h = pullback.fst f' h' ≫ g₁)
    (h₂ : φ ≫ pullback.snd f h = pullback.snd f' h' ≫ g₂) {n : ℕ} (w : (pullback f h : SSet) _⦋n⦌)
    (hw₁ : ∃! x, g₁.app _ x = (pullback.fst f h).app _ w)
    (hw₂ : ∃! y, g₂.app _ y = (pullback.snd f h).app _ w) : ∃! w', φ.app _ w' = w := by
  have e₁ : ∀ w' : (pullback f' h' : SSet) _⦋n⦌,
      (pullback.fst f h).app _ (φ.app _ w') = g₁.app _ ((pullback.fst f' h').app _ w') :=
    fun w' => ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) w'
  have e₂ : ∀ w' : (pullback f' h' : SSet) _⦋n⦌,
      (pullback.snd f h).app _ (φ.app _ w') = g₂.app _ ((pullback.snd f' h').app _ w') :=
    fun w' => ConcreteCategory.congr_hom (NatTrans.congr_app h₂ _) w'
  obtain ⟨x, hx, hu₁⟩ := hw₁
  obtain ⟨y, hy, hu₂⟩ := hw₂
  have hc : f'.app _ x = h'.app _ y := by
    rw [← hg₁, ← hg₂, NatTrans.comp_app_apply, NatTrans.comp_app_apply, hx, hy]
    exact congrArg (fun ψ : pullback f h ⟶ C => ψ.app _ w) pullback.condition
  obtain ⟨w', rfl, rfl⟩ := exists_pullback_app _ _ hc
  refine ⟨w', pullback_app_ext ((e₁ _).trans hx) ((e₂ _).trans hy), fun w'' h => ?_⟩
  exact pullback_app_ext (hu₁ _ ((e₁ _).symm.trans (by rw [h])))
    (hu₂ _ ((e₂ _).symm.trans (by rw [h])))

section

variable {O : Type u} [Category.{0} O] {π : O ⥤ FinPtd.{u}} {n : ℕ} {B E W W' : SSet.{u}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B}
  (p : E ⟶ B ⊗ NFin.{u}) {g : W' ⟶ W} (hω : g ≫ ω = ω') (hβ : g ≫ β = β')

/-- A map of spaces that is bijective over the operations of a chain gives the same points over
its parts. -/
theorem isIso_partPoints_map {Q : Operation π → Prop}
    (hg : ∀ (m : ℕ) (w : W _⦋m⦌), (∀ i, Q ((ω.app _ w : ComposableArrows _ m).obj i)) →
      ∃! w', g.app _ w' = w)
    {σ : ComposableArrows O n} (hσ : ∀ x, Q ((SubOperation.toOperation σ).obj x)) :
    IsIso (partPoints.map g hω σ) := by
  have (d : SimplexCategoryᵒᵖ) : IsIso ((partPoints.map g hω σ).app d) := by
    rw [isIso_iff_bijective, Function.bijective_iff_existsUnique]
    intro w
    refine existsUnique_pullback_app (n := d.unop.len) (Category.id_comp _) hω
      ((pullback.lift_fst _ _ _).trans (Category.comp_id _).symm) (pullback.lift_snd _ _ _) w
      ⟨_, rfl, fun _ h => h⟩ (hg _ _ fun i => ?_)
    have h : (nerveMap (SubOperation.toOperation σ)).app d ((pullback.fst _ ω).app d w) =
        ω.app d ((pullback.snd _ ω).app d w) :=
      congrArg (fun ψ : partPoints ω σ ⟶ _ => ψ.app d w) pullback.condition
    exact (congrArg (fun c : ComposableArrows (Operation π) d.unop.len => Q (c.obj i)) h).mp (hσ _)
  exact NatIso.isIso_of_isIso_app _

include hβ in
/-- Sections over a chain whose points over its parts are the same pull back from exactly one. -/
theorem existsUnique_pullback_eq {d : SimplexCategoryᵒᵖ}
    (y : (correspondenceFamily ω' β' p).obj d) (h : IsIso (partPoints.map g hω y.1)) :
    ∃! x, (correspondenceFamily.pullback p g hω hβ).app d x = y := by
  obtain ⟨σ, s, hs⟩ := y
  dsimp only at h
  refine ⟨⟨σ, inv (partPoints.map g hω σ) ≫ s, ?_, fun e he => hs.2 _ ?_⟩,
    congrArg (Sigma.mk σ) (Subtype.ext (IsIso.hom_inv_id_assoc _ _)), fun x hx => ?_⟩
  · rw [Category.assoc, hs.1, IsIso.inv_comp_eq, partPoints.map_base g hω hβ]
  · have h' : (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω').app _
        ((inv (partPoints.map g hω σ)).app _ e) = (pullback.fst _ ω).app _ e :=
      congrArg (fun ψ : partPoints ω σ ⟶ _ => ψ.app _ e)
        ((IsIso.inv_comp_eq (partPoints.map g hω σ)).2 (pullback.lift_fst _ _ _).symm)
    exact (congrArg SubOperation.IsLevelEdge h').mpr he
  · obtain ⟨σ', t, ht⟩ := x
    obtain rfl : σ' = σ := congrArg Sigma.fst hx
    refine congrArg (Sigma.mk σ') (Subtype.ext ((IsIso.eq_inv_comp _).2 ?_))
    exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hx).2)

end

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- **Points over base outputs**: a point of the local Hecke spaces there is its tuple. -/
theorem existsUnique_toTuples_app {n : ℕ} (w : (operationTuples X).left _⦋n⦌)
    (hw : ∀ i, (colour (((operationTuples X).hom.app _ w).1.obj i)).isHecke = false) :
    ∃! w', (automorphicPoints.toTuples k H X).app _ w' = w := by
  refine existsUnique_pullback_app (g₁ := 𝟙 _) (g₂ := nerveMap (rootedTuples k H X))
    (Category.id_comp _) rfl ((pullback.lift_fst _ _ _).trans (Category.comp_id _).symm)
    (pullback.lift_snd _ _ _) w ⟨_, rfl, fun _ h => h⟩ ?_
  refine existsUnique_comp_rootedTuples _ fun i => ?_
  exact (congrArg (fun ψ : (operationTuples X).left ⟶ nerve (OperationWithAlgebra k) =>
    (colour ((ψ.app _ w : ComposableArrows _ n).obj i).1).isHecke) pullback.condition).symm.trans
      (hw i)

variable [CharZero k]

/-- **Sheaves over base colours**: over a chain of tuples of base colours a family of sheaves on
the local Hecke spaces is the pullback of exactly one family of crystals on tuples. -/
theorem existsUnique_automorphicPullback_eq {d : SimplexCategoryᵒᵖ}
    (y : (localHeckeSheaves k H X).obj d) (hy : ∀ i a, ((y.1.obj i).colour a).isHecke = false) :
    ∃! x, (automorphicPullback H X).app d x = y := by
  have ha := (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ snd _ _) (automorphicPoints.toTuples_hom k H X))
  have hω := (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ fst _ _) (automorphicPoints.toTuples_hom k H X))
  have hy' : IsIso (partPoints.map (dgPointsOverMap (automorphicPoints.toTuples k H X) ha)
      (by rw [dgPointsOverMap, pullback.lift_fst_assoc, Category.assoc, hω]) y.1) := by
    refine isIso_partPoints_map _ (Q := fun ρ => (colour ρ).isHecke = false) (fun m w hw => ?_)
      fun x => hy _ _
    refine existsUnique_pullback_app ha (Category.id_comp _) (pullback.lift_fst _ _ _)
      ((pullback.lift_snd _ _ _).trans (Category.comp_id _).symm) w
      (existsUnique_toTuples_app _ hw) ⟨_, rfl, fun _ h => h⟩
  obtain ⟨x, hx, hu⟩ := existsUnique_pullback_eq (moduleFamilyProj k) _ (pullback.lift_snd _ _ _) y
    hy'
  have hσ : x.1 = y.1 := congrArg Sigma.fst hx
  have hx' : ∀ i a, ((x.1.obj i).colour a).isHecke = false := by rwa [hσ]
  exact ⟨⟨x, fun v => hx' _⟩, hx, fun x' h => Subtype.ext (hu _ h)⟩

end LanglandsTheory

end
