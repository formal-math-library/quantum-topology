import Canon.Lemmas.HigherCat.HoPullbackLift
import Canon.Lemmas.InfinityCat.BimoduleCategory
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.PrLTensor.ConjunctionAlgebra

/-!
# The core of a fibre

The simplices of a fibre of an inner fibration whose edges are invertible in the total space form a
Kan complex: these edges are invertible in the fibre already.  The maps over the base of an inner
fibration with a given restriction along a monomorphism are such a fibre.

## Main results

* `InfinityCat.kanComplex_core_inf_fibre`
* `InfinityCat.exists_fibre_eq`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory

namespace InfinityCat

/-- The simplices on chosen vertices of a fibre of an inner fibration whose edges are invertible in
the total space form a Kan complex. -/
theorem kanComplex_core_inf_fibre {X S : SSet.{u}} (π : X ⟶ S) [InnerFibration π] (v : S _⦋0⦌)
    (P : Set (X _⦋0⦌)) :
    KanComplex ((core X ⊓ fibre π v ⊓ fullSubcomplex X P : X.Subcomplex) : SSet.{u}) := by
  have : Quasicategory (fibre π v : SSet.{u}) := quasicategory_fibre π v
  have := kanComplex_core_of_innerHorns (fibre π v : SSet.{u})
  let Q : Set ((core (fibre π v : SSet.{u}) : SSet.{u}) _⦋0⦌) := {x | x.1.1 ∈ P}
  have := kanComplex_fullSubcomplex Q
  have h : Subcomplex.range (Subcomplex.homOfLE (inf_le_left.trans inf_le_right :
      core X ⊓ fibre π v ⊓ fullSubcomplex X P ≤ fibre π v)) ≤ core (fibre π v : SSet.{u}) := by
    rintro Δ _ ⟨s, rfl⟩ e
    obtain ⟨t, ht⟩ := (Subcomplex.mem_ofSimplex_obj_iff v _).1 ((fibre π v).map e.op s.2.1.2)
    obtain rfl : t = SimplexCategory.σ 0 := Subsingleton.elim _ _
    obtain ⟨f, hf, hf'⟩ := exists_invertible_fibre_edge (s.2.1.1 e) ht.symm
    exact isInvertibleEdge_of_edge_eq (f := Edge.mk' f) (Subtype.ext hf) hf'
  let e : ((core X ⊓ fibre π v ⊓ fullSubcomplex X P : X.Subcomplex) : SSet.{u}) ≅
      (fullSubcomplex _ Q : SSet.{u}) :=
    { hom := Subcomplex.lift (Subcomplex.lift _ h) (by
        rintro Δ _ ⟨s, rfl⟩ v
        exact s.2.2 v)
      inv := Subcomplex.lift ((fullSubcomplex _ _).ι ≫ (core _).ι ≫ (fibre π v).ι) (by
        rintro Δ _ ⟨s, rfl⟩
        exact ⟨⟨((coreMap (fibre π v).ι).app Δ s.1).2, s.1.1.2⟩, fun v => s.2 v⟩)
      hom_inv_id := rfl
      inv_hom_id := rfl }
  have : IsIso e.hom := e.isIso_hom
  exact HigherCat.kanComplex_of_isIso e.hom

/-- The maps over the base of an inner fibration with a given restriction along a monomorphism form
a fibre of an inner fibration. -/
theorem exists_fibre_eq {A C D S : SSet.{u}} (i : A ⟶ C) [Mono i] (q : D ⟶ S) [InnerFibration q]
    {j : A ⟶ D} {p : C ⟶ S} (h : j ≫ q = i ≫ p) :
    ∃ (T : SSet.{u}) (π : (ihom C).obj D ⟶ T) (v : T _⦋0⦌), InnerFibration π ∧
      fibre ((ihom C).map q) (homVertexEquiv C S p) ⊓
        fibre ((MonoidalClosed.pre i).app D) (homVertexEquiv A D j) = fibre π v := by
  let sq := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i q
  let π : (ihom C).obj D ⟶ sq.pt := sq.π
  let f₁ : sq.pt ⟶ (ihom A).obj D := sq.fst
  let f₂ : sq.pt ⟶ (ihom C).obj S := sq.snd
  have e₁ : π ≫ f₁ = (MonoidalClosed.pre i).app D := sq.π_fst
  have e₂ : π ≫ f₂ = (ihom C).map q := sq.π_snd
  let t : Δ[0] ⟶ sq.pt := sq.isPullback.lift (SSet.const (homVertexEquiv A D j))
    (SSet.const (homVertexEquiv C S p)) (congrArg (fun f => SSet.const (homVertexEquiv A S f)) h)
  have h₁ : f₁.app _ (SSet.yonedaEquiv t) = homVertexEquiv A D j :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      (congrArg SSet.yonedaEquiv (sq.isPullback.lift_fst _ _ _))
  have h₂ : f₂.app _ (SSet.yonedaEquiv t) = homVertexEquiv C S p :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      (congrArg SSet.yonedaEquiv (sq.isPullback.lift_snd _ _ _))
  have hW {W : ((ihom C).obj D).Subcomplex} {T : SSet.{u}} {r : (ihom C).obj D ⟶ T} {t : T _⦋0⦌}
      (h : W ≤ fibre r t) : W.ι ≫ r = SSet.const t := by
    rw [← Subcomplex.homOfLE_ι h, Category.assoc, fibre_ι_comp]
    rfl
  have hv {T : SSet.{u}} {r : (ihom C).obj D ⟶ T} {s : _ ⟶ T} (h : π ≫ s = r) {x : T _⦋0⦌}
      (hx : s.app _ (SSet.yonedaEquiv t) = x) : fibre π (SSet.yonedaEquiv t) ≤ fibre r x := by
    refine (Subfunctor.range_ι _).symm.trans_le (range_le_fibre _ _ _ ?_)
    rw [← h, ← Category.assoc, fibre_ι_comp, const_comp, hx]
  refine ⟨sq.pt, π, SSet.yonedaEquiv t, innerFibration_pullbackObjObjπ sq,
    le_antisymm ?_ (le_inf (hv e₂ h₂) (hv e₁ h₁))⟩
  refine (Subfunctor.range_ι _).symm.trans_le (range_le_fibre _ _ _ (sq.isPullback.hom_ext ?_ ?_))
  · change (_ ≫ π) ≫ f₁ = _ ≫ f₁
    rw [Category.assoc, e₁, const_comp, h₁, hW inf_le_right]
  · change (_ ≫ π) ≫ f₂ = _ ≫ f₂
    rw [Category.assoc, e₂, const_comp, h₂, hW inf_le_left]

end InfinityCat
