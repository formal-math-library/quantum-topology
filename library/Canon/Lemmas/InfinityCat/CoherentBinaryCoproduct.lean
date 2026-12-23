import Canon.Lemmas.InfinityCat.AltSliceOpposite
import Canon.Lemmas.InfinityCat.CoherentCoproductPreservation

/-!
# Binary coproducts in coherent nerves

If composition with two maps identifies the simplices of maps out of an object with pairs of
simplices of maps out of their sources, then the fibre product of the two slices has a strongly
initial vertex over that object, and its two components are the edges of those maps.

## Main results

* `CoherentNerve.exists_isStronglyInitial_binaryCoproduct_edges`, with the components.
* `CoherentNerve.exists_isStronglyInitial_binaryCoproduct`: the vertex alone.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat Limits

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The fibre product of the slices under two objects has a strongly initial vertex whose
components are the edges of the maps into their strict coproduct. -/
theorem exists_isStronglyInitial_binaryCoproduct_edges [Quasicategory (SimplicialNerve C)]
    {a b c : C} (ia : a ⟶ c) (ib : b ⟶ c)
    (hinc : ∀ (y : C) (d : SimplexCategoryᵒᵖ), Function.Bijective fun x : (sHom c y).obj d =>
      (sComp (constSimplex ia d) x, sComp (constSimplex ib d) x)) :
    ∃ w : (pullback
        (altSlice.forget (SSet.const (vertexOf a) : Δ[0] ⟶ SimplicialNerve C))
        (altSlice.forget (SSet.const (vertexOf b) : Δ[0] ⟶ SimplicialNerve C))) _⦋0⦌,
      IsStronglyInitial w ∧
        (pullback.fst (altSlice.forget _) (altSlice.forget _)).app _ w =
          altSlice.edgeVertex (vertexOf a) ((nerve.edgeMk ia).map (ofNerve C)) ∧
        (pullback.snd (altSlice.forget _) (altSlice.forget _)).app _ w =
          altSlice.edgeVertex (vertexOf b) ((nerve.edgeMk ib).map (ofNerve C)) := by
  let J : Type (max u v) := ULift.{max u v} Bool
  let m : J → C := fun j => match j with
    | ⟨true⟩ => a
    | ⟨false⟩ => b
  let inc : ∀ j : J, m j ⟶ c := fun j => match j with
    | ⟨true⟩ => ia
    | ⟨false⟩ => ib
  let p : (∐ fun _ : J => (Δ[0] : SSet.{max u v})) ⟶ SimplicialNerve C :=
    Sigma.desc fun j => SSet.const (vertexOf (m j))
  have hp : ∀ j, Sigma.ι (fun _ : J => (Δ[0] : SSet.{max u v})) j ≫ p =
      SSet.const (vertexOf (m j)) := fun j => Sigma.ι_desc _ _
  obtain ⟨c₀, hc₀, hleg⟩ := exists_isStronglyInitial_coproduct_edges (⟨true⟩ : J) inc (fun y d => by
    refine ⟨fun x x' h => (hinc y d).1 (Prod.ext (congrFun h ⟨true⟩) (congrFun h ⟨false⟩)),
      fun s => ?_⟩
    obtain ⟨x, hx⟩ := (hinc y d).2 (s ⟨true⟩, s ⟨false⟩)
    refine ⟨x, funext fun ⟨b⟩ => ?_⟩
    cases b
    · exact congrArg Prod.snd hx
    · exact congrArg Prod.fst hx) p hp
  let fa := altSlice.forget (SSet.const (vertexOf a) : Δ[0] ⟶ SimplicialNerve C)
  let fb := altSlice.forget (SSet.const (vertexOf b) : Δ[0] ⟶ SimplicialNerve C)
  let r : ∀ j : J, altSlice p ⟶
      altSlice (SSet.const (vertexOf (m j)) : Δ[0] ⟶ SimplicialNerve C) :=
    fun j => altSlice.restrictTo (Sigma.ι (fun _ : J => (Δ[0] : SSet.{max u v})) j) (hp j)
  let π : ∀ j : J, pullback fa fb ⟶
      altSlice (SSet.const (vertexOf (m j)) : Δ[0] ⟶ SimplicialNerve C) := fun j => match j with
    | ⟨true⟩ => pullback.fst fa fb
    | ⟨false⟩ => pullback.snd fa fb
  let χ : altSlice p ⟶ pullback fa fb := pullback.lift (r ⟨true⟩) (r ⟨false⟩)
    ((altSlice.restrictTo_forget _ _).trans (altSlice.restrictTo_forget _ _).symm)
  have hχπ : ∀ j : J, χ ≫ π j = r j := fun ⟨b⟩ => by
    cases b
    · exact pullback.lift_snd _ _ _
    · exact pullback.lift_fst _ _ _
  have hπ : ∀ j : J, π j ≫ altSlice.forget _ = pullback.fst fa fb ≫ fa := fun ⟨b⟩ => by
    cases b
    · exact pullback.condition.symm
    · rfl
  have hJ := coproductIsCoproduct fun _ : J => (Δ[0] : SSet.{max u v})
  have : IsIso χ := by
    obtain ⟨g, hg, hga⟩ := altSlice.exists_glue hJ p (pullback.fst fa fb ≫ fa)
      (fun j => π j.as ≫ altSlice.restrictTo (𝟙 _) ((Category.id_comp _).trans (hp j.as).symm))
      (fun j => by
        rw [Category.assoc, altSlice.restrictTo_forget]
        exact hπ j.as)
      (by
        rintro ⟨i⟩ ⟨j⟩ ⟨⟨(rfl : i = j)⟩⟩
        exact (congrArg _ (altSlice.restrictTo_eq_id ((Discrete.functor _).map_id _) _)).trans
          (Category.comp_id _))
    have hgr : ∀ j : J, g ≫ r j = π j := fun j => by
      have e := congrArg (· ≫ altSlice.restrictTo (𝟙 _) ((Category.id_comp _).trans (hp j)))
        (hga ⟨j⟩)
      simp only [Category.assoc] at e
      refine (congrArg (g ≫ ·)
        (altSlice.restrictTo_comp_eq _ _ (Category.id_comp _) _ _)).symm.trans (e.trans ?_)
      exact (congrArg (π j ≫ ·) ((altSlice.restrictTo_comp_eq _ _ (Category.id_comp _) _ _).trans
        (altSlice.restrictTo_id _))).trans (Category.comp_id _)
    refine ⟨g, altSlice.glue_ext hJ p _ _ ?_ fun ⟨j⟩ => ?_, pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc, hg, ← Category.assoc, hχπ ⟨true⟩, Category.id_comp]
      exact altSlice.restrictTo_forget _ _
    · refine ((Category.assoc _ _ _).trans ((congrArg (χ ≫ ·) (hga ⟨j⟩)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hχπ j))))).trans ?_
      exact (altSlice.restrictTo_comp_eq _ _ (Category.id_comp _) _ _).trans
        (Category.id_comp _).symm
    · exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (hχπ ⟨true⟩)).trans
        ((hgr ⟨true⟩).trans (Category.id_comp _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (hχπ ⟨false⟩)).trans
        ((hgr ⟨false⟩).trans (Category.id_comp _).symm))
  obtain ⟨r', hr', hχr⟩ : ∃ r' : ∀ j : J, altSlice p ⟶
      altSlice (SSet.const (vertexOf (m j)) : Δ[0] ⟶ SimplicialNerve C),
      (∀ j, (r' j).app _ c₀ =
        altSlice.edgeVertex (vertexOf (m j)) ((nerve.edgeMk (inc j)).map (ofNerve C))) ∧
        ∀ j, χ ≫ π j = r' j :=
    ⟨_, fun j => (hleg j).elim fun _ h => h.elim fun _ h => h, hχπ⟩
  refine ⟨χ.app _ c₀, (isStronglyInitial_app_iff_of_isIso χ c₀).2 hc₀, ?_, ?_⟩
  · exact (congrArg (fun f : altSlice p ⟶ _ => f.app _ c₀) (hχr ⟨true⟩)).trans (hr' ⟨true⟩)
  · exact (congrArg (fun f : altSlice p ⟶ _ => f.app _ c₀) (hχr ⟨false⟩)).trans (hr' ⟨false⟩)

/-- The fibre product of the slices under two objects has a strongly initial vertex over their
strict coproduct. -/
theorem exists_isStronglyInitial_binaryCoproduct [Quasicategory (SimplicialNerve C)] {a b c : C}
    (ia : a ⟶ c) (ib : b ⟶ c)
    (hinc : ∀ (y : C) (d : SimplexCategoryᵒᵖ), Function.Bijective fun x : (sHom c y).obj d =>
      (sComp (constSimplex ia d) x, sComp (constSimplex ib d) x)) :
    ∃ w : (pullback
        (altSlice.forget (SSet.const (vertexOf a) : Δ[0] ⟶ SimplicialNerve C))
        (altSlice.forget (SSet.const (vertexOf b) : Δ[0] ⟶ SimplicialNerve C))) _⦋0⦌,
      IsStronglyInitial w ∧
        (pullback.fst (altSlice.forget _) (altSlice.forget _) ≫ altSlice.forget _).app _ w =
          vertexOf c := by
  obtain ⟨w, hw, e, -⟩ := exists_isStronglyInitial_binaryCoproduct_edges ia ib hinc
  exact ⟨w, hw, (congrArg ((altSlice.forget _).app _) e).trans (SSet.yonedaEquiv_const _)⟩

end CoherentNerve
