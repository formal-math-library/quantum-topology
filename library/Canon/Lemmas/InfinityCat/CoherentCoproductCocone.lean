import Canon.Lemmas.InfinityCat.CoherentCoproductPreservation
import Canon.Lemmas.InfinityCat.CoherentSliceNerve
import Canon.Lemmas.InfinityCat.OverSliceColimit

/-!
# The colimit cocone of a strict coproduct

A strict coproduct in a simplicial category whose coherent nerve is a quasicategory gives a colimit
cocone on the discrete diagram of its summands, whose legs are the edges of the inclusions.

## Main results

* `CoherentNerve.exists_isColimitCocone_coproduct`: the colimit cocone.
* `InfinityCat.altSlice.restrictTo_app_coconeVertexOf`, `InfinityCat.altSlice.coconeVertexOf_inj`:
  restriction of the vertex of a cocone, which determines the cocone.
-/

universe v u

open CategoryTheory SSet Simplicial SimplicialCategory Opposite Limits MonoidalCategory
  CartesianMonoidalCategory InfinityCat

namespace InfinityCat.altSlice

variable {K L C : SSet.{u}} {p : K ⟶ C} {p' : L ⟶ C}

/-- Restriction takes the vertex of a cocone to that of the restricted cocone. -/
theorem restrictTo_app_coconeVertexOf (i : L ⟶ K) (hi : i ≫ p = p') (h : K ⊗ Δ[1] ⟶ C)
    (x : C _⦋0⦌) (hp : ι₀ ≫ h = p) (hx : ι₁ ≫ h = SSet.const x) :
    (restrictTo i hi).app _ (coconeVertexOf h x hp hx) = coconeVertexOf (i ▷ Δ[1] ≫ h) x
      (by rw [ι₀_comp_assoc, hp, hi]) (by rw [ι₁_comp_assoc, hx, comp_const]) := by
  subst hi
  rw [restrictTo, eqToHom_refl, Category.comp_id]
  rfl

/-- A cocone is determined by its vertex in the slice. -/
theorem coconeVertexOf_inj {h h' : K ⊗ Δ[1] ⟶ C} {x x' : C _⦋0⦌} {hp : ι₀ ≫ h = p}
    {hx : ι₁ ≫ h = SSet.const x} {hp' : ι₀ ≫ h' = p} {hx' : ι₁ ≫ h' = SSet.const x'}
    (e : coconeVertexOf h x hp hx = coconeVertexOf h' x' hp' hx') : h = h' ∧ x = x' := by
  have e := Prod.ext_iff.1 (Subtype.ext_iff.1 e)
  let r : K ⟶ K ⊗ Δ[0] :=
    CartesianMonoidalCategory.lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
  have hr (g : K ⊗ Δ[1] ⟶ C) : r ▷ Δ[1] ≫ (fst K Δ[0] ▷ Δ[1]) ≫ g = g := by
    rw [← comp_whiskerRight_assoc, CartesianMonoidalCategory.lift_fst,
      MonoidalCategory.id_whiskerRight, Category.id_comp]
  exact ⟨(hr h).symm.trans ((congrArg (r ▷ Δ[1] ≫ ·) e.1).trans (hr h')),
    (SSet.yonedaEquiv_const x).symm.trans
      ((congrArg SSet.yonedaEquiv e.2).trans (SSet.yonedaEquiv_const x'))⟩

end InfinityCat.altSlice

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [Quasicategory (SimplicialNerve C)]

/-- **A strict coproduct is a coproduct in the coherent nerve**: some colimit cocone on its summands
has the edges of the inclusions as legs. -/
theorem exists_isColimitCocone_coproduct {J : Type (max u v)} [Nonempty J] {m : J → C} {m' : C}
    (inc : ∀ j, m j ⟶ m')
    (hinc : ∀ (y : C) (d : SimplexCategoryᵒᵖ),
      Function.Bijective fun (x : (sHom m' y).obj d) j ↦ sComp (constSimplex (inc j) d) x) :
    ∃ h : (∐ fun _ : J ↦ (Δ[0] : SSet.{max u v})) ⊗ Δ[1] ⟶ SimplicialNerve C,
      IsColimitCocone h (vertexOf m') ∧
        ∀ j, Sigma.ι (fun _ : J ↦ (Δ[0] : SSet.{max u v})) j ▷ Δ[1] ≫ h =
          snd _ _ ≫ SSet.yonedaEquiv.symm (morphismEdge (inc j)).edge := by
  obtain ⟨c, hc, hcj⟩ := exists_isStronglyInitial_coproduct_edges (Classical.arbitrary J) inc hinc
    (Sigma.desc fun j ↦ SSet.const (vertexOf (m j))) fun j ↦ Sigma.ι_desc _ _
  obtain ⟨h, x, hp, hx, rfl⟩ := altSlice.exists_eq_coconeVertexOf c
  have hj (j : J) : Sigma.ι (fun _ : J ↦ (Δ[0] : SSet.{max u v})) j ▷ Δ[1] ≫ h =
      snd _ _ ≫ SSet.yonedaEquiv.symm (morphismEdge (inc j)).edge ∧ x = vertexOf m' := by
    obtain ⟨h₀, h₁, e⟩ := hcj j
    rw [altSlice.restrictTo_app_coconeVertexOf] at e
    exact altSlice.coconeVertexOf_inj e
  obtain rfl := (hj (Classical.arbitrary J)).2
  exact ⟨h, (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h _ hp hx).2 hc,
    fun j ↦ (hj j).1⟩

end CoherentNerve
