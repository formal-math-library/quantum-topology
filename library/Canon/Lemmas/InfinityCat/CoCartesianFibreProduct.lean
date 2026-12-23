import Canon.InfinityCat.LinearFunctors
import Canon.InfinityCat.OperadFibration
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.ElementsSymmetry
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.InfinityCat.CoCartesianOfComposite

/-!
# Fibre products of coCartesian fibrations

Two maps of coCartesian fibrations over the nerve of a category that preserve coCartesian edges
have as fibre product a coCartesian fibration, its coCartesian edges being given componentwise,
as soon as one of them is an inner fibration and an isofibration on each fibre.

## Main results

* `InfinityCat.isCoCartesianEdge_fibreProduct`
* `InfinityCat.exists_isCoCartesianEdge_fibreProduct`
* `InfinityCat.isCoCartesianFibration_fibreProduct`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

variable {D : Type u} [Category.{0} D] {X Y Z P : SSet.{u}} {qX : X ⟶ nerve D}
  {qY : Y ⟶ nerve D} {qZ : Z ⟶ nerve D} {u : X ⟶ Z} {v : Y ⟶ Z} {t : P ⟶ X} {w : P ⟶ Y}

/-- An edge of a fibre product along an inner fibration is coCartesian if both its components
are. -/
theorem isCoCartesianEdge_fibreProduct (sq : IsPullback w t v u) [InnerFibration v]
    (hv : v ≫ qZ = qY) (hqZ : InnerFibration qZ)
    (hv' : ∀ e, IsCoCartesianEdge qY e → IsCoCartesianEdge qZ (v.app _ e)) {e : P _⦋1⦌}
    (hY : IsCoCartesianEdge qY (w.app _ e)) (hX : IsCoCartesianEdge qX (t.app _ e)) :
    IsCoCartesianEdge (t ≫ qX) e := by
  have := hqZ
  have : Quasicategory Z := quasicategory_of_innerFibration qZ
  have hev : IsCoCartesianEdge v (w.app _ e) :=
    IsCoCartesianEdge.of_comp (q := qZ) ‹_› (hv.symm ▸ hY) (hv' _ hY)
  have he : IsCoCartesianEdge t e := IsCoCartesianEdge.of_isPullback sq hev
  intro n σ₀ τ hσ₀ he₀
  obtain ⟨τ', h₁, h₂⟩ := hX n (σ₀ ≫ t) τ (by rw [Category.assoc, hσ₀])
    (congrArg (fun y => t.app _ y) he₀)
  obtain ⟨σ, h₃, h₄⟩ := he n σ₀ τ' h₁.symm he₀
  exact ⟨σ, h₃, by rw [← Category.assoc, h₄, h₂]⟩

/-- An edge of the base lifts to an edge of a fibre product along an inner fibration that is an
isofibration on each fibre, with both components coCartesian. -/
theorem exists_isCoCartesianEdge_fibreProduct (sq : IsPullback w t v u) [InnerFibration v]
    (hu : u ≫ qZ = qX) (hv : v ≫ qZ = qY) (hqX : IsCoCartesianFibration qX)
    (hqY : IsCoCartesianFibration qY) (hqZ : IsCoCartesianFibration qZ)
    (hu' : ∀ e, IsCoCartesianEdge qX e → IsCoCartesianEdge qZ (u.app _ e))
    (hv' : ∀ e, IsCoCartesianEdge qY e → IsCoCartesianEdge qZ (v.app _ e))
    (hiso : ∀ s, IsIsofibration (fibreMap v hv s)) (x : P _⦋0⦌) (f : (nerve D) _⦋1⦌) (hf : (nerve D).δ 1 f = (t ≫ qX).app _ x) :
    ∃ e, P.δ 1 e = x ∧ (t ≫ qX).app _ e = f ∧ IsCoCartesianEdge qY (w.app _ e) ∧
      IsCoCartesianEdge qX (t.app _ e) := by
  have := hqZ.1
  have := hqY.1
  have := hqX.1
  have : Quasicategory Z := quasicategory_of_innerFibration qZ
  have : Quasicategory Y := quasicategory_of_innerFibration qY
  obtain ⟨eX, hX₁, hXf, hXc⟩ := hqX.2 (t.app _ x) f hf
  have hxy : qY.app _ (w.app _ x) = (t ≫ qX).app _ x := by
    rw [← hv, ← hu]
    exact congrArg (fun φ => qZ.app _ (φ.app _ x)) sq.w
  obtain ⟨eY, hY₁, hYf, hYc⟩ := hqY.2 (w.app _ x) f (hf.trans hxy.symm)
  -- the two lifts have coCartesian images over one edge out of one vertex
  let a : Edge (v.app _ (w.app _ x)) (Z.δ 0 (v.app _ eY)) :=
    Edge.mk (v.app _ eY) (by rw [← δ_naturality_apply, hY₁]) rfl
  let b : Edge (v.app _ (w.app _ x)) (Z.δ 0 (u.app _ eX)) :=
    Edge.mk (u.app _ eX)
      (by rw [← δ_naturality_apply, hX₁]; exact congrArg (fun φ => φ.app _ x) sq.w.symm) rfl
  have hab : qZ.app _ a.edge = qZ.app _ b.edge := by
    change (v ≫ qZ).app _ eY = (u ≫ qZ).app _ eX
    rw [hv, hu, hXf, hYf]
  obtain ⟨hb, i, hi, hc, hii⟩ := IsCoCartesianEdge.exists_comparison (e := a) (hv' _ hYc)
    (e₁ := b) (hu' _ hXc) hab
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 hc
  -- lift the comparison to an invertible edge of the fibre
  let s : (nerve D) _⦋0⦌ := qZ.app _ (Z.δ 0 (v.app _ eY))
  have his : qZ.app _ i.edge = (nerve D).σ 0 s := ComposableArrows.ext₁
    (congrArg (fun z : ComposableArrows D 0 => z.obj 0)
      ((δ_naturality_apply qZ 1 i.edge).symm.trans (congrArg (qZ.app _) i.src_eq)))
    ((congrArg (fun z : ComposableArrows D 0 => z.obj 0)
      ((δ_naturality_apply qZ 0 i.edge).symm.trans
        ((congrArg (qZ.app _) i.tgt_eq).trans hb))))
    (by
      simp only [arrowBelow, nerve.homEquiv, Equiv.coe_fn_mk, eqToHom_comp_iff,
        comp_eqToHom_iff, eqToHom_trans] at hi
      refine hi.trans ?_
      rw [show ComposableArrows.hom ((nerve D).σ 0 s) = 𝟙 (ComposableArrows.obj' s 0) from
        CategoryTheory.Functor.map_id s 0]
      erw [Category.id_comp, eqToHom_trans]
      rfl)
  have hic : IsCoCartesianEdge qZ i.edge := isCoCartesianEdge_of_isInvertibleEdge hqZ.1 i
    ((SSet.isInvertibleEdge_iff_isIso_homMk i).2 hii)
  have hmem : i.edge ∈ (fibre qZ s).obj (op ⦋1⦌) :=
    (Subcomplex.mem_ofSimplex_obj_iff s _).2 ⟨SimplexCategory.σ 0, his.symm⟩
  have hy₀ : qY.app _ (Y.δ 0 eY) = s := by
    rw [← hv]
    exact congrArg (qZ.app _) (δ_naturality_apply v 0 eY)
  let y : (fibre qY s : SSet.{u}) _⦋0⦌ :=
    ⟨Y.δ 0 eY, (Subcomplex.mem_ofSimplex_obj_iff s _).2
      ⟨𝟙 _, (ConcreteCategory.congr_hom ((nerve D).map_id _) s).trans hy₀.symm⟩⟩
  let z : (fibre qZ s : SSet.{u}) _⦋0⦌ := ⟨Z.δ 0 (u.app _ eX),
    i.tgt_eq ▸ (fibre qZ s).map (SimplexCategory.δ 0).op hmem⟩
  let i' : Edge ((fibreMap v hv s).app _ y) z := Edge.mk ⟨i.edge, hmem⟩
    (Subtype.ext (i.src_eq.trans (δ_naturality_apply v 0 eY).symm)) (Subtype.ext i.tgt_eq)
  obtain ⟨y', j, ⟨J⟩, hj⟩ := (hiso s).2.2.2 y z i'
    (IsCoCartesianEdge.invStruct_fibre i' hic)
  have hjc : IsCoCartesianEdge qY j.edge.1 :=
    isCoCartesianEdge_of_isInvertibleEdge hqY.1 (j.map (fibre qY s).ι)
      ⟨(J.map (fibre qY s).ι).ofEq rfl⟩
  -- the composite lies over the image of the first lift
  obtain ⟨σ, hσ₂, hσ₀, hσv⟩ := exists_two_simplex_of_innerFibration (p := v) ‹_› eY j.edge.1
    (congrArg Subtype.val j.src_eq).symm c.simplex c.d₂
    (c.d₀.trans (congrArg Subtype.val hj).symm)
  obtain ⟨e, hew, het⟩ := exists_app_of_isPullback sq (Y.δ 1 σ) eX (by
    rw [δ_naturality_apply, hσv]
    exact c.d₁)
  refine ⟨e, app_ext_of_isPullback sq ?_ ?_, ?_,
    hew ▸ IsCoCartesianEdge.long_of_triangle hqY.1 σ (hσ₂.symm ▸ hYc) (hσ₀.symm ▸ hjc),
    het.symm ▸ hXc⟩
  · rw [δ_naturality_apply, hew, ← hY₁, ← hσ₂]
    exact δ_comp_δ_self_apply (i := (1 : Fin 2)) σ
  · rw [δ_naturality_apply, het, hX₁]
  · exact (congrArg (qX.app _) het).trans hXf

/-- A fibre product of coCartesian fibrations along an inner fibration that is an isofibration on
each fibre and preserves coCartesian edges is a coCartesian fibration. -/
theorem isCoCartesianFibration_fibreProduct (sq : IsPullback w t v u) [InnerFibration v]
    (hu : u ≫ qZ = qX) (hv : v ≫ qZ = qY) (hqX : IsCoCartesianFibration qX)
    (hqY : IsCoCartesianFibration qY) (hqZ : IsCoCartesianFibration qZ)
    (hu' : ∀ e, IsCoCartesianEdge qX e → IsCoCartesianEdge qZ (u.app _ e))
    (hv' : ∀ e, IsCoCartesianEdge qY e → IsCoCartesianEdge qZ (v.app _ e))
    (hiso : ∀ s, IsIsofibration (fibreMap v hv s)) : IsCoCartesianFibration (t ≫ qX) := by
  have := hqX.1
  refine ⟨⟨MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isPullback sq
    InnerFibration.mem) InnerFibration.mem⟩, fun x f hf => ?_⟩
  obtain ⟨e, he₁, hef, hY, hX⟩ :=
    exists_isCoCartesianEdge_fibreProduct sq hu hv hqX hqY hqZ hu' hv' hiso x f hf
  exact ⟨e, he₁, hef, isCoCartesianEdge_fibreProduct sq hv hqZ.1 hv' hY hX⟩

end InfinityCat
