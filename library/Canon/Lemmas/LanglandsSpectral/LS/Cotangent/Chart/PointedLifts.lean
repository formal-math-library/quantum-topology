import Canon.Lemmas.InfinityCat.ColimitSkeleta.LeftFibrationSlices
import Canon.Lemmas.InfinityCat.RelativeFibreMaps
import Canon.Lemmas.InfinityCat.Monadicity.GoodVertices
import Canon.Lemmas.DerivedGeometry.MappingPrestack.LeftLifting

/-!
# Lifts of transformations with prescribed values at a point

Lifts along a left fibration of a transformation of maps to the base exist with prescribed value at
one vertex, and two of them with starts joined over the base constantly at the vertex have ends
joined in the same way.  Along an invertible transformation the map of fibres at one end of a lift
is a weak equivalence when the one at the other end is.

## Main results

* `LanglandsSpectral.exists_pointed_lift`
* `LanglandsSpectral.exists_pointed_homotopy`
* `LanglandsSpectral.isWeakEquivalence_fibrePushforward_end`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {P Y B : SSet.{u}} {q : Y ⟶ B}

/-- The inclusion of the image of a vertex is constant. -/
theorem range_const_ι (x : P _⦋0⦌) :
    (Subcomplex.range (SSet.const x : (Δ[0] : SSet.{u}) ⟶ P)).ι = SSet.const x := by
  ext n ⟨z, w, rfl⟩
  rfl

/-- The image of a vertex in a product with a simplicial set. -/
theorem range_const_whiskerRight {Z W : SSet.{u}} (x : P _⦋0⦌) (φ : P ⊗ Z ⟶ W) :
    (Subcomplex.range (SSet.const x : (Δ[0] : SSet.{u}) ⟶ P)).ι ▷ Z ≫ φ =
      snd _ _ ≫ lift (SSet.const x) (𝟙 Z) ≫ φ := by
  rw [range_const_ι, ← Category.assoc]
  refine congrArg (· ≫ φ) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp

/-- **A lift with prescribed start and prescribed value at a vertex.** -/
theorem exists_pointed_lift (hq : leftFibrations q) (base : P ⊗ Δ[1] ⟶ B) (x : P _⦋0⦌)
    (v : P ⟶ Y) (hv : v ≫ q = ι₀ ≫ base) (h : Δ[1] ⟶ Y)
    (hh : h ≫ q = lift (SSet.const x) (𝟙 _) ≫ base)
    (h₀ : h.app _ (stdSimplex.obj₀Equiv.symm 0) = v.app _ x) :
    ∃ L : P ⊗ Δ[1] ⟶ Y, L ≫ q = base ∧ ι₀ ≫ L = v ∧ lift (SSet.const x) (𝟙 _) ≫ L = h := by
  let R := Subcomplex.range (SSet.const x : (Δ[0] : SSet.{u}) ⟶ P)
  have hx : x ∈ R.obj (op ⦋0⦌) := ⟨stdSimplex.obj₀Equiv.symm 0, SSet.const_app_vertex x _⟩
  obtain ⟨L, hL, hR, hL₀⟩ := hq.exists_homotopy_lift R.ι base (snd _ _ ≫ h) v
    (by rw [Category.assoc, hh, range_const_whiskerRight]) hv
    (by
      rw [range_const_ι, SSet.const_comp, ι₀_snd_assoc, SSet.const_comp, h₀])
  refine ⟨L, hL, hL₀, ?_⟩
  have e := congrArg (lift (SSet.const (⟨x, hx⟩ : (R : SSet.{u}) _⦋0⦌)) (𝟙 Δ[1]) ≫ ·) hR
  simp only [range_const_whiskerRight, lift_snd_assoc, Category.id_comp, R] at e
  exact e

/-- **Lifts with starts joined constantly at a vertex have such ends.** -/
theorem exists_pointed_homotopy (hq : leftFibrations q) (base : P ⊗ Δ[1] ⟶ B) (x : P _⦋0⦌)
    (h : Δ[1] ⟶ Y) (H H' E : P ⊗ Δ[1] ⟶ Y) (hH : H ≫ q = base) (hH' : H' ≫ q = base)
    (hx : lift (SSet.const x) (𝟙 _) ≫ H = h) (hx' : lift (SSet.const x) (𝟙 _) ≫ H' = h)
    (hE : E ≫ q = fst _ _ ≫ ι₀ ≫ base) (hE₀ : ι₀ ≫ E = ι₀ ≫ H) (hE₁ : ι₁ ≫ E = ι₀ ≫ H')
    (hEx : lift (SSet.const x) (𝟙 _) ≫ E =
      SSet.const (h.app _ (stdSimplex.obj₀Equiv.symm 0))) :
    ∃ E' : P ⊗ Δ[1] ⟶ Y, E' ≫ q = fst _ _ ≫ ι₁ ≫ base ∧ ι₀ ≫ E' = ι₁ ≫ H ∧
      ι₁ ≫ E' = ι₁ ≫ H' ∧
      lift (SSet.const x) (𝟙 _) ≫ E' = SSet.const (h.app _ (stdSimplex.obj₀Equiv.symm 1)) := by
  let R := Subcomplex.range (SSet.const x : (Δ[0] : SSet.{u}) ⟶ P)
  let j : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have hj : P ◁ j = fst P _ ≫ ι₀ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [j])
  obtain ⟨G, hG₀, hG₁, -, hGR, hGq⟩ := altSlice.exists_cylinder_lift hq R j
    (leftAnodyne_vertexZero 1) (fst _ _ ≫ base) H H' (fst P _ ▷ Δ[1] ≫ E)
    (fst _ _ ≫ snd _ _ ≫ h) (by rw [hH, ι₀_fst_assoc]) (by rw [hH', ι₁_fst_assoc])
    (by rw [ι₀_comp_assoc, hE₀, hj, Category.assoc])
    (by rw [ι₁_comp_assoc, hE₁, hj, Category.assoc])
    (by simp only [Category.assoc, hE, whiskerRight_fst_assoc, hj])
    (by rw [ι₀_fst_assoc, range_const_whiskerRight, hx])
    (by rw [ι₁_fst_assoc, range_const_whiskerRight, hx'])
    (by rw [Category.assoc, Category.assoc, whiskerRight_fst_assoc, range_const_whiskerRight,
      ← hx, Category.assoc, hH])
    (by
      rw [← comp_whiskerRight_assoc, whiskerRight_fst, range_const_ι, comp_whiskerRight_assoc,
        whiskerRight_fst_assoc, whiskerLeft_snd_assoc]
      have e : (SSet.const x : (R : SSet.{u}) ⟶ P) ▷ Δ[1] ≫ E =
          SSet.const (h.app _ (stdSimplex.obj₀Equiv.symm 0)) := by
        rw [← range_const_ι, range_const_whiskerRight, hEx, SSet.comp_const]
      rw [e]
      simp [j, SSet.const_comp])
  refine ⟨ι₁ ▷ Δ[1] ≫ G, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, hGq, whiskerRight_fst_assoc]
  · rw [ι₀_comp_assoc, hG₀]
  · rw [ι₁_comp_assoc, hG₁]
  · have hx₀ : x ∈ R.obj (op ⦋0⦌) := ⟨stdSimplex.obj₀Equiv.symm 0, SSet.const_app_vertex x _⟩
    have e := congrArg (lift (lift (SSet.const (⟨x, hx₀⟩ : (R : SSet.{u}) _⦋0⦌))
      (SSet.const (stdSimplex.obj₀Equiv.symm 1))) (𝟙 Δ[1]) ≫ ·) hGR
    simp only [← Category.assoc] at e
    refine Eq.trans ?_ (e.trans ?_)
    · rw [← Category.assoc]
      refine congrArg (· ≫ G) ?_
      ext n z <;> rfl
    · simp [SSet.const_comp]

variable {A : SSet.{u}} [Quasicategory B] {W : Over A} {F : Over B}

/-- **The end of a lift along an invertible transformation is a weak equivalence on fibres** when
its start is. -/
theorem isWeakEquivalence_fibrePushforward_end (hF : leftFibrations F.hom)
    (G : A ⊗ Δ[1] ⟶ B) (hG : IsInvertibleTransformation G)
    (H : W.left ⊗ Δ[1] ⟶ F.left) (hH : H ≫ F.hom = W.hom ▷ Δ[1] ≫ G) {w₀ w₁ : A ⟶ B}
    (hw₀ : ι₀ ≫ G = w₀) (hw₁ : ι₁ ≫ G = w₁) {g₀ g₁ : W.left ⟶ F.left} (hg₀ : ι₀ ≫ H = g₀)
    (hg₁ : ι₁ ≫ H = g₁) (h₀ : g₀ ≫ F.hom = W.hom ≫ w₀) (h₁ : g₁ ≫ F.hom = W.hom ≫ w₁)
    (a : A _⦋0⦌) (hfib : HigherCat.IsWeakEquivalence
      (mapOver.fibrePushforward g₀ h₀ (rfl : w₀.app _ a = _))) :
    HigherCat.IsWeakEquivalence (mapOver.fibrePushforward g₁ h₁ (rfl : w₁.app _ a = _)) := by
  let Z := pullback W.hom (SSet.const (X := Δ[0]) a)
  let p : (Δ[1] : SSet.{u}) ⟶ B := lift (SSet.const a) (𝟙 _) ≫ G
  let Φ : (Δ[1] : SSet.{u}) ⊗ Z ⟶ F.left :=
    lift (snd _ _ ≫ pullback.fst _ _) (fst _ _) ≫ H
  have hΦ : Φ ≫ F.hom = fst _ _ ≫ p := by
    rw [Category.assoc, hH, lift_whiskerRight_assoc, Category.assoc, pullback.condition,
      SSet.comp_const, SSet.comp_const, ← Category.assoc, comp_lift, SSet.comp_const,
      Category.comp_id]
  let φ : Z ⟶ mapOver p F.hom := mapOver.curry p F.hom Φ hΦ
  have v₀ : p.app _ (stdSimplex.obj₀Equiv.symm 0) = w₀.app _ a := by
    rw [← hw₀]
    exact congrArg (G.app _) (Prod.ext
      (SSet.const_app_vertex a (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
      (SSet.const_app_vertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) a).symm)
  have v₁ : p.app _ (stdSimplex.obj₀Equiv.symm 1) = w₁.app _ a := by
    rw [← hw₁]
    exact congrArg (G.app _) (Prod.ext
      (SSet.const_app_vertex a (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
      (SSet.const_app_vertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) a).symm)
  have hev : ∀ {i : Fin 2} {g : W.left ⟶ F.left} {w : A ⟶ B} (hg : g ≫ F.hom = W.hom ≫ w)
      (hi : lift (𝟙 W.left) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H = g)
      (hv : p.app _ (stdSimplex.obj₀Equiv.symm i) = w.app _ a),
      φ ≫ mapOver.evalTo F.hom hv = mapOver.fibrePushforward g hg (rfl : w.app _ a = _) := by
    intro i g w hg hi hv
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, mapOver.evalTo_fst, comp_lift_assoc, SSet.comp_const, Category.comp_id,
      pullback.lift_fst, ← hi]
    have e : lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) φ =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Z) ≫ (Δ[1] : SSet.{u}) ◁ φ := by
      rw [lift_whiskerLeft, Category.id_comp]
    rw [e, Category.assoc, mapOver.whiskerLeft_curry_ev]
    simp only [Φ, ← Category.assoc]
    refine congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
      simp [SSet.comp_const]
  have he₀ := hev h₀ hg₀ v₀
  have he₁ := hev h₁ hg₁ v₁
  have hinv : IsInvertibleEdge ((Edge.mk' (SSet.yonedaEquiv p))) := hG a
  have hE₀ : HigherCat.IsWeakEquivalence (mapOver.evalTo F.hom v₀) :=
    mapOver.isWeakEquivalence_evalTo hF v₀ (leftAnodyne_vertexZero 1)
  have hE₁ : HigherCat.IsWeakEquivalence (mapOver.evalTo F.hom v₁) :=
    mapOver.isWeakEquivalence_evalTo_of_isInvertibleEdge hF v₁
      ((Edge.mk' (stdSimplex.objEquiv.symm (𝟙 _))).ofEq
        (by ext j; fin_cases j; rfl) (by ext j; fin_cases j; rfl)) (leftAnodyne_vertexZero 1)
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' (SSet.yonedaEquiv p)) rfl hinv)
  rw [← he₀] at hfib
  rw [← he₁]
  exact (HigherCat.IsWeakEquivalence.of_comp_right hE₀ hfib).comp hE₁

end LanglandsSpectral

end
