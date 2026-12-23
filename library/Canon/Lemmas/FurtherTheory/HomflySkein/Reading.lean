/-
Framed tangles in an embedded cube, as framed tangles beside strands.
-/
import Canon.Lemmas.FurtherTheory.HomflySkein.CubeInsertion
import Canon.Lemmas.FurtherTheory.HomflySkein.PointRows
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.Soundness
import Canon.TensorCat.FreeLinear

/-!
# Framed tangles in a cube, beside strands

Framed tangles that agree outside an embedded cube are isotopic to stacks of three slabs: fixed
framed tangles below and above, and between them the parts in the cube beside fixed vertical
strands.  The slabs are combinations of ribbon diagrams; `reading` turns these into combinations of
framed tangles between sign words.

## Main definitions

* `FurtherTheory.HomflySkein.reading`: the combination of framed tangles of a combination of ribbon
  diagrams.

## Main statements

* `FurtherTheory.HomflySkein.IsInserted.exists_placed`: framed tangles in a cube are framed tangles
  beside strands.
-/

open CategoryTheory MonoidalCategory TangleB RibbonGraphB

universe w

noncomputable section

namespace FurtherTheory.HomflySkein

attribute [local instance] DefectTQFT.PointCategory.rightRigid

variable (R : Type w) [CommRing R] {A B D : Boundary Strand} {u v w : List Bool}

open Classical in
/-- A combination of ribbon diagrams as a combination of the framed tangles of the diagrams without
coupons in it. -/
def reading (A B : Boundary Strand) (u w : List Bool) :
    RibbonCat.Hom R A B →ₗ[R] ((⟨FT.of u⟩ : FreeLinear R FT) ⟶ ⟨FT.of w⟩) :=
  Finsupp.linearCombination R fun q =>
    if h : ∃ (t : FT.of u ⟶ FT.of w) (T : Diagram A B), Quot.mk _ T = q ∧ IsDrawing t T then
      FreeLinear.single h.choose else 0

/-- The reading of a drawing. -/
theorem reading_toHom (hA : A.IsCentred) (hB : B.IsCentred) {t : FT.of u ⟶ FT.of w}
    {T : Diagram A B} (h : IsDrawing t T) :
    reading R A B u w (T.toHom R) = FreeLinear.single t := by
  have h' : ∃ (t' : FT.of u ⟶ FT.of w) (T' : Diagram A B),
      Quot.mk Diagram.Isomorphic T' = Quot.mk _ T ∧ IsDrawing t' T' := ⟨t, T, rfl, h⟩
  obtain ⟨T', e, hT'⟩ := h'.choose_spec
  refine (Finsupp.linearCombination_single _ _ _).trans ?_
  rw [one_smul, dif_pos h']
  refine congrArg _ (hT'.eq_of_isomorphic hA hB h ?_)
  exact Equivalence.eqvGen_iff (Relation.EqvGen.is_equivalence _) |>.1 (Quot.eq.1 e)

/-- The reading of a diagram with coupons. -/
theorem reading_toHom_of_coupons {T : Diagram A B} (h : T.graph.coupons ≠ 0) :
    reading R A B u w (T.toHom R) = 0 := by
  refine (Finsupp.linearCombination_single _ _ _).trans ?_
  rw [one_smul, dif_neg]
  rintro ⟨t, T', e, hT'⟩
  refine h ((Diagram.coupons_eq_zero_iff_of_isomorphic ?_).1 hT'.1)
  exact Equivalence.eqvGen_iff (Relation.EqvGen.is_equivalence _) |>.1 (Quot.eq.1 e)

/-- The reading of a stack. -/
theorem reading_stackHom (hA : A.IsCentred) (hB : B.IsCentred) (hD : D.IsCentred)
    (hu : A.signs = u) (hv : B.signs = v) (hw : D.signs = w) (f : RibbonCat.Hom R A B)
    (g : RibbonCat.Hom R B D) : reading R A D u w (RibbonCat.stackHom R f g) =
      reading R A B u v f ≫ reading R B D v w g := by
  induction f using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, LinearMap.zero_apply, map_zero, Limits.zero_comp]
  | add f f' h h' =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, h, h', Preadditive.add_comp]
  | single a r =>
    induction g using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero, Limits.comp_zero]
    | add g g' h h' => rw [map_add, map_add, map_add, h, h', Preadditive.comp_add]
    | single b s =>
      obtain ⟨F, rfl⟩ := Quot.exists_rep a
      obtain ⟨G, rfl⟩ := Quot.exists_rep b
      obtain ⟨S, hS⟩ := F.exists_isStack G
      have e : ∀ {X Y : Boundary Strand} (T : Diagram X Y) (r : R),
          Finsupp.single (Quot.mk _ T) r = r • T.toHom R :=
        fun _ _ => (Finsupp.smul_single_one _ _).symm
      have hS0 : S.graph.coupons = 0 ↔ F.graph.coupons = 0 ∧ G.graph.coupons = 0 := by
        simp only [Diagram.coupons_eq_zero_iff_figure, hS.coupons, Set.union_empty_iff,
          Set.image_eq_empty]
      simp only [e, map_smul, LinearMap.smul_apply, Linear.smul_comp, Linear.comp_smul,
        RibbonCat.stackHom_toHom R hS]
      congr 2
      by_cases hF : F.graph.coupons = 0
      · by_cases hG : G.graph.coupons = 0
        · obtain ⟨s, hs⟩ := exists_isDrawing hA hB hu hv F hF
          obtain ⟨t, ht⟩ := exists_isDrawing hB hD hv hw G hG
          rw [reading_toHom R hA hB hs, reading_toHom R hB hD ht,
            reading_toHom R hA hD (hs.comp hA hB hD ht hS), FreeLinear.single_comp_single]
        · rw [reading_toHom_of_coupons R hG, reading_toHom_of_coupons R fun h => hG (hS0.1 h).2,
            Limits.comp_zero]
      · rw [reading_toHom_of_coupons R hF, reading_toHom_of_coupons R fun h => hF (hS0.1 h).1,
          Limits.zero_comp]

variable {a b : List Bool} {n : ℕ}

/-- **Framed tangles in a cube are framed tangles beside strands.** Framed tangles between rows of
points that agree outside an embedded cube are the composites of fixed combinations of framed
tangles with the parts in the cube, placed beside fixed strands. -/
theorem IsInserted.exists_placed (i₀ : Fin n) {t : Fin n → (FT.of u ⟶ FT.of w)}
    {T : Fin n → (FT.of a ⟶ FT.of b)} (h : IsInserted t fun i => draw (T i)) :
    ∃ (p : List Bool) (α : (⟨FT.of a⟩ : FreeLinear R FT) ⟶ ⟨FT.of p ⊗ FT.of u⟩)
      (β : (⟨FT.of p ⊗ FT.of w⟩ : FreeLinear R FT) ⟶ ⟨FT.of b⟩), ∀ i,
        (FreeLinear.single (T i) : (⟨FT.of a⟩ : FreeLinear R FT) ⟶ ⟨FT.of b⟩) =
          α ≫ (FreeLinear.single (FT.of p ◁ t i) :
            (⟨FT.of p ⊗ FT.of u⟩ : FreeLinear R FT) ⟶ ⟨FT.of p ⊗ FT.of w⟩) ≫ β := by
  obtain ⟨D, h0, hDT, ε, X, Y, E, hX, hY, ht, hD⟩ := h
  have hA := isCentred_row a
  have hB := isCentred_row b
  have hDi : ∀ i, IsDrawing (T i) (D i) := fun i =>
    (exists_drawing (T i)).choose_spec.of_isomorphic hA hB
      (PointTangle.mk_eq_mk_iff.1 (congrFun hDT i)).symm
  obtain ⟨c₀, s, T₁, hs, hT₁, hpic⟩ := Diagram.exists_affineBox_picture D E hD
  obtain ⟨l, v, S₂, hl, hlv, hv, hiso, hpic₂, hfree⟩ := hpic.exists_free_band
    (fun i w hw q => by obtain ⟨d, rfl⟩ := hw; exact (E i).plaque_mem_openCube d q q.2) i₀
    (show c₀.2 < c₀.2 + s / 4 by linarith)
  choose T₂ hT₂ using fun i => Diagram.surfaceEquiv.surjective (S₂ i)
  obtain rfl : S₂ = fun i => (T₂ i).toSurface := funext fun i => (hT₂ i).symm
  obtain ⟨Q, hc₀, hQ, hband⟩ := hpic₂.exists_slab R T₂ E i₀ hs hl hlv hv hfree
  obtain ⟨P, F, s₀, hP, hF, hs₀, htensor⟩ := exists_stackHom_tensor_of_slab R Q hc₀ hQ
  obtain ⟨σ, hσ, A', B', f, g, S, hA', hB', hS, T₃, hT₃, hTS⟩ := hband s₀ hs₀
  obtain ⟨H, f', g', hH, hSH⟩ := htensor σ hσ E S hA' hB' hS
  obtain ⟨φ, hφ⟩ := exists_isDrawing hP hP rfl rfl F (PointTangle.coupons_eq_zero_of_isVertical hF)
  have hHi : ∀ i, IsDrawing (u := P.signs ++ u) (w := P.signs ++ w) (φ ⊗ₘ t i) (H i) :=
    fun i => hφ.tensor (ht i) (hH i)
  have hPX := hP.tensor hX
  have hPY := hP.tensor hY
  obtain ⟨hu, hw⟩ := (hHi i₀).signs hPX hPY
  refine ⟨P.signs, reading R (row a) (P.tensor X) a (P.signs ++ u) (RibbonCat.stackHom R f f') ≫
    FreeLinear.single (φ ▷ FT.of u), reading R (P.tensor Y) (row b) (P.signs ++ w) b
      (RibbonCat.stackHom R g' g), fun i => ?_⟩
  have hTi : IsDrawing (T i) (T₃ i) := (((hDi i).of_isDeformableTo hA hB (hT₁ i)).of_isomorphic
    hA hB (Diagram.isomorphic_of_toSurface (hiso i))).of_isDeformableTo hA hB (hT₃ i)
  have e : (T₃ i).toHom R = RibbonCat.stackHom R (RibbonCat.stackHom R f f')
      (RibbonCat.stackHom R ((H i).toHom R) (RibbonCat.stackHom R g' g)) := by
    rw [hTS i, hSH i]
    simp only [RibbonCat.stackHom_assoc]
  rw [← reading_toHom R hA hB hTi, e,
    reading_stackHom R hA hPX hB (signs_row a) hu.symm (signs_row b),
    reading_stackHom R hPX hPY hB hu.symm hw.symm (signs_row b), reading_toHom R hPX hPY (hHi i),
    Category.assoc]
  refine congrArg _ (Eq.trans ?_ (FreeLinear.single_comp_single_assoc _ _ _).symm)
  rw [← MonoidalCategory.tensorHom_def]

end FurtherTheory.HomflySkein

end
