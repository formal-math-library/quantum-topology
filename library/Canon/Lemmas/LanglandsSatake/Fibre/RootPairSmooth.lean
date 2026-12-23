/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.GraphSmooth
import Canon.Lemmas.LanglandsSatake.Fibre.CoprimeGraph
import Canon.Lemmas.LanglandsSatake.Fibre.RootPair

/-!
# The second lattice of a pair of a family is smooth

Reading a lattice in the coordinate of the root is invertible, by the opposite shift.  So the map
`(Γ, V, s) ↦ (Γ ∘ V T(-s), s)` of the second lattices of the pairs of a family is smooth, as the
action of graphs is.

## Main results

* `LanglandsSatake.isIso_rootShift`, `LanglandsSatake.isIso_pairShift`
* `LanglandsSatake.smooth_familyRootPair_second`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian Polynomial

namespace LanglandsSatake

attribute [local simp] prod.lift_fst prod.lift_snd prod.lift_fst_assoc prod.lift_snd_assoc

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {R : Type u} [CommRing R] [Algebra k R] (a : ℕ) (s : R)

/-- **Opposite shifts are inverse.** -/
theorem rootShift_neg : rootShift ρ a s ≫ rootShift ρ a (-s) = 𝟙 _ := by
  refine Limits.prod.hom_ext (latticeAmbient_hom_ext ρ fun j => ?_) ?_
  swap
  · rw [Category.assoc, Category.id_comp, rootShift, rootShift, familyActHom_snd,
      familyActHom_snd]
  simp only [Category.assoc, Category.id_comp]
  refine over_hom_ext_of_points (fun A x => ∃ (_ : Algebra k A)
    (V : Submodule A (ρ.Slots j a → A)), IsPointOf (x ≫ (prod.fst ≫ latticeProj ρ a j).left) V)
    (fun y => ?_) ?_
  · obtain ⟨A, x, hx, hy, i, V, -, hV, -⟩ :=
      exists_nhd_isPointOf (prod.fst ≫ latticeProj ρ a j) (prod.fst ≫ latticeProj ρ a j) y
    exact ⟨A, x, hx, hy, i, V, hV⟩
  rintro A x ⟨i, V, hV⟩
  have hb : x ≫ _ = Spec.map (CommRingCat.ofHom (algebraMap k A)) :=
    (comp_left_comp_hom _ x).symm.trans hV.comp_hom
  obtain ⟨iR, iT, hxs⟩ := exists_algebra_of_point (k := k) (K := R)
    (prod.snd : ρ.latticeAmbient a k ⨯ baseOver k R ⟶ _) hb
  have h₁ := isPointOf_rootShift ρ a s j (x := x) (g := 𝟙 _)
    (by rw [Category.id_comp]; exact hxs) (V := V) (by rw [Category.id_comp]; exact hV)
  rw [Category.id_comp] at h₁
  have h₂ := isPointOf_rootShift ρ a (-s) j (x := x) (g := rootShift ρ a s)
    (by rw [rootShift, familyActHom_snd]; exact hxs) h₁
  have hcancel : (V.comap (slotTranslation ρ a (algebraMap R A (-s)) j).mulVecLin).comap
      (slotTranslation ρ a (algebraMap R A (- -s)) j).mulVecLin = V := by
    rw [← Submodule.comap_comp, ← Matrix.mulVecLin_mul, map_neg _ (-s), slotTranslation_mul_neg,
      Matrix.mulVecLin_one, Submodule.comap_id]
  rw [hcancel] at h₂
  exact h₂.unique hV

/-- Reading in the coordinate of the root is invertible. -/
theorem isIso_rootShift : IsIso (rootShift ρ a s) :=
  ⟨rootShift ρ a (-s), rootShift_neg ρ a s, by simpa using rootShift_neg ρ a (-s)⟩

variable {a} (B : ℕ)

theorem pairShift_neg : pairShift (a := a) ρ s B ≫ pairShift ρ (-s) B = 𝟙 _ := by
  have hs : ∀ t : R, pairShift (a := a) ρ t B ≫ prod.map prod.snd (𝟙 _) =
      prod.map prod.snd (𝟙 _) ≫ rootShift ρ a t := fun t => by
    refine Limits.prod.hom_ext ?_ ?_
    · simp [pairShift]
    · simp [pairShift, rootShift, familyActHom_snd]
  refine Limits.prod.hom_ext (Limits.prod.hom_ext ?_ ?_) ?_
  · simp [pairShift]
  · simp only [Category.assoc, Category.id_comp]
    conv_lhs => arg 2; simp only [pairShift, prod.lift_fst_assoc, prod.lift_snd]
    rw [reassoc_of% hs s, reassoc_of% rootShift_neg ρ a s, prod.map_fst]
  · simp [pairShift]

/-- Shifting the second lattice of a graph and a lattice is invertible. -/
theorem isIso_pairShift : IsIso (pairShift (a := a) ρ s B) :=
  ⟨pairShift ρ (-s) B, pairShift_neg ρ s B, by simpa using pairShift_neg (a := a) ρ (-s) B⟩

/-- **The second lattices of the pairs of a family are smooth** over graphs, lattices and the
parameters. -/
theorem smooth_familyRootPair_second (f : R[X]) (hf : f.Monic) (hfa : f.natDegree = a) :
    Smooth (familyRootPair ρ s B f hf hfa ≫ prod.map prod.snd (𝟙 _)).left := by
  have e : familyPair ρ B f hf hfa ≫ prod.map prod.snd (𝟙 _) =
      prod.map (graphAct ρ a B) (𝟙 (baseOver k R)) := by
    refine Limits.prod.hom_ext ?_ ?_
    · simp [familyPair]
    · simp [familyPair]
  have := isIso_pairShift (a := a) ρ s B
  have := smooth_graphAct ρ a B
  have : Smooth (prod.map (graphAct ρ a B) (𝟙 (baseOver k R))).left :=
    MorphismProperty.of_isPullback (P := @Smooth)
      ((isPullback_prod_map_left (graphAct ρ a B) (baseOver k R)).map (Over.forget _)) this
  rw [familyRootPair, Category.assoc, e, Over.comp_left]
  exact MorphismProperty.comp_mem @Smooth.{u} _ _ (smooth_left_of_isIso _) this

end LanglandsSatake

end
