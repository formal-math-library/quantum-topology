/-
The relative dimension of a smooth map on the parts of constant dimensions.
-/
import Canon.ClassicalLanglands.DModule.InverseImage
import Canon.Lemmas.ClassicalLanglands.TopForm.Frame

/-!
# The relative dimension of a smooth map

A smooth map `f : X ⟶ Y` of varieties smooth over a field has, on the part of `X` of dimension `m`
over the part of `Y` of dimension `n`, relative dimension `m - n`, and `n ≤ m`.

## Main results

* `LanglandsSatake.exists_relativeDimension_of_mem_dimensionPairLocus`
* `LanglandsSatake.smoothOfRelativeDimension_dimensionPairLocus`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry ClassicalLanglands TopologicalSpace

universe u

namespace LanglandsSatake

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  [Smooth X.hom] [Smooth f.left]

/-- Near a point of a part of constant dimensions a smooth map has the difference of the
dimensions as relative dimension. -/
theorem exists_relativeDimension_of_mem_dimensionPairLocus {p : ℕ × ℕ} {x : X.left}
    (hx : x ∈ dimensionPairLocus f p) :
    ∃ (n : ℕ) (V : X.left.Opens), x ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f.left) ∧
      p.1 = n + p.2 := by
  obtain ⟨U, hU, V, hV, hxV, e, hf⟩ := Smooth.exists_isStandardSmooth f.left x
  algebraize [(f.left.appLE U V e).hom]
  obtain ⟨ι, σ, hσ, hι, ⟨P⟩⟩ := Algebra.IsStandardSmooth.out (R := Γ(Y.left, U))
    (S := Γ(X.left, V))
  have hn : RingHom.IsStandardSmoothOfRelativeDimension P.dimension (f.left.appLE U V e).hom :=
    P.isStandardSmoothOfRelativeDimension rfl
  have : IsAffine (U : Scheme) := hU
  have : IsAffine (V : Scheme) := hV
  have hres : SmoothOfRelativeDimension P.dimension (f.left.resLE U V e) := by
    rw [HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension P.dimension)]
    exact ((RingHom.locally_respectsIso
      RingHom.isStandardSmoothOfRelativeDimension_respectsIso).arrow_mk_iso_iff
        (arrowResLEAppIso f.left U V e)).mpr
      (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ hn)
  have hg : SmoothOfRelativeDimension P.dimension (V.ι ≫ f.left) := by
    rw [← Scheme.Hom.resLE_comp_ι f.left e]
    exact smoothOfRelativeDimension_comp (n := P.dimension) (m := 0) _ _
  refine ⟨P.dimension, V, hxV, hg, ?_⟩
  obtain ⟨W, hW, hxW⟩ := Opens.mem_sSup.1 hx.2
  change Y.left.Opens at W
  have hW : SmoothOfRelativeDimension p.2 (W.ι ≫ Y.hom) := hW
  let U' : (V : Scheme).Opens := (V.ι ≫ f.left) ⁻¹ᵁ W
  refine dimensionLocus_unique hx.1 (Opens.mem_sSup.2 ⟨V.ι ''ᵁ U', ?_, ⟨⟨x, hxV⟩, hxW, rfl⟩⟩)
  show SmoothOfRelativeDimension (P.dimension + p.2) ((V.ι ''ᵁ U').ι ≫ X.hom)
  have h₁ : SmoothOfRelativeDimension P.dimension ((V.ι ≫ f.left) ∣_ W) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := P.dimension)).of_isPullback
      (isPullback_morphismRestrict (V.ι ≫ f.left) W).flip hg
  have h₂ : (V.ι ''ᵁ U').ι ≫ X.hom =
      (V.ι.isoImage U').inv ≫ ((V.ι ≫ f.left) ∣_ W) ≫ W.ι ≫ Y.hom := by
    rw [← Scheme.Hom.isoImage_inv_ι V.ι U', morphismRestrict_ι_assoc, Category.assoc,
      Category.assoc, Category.assoc, Over.w]
  rw [h₂]
  have h₃ : SmoothOfRelativeDimension (P.dimension + p.2)
      (((V.ι ≫ f.left) ∣_ W) ≫ W.ι ≫ Y.hom) :=
    smoothOfRelativeDimension_comp (n := P.dimension) (m := p.2) _ _
  have h₄ := smoothOfRelativeDimension_comp (n := 0) (m := P.dimension + p.2)
    (V.ι.isoImage U').inv (((V.ι ≫ f.left) ∣_ W) ≫ W.ι ≫ Y.hom)
  rwa [zero_add] at h₄

/-- **A smooth map has, on each part of constant dimensions, their difference as relative
dimension.** -/
theorem smoothOfRelativeDimension_dimensionPairLocus (p : ℕ × ℕ) :
    SmoothOfRelativeDimension (p.1 - p.2) ((dimensionPairLocus f p).ι ≫ f.left) := by
  have hloc : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} (p.1 - p.2)) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} (p.1 - p.2))
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (p.1 - p.2))) inferInstance
  let O := dimensionPairLocus f p
  choose n V hxV hV hn using fun x : (O : Scheme) =>
    exists_relativeDimension_of_mem_dimensionPairLocus f (p := p) x.2
  refine (IsZariskiLocalAtSource.iff_of_iSup_eq_top
    (P := @SmoothOfRelativeDimension.{u} (p.1 - p.2)) (fun x => O.ι ⁻¹ᵁ V x)
    (top_le_iff.1 fun x _ => Opens.mem_iSup.2 ⟨x, hxV x⟩)).2 fun x => ?_
  rw [show p.1 - p.2 = 0 + n x by rw [hn x]; omega]
  have e : (O.ι ⁻¹ᵁ V x).ι ≫ O.ι ≫ f.left = (O.ι ∣_ V x) ≫ (V x).ι ≫ f.left := by
    rw [morphismRestrict_ι_assoc]
  rw [e]
  have := hV x
  exact smoothOfRelativeDimension_comp (n := 0) (m := n x) _ _

/-- A point of a part of constant dimensions has at least the dimension of its image. -/
theorem le_of_mem_dimensionPairLocus {p : ℕ × ℕ} {x : X.left}
    (hx : x ∈ dimensionPairLocus f p) : p.2 ≤ p.1 := by
  obtain ⟨n, -, -, -, h⟩ := exists_relativeDimension_of_mem_dimensionPairLocus f hx
  omega

end LanglandsSatake
