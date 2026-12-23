import Canon.Lemmas.ClassicalLanglands.SixOperations.FibreChartExists

/-!
# Charts adapted to a smooth morphism of varying relative dimension

Near every point a smooth morphism is standard smooth on affine opens, of some relative dimension,
so over a part of the target with coordinates it has a chart of that dimension.

## Main results

* `LanglandsSatake.exists_fibreChart_of_isStandardSmooth`
* `LanglandsSatake.exists_fibreChart_of_smooth`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry ClassicalLanglands
  ClassicalLanglands.SixOperations

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) [Smooth Y.hom]

/-- Where a morphism is standard smooth of relative dimension `d` on affine opens, it has charts
of that dimension. -/
theorem exists_fibreChart_of_isStandardSmooth {U : Y.left.Opens} (hU : IsAffineOpen U)
    {V : X.left.Opens} (hV : IsAffineOpen V) (e : V ≤ f.left ⁻¹ᵁ U) {d : ℕ}
    (hstd : RingHom.IsStandardSmoothOfRelativeDimension d (f.left.appLE U V e).hom) {x : X.left}
    (hxV : x ∈ V) :
    ∃ c : FibreChart f d, x ∈ c.source := by
  obtain ⟨U₀, hyU₀, hU₀, m, ⟨c₀⟩⟩ := exists_isAffineOpen_coordinateSystem Y (f.left x)
  obtain ⟨g, h, hgh, hyg⟩ := exists_basicOpen_le_affine_inter hU₀ hU (f.left x) ⟨hyU₀, e hxV⟩
  let T := Y.left.basicOpen g
  have hTU : T ≤ U := hgh.trans_le (Y.left.basicOpen_le h)
  let s : Γ(X.left, V) := (f.left.appLE U V e).hom h
  have hs : X.left.basicOpen s = V ⊓ f.left ⁻¹ᵁ T := by
    change X.left.basicOpen s = V ⊓ f.left ⁻¹ᵁ Y.left.basicOpen g
    rw [Scheme.basicOpen_appLE, hgh]
  have hle : X.left.basicOpen s ≤ f.left ⁻¹ᵁ T := hs.trans_le inf_le_right
  let := (Y.left.presheaf.map (homOfLE hTU).op).hom.toAlgebra
  have : IsLocalization.Away h Γ(Y.left, T) :=
    hU.isLocalization_of_eq_basicOpen h (homOfLE hTU) hgh
  let := (X.left.presheaf.map (homOfLE (X.left.basicOpen_le s)).op).hom.toAlgebra
  have : IsLocalization.Away s Γ(X.left, X.left.basicOpen s) := hV.isLocalization_basicOpen s
  have hsmooth : RingHom.IsStandardSmoothOfRelativeDimension d
      (f.left.appLE T (X.left.basicOpen s) hle).hom := by
    convert (RingHom.isStandardSmoothOfRelativeDimension_localizationPreserves d).away
      (f.left.appLE U V e).hom h Γ(Y.left, T) Γ(X.left, X.left.basicOpen s) hstd
    refine IsLocalization.ringHom_ext (Submonoid.powers h) (RingHom.ext fun a => ?_)
    rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.Away.map, IsLocalization.map_eq]
    exact congr($((f.left.map_appLE hle (homOfLE hTU).op).trans
      (f.left.appLE_map e (homOfLE (X.left.basicOpen_le s)).op).symm).hom a)
  let := pullAlgebra f hle
  have := pullAlgebra_isScalarTower f hle
  have : Algebra.IsStandardSmoothOfRelativeDimension d Γ(Y.left, T)
      Γ(X.left, X.left.basicOpen s) := hsmooth
  obtain ⟨c', hc'⟩ :=
    (basicOpenCoordinates Y hU₀ g c₀).exists_extend (B := Γ(X.left, X.left.basicOpen s)) d
  exact ⟨⟨X.left.basicOpen s, T, hV.basicOpen s, hU₀.basicOpen g, hle, m,
    basicOpenCoordinates Y hU₀ g c₀, c', hc'⟩, hs.ge ⟨hxV, hyg⟩⟩

/-- Every point of a smooth morphism lies in a chart of the relative dimension there. -/
theorem exists_fibreChart_of_smooth [Smooth f.left] (x : X.left) :
    ∃ (d : ℕ) (c : FibreChart f d), x ∈ c.source := by
  obtain ⟨U, hU, V, hV, hxV, e, hstd⟩ := Smooth.exists_isStandardSmooth f.left x
  let := (f.left.appLE U V e).hom.toAlgebra
  obtain ⟨ι, σ, hι, hσ, ⟨P⟩⟩ :=
    (show Algebra.IsStandardSmooth Γ(Y.left, U) Γ(X.left, V) from hstd).out
  exact ⟨P.dimension, exists_fibreChart_of_isStandardSmooth f hU hV e
    (Algebra.SubmersivePresentation.isStandardSmoothOfRelativeDimension P rfl) hxV⟩

end LanglandsSatake

end
