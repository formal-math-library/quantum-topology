/-
Classes of unions of framed links, and bilinear maps out of two skein modules.
-/
import Canon.Lemmas.Skein.ImageClass

/-!
# Unions of images of framed links

Let `j : M → N` be a smooth injective orientation-preserving map of oriented manifolds and `K` a
framed link of `N` outside the range of `j`.  For a framed link `L` of `M` the set `j '' L ∪ K` is
a framed link of `N`.  This file proves that its class in the skein module of `N` depends on `L`
through its isotopy class only and satisfies the two skein relations.

It also gives the universal property of the skein module for functions of two framed links.

## Main results

* `Published2.SkeinUnion.IsSkeinFunction o A f`: the function `f` of framed links is constant on
  isotopy classes and satisfies the two skein relations.
* `Published2.SkeinUnion.isSkeinFunction_union`: this holds for `L ↦ [j '' L ∪ K]`.
* `Published2.SkeinUnion.lift₂`: the bilinear map given by a function of two framed links which has
  these properties in each variable.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.SkeinUnion

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I ∞ M] [IsManifold I₁ ∞ M₁] [IsManifold I' ∞ N]
  {o : Manifold.Orientation I M} {o₁ : Manifold.Orientation I₁ M₁} {o' : Manifold.Orientation I' N}
  {R : Type*} [CommRing R] {A : Rˣ} {P : Type*} [AddCommGroup P] [Module R P]

/-! ### Functions of framed links that satisfy the skein relations -/

/-- The function `f` on the framed links of the oriented manifold `M`, with values in a module, is
constant on isotopy classes and satisfies the two skein relations. -/
def IsSkeinFunction (o : Manifold.Orientation I M) (A : Rˣ) (f : FramedLink I M → P) : Prop :=
  (∀ L L', L.IsotopicB L' → f L = f L') ∧
  (∀ Lp L0 Li, IsSkeinTriple o Lp L0 Li → f Lp = (A : R) • f L0 + ((A⁻¹ : Rˣ) : R) • f Li) ∧
  ∀ L L', IsTrivialUnion o L L' →
    f L' = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • f L)

/-- The bilinear map out of two skein modules given by a function `f` of two framed links which
satisfies the skein relations in each variable. -/
def lift₂ (f : FramedLink I M → FramedLink I₁ M₁ → P) (h : ∀ L₁, IsSkeinFunction o A fun L => f L L₁)
    (h₁ : ∀ L, IsSkeinFunction o₁ A (f L)) :
    SkeinModule o R A →ₗ[R] SkeinModule o₁ R A →ₗ[R] P :=
  SkeinModule.lift o R A
    (fun L => SkeinModule.lift o₁ R A (f L) (h₁ L).1 (h₁ L).2.1 (h₁ L).2.2)
    (fun L L' hL => SkeinModule.hom_ext o₁ R A fun L₁ => by
      simp only [SkeinModule.lift_mk, (h L₁).1 L L' hL])
    (fun Lp L0 Li hL => SkeinModule.hom_ext o₁ R A fun L₁ => by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, SkeinModule.lift_mk,
        (h L₁).2.1 Lp L0 Li hL])
    (fun L L' hL => SkeinModule.hom_ext o₁ R A fun L₁ => by
      simp only [LinearMap.neg_apply, LinearMap.smul_apply, SkeinModule.lift_mk,
        (h L₁).2.2 L L' hL])

/-- The value of the bilinear map at the classes of two framed links. -/
theorem lift₂_mk_mk (f : FramedLink I M → FramedLink I₁ M₁ → P)
    (h : ∀ L₁, IsSkeinFunction o A fun L => f L L₁) (h₁ : ∀ L, IsSkeinFunction o₁ A (f L))
    (L : FramedLink I M) (L₁ : FramedLink I₁ M₁) :
    lift₂ f h h₁ (SkeinModule.mk o R A L) (SkeinModule.mk o₁ R A L₁) = f L L₁ := by
  rw [lift₂, SkeinModule.lift_mk, SkeinModule.lift_mk]

/-! ### Unions of images -/

variable {j : M → N}

/-- The image of a framed link under a smooth injective orientation-preserving map, together with a
framed link outside the range of this map, is swept out by a family of bands. -/
theorem exists_bands_image_union (hj : ContMDiff I I' ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j) {K : FramedLink I' N} (hK : Disjoint (range j) (K : Set N))
    (L : FramedLink I M) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → N), IsBandFamily I' b ∧
      j '' (L : Set M) ∪ (K : Set N) = bandSet b := by
  obtain ⟨m, c, hc, hKc⟩ := K.exists_bands
  have hKc : (K : Set N) = bandSet c := hKc
  rw [hKc]
  exact L.exists_coe_eq_image_union hj hinj ho hc (hKc ▸ hK)

/-- The class of the union of `K` and the image of a framed link `L`, as a function of `L`,
satisfies the skein relations. -/
theorem isSkeinFunction_union (hj : ContMDiff I I' ∞ j) (hinj : Injective j) (ho : o.Preserves o' j)
    {K : FramedLink I' N} (hK : Disjoint (range j) (K : Set N)) {u : FramedLink I M → FramedLink I' N}
    (hu : ∀ L, (u L : Set N) = j '' (L : Set M) ∪ K) :
    IsSkeinFunction o A fun L => SkeinModule.mk o' R A (u L) := by
  obtain ⟨m, c, hc, hKc⟩ := K.exists_bands
  have hKc : (K : Set N) = bandSet c := hKc
  have hK' : Disjoint (range j) (bandSet c) := hKc ▸ hK
  have hu' : ∀ L, (u L : Set N) = j '' (L : Set M) ∪ bandSet c := fun L => hKc ▸ hu L
  exact ⟨fun L L' h => SkeinModule.mk_eq_of_isotopic o' R A
      (FramedLink.IsotopicB.of_image_union hj hinj ho hc hK' h _ _ (hu' L) (hu' L')),
    fun Lp L0 Li h => SkeinModule.mk_skeinTriple o' R A
      (h.of_image_union hj hinj ho hc hK' (hu' Lp) (hu' L0) (hu' Li)),
    fun L L' h => SkeinModule.mk_trivialUnion o' R A
      (h.of_image_union hj hinj ho hK (hu L) (hu L'))⟩

omit [IsManifold I ∞ M] in
/-- If two maps `j : M → N` and `j₁ : M₁ → N` meet in boundary points of `M` only, the image of a
framed link of `M` lies outside the range of `j₁`. -/
theorem disjoint_range_image {M₁ N : Type*} {j : M → N} {j₁ : M₁ → N}
    (hd : ∀ x x₁, j x = j₁ x₁ → x ∈ I.boundary M) (L : FramedLink I M) :
    Disjoint (range j₁) (j '' (L : Set M)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x₁, rfl⟩ ⟨x, hx, h⟩
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  obtain ⟨i, s, t, ht, rfl⟩ : x ∈ bandSet b := hL ▸ (show x ∈ (L : Set M) from hx)
  exact (I.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hb.2.2.2.2 i s t ht) (hd _ _ h)

end Published2.SkeinUnion
