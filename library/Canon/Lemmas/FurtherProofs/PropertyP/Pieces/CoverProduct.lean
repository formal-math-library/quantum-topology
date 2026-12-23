/-
Products of coverings by square roots.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.ProductCover
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Cover

/-!
# Products of coverings by square roots

Let the functions on a product of two spaces be products of functions on the factors.  The products
of the square roots of the latter are square roots, so the product of the coverings of the factors
covers the covering of the product.

## Main definitions

* `FurtherProofs.PropertyP.RootData.restrict`: the functions on a part of the space.
* `FurtherProofs.PropertyP.RootData.prodMap`: the products of the roots.

## Main results

* `FurtherProofs.PropertyP.RootData.isProductCover_prodMap`
* `FurtherProofs.PropertyP.RootData.isProductCover_restrictMap`: open parts of the product.
-/

open Set Function Topology

noncomputable section

namespace FurtherProofs.PropertyP.RootData

variable {ι V W : Type*} [TopologicalSpace V] [TopologicalSpace W] {a : RootData ι (W × V)}
  {b : RootData ι W} {c : RootData ι V}

instance : ContinuousConstSMul (ι → ℤˣ) b.Cover :=
  ⟨fun _ => isClosedEmbedding_val.isInducing.continuous_iff.2
    (continuous_proj.prodMk (continuous_pi fun i => continuous_const.mul (continuous_root i)))⟩

theorem surjective_proj : Surjective b.proj := fun w =>
  ⟨⟨(w, fun i => b.toFun i w ^ (2⁻¹ : ℂ)), fun _ => Complex.cpow_ofNat_inv_pow _ 2⟩, rfl⟩

variable (b) in
/-- The restriction of the functions to a part of the space. -/
def restrict (U : Set W) : RootData ι U where
  toFun i w := b.toFun i w
  continuous_toFun i := (b.continuous_toFun i).comp continuous_subtype_val
  ne_zero i w := b.ne_zero i w

variable {U : Set W}

/-- The covering of the part in the covering of the space. -/
def restrictMap (p : (b.restrict U).Cover) : b.Cover :=
  ⟨((b.restrict U).proj p, fun i => (b.restrict U).root i p), fun i => root_sq i p⟩

theorem isLocalHomeomorph_restrictMap [Finite ι] (hU : IsOpen U) :
    IsLocalHomeomorph (restrictMap : (b.restrict U).Cover → b.Cover) :=
  IsLocalHomeomorph.of_comp (g := b.proj)
    (hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp isLocalHomeomorph_proj)
    isLocalHomeomorph_proj (isClosedEmbedding_val.isInducing.continuous_iff.2
      ((continuous_subtype_val.comp continuous_proj).prodMk (continuous_pi continuous_root)))

variable (h : ∀ i w, a.toFun i w = b.toFun i w.1 * c.toFun i w.2)

/-- The products of the roots. -/
def prodMap (p : c.Cover × b.Cover) : a.Cover :=
  ⟨((b.proj p.2, c.proj p.1), fun i => b.root i p.2 * c.root i p.1), fun i => by
    rw [mul_pow, root_sq, root_sq]
    exact (h i (b.proj p.2, c.proj p.1)).symm⟩

theorem prodMap_smul (g g' : ι → ℤˣ) (p : c.Cover × b.Cover) :
    prodMap h (g • p.1, g' • p.2) = (g * g') • prodMap h p :=
  Cover.ext rfl fun i => by
    show ((g' i : ℤ) : ℂ) * b.root i p.2 * ((g i : ℤ) * c.root i p.1) =
      (((g i * g' i : ℤˣ) : ℤ) : ℂ) * (b.root i p.2 * c.root i p.1)
    push_cast
    ring

/-- **The product of the coverings covers the covering of the product.** -/
theorem isProductCover_prodMap [Finite ι] : IsProductCover (ι → ℤˣ) (prodMap h) univ := by
  have hc : Continuous (prodMap h) := isClosedEmbedding_val.isInducing.continuous_iff.2
    (((continuous_proj.comp continuous_snd).prodMk (continuous_proj.comp continuous_fst)).prodMk
      (continuous_pi fun i => ((continuous_root i).comp continuous_snd).mul
        ((continuous_root i).comp continuous_fst)))
  refine ⟨IsLocalHomeomorph.of_comp (g := a.proj) ?_ isLocalHomeomorph_proj hc,
    eq_univ_of_forall fun p => ?_, prodMap_smul h, fun x y hxy => ?_⟩
  · have h2 : IsLocalHomeomorph (Prod.map b.proj c.proj) := fun p => by
      obtain ⟨e, he, he'⟩ := isLocalHomeomorph_proj p.1
      obtain ⟨f, hf, hf'⟩ := isLocalHomeomorph_proj p.2
      exact ⟨e.prod f, ⟨he, hf⟩, by rw [he', hf']; rfl⟩
    exact h2.comp (Homeomorph.prodComm _ _).isLocalHomeomorph
  · obtain ⟨x, hx⟩ := surjective_proj (b := c) (a.proj p).2
    obtain ⟨y, hy⟩ := surjective_proj (b := b) (a.proj p).1
    obtain ⟨g, hg⟩ := proj_eq_iff.1 (show a.proj (prodMap h (x, y)) = a.proj p from
      Prod.ext hy hx)
    exact ⟨(g • x, (1 : ι → ℤˣ) • y), by rw [← hg, prodMap_smul h g 1 (x, y), mul_one]⟩
  · have h1 : (b.proj x.2, c.proj x.1) = (b.proj y.2, c.proj y.1) := congrArg a.proj hxy
    obtain ⟨g, hg⟩ := proj_eq_iff.1 (Prod.ext_iff.1 h1).2
    obtain ⟨g', hg'⟩ := proj_eq_iff.1 (Prod.ext_iff.1 h1).1
    have h2 : (g * g') • prodMap h x = prodMap h x := by
      rw [← prodMap_smul, hg, hg', hxy]
    refine ⟨g, Prod.ext hg.symm ?_⟩
    rw [← eq_inv_of_mul_eq_one_right (eq_one_of_smul_eq h2)]
    exact hg'.symm

/-- The covering of an open part of the product. -/
theorem isProductCover_restrictMap [Finite ι] (hU : IsOpen U) :
    IsProductCover (ι → ℤˣ) (fun p : c.Cover × (b.restrict U).Cover =>
      prodMap h (p.1, restrictMap p.2)) {p | (a.proj p).1 ∈ U} := by
  have h0 := isProductCover_prodMap h
  have h1 : Injective (restrictMap : (b.restrict U).Cover → b.Cover) := fun p p' hp =>
    Cover.ext (Subtype.ext (congrArg b.proj hp)) fun i => congrArg (b.root i) hp
  refine ⟨h0.isLocalHomeomorph.comp ?_, Subset.antisymm (range_subset_iff.2 fun p =>
    ((b.restrict U).proj p.2).2) fun p hp => ?_, fun g g' p =>
      prodMap_smul h g g' (p.1, restrictMap p.2), fun x y hxy => ?_⟩
  · intro p
    obtain ⟨e, he, he'⟩ := isLocalHomeomorph_restrictMap (b := b) hU p.2
    exact ⟨(OpenPartialHomeomorph.refl _).prod e, ⟨mem_univ _, he⟩, by rw [he']; rfl⟩
  · obtain ⟨⟨x, y⟩, rfl⟩ := h0.range_eq.symm ▸ mem_univ p
    exact ⟨(x, ⟨(⟨b.proj y, hp⟩, fun i => b.root i y), fun i => root_sq i y⟩), rfl⟩
  · obtain ⟨g, hg⟩ := h0.exists_eq _ _ hxy
    have h2 : restrictMap y.2 = restrictMap (g⁻¹ • x.2) := congrArg Prod.snd hg
    exact ⟨g, Prod.ext (congrArg Prod.fst hg :) (h1 h2)⟩

end FurtherProofs.PropertyP.RootData
