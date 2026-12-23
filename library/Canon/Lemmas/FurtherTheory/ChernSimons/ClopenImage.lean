/-
Diffeomorphisms onto open and closed parts.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.Manifold.LocalDiffeomorphSum

/-!
# Diffeomorphisms onto open and closed parts

An injective local diffeomorphism of a compact manifold into a Hausdorff one is a diffeomorphism
onto its image, which is open and closed.

## Main definitions and results

* `FurtherTheory.clopenImage`, `FurtherTheory.diffeomorphClopenImage`: the image and the
  diffeomorphism onto it.
* `FurtherTheory.isLocalDiffeomorph_inl_inr`: the inclusions into a disjoint union.
* `FurtherTheory.isCompl_clopenImage`: local diffeomorphisms with complementary ranges have
  complementary images.
-/

open Set Function TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {N : Type*} [TopologicalSpace N] [ChartedSpace K N]
  [CompactSpace M] [T2Space N] {f : M → N}

/-- The image of a local diffeomorphism of a compact manifold, open and closed. -/
def clopenImage (hf : IsLocalDiffeomorph I J ∞ f) : Clopens N :=
  ⟨range f, (isCompact_range hf.contMDiff.continuous).isClosed, hf.isOpen_range⟩

/-- An injective local diffeomorphism of a compact manifold into a Hausdorff manifold is a
diffeomorphism onto its image. -/
def diffeomorphClopenImage (hf : IsLocalDiffeomorph I J ∞ f) (hi : Injective f) :
    M ≃ₘ^∞⟮I, J⟯ (clopenImage hf).toOpens :=
  (Manifold.isLocalDiffeomorph_codRestrict_opens hf (clopenImage hf).toOpens
    fun x => ⟨x, rfl⟩).diffeomorphOfBijective
    ⟨fun _ _ h => hi (congrArg Subtype.val h), fun y => y.2.imp fun _ hx => Subtype.ext hx⟩

/-- The diffeomorphism onto the image is the map. -/
@[simp] theorem coe_diffeomorphClopenImage (hf : IsLocalDiffeomorph I J ∞ f) (hi : Injective f)
    (x : M) : (diffeomorphClopenImage hf hi x : N) = f x :=
  rfl

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [CompactSpace M'] {g : M' → N}

/-- Local diffeomorphisms with complementary ranges have complementary images. -/
theorem isCompl_clopenImage (hf : IsLocalDiffeomorph I J ∞ f) (hg : IsLocalDiffeomorph I' J ∞ g)
    (h : IsCompl (range f) (range g)) : IsCompl (clopenImage hf) (clopenImage hg) :=
  ⟨disjoint_iff.2 (SetLike.coe_injective h.inf_eq_bot),
    codisjoint_iff.2 (SetLike.coe_injective h.sup_eq_top)⟩

omit [CompactSpace M] in
/-- The two inclusions into a disjoint union are local diffeomorphisms. -/
theorem isLocalDiffeomorph_inl_inr {L : Type*} [TopologicalSpace L] [ChartedSpace H L] :
    IsLocalDiffeomorph I I ∞ (Sum.inl : M → M ⊕ L) ∧
      IsLocalDiffeomorph I I ∞ (Sum.inr : L → M ⊕ L) :=
  isLocalDiffeomorph_sum_iff.1 (Diffeomorph.refl I (M ⊕ L) ∞).isLocalDiffeomorph

end FurtherTheory
