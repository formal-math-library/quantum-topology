/-
Arcs in the plane: continuous logarithms on them, and the fact that they do not separate.
-/
import Canon.Lemmas.Jordan.Eilenberg

/-!
# Arcs do not separate the plane

A set `A` is *logarithmically trivial* when every continuous nowhere vanishing complex function
on it has a continuous logarithm.  Injective continuous images of compact convex sets, such as
arcs and closed discs, have this property, and a compact subset of the plane with this property
has connected complement.

## Main definitions and statements

* `Jordan.IsLogTrivial`: every continuous nowhere vanishing function has a continuous logarithm.
* `Jordan.isLogTrivial_image`: an injective continuous image of a compact convex set is
  logarithmically trivial.
* `Jordan.IsArc A p q`: the set `A` is an arc from `p` to `q`, an injective continuous image of
  the unit interval.
* `Jordan.IsArc.isPreconnected_compl`: an arc does not separate the plane.
-/

open Set Metric ContinuousLog

namespace Jordan

/-- The inverse of a continuous map that is injective on a compact set is continuous on the
image of that set. -/
theorem continuousOn_invFunOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [Nonempty X] {f : X → Y} {s : Set X} (hs : IsCompact s) (hf : ContinuousOn f s)
    (hinj : InjOn f s) : ContinuousOn (Function.invFunOn f s) (f '' s) := by
  have : CompactSpace s := isCompact_iff_compactSpace.1 hs
  have hcont : Continuous (s.domRestrict f) := continuousOn_iff_continuous_domRestrict.1 hf
  have hemb : Topology.IsClosedEmbedding (s.domRestrict f) :=
    hcont.isClosedEmbedding (injOn_iff_injective.1 hinj)
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨f '' (s ∩ t), ?_, ?_⟩
  · have : f '' (s ∩ t) = s.domRestrict f '' (Subtype.val ⁻¹' t) := by
      ext y
      constructor
      · rintro ⟨x, ⟨hxs, hxt⟩, rfl⟩
        exact ⟨⟨x, hxs⟩, hxt, rfl⟩
      · rintro ⟨⟨x, hxs⟩, hxt, rfl⟩
        exact ⟨x, ⟨hxs, hxt⟩, rfl⟩
    rw [this]
    exact hemb.isClosedMap _ (ht.preimage continuous_subtype_val)
  · ext y
    constructor
    · rintro ⟨hyt, x, hxs, rfl⟩
      have hx : Function.invFunOn f s (f x) = x := hinj.leftInvOn_invFunOn hxs
      rw [mem_preimage, hx] at hyt
      exact ⟨⟨x, ⟨hxs, hyt⟩, rfl⟩, ⟨x, hxs, rfl⟩⟩
    · rintro ⟨⟨x, ⟨hxs, hxt⟩, rfl⟩, hy⟩
      have hx : Function.invFunOn f s (f x) = x := hinj.leftInvOn_invFunOn hxs
      refine ⟨?_, hy⟩
      rw [mem_preimage, hx]
      exact hxt

section LogTrivial

variable {X : Type*} [TopologicalSpace X]

/-- A set is *logarithmically trivial* if every complex function that is continuous and nowhere
zero on it has a continuous logarithm on it. -/
def IsLogTrivial (A : Set X) : Prop :=
  ∀ f : X → ℂ, ContinuousOn f A → (∀ z ∈ A, f z ≠ 0) → HasLogOn f A

/-- An injective continuous image of a compact convex set in a Hausdorff space is
logarithmically trivial. -/
theorem isLogTrivial_image [T2Space X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : IsCompact s) (hconv : Convex ℝ s) {γ : E → X} (hγ : ContinuousOn γ s)
    (hinj : InjOn γ s) : IsLogTrivial (γ '' s) := by
  intro f hf hf0
  have h1 : HasLogOn (fun x => f (γ x)) s :=
    hasLogOn_of_isCompact_convex hs hconv (hf.comp hγ (mapsTo_image γ s))
      fun x hx => hf0 _ (mem_image_of_mem γ hx)
  have h2 : HasLogOn (fun y => f (γ (Function.invFunOn γ s y))) (γ '' s) :=
    HasLogOn.comp h1 (continuousOn_invFunOn hs hγ hinj) (surjOn_image γ s).mapsTo_invFunOn
  refine h2.congr fun y hy => ?_
  rw [Function.invFunOn_eq hy]

/-- A compact logarithmically trivial subset of the plane does not separate the plane. -/
theorem IsLogTrivial.isPreconnected_compl {A : Set ℂ} (hA : IsLogTrivial A) (hc : IsCompact A) :
    IsPreconnected Aᶜ :=
  isPreconnected_compl_of_forall_hasLogOn hc hA

end LogTrivial

section Arc

variable {X : Type*} [TopologicalSpace X]

/-- The set `A` is an *arc* from `p` to `q`: the image of the unit interval under a map that is
continuous and injective on the unit interval, and sends `0` to `p` and `1` to `q`. -/
def IsArc (A : Set X) (p q : X) : Prop :=
  ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ γ '' Icc 0 1 = A ∧ γ 0 = p ∧ γ 1 = q

theorem IsArc.left_mem {A : Set X} {p q : X} (h : IsArc A p q) : p ∈ A := by
  obtain ⟨γ, -, -, rfl, rfl, -⟩ := h
  exact mem_image_of_mem γ (left_mem_Icc.2 zero_le_one)

theorem IsArc.right_mem {A : Set X} {p q : X} (h : IsArc A p q) : q ∈ A := by
  obtain ⟨γ, -, -, rfl, -, rfl⟩ := h
  exact mem_image_of_mem γ (right_mem_Icc.2 zero_le_one)

theorem IsArc.ne {A : Set X} {p q : X} (h : IsArc A p q) : p ≠ q := by
  obtain ⟨γ, -, hinj, -, rfl, rfl⟩ := h
  intro h01
  have := hinj (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) h01
  exact zero_ne_one this

theorem IsArc.isCompact {A : Set X} {p q : X} (h : IsArc A p q) : IsCompact A := by
  obtain ⟨γ, hγ, -, rfl, -, -⟩ := h
  exact isCompact_Icc.image_of_continuousOn hγ

theorem IsArc.isPreconnected {A : Set X} {p q : X} (h : IsArc A p q) : IsPreconnected A := by
  obtain ⟨γ, hγ, -, rfl, -, -⟩ := h
  exact isPreconnected_Icc.image γ hγ

theorem IsArc.isConnected {A : Set X} {p q : X} (h : IsArc A p q) : IsConnected A :=
  ⟨⟨p, h.left_mem⟩, h.isPreconnected⟩

/-- The reversed arc. -/
theorem IsArc.symm {A : Set X} {p q : X} (h : IsArc A p q) : IsArc A q p := by
  obtain ⟨γ, hγ, hinj, rfl, rfl, rfl⟩ := h
  have hmaps : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun t => γ (1 - t), hγ.comp (by fun_prop) hmaps, ?_, ?_, by simp, by simp⟩
  · intro s hs t ht hst
    have := hinj (hmaps hs) (hmaps ht) hst
    linarith
  · ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, hmaps ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, hmaps ht, by simp⟩

/-- The image of a compact interval under a map that is continuous and injective on it is an
arc. -/
theorem IsArc.of_Icc {a b : ℝ} (hab : a < b) {γ : ℝ → X} (hγ : ContinuousOn γ (Icc a b))
    (hinj : InjOn γ (Icc a b)) : IsArc (γ '' Icc a b) (γ a) (γ b) := by
  have hmaps : MapsTo (fun t : ℝ => a + t * (b - a)) (Icc 0 1) (Icc a b) := fun t ht => by
    have h1 : 0 ≤ t * (b - a) := mul_nonneg ht.1 (by linarith)
    have h2 : t * (b - a) ≤ 1 * (b - a) := mul_le_mul_of_nonneg_right ht.2 (by linarith)
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun t => γ (a + t * (b - a)), hγ.comp (by fun_prop) hmaps, ?_, ?_, by simp, by simp⟩
  · intro s hs t ht hst
    have h := hinj (hmaps hs) (hmaps ht) hst
    have hba : b - a ≠ 0 := by linarith
    have : s * (b - a) = t * (b - a) := by linarith
    exact mul_right_cancel₀ hba this
  · ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, hmaps ht, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have hba : 0 < b - a := by linarith
      refine ⟨(u - a) / (b - a), ⟨div_nonneg (by linarith [hu.1]) hba.le, ?_⟩, ?_⟩
      · rw [div_le_one hba]; linarith [hu.2]
      · simp only
        congr 1
        field_simp
        ring

/-- An arc in a Hausdorff space is logarithmically trivial. -/
theorem IsArc.isLogTrivial [T2Space X] {A : Set X} {p q : X} (h : IsArc A p q) :
    IsLogTrivial A := by
  obtain ⟨γ, hγ, hinj, rfl, -, -⟩ := h
  exact isLogTrivial_image isCompact_Icc (convex_Icc 0 1) hγ hinj

/-- **An arc does not separate the plane.** -/
theorem IsArc.isPreconnected_compl {A : Set ℂ} {p q : ℂ} (h : IsArc A p q) :
    IsPreconnected Aᶜ :=
  h.isLogTrivial.isPreconnected_compl h.isCompact

end Arc

end Jordan
