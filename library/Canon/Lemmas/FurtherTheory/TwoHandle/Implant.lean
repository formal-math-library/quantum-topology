/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.ImplantOn

/-!
# Isotopies of a manifold given in coordinates

Let `κ` be coordinates on an open set `V` of a manifold, an injective local diffeomorphism to a
vector space.  An isotopy of the vector space which is the identity outside a compact subset of the
image of `V` gives an isotopy of the manifold which is the identity outside `V`.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.TwoHandle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The image of an open set under a local diffeomorphism to a vector space is open. -/
theorem isOpen_image_coord {V : Set W} (hV : IsOpen V) {κ : W → F}
    (hκ : ∀ x ∈ V, IsLocalDiffeomorphAt I 𝓘(ℝ, F) ∞ κ x) : IsOpen (κ '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨Φ, hxΦ, hΦ⟩ := hκ x hx
  have ho : IsOpen (Φ '' (Φ.source ∩ V)) :=
    Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (Φ.open_source.inter hV)
      inter_subset_left
  refine mem_of_superset (ho.mem_nhds ⟨x, ⟨hxΦ, hx⟩, (hΦ hxΦ).symm⟩) ?_
  rintro _ ⟨y, ⟨hyΦ, hy⟩, rfl⟩
  exact ⟨y, hy, hΦ hyΦ⟩

/-- The points of `V` whose coordinates lie in a compact subset of the image of `V` form a compact
set. -/
theorem isCompact_inter_preimage_coord [Nonempty W] {V : Set W} (hV : IsOpen V) {κ : W → F}
    (hκ : ∀ x ∈ V, IsLocalDiffeomorphAt I 𝓘(ℝ, F) ∞ κ x) (hinj : InjOn κ V) {C : Set F}
    (hC : IsCompact C) (hCV : C ⊆ κ '' V) : IsCompact (V ∩ κ ⁻¹' C) := by
  have h1 : V ∩ κ ⁻¹' C = invFunOn κ V '' C := by
    ext x
    constructor
    · exact fun hx => ⟨κ x, hx.2, hinj.leftInvOn_invFunOn hx.1⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨invFunOn_mem (hCV hp), by rw [mem_preimage, invFunOn_eq (hCV hp)]; exact hp⟩
  rw [h1]
  refine hC.image_of_continuousOn fun p hp => ?_
  obtain ⟨x, hx, rfl⟩ := hCV hp
  exact (Manifold.isLocalDiffeomorphAt_invFunOn hV hinj hx
    (hκ x hx)).contMDiffAt.continuousAt.continuousWithinAt

/-- A bijection which is the identity outside a set `C` preserves every set containing `C`. -/
theorem mem_of_eq_self_off {X : Type*} {C O : Set X} (hCO : C ⊆ O) {f : X → X} (hf : Injective f)
    (hC : ∀ p ∉ C, f p = p) {p : X} (hp : p ∈ O) : f p ∈ O := by
  by_contra h
  have h1 : f p ∉ C := fun h' => h (hCO h')
  exact h (by rwa [hf (hC _ h1)])

/-- **Isotopies in coordinates.**  Let `κ` be coordinates on the open set `V` of the manifold `W`
and `T`, `S` smooth families of mutually inverse maps of the vector space, which are the identity
outside a compact subset of the image of `V`.  There are smooth families `Φ`, `Ψ` of mutually
inverse maps of `W` which are the identity outside `V`, such that `Φ τ` reads as `T (τ, ·)` in the
coordinates. -/
theorem exists_isotopy_of_coord [T2Space W] [Nonempty W] {V : Set W} (hV : IsOpen V) {κ : W → F}
    (hκ : ∀ x ∈ V, IsLocalDiffeomorphAt I 𝓘(ℝ, F) ∞ κ x) (hinj : InjOn κ V) {C : Set F}
    (hC : IsCompact C) (hCV : C ⊆ κ '' V) {T S : ℝ × F → F} (hT : ContDiff ℝ ∞ T)
    (hS : ContDiff ℝ ∞ S) (hST : ∀ τ p, S (τ, T (τ, p)) = p) (hTS : ∀ τ p, T (τ, S (τ, p)) = p)
    (hTC : ∀ τ, ∀ p ∉ C, T (τ, p) = p) :
    ∃ Φ Ψ : ℝ → W → W, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × W => Φ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × W => Ψ p.1 p.2) ∧
      (∀ τ, LeftInverse (Ψ τ) (Φ τ)) ∧ (∀ τ, RightInverse (Ψ τ) (Φ τ)) ∧
      (∀ τ, ∀ x ∉ V, Φ τ x = x) ∧ ∀ τ, ∀ x ∈ V, Φ τ x ∈ V ∧ κ (Φ τ x) = T (τ, κ x) := by
  set q : F → W := invFunOn κ V with hq
  have hqκ : ∀ x ∈ V, q (κ x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  have hqV : ∀ p ∈ κ '' V, q p ∈ V ∧ κ (q p) = p := fun p hp => ⟨invFunOn_mem hp, invFunOn_eq hp⟩
  have hqi : InjOn q (κ '' V) := fun p hp p' hp' h => by
    rw [← (hqV p hp).2, ← (hqV p' hp').2, h]
  have hqd : ∀ p ∈ κ '' V, IsLocalDiffeomorphAt 𝓘(ℝ, F) I ∞ q p := by
    rintro _ ⟨x, hx, rfl⟩
    exact Manifold.isLocalDiffeomorphAt_invFunOn hV hinj hx (hκ x hx)
  have hO : IsOpen (κ '' V) := isOpen_image_coord hV hκ
  have hSC : ∀ τ, ∀ p ∉ C, S (τ, p) = p := fun τ p hp => by
    conv_lhs => rw [← hTC τ p hp]
    exact hST τ p
  have hTi : ∀ τ, Injective fun p => T (τ, p) := fun τ =>
    LeftInverse.injective (g := fun p => S (τ, p)) (hST τ)
  have hSi : ∀ τ, Injective fun p => S (τ, p) := fun τ =>
    LeftInverse.injective (g := fun p => T (τ, p)) (hTS τ)
  have hTO : ∀ τ, ∀ p ∈ κ '' V, T (τ, p) ∈ κ '' V := fun τ p hp =>
    mem_of_eq_self_off hCV (hTi τ) (hTC τ) hp
  have hSO : ∀ τ, ∀ p ∈ κ '' V, S (τ, p) ∈ κ '' V := fun τ p hp =>
    mem_of_eq_self_off hCV (hSi τ) (hSC τ) hp
  -- the implanted maps in coordinates
  have himg : q '' (κ '' V) = V := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (hqV p hp).1
    · exact fun hx => ⟨κ x, ⟨x, hx, rfl⟩, hqκ x hx⟩
  have hin : ∀ h : F → F, ∀ x ∈ V, Manifold.implantOn q (κ '' V) h x = q (h (κ x)) := by
    intro h x hx
    conv_lhs => rw [← hqκ x hx]
    exact Manifold.implantOn_apply hqi h ⟨x, hx, rfl⟩
  have hout : ∀ h : F → F, ∀ x ∉ V, Manifold.implantOn q (κ '' V) h x = x := fun h x hx =>
    Manifold.implantOn_of_notMem h (by rwa [himg])
  have hinv : ∀ h h' : F → F, (∀ p, h' (h p) = p) → (∀ p ∈ κ '' V, h p ∈ κ '' V) →
      LeftInverse (Manifold.implantOn q (κ '' V) h') (Manifold.implantOn q (κ '' V) h) := by
    intro h h' hh' hh x
    by_cases hx : x ∈ V
    · have h1 := hqV _ (hh _ ⟨x, hx, rfl⟩)
      rw [hin h x hx, hin h' _ h1.1, h1.2, hh', hqκ x hx]
    · rw [hout h x hx, hout h' x hx]
  refine ⟨fun τ => Manifold.implantOn q (κ '' V) fun p => T (τ, p),
    fun τ => Manifold.implantOn q (κ '' V) fun p => S (τ, p),
    Manifold.contMDiff_implantOn hO hqd hqi hC hCV hT hTC hTO,
    Manifold.contMDiff_implantOn hO hqd hqi hC hCV hS hSC hSO,
    fun τ => hinv _ _ (hST τ) (hTO τ), fun τ => hinv _ _ (hTS τ) (hSO τ),
    fun τ x hx => hout _ x hx, fun τ x hx => ?_⟩
  have h1 := hqV _ (hTO τ _ ⟨x, hx, rfl⟩)
  simp only [hin _ x hx]
  exact h1

end FurtherTheory.TwoHandle
