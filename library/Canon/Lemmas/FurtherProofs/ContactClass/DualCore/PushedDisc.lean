/-
A disc in a handlebody is pushed off the boundary surface.
-/
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Lemmas.Manifold3.HeegaardManifold
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Lemmas.TopManifold.CollarRestriction
import Mathlib.Topology.TietzeExtension

/-!
# Pushing a disc off the boundary

A compact manifold is embedded in itself by pushing its boundary inwards along a collar, except for
a closed part of the boundary.  So a disc in a handlebody with its rim on the boundary surface can
be made to meet the surface in the rim only.

## Main results

* `FurtherProofs.ContactClass.DualCore.exists_pushed_boundary`: pushing the boundary inwards.
* `FurtherProofs.ContactClass.DualCore.exists_pushed_disc`: pushing a disc.
-/

open Set Metric Topology TopManifold
open scoped unitInterval

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

/-- The boundary of a compact manifold is pushed inwards, except for the zeros of a function, and a
closed set off the boundary is not touched. -/
theorem exists_pushed_boundary {X : Type*} [TopologicalSpace X] [CompactSpace X] {n : ℕ}
    [NeZero n] (hX : IsTopologicalManifold n X) (δ : C(X, I)) {C : Set X} (hC : IsClosed C)
    (hCX : Disjoint C (boundary n X)) : ∃ h : C(X, X), Function.Injective h ∧
      (∀ x, h x ∈ boundary n X ↔ x ∈ boundary n X ∧ δ x = 0) ∧
      (∀ x ∈ boundary n X, δ x = 0 → h x = x) ∧ ∀ x, h x ∈ C ↔ x ∈ C := by
  have : T2Space X := hX.t2Space
  obtain ⟨k, hk, hk0, hkX, hop⟩ := exists_boundaryCollar hX
  obtain ⟨a', ha', haC'⟩ := (hk.isCompact_preimage hC.isCompact).exists_forall_le'
    (f := fun p => (p.2 : ℝ)) (by fun_prop) (a := 0) fun p hp =>
      lt_of_le_of_ne p.2.2.1 fun h => disjoint_left.1 hCX hp <| by
        rw [show p = (p.1, 0) from Prod.ext rfl (Subtype.ext h.symm), hk0]
        exact p.1.2
  obtain ⟨a, ha, ha1, haC⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ p, k p ∈ C → a ≤ p.2 :=
    ⟨min a' 1, lt_min ha' one_pos, min_le_right _ _,
      fun p hp => (min_le_left _ _).trans (haC' p hp)⟩
  -- the change of the heights
  have hm (τ s : I) : (τ : ℝ) + s * max 0 (a - τ) / 2 ∈ Icc (0 : ℝ) 1 := by
    have h₁ := le_max_left 0 (a - (τ : ℝ))
    refine ⟨add_nonneg τ.2.1 (div_nonneg (mul_nonneg s.2.1 h₁) zero_le_two), ?_⟩
    rcases max_cases 0 (a - (τ : ℝ)) with h | h <;> nlinarith [τ.2.2, s.2.1, s.2.2]
  let φ : C(I × I, I) := ⟨fun p => ⟨_, hm p.1 p.2⟩, by fun_prop⟩
  have hφ (τ s : I) : (φ (τ, s) : ℝ) = τ + s * max 0 (a - τ) / 2 := rfl
  have hφa (τ s : I) (h : a ≤ τ ∨ a ≤ φ (τ, s)) : φ (τ, s) = τ := by
    refine Subtype.ext ?_
    rw [hφ] at h ⊢
    rcases max_cases 0 (a - (τ : ℝ)) with h' | h'
    · rw [h'.1]
      ring
    · rw [h'.1] at h
      rcases h with h | h <;> nlinarith [s.2.1, s.2.2]
  have hφi (τ τ' s : I) (h : φ (τ, s) = φ (τ', s)) : τ = τ' := by
    refine Subtype.ext ?_
    replace h := congrArg Subtype.val h
    rw [hφ, hφ] at h
    rcases max_cases 0 (a - (τ : ℝ)) with h₁ | h₁ <;>
      rcases max_cases 0 (a - (τ' : ℝ)) with h₂ | h₂ <;> rw [h₁.1, h₂.1] at h <;>
      nlinarith [s.2.1, s.2.2]
  have hφ0 (τ s : I) : φ (τ, s) = 0 ↔ τ = 0 ∧ s = 0 := by
    refine ⟨fun h => ?_, fun ⟨h, h'⟩ => Subtype.ext (by simp [hφ, h, h'])⟩
    replace h : (τ : ℝ) + s * max 0 (a - τ) / 2 = 0 := congrArg Subtype.val h
    have hτ : (τ : ℝ) = 0 := by nlinarith [τ.2.1, s.2.1, le_max_left 0 (a - (τ : ℝ))]
    rw [hτ, sub_zero, max_eq_right ha.le] at h
    exact ⟨Subtype.ext hτ, Subtype.ext (show (s : ℝ) = 0 by nlinarith [s.2.1])⟩
  obtain ⟨G, hGk, hGout⟩ := exists_collarPush_map hk hop φ fun s => hφa 1 s (.inl ha1)
  -- the height of the push as a function on the whole manifold
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extension' hk (⟨fun p => δ p.1, by fun_prop⟩ : C(_, I))
  have hg' (p) : g (k p) = δ p.1 := congrFun hg p
  have hh (y τ) : G (k (y, τ), g (k (y, τ))) = k (y, φ (τ, δ y)) := by rw [hg', hGk]
  refine ⟨G.comp (.prodMk (.id X) g), fun x x' (h : G (x, g x) = G (x', g x')) => ?_,
    fun x => ?_, fun x hx hx0 => ?_, fun x => ?_⟩
  · by_cases hx : x ∈ range k <;> by_cases hx' : x' ∈ range k
    · obtain ⟨⟨y, τ⟩, rfl⟩ := hx
      obtain ⟨⟨y', τ'⟩, rfl⟩ := hx'
      rw [hh, hh] at h
      obtain ⟨rfl, h'⟩ := Prod.mk_inj.1 (hk.injective h)
      rw [hφi _ _ _ h']
    · obtain ⟨⟨y, τ⟩, rfl⟩ := hx
      rw [hh, hGout x' hx'] at h
      exact absurd ⟨_, h⟩ hx'
    · obtain ⟨⟨y', τ'⟩, rfl⟩ := hx'
      rw [hh, hGout x hx] at h
      exact absurd ⟨_, h.symm⟩ hx
    · rwa [hGout x hx, hGout x' hx'] at h
  · change G (x, g x) ∈ boundary n X ↔ _
    by_cases hx : x ∈ range k
    · obtain ⟨⟨y, τ⟩, rfl⟩ := hx
      rw [hh]
      constructor
      · intro h
        obtain ⟨rfl, h'⟩ := (hφ0 _ _).1 (hkX _ _ h)
        rw [hk0]
        exact ⟨y.2, h'⟩
      · rintro ⟨h, h'⟩
        obtain rfl := hkX _ _ h
        rw [hk0] at h'
        rw [(hφ0 _ _).2 ⟨rfl, h'⟩, hk0]
        exact y.2
    · rw [hGout x hx]
      exact ⟨fun h => absurd ⟨_, hk0 ⟨x, h⟩⟩ hx, And.left⟩
  · have := hh ⟨x, hx⟩ 0
    rwa [(hφ0 _ _).2 ⟨rfl, hx0⟩, hk0] at this
  · change G (x, g x) ∈ C ↔ _
    by_cases hx : x ∈ range k
    · obtain ⟨⟨y, τ⟩, rfl⟩ := hx
      rw [hh]
      constructor <;> intro h
      · rwa [hφa τ (δ y) (.inr (haC _ h))] at h
      · rwa [hφa τ (δ y) (.inl (haC _ h))]
    · rw [hGout x hx]

variable {M : Type*} [TopologicalSpace M] [T2Space M] {n : ℕ} {U S : Set M}

/-- A disc in a handlebody is pushed off the boundary surface, except for its rim. -/
theorem exists_pushed_disc (e : U ≃ₜ Manifold3.handlebody n)
    (he : ∀ x : U, (x : M) ∈ S ↔ (e x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody n)) {C : Set M}
    (hC : IsClosed C) (hCS : Disjoint C S) {F : closedBall (0 : ℂ) 1 → M} (hF : IsEmbedding F)
    (hFU : range F ⊆ U) (hFS : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → F z ∈ S) :
    ∃ F' : closedBall (0 : ℂ) 1 → M, IsEmbedding F' ∧ range F' ⊆ U ∧
      (∀ z : closedBall (0 : ℂ) 1, F' z ∈ S ↔ ‖(z : ℂ)‖ = 1) ∧
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → F' z = F z) ∧ ∀ z, F' z ∈ C ↔ F z ∈ C := by
  have : CompactSpace (Manifold3.handlebody n) :=
    isCompact_iff_compactSpace.1 (Manifold3.isCompact_handlebody n)
  have : CompactSpace U := e.symm.compactSpace
  have hX : IsTopologicalManifold 3 U := isTopologicalManifold_of_compactSpace fun x =>
    Manifold3.exists_halfSpaceChart_of_homeomorph_handlebody e x
  have hY (x : U) : x ∈ boundary 3 U ↔ (x : M) ∈ S :=
    (Manifold3.mem_boundary_iff_of_homeomorph_handlebody e x).trans (he x).symm
  have hU (z) : F z ∈ U := hFU (mem_range_self z)
  -- the distance from the rim
  let R : Set (ℂ × ℝ) := (fun z => (e ⟨F z, hU z⟩ : ℂ × ℝ)) '' {z | ‖(z : ℂ)‖ = 1}
  have hR : IsClosed R := by
    have := hF.continuous
    refine IsCompact.isClosed (IsCompact.image (IsClosed.isCompact ?_) (by fun_prop))
    exact isClosed_eq (by fun_prop) continuous_const
  have hR' : R.Nonempty := ⟨_, ⟨1, by simp⟩, by simp, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : C(U, I), ∀ x, δ x = 0 ↔ (e x : ℂ × ℝ) ∈ R := by
    refine ⟨⟨fun x => ⟨min 1 (infDist (e x : ℂ × ℝ) R), le_min zero_le_one infDist_nonneg,
      min_le_left _ _⟩, by have := continuous_infDist_pt R; fun_prop⟩, fun x => ?_⟩
    rw [hR.mem_iff_infDist_zero hR', ← Subtype.coe_inj]
    change min 1 (infDist (e x : ℂ × ℝ) R) = 0 ↔ _
    rcases min_cases 1 (infDist (e x : ℂ × ℝ) R) with h | h <;> rw [h.1]
    exact ⟨fun h' => absurd h' one_ne_zero, fun h' => by linarith⟩
  obtain ⟨h, hinj, hS, hfix, hC'⟩ := exists_pushed_boundary hX δ
    (hC.preimage continuous_subtype_val) (disjoint_left.2 fun x hx hx' =>
      disjoint_left.1 hCS hx ((hY x).1 hx'))
  have hinjF : Function.Injective fun z => (⟨F z, hU z⟩ : U) := fun z z' h =>
    hF.injective (congrArg Subtype.val h)
  have hδF (z) : δ ⟨F z, hU z⟩ = 0 ↔ ‖(z : ℂ)‖ = 1 := by
    rw [hδ]
    refine ⟨?_, fun hz => ⟨z, hz, rfl⟩⟩
    rintro ⟨z', hz', h'⟩
    rwa [← hinjF (e.injective (Subtype.ext h'))]
  have hc := hF.continuous
  refine ⟨fun z => h ⟨F z, hU z⟩, (Continuous.isClosedEmbedding (by fun_prop)
    (Subtype.val_injective.comp (hinj.comp hinjF))).isEmbedding, ?_, fun z => ?_, fun z hz => ?_,
    fun z => hC' _⟩
  · rintro _ ⟨z, rfl⟩
    exact (h _).2
  · rw [← hY, hS, hY, hδF]
    exact and_iff_right_of_imp (hFS z)
  · exact congrArg Subtype.val (hfix _ ((hY _).2 (hFS z hz)) ((hδF z).2 hz))

end FurtherProofs.ContactClass.DualCore

end
