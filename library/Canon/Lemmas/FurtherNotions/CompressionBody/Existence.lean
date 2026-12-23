/-
Manifolds with handles in place of a closed set exist.
-/
import Canon.Lemmas.Manifold.DiscreteCopies
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.FurtherNotions.CompressionBody.Attachment

/-!
# Existence of handle attachments

Handles that are embedded disjointly off their axes into the complement of a closed set, the axes
being at the closed set, can be put in its place: the complement and the handles are glued along
open subsets.

## Main results

* `FurtherNotions.exists_isHandleAttachment`.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherNotions

universe u

/-- **Handles can be attached.** -/
theorem exists_isHandleAttachment {W : Type u} [TopologicalSpace W] [T2Space W]
    [ChartedSpace (ModelProd ℂ (EuclideanHalfSpace 1)) W] [IsManifold productModel ∞ W] {ι : Type}
    [Nonempty ι] {K : Set W} (hK : IsClosed K) {q : ι → ℂ × I → W}
    (hqK : ∀ i p, p.1 ≠ 0 → q i p ∉ K)
    (hq : ∀ i p, p.1 ≠ 0 → IsLocalDiffeomorphAt productModel productModel ∞ (q i) p)
    (hqi : ∀ i k p r, p.1 ≠ 0 → r.1 ≠ 0 → q i p = q k r → i = k ∧ p = r)
    (hsep : ∀ i s, ∀ x ∉ K, ∃ A ∈ 𝓝 x, ∃ B ∈ 𝓝 ((0 : ℂ), (s : I)), ∀ p ∈ B, p.1 ≠ 0 → q i p ∉ A) :
    ∃ (M : Type u) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : ChartedSpace (ModelProd ℂ (EuclideanHalfSpace 1)) M) (_ : IsManifold productModel ∞ M)
      (j : W → M) (h : ι → ℂ × I → M), IsHandleAttachment K q j h := by
  classical
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let _ := Manifold.copiesChartedSpace ι (ModelProd ℂ (EuclideanHalfSpace 1)) (ℂ × I)
  have : IsManifold productModel ∞ (ι × (ℂ × I)) := Manifold.isManifold_copies
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let V : TopologicalSpace.Opens W := ⟨Kᶜ, hK.isOpen_compl⟩
  let x₀ : V := ⟨q i₀ (1, 0), hqK i₀ (1, 0) one_ne_zero⟩
  let U : TopologicalSpace.Opens (ι × (ℂ × I)) := ⟨{n | n.2.1 ≠ 0},
    isOpen_ne_fun (continuous_fst.comp continuous_snd) continuous_const⟩
  let g : ι × (ℂ × I) → V := fun n => if h : n.2.1 ≠ 0 then ⟨q n.1 n.2, hqK n.1 n.2 h⟩ else x₀
  have hg : ∀ n : ι × (ℂ × I), n.2.1 ≠ 0 → (g n : W) = q n.1 n.2 := fun n hn => by
    simp only [g, dif_pos hn]
  have hgi : InjOn g U := fun n hn m hm h => by
    have h' := congrArg Subtype.val h
    rw [hg n hn, hg m hm] at h'
    exact Prod.ext (hqi _ _ _ _ hn hm h').1 (hqi _ _ _ _ hn hm h').2
  have hgl : ∀ n ∈ U, IsLocalDiffeomorphAt productModel productModel ∞ g n := by
    rintro ⟨i, p⟩ hn
    have hval : IsLocalDiffeomorphAt productModel productModel ∞ (Subtype.val ∘ g) (i, p) := by
      refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
        (Manifold.isLocalDiffeomorphAt_copy i p) (hq i p hn) ?_
      filter_upwards [(isOpen_ne_fun (continuous_fst (X := ℂ) (Y := I)) continuous_const).mem_nhds
        (show p.1 ≠ 0 from hn)] with r hr
      exact hg (i, r) hr
    exact IsLocalDiffeomorphAt.of_comp_left
      (IsInducing.subtypeVal.continuousAt_iff.2 hval.contMDiffAt.continuousAt)
      (Manifold.isLocalDiffeomorph_subtype_val V _) hval
  obtain ⟨D, hDU, hDV, hDg, hD⟩ :=
    Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt (n := ∞) U g hgi hgl
  have : T2Space D.Space := by
    refine D.t2Space fun n x hn hx => ?_
    obtain ⟨i, w, s⟩ := n
    have hw : w = 0 := by
      by_contra h
      exact hn (by rw [hDU]; exact h)
    subst hw
    obtain ⟨A, hA, B, hB, hAB⟩ := hsep i s x x.2
    obtain ⟨A', hA', hA'o, hxA'⟩ := mem_nhds_iff.1 hA
    obtain ⟨B', hB', hB'o, hB'0⟩ := mem_nhds_iff.1 hB
    refine ⟨{i} ×ˢ B', Subtype.val ⁻¹' A', (isOpen_discrete _).prod hB'o,
      hA'o.preimage continuous_subtype_val, ⟨rfl, hB'0⟩, hxA', ?_⟩
    rintro ⟨k, r⟩ ⟨hk, hr⟩ hrU hmem
    obtain rfl : k = i := hk
    rw [hDU] at hrU
    rw [hDg] at hmem
    have h2 : (g (k, r) : W) ∈ A' := hmem
    rw [hg _ hrU] at h2
    exact hAB r (hB' hr) hrU (hA' h2)
  have : IsManifold productModel ∞ D.Space := Manifold.OpenGluing.isManifold hD
  let j : W → D.Space := fun x => if h : x ∉ K then D.inr ⟨x, h⟩ else D.inr x₀
  have hj : ∀ x (h : x ∉ K), j x = D.inr (⟨x, h⟩ : V) := fun x h => dif_pos h
  refine ⟨D.Space, inferInstance, inferInstance, inferInstance, inferInstance, j,
    fun i p => D.inl (i, p), hK, fun x hx => ?_, fun x hx y hy h => ?_, fun i p => ?_, hqK,
    fun i p hp => ?_, fun i s x hx h => ?_, fun i k s t h => ?_, fun m => ?_⟩
  · refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (Manifold.isLocalDiffeomorph_subtype_val V ⟨x, hx⟩)
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD ⟨x, hx⟩) ?_
    exact Eventually.of_forall fun y => hj y y.2
  · rw [hj x hx, hj y hy] at h
    exact congrArg Subtype.val (D.inr_injective h)
  · exact (Manifold.isLocalDiffeomorphAt_copy i p).comp productModel _
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD (i, p))
  · rw [hj _ (hqK i p hp)]
    refine D.inl_eq_inr_iff.2 ⟨by rw [hDU]; exact hp, ?_⟩
    rw [hDg]
    exact Subtype.ext (hg (i, p) hp)
  · rw [hj x hx] at h
    have := (D.inl_eq_inr_iff.1 h.symm).1
    rw [hDU] at this
    exact this rfl
  · have := D.inl_injective h
    simp only [Prod.mk.injEq, true_and] at this
    exact this
  · obtain ⟨⟨i, w, s⟩ | x, rfl⟩ := D.surjective_proj m
    · by_cases hw : w = 0
      · subst hw
        exact Or.inr ⟨i, s, rfl⟩
      · refine Or.inl ⟨q i (w, s), hqK i (w, s) hw, ?_⟩
        rw [hj _ (hqK i (w, s) hw)]
        refine (D.inl_eq_inr_iff.2 ⟨by rw [hDU]; exact hw, ?_⟩).symm
        rw [hDg]
        exact Subtype.ext (hg (i, w, s) hw)
    · exact Or.inl ⟨x, x.2, hj x x.2⟩

end FurtherNotions

end
