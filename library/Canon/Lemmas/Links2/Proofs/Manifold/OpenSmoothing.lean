import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.RelativeDiffeomorph

/-!
# Homeomorphic open three-manifolds are diffeomorphic

A homeomorphism of smooth three-manifolds without boundary, compact or not, that is a local
diffeomorphism at each point of a closed set agrees on that set with a diffeomorphism.  It is
corrected in countably many balls, which lie in the source and in the target by turns, so that in
the limit no point of the target is lost.

## Main results

* `Published2.Links.OpenSmoothing.exists_diffeomorph_eqOn_of_motions`: near each point the
  diffeomorphism is the homeomorphism after finitely many motions of balls.
-/

open Set Topology Metric Function
open scoped Manifold ContDiff
open Canon.Smoothing (regularSet)

noncomputable section

namespace Published2.Links.OpenSmoothing

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
  [TopologicalSpace N] [ChartedSpace E3 N]

/-- The inverse of a homeomorphism is regular at the images of the regular points. -/
theorem mem_regularSet_symm (G : M ≃ₜ N) {x : M} (hx : x ∈ regularSet G) :
    G x ∈ regularSet G.symm := by
  obtain ⟨Φ, hΦ, h⟩ := hx
  exact ⟨Φ.symm, h hΦ ▸ Φ.map_source hΦ, fun y hy =>
    G.symm_apply_eq.2 ((Φ.right_inv hy).symm.trans (h (Φ.map_target hy)).symm)⟩

variable [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] {C : (M ≃ₜ N) → Prop}

omit [IsManifold (𝓡 3) ∞ N] [ChartedSpace E3 N] [TopologicalSpace N] in
/-- Countably many parametrised balls cover a manifold with a countable base. -/
theorem exists_countable_balls [SecondCountableTopology M] [Nonempty M] :
    ∃ e : ℕ → E3 → M, (∀ n, IsOpenEmbedding (e n)) ∧
      (∀ n, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e n)) ∧ ∀ x, ∃ n, x ∈ e n '' ball 0 (1 / 2) := by
  choose e he hed he0 using fun x : M => Canon.Smoothing.exists_isOpenEmbedding_apply_zero x
  obtain ⟨s, hs, hcov⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun x => e x '' ball 0 (1 / 2)) fun x =>
      ((he x).isOpenMap _ isOpen_ball).mem_nhds ⟨0, mem_ball_self (by norm_num), he0 x⟩
  obtain ⟨x₀, hx₀, -⟩ := mem_iUnion₂.1 (hcov.ge (mem_univ (Classical.arbitrary M)))
  obtain ⟨a, rfl⟩ := hs.exists_eq_range ⟨x₀, hx₀⟩
  refine ⟨fun n => e (a n), fun n => he _, fun n => hed _, fun x => ?_⟩
  obtain ⟨_, ⟨n, rfl⟩, hx⟩ := mem_iUnion₂.1 (hcov.ge (mem_univ x))
  exact ⟨n, hx⟩

/-- One step of the correction: a ball of the source and one of the target become regular. -/
theorem exists_regular_step [T2Space M] [T2Space N]
    (hC : ∀ (G : M ≃ₜ N) (T : M ≃ₜ M) (e : E3 → M), C G → IsOpenEmbedding e →
      (∀ p ∉ e '' closedBall 0 1, T p = p) → C (T.trans G))
    {e : E3 → M} (he : IsOpenEmbedding e) (hed : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e)
    {f : E3 → N} (hf : IsOpenEmbedding f) (hfd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f)
    {G : M ≃ₜ N} {P : Set M} (hG : C G ∧ IsClosed P ∧ P ⊆ regularSet G) :
    ∃ (G' : M ≃ₜ N) (P' : Set M), (C G' ∧ IsClosed P' ∧ P' ⊆ regularSet G') ∧ P ⊆ P' ∧
      EqOn G' G P ∧ e '' closedBall 0 (1 / 2) ⊆ P' ∧ f '' closedBall 0 (1 / 2) ⊆ G' '' P' := by
  have hhalf : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨T, -, -, -, hT, hTP, hTr⟩ :=
    Canon.Smoothing.exists_regular_union he hed G hG.2.1 hG.2.2 hhalf
  set P₁ := P ∪ e '' closedBall 0 (1 / 2)
  have hP₁ : IsClosed P₁ := hG.2.1.union ((isCompact_closedBall _ _).image he.continuous).isClosed
  set G₁ := T.trans G
  obtain ⟨S, -, -, -, hS, hSP, hSr⟩ := Canon.Smoothing.exists_regular_union hf hfd G₁.symm
    (P := G₁ '' P₁) (G₁.isClosedMap _ hP₁)
    (image_subset_iff.2 fun x hx => mem_regularSet_symm G₁ (hTr hx)) hhalf
  have hfix (y : N) (hy : S y = y) : S.symm y = y := S.symm_apply_eq.2 hy.symm
  set G₂ := G₁.trans S.symm
  have hG₂ (x : M) (hx : x ∈ P₁) : G₂ x = G₁ x := hfix _ (hSP (mem_image_of_mem _ hx))
  have hP₂ (x : M) (hx : x ∈ P₁) : x ∈ G₂ ⁻¹' (G₁ '' P₁ ∪ f '' closedBall 0 (1 / 2)) :=
    .inl ⟨x, hx, (hG₂ x hx).symm⟩
  refine ⟨G₂, G₂ ⁻¹' (G₁ '' P₁ ∪ f '' closedBall 0 (1 / 2)), ⟨?_, ?_, fun x hx => ?_⟩,
    fun x hx => hP₂ x (.inl hx), fun x hx => (hG₂ x (.inl hx)).trans (congrArg G (hTP hx)),
    fun x hx => hP₂ x (.inr hx), ?_⟩
  · have h := hC G₁ (G₂.trans G₁.symm) (G₁.symm ∘ f) (hC G T e hG.1 he hT)
      (G₁.symm.isOpenEmbedding.comp hf) fun p hp => G₁.symm_apply_eq.2 <|
        hfix _ (hS _ fun ⟨v, hv, h⟩ => hp ⟨v, hv, G₁.symm_apply_eq.2 h⟩)
    convert h using 1
    ext x
    simp
  · exact ((G₁.isClosedMap _ hP₁).union
      ((isCompact_closedBall _ _).image hf.continuous).isClosed).preimage G₂.continuous
  · have h := mem_regularSet_symm G₂.symm (hSr hx)
    rwa [G₂.symm_apply_apply] at h
  · rw [image_preimage_eq _ G₂.surjective]
    exact subset_union_right

/-- **Homeomorphic three-manifolds are diffeomorphic.**  Let `C` be a set of homeomorphisms of
smooth three-manifolds which contains with `G` every composite of `G` with a motion of a ball of the
source.  A homeomorphism in `C` that is a local diffeomorphism at each point of a closed set agrees
on this set with a diffeomorphism that near each point is a member of `C`. -/
theorem exists_diffeomorph_eqOn_of_motions [T2Space M] [SecondCountableTopology M]
    (hC : ∀ (G : M ≃ₜ N) (T : M ≃ₜ M) (e : E3 → M), C G → IsOpenEmbedding e →
      (∀ p ∉ e '' closedBall 0 1, T p = p) → C (T.trans G))
    {F : M ≃ₜ N} (hF : C F) {P : Set M} (hP : IsClosed P) (hPr : P ⊆ regularSet F) :
    ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, EqOn Φ F P ∧ ∀ x, ∃ G, C G ∧ Φ =ᶠ[𝓝 x] G := by
  classical
  have : T2Space N := F.symm.isEmbedding.t2Space
  have : SecondCountableTopology N := F.symm.isEmbedding.secondCountableTopology
  rcases isEmpty_or_nonempty M with hM | hM
  · have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ F := fun x => isEmptyElim x
    exact ⟨hloc.diffeomorphOfBijective F.bijective, fun _ _ => rfl, fun x => isEmptyElim x⟩
  have : Nonempty N := hM.map F
  obtain ⟨e, he, hed, hecov⟩ := exists_countable_balls (M := M)
  obtain ⟨f, hf, hfd, hfcov⟩ := exists_countable_balls (M := N)
  choose! g Q hgQ hQ hg heQ hfQ using fun (n : ℕ) (G : M ≃ₜ N) (P : Set M)
    (h : C G ∧ IsClosed P ∧ P ⊆ regularSet G) =>
      exists_regular_step hC (he n) (hed n) (hf n) (hfd n) h
  let s : ℕ → (M ≃ₜ N) × Set M := fun n =>
    Nat.rec (F, P) (fun n p => (g n p.1 p.2, Q n p.1 p.2)) n
  have hs (n : ℕ) : C (s n).1 ∧ IsClosed (s n).2 ∧ (s n).2 ⊆ regularSet (s n).1 := by
    induction n with
    | zero => exact ⟨hF, hP, hPr⟩
    | succ n ih => exact hgQ n _ _ ih
  have hmono {m n : ℕ} (h : m ≤ n) : (s m).2 ⊆ (s n).2 ∧ EqOn (s n).1 (s m).1 (s m).2 := by
    induction n, h using Nat.le_induction with
    | base => exact ⟨Subset.rfl, fun _ _ => rfl⟩
    | succ n _ ih => exact ⟨ih.1.trans (hQ n _ _ (hs n)), fun x hx =>
        (hg n _ _ (hs n) (ih.1 hx)).trans (ih.2 hx)⟩
  have hnhds (x : M) : ∃ n, (s n).2 ∈ 𝓝 x := by
    obtain ⟨n, hn⟩ := hecov x
    exact ⟨n + 1, Filter.mem_of_superset (((he n).isOpenMap _ isOpen_ball).mem_nhds hn)
      ((image_mono ball_subset_closedBall).trans (heQ n _ _ (hs n)))⟩
  choose k hk using hnhds
  let Φ : M → N := fun x => (s (k x)).1 x
  have hΦ {n : ℕ} {x : M} (hx : x ∈ (s n).2) : Φ x = (s n).1 x := by
    rcases le_total (k x) n with h | h
    exacts [((hmono h).2 (mem_of_mem_nhds (hk x))).symm, (hmono h).2 hx]
  have hev (x : M) : Φ =ᶠ[𝓝 x] (s (k x)).1 := Filter.mem_of_superset (hk x) fun y hy => hΦ hy
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ := fun x =>
    ((hs (k x)).2.2 (mem_of_mem_nhds (hk x))).congr_of_eventuallyEq (hev x)
  have hbij : Bijective Φ := by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · have hx := (hmono (le_max_left (k x) (k y))).1 (mem_of_mem_nhds (hk x))
      have hy := (hmono (le_max_right (k x) (k y))).1 (mem_of_mem_nhds (hk y))
      rw [hΦ hx, hΦ hy] at h
      exact (s _).1.injective h
    · obtain ⟨n, hn⟩ := hfcov y
      obtain ⟨x, hx, rfl⟩ := hfQ n _ _ (hs n) (image_mono ball_subset_closedBall hn)
      exact ⟨x, hΦ (n := n + 1) hx⟩
  exact ⟨hloc.diffeomorphOfBijective hbij, fun x hx => hΦ (n := 0) hx,
    fun x => ⟨_, (hs (k x)).1, hev x⟩⟩

end Published2.Links.OpenSmoothing
