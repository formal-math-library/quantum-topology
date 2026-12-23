/-
An innermost one of several disjoint spheres.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Levels
import Canon.Lemmas.FurtherNotions.AnnularCobordism.RoundSphere
import Canon.Lemmas.FurtherNotions.AnnularCobordism.SpaceLevels

/-!
# Innermost spheres

Let all components of a closed surface in the space `ℂ × ℝ` have genus `0`.  Each of them bounds a
ball, the image of the unit ball under a window, and one of these balls contains no other component:
in a smaller window the surface is the unit sphere.

## Main definitions

* `FurtherNotions.AnnularCobordism.IsClosedSphere S`: the set is a closed surface of genus `0`.

## Main results

* `FurtherNotions.AnnularCobordism.exists_innermost_sphere`
-/

open Set TopologicalSpace Function Filter Topology Module
open scoped ContDiff Manifold

noncomputable section

namespace FurtherNotions.AnnularCobordism

/-- A closed surface of genus `0`. -/
structure IsClosedSphere (S : Set (ℂ × ℝ)) : Prop where
  isCompact : IsCompact S
  isHypersurface : IsHypersurface S
  isOfType : Surface.IsOfType S 0 0 0

/-- Closed surfaces of genus `0` are round in some window. -/
theorem IsClosedSphere.exists_window {S : Set (ℂ × ℝ)} (hS : IsClosedSphere S) :
    ∃ e, IsWindow univ e ∧ e ⁻¹' S = sphere :=
  let ⟨e, he, _, h⟩ := exists_window_sphere hS.isCompact hS.isHypersurface hS.isOfType
  ⟨e, he, h⟩

/-- Windows see closed surfaces of genus `0` as such. -/
theorem IsClosedSphere.preimage {S O : Set (ℂ × ℝ)} {e : ℂ × ℝ → ℂ × ℝ} (hS : IsClosedSphere S)
    (he : IsWindow O e) (hr : S ⊆ range e) : IsClosedSphere (e ⁻¹' S) where
  isCompact := (he.isOpenEmbedding.isInducing.isCompact_preimage_iff hr).2 hS.isCompact
  isHypersurface := hS.isHypersurface.preimage he.contDiff fun x => (he.bijective_fderiv x).2
  isOfType := by
    have h1 : Surjective (S.restrictPreimage e) := fun ⟨y, hy⟩ => by
      obtain ⟨x, rfl⟩ := hr hy
      exact ⟨⟨x, hy⟩, rfl⟩
    exact hS.isOfType.of_homeomorph
      ((he.isOpenEmbedding.restrictPreimage S).toHomeomorphOfSurjective h1).symm

/-- The Euclidean norm of `ℂ × ℝ`. -/
abbrev euclidean : WithLp 2 (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ

/-- The Euclidean norm in coordinates. -/
theorem norm_euclidean_symm (q : ℂ × ℝ) : ‖euclidean.symm q‖ ^ 2 = ‖q.1‖ ^ 2 + q.2 ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp

/-- Embeddings of the Euclidean space are windows. -/
theorem isWindow_euclidean {φ : WithLp 2 (ℂ × ℝ) → WithLp 2 (ℂ × ℝ)} (hφ : ContDiff ℝ ∞ φ)
    (hi : Injective φ) (hd : ∀ x, Bijective (fderiv ℝ φ x)) :
    IsWindow univ (euclidean ∘ φ ∘ euclidean.symm) where
  contDiff := euclidean.contDiff.comp (hφ.comp euclidean.symm.contDiff)
  injective := euclidean.injective.comp (hi.comp euclidean.symm.injective)
  bijective_fderiv q := by
    have h1 : HasFDerivAt (euclidean ∘ φ ∘ euclidean.symm) _ q := euclidean.hasFDerivAt.comp q
      ((hφ.differentiable (by simp) _).hasFDerivAt.comp q euclidean.symm.hasFDerivAt)
    rw [h1.fderiv]
    exact euclidean.bijective.comp ((hd _).comp euclidean.symm.bijective)
  range_subset := subset_univ _

/-- The open unit ball is a window. -/
theorem exists_window_unitBall : ∃ u : ℂ × ℝ → ℂ × ℝ, IsWindow univ u ∧
    range u = {q | ‖q.1‖ ^ 2 + q.2 ^ 2 < 1} := by
  refine ⟨_, isWindow_euclidean (φ := OpenPartialHomeomorph.univBall 0 1)
    OpenPartialHomeomorph.contDiff_univBall (fun x y h => ?_)
    (bijective_fderiv_univBall 0 one_pos).1, ?_⟩
  · exact (OpenPartialHomeomorph.univBall (0 : WithLp 2 (ℂ × ℝ)) 1).injOn (by simp) (by simp) h
  · have h1 : range (OpenPartialHomeomorph.univBall (0 : WithLp 2 (ℂ × ℝ)) 1) =
        Metric.ball 0 1 := by
      rw [← OpenPartialHomeomorph.univBall_target 0 one_pos,
        ← (OpenPartialHomeomorph.univBall (0 : WithLp 2 (ℂ × ℝ)) 1).image_source_eq_target,
        OpenPartialHomeomorph.univBall_source, image_univ]
    rw [← comp_assoc, euclidean.symm.surjective.range_comp, range_comp, h1]
    ext q
    rw [ContinuousLinearEquiv.image_eq_preimage_symm, mem_preimage, mem_ball_zero_iff,
      mem_ofPred_eq, ← norm_euclidean_symm, sq_lt_one_iff₀ (norm_nonneg _)]

/-- **An innermost sphere.**  If the components of a closed surface have genus `0`, then in some
window the surface is the unit sphere, and this is one of the components. -/
theorem exists_innermost_sphere {T : Set (ℂ × ℝ)} (hT : IsHypersurface T) (hc : IsCompact T)
    (hs : ∀ K ∈ pieces T, IsClosedSphere K) (hne : T.Nonempty) :
    ∃ K ∈ pieces T, ∃ e, IsWindow univ e ∧ e ⁻¹' T = sphere ∧ e '' sphere = K := by
  have hfin : finrank ℝ (ℂ × ℝ) = 3 := by
    rw [finrank_prod, Complex.finrank_real_complex, finrank_self]
  have := hT.locallyConnectedSpace hfin hc.isClosed
  have hf := hT.finite_pieces hfin hc
  set B : Set (ℂ × ℝ) := {q | ‖q.1‖ ^ 2 + q.2 ^ 2 < 1}
  have hBs : ∀ q ∈ B, q ∉ sphere := fun q hq hqs => (show _ < _ from hq).ne hqs
  obtain ⟨u, hu, hur⟩ := exists_window_unitBall
  -- a window with no component in the ball
  obtain ⟨K, hK, e, he, heK, hno⟩ : ∃ K ∈ pieces T, ∃ e, IsWindow univ e ∧ e ⁻¹' K = sphere ∧
      ∀ K' ∈ pieces T, ¬K' ⊆ e '' B := by
    obtain ⟨x, hx⟩ := hne
    have hK₀ : connectedComponentIn T x ∈ pieces T := mem_image_of_mem _ hx
    obtain ⟨e₀, he₀, heK₀⟩ := (hs _ hK₀).exists_window
    generalize connectedComponentIn T x = K₀ at hK₀ heK₀
    induction hn : {K' ∈ pieces T | K' ⊆ e₀ '' B}.ncard using Nat.strong_induction_on
      generalizing K₀ e₀ with
    | _ n ih =>
      by_cases h0 : ∀ K' ∈ pieces T, ¬K' ⊆ e₀ '' B
      · exact ⟨K₀, hK₀, e₀, he₀, heK₀, h0⟩
      push Not at h0
      obtain ⟨K₁, hK₁, hKB⟩ := h0
      have hr : range (e₀ ∘ u) = e₀ '' B := by rw [range_comp, hur]
      obtain ⟨e₁, he₁, heK₁⟩ := ((hs K₁ hK₁).preimage (he₀.precomp hu)
        (hr ▸ hKB)).exists_window
      refine ih _ ?_ _ ((he₀.precomp hu).precomp he₁) K₁ hK₁ heK₁ rfl
      rw [← hn]
      refine ncard_lt_ncard ⟨fun K' hK' => ⟨hK'.1, hK'.2.trans ?_⟩, fun h => ?_⟩
        (hf.subset (sep_subset _ _))
      · rw [← hr]
        exact (image_subset_range _ _).trans (range_comp_subset_range _ _)
      · obtain ⟨y, hy⟩ := nonempty_of_mem_pieces hK₁
        obtain ⟨q, hq, rfl⟩ := (h ⟨hK₁, hKB⟩).2 hy
        exact hBs q hq (heK₁.subset hy)
  -- the surface meets the closed ball in the sphere
  set B' : Set (ℂ × ℝ) := {q | ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ 1}
  have hB' : ∀ q, q ∈ B' ↔ euclidean.symm q ∈ Metric.closedBall (0 : WithLp 2 (ℂ × ℝ)) 1 :=
    fun q => by
      rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), norm_euclidean_symm]
      rfl
  have hBB' : B ⊆ B' := fun q hq =>
    show ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ 1 from le_of_lt hq
  have hB'c : IsCompact B' := by
    rw [show B' = euclidean.symm ⁻¹' Metric.closedBall 0 1 from Set.ext hB']
    exact euclidean.symm.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall 0 1)
  have hKT : ∀ q ∈ B', e q ∈ T → q ∈ sphere := fun q hq hqT => by
    by_contra hqs
    have hqB : q ∈ B := lt_of_le_of_ne hq hqs
    refine hno _ (mem_image_of_mem _ hqT : connectedComponentIn T (e q) ∈ pieces T) ?_
    have hd : Disjoint (connectedComponentIn T (e q)) K := by
      obtain ⟨x, hx, rfl⟩ := hK
      refine disjoint_left.2 fun y hy hy' => hqs (heK.subset ?_)
      rw [mem_preimage, connectedComponentIn_eq hy', ← connectedComponentIn_eq hy]
      exact mem_connectedComponentIn hqT
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (he.isOpenEmbedding.isOpenMap B (isOpen_lt (by fun_prop) continuous_const))
      (hB'c.image he.contDiff.continuous).isClosed.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono hBB')) (fun y hy => ?_)
      ⟨e q, mem_connectedComponentIn hqT, mem_image_of_mem e hqB⟩
    by_cases hy' : y ∈ e '' B'
    · obtain ⟨r, hr, rfl⟩ := hy'
      exact Or.inl ⟨r, lt_of_le_of_ne hr fun h => hd.le_bot ⟨hy, heK.superset h⟩, rfl⟩
    · exact Or.inr hy'
  -- shrink the window off the other components
  have hZ : IsClosed (T \ K) := isClosed_sdiff_of_mem_pieces hc.isClosed hK
  have hO : IsOpen ((e ∘ euclidean) ⁻¹' (T \ K)ᶜ) :=
    hZ.isOpen_compl.preimage (he.contDiff.continuous.comp euclidean.continuous)
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_closedBall (0 : WithLp 2 (ℂ × ℝ))
    1).exists_thickening_subset_open hO fun x hx h => by
      have h1 : euclidean x ∈ B' := (hB' _).2 (by rwa [euclidean.symm_apply_apply])
      exact h.2 (heK.superset (hKT _ h1 h.1))
  rw [thickening_closedBall hδ zero_le_one] at hδO
  obtain ⟨v, hv, hvi, hvd, hvr, hv1⟩ := exists_embedding_ball (0 : WithLp 2 (ℂ × ℝ)) one_pos
    (show (1 : ℝ) < δ + 1 by linarith)
  set w := euclidean ∘ v ∘ euclidean.symm
  have hw : IsWindow univ w := isWindow_euclidean hv hvi hvd
  have hw1 : ∀ q ∈ B', w q = q := fun q hq => by
    show euclidean (v (euclidean.symm q)) = q
    rw [hv1 _ ((hB' q).1 hq), euclidean.apply_symm_apply]
  have hsB : sphere ⊆ B' := fun q hq => le_of_eq (show _ = _ from hq)
  have hew : (e ∘ w) ⁻¹' T = sphere := by
    ext q
    constructor
    · intro hq
      have h1 : e (w q) ∈ K := by
        by_contra h2
        exact hδO (hvr (mem_range_self (euclidean.symm q))) ⟨hq, h2⟩
      have h2 : w q ∈ sphere := heK.subset h1
      rwa [← hw.injective (hw1 _ (hsB h2))]
    · intro hq
      show e (w q) ∈ T
      rw [hw1 q (hsB hq)]
      exact subset_of_mem_pieces hK (heK.superset hq)
  refine ⟨K, hK, e ∘ w, he.precomp hw, hew, ?_⟩
  have hsK : (e ∘ w) '' sphere ⊆ K := by
    rintro _ ⟨q, hq, rfl⟩
    show e (w q) ∈ K
    rw [hw1 q (hsB hq)]
    exact heK.superset hq
  refine hsK.antisymm fun y hy => ?_
  have hKr : K ⊆ range (e ∘ w) := by
    have h1 : IsPreconnected K := by
      obtain ⟨x, -, rfl⟩ := hK
      exact isPreconnected_connectedComponentIn
    refine (isPreconnected_iff_subset_of_disjoint.1 h1 (range (e ∘ w)) ((e ∘ w) '' sphere)ᶜ
      (he.precomp hw).isOpenEmbedding.isOpen_range
      (isCompact_sphere.image (he.precomp hw).contDiff.continuous).isClosed.isOpen_compl
      (fun z _ => ?_) ?_).resolve_right fun h => ?_
    · by_cases hz : z ∈ (e ∘ w) '' sphere
      exacts [Or.inl (image_subset_range _ _ hz), Or.inr hz]
    · refine eq_empty_of_forall_notMem fun z ⟨hz, ⟨q, hq⟩, hzs⟩ => hzs ⟨q, ?_, hq⟩
      exact hew.subset (subset_of_mem_pieces hK (hq ▸ hz))
    · obtain ⟨q, hq⟩ := isConnected_sphere.nonempty
      exact h (hsK (mem_image_of_mem _ hq)) (mem_image_of_mem _ hq)
  obtain ⟨q, rfl⟩ := hKr hy
  exact mem_image_of_mem _ (hew.subset (subset_of_mem_pieces hK hy))

end FurtherNotions.AnnularCobordism
