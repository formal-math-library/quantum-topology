/-
Finitely many cells of a connected four-manifold lie in one ball.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Skeleton
import Canon.Lemmas.HandleCalculus.StandardBalls
import Canon.Lemmas.Manifold.MovePoints

/-!
# One ball for finitely many cells

The tubes of finitely many disjoint cells of a connected closed four-manifold are shrunk to small
balls, and these are moved into one ball.  So all points of a triangulated manifold outside a
neighbourhood of its 3-skeleton lie in one ball.

## Main results

* `HandleCalculus.Gompf.exists_isBall_of_finite`: one ball for finitely many tubes.
* `HandleCalculus.Gompf.exists_isBall_skeleton`: one ball for all that is left of the 4-simplices.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (ClosedFour)
open EulerVect (carrier mem_simplex_iff_carrier_subset)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {N : ClosedFour} {k l : ℕ}

/-- A tube is shrunk into a neighbourhood of its centre by a diffeomorphism which fixes the points
outside the tube. -/
theorem IsCellTube.exists_shrink {φ : CellModel k l → N.carrier} (hφ : IsCellTube N φ)
    {V : Set N.carrier} (hV : IsOpen V) (h0 : φ 0 ∈ V) :
    ∃ S : N.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ N.carrier, N.orientation.Preserves N.orientation S ∧
      (∀ x ∉ range φ, S x = x) ∧ ∀ p, ‖p‖ ≤ 1 → S (φ p) ∈ V ∩ range φ := by
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1
    (hV.preimage hφ.isLocalDiffeomorph.contMDiff.continuous) 0 h0
  obtain ⟨ε, hε, hε1, hεr⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε < r :=
    ⟨min 1 (r / 2), by positivity, min_le_left _ _, (min_le_right _ _).trans_lt (half_lt_self hr)⟩
  let F : ℝ × CellModel k l → N.carrier := fun q => φ ((1 - q.1 * (1 - ε)) • q.2)
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 - t * (1 - ε) := fun t ht => by
    nlinarith [ht.1, ht.2, mul_le_of_le_one_left (sub_nonneg.2 hε1) ht.2]
  have hF : ContMDiff (𝓘(ℝ).prod ((𝓡 k).prod (𝓡 l))) (𝓡∂ 4) ∞ F := by
    refine hφ.isLocalDiffeomorph.contMDiff.comp (g := φ) ?_
    have hc : ContMDiff (𝓘(ℝ).prod ((𝓡 k).prod (𝓡 l))) 𝓘(ℝ) ∞
        fun q : ℝ × CellModel k l => 1 - q.1 * (1 - ε) :=
      contMDiff_const.sub (contMDiff_fst.mul contMDiff_const)
    exact (hc.smul (contMDiff_fst.comp contMDiff_snd)).prodMk
      (hc.smul (contMDiff_snd.comp contMDiff_snd))
  have hd : ∀ c : ℝ, 0 < c → IsLocalDiffeomorph ((𝓡 k).prod (𝓡 l)) ((𝓡 k).prod (𝓡 l)) ∞
      fun p : CellModel k l => c • p := fun c hc p => by
    have h : ∀ n, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ fun x : EuclideanSpace ℝ (Fin n) => c • x :=
      fun n =>
        (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')).toDiffeomorph.isLocalDiffeomorph
    exact (h k p.1).prodMap (h l p.2)
  obtain ⟨Φ, σ, hΦ, -, hσ0, hσ1, -, hΦF⟩ := Wall.exists_ambientIsotopy_of_family (F := F)
    isOpen_univ hF.contMDiffOn (isCompact_closedBall (0 : CellModel k l) 1) (subset_univ _)
    (fun t ht p _ p' _ h => smul_right_injective _ (hpos t ht).ne' (hφ.injective h))
    (fun t ht p _ => (((hd _ (hpos t ht) p).comp _ _
      (hφ.isLocalDiffeomorph _)).mfderivToContinuousLinearEquiv (by simp)).injective)
    hφ.isOpen_range fun t _ p _ => mem_range_self _
  refine ⟨Φ 1, hΦ.preserves 1, fun x hx => hΦ.apply_of_notMem 1 hx, fun p hp => ?_⟩
  have h := hΦF 1 p (mem_closedBall_zero_iff.2 hp)
  simp only [F, hσ1, zero_mul, one_mul, sub_zero, one_smul, sub_sub_cancel] at h
  rw [h]
  refine ⟨hrV (mem_ball_zero_iff.2 ?_), mem_range_self _⟩
  rw [norm_smul, Real.norm_of_nonneg hε.le]
  exact (mul_le_of_le_one_right hε.le hp).trans_lt hεr

/-- Disjoint tubes are shrunk into a neighbourhood of their centres by one diffeomorphism. -/
theorem exists_shrink_of_finite {ι : Type*} [Finite ι] {φ : ι → CellModel k l → N.carrier}
    (hφ : ∀ i, IsCellTube N (φ i)) (hd : Pairwise (Disjoint on fun i => range (φ i)))
    {V : Set N.carrier} (hV : IsOpen V) (h0 : ∀ i, φ i 0 ∈ V) :
    ∃ S : N.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ N.carrier, N.orientation.Preserves N.orientation S ∧
      ∀ i p, ‖p‖ ≤ 1 → S (φ i p) ∈ V := by
  classical
  cases nonempty_fintype ι
  have key : ∀ F : Finset ι, ∃ S : N.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ N.carrier,
      N.orientation.Preserves N.orientation S ∧ (∀ x, (∀ s ∈ F, x ∉ range (φ s)) → S x = x) ∧
        ∀ s ∈ F, ∀ p, ‖p‖ ≤ 1 → S (φ s p) ∈ V ∩ range (φ s) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      exact ⟨.refl (𝓡∂ 4) _ ∞, Manifold.Orientation.Preserves.id _, fun _ _ => rfl, by simp⟩
    | insert s F hs ih =>
      obtain ⟨S, hSo, hS, hSF⟩ := ih
      obtain ⟨S', hSo', hS', hSF'⟩ := (hφ s).exists_shrink hV (h0 s)
      refine ⟨S'.trans S, hSo.comp hSo' (S.mdifferentiable (by simp))
        (S'.mdifferentiable (by simp)), fun x hx => ?_, fun t ht p hp => ?_⟩
      · show S (S' x) = x
        rw [hS' x (hx s (F.mem_insert_self s)), hS x fun t ht => hx t (F.mem_insert_of_mem ht)]
      · show S (S' (φ t p)) ∈ _
        rcases F.mem_insert.1 ht with rfl | ht
        · rw [hS _ fun u hu => disjoint_left.1 (hd (ne_of_mem_of_not_mem hu hs).symm) (hSF' p hp).2]
          exact hSF' p hp
        · rw [hS' _ (disjoint_left.1 (hd (ne_of_mem_of_not_mem ht hs)) (mem_range_self p))]
          exact hSF t ht p hp
  obtain ⟨S, hSo, -, hS⟩ := key Finset.univ
  exact ⟨S, hSo, fun i p hp => (hS i (Finset.mem_univ i) p hp).1⟩

/-- **Finitely many cells of a connected four-manifold lie in one ball.** -/
theorem exists_isBall_of_finite [ConnectedSpace N.carrier] {ι : Type*} [Finite ι]
    {φ : ι → CellModel k l → N.carrier} (hφ : ∀ i, IsCellTube N (φ i))
    (hd : Pairwise (Disjoint on fun i => range (φ i))) :
    ∃ i : EuclideanSpace ℝ (Fin 4) → N.carrier, N.IsBall i ∧
      ∀ s p, ‖p‖ ≤ 1 → φ s p ∈ i '' closedBall 0 (1 / 2) := by
  cases nonempty_fintype ι
  obtain ⟨i₀, h1, h2, h3⟩ := exists_positiveChart N (Classical.arbitrary N.carrier)
  have hV : IsOpen (i₀ '' ball 0 (1 / 2)) := h1.isOpenMap _ isOpen_ball
  -- the centres are moved into the ball
  have hinf : (ball (0 : EuclideanSpace ℝ (Fin 4)) (1 / 2)).Infinite :=
    infinite_of_mem_nhds 0 (ball_mem_nhds _ (by norm_num))
  let e : ι ↪ ball (0 : EuclideanSpace ℝ (Fin 4)) (1 / 2) :=
    ((Fintype.equivFin ι).toEmbedding.trans Fin.valEmbedding).trans hinf.natEmbedding
  obtain ⟨y, hy, hyV⟩ : ∃ y : ι → N.carrier, Injective y ∧ ∀ s, y s ∈ i₀ '' ball 0 (1 / 2) :=
    ⟨fun s => i₀ (e s), h2.comp (Subtype.val_injective.comp e.injective),
      fun s => ⟨e s, (e s).2, rfl⟩⟩
  have hx : Injective fun s => φ s 0 := fun s t h => by_contra fun hst =>
    disjoint_left.1 (hd hst) (mem_range_self 0) ⟨0, h.symm⟩
  obtain ⟨D, hD, hDo, -⟩ := Manifold.exists_diffeomorph_forall_apply_eq (I := 𝓡∂ 4) (by simp)
    (fun x => Wall.isInteriorPoint x) hx hy
  -- the tubes are shrunk
  obtain ⟨S, hSo, hS⟩ := exists_shrink_of_finite hφ hd (hV.preimage D.continuous)
    fun s => show D (φ s 0) ∈ _ from hD s ▸ hyV s
  have hSD := (hDo N.orientation).comp hSo (D.mdifferentiable (by simp))
    (S.mdifferentiable (by simp))
  refine ⟨(S.trans D).symm ∘ i₀, ⟨fun v => (h1 v).comp _ _ ((S.trans D).symm.isLocalDiffeomorph _),
    (S.trans D).symm.injective.comp h2, fun v => ?_⟩, fun s p hp => ?_⟩
  · exact (Manifold.Orientation.Preserves.diffeomorph_symm (f := S.trans D) hSD _).comp (h3 v)
      ((S.trans D).symm.mdifferentiable (by simp) _) ((h1 v).mdifferentiableAt (by simp))
  · obtain ⟨v, hv, h⟩ := hS s p hp
    exact ⟨v, ball_subset_closedBall hv, (S.trans D).symm_apply_eq.2 h⟩

/-- **One ball for the 4-simplices.**  All points of a connected triangulated four-manifold outside
a neighbourhood of the 3-skeleton lie in one ball. -/
theorem exists_isBall_skeleton [ConnectedSpace N.carrier] {T : TriangulationB N.carrier}
    (hT : T.IsOfClass (𝓡∂ 4) ∞) {O : Set N.carrier} (hO : IsOpen O) (h : skeleton T 4 ⊆ O) :
    ∃ i : EuclideanSpace ℝ (Fin 4) → N.carrier, N.IsBall i ∧ Oᶜ ⊆ i '' closedBall 0 (1 / 2) := by
  have h0 : ∀ s : T.Simplex 4, ∃ φ : CellModel 4 0 → N.carrier, IsCellTube N φ ∧
      (∀ p, s.1 ⊆ carrier T (φ p)) ∧ T.simplex s.1 ⊆ O ∪ φ '' {p | ‖p.1‖ < 1 ∧ p.2 = 0} := fun s =>
    let ⟨φ, h1, h2, _, h3, _⟩ := exists_isCellTube_simplex hT s (add_zero 4) hO fun x hx =>
      h (Nat.le_of_lt_succ ((Finset.card_lt_card hx).trans_eq s.2.2))
    ⟨φ, h1, h2, h3⟩
  choose φ hφ hs hφO using h0
  have h5 : ∀ x, (carrier T x).card ≤ 5 := fun x => (skeleton_five hT).superset (mem_univ x)
  have heq : ∀ s p, s.1 = carrier T (φ s p) := fun s p =>
    Finset.eq_of_subset_of_card_le (hs s p) ((h5 _).trans_eq s.2.2.symm)
  obtain ⟨i, hi, hiφ⟩ := exists_isBall_of_finite hφ fun s t hst => disjoint_left.2 (by
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact hst (Subtype.ext ((heq s p).trans (hq ▸ (heq t q).symm))))
  refine ⟨i, hi, fun x hx => ?_⟩
  have hx4 : (carrier T x).card = 5 := (h5 x).antisymm
    (Nat.succ_le_of_lt (not_le.1 fun h' => hx (h h')))
  obtain ⟨p, hp, hpx⟩ := (hφO ⟨carrier T x, EulerVect.carrier_mem_faces x, hx4⟩
    (mem_simplex_iff_carrier_subset.2 Subset.rfl)).resolve_left hx
  exact hpx ▸ hiφ _ p (max_le hp.1.le (by simp [hp.2]))

end HandleCalculus.Gompf
