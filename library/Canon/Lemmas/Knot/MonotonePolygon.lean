/-
Polygons inscribed in a family of closed curves that are monotone in short windows.
-/
import Canon.Knot.Polygonal
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Inscribed polygons of a locally monotone family of closed curves

Let `G u`, for `u` in a compact space, be closed curves of period `L` in an inner product space,
without double points, continuous in both variables, and suppose that every parameter lies in a
window on which all curves `G u` increase strictly along one direction.  No differentiability is
asked for, so the curves may have corners.  Then all sufficiently fine inscribed polygons are
simple: two edges whose parameters are close are separated by the direction of their window, two
others by the distance that the curves keep from themselves.

* `Knot.exists_forall_injOn_polygonPath_of_monotone`: the inscribed polygons are simple.
* `Knot.exists_forall_path_polygonPath_of_monotone`: hence two fine inscribed polygons with the
  same number of vertices, one at each end of a family over an interval, are joined by a path of
  simple polygons.
-/

open Set

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inner product of a vector with a point of a segment is the affine combination of the
inner products with its ends. -/
theorem inner_lineMap (w a b : E) (s : ℝ) :
    inner ℝ w (AffineMap.lineMap a b s) = inner ℝ w a + s * (inner ℝ w b - inner ℝ w a) := by
  rw [AffineMap.lineMap_apply_module', inner_add_right, inner_smul_right, inner_sub_right]
  ring

/-- An edge between the values at `t` and `t'` stays within the distance that both values keep
from a point. -/
theorem dist_lineMap_le_of_dist_le {a b x : E} {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ha : dist a x ≤ r) (hb : dist b x ≤ r) : dist (AffineMap.lineMap a b s) x ≤ r := by
  have h : AffineMap.lineMap a b s ∈ segment ℝ a b := by
    rw [segment_eq_image_lineMap]
    exact mem_image_of_mem _ hs
  exact Metric.mem_closedBall.1 ((convex_closedBall x r).segment_subset
    (Metric.mem_closedBall.2 ha) (Metric.mem_closedBall.2 hb) h)

/-- **Fine polygons inscribed in locally monotone simple closed curves are simple.**  There is a
mesh `h > 0` such that for every curve of the family every inscribed closed polygon whose
successive parameters increase by at most `h` and go once around is injectively parametrised. -/
theorem exists_forall_injOn_polygonPath_of_monotone {X : Type*} [UniformSpace X] [CompactSpace X]
    {G : X → ℝ → E} {L : ℝ} (hL : 0 < L) (hG : Continuous fun p : X × ℝ => G p.1 p.2)
    (hper : ∀ u, Function.Periodic (G u) L)
    (hinj : ∀ u s t, G u s = G u t → ∃ k : ℤ, s - t = k * L)
    (hwin : ∀ s, ∃ w : E, ∃ ρ > 0, ∀ u,
      StrictMonoOn (fun x => inner ℝ w (G u x)) (Icc (s - ρ) (s + ρ))) :
    ∃ h > 0, ∀ (u : X) (m : ℕ) (t : ℕ → ℝ), t (m + 1) = t 0 + L →
      (∀ i ≤ m, t i < t (i + 1) ∧ t (i + 1) ≤ t i + h) →
      InjOn (polygonPath fun i : Fin (m + 1) => G u (t i)) (univ ×ˢ Ico (0 : ℝ) 1) := by
  classical
  choose w ρ hρ hmono using hwin
  -- all windows of one small radius are monotone
  obtain ⟨η, hη, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := L))
    (c := fun s => Ioo (s - ρ s) (s + ρ s)) (fun _ => isOpen_Ioo)
    (fun x _ => mem_iUnion.2 ⟨x, by constructor <;> linarith [hρ x]⟩)
  have hwin' : ∀ s, ∃ v : E, ∀ u,
      StrictMonoOn (fun x => inner ℝ v (G u x)) (Ioo (s - η) (s + η)) := by
    intro s
    obtain ⟨k, hk⟩ : ∃ k : ℤ, s - k * L ∈ Icc (0 : ℝ) L := by
      refine ⟨toIcoDiv hL 0 s, ?_⟩
      have h := toIcoMod_mem_Ico hL 0 s
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, zero_add] at h
      exact Ico_subset_Icc_self h
    obtain ⟨c, hc⟩ := hleb (s - k * L) hk
    refine ⟨w c, fun u x hx y hy hxy => ?_⟩
    have hmem : ∀ z ∈ Ioo (s - η) (s + η), z - k * L ∈ Icc (c - ρ c) (c + ρ c) := fun z hz =>
      Ioo_subset_Icc_self (hc (by
        rw [Real.ball_eq_Ioo]
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩))
    have h := hmono c u (hmem x hx) (hmem y hy) (by linarith)
    simpa only [(hper u).sub_int_mul_eq] using h
  choose v hv using hwin'
  -- parameters far apart on the circle have images far apart
  set C : Set (X × ℝ × ℝ) :=
    univ ×ˢ (Icc (0 : ℝ) L ×ˢ Icc (η / 2) (L - η / 2)) with hC
  have hCc : IsCompact C := isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  have hDc : ContinuousOn (fun q : X × ℝ × ℝ => dist (G q.1 q.2.1) (G q.1 (q.2.1 + q.2.2))) C :=
    ((hG.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).dist
      (hG.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).add
        (continuous_snd.comp continuous_snd))))).continuousOn
  obtain ⟨ε, hε, hfar⟩ : ∃ ε > 0, ∀ q ∈ C, ε ≤ dist (G q.1 q.2.1) (G q.1 (q.2.1 + q.2.2)) := by
    rcases C.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨q, hq, hmin⟩ := hCc.exists_isMinOn hne hDc
    refine ⟨_, dist_pos.2 fun e => ?_, fun q' hq' => hmin hq'⟩
    obtain ⟨k, hk⟩ := hinj _ _ _ e
    obtain ⟨-, -, hd⟩ : q.1 ∈ univ ∧ q.2.1 ∈ Icc (0 : ℝ) L ∧ q.2.2 ∈ Icc (η / 2) (L - η / 2) := hq
    rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
      nlinarith [hd.2]
    · simp only [Int.cast_zero, zero_mul] at hk
      linarith [hd.1]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      nlinarith [hd.1]
  -- the curves move little over short parameter intervals
  obtain ⟨h₁, hh₁, hclose⟩ : ∃ h₁ > 0, ∀ u s x, |x - s| ≤ h₁ → dist (G u x) (G u s) ≤ ε / 3 := by
    have hU : IsCompact ((univ : Set X) ×ˢ Icc (-1 : ℝ) (L + 1)) :=
      isCompact_univ.prod isCompact_Icc
    have hu := hU.uniformContinuousAt_of_continuousAt _ (fun x _ => hG.continuousAt)
      (Metric.dist_mem_uniformity (show (0 : ℝ) < ε / 3 by positivity))
    obtain ⟨A, hA, B, hB, hsub⟩ := entourageProd_subset hu
    obtain ⟨δ, hδ, hδB⟩ := Metric.mem_uniformity_dist.1 hB
    refine ⟨min 1 (δ / 2), by positivity, fun u s x hx => ?_⟩
    obtain ⟨k, hk⟩ : ∃ k : ℤ, s - k * L ∈ Icc (-1 : ℝ) (L + 1) := by
      refine ⟨toIcoDiv hL 0 s, ?_⟩
      have h := toIcoMod_mem_Ico hL 0 s
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, zero_add] at h
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hd : dist (x - k * L) (s - k * L) < δ := by
      rw [Real.dist_eq, sub_sub_sub_cancel_right]
      linarith [min_le_right (1 : ℝ) (δ / 2)]
    have key := hsub (show ((u, s - k * L), (u, x - k * L)) ∈ entourageProd A B from
      mem_entourageProd.2 ⟨mem_uniformity_of_eq hA rfl, hδB (by rwa [dist_comm])⟩) ⟨trivial, hk⟩
    simp only [mem_ofPred_eq, (hper u).sub_int_mul_eq] at key
    rw [dist_comm]
    exact key.le
  refine ⟨min h₁ (η / 3), by positivity, fun u m t hwrap hstep => ?_⟩
  have hstep₁ : ∀ i ≤ m, |t (i + 1) - t i| ≤ h₁ ∧ t (i + 1) - t i ≤ η / 3 := fun i hi => by
    obtain ⟨a, b⟩ := hstep i hi
    exact ⟨by rw [abs_of_pos (sub_pos.2 a)]; linarith [min_le_left h₁ (η / 3)],
      by linarith [min_le_right h₁ (η / 3)]⟩
  have hlt : ∀ i j, i < j → j ≤ m + 1 → t i < t j := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | rfl
      · exact (ih h (by omega)).trans (hstep j (by omega)).1
      · exact (hstep i (by omega)).1
  have hle : ∀ i j, i ≤ j → j ≤ m + 1 → t i ≤ t j := fun i j hij hj =>
    hij.eq_or_lt.elim (fun e => e ▸ le_rfl) fun h => (hlt i j h hj).le
  -- the next vertex of the last edge is the value one period on
  have hpt : ∀ (i : Fin (m + 1)) (s : ℝ), polygonPath (fun i : Fin (m + 1) => G u (t i)) (i, s) =
      AffineMap.lineMap (G u (t i)) (G u (t ((i : ℕ) + 1))) s := by
    intro i s
    have e : G u (t ((i + 1 : Fin (m + 1)) : ℕ)) = G u (t ((i : ℕ) + 1)) := by
      rw [Fin.val_add_one]
      split_ifs with h
      · rw [h, Fin.val_last, hwrap, hper]
      · rfl
    show AffineMap.lineMap (G u (t i)) (G u (t ((i + 1 : Fin (m + 1)) : ℕ))) s = _
    rw [e]
  -- two meeting edges, the first not after the second
  have main : ∀ i j, i ≤ j → j ≤ m → ∀ s ∈ Ico (0 : ℝ) 1, ∀ s' ∈ Ico (0 : ℝ) 1,
      AffineMap.lineMap (G u (t i)) (G u (t (i + 1))) s =
        AffineMap.lineMap (G u (t j)) (G u (t (j + 1))) s' → i = j ∧ s = s' := by
    intro i j hij hj s hs s' hs' heq
    have hi : i ≤ m := hij.trans hj
    -- heights along a direction
    have hbd : ∀ (z : E) {x y r : ℝ}, r ∈ Ico (0 : ℝ) 1 → inner ℝ z (G u x) < inner ℝ z (G u y) →
        inner ℝ z (G u x) ≤ inner ℝ z (AffineMap.lineMap (G u x) (G u y) r) ∧
          inner ℝ z (AffineMap.lineMap (G u x) (G u y) r) < inner ℝ z (G u y) := by
      intro z x y r hr hxy
      rw [inner_lineMap]
      constructor <;> nlinarith [hr.1, hr.2]
    by_cases hnear : t j - t i < η / 2
    · -- a window about the first edge
      have hmem : ∀ x ∈ Icc (t i) (t (j + 1)), x ∈ Ioo (t i - η) (t i + η) := fun x hx =>
        ⟨by linarith [hx.1], by linarith [hx.2, (hstep₁ j hj).2]⟩
      have hin : ∀ k, i ≤ k → k ≤ j + 1 → t k ∈ Ioo (t i - η) (t i + η) := fun k h h' =>
        hmem _ ⟨hle _ _ h (by omega), hle _ _ h' (by omega)⟩
      have gi : inner ℝ (v (t i)) (G u (t i)) < inner ℝ (v (t i)) (G u (t (i + 1))) :=
        hv (t i) u (hin i le_rfl (by omega)) (hin (i + 1) (by omega) (by omega))
          (hstep i hi).1
      rcases hij.eq_or_lt with rfl | hlt'
      · refine ⟨rfl, ?_⟩
        have := congrArg (inner ℝ (v (t i))) heq
        rw [inner_lineMap, inner_lineMap] at this
        exact mul_right_cancel₀ (sub_pos.2 gi).ne' (by linarith)
      · exfalso
        have gj : inner ℝ (v (t i)) (G u (t j)) < inner ℝ (v (t i)) (G u (t (j + 1))) :=
          hv (t i) u (hin j hij (by omega)) (hin (j + 1) (by omega) le_rfl) (hstep j hj).1
        have gij : inner ℝ (v (t i)) (G u (t (i + 1))) ≤ inner ℝ (v (t i)) (G u (t j)) :=
          (hv (t i) u).monotoneOn (hin _ (by omega) (by omega)) (hin _ hij (by omega))
            (hle _ _ hlt' (by omega))
        have h1 := (hbd _ hs gi).2
        have h2 := (hbd _ hs' gj).1
        rw [heq] at h1
        linarith
    by_cases hwraps : t i + L - t j < η / 2
    · -- a window about the second edge
      exfalso
      have hb : t (j + 1) ≤ t i + L := by
        have h1 := hle (j + 1) (m + 1) (by omega) le_rfl
        have h2 := hle 0 i (by omega) (by omega)
        linarith
      have hmem : ∀ x, t j ≤ x → x ≤ t (i + 1) + L → x ∈ Ioo (t j - η) (t j + η) :=
        fun x h h' => ⟨by linarith, by linarith [(hstep₁ i hi).2]⟩
      have hi₁ := (hstep i hi).1
      have hj₁ := (hstep j hj).1
      have hu := hv (t j) u
      have m₀ := hmem _ le_rfl (by linarith)
      have m₁ := hmem _ hj₁.le (by linarith)
      have m₂ := hmem (t i + L) (by linarith) (by linarith)
      have m₃ := hmem (t (i + 1) + L) (by linarith) le_rfl
      have gj : inner ℝ (v (t j)) (G u (t j)) < inner ℝ (v (t j)) (G u (t (j + 1))) :=
        hu m₀ m₁ hj₁
      have gij : inner ℝ (v (t j)) (G u (t (j + 1))) ≤ inner ℝ (v (t j)) (G u (t i + L)) :=
        hu.monotoneOn m₁ m₂ hb
      have gi : inner ℝ (v (t j)) (G u (t i + L)) < inner ℝ (v (t j)) (G u (t (i + 1) + L)) :=
        hu m₂ m₃ (by linarith)
      rw [hper u (t i)] at gij gi
      rw [hper u (t (i + 1))] at gi
      have h1 := (hbd _ hs gi).1
      have h2 := (hbd _ hs' gj).2
      rw [← heq] at h2
      linarith
    -- far apart
    exfalso
    obtain ⟨k, hk⟩ : ∃ k : ℤ, t i - k * L ∈ Icc (0 : ℝ) L := by
      refine ⟨toIcoDiv hL 0 (t i), ?_⟩
      have h := toIcoMod_mem_Ico hL 0 (t i)
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, zero_add] at h
      exact Ico_subset_Icc_self h
    have hmemC : (u, t i - k * L, t j - t i) ∈ C :=
      ⟨trivial, hk, by constructor <;> linarith⟩
    have h := hfar _ hmemC
    simp only [show t i - k * L + (t j - t i) = t j - k * L by ring,
      (hper u).sub_int_mul_eq] at h
    have e₁ := dist_lineMap_le_of_dist_le (Ico_subset_Icc_self hs)
      (show dist (G u (t i)) (G u (t i)) ≤ ε / 3 by rw [dist_self]; positivity)
      (hclose u (t i) (t (i + 1)) (hstep₁ i hi).1)
    have e₂ := dist_lineMap_le_of_dist_le (Ico_subset_Icc_self hs')
      (show dist (G u (t j)) (G u (t j)) ≤ ε / 3 by rw [dist_self]; positivity)
      (hclose u (t j) (t (j + 1)) (hstep₁ j hj).1)
    rw [heq] at e₁
    linarith [dist_triangle_left (G u (t i)) (G u (t j))
      (AffineMap.lineMap (G u (t j)) (G u (t (j + 1))) s')]
  rintro ⟨i, s⟩ ⟨-, hs⟩ ⟨j, s'⟩ ⟨-, hs'⟩ heq
  rw [hpt, hpt] at heq
  have hi := i.is_le
  have hj := j.is_le
  rcases le_total (i : ℕ) (j : ℕ) with h | h
  · obtain ⟨a, rfl⟩ := main _ _ h hj s hs s' hs' heq
    rw [Fin.ext a]
  · obtain ⟨a, rfl⟩ := main _ _ h hi s' hs' s hs heq.symm
    rw [Fin.ext a]

/-- **Paths of simple polygons.**  For a family of locally monotone simple closed curves over
`[0, 1]` there is a mesh `h > 0` such that any two inscribed polygons of mesh at most `h` with the
same number of vertices, in the curves at `0` and at `1`, are joined by a continuous path of
simple polygons. -/
theorem exists_forall_path_polygonPath_of_monotone {G : ℝ → ℝ → E} {L : ℝ} (hL : 0 < L)
    (hG : Continuous fun p : ℝ × ℝ => G p.1 p.2) (hper : ∀ u, Function.Periodic (G u) L)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, G u s = G u t → ∃ k : ℤ, s - t = k * L)
    (hwin : ∀ s, ∃ w : E, ∃ ρ > 0, ∀ u ∈ Icc (0 : ℝ) 1,
      StrictMonoOn (fun x => inner ℝ w (G u x)) (Icc (s - ρ) (s + ρ))) :
    ∃ h > 0, ∀ (m : ℕ) (t t' : ℕ → ℝ), t (m + 1) = t 0 + L → t' (m + 1) = t' 0 + L →
      (∀ i ≤ m, t i < t (i + 1) ∧ t (i + 1) ≤ t i + h) →
      (∀ i ≤ m, t' i < t' (i + 1) ∧ t' (i + 1) ≤ t' i + h) →
      ∃ V : ℝ → Fin (m + 1) → E, Continuous V ∧
        (∀ u ∈ Icc (0 : ℝ) 1, InjOn (polygonPath (V u)) (univ ×ˢ Ico (0 : ℝ) 1)) ∧
        V 0 = (fun i : Fin (m + 1) => G 0 (t i)) ∧ V 1 = fun i : Fin (m + 1) => G 1 (t' i) := by
  obtain ⟨h, hh, H⟩ := exists_forall_injOn_polygonPath_of_monotone
    (G := fun (u : ↥(Icc (0 : ℝ) 1)) => G u) hL
    (hG.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    (fun u => hper u) (fun u => hinj u u.2) (fun s => by
      obtain ⟨w, ρ, hρ, hw⟩ := hwin s
      exact ⟨w, ρ, hρ, fun u => hw u u.2⟩)
  refine ⟨h, hh, fun m t t' ht ht' hs hs' => ?_⟩
  refine ⟨fun u i => G u ((1 - u) * t i + u * t' i), ?_, fun u hu => ?_, ?_, ?_⟩
  · exact continuous_pi fun i => hG.comp (continuous_id.prodMk
      (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)))
  · refine H ⟨u, hu⟩ m (fun i => (1 - u) * t i + u * t' i)
      (by rw [ht, ht']; ring) fun i hi => ?_
    obtain ⟨a, b⟩ := hs i hi
    obtain ⟨a', b'⟩ := hs' i hi
    obtain ⟨hu0, hu1⟩ := hu
    constructor
    · rcases hu0.eq_or_lt with rfl | hpos
      · linarith
      · nlinarith [mul_lt_mul_of_pos_left a' hpos, mul_le_mul_of_nonneg_left a.le (sub_nonneg.2 hu1)]
    · nlinarith [mul_le_mul_of_nonneg_left b' hu0,
        mul_le_mul_of_nonneg_left b (sub_nonneg.2 hu1)]
  · funext i
    simp
  · funext i
    simp

end Knot
