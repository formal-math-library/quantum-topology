import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.OrderedPaths
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.PairWays
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.StabilisationMotions
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.ClusterLinks
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.LinkInverse
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.ProductLinks
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.ArcLinks
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Points

/-!
# The two arcs of the middle snake as submanifolds of one cluster

Small arcs on the left and on the right of the middle point, over graded submanifolds `A` and `B`
of the symmetric fibre, are moved into one fibre with three close points: the first becomes the
bundle over the arc of the left pair, the second that over the arc of the right pair
(`exists_areJoined_middle`, `eventually_exists_linkedAlong_middle`).  There the Floer cohomology
of the two bundles is that of `A` and `B`.
-/

open Set Filter Function Topology EmbeddedKahler SymplecticKhovanov Braid
open FurtherTheory.SymplecticKhovanov FurtherProofs.SeidelSmith
open scoped ContDiff

namespace SeidelSmith

/-- The fibres do not change when all points are moved together. -/
theorem fibre_add_const (n : ℕ) (μ : Fin (2 * n) → ℂ) (z : ℂ) :
    fibre n (fun k => μ k + z) = fibre n μ := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [fibre]
  have h : ((2 * n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * n ≠ 0)
  have e : ∀ k, μ k + z - (∑ j, (μ j + z)) / (2 * n) = μ k - (∑ j, μ j) / (2 * n) := fun k => by
    have h1 : (2 * n : ℂ) = ((2 * n : ℕ) : ℂ) := by push_cast; rfl
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      h1, add_div, mul_div_cancel_left₀ z h]
    ring
  simp only [fibre, e]

variable {n : ℕ} {i : Fin n}

/-- The symmetric points as seen from the middle of a pair on the left of `-1`, while this point
moves to `1 / 2` and the others come to their places. -/
noncomputable def leftWay (i : Fin n) (s : ℝ) (k : Fin (2 * n)) : ℂ :=
  withPoint i ((-1 + 3 / 2 * s : ℝ) : ℂ) k + ((1 - s) * (3 / 2) : ℝ)

theorem leftWay_zero (hi : i.val + 1 = n) :
    leftWay i 0 = fun k => ((symmetricPoints n k - gap n i : ℝ) : ℂ) := by
  have h1 : gap n i = -(3 / 2) := by
    have : (i.val : ℝ) + 1 = n := by exact_mod_cast hi
    rw [gap, if_pos i.2, ← this]
    ring
  have h2 : ((-1 + 3 / 2 * 0 : ℝ) : ℂ) = -1 := by norm_num
  funext k
  rw [leftWay, h1, h2, withPoint_neg_one hi]
  push_cast
  ring

theorem leftWay_one (i : Fin n) : leftWay i 1 = withPoint i ((1 / 2 : ℝ) : ℂ) := by
  funext k
  rw [leftWay]
  norm_num

theorem contDiff_leftWay (i : Fin n) : ContDiff ℝ ∞ (leftWay i) := by
  refine contDiff_pi.2 fun k => ?_
  exact (contDiff_pi.1 (contDiff_withPoint (i := i) (Complex.ofRealCLM.contDiff.comp
    (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => -1 + 3 / 2 * s))) k).add
      (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => (1 - s) * (3 / 2)))

theorem fibre_leftWay (i : Fin n) (s : ℝ) :
    fibre n (leftWay i s) = fibre n (withPoint i ((-1 + 3 / 2 * s : ℝ) : ℂ)) :=
  fibre_add_const n _ _

/-- The pair lies between the moving point and its left neighbour. -/
theorem leftWay_re_lt (hi : i.val + 1 = n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (k : Fin (2 * n)) :
    if k.val < i.val then (leftWay i s k).re ≤ -1 / 2 else 1 / 2 ≤ (leftWay i s k).re := by
  have h1 : (leftWay i s k).re = (withPoint i ((-1 + 3 / 2 * s : ℝ) : ℂ) k).re +
      (1 - s) * (3 / 2) := by
    rw [leftWay, Complex.add_re, Complex.ofReal_re]
  rw [h1]
  by_cases hk : k.val = i.val
  · rw [withPoint_of_eq hk, Complex.ofReal_re, if_neg (by omega)]
    linarith
  · rw [withPoint_of_ne hk, Complex.ofReal_re]
    have h2 := (i.val : ℝ)
    have h3 : (i.val : ℝ) + 1 = n := by exact_mod_cast hi
    unfold symmetricPoints
    split_ifs with h4 h5 h5
    · have : (k.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h4
      linarith [hs.1]
    · omega
    · omega
    · have : (n : ℝ) ≤ k.val := by exact_mod_cast (by omega : n ≤ k.val)
      linarith [hs.2]

/-- **The ways to three points in the smaller fibre.** -/
theorem exists_areJoined_middle (hi : i.val + 1 = n) (A B : GradedSubmanifold n) :
    ∃ (A' B₁ B' : Set (Slice n)) (a' b₁ b' : Slice n → ℝ),
      AreJoined (fibreVolume n) (fun s => fibre n (withPoint i ((s - 1 : ℝ) : ℂ))) A.carrier
        A.grading A' a' ∧
      AreJoined (fibreVolume n) (fun s => fibre n (leftWay i s)) B.carrier B.grading B₁ b₁ ∧
      AreJoined (fibreVolume n) (fun s => fibre n (withPoint i (((1 - s) / 2 : ℝ) : ℂ))) B₁ b₁
        B' b' ∧
      (∀ y ∈ A' ∩ B', tangent A' y ⊓ tangent B' y = ⊥) ∧
      AreJoined (fibreVolume n) (fun s => fibre n (withPoint i ((s - 1 : ℝ) : ℂ))) B.carrier
        B.grading B' b' := by
  have hn : 1 ≤ n := by omega
  have hw : ∀ s ∈ Icc (0 : ℝ) 1, ((-1 + 3 / 2 * s : ℝ) : ℂ).re ∈ Ioo (-2 : ℝ) 1 := fun s hs => by
    rw [Complex.ofReal_re]
    constructor <;> linarith [hs.1, hs.2]
  have h1 : ((-1 : ℝ) : ℂ) = -1 := by norm_num
  have e0 : withPoint i ((0 - 1 : ℝ) : ℂ) = fun k => (symmetricPoints n k : ℂ) := by
    rw [zero_sub, h1, withPoint_neg_one hi]
  have e1 : withPoint i ((-1 + 3 / 2 * 0 : ℝ) : ℂ) = fun k => (symmetricPoints n k : ℂ) := by
    rw [mul_zero, add_zero, h1, withPoint_neg_one hi]
  have e2 : ((-1 + 3 / 2 * 1 : ℝ) : ℂ) = ((1 - 0) / 2 : ℝ) := by norm_num
  obtain ⟨A', a', hA⟩ := exists_areJoined hn (contDiff_withPoint_left (i := i))
    (fun r hr => injective_withPoint hi (re_sub_one_mem hr)) (L := A.carrier) (a := A.grading)
    (by simpa only [e0] using A.isExactPath) A.isGrading
  have c1 : ContDiff ℝ ∞ fun s : ℝ => withPoint i ((-1 + 3 / 2 * s : ℝ) : ℂ) :=
    contDiff_withPoint (Complex.ofRealCLM.contDiff.comp
      (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => -1 + 3 / 2 * s))
  obtain ⟨B₁, b₁, hB₁⟩ := exists_areJoined hn c1 (fun r hr => injective_withPoint hi (hw r hr))
    (L := B.carrier) (a := B.grading) (by simpa only [e1] using B.isExactPath) B.isGrading
  obtain ⟨B', b', hB, ht⟩ := exists_areJoined_transverse hn (contDiff_withPoint_right (i := i))
    (A := A') (fun r hr => injective_withPoint hi (re_one_sub_mem hr))
    (by simpa only [e2] using (areJoined_right hB₁).1) (areJoined_right hB₁).2 (by
      have h : ((1 - 1 : ℝ) : ℂ) = (((1 - 1) / 2 : ℝ) : ℂ) := by norm_num
      simpa only [h] using (areJoined_right hA).1)
  -- the paths of configurations
  obtain ⟨x, hx⟩ : ∃ x, IsConfigurationOf (fun k => (symmetricPoints n k : ℂ)) x :=
    ⟨_, Complex.ofReal_injective.comp (strictMono_symmetricPoints n).injective, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, IsConfigurationOf (withPoint i 0) y :=
    ⟨_, injective_withPoint hi (by norm_num), rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, IsConfigurationOf (withPoint i ((1 / 2 : ℝ) : ℂ)) z :=
    ⟨_, injective_withPoint hi (by rw [Complex.ofReal_re]; norm_num), rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : Path x y, HasTrace (fun s => withPoint i ((s - 1 : ℝ) : ℂ)) p :=
    exists_hasTrace contDiff_withPoint_left.continuous
      (fun s hs => injective_withPoint hi (re_sub_one_mem hs)) (e0 ▸ hx) (by simpa using hy)
  obtain ⟨q, hq⟩ : ∃ q : Path x z, HasTrace (fun s => withPoint i ((-1 + 3 / 2 * s : ℝ) : ℂ)) q :=
    exists_hasTrace c1.continuous (fun s hs => injective_withPoint hi (hw s hs)) (e1 ▸ hx)
      (by simpa only [e2, sub_zero] using hz)
  obtain ⟨r, hr⟩ : ∃ r : Path z y, HasTrace (fun s => withPoint i (((1 - s) / 2 : ℝ) : ℂ)) r :=
    exists_hasTrace contDiff_withPoint_right.continuous
      (fun s hs => injective_withPoint hi (re_one_sub_mem hs)) (by simpa using hz)
      (by simpa using hy)
  have him : ∀ (w : ℝ) (k : Fin (2 * n)), (withPoint i (w : ℂ) k).im = 0 := fun w k => by
    by_cases hk : k.val = i.val
    · rw [withPoint_of_eq hk, Complex.ofReal_im]
    · rw [withPoint_of_ne hk, Complex.ofReal_im]
  have op := isOrdered_of_im_eq_zero hp contDiff_withPoint_left.continuous.continuousOn
    fun s _ => him _
  have oq := isOrdered_of_im_eq_zero hq c1.continuous.continuousOn fun s _ => him _
  have or := isOrdered_of_im_eq_zero hr contDiff_withPoint_right.continuous.continuousOn
    fun s _ => him _
  refine ⟨A', B₁, B', a', b₁, b', hA, by simpa only [fibre_leftWay] using hB₁, hB, ht,
    ((JoinedAlong.trans ⟨_, q, c1, hq, .refl _, hB₁⟩
      ⟨_, r, contDiff_withPoint_right, hr, .refl _, hB⟩).of_homotopic
        ((oq.trans or).homotopic op)).areJoined hn contDiff_withPoint_left hp (.refl _)⟩

theorem im_insertPair {z : Fin (2 * n) → ℂ} {p q : ℂ} (hz : ∀ k, (z k).im = 0) (hp : p.im = 0)
    (hq : q.im = 0) (k : Fin (2 * (n + 1))) : (insertPair z p q k).im = 0 := by
  unfold insertPair
  split_ifs
  exacts [hz _, hp, hq, hz _]

/-- Increasing points move to increasing points. -/
theorem exists_isOrdered_of_strictMono {m : ℕ} {t t' : Fin m → ℝ} (ht : StrictMono t)
    (ht' : StrictMono t') {x y : UnorderedConfigurationSpace (Fin m) ℂ}
    (hx : IsConfigurationOf (fun k => (t k : ℂ)) x)
    (hy : IsConfigurationOf (fun k => (t' k : ℂ)) y) :
    ∃ p : Path x y, HasTrace (fun s k => ((1 - s) * t k + s * t' k : ℝ)) p ∧ IsOrdered p := by
  have hc : Continuous fun (s : ℝ) (k : Fin m) => (((1 - s) * t k + s * t' k : ℝ) : ℂ) :=
    continuous_pi fun k => Complex.continuous_ofReal.comp (by fun_prop)
  obtain ⟨p, hp⟩ := exists_hasTrace (a := x) (b := y) hc (fun s hs => by
    refine Complex.ofReal_injective.comp (StrictMono.injective fun k l hkl => ?_)
    rcases hs.1.eq_or_lt with rfl | h
    · simpa using ht hkl
    · nlinarith [mul_le_mul_of_nonneg_left (ht hkl).le (sub_nonneg.2 hs.2),
        mul_lt_mul_of_pos_left (ht' hkl) h]) (by simpa using hx) (by simpa using hy)
  exact ⟨p, hp, isOrdered_of_im_eq_zero hp hc.continuousOn fun s _ k => Complex.ofReal_im _⟩

/-- **The ways to three points with a small arc.** -/
theorem eventually_exists_linkedAlong_middle (hi : i.val + 1 = n) {A B : GradedSubmanifold n}
    {L M : GradedSubmanifold (n + 1)} (h : IsArc n A L) (h' : IsArc i.val B M)
    {A' B₁ B' : Set (Slice n)} {a' b₁ b' : Slice n → ℝ}
    (hA : AreJoined (fibreVolume n) (fun s => fibre n (withPoint i ((s - 1 : ℝ) : ℂ))) A.carrier
      A.grading A' a')
    (hB₁ : AreJoined (fibreVolume n) (fun s => fibre n (leftWay i s)) B.carrier B.grading B₁ b₁)
    (hB : AreJoined (fibreVolume n) (fun s => fibre n (withPoint i (((1 - s) / 2 : ℝ) : ℂ))) B₁ b₁
      B' b') :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∃ (x y : UnorderedConfigurationSpace (Fin (2 * (n + 1))) ℂ) (p : Path x y)
      (α : ℝ) (g₀ g₁ : Slice (n + 1) → ℝ),
      IsConfigurationOf (fun k => (symmetricPoints (n + 1) k : ℂ)) x ∧
      IsConfigurationOf (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)) y ∧ IsOrdered p ∧
      LinkedAlong p L.carrier L.grading (clusterSphere i 1 η A') g₀ ∧
      LinkedAlong p M.carrier M.grading (clusterSphere i (-1) η B') g₁ ∧
      (∀ Q ∈ A', |g₀ (clusterCore i η Q) - (a' Q + α)| < 1 / 4) ∧
      ∀ Q ∈ B', |g₁ (clusterCore i η Q) - (b' Q + α)| < 1 / 4 := by
  have hn : 1 ≤ n := by omega
  have hE : ∀ᶠ η : ℝ in 𝓝[>] 0, η ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have hw : ∀ s ∈ Icc (0 : ℝ) 1, ((-1 + 3 / 2 * s : ℝ) : ℂ).re ∈ Ioo (-2 : ℝ) 1 := fun s hs => by
    rw [Complex.ofReal_re]
    constructor <;> linarith [hs.1, hs.2]
  have hl : ∀ s ∈ Icc (0 : ℝ) 1, Injective (leftWay i s) ∧ ∀ k, leftWay i s k ≠ 0 := fun s hs =>
    ⟨fun k l e => injective_withPoint hi (hw s hs) (add_right_cancel e), fun k e => by
      have := leftWay_re_lt hi hs k
      rw [e, Complex.zero_re] at this
      split_ifs at this <;> linarith⟩
  filter_upwards [hE, h, h', eventually_linkedAlong_left i hi hA,
    eventually_linkedAlong_insertPair hn (contDiff_leftWay i) hl hB₁,
    eventually_linkedAlong_right i hi hB] with η hη s1 s2 s3 s4 s5
  have hT := strictMono_insertPair (n := n) (η := η) ⟨hη.1, by linarith [hη.2]⟩
  have hx' : IsConfigurationOf (fun k => ((insertPair (symmetricPoints n) (-η) η k : ℝ) : ℂ))
      (UnorderedConfigurationSpace.mk ⟨_, Complex.ofReal_injective.comp hT.injective⟩) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ := exists_motion_of_braid (t := fun k : Fin n => (k.val : ℝ) - n)
    (fun k l h => by
      have : (k.val : ℝ) < l.val := by exact_mod_cast h
      simpa using this) (1 : BraidGroup n)⁻¹
  obtain ⟨y, z, -, -, r, -, r', hy, -, -, hr, -, hr'⟩ :=
    exists_hasTrace_insertPair true hi hδ hη hx'
  obtain ⟨x, hx⟩ : ∃ x, IsConfigurationOf (fun k => (symmetricPoints (n + 1) k : ℂ)) x :=
    ⟨_, Complex.ofReal_injective.comp (strictMono_symmetricPoints _).injective, rfl⟩
  -- the arc on the right
  have g0 : gap n n = 0 := by simp [gap]
  have w0 : (fun k => ((symmetricPoints n k - gap n n : ℝ) : ℂ)) = withPoint i ((-1 : ℝ) : ℂ) := by
    have h1 : ((-1 : ℝ) : ℂ) = -1 := by norm_num
    rw [h1, withPoint_neg_one hi]
    simp [g0]
  have hxA : IsConfigurationOf (fun k => (arcPoints n n η k : ℂ)) _ :=
    isConfigurationOf_of_range_eq hx' (Complex.ofReal_injective.comp
      (strictMono_arcPoints (by omega) hη).injective) (by
        have := congrArg (fun S => Complex.ofReal '' S) (range_arcPoints (n := n) (i := n)
          (by omega) η)
        simpa only [← range_comp, comp_def, g0, sub_zero] using this)
  obtain ⟨pA, hpA, oA⟩ := exists_isOrdered_of_strictMono (strictMono_arcPoints (by omega) hη)
    (strictMono_symmetricPoints (n + 1)) hxA hx
  obtain ⟨α, hα, b, k1, k2⟩ := s1 hpA
  rw [w0] at k1 k2
  obtain ⟨g₀, k3, k4⟩ := s3 hr k1
  -- the arc on the left
  have iq : ∀ s ∈ Icc (0 : ℝ) 1, Injective (insertPair (leftWay i s) (-η : ℂ) η) := fun s hs => by
    have key : ∀ u : ℝ, |u| < 1 / 2 → ∀ k, leftWay i s k ≠ u := fun u hu k e => by
      have := leftWay_re_lt hi hs k
      rw [e, Complex.ofReal_re] at this
      have := abs_lt.1 hu
      split_ifs at * <;> linarith
    have h1 := key (-η) (by rw [abs_neg, abs_of_pos hη.1]; exact hη.2)
    push_cast at h1
    exact injective_insertPair (hl s hs).1 (fun e => by
      have := congrArg Complex.re e
      simp only [Complex.neg_re, Complex.ofReal_re] at this
      linarith [hη.1]) h1 (key η (by rw [abs_of_pos hη.1]; exact hη.2))
  have hz : IsConfigurationOf (insertPair (leftWay i 1) (-η : ℂ) η) z := by
    have := hr' 0
    rw [leftWay_one]
    simpa using this
  obtain ⟨q, hq⟩ := exists_hasTrace (b := z) (contDiff_insertPair (contDiff_leftWay i)
    contDiff_const contDiff_const).continuous iq ⟨iq 0 (left_mem_Icc.2 zero_le_one), rfl⟩ hz
  have hxB : IsConfigurationOf (fun k => (arcPoints n i η k : ℂ)) _ :=
    isConfigurationOf_of_range_eq ⟨iq 0 (left_mem_Icc.2 zero_le_one), rfl⟩
      (Complex.ofReal_injective.comp (strictMono_arcPoints (by omega) hη).injective) (by
        have := congrArg (fun S => Complex.ofReal '' S) (range_arcPoints (n := n) (i := i)
          (by omega) η)
        rw [← range_comp, ← range_comp] at this
        refine this.trans (congrArg range (funext fun k => ?_))
        rw [leftWay_zero hi]
        unfold insertPair
        simp only [comp_def]
        split_ifs <;> push_cast <;> rfl)
  obtain ⟨pB, hpB, oB⟩ := exists_isOrdered_of_strictMono (strictMono_arcPoints (by omega) hη)
    (strictMono_symmetricPoints (n + 1)) hxB hx
  obtain ⟨α', hα', b', k5, k6⟩ := s2 hpB
  rw [← leftWay_zero hi] at k5 k6
  obtain ⟨g, k7, k8⟩ := s4 hq k5
  rw [leftWay_one] at k7 k8
  obtain ⟨g₁, k9, k10⟩ := s5 hr' k8
  -- the constants agree
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have sq : ∀ z : ℂ, η < |z.re| → z ^ 2 ≠ (η : ℂ) ^ 2 := fun z hz e => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with e | e <;>
      simp [e, abs_of_pos hη.1] at hz
  have ne : ∀ C : GradedSubmanifold n, C.carrier.Nonempty := fun C => by
    obtain ⟨h, -⟩ := simplyConnected_of_isSpherePower C.isSpherePower
    exact nonempty_coe_sort.1 inferInstance
  have fA : A.carrier ⊆ fibre n (withPoint i ((-1 : ℝ) : ℂ)) := by
    have h1 : ((-1 : ℝ) : ℂ) = -1 := by norm_num
    rw [h1, withPoint_neg_one hi]
    exact A.isExactPath.mapsTo 0 h0
  have fB : B.carrier ⊆ fibre n (leftWay i 0) := by
    have h1 : ((-1 + 3 / 2 * 0 : ℝ) : ℂ) = -1 := by norm_num
    rw [fibre_leftWay, h1, withPoint_neg_one hi]
    exact B.isExactPath.mapsTo 0 h0
  have hα : α' = α := by
    have e : ∃ m : ℤ, α' = α + m := by
      have e1 := k1.exp_eq hn (injective_withPoint hi (by norm_num)) hη.1.ne' (fun k => sq _ (by
        have h1 : ((-1 : ℝ) : ℂ) = -1 := by norm_num
        have h2 := one_le_sq_symmetricPoints k
        rw [h1, withPoint_neg_one hi, Complex.ofReal_re, ← abs_of_pos hη.1]
        exact sq_lt_sq.1 (by nlinarith [hη.1, hη.2]))) fA (ne A) A.isGrading
      have e2 := k5.exp_eq hn (hl 0 h0).1 hη.1.ne' (fun k => sq _ (by
        have h2 := leftWay_re_lt hi h0 k
        rw [lt_abs]
        split_ifs at h2
        · exact .inr (by linarith [hη.2])
        · exact .inl (by linarith [hη.2]))) fB (ne B) B.isGrading
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (e2.trans e1.symm)
      exact ⟨m, mul_left_cancel₀ Real.two_pi_pos.ne' (hm.trans (by ring))⟩
    obtain ⟨m, hm⟩ := e
    obtain rfl : m = 0 := by
      have h1 : (-1 : ℝ) < m := by linarith [hα.2, hα'.1]
      have h2 : (m : ℝ) < 1 := by linarith [hα.1, hα'.2]
      have h3 : -1 < m := by exact_mod_cast h1
      have h4 : m < 1 := by exact_mod_cast h2
      omega
    simpa using hm
  -- the paths of configurations are homotopic
  have him : ∀ (w : ℝ) (k : Fin (2 * n)), (withPoint i (w : ℂ) k).im = 0 := fun w k => by
    by_cases hk : k.val = i.val
    · rw [withPoint_of_eq hk, Complex.ofReal_im]
    · rw [withPoint_of_ne hk, Complex.ofReal_im]
  have hc : ∀ {w u v : ℝ → ℝ}, ContDiff ℝ ∞ w → ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
      Continuous fun s => insertPair (withPoint i (w s : ℂ)) (u s : ℂ) (v s) := fun hw hu hv =>
    (contDiff_insertPair (contDiff_withPoint (Complex.ofRealCLM.contDiff.comp hw))
      (Complex.ofRealCLM.contDiff.comp hu) (Complex.ofRealCLM.contDiff.comp hv)).continuous
  have hη0 : (-η : ℂ) = ((-η : ℝ) : ℂ) := by push_cast; rfl
  have or : IsOrdered r := isOrdered_of_im_eq_zero hr
    (hc (by fun_prop) (by fun_prop) contDiff_const).continuousOn
      fun s _ => im_insertPair (him _) (Complex.ofReal_im _) (Complex.ofReal_im _)
  rw [hη0] at hr'
  have or' : IsOrdered r' := isOrdered_of_im_eq_zero hr'
    (hc (by fun_prop) contDiff_const (by fun_prop)).continuousOn
      fun s _ => im_insertPair (him _) (Complex.ofReal_im _) (Complex.ofReal_im _)
  have oq : IsOrdered q := isOrdered_of_im_eq_zero hq (contDiff_insertPair (contDiff_leftWay i)
    contDiff_const contDiff_const).continuous.continuousOn fun s _ => im_insertPair (fun k => by
      rw [leftWay, Complex.add_im, him, Complex.ofReal_im, add_zero])
        (by rw [hη0, Complex.ofReal_im]) (Complex.ofReal_im _)
  exact ⟨x, y, pA.symm.trans r, α, g₀, g₁, hx, hy, oA.symm.trans or, k2.symm.trans k3,
    (k6.symm.trans (k7.trans k9)).of_homotopic
      ((oB.symm.trans (oq.trans or')).homotopic (oA.symm.trans or)), k4, hα ▸ k10⟩

end SeidelSmith
