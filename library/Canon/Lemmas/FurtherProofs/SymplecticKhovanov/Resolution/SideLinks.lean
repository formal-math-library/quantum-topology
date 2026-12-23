import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.CollisionLinks
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.RoundLinks
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Arcs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.SideArcs

/-!
# Small arcs and bundles of spheres over segments

A small arc beside a point is linked to the bundle of spheres over the segment between two of three
close points.

## Main results

* `SymplecticKhovanov.strictMono_triplePoints`: the points increase.
* `SeidelSmith.IsArc.eventually_linkedAlong_sideArc`
-/

open EmbeddedKahler Filter FurtherTheory.SymplecticKhovanov Function Matrix Metric Polynomial Set
open FurtherProofs.SeidelSmith SeidelSmith SymplecticKhovanov Topology
open scoped ContDiff

noncomputable section

namespace SymplecticKhovanov

variable {n : ℕ} (k : Fin (2 * n)) {η : ℝ}

/-- The gap beside a point. -/
theorem exists_gap_eq (b : Bool) : ∃ δ ∈ Icc (1 / 2 : ℝ) 1,
    symmetricPoints n k - gap n (if b then k.val + 1 else k.val) = -(sideSign b * δ) := by
  have h0 : ((k.val + 1 : ℕ) : ℝ) = k.val + 1 := by push_cast; ring
  cases b
  · simp only [Bool.false_eq_true, if_false, sideSign, symmetricPoints, gap]
    split_ifs with h1 h2
    · exact ⟨1 / 2, by norm_num, by ring⟩
    · exact ⟨1, by norm_num, by rw [show (k.val : ℝ) = n by exact_mod_cast h2]; ring⟩
    · exact ⟨1 / 2, by norm_num, by ring⟩
  · simp only [if_true, sideSign, symmetricPoints, gap, h0]
    split_ifs with h1 h2 h3 <;> first | (exfalso; omega) | skip
    · exact ⟨1 / 2, by norm_num, by ring⟩
    · exact ⟨1, by norm_num, by rw [← show (k.val : ℝ) + 1 = n by exact_mod_cast h3]; ring⟩
    · exact ⟨1 / 2, by norm_num, by ring⟩

/-- Three neighbours and the others. -/
theorem prod_eq_mul_prod_erase {M : Type*} [CommMonoid M] (f : Fin (2 * (n + 1)) → M) :
    ∏ l, f l = f ⟨k, by omega⟩ * f ⟨k + 1, by omega⟩ * f ⟨k + 2, by omega⟩ *
      ∏ l ∈ Finset.univ.erase k, f ⟨if l < k then l else l + 2, by split_ifs <;> omega⟩ := by
  let g (l : Fin (2 * n)) := Fin.succAbove (n := 2 * n + 1) ⟨k, by omega⟩
    (Fin.succAbove (n := 2 * n) ⟨k, by omega⟩ l)
  have h1 (l : Fin (2 * n)) : g l = ⟨if l < k then l else l + 2, by split_ifs <;> omega⟩ := by
    apply Fin.ext
    simp only [g, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> simp at * <;> omega
  have h2 : Fin.succAbove (n := 2 * n + 1) ⟨k, by omega⟩ ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ := by
    apply Fin.ext
    simp [Fin.succAbove]
  refine (Fin.prod_univ_succAbove (n := 2 * n + 1) f ⟨k, by omega⟩).trans ?_
  rw [Fin.prod_univ_succAbove (n := 2 * n) _ ⟨k, by omega⟩, ← Finset.mul_prod_erase _ _
    (Finset.mem_univ k), mul_assoc, mul_assoc, h2]
  change _ * (_ * (f (g k) * ∏ l ∈ Finset.univ.erase k, f (g l))) = _
  simp only [h1, lt_irrefl, if_false]

theorem one_le_symmetricPoints_sub {k l : Fin (2 * n)} (h : k < l) :
    1 ≤ symmetricPoints n l - symmetricPoints n k := by
  have h1 : (k.val : ℝ) + 1 ≤ l.val := by exact_mod_cast h
  unfold symmetricPoints
  split_ifs with h2 h3 h3
  · linarith
  · exact absurd ((Fin.lt_def.1 h).trans h2) h3
  · linarith
  · linarith

/-- **The points increase.** -/
theorem strictMono_triplePoints (hη : η ∈ Ioo (0 : ℝ) 1) : StrictMono (triplePoints k η) := by
  intro i j hij
  have hij' : i.val < j.val := hij
  have h1 {l : ℕ} (h : l < k) : symmetricPoints n ⟨l, by omega⟩ - symmetricPoints n k ≤ -1 := by
    linarith [one_le_symmetricPoints_sub (k := ⟨l, by omega⟩) (l := k) h]
  have h2 (h : k.val + 2 < j.val) :
      1 ≤ symmetricPoints n ⟨j.val - 2, by omega⟩ - symmetricPoints n k :=
    one_le_symmetricPoints_sub (l := ⟨j.val - 2, by omega⟩) (Fin.lt_def.2 (by simp only; omega))
  unfold triplePoints
  rcases lt_or_ge i.val k with hi | hi
  · rw [dif_pos hi]
    split_ifs with h3
    · exact sub_lt_sub_right (strictMono_symmetricPoints n (Fin.mk_lt_mk.2 hij')) _
    all_goals first | linarith [h1 hi, hη.1, hη.2] | linarith [h1 hi, h2 (by omega)]
  · rw [dif_neg hi.not_gt, dif_neg (hi.trans hij'.le).not_gt]
    split_ifs <;> first | (exfalso; omega) | linarith [hη.1] |
      linarith [h2 (by omega), hη.1, hη.2] |
      exact sub_lt_sub_right (strictMono_symmetricPoints n (Fin.mk_lt_mk.2 (by omega))) _

end SymplecticKhovanov

namespace SeidelSmith

variable {n : ℕ} {k : Fin (2 * n)}

/-- The points as seen from the gap beside one of them, and from points between the gap and this
one. -/
def besideGap (b : Bool) (k : Fin (2 * n)) (s : ℝ) (l : Fin (2 * n)) : ℂ :=
  (symmetricPoints n l - ((1 - s) * gap n (if b then k.val + 1 else k.val) +
    s * symmetricPoints n k) : ℝ)

theorem exists_isCollision_besideGap (b : Bool) (k : Fin (2 * n)) {δ : ℝ}
    (hδ : δ ∈ Icc (1 / 2 : ℝ) 1)
    (hk : symmetricPoints n k - gap n (if b then k.val + 1 else k.val) = -(sideSign b * δ)) :
    ∃ κ, IsCollision (sideSign b) δ (besideGap b k) k κ := by
  have h1 : ContDiff ℝ ∞ (besideGap b k) := contDiff_pi.2 fun l => Complex.ofRealCLM.contDiff.comp
    (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => symmetricPoints n l - ((1 - s) * gap n
      (if b then k.val + 1 else k.val) + s * symmetricPoints n k))
  have h2 (s : ℝ) : Injective (besideGap b k s) := fun l l' h =>
    (strictMono_symmetricPoints n).injective (sub_left_injective (Complex.ofReal_injective h))
  obtain ⟨κ, hκ, hκ'⟩ := exists_contDiff_rootWeight h1 (fun s _ => h2 s) k
  refine ⟨κ, by cases b <;> simp [sideSign], hδ, h1, fun s _ => h2 s, fun s hs l hl => ?_,
    fun s => congrArg Complex.ofReal (by linear_combination (1 - s) * hk), hκ, hκ'⟩
  refine Complex.ofReal_ne_zero.2 fun h => ?_
  have h3 : (1 - s) * (symmetricPoints n l - gap n (if b then k.val + 1 else k.val)) +
      s * (symmetricPoints n l - symmetricPoints n k) = 0 := by linear_combination h
  rcases lt_or_gt_of_ne hl with h4 | h4
  · have h5 := symmetricPoints_sub_gap_le l (i := if b then k.val + 1 else k.val)
      (by split_ifs <;> omega)
    have h6 := one_le_symmetricPoints_sub h4
    nlinarith [hs.1, hs.2]
  · have h5 := le_symmetricPoints_sub_gap l (i := if b then k.val + 1 else k.val)
      (by split_ifs <;> omega)
    have h6 := one_le_symmetricPoints_sub h4
    nlinarith [hs.1, hs.2]

/-- The moving points. -/
theorem prod_slide_triplePoints (b : Bool) {δ : ℝ}
    (hk : symmetricPoints n k - gap n (if b then k.val + 1 else k.val) = -(sideSign b * δ))
    (s η : ℝ) : ∏ l, (X - C (slide (arcPoints n (if b then k.val + 1 else k.val) η)
      (triplePoints k η) s l)) = collisionPolynomial (sideSign b) δ η s *
        ∏ l ∈ Finset.univ.erase k, (X - C (besideGap b k s l)) := by
  have hi : (if b then k.val + 1 else k.val) ≤ 2 * n := by split_ifs <;> omega
  rw [prod_eq_mul_prod_erase k]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun l hl => congrArg (fun z => X - C z) ?_)
  · have h0 : triplePoints k η ⟨k, by omega⟩ = -η := by
      rw [triplePoints, dif_neg (lt_irrefl _), if_pos rfl]
    have h1 : triplePoints k η ⟨k + 1, by omega⟩ = 0 := by
      rw [triplePoints, dif_neg (by simp), if_neg (by simp), if_pos rfl]
    have h2 : triplePoints k η ⟨k + 2, by omega⟩ = η := by
      rw [triplePoints, dif_neg (by simp), if_neg (by simp), if_neg (by simp), if_pos rfl]
    have hC (a : ℝ) : (X + C (a : ℂ) : ℂ[X]) = X - C ((-a : ℝ) : ℂ) := by simp
    rw [slide, slide, slide, h0, h1, h2, collisionPolynomial, hC, hC]
    cases b
    · simp only [Bool.false_eq_true, if_false, sideSign] at hk ⊢
      have h3 : arcPoints n k η ⟨k, by omega⟩ = -η := by simp [arcPoints]
      have h4 : arcPoints n k η ⟨k + 1, by omega⟩ = η := by simp [arcPoints]
      have h5 : arcPoints n k η ⟨k + 2, by omega⟩ = δ := by
        rw [arcPoints_of_gt (by simp only; omega)]
        exact hk.trans (by ring)
      rw [h3, h4, h5, show (1 - s) * -η + s * -η = -1 * η by ring,
        show (1 - s) * η + s * 0 = -(-1 * ((1 - s) * η)) by ring,
        show (1 - s) * δ + s * η = -(-1 * (δ * (1 - s) + s * η)) by ring]
      ring
    · simp only [if_true, sideSign] at hk ⊢
      have h3 : arcPoints n (k + 1) η ⟨k, by omega⟩ = -δ := by
        rw [arcPoints_of_lt (by omega) (by simp)]
        exact hk.trans (by ring)
      have h4 : arcPoints n (k + 1) η ⟨k + 1, by omega⟩ = -η := by simp [arcPoints]
      have h5 : arcPoints n (k + 1) η ⟨k + 2, by omega⟩ = η := by simp [arcPoints]
      rw [h3, h4, h5, show (1 - s) * η + s * η = 1 * η by ring,
        show (1 - s) * -η + s * 0 = -(1 * ((1 - s) * η)) by ring,
        show (1 - s) * -δ + s * -η = -(1 * (δ * (1 - s) + s * η)) by ring]
      ring
  · rw [slide, besideGap]
    refine congrArg Complex.ofReal ?_
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hl) with h | h
    · have h1 : (⟨if l < k then l else l + 2, by split_ifs <;> omega⟩ : Fin (2 * (n + 1))) =
        ⟨l, by omega⟩ := Fin.ext (if_pos h)
      have h2 : triplePoints k η ⟨l, by omega⟩ = symmetricPoints n l - symmetricPoints n k := by
        rw [triplePoints]
        exact dif_pos h
      have h3 : l.val < if b then k.val + 1 else k.val := by
        have := Fin.lt_def.1 h
        split_ifs <;> omega
      rw [h1, h2, arcPoints_of_lt hi h3]
      ring
    · have h0 := Fin.lt_def.1 h
      have h1 : (⟨if l < k then l else l + 2, by split_ifs <;> omega⟩ : Fin (2 * (n + 1))) =
        ⟨l + 2, by omega⟩ := Fin.ext (if_neg h.not_gt)
      have h2 : triplePoints k η ⟨l + 2, by omega⟩ =
          symmetricPoints n l - symmetricPoints n k := by
        rw [triplePoints]
        simp only [show ¬ l.val + 2 < k by omega, show l.val + 2 ≠ k by omega,
          show l.val + 2 ≠ k + 1 by omega, show l.val + 2 ≠ k + 2 by omega, if_false, dite_false,
          Nat.add_sub_cancel]
      have h3 : (if b then k.val + 1 else k.val) + 1 < l.val + 2 := by split_ifs <;> omega
      have h4 := arcPoints_of_gt (n := n) (η := η) (k := ⟨l + 2, by omega⟩) h3
      rw [h1, h2, h4]
      simp only [Nat.add_sub_cancel]
      ring

theorem contDiff_slide_triplePoints (b : Bool) : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
    slide (arcPoints n (if b then k.val + 1 else k.val) x.2) (triplePoints k x.2) x.1 := by
  refine contDiff_pi.2 fun l => Complex.ofRealCLM.contDiff.comp
    (((contDiff_const.sub contDiff_fst).mul ?_).add (contDiff_fst.mul ?_))
  · simp only [arcPoints]
    generalize (if b then k.val + 1 else k.val) = i
    split_ifs <;> fun_prop
  · simp only [triplePoints]
    split_ifs <;> fun_prop

/-- The fibres do not move. -/
theorem fibre_besideGap (b : Bool) (k : Fin (2 * n)) (s : ℝ) :
    fibre n (besideGap b k s) = fibre n fun l => (symmetricPoints n l : ℂ) := by
  have hn : 1 ≤ n := by
    have := k.isLt
    omega
  rw [← fibre_sub_const hn (fun l => (symmetricPoints n l : ℂ)) (((1 - s) * gap n
    (if b then k.val + 1 else k.val) + s * symmetricPoints n k : ℝ) : ℂ)]
  congr 1
  funext l
  exact Complex.ofReal_sub _ _

/-- **Small arcs beside a point** are linked to the bundles over the segments that end at it. -/
theorem IsArc.eventually_linkedAlong_sideArc (hn : 1 ≤ n) {ε : Bool} {A : GradedSubmanifold n}
    {M : GradedSubmanifold (n + 1)} (h : IsArc (if ε then k.val + 1 else k.val) A M) {α : ℝ}
    (hα : α ∈ Ico (0 : ℝ) 1) (hα' : Circle.exp (2 * Real.pi * α) = productPhase n) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ η : ℝ in 𝓝[>] 0,
      ∀ {x y : UnorderedConfigurationSpace (Fin (2 * (n + 1))) ℂ} {p : Path x y},
        HasTrace (slide (triplePoints k η) (symmetricPoints (n + 1))) p →
        ∃ b, LinkedAlong p (arcBundle (seenFrom k) k (-η ^ 2) 0 (sideArc ε η) A.carrier) b M.carrier
          M.grading ∧ ∀ Q ∈ A.carrier, ∀ x : ℝ, x = 0 ∨ x = (if ε then η else -η) →
            |b (arcPole (seenFrom k) k (-η ^ 2) x Q) - (A.grading Q + α)| ≤ δ := by
  have l0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨δ₀, hδ₀, hk⟩ := exists_gap_eq k ε
  obtain ⟨κ, hκ⟩ := exists_isCollision_besideGap ε k hδ₀ hk
  have hcc := prod_slide_triplePoints ε hk
  have hc' := contDiff_slide_triplePoints (k := k) ε
  have hi : (if ε then k.val + 1 else k.val) ≤ 2 * n := by split_ifs <;> omega
  have e0 : besideGap ε k 0 = fun l =>
      ((symmetricPoints n l - gap n (if ε then k.val + 1 else k.val) : ℝ) : ℂ) := by
    funext l
    simp only [besideGap, sub_zero, one_mul, zero_mul, add_zero]
  have e1 : besideGap ε k 1 = seenFrom k := by
    funext l
    simp only [besideGap, seenFrom, sub_self, one_mul, zero_mul, zero_add]
  have hA : AreJoined (fibreVolume n) (fun s => fibre n (besideGap ε k s)) A.carrier A.grading
      A.carrier A.grading :=
    (areJoined_self A.isExactPath A.isGrading).congr fun s _ => (fibre_besideGap ε k s).symm
  have hA0 (s : ℝ) : A.carrier ⊆ fibre n (besideGap ε k s) :=
    fibre_besideGap ε k s ▸ A.subset_fibre
  generalize (if ε then k.val + 1 else k.val) = i at h hcc hc' hi e0
  obtain ⟨r, hr, hr1, hr2⟩ : ∃ r > 0, 3 * r ≤ δ ∧ r < 1 / 6 :=
    ⟨min (δ / 3) (1 / 7), by positivity, by linarith [min_le_left (δ / 3) (1 / 7)],
      by linarith [min_le_right (δ / 3) (1 / 7)]⟩
  have hs := eventually_linkedAlong_splitSphere (c := besideGap ε k 0) hn (hκ.injective 0 l0)
    (fun l => e0 ▸ Complex.ofReal_ne_zero.2 (sub_gap_ne_zero i l)) k
    (fibre_besideGap ε k 0 ▸ A.isExactPath) A.isGrading hr
  filter_upwards [h, hs, hκ.eventually_linkedAlong hn hc' (fun x => hcc x.1 x.2) hA hr hr2,
    Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with η h hs hκ' hη x y p hp
  have hη' : η ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hη.1, by linarith [hη.2]⟩
  have hη'' : η ∈ Ioo (0 : ℝ) 1 := ⟨hη.1, by linarith [hη.2]⟩
  -- the paths
  have ht := strictMono_arcPoints hi hη'
  have hx := hp 0
  have hy := hp 1
  rw [Icc.coe_zero, slide_zero, Path.source] at hx
  rw [Icc.coe_one, slide_one, Path.target] at hy
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, IsConfigurationOf (fun l => (arcPoints n i η l : ℂ)) x₀ :=
    ⟨_, isConfigurationOf_real ht⟩
  obtain ⟨p₀, hp₀⟩ := exists_hasTrace_slide ht (strictMono_symmetricPoints (n + 1)) hx₀ hy
  obtain ⟨p₁, hp₁⟩ := exists_hasTrace_slide ht (strictMono_triplePoints k hη'') hx₀ hx
  -- the constants
  obtain ⟨α', hα₁, b₀, hb₀, hL⟩ := h hp₀
  obtain rfl : α' = α := by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((hb₀.exp_eq hn (injective_sub_gap n i) hη.1.ne'
      (sq_ne_sq_sub_gap hη') (fibre_sub_gap hn i ▸ A.subset_fibre) A.nonempty
        A.isGrading).trans hα'.symm)
    have hk : α' = α + k := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
    have h4 : (k : ℝ) < 1 := by linarith [hα.1, hα₁.2]
    have h5 : (-1 : ℝ) < k := by linarith [hα.2, hα₁.1]
    have h6 : k < 1 := by exact_mod_cast h4
    have h7 : -1 < k := by exact_mod_cast h5
    rw [hk, show k = 0 by omega, Int.cast_zero, add_zero]
  rw [← e0] at hb₀ hL
  -- the links
  obtain ⟨b₁, hL₁, hb₁⟩ := hs (by
    rw [e0]
    exact isConfigurationOf_insertPair_of_arcPoints hi hη' hx₀) hb₀
  rw [← hκ.image_zero hn hη.1 hη.2 (hA0 0)] at hL₁
  obtain ⟨b₂, hL₂, hb₂⟩ := hκ' hp₁ hL₁.isGrading
  rw [hκ.image_end hn hη.1 hη.2 rfl (hA0 1), e1] at hL₂
  refine ⟨b₂, ((hL₁.trans hL₂).symm.trans hL).of_homotopic ?_, fun Q hQ x hx => ?_⟩
  · have h0 : IsOrdered (Path.refl x₀) := isOrdered_of_im_eq_zero (fun _ => hx₀)
      continuousOn_const fun _ _ _ => Complex.ofReal_im _
    exact ((h0.trans (isOrdered_of_hasTrace_slide hp₁)).symm.trans
      (isOrdered_of_hasTrace_slide hp₀)).homotopic (isOrdered_of_hasTrace_slide hp)
  · obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ η / 2 * (sideSign ε + σ) = x := by
      rcases hx with rfl | rfl
      · exact ⟨-sideSign ε, by cases ε <;> simp [sideSign], by ring⟩
      · exact ⟨sideSign ε, by cases ε <;> simp [sideSign], by cases ε <;> simp [sideSign] <;> ring⟩
    have h1 := hκ.collisionPoint_end_pole hn hη.1 hη.2 (hA0 1 hQ) hσ
    rw [hσ', e1] at h1
    rw [← h1]
    refine (hb₂ σ hσ (fun Q hQ => ?_) Q hQ).trans hr1
    obtain ⟨h2, h3⟩ := hκ.movingProjection_spec hn l0 (hA0 0 hQ)
    have h4 := mem_sphere_zero_iff_norm.2 (norm_poleVector h2 h3 hσ)
    rw [hκ.collisionPoint_zero hn hη.1 hη.2
      (z := (Q, poleVector σ (movingProjection (besideGap ε k) k κ (0, Q)))) ⟨hA0 0 hQ, h4⟩]
    exact hb₁ Q hQ _ h4

end SeidelSmith
