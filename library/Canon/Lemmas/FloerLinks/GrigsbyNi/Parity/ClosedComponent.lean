/-
A closed component of a tangle makes its sutured Khovanov homology of even rank.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Parity.Rank
import Canon.Lemmas.FloerLinks.GrigsbyNi.Parity.SignedHits
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Knot.TangleClosure.ClosureMap
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.Order.Real

/-!
# Closed components make the rank even

A closed component of a tangle lies between the two end discs, so in the closure it does not wind
round the axis.  On a diagram it meets the path from `X` to `O` as often in one direction as in
the other, so the rank of the sutured annular homology is even in every annular degree.  A tangle
of rank one has therefore no closed components.

## Main results

* `FloerLinks.GrigsbyNi.even_finrank_tangleSKh`: a closed component makes the rank even.
* `FloerLinks.GrigsbyNi.eq_zero_of_finrank_tangleSKh_eq_one`: rank one excludes them.
-/

open Set Diagram KhovanovB
open scoped Real Manifold

namespace FloerLinks.GrigsbyNi

noncomputable section

variable {k : ℕ}

/-- The point of the plane under a point of space, as a complex number. -/
def shadow (v : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (v 0 : ℂ) + (v 1 : ℂ) * Complex.I

/-- Marked directions, read on the sides. -/
def markedSide (A : AnnularPD) (o : A.toPD.Orientation) : A.toPD.Side → Bool :=
  Sum.elim o.out fun p => !p.2

/-- **A component of winding number zero makes the rank even**: if a component of a plane diagram
on the annulus has a periodic angle, the rank is even in every annular degree. -/
theorem even_finrank_of_periodic_angle {A : AnnularPD} {o : A.toPD.Orientation}
    {P : PlaneDiagram k} (hA : A.Presents o P) (i : Fin k) (θ : ℝ → ℝ) (hθ : Continuous θ)
    (hθper : ∀ t, θ (t + 2 * π) = θ t)
    (hPθ : ∀ t, ∃ ρ > 0, P i t 0 = ρ * Real.cos (θ t) ∧ P i t 1 = ρ * Real.sin (θ t))
    (F : Type*) [Field F] (w : ℤ) : Even (Module.finrank F (skhWeightPiece F A w)) := by
  classical
  obtain ⟨-, comp, par, loop, hM, ⟨hloop, hloopfree⟩, α, hitComp, hitPar, hmono, hray, hall,
    htrans, hmeet⟩ := hA
  set R := markedSide A o with hR
  set sideComp : A.toPD.Side → Fin k := Sum.elim comp fun p => loop p.1 with hsideComp
  have hmeet' : ∀ m, sideComp (A.gamma.get m) = hitComp m ∧ R (A.gamma.get m) =
      decide (0 < planeDet (deriv (P (hitComp m)) (hitPar m)) (P (hitComp m) (hitPar m))) := by
    intro m
    have h := hmeet m
    rcases hg : A.gamma.get m with d | ⟨l, b⟩ <;> rw [hg] at h
    · obtain ⟨hout, hcomp, -⟩ := h
      by_cases hdet : 0 < planeDet (deriv (P (hitComp m)) (hitPar m)) (P (hitComp m) (hitPar m))
      · rw [if_pos hdet] at hout hcomp
        exact ⟨hcomp, by simp [hR, markedSide, hout, hdet]⟩
      · rw [if_neg hdet] at hout hcomp
        rw [o.out_edge] at hout
        refine ⟨by rw [← hcomp, hM.comp_edge]; rfl, ?_⟩
        simpa [hR, markedSide, hdet] using hout
    · obtain ⟨hl, hb⟩ := h
      refine ⟨hl, ?_⟩
      cases b <;> simpa [hR, markedSide] using hb
  rw [even_finrank_skhWeightPiece_iff]
  refine even_card_kDegree A (fun a => decide (sideComp a = i)) R ?_ ?_ ?_ ?_ ?_ w
  · -- the component is on the code
    by_cases hcr : ∃ t, P i t ∈ P.crossings
    · obtain ⟨t, ht⟩ := hcr
      obtain ⟨d, hd⟩ := hM.exists_comp_eq ht
      exact ⟨Sum.inl d, decide_eq_true hd⟩
    · push Not at hcr
      let e : Fin A.toPD.loops → {j : Fin k // ∀ t, P j t ∉ P.crossings} :=
        fun l => ⟨loop l, hloopfree l⟩
      have he : Function.Bijective e := by
        refine (Fintype.bijective_iff_injective_and_card e).2
          ⟨fun l l' h => hloop (congrArg Subtype.val h), ?_⟩
        rw [Fintype.card_fin, hM.2.2.2.2.2.2, Nat.card_eq_fintype_card]
      obtain ⟨l, hl⟩ := he.2 ⟨i, hcr⟩
      exact ⟨Sum.inr (l, false), decide_eq_true (congrArg Subtype.val hl)⟩
  · rintro (d | p)
    · exact congrArg (fun x => decide (x = i)) (hM.comp_edge d)
    · rfl
  · exact fun d => congrArg (fun x => decide (x = i)) (hM.1 d).1
  · intro S hS hSs a b ha hb
    have ha' : sideComp a = i := by simpa using ha
    have hb' : sideComp b = i := by simpa using hb
    have hmix : ∀ d l, comp d = i → loop l ≠ i := fun d l hd hl =>
      hloopfree l (par d) (by rw [hl, ← hd]; exact hM.mem_crossings d)
    rcases a with d | ⟨l, c⟩ <;> rcases b with d' | ⟨l', c'⟩
    · have h' := hM.rel_of_comp_eq (ha'.trans hb'.symm : comp d = comp d')
      clear ha hb ha' hb'
      induction h' with
      | rel x y hxy =>
        rcases hxy with rfl | rfl
        · rw [show (Sum.inl (A.toPD.edge x) : A.toPD.Side) = A.toPD.otherSide (Sum.inl x) from rfl,
            hS, show R (A.toPD.otherSide (Sum.inl x)) = !R (Sum.inl x) from o.out_edge x]
          cases S (Sum.inl x) <;> cases R (Sum.inl x) <;> rfl
        · rw [hSs, show R (Sum.inl (A.toPD.opp x)) = !R (Sum.inl x) from o.out_opp x]
          cases S (Sum.inl x) <;> cases R (Sum.inl x) <;> rfl
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih ih' => exact ih.trans ih'
    · exact absurd hb' (hmix d l' ha')
    · exact absurd ha' (hmix d' l hb')
    · obtain rfl : l = l' := hloop (ha'.trans hb'.symm)
      rcases Bool.eq_or_eq_not c' c with rfl | rfl
      · rfl
      · rw [show (Sum.inr (l, !c) : A.toPD.Side) = A.toPD.otherSide (Sum.inr (l, c)) from rfl, hS]
        change _ = ((!S (Sum.inr (l, c))) == !(!c))
        change (S (Sum.inr (l, c)) == !c) = _
        cases S (Sum.inr (l, c)) <;> cases c <;> rfl
  · -- the signed meetings add up to zero
    have h2π : (0 : ℝ) < 2 * π := Real.two_pi_pos
    set M : Finset (Fin A.gamma.length) := Finset.univ.filter fun m => hitComp m = i
    obtain ⟨a, haI, ha⟩ := (Ioo_infinite h2π).exists_notMem_finset
      (M.image fun m => toIcoMod h2π 0 (hitPar m))
    set g : Fin A.gamma.length → ℝ := fun m => toIcoMod h2π a (hitPar m) with hg
    have hPper : ∀ (s : ℝ) (n : ℤ), P i (s + n * (2 * π)) = P i s := fun s n =>
      (P.periodic i).int_mul n s
    have hgn : ∀ m, ∃ n : ℤ, g m = hitPar m + n * (2 * π) := fun m =>
      ⟨-toIcoDiv h2π a (hitPar m), by
        have h := toIcoMod_add_toIcoDiv_zsmul h2π a (hitPar m)
        rw [zsmul_eq_mul] at h
        push_cast
        simp only [hg]
        linarith⟩
    have hgP : ∀ m ∈ M, P i (g m) = P (hitComp m) (hitPar m) := by
      intro m hm
      obtain ⟨n, hn⟩ := hgn m
      rw [hn, hPper, (Finset.mem_filter.1 hm).2]
    have hder : ∀ m ∈ M, deriv (P i) (g m) = deriv (P (hitComp m)) (hitPar m) := by
      intro m hm
      obtain ⟨n, hn⟩ := hgn m
      rw [hn, (Finset.mem_filter.1 hm).2, ← deriv_comp_add_const (P i) (n * (2 * π)) (hitPar m)]
      exact congrArg (fun f => deriv f (hitPar m)) (funext fun s => hPper s n)
    have hinj : Set.InjOn g M := fun m hm m' hm' h => hmono.injective <| by
      rw [← hgP m hm, ← hgP m' hm', h]
    have hna : ∀ m ∈ M, g m ≠ a := by
      intro m hm hma
      refine ha (Finset.mem_image.2 ⟨m, hm, ?_⟩)
      obtain ⟨n, hn⟩ := hgn m
      rw [show hitPar m = a + (-n : ℤ) • (2 * π) by rw [zsmul_eq_mul]; push_cast; linarith,
        toIcoMod_add_zsmul, toIcoMod_eq_self]
      exact ⟨haI.1.le, by simpa using haI.2⟩
    set f : ℝ → ℝ := fun t => Real.cos α * P i t 1 - Real.sin α * P i t 0 with hf
    have hPd : ∀ t (c : Fin 2), HasDerivAt (fun t => P i t c) (deriv (P i) t c) t := fun t c =>
      (EuclideanSpace.proj (𝕜 := ℝ) c).hasFDerivAt.comp_hasDerivAt t
        (((P.contDiff i).differentiable (by simp)) t).hasDerivAt
    set f' : ℝ → ℝ := fun t => Real.cos α * deriv (P i) t 1 - Real.sin α * deriv (P i) t 0 with hf'
    have hfd : ∀ t, HasDerivAt f (f' t) t := fun t =>
      ((hPd t 1).const_mul _).sub ((hPd t 0).const_mul _)
    have hfsin : ∀ t, ∃ r > 0, f t = r * Real.sin (θ t - α) := by
      intro t
      obtain ⟨ρ, hρ, h0, h1⟩ := hPθ t
      exact ⟨ρ, hρ, by simp only [hf, h0, h1, Real.sin_sub]; ring⟩
    -- the times of the meetings are those at which the angle is that of the ray
    have hlevel : ∀ t, (∃ r > 0, P i t = AnnularPD.rayPoint α r) ↔
        ∃ j : ℤ, (θ t - α) / (2 * π) = j := by
      intro t
      obtain ⟨ρ, hρ, h0, h1⟩ := hPθ t
      constructor
      · rintro ⟨r, hr, hrt⟩
        rw [hrt] at h0 h1
        simp only [AnnularPD.rayPoint, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        have hρr : ρ = r := by
          refine ((sq_eq_sq₀ hρ.le hr.le).1 ?_)
          calc ρ ^ 2 = (ρ * Real.cos (θ t)) ^ 2 + (ρ * Real.sin (θ t)) ^ 2 := by
                rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
            _ = r ^ 2 := by
                rw [← h0, ← h1, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
        subst hρr
        have hang : (θ t : Real.Angle) = (α : ℝ) :=
          Real.Angle.cos_sin_inj (mul_left_cancel₀ hρ.ne' h0).symm (mul_left_cancel₀ hρ.ne' h1).symm
        obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
        exact ⟨j, by rw [hj]; field_simp⟩
      · rintro ⟨j, hj⟩
        rw [div_eq_iff h2π.ne'] at hj
        refine ⟨ρ, hρ, ?_⟩
        have hθt : θ t = α + j * (2 * π) := by linarith
        ext c
        fin_cases c <;> simp [AnnularPD.rayPoint, h0, h1, hθt]
    have key := sum_crossingDirection_eq_zero (θ := fun t => (θ t - α) / (2 * π))
      (a := a) (T := 2 * π) (by fun_prop) h2π.le (by simp [hθper]) (M.image g)
      (fun t => decide (0 < f' t)) ?_ ?_ ?_ ?_ ?_
    · rw [Finset.sum_image hinj] at key
      unfold fluxOn
      refine Eq.trans ?_ (neg_eq_zero.2 key)
      rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      obtain ⟨hc, hs⟩ := hmeet' m
      simp only [hc, hs, decide_eq_true_eq]
      by_cases hm : hitComp m = i
      · rw [if_pos hm, if_pos hm]
        have hmM : m ∈ M := Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩
        obtain ⟨r, hr, hrm⟩ := hray m
        have ht := htrans m
        have hdet : planeDet (deriv (P (hitComp m)) (hitPar m)) (P (hitComp m) (hitPar m)) =
            -(r * f' (g m)) := by
          simp only [hf', hder m hmM, hrm, planeDet, AnnularPD.rayPoint, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          ring
        rw [hdet] at ht ⊢
        rcases lt_or_gt_of_ne (fun h : f' (g m) = 0 => ht (by rw [h, mul_zero, neg_zero]))
          with h | h
        · rw [if_pos (by nlinarith), if_neg (not_lt.2 h.le)]; rfl
        · rw [if_neg (by nlinarith), if_pos h]
      · rw [if_neg hm, if_neg hm, neg_zero]
    · intro h
      obtain ⟨m, hm, hma⟩ := Finset.mem_image.1 h
      exact hna m hm hma
    · intro h
      obtain ⟨m, -, hma⟩ := Finset.mem_image.1 h
      exact (toIcoMod_lt_right h2π a (hitPar m)).ne hma
    · intro t ht
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 ht
      exact ⟨left_le_toIcoMod _ _ _, (toIcoMod_lt_right _ _ _).le⟩
    · intro t ht
      rw [← hlevel]
      constructor
      · intro h
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h
        obtain ⟨r, hr, hrm⟩ := hray m
        exact ⟨r, hr, (hgP m hm).trans hrm⟩
      · rintro ⟨r, hr, hrt⟩
        obtain ⟨m, hmi, n, hn⟩ := hall i t ⟨r, hr, hrt⟩
        refine Finset.mem_image.2 ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ _, hmi.symm⟩, ?_⟩
        have hgt : g m = toIcoMod h2π a t := by
          rw [show t = hitPar m + n • (2 * π) by rw [zsmul_eq_mul]; linarith, toIcoMod_add_zsmul]
        have htlt : t < a + 2 * π := ht.2.lt_of_ne fun h => by
          refine hna m (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmi.symm⟩) ?_
          rw [hgt, h, toIcoMod_add_right, toIcoMod_eq_self]
          exact ⟨le_rfl, by linarith⟩
        rw [hgt, toIcoMod_eq_self]
        exact ⟨ht.1, htlt⟩
    · intro t ht
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨r, hr, hrm⟩ := hray m
      obtain ⟨j, hj⟩ := (hlevel (g m)).1 ⟨r, hr, (hgP m hm).trans hrm⟩
      rw [div_eq_iff h2π.ne'] at hj
      have hne : f' (g m) ≠ 0 := by
        intro h
        refine htrans m ?_
        simp only [hf', hder m hm] at h
        simp only [hrm, planeDet, AnnularPD.rayPoint, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (-r) * h
      have h := eventually_crossing (θ := fun u => θ u - α) (f := f) (decide (0 < f' (g m)))
        (by fun_prop) hj (Filter.Eventually.of_forall hfsin) (hfd (g m))
        (by
          by_cases h0 : 0 < f' (g m)
          · simp [h0]
          · simp only [h0, decide_false, Bool.false_eq_true, if_false]
            exact (not_lt.1 h0).lt_of_ne hne)
      filter_upwards [h] with u hu
      simpa only [div_lt_div_iff_of_pos_right h2π] using hu

/-- The shadow of a point of a component between the end discs avoids the positive real axis. -/
theorem shadow_closureMap_re_neg {p : ℂ × ℝ} (hp : p ∈ Knot.openCylinder)
    (h : (shadow (Knot.closureMap p)).im = 0) : (shadow (Knot.closureMap p)).re < 0 := by
  obtain ⟨hz, ht0, ht1⟩ := hp
  have hr := Knot.closureRadius_pos (mem_ball_zero_iff.1 hz)
  simp only [shadow, Knot.closureMap, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_im,
    Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re,
    mul_zero, add_zero, zero_add, mul_eq_zero, hr.ne', false_or] at h
  simp only [shadow, Knot.closureMap, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re,
    Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero]
  refine mul_neg_of_pos_of_neg hr ?_
  obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.1 h
  have hj' : (j : ℝ) = 2 * p.2 := by
    have : π * ((j : ℝ) - 2 * p.2) = 0 := by linear_combination hj
    linarith [(mul_eq_zero.1 this).resolve_left Real.pi_ne_zero]
  have : j = 1 := by
    have h1 : (0 : ℝ) < j := by linarith
    have h2 : (j : ℝ) < 2 := by linarith
    have h1' : 0 < j := by exact_mod_cast h1
    have h2' : j < 2 := by exact_mod_cast h2
    omega
  subst this
  rw [← hj]
  norm_num [Real.cos_pi]

/-- **A tangle with a closed component has sutured Khovanov homology of even rank**, on every
diagram of its closure and in every annular degree. -/
theorem even_finrank_tangleSKh {n c : ℕ} (T : Knot.BalancedTangle n c) (hc : c ≠ 0)
    (A : AnnularPD) (hA : T.IsClosureDiagram A) (F : Type*) [Field F] (w : ℕ) :
    Even (Module.finrank F (tangleSKh F w A)) := by
  obtain ⟨k, L, o, ⟨T', -, hcar⟩, K, P, ⟨σ, G, hG, hG0, hG1, hGann⟩, hP, hpres⟩ := hA
  let j₀ : Fin c := ⟨0, Nat.pos_of_ne_zero hc⟩
  -- one component of the closure is the image of the closed component
  set C₀ := Knot.closureMap '' range (T'.circle j₀) with hC₀
  set C₁ := Knot.closureMap '' ((⋃ i, T'.arc i '' Icc (0 : ℝ) 1) ∪
    ⋃ j ∈ ({j₀}ᶜ : Set (Fin c)), range (T'.circle j)) with hC₁
  have hball : ∀ q ∈ T'.carrier, ‖q.1‖ < 1 ∧ q.2 ∈ Icc (0 : ℝ) 1 := by
    rintro q (hq | hq)
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hq
      rcases eq_or_lt_of_le ht.1 with rfl | h0
      · obtain ⟨hz, h⟩ := T'.arc_zero_mem i
        exact ⟨mem_ball_zero_iff.1 hz, by rcases h with h | h <;> simp_all⟩
      rcases eq_or_lt_of_le ht.2 with rfl | h1
      · obtain ⟨hz, h⟩ := T'.arc_one_mem i
        exact ⟨mem_ball_zero_iff.1 hz, by rcases h with h | h <;> simp_all⟩
      obtain ⟨hz, hh⟩ := T'.arc_mem_openCylinder i t ⟨h0, h1⟩
      exact ⟨mem_ball_zero_iff.1 hz, Ioo_subset_Icc_self hh⟩
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hq
      obtain ⟨hz, hh⟩ := T'.circle_mem_openCylinder j t
      exact ⟨mem_ball_zero_iff.1 hz, Ioo_subset_Icc_self hh⟩
  have hcirc : ∀ j, IsCompact (range (T'.circle j)) := fun j => by
    rw [← (T'.circle_periodic j).image_Icc one_pos 0]
    exact isCompact_Icc.image (T'.circle_contDiff j).continuous
  have hC₀c : IsClosed C₀ :=
    ((hcirc j₀).image Knot.contDiff_closureMap.continuous).isClosed
  have hC₁c : IsClosed C₁ := by
    refine (((isCompact_iUnion fun i =>
      isCompact_Icc.image (T'.arc_contDiff i).continuous).union ?_).image
        Knot.contDiff_closureMap.continuous).isClosed
    exact (Set.toFinite _).isCompact_biUnion fun j _ => hcirc j
  have hdisj : Disjoint C₀ C₁ := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨t, rfl⟩, rfl⟩ ⟨q, hq, hpq⟩
    have hqT : q ∈ T'.carrier := by
      rcases hq with hq | hq
      · exact Or.inl hq
      · obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 hq
        exact Or.inr (mem_iUnion.2 ⟨j, hj⟩)
    obtain ⟨hz, hh⟩ := T'.circle_mem_openCylinder j₀ t
    obtain ⟨hqz, hqh⟩ := hball q hqT
    obtain ⟨h1, l, hl⟩ := (Knot.closureMap_eq_iff hqz (mem_ball_zero_iff.1 hz)).1 hpq
    have hl0 : l = 0 := by
      have a1 : (l : ℝ) < 1 := by linarith [hqh.2, hh.1]
      have a2 : (-1 : ℝ) < l := by linarith [hqh.1, hh.2]
      have b1 : l < 1 := by exact_mod_cast a1
      have b2 : -1 < l := by exact_mod_cast a2
      omega
    have hqeq : q = T'.circle j₀ t := Prod.ext h1 (by simp [hl, hl0])
    rcases hq with hq | hq
    · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hq
      exact T'.arc_ne_circle i j₀ s hs t hqeq
    · obtain ⟨j, hj, s, rfl⟩ := mem_iUnion₂.1 hq
      refine hj ?_
      have hfr : ∀ (j : Fin c) (x : ℝ), T'.circle j (Int.fract x) = T'.circle j x := fun j x => by
        rw [show Int.fract x = x - ⌊x⌋ • (1 : ℝ) by rw [zsmul_one]; rfl]
        exact (T'.circle_periodic j).sub_zsmul_eq _
      exact (T'.circle_injective j j₀ (Int.fract s) ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
        (Int.fract t) ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
        ((hfr j s).trans (hqeq.trans (hfr j₀ t).symm))).1
  have hsub : ∀ i, range (L i) ⊆ C₀ ∪ C₁ := by
    rintro i _ ⟨t, rfl⟩
    have : L i t ∈ L.carrier := mem_iUnion.2 ⟨i, t, rfl⟩
    rw [hcar] at this
    obtain ⟨q, hq, hqt⟩ := this
    rcases hq with hq | hq
    · exact Or.inr ⟨q, Or.inl hq, hqt⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hq
      by_cases hjj : j = j₀
      · exact Or.inl ⟨q, hjj ▸ hj, hqt⟩
      · exact Or.inr ⟨q, Or.inr (mem_iUnion₂.2 ⟨j, hjj, hj⟩), hqt⟩
  obtain ⟨j, t₀, ht₀⟩ : ∃ j t, L j t ∈ C₀ := by
    have : Knot.closureMap (T'.circle j₀ 0) ∈ L.carrier := by
      rw [hcar]
      exact ⟨_, Or.inr (mem_iUnion.2 ⟨j₀, 0, rfl⟩), rfl⟩
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 this
    exact ⟨j, t, ht ▸ ⟨_, ⟨0, rfl⟩, rfl⟩⟩
  have hjC : range (L j) ⊆ C₀ :=
    by
    refine (isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_range (L.contMDiff j).continuous) C₀ C₁ hC₀c hC₁c (hsub j)
        (by rw [hdisj.inter_eq, inter_empty])).resolve_right fun h => ?_
    exact Set.disjoint_left.1 hdisj ht₀ (h ⟨t₀, rfl⟩)
  -- the angle along the isotopy
  set i := σ.symm j
  set H : ℝ × ℝ → ℂ := fun p => shadow (G p.1 i p.2) with hH
  have hHc : Continuous H := by
    have h := (hG i).continuous
    simp only [hH, shadow]
    fun_prop
  have hne : ∀ p, H p ≠ 0 := by
    intro p h
    obtain ⟨⟨h1, -⟩, -⟩ := hGann p.1 i p.2
    have h0 := congrArg Complex.re h
    have h1' := congrArg Complex.im h
    simp [hH, shadow] at h0 h1'
    rw [h0, h1'] at h1
    norm_num at h1
  obtain ⟨θ, hθc, hθ, hθp⟩ := exists_periodic_angle H hHc hne
    (fun s t => congrArg shadow ((G s).periodic i t)) fun t => by
      obtain ⟨q, ⟨u, rfl⟩, hq⟩ := hjC ⟨t, rfl⟩
      have hH0 : H (0, t) = shadow (Knot.closureMap (T'.circle j₀ u)) := by
        simp only [hH, hG0, hq]
        change shadow (L (σ (σ.symm j)) t) = _
        rw [σ.apply_symm_apply]
      rw [hH0]
      exact fun h => shadow_closureMap_re_neg (T'.circle_mem_openCylinder j₀ u) h
  refine even_finrank_of_periodic_angle hpres i (fun t => θ (1, t)) (by fun_prop)
    (fun t => hθp 1 t) (fun t => ?_) F w
  refine ⟨‖H (1, t)‖, norm_pos_iff.2 (hne _), ?_, ?_⟩
  · have h := congrArg Complex.re (hθ (1, t))
    simp [hH, shadow, hG1, Complex.exp_ofReal_mul_I_re] at h
    rw [hP.1 i t]
    simpa [vertProj, hH, shadow, hG1] using h
  · have h := congrArg Complex.im (hθ (1, t))
    simp [hH, shadow, hG1, Complex.exp_ofReal_mul_I_im] at h
    rw [hP.1 i t]
    simpa [vertProj, hH, shadow, hG1] using h

/-- **A tangle with rank one sutured Khovanov homology has no closed components.** -/
theorem eq_zero_of_finrank_tangleSKh_eq_one {n c : ℕ} (T : Knot.BalancedTangle n c)
    (A : AnnularPD) (hA : T.IsClosureDiagram A) (F : Type*) [Field F] {w : ℕ}
    (h : Module.finrank F (tangleSKh F w A) = 1) : c = 0 := by
  by_contra hc
  have := even_finrank_tangleSKh T hc A hA F w
  rw [h] at this
  exact Nat.not_even_one this

end

end FloerLinks.GrigsbyNi
