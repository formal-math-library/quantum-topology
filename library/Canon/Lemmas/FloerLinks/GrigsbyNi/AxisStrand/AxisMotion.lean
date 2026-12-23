/-
A partially closed word with its axis is the closed braid of the word with the axis.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.AxisStrand.EllipseBraid
import Canon.Lemmas.FloerLinks.GrigsbyNi.AxisStrand.JoinMoves
import Canon.Lemmas.FloerLinks.GrigsbyNi.AxisStrand.Slide
import Canon.Lemmas.Knot.Sphere

/-!
# The motion of the ellipse to the vertical axis

The flat ellipse round the lifted slots opens to a circle of the plane `y = 0`, that circle to a
line through the pole, which turns upright while the slots come down again.  Squashing about
this line gives an annular link with the vertical axis.

## Main results

* `FloerLinks.GrigsbyNi.exists_closedBraid_axisJoin`: an annular link that is annularly
  isotopic to the squashed closed braid of a word makes, with the axis, a closed braid of
  `FloerLinks.GrigsbyNi.axisWord`.
-/

noncomputable section

open Braid Braid.ClosedBraid Knot Metric Real FloerLinks.GrigsbyNi.Braiding
open scoped ContDiff Manifold

namespace FloerLinks.GrigsbyNi

variable {m n l : ℕ}

/-- A point of the plane `y = 0` on a lifted strand is a slot or is behind the axis. -/
theorem IsRestingLoop.lifted_plane {σ : Equiv.Perm (Fin m)} {θ₀ : ℝ} {r z : Fin m → ℝ → ℝ}
    (h : IsRestingLoop σ θ₀ r z) (D : ℝ) (k : Fin m) (θ : ℝ) (hy : r k θ * sin θ = 0) :
    (∃ j : Fin m, r k θ * cos θ = (m : ℝ) - (j : ℕ) ∧
        liftHeight ((m : ℝ) - n + 1 / 2) D θ₀ r z k θ = if (j : ℕ) < n then D else 0) ∨
      (r k θ * cos θ ≤ -1 ∧ liftHeight ((m : ℝ) - n + 1 / 2) D θ₀ r z k θ ≤ 1 / 2) := by
  have hs : sin θ = 0 := (mul_eq_zero.1 hy).resolve_left (h.conf.pos k θ).ne'
  rcases sin_eq_zero_iff_cos_eq.1 hs with hc | hc
  · obtain ⟨j, hj, hz⟩ := h.exists_slot k (θ := θ) (hc ▸ cos_le_one θ₀)
    refine Or.inl ⟨j, by rw [hj, hc, mul_one], ?_⟩
    rw [liftHeight_of_ge h.angle (hc ▸ cos_le_one _), hz, hj, liftLevel_slot]
    split_ifs <;> simp
  · refine Or.inr ⟨by rw [hc]; linarith [h.one_le k θ], ?_⟩
    rw [liftHeight_of_le h.angle (by linarith [cos_rest_nonneg h.angle])]
    exact (_root_.abs_le.1 (h.abs_le k θ)).2

/-- No slot is at the distance of the cut. -/
theorem slot_ne_cut (j : Fin m) : (m : ℝ) - (j : ℕ) ≠ (m : ℝ) - n + 1 / 2 := by
  intro h
  have h2 : ((2 * n : ℕ) : ℝ) = ((2 * (j : ℕ) + 1 : ℕ) : ℝ) := by push_cast; linarith
  have := Nat.cast_injective h2
  omega

/-- A slot is beyond the cut exactly when it is lifted. -/
theorem slot_sub_cut (j : Fin m) :
    ((j : ℕ) < n ∧ 0 < (m : ℝ) - (j : ℕ) - ((m : ℝ) - n + 1 / 2)) ∨
      (¬(j : ℕ) < n ∧ (m : ℝ) - (j : ℕ) - ((m : ℝ) - n + 1 / 2) < 0) := by
  by_cases h : (j : ℕ) < n
  · have : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast h
    exact Or.inl ⟨h, by linarith⟩
  · have : (n : ℝ) ≤ (j : ℕ) := by exact_mod_cast not_lt.1 h
    exact Or.inr ⟨h, by linarith⟩

/-- A point of `ℝ³` off the vertical line at `x₀` is not on the conic of that line. -/
theorem stereoInv_ne_line {x₀ z₀ R t : ℝ} (hR : R ≠ 0) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p 1 = 0 → p 0 ≠ x₀) :
    (stereoInv p : EuclideanSpace ℝ (Fin 4)) ≠ conic x₀ z₀ R 0 0 1 t := fun h => by
  obtain ⟨h1, h2, -⟩ := conic_meet ⟨hR, by norm_num, Or.inl rfl⟩ h
  exact hp h1 (by linarith [h2 rfl])

/-- A point off the vertical axis is not on `axisCurve`. -/
theorem stereoInv_ne_axisCurve {p : EuclideanSpace ℝ (Fin 3)} (hp : 0 < p 0 ^ 2 + p 1 ^ 2)
    (t : ℝ) : (stereoInv p : EuclideanSpace ℝ (Fin 4)) ≠ axisCurve t := by
  rw [← conic_zero_eq_axisCurve]
  exact stereoInv_ne_line (by norm_num) fun h1 h0 => by simp [h0, h1] at hp

/-- The parameter of all motions. -/
theorem smoothTransition_mem (u : ℝ) : smoothTransition u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩

variable {θ₀ : ℝ} {σ : Equiv.Perm (Fin m)} {r z : Fin m → ℝ → ℝ} {f : Fin l → Fin m}

/-- The strands lifted to a height are a smooth family. -/
theorem contDiff_liftFamily {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (h : IsRestingLoop σ θ₀ r z)
    (a : ℝ) (k : Fin m) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => liftHeight a (g p.1) θ₀ r z k p.2 :=
  ((h.conf.contDiff_z k).comp contDiff_snd).add ((hg.comp contDiff_fst).mul
    (((contDiff_plateau _ _).mul ((contDiff_liftLevel a).comp (h.conf.contDiff_r k))).comp
      contDiff_snd))

/-- **The ellipse is carried to the upright line, and the slots come down.** -/
theorem exists_line_of_ellipse (hn : 0 < n) (hnm : n ≤ m) (h : IsRestingLoop σ θ₀ r z)
    (hf : ∀ k, ∃! c, σ.SameCycle (f c) k)
    {J₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (l + 1)}
    (h₀ : IsLoopJoin (fun t => (stereoInv (ellipseCurve m (flatness m θ₀) (flatness m θ₀) t) :
      EuclideanSpace ℝ (Fin 4))) σ r
        (liftHeight ((m : ℝ) - n + 1 / 2) ((m : ℝ) + 2) θ₀ r z) f J₀) :
    ∃ J, IsLoopJoin (conic ((m : ℝ) - n + 1 / 2) 0 (1 / 2) 0 0 1) σ r z f J ∧
      J₀.IsotopicB J := by
  have hε := flatness_pos (m := m) h.angle
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (hn.trans_le hnm)
  have hn' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have hR : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => r k p.2 := fun k =>
    (h.conf.contDiff_r k).comp contDiff_snd
  have hZ : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      liftHeight ((m : ℝ) - n + 1 / 2) ((m : ℝ) + 2) θ₀ r z k p.2 := fun k =>
    contDiff_liftFamily contDiff_const h _ k
  have hloop := h.isConfLoop_liftHeight ((m : ℝ) - n + 1 / 2) ((m : ℝ) + 2)
  set ε := flatness m θ₀
  -- the ellipse opens to a circle
  have he : ∀ u, (1 - smoothTransition u) * ε + smoothTransition u ≠ 0 := fun u => by
    obtain ⟨h0, h1⟩ := smoothTransition_mem u
    rcases h0.eq_or_lt with h0 | h0
    · simp [← h0, hε.ne']
    · have := mul_nonneg (sub_nonneg.2 h1) hε.le
      exact (by linarith : (0 : ℝ) < (1 - smoothTransition u) * ε + smoothTransition u).ne'
  obtain ⟨J₁, hJ₁, i₁⟩ := exists_loopJoin_move hf
    (fun u t => (stereoInv (ellipseCurve m ((1 - smoothTransition u) * ε + smoothTransition u)
      ((1 - smoothTransition u) * ε) (t + smoothTransition u * π)) : EuclideanSpace ℝ (Fin 4)))
    (fun _ => r) (fun _ => liftHeight ((m : ℝ) - n + 1 / 2) ((m : ℝ) + 2) θ₀ r z)
    (by
      have hq : ContDiff ℝ ∞ fun p : ℝ × ℝ => ellipseNorm
          ((1 - smoothTransition p.1) * ε + smoothTransition p.1)
          (p.2 + smoothTransition p.1 * π) :=
        contDiff_ellipseNorm (by fun_prop) (by fun_prop) fun p => he p.1
      have hq0 : ∀ p : ℝ × ℝ, ellipseNorm ((1 - smoothTransition p.1) * ε + smoothTransition p.1)
          (p.2 + smoothTransition p.1 * π) ≠ 0 := fun p => (ellipseNorm_pos (he p.1)).ne'
      refine contDiff_coe_stereoInv.comp ((contDiff_piLp 2).2 fun i => ?_)
      fin_cases i <;> simp [ellipseCurve] <;> fun_prop (disch := exact hq0))
    hR hZ (fun u => isAxis_ellipse (he u)) (fun _ => hloop)
    (fun u k θ t heq => ellipse_ne_strand (n := n) h
      ⟨mul_nonneg (sub_nonneg.2 (smoothTransition_mem u).2) hε.le,
        by nlinarith [(smoothTransition_mem u).1]⟩
      (ellipse_unit (θ := t + smoothTransition u * π) (he u)) k θ
      (stereoInv_injective (Subtype.ext heq)).symm)
    (A₁ := conic 0 1 ((m : ℝ) + 1) 1 1 0)
    (by funext t; simp [ε]) (funext fun t => by simp [conic_eq_stereoInv_ellipse])
    rfl rfl rfl rfl h₀
  -- the circle opens to a horizontal line
  obtain ⟨J₂, hJ₂, i₂⟩ := exists_loopJoin_move hf
    (fun u => conic (smoothTransition u * ((m : ℝ) - n + 1 / 2)) 1 ((m : ℝ) + 1)
      (1 - smoothTransition u) 1 0)
    (fun _ => r) (fun _ => liftHeight ((m : ℝ) - n + 1 / 2) ((m : ℝ) + 2) θ₀ r z)
    (contDiff_conic (by fun_prop) contDiff_const contDiff_const (by fun_prop) contDiff_const
      contDiff_const contDiff_snd fun _ => ⟨by positivity, by norm_num, Or.inr ⟨rfl, rfl⟩⟩)
    hR hZ (fun u => isAxis_conic ⟨by positivity, by norm_num, Or.inr ⟨rfl, rfl⟩⟩)
    (fun _ => hloop)
    (fun u k θ t heq => by
      obtain ⟨hy, -, hcirc⟩ := conic_meet ⟨by positivity, by norm_num, Or.inr ⟨rfl, rfl⟩⟩ heq
      have e := hcirc rfl rfl
      rw [cyl_apply_zero, cyl_apply_two] at e
      rw [cyl_apply_one] at hy
      simp only at e hy
      obtain ⟨h0, h1⟩ := smoothTransition_mem u
      rcases h.lifted_plane (n := n) ((m : ℝ) + 2) k θ hy with ⟨j, hx, hz⟩ | ⟨hx, hz⟩
      · rw [hx, hz] at e
        split_ifs at e with hj
        · have hj' : ((j : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
          have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
          have hd : ((m : ℝ) - (j : ℕ) - smoothTransition u * ((m : ℝ) - n + 1 / 2)) ^ 2 ≤
              (m : ℝ) ^ 2 := sq_le_sq' (by nlinarith) (by nlinarith)
          nlinarith [mul_le_mul_of_nonneg_right (by linarith : 1 - smoothTransition u ≤ 1)
            (show (0 : ℝ) ≤ ((m : ℝ) - (j : ℕ) - smoothTransition u * ((m : ℝ) - n + 1 / 2)) ^ 2 +
              ((m : ℝ) + 2 - 1) ^ 2 by positivity)]
        · nlinarith [mul_nonneg (sub_nonneg.2 h1)
            (show (0 : ℝ) ≤ ((m : ℝ) - (j : ℕ) - smoothTransition u * ((m : ℝ) - n + 1 / 2)) ^ 2 +
              ((0 : ℝ) - 1) ^ 2 by positivity)]
      · nlinarith [mul_nonneg (sub_nonneg.2 h1) (add_nonneg
          (sq_nonneg (r k θ * cos θ - smoothTransition u * ((m : ℝ) - n + 1 / 2)))
          (sq_nonneg (liftHeight ((m : ℝ) - n + 1 / 2) ((m : ℝ) + 2) θ₀ r z k θ - 1)))])
    (A₁ := conic ((m : ℝ) - n + 1 / 2) 1 ((m : ℝ) + 1) 0 1 0)
    (by simp) (by simp) rfl rfl rfl rfl hJ₁
  -- the line turns upright
  have hdir : ∀ u, IsConicParam ((m : ℝ) + 1) 0 (1 - smoothTransition u) (smoothTransition u) :=
    fun u => ⟨by positivity, by nlinarith [sq_nonneg (2 * smoothTransition u - 1)], Or.inl rfl⟩
  obtain ⟨J₃, hJ₃, i₃⟩ := exists_loopJoin_move hf
    (fun u => conic ((m : ℝ) - n + 1 / 2) 1 ((m : ℝ) + 1) 0 (1 - smoothTransition u)
      (smoothTransition u))
    (fun _ => r) (fun _ => liftHeight ((m : ℝ) - n + 1 / 2) ((m : ℝ) + 2) θ₀ r z)
    (contDiff_conic contDiff_const contDiff_const contDiff_const contDiff_const (by fun_prop)
      hs contDiff_snd fun p => hdir p.1)
    hR hZ (fun u => isAxis_conic (hdir u)) (fun _ => hloop)
    (fun u k θ t heq => by
      obtain ⟨hy, hline, -⟩ := conic_meet (hdir u) heq
      have e := hline rfl
      rw [cyl_apply_zero, cyl_apply_two] at e
      rw [cyl_apply_one] at hy
      simp only at e hy
      obtain ⟨h0, h1⟩ := smoothTransition_mem u
      rcases h.lifted_plane (n := n) ((m : ℝ) + 2) k θ hy with ⟨j, hx, hz⟩ | ⟨hx, hz⟩
      · rw [hx, hz] at e
        rcases slot_sub_cut (n := n) j with ⟨hj, hd⟩ | ⟨hj, hd⟩ <;> simp only [hj, if_true,
          if_false] at e <;> rcases h0.eq_or_lt with h0 | h0
        · rw [← h0] at e; linarith
        · nlinarith [mul_pos h0 hd]
        · rw [← h0] at e; linarith
        · nlinarith [mul_neg_of_pos_of_neg h0 hd]
      · rcases h0.eq_or_lt with h0 | h0
        · rw [← h0] at e; linarith
        · nlinarith [mul_neg_of_pos_of_neg h0
            (show r k θ * cos θ - ((m : ℝ) - n + 1 / 2) < 0 by linarith)])
    (A₁ := conic ((m : ℝ) - n + 1 / 2) 1 ((m : ℝ) + 1) 0 0 1)
    (by simp) (by simp) rfl rfl rfl rfl hJ₂
  -- the slots come down
  have hRpos : ∀ u, (1 - smoothTransition u) * ((m : ℝ) + 1) + smoothTransition u / 2 ≠ 0 :=
    fun u => by
      obtain ⟨h0, h1⟩ := smoothTransition_mem u
      exact (by nlinarith :
        (0 : ℝ) < (1 - smoothTransition u) * ((m : ℝ) + 1) + smoothTransition u / 2).ne'
  obtain ⟨J₄, hJ₄, i₄⟩ := exists_loopJoin_move hf
    (fun u => conic ((m : ℝ) - n + 1 / 2) (1 - smoothTransition u)
      ((1 - smoothTransition u) * ((m : ℝ) + 1) + smoothTransition u / 2) 0 0 1)
    (fun _ => r)
    (fun u => liftHeight ((m : ℝ) - n + 1 / 2) (((m : ℝ) + 2) * (1 - smoothTransition u)) θ₀ r z)
    (contDiff_conic contDiff_const (by fun_prop) (by fun_prop) contDiff_const contDiff_const
      contDiff_const contDiff_snd fun p => ⟨hRpos p.1, by norm_num, Or.inl rfl⟩)
    hR (fun k => contDiff_liftFamily (g := fun u => ((m : ℝ) + 2) * (1 - smoothTransition u))
      (by fun_prop) h _ k)
    (fun u => isAxis_conic ⟨hRpos u, by norm_num, Or.inl rfl⟩)
    (fun u => h.isConfLoop_liftHeight _ _)
    (fun u k θ t => stereoInv_ne_line (hRpos u) fun hy => by
      rw [cyl_apply_one] at hy
      rw [cyl_apply_zero]
      simp only at hy ⊢
      rcases h.lifted_plane (n := n) 0 k θ hy with ⟨j, hx, -⟩ | ⟨hx, -⟩
      · rw [hx]; exact slot_ne_cut j
      · exact (by linarith : r k θ * cos θ < (m : ℝ) - n + 1 / 2).ne)
    (A₁ := conic ((m : ℝ) - n + 1 / 2) 0 (1 / 2) 0 0 1) (z₁ := z)
    (by simp) (by simp) rfl rfl (by simp) (by funext k θ; simp [liftHeight]) hJ₃
  exact ⟨J₄, hJ₄, ((i₁.trans i₂).trans i₃).trans i₄⟩

/-- **An annular link and the axis.**  If an annular link is annularly isotopic to the squashed
closed braid of `w`, then with the upward axis it is equivalent in the sphere to a closed braid of
the word with the axis. -/
theorem exists_closedBraid_axisJoin {w : List (Fin (m - 1) × Bool)} (hn : 0 < n) (hnm : n ≤ m)
    {C K L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l} (hC : IsClosedBraidFrom w f C)
    (hK : ∀ i t, K i t = pushMap ((m : ℝ) - n + 1 / 2) 0 (C i t)) (hL : L.IsAnnular)
    (hiso : L.AnnularIsotopic K) :
    ∃ (J : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (l + 1))
      (C' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (l + 1)),
      IsJoin axisCurve L J ∧ IsClosedBraid (axisWord w n) C' ∧ J.Equivalent C'.toSphere := by
  obtain ⟨hf, hC⟩ := hC
  obtain ⟨θ₀, r, z, h, hr, hpat, hread⟩ := exists_isRestingLoop w
  have hε := flatness_pos (m := m) h.angle
  have hm₀ : 0 < m := hn.trans_le hnm
  have hn' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  set a := (m : ℝ) - n + 1 / 2 with ha
  set per := fun c => Function.minimalPeriod (strandPerm w) (f c)
  -- the closed braid of the lifted strands with the ellipse
  have hE := isConfLoop_withEllipse (n := n) h
  set P : Fin m → ℝ → ℝ × ℝ := fun k θ => (r k θ, liftHeight a ((m : ℝ) + 2) θ₀ r z k θ) with hP
  have hPc : ∀ k, ContDiff ℝ ∞ (P k) := fun k =>
    (h.conf.contDiff_r k).prodMk ((h.isConfLoop_liftHeight _ _).contDiff_z k)
  have hshift : ∀ k θ, P k (θ + 2 * π) = P (strandPerm w k) θ := fun k θ =>
    Prod.ext (h.conf.shift_r k θ) ((h.isConfLoop_liftHeight _ _).shift_z k θ)
  obtain ⟨M, hM⟩ : ∃ M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l, ∀ c t,
      M c t = cyl (P (f c) (per c * t)) (per c * t) :=
    ⟨strandLink (strandPerm w) P f hf hPc hshift
      (fun θ k k' e => (h.isConfLoop_liftHeight _ _).inj θ k k' (congrArg Prod.fst e)
        (congrArg Prod.snd e)) fun k θ => h.conf.pos k θ, fun _ _ => rfl⟩
  have hne : ∀ c s t, M c s ≠ ellipseCurve m (flatness m θ₀) (flatness m θ₀) t := fun c s t e =>
    ellipse_ne_strand (n := n) h ⟨hε.le, le_rfl⟩ (ellipse_unit (θ := t) hε.ne') (f c) _
      (e.symm.trans (hM c s))
  set γ : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin 3) :=
    Fin.cases (fun t => cyl (ellipseRadius m θ₀ t, ellipseHeight m θ₀ t) t) fun c => M c with hγ
  obtain ⟨Lε, h0, hsucc⟩ : ∃ Lε : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (l + 1),
      (∀ t, Lε 0 t = cyl (ellipseRadius m θ₀ t, ellipseHeight m θ₀ t) t) ∧
        ∀ c t, Lε c.succ t = M c t := by
    refine ⟨Knot.Link.ofContDiff γ (fun i => ?_) (fun i => ?_) (fun i t => ?_)
      fun i j s t e => ?_, fun t => rfl, fun c t => rfl⟩
    · cases i using Fin.cases with
      | zero => exact contDiff_cyl ((hE.contDiff_r none).prodMk (hE.contDiff_z none)) contDiff_id
      | succ c => exact M.contDiff c
    · cases i using Fin.cases with
      | zero =>
        intro t
        simp [hγ, ellipse_add_two_pi, cyl, sin_add_two_pi, cos_add_two_pi]
      | succ c => exact M.periodic c
    · cases i using Fin.cases with
      | zero =>
        simpa [hγ] using deriv_cyl_ne_zero
          (P := fun t => (ellipseRadius m θ₀ t, ellipseHeight m θ₀ t))
          ((hE.contDiff_r none).prodMk (hE.contDiff_z none)) (fun _ => hE.pos none _) one_pos t
      | succ c => exact M.deriv_ne_zero c t
    · cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact ⟨rfl, (cyl_eq_cyl (hE.pos none _) (hE.pos none _) e).2⟩
        | succ c => exact absurd (e.symm.trans cyl_ellipse) (hne c t s)
      | succ c =>
        cases j using Fin.cases with
        | zero => exact absurd (e.trans cyl_ellipse) (hne c s t)
        | succ c' =>
          obtain ⟨hc, hk⟩ := M.injective e
          exact ⟨congrArg Fin.succ hc, hk⟩
  obtain ⟨C', hC', hεC⟩ := exists_isClosedBraid_axisWord (n := n) hm₀ h hread hf h0
    fun c t => (hsucc c t).trans (hM c t)
  have hstart : IsLoopJoin (fun t =>
      (stereoInv (ellipseCurve m (flatness m θ₀) (flatness m θ₀) t) : EuclideanSpace ℝ (Fin 4)))
      (strandPerm w) r (liftHeight a ((m : ℝ) + 2) θ₀ r z) f Lε.toSphere :=
    ⟨M, ⟨fun t => by rw [Knot.Link.toSphere_apply, h0, cyl_ellipse],
      fun c t => by rw [Knot.Link.toSphere_apply, hsucc]⟩, hM⟩
  obtain ⟨J₁, hJ₁, i₁⟩ := exists_line_of_ellipse hn hnm h hf hstart
  -- back to the closed braid
  have hline : IsConicParam (1 / 2) 0 0 1 := ⟨by norm_num, by norm_num, Or.inl rfl⟩
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have hsP : ∀ k, ContDiff ℝ ∞ (strandPos w k) := contDiff_strandPos w
  have hcS := isConfLoop_strandPos w
  obtain ⟨J₂, ⟨L₂, hJ₂, hL₂⟩, i₂⟩ := exists_loopJoin_move hf
    (fun _ => conic a 0 (1 / 2) 0 0 1)
    (fun u k θ => (1 - smoothTransition u) * r k θ + smoothTransition u * (strandPos w k θ).1)
    (fun u k θ => (1 - smoothTransition u) * z k θ + smoothTransition u * (strandPos w k θ).2)
    ((isAxis_conic hline).smooth.comp contDiff_snd)
    (fun k => ((contDiff_const.sub hs).mul ((h.conf.contDiff_r k).comp contDiff_snd)).add
      (hs.mul ((hsP k).fst.comp contDiff_snd)))
    (fun k => ((contDiff_const.sub hs).mul ((h.conf.contDiff_z k).comp contDiff_snd)).add
      (hs.mul ((hsP k).snd.comp contDiff_snd)))
    (fun _ => isAxis_conic hline)
    (fun u => ⟨fun k => (contDiff_const.mul (h.conf.contDiff_r k)).add
        (contDiff_const.mul (hsP k).fst),
      fun k => (contDiff_const.mul (h.conf.contDiff_z k)).add (contDiff_const.mul (hsP k).snd),
      fun k θ => by
        obtain ⟨h0, h1⟩ := smoothTransition_mem u
        nlinarith [h.one_le k θ, one_le_strandPos_fst w k θ],
      fun θ k j e1 e2 => by
        by_contra hkj
        obtain ⟨h0, h1⟩ := smoothTransition_mem u
        rcases hpat θ k j hkj with hp | hp <;> rw [mul_comm] at hp
        · exact convex_combination_ne_zero hp h0 h1 (by linear_combination e1)
        · exact convex_combination_ne_zero hp h0 h1 (by linear_combination e2),
      fun k θ => by simp only [h.conf.shift_r, hcS.shift_r],
      fun k θ => by simp only [h.conf.shift_z, hcS.shift_z]⟩)
    (fun u k θ t => stereoInv_ne_line (by norm_num) fun hy => by
      rw [cyl_apply_one] at hy
      rw [cyl_apply_zero]
      simp only at hy ⊢
      obtain ⟨h0, h1⟩ := smoothTransition_mem u
      have hpos : 0 < (1 - smoothTransition u) * r k θ +
          smoothTransition u * (strandPos w k θ).1 := by
        nlinarith [h.one_le k θ, one_le_strandPos_fst w k θ]
      have hsin : sin θ = 0 := (mul_eq_zero.1 hy).resolve_left hpos.ne'
      rcases sin_eq_zero_iff_cos_eq.1 hsin with hc | hc <;> rw [hc]
      · obtain ⟨j, hj, -⟩ := h.exists_slot k (θ := θ) (hc ▸ cos_le_one θ₀)
        rw [← hr k θ hc, hj]
        convert slot_ne_cut (n := n) j using 1
        ring
      · exact (by linarith : ((1 - smoothTransition u) * r k θ +
          smoothTransition u * (strandPos w k θ).1) * -1 < a).ne)
    (r₁ := fun k θ => (strandPos w k θ).1) (z₁ := fun k θ => (strandPos w k θ).2)
    (by rfl) (by rfl) (by simp) (by simp) (by simp) (by simp) hJ₁
  have hCL : ∀ c t, L₂ c t = C c t := fun c t => (hL₂ c t).trans (hC c t).symm
  have hoff : ∀ c t, 0 < (C c t 0 - a) ^ 2 + C c t 1 ^ 2 := fun c t => by
    by_contra hle
    have h1 : C c t 1 = 0 := by nlinarith [sq_nonneg (C c t 0 - a), sq_nonneg (C c t 1)]
    have h0 : C c t 0 = a := by nlinarith [sq_nonneg (C c t 0 - a), sq_nonneg (C c t 1)]
    rw [hC] at h0 h1
    rw [cyl_apply_one] at h1
    rw [cyl_apply_zero] at h0
    have hsin : sin (per c * t) = 0 :=
      (mul_eq_zero.1 h1).resolve_left (by linarith [one_le_strandPos_fst w (f c) (per c * t)])
    rcases sin_eq_zero_iff_cos_eq.1 hsin with hc | hc <;> simp only [per] at hc <;> rw [hc] at h0
    · obtain ⟨j, hj, -⟩ := h.exists_slot (f c) (θ := per c * t) (hc ▸ cos_le_one θ₀)
      rw [← hr _ _ hc, hj, mul_one] at h0
      exact slot_ne_cut j h0
    · linarith [one_le_strandPos_fst w (f c) (Function.minimalPeriod (strandPerm w) (f c) * t)]
  -- the squash
  have hann : ∀ {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}, L'.IsAnnular →
      ∀ c s t, (stereoInv (L' c s) : EuclideanSpace ℝ (Fin 4)) ≠ axisCurve t :=
    fun h' c s t => stereoInv_ne_axisCurve (by linarith [(h' c s).1.1]) t
  obtain ⟨τ, F, hFc, hF0, hF1, hFa⟩ := hiso
  obtain ⟨JK, hJK⟩ := exists_isJoin isAxis_axisCurve K (hann (hF1 ▸ hFa 1))
  have i₃ : J₂.IsotopicB JK := isotopicB_of_joinFamily
    (fun u => conic ((1 - smoothTransition u) * a) 0 (1 / 2) 0 0 1)
    (fun u c t => slide a (smoothTransition u) (C c t))
    (contDiff_conic (by fun_prop) contDiff_const contDiff_const contDiff_const contDiff_const
      contDiff_const contDiff_snd fun _ => hline)
    (fun c => contDiff_slide hs ((C.contDiff c).comp contDiff_snd) fun p => hoff c p.2)
    (fun u _ => isAxis_conic hline)
    (fun u _ c t => congrArg (slide a (smoothTransition u)) (C.periodic c t))
    (fun u _ c t => deriv_slide_comp_ne_zero (smoothTransition_mem u) (C.contDiff c) (hoff c)
      (C.deriv_ne_zero c t))
    (fun u _ i j s t e => C.injective
      (slide_injective (smoothTransition_mem u) (hoff i s) (hoff j t) e))
    (fun u _ c s t => stereoInv_ne_line (by norm_num) fun hy h0 => by
      have := slide_off_line (smoothTransition_mem u) (hoff c s)
      simp [hy, h0] at this)
    hJ₂ hJK (fun t => by simp) (fun t => by simpa using conic_zero_eq_axisCurve t)
    (fun c t => by simp [slide_zero, hCL]) fun c t => by simp [slide_one, hK, pushMap_zero]
  -- the annular isotopy
  obtain ⟨J, hJ⟩ := exists_isJoin isAxis_axisCurve L (hann hL)
  set π' : Equiv.Perm (Fin (l + 1)) := Equiv.Perm.decomposeFin.symm (0, τ) with hπ'
  have hJτ : IsJoin axisCurve (L.reindex τ) (J.reindex π') := by
    refine ⟨fun t => ?_, fun c t => ?_⟩
    · show ((J (π' 0) t : EuclideanSpace ℝ (Fin 4))) = _
      simpa [hπ'] using hJ.1 t
    · show J (π' c.succ) t = stereoInv (L (τ c) t)
      simpa [hπ'] using hJ.2 (τ c) t
  have i₄ : (J.reindex π').IsotopicB JK := isotopicB_of_joinFamily (fun _ => axisCurve)
    (fun u c => F u c) (isAxis_axisCurve.smooth.comp contDiff_snd)
    (fun c => Knot.Link.contMDiff_prod_iff_contDiff.1 (hFc c)) (fun _ _ => isAxis_axisCurve)
    (fun u _ => (F u).periodic) (fun u _ => (F u).deriv_ne_zero)
    (fun u _ i j s t => (F u).injective) (fun u _ => hann (hFa u)) hJτ hJK (fun _ => rfl)
    (fun _ => rfl) (fun c t => by rw [hF0]) fun c t => by rw [hF1]
  exact ⟨J, C', hJ, hC', π', i₄.trans <| i₃.symm.trans <| i₂.symm.trans <| i₁.symm.trans
    hεC.toSphere⟩

end FloerLinks.GrigsbyNi
