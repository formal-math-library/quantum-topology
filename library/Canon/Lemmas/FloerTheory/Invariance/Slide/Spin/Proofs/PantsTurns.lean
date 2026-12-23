/-
Lemmas only: turns along the sides of the thin circles on the pants.
-/
import Canon.Lemmas.FloerTheory.Invariance.Slide.Spin.Proofs.PantsHoles

/-!
# Turns beside the thin circles

On the enlarged pants less small discs about a corner on each of the kept and the old circle, a
function which turns as a lift on the two sides of these circles turns twice the other way round
each hole and twice round each corner.  The thin kept circle holds the kept hole and, on its outer
side only, the kept corner.  The thin slid circle holds both holes, the kept corner and, on its
outer side only, the other one.  So the function turns as a lift on their sides as well.

## Main results

* `FloerTheory.Slide.winds_thin_sides`
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Function PoleDegree EulerVect FloerAnalysis FloerAnalysis.HS
open FloerAnalysis.SpinClass FarFloer.Signs

noncomputable section

namespace FloerTheory.Slide

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {K : Set S} {B : SlideFrame S d K} {ν η : ℝ}

/-- **Turns beside the thin circles on the pants.** -/
theorem winds_thin_sides (P : IsThinParam B ν η) {c₀ R₀ ck Rk co Ro c R : ℝ}
    (hc₀ : c₀ = (B.shape.outLeft + B.shape.outRight) / 2)
    (hR₀ : R₀ = (B.shape.outRight - B.shape.outLeft) / 2)
    (hck : ck = (B.shape.keptLeft + B.shape.keptRight) / 2)
    (hRk : Rk = (B.shape.keptRight - B.shape.keptLeft) / 2)
    (hco : co = (B.shape.oldLeft + B.shape.oldRight) / 2)
    (hRo : Ro = (B.shape.oldRight - B.shape.oldLeft) / 2)
    (hc : c = (B.shape.oldLeft + η + (B.shape.keptRight + η)) / 2)
    (hR : R = (B.shape.keptRight + η - (B.shape.oldLeft + η)) / 2)
    {zk zo : ℂ} (hk₀ : dist zk (ck : ℂ) = Rk) (hk₁ : dist zk ((ck + η / 2 : ℝ) : ℂ) = Rk)
    (ho₀ : dist zo (co : ℂ) = Ro) (ho₁ : thinForm B ν η zo = 0)
    {δ' : ℝ} (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ B.δ)
    (hband : ∀ y : ℝ, |y| ≤ 2 → dist (profileMap (fun x => (slidProfile B ν η x)⁻¹) zk) (c : ℂ) <
      roundRadius R δ' y)
    {d ε : ℝ} (hd : 0 < d) (hd4 : d ≤ 1 / 4) (hε0 : 0 < ε) (hεδ : ε ≤ B.δ)
    (hεk : roundRadius Rk B.δ (-d) + ε < Rk ∧ Rk + ε ≤ roundRadius Rk B.δ d)
    (hεo : roundRadius Ro B.δ (-d) + ε < Ro ∧ Ro + ε ≤ roundRadius Ro B.δ d)
    {G : Set ℂ} (hG : ∀ u : ℂ, dist u (c₀ : ℂ) ≤ R₀ + 8 * B.δ →
      Rk - 8 * B.δ ≤ dist u (ck : ℂ) → Ro - 8 * B.δ ≤ dist u (co : ℂ) →
      ε ≤ dist u zk → ε ≤ dist u zo → u ∈ G)
    {f : ℂ → ℂ} (hf : ContinuousOn f G) (hf0 : ∀ u ∈ G, f u ≠ 0) {τ : ℤ}
    (hk : ∀ s : ℤ, s = 1 ∨ s = -1 →
      Winds (fun θ => f ((ck : ℂ) + roundRadius Rk B.δ (s * d) * rim θ)) ((s - 1) * τ))
    (ho : ∀ s : ℤ, s = 1 ∨ s = -1 →
      Winds (fun θ => f ((co : ℂ) + roundRadius Ro B.δ (s * d) * rim θ)) ((s - 1) * τ))
    {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ((∀ θ, ((ck + η / 2 : ℝ) : ℂ) + roundRadius Rk δ' (s * d) * rim θ ∈
        closedBall (c₀ : ℂ) (R₀ + 8 * B.δ) \ ⋃ i ∈ (Finset.univ : Finset (Fin 4)),
          ball (![(ck : ℂ), co, zk, zo] i) (![Rk - 8 * B.δ, Ro - 8 * B.δ, ε, ε] i)) →
      Winds (fun θ => f (((ck + η / 2 : ℝ) : ℂ) + roundRadius Rk δ' (s * d) * rim θ))
        ((s - 1) * τ)) ∧
    ((∀ θ, profileMap (slidProfile B ν η) ((c : ℂ) + roundRadius R δ' (s * d) * rim θ) ∈
        closedBall (c₀ : ℂ) (R₀ + 8 * B.δ) \ ⋃ i ∈ (Finset.univ : Finset (Fin 4)),
          ball (![(ck : ℂ), co, zk, zo] i) (![Rk - 8 * B.δ, Ro - 8 * B.δ, ε, ε] i)) →
      Winds (fun θ => f (profileMap (slidProfile B ν η)
        ((c : ℂ) + roundRadius R δ' (s * d) * rim θ))) ((s - 1) * τ)) := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have hη := P.η_pos; have := P.η_le
  have hkeptdist := fun z => (pants_dist B z).1
  have holddist := fun z => (pants_dist B z).2
  simp only [← hc₀, ← hR₀, ← hck, ← hRk, ← hco, ← hRo] at hkeptdist holddist
  have hRk0 : 16 * B.δ ≤ 2 * Rk := by linarith
  have hRo0 : 16 * B.δ ≤ 2 * Ro := by linarith
  obtain ⟨-, a₁, a₂⟩ := roundRadius_sides (δ := B.δ) (show 0 < Rk by linarith) hδ hd
  obtain ⟨-, a₃, a₄⟩ := roundRadius_sides (δ := B.δ) (show 0 < Ro by linarith) hδ hd
  have habs : ∀ s : ℤ, s = 1 ∨ s = -1 → |(s : ℝ) * d| ≤ 2 := fun s hs => by
    rcases hs with rfl | rfl <;> simp [abs_of_pos hd] <;> linarith
  have bk := fun y (hy : |y| ≤ 2) =>
    abs_le.1 (abs_roundRadius_sub_le (R := Rk) (δ := B.δ) (by linarith) hδ hy)
  have bo := fun y (hy : |y| ≤ 2) =>
    abs_le.1 (abs_roundRadius_sub_le (R := Ro) (δ := B.δ) (by linarith) hδ hy)
  have bk₁ := bk (-d) (by rw [abs_neg, abs_of_pos hd]; linarith)
  have bk₂ := bk d (by rw [abs_of_pos hd]; linarith)
  have bo₁ := bo (-d) (by rw [abs_neg, abs_of_pos hd]; linarith)
  have bo₂ := bo d (by rw [abs_of_pos hd]; linarith)
  -- the turns round the four holes
  have hk' := hk (-1) (Or.inr rfl); have hk'' := hk 1 (Or.inl rfl)
  have ho' := ho (-1) (Or.inr rfl); have ho'' := ho 1 (Or.inl rfl)
  simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hk' hk'' ho' ho''
  obtain ⟨hmk, hmk'⟩ := winds_ring hf hf0 (r := Rk - 8 * B.δ) hk₀ (by linarith) hε0
    (by linarith [bk₁.1]) hεk.1 hεk.2 (fun u h₁ h₂ h₃ => by
      obtain ⟨e₁, e₂⟩ := hkeptdist u (by linarith [bk₂.2])
      obtain ⟨-, e₃⟩ := holddist zo (by linarith)
      refine hG u e₁.le h₁ (by linarith) (not_lt.1 h₃) ?_
      linarith [dist_triangle zo u (ck : ℂ), dist_comm zo u, bk₂.2]) hk' hk''
  obtain ⟨hmo, hmo'⟩ := winds_ring hf hf0 (r := Ro - 8 * B.δ) ho₀ (by linarith) hε0
    (by linarith [bo₁.1]) hεo.1 hεo.2 (fun u h₁ h₂ h₃ => by
      obtain ⟨e₁, e₂⟩ := holddist u (by linarith [bo₂.2])
      obtain ⟨-, e₃⟩ := hkeptdist zk (by linarith)
      refine hG u e₁.le (by linarith) h₁ ?_ (not_lt.1 h₃)
      linarith [dist_triangle zk u (co : ℂ), dist_comm zk u, bo₂.2]) ho' ho''
  set cen : Fin 4 → ℂ := ![(ck : ℂ), co, zk, zo] with hcen
  set rad : Fin 4 → ℝ := ![Rk - 8 * B.δ, Ro - 8 * B.δ, ε, ε] with hrad
  set m : Fin 4 → ℤ := ![-2 * τ, -2 * τ, 2 * τ, 2 * τ] with hm
  have hwm : ∀ i, Winds (fun θ => f (cen i + rad i * rim θ)) (m i) := by
    intro i
    fin_cases i <;> simp only [hcen, hrad, hm, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk]
    · convert hmk using 1; ring
    · convert hmo using 1; ring
    · convert hmk' using 1; ring
    · convert hmo' using 1; ring
  have hCG : closedBall (c₀ : ℂ) (R₀ + 8 * B.δ) \
      ⋃ i ∈ (Finset.univ : Finset (Fin 4)), ball (cen i) (rad i) ⊆ G := fun u hu => by
    have hout : ∀ i, rad i ≤ dist u (cen i) := fun i => not_lt.1 fun h =>
      hu.2 (mem_iUnion₂.2 ⟨i, Finset.mem_univ i, h⟩)
    exact hG u hu.1 (hout 0) (hout 1) (hout 2) (hout 3)
  have hrad0 : ∀ i, 0 < rad i := fun i => by
    fin_cases i <;> simp [hrad] <;> linarith
  have hsub : ∀ i, closedBall (cen i) (rad i) ⊆ closedBall (c₀ : ℂ) (R₀ + 8 * B.δ) := by
    intro i u hu
    rw [mem_closedBall] at hu ⊢
    fin_cases i <;> simp only [hcen, hrad, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk] at hu
    · exact (hkeptdist u (by linarith)).1.le
    · exact (holddist u (by linarith)).1.le
    · exact (hkeptdist u (by linarith [dist_triangle u zk (ck : ℂ)])).1.le
    · exact (holddist u (by linarith [dist_triangle u zo (co : ℂ)])).1.le
  have hdisj : ∀ i j, i ≠ j → Disjoint (closedBall (cen i) (rad i)) (closedBall (cen j) (rad j)) :=
    fun i j hij => closedBall_disjoint_closedBall (four_discs (a := ck) (b := co) (A := Rk)
      (A' := Ro) (η := 8 * B.δ) (by linarith) (by linarith) hk₀ ho₀ hε0.le (by linarith)
      (by linarith) hij)
  have hloop : ∀ (ζ : ℝ → ℂ), Continuous ζ → Periodic ζ (2 * π) →
      (∀ θ, ζ θ ∈ closedBall (c₀ : ℂ) (R₀ + 8 * B.δ) \
        ⋃ i ∈ (Finset.univ : Finset (Fin 4)), ball (cen i) (rad i)) →
      ∀ n : Fin 4 → ℤ, (∀ i, Winds (fun θ => ζ θ - cen i) (n i)) →
      Winds (fun θ => f (ζ θ)) (∑ i, m i * n i) := fun ζ hζ hζp hζC n hn =>
    winds_of_holes (convex_closedBall _ _) isClosed_closedBall Finset.univ
      (fun i _ => hrad0 i) (fun i _ => hsub i) (fun i _ j _ hij => hdisj i j hij) hζ hζp hζC
      (fun i _ => hn i) (hf.mono hCG) (fun u hu => hf0 u (hCG hu)) fun i _ => hwm i
  have hs2 := habs s hs
  refine ⟨fun hmem => ?_, fun hmem => ?_⟩
  · -- the thin kept circle
    set ρ := roundRadius Rk δ' (s * d) with hρ
    obtain ⟨-, g₁, g₂⟩ := roundRadius_sides (δ := δ') (show 0 < Rk by linarith) hδ'0 hd
    have bρ : Rk - 4 * B.δ ≤ ρ ∧ ρ ≤ Rk + 4 * B.δ := by
      have := abs_le.1 (abs_roundRadius_sub_le (R := Rk) (δ := δ') (by linarith) hδ'0 hs2)
      constructor <;> linarith
    have e₁ : dist (ck : ℂ) ((ck + η / 2 : ℝ) : ℂ) = η / 2 := by
      rw [dist_ofReal_ofReal, abs_of_nonpos (by linarith)]; ring
    have e₂ : dist (co : ℂ) ((ck + η / 2 : ℝ) : ℂ) = ck + η / 2 - co := by
      rw [dist_ofReal_ofReal, abs_of_nonpos (by linarith)]; ring
    have e₃ : Rk + 5 * B.δ - η / 2 < dist zo ((ck + η / 2 : ℝ) : ℂ) := by
      linarith [(holddist zo (by linarith)).2, dist_triangle zo ((ck + η / 2 : ℝ) : ℂ) (ck : ℂ),
        dist_comm (ck : ℂ) ((ck + η / 2 : ℝ) : ℂ)]
    have hgen := hloop _ (by fun_prop [rim]) (fun θ => by simp only [periodic_rim θ]) hmem
    obtain ⟨ts, hts, hsum⟩ : ∃ ts : ℤ, (ρ > Rk ∧ ts = 1 ∨ ρ < Rk ∧ ts = 0) ∧
        -2 * τ + 2 * τ * ts = (s - 1) * τ := by
      rcases hs with rfl | rfl
      · exact ⟨1, Or.inl ⟨by simpa [hρ] using g₂, rfl⟩, by ring⟩
      · exact ⟨0, Or.inr ⟨by simpa [hρ] using g₁, rfl⟩, by ring⟩
    have h := hgen ![1, 0, ts, 0] fun i => by
      fin_cases i <;> simp only [hcen, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk]
      · exact winds_circle_inside (by rw [e₁]; linarith)
      · exact winds_circle_outside (by linarith) (by rw [e₂]; linarith)
      · rcases hts with ⟨h, rfl⟩ | ⟨h, rfl⟩
        · exact winds_circle_inside (by rw [hk₁]; exact h)
        · exact winds_circle_outside (by linarith) (by rw [hk₁]; exact h)
      · exact winds_circle_outside (by linarith) (by linarith)
    convert h using 1
    simp [Fin.sum_univ_four, hm]
    linarith [hsum]
  · -- the thin slid circle
    set k := slidProfile B ν η with hkdef
    have hk0 := P.slidProfile_pos
    have hR0 : 0 < R := by linarith
    set ρ := roundRadius R δ' (s * d) with hρ
    obtain ⟨-, g₁, g₂⟩ := roundRadius_sides (δ := δ') hR0 hδ'0 hd
    have bρ : R - 4 * B.δ ≤ ρ := by
      have := abs_le.1 (abs_roundRadius_sub_le (R := R) (δ := δ') hR0 hδ'0 hs2)
      linarith
    set Q : ℂ → ℂ := profileMap fun x => (k x)⁻¹ with hQ
    have hreal : ∀ x : ℝ, Q (x : ℂ) = x := fun x => Complex.ext (by simp [hQ]) (by simp [hQ])
    have hwind : ∀ (p : ℂ) (n : ℤ),
        (dist (Q p) (c : ℂ) < ρ ∧ n = 1 ∨ ρ < dist (Q p) (c : ℂ) ∧ n = 0) →
        Winds (fun θ => profileMap k ((c : ℂ) + ρ * rim θ) - p) n := by
      intro p n h
      have hρ0 : 0 ≤ ρ := by linarith
      have hne : ∀ θ, (c : ℂ) + ρ * rim θ ≠ Q p := fun θ e => by
        have e' : dist (Q p) (c : ℂ) = ρ := by
          rw [← e, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_rim, mul_one,
            Complex.norm_real, Real.norm_of_nonneg hρ0]
        rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
      have hw : Winds (fun θ => (c : ℂ) + ρ * rim θ - Q p) n := by
        rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
        · exact winds_circle_inside h
        · exact winds_circle_outside hρ0 h
      have := winds_profileMap_sub P.contDiff_slidProfile.continuous hk0 hne hw
      rwa [(profileMap_inv hk0 p).2] at this
    have hgen := hloop _ ((continuous_profileMap P.contDiff_slidProfile.continuous).comp
      (f := fun θ => (c : ℂ) + ρ * rim θ) (by fun_prop [rim]))
      (fun θ => by simp only [comp_apply, periodic_rim θ]) hmem
    have e₁ : dist (Q (ck : ℂ)) (c : ℂ) < ρ := by
      rw [hreal, dist_ofReal_ofReal, abs_lt]; constructor <;> linarith
    have e₂ : dist (Q (co : ℂ)) (c : ℂ) < ρ := by
      rw [hreal, dist_ofReal_ofReal, abs_lt]; constructor <;> linarith
    have e₄ : dist (Q zo) (c : ℂ) = R := hc ▸ hR ▸ (dist_preimage_iff P zo).2.2 ho₁
    obtain ⟨ts, hts, hsum⟩ : ∃ ts : ℤ, (dist (Q zo) (c : ℂ) < ρ ∧ ts = 1 ∨
        ρ < dist (Q zo) (c : ℂ) ∧ ts = 0) ∧ -2 * τ + 2 * τ * ts = (s - 1) * τ := by
      rw [e₄]
      rcases hs with rfl | rfl
      · exact ⟨1, Or.inl ⟨by simpa [hρ] using g₂, rfl⟩, by ring⟩
      · exact ⟨0, Or.inr ⟨by simpa [hρ] using g₁, rfl⟩, by ring⟩
    have h := hgen ![1, 1, 1, ts] fun i => by
      fin_cases i <;> simp only [hcen, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk, comp_apply]
      exacts [hwind _ _ (Or.inl ⟨e₁, rfl⟩), hwind _ _ (Or.inl ⟨e₂, rfl⟩),
        hwind _ _ (Or.inl ⟨hband _ hs2, rfl⟩), hwind _ _ hts]
    rw [show ∑ i, m i * ![1, 1, 1, ts] i = (s - 1) * τ by
      simp [Fin.sum_univ_four, hm]; linarith [hsum]] at h
    exact h

end FloerTheory.Slide

end
