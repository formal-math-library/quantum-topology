/-
The transverse isotopy class of the links near a transverse polygonal path.
-/
import Canon.Lemmas.Knot.Transverse.ContactPath
import Canon.Lemmas.Knot.Transverse.TransverseIsotopy
import Canon.Knot.Transverse.BraidAxis

/-!
# The links near a transverse polygonal path

`Knot.NearTransverseIso q L` says that all links near the family of paths `q` are transversely
isotopic to `L`.  For families of transverse polygonal paths this class does not change under a
small displacement that keeps the bounds for increments and speed
(`Knot.IsTransPath.nearTransverseIso_of_close`), and so neither along a linear deformation
through injective transverse polygonal paths
(`Knot.IsTransPath.nearTransverseIso_of_segment`).  If all edges of such a path run
counterclockwise about the axis, the class contains a closed braid
(`Knot.IsTransPath.exists_closedBraid`).
-/

open scoped InnerProductSpace Manifold ContDiff

open PolyLink

noncomputable section

namespace Knot

variable {n : ℕ}

/-- All links that are near the family of paths `q`, at some scale and distance, are transversely
isotopic to the link `L`. -/
def NearTransverseIso (q : Fin n → ℝ → R3) (L : Link (𝓡 3) R3 n) : Prop :=
  ∃ ρ, 0 < ρ ∧ ∃ ε, 0 < ε ∧ ∀ M : Link (𝓡 3) R3 n, IsNear q ρ ε M → L.TransverselyIsotopic M

/-- **Two links near a common centre.**  Let `f` be far separated and let two links stay within
`e < c / 2` of it.  If their velocities pair positively with the contact directions of their
convex combinations, and at nearby parameters with a fixed contact direction, they are
transversely isotopic by the straight-line isotopy. -/
theorem Link.transverselyIsotopic_of_contactDir (M M' : Link (𝓡 3) R3 n) {f : Fin n → ℝ → R3}
    {r c e : ℝ} (hfar : FarSep f r c) (he : e < c / 2)
    (hM : ∀ i t, ‖M i t - f i t‖ ≤ e) (hM' : ∀ i t, ‖M' i t - f i t‖ ≤ e)
    (hdir : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ i t,
      0 < ⟪deriv (M i) t, contactDir ((1 - a) • M i t + a • M' i t)⟫_ℝ ∧
        0 < ⟪deriv (M' i) t, contactDir ((1 - a) • M i t + a • M' i t)⟫_ℝ)
    (hloc : ∀ i s τ, s ≤ τ → τ ≤ s + r →
      0 < ⟪deriv (M i) τ, contactDir (f i s)⟫_ℝ ∧ 0 < ⟪deriv (M' i) τ, contactDir (f i s)⟫_ℝ) :
    M.TransverselyIsotopic M' := by
  have hd : ∀ (K : Link (𝓡 3) R3 n) (i : Fin n), Differentiable ℝ (K i) := fun K i =>
    (K.contDiff i).differentiable (by simp)
  have hconv : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ (x y : ℝ), 0 < x → 0 < y →
      0 < (1 - a) * x + a * y := by
    intro a ha x y hx hy
    rcases ha.2.lt_or_eq with hlt | heq
    · linarith [mul_pos (sub_pos.2 hlt) hx, mul_nonneg ha.1 hy.le]
    · rw [heq]
      linarith
  refine Link.transverselyIsotopic_of_segment M M' (fun a ha i t => ?_) fun a ha => ?_
  · rw [standardContactForm_eq_inner, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact hconv a ha _ _ (hdir a ha i t).1 (hdir a ha i t).2
  · refine eq_of_farSep_of_close hfar (g := fun i t => (1 - a) • M i t + a • M' i t)
      (fun i t => ?_) (fun i t => ?_) fun i s t hst ht => ?_
    · show (1 - a) • M i (t + 2 * Real.pi) + a • M' i (t + 2 * Real.pi) = _
      rw [M.periodic i t, M'.periodic i t]
    · have e1 : (1 - a) • M i t + a • M' i t - f i t =
          (1 - a) • (M i t - f i t) + a • (M' i t - f i t) := by module
      refine lt_of_le_of_lt ?_ he
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.1, Real.norm_of_nonneg (sub_nonneg.2 ha.2)]
      have h1 := mul_le_mul_of_nonneg_left (hM i t) (sub_nonneg.2 ha.2)
      have h2 := mul_le_mul_of_nonneg_left (hM' i t) ha.1
      linarith
    · have hdiff : Differentiable ℝ fun t => (1 - a) • M i t + a • M' i t :=
        ((hd M i).const_smul (1 - a)).add ((hd M' i).const_smul a)
      refine ne_of_inner_deriv_pos hdiff hst (w := contactDir (f i s)) fun τ hτ => ?_
      rw [Link.deriv_segment M M' a i τ, inner_add_left, real_inner_smul_left,
        real_inner_smul_left]
      obtain ⟨h1, h2⟩ := hloc i s τ hτ.1 (hτ.2.trans ht)
      exact hconv a ha _ _ h1 h2

namespace IsTransPath

variable {B B' : Fin n → Set ℝ} {γ γ' μ C c : ℝ} {q q' : Fin n → ℝ → R3}

/-- A family of transverse paths close to a far separated one is injective. -/
theorem injective_of_close (h : IsTransPath B γ μ C q) (h' : IsTransPath B' γ' μ C q')
    (hfar : FarSep q (μ / (8 * C ^ 2)) c) (hclose : ∀ i t, ‖q' i t - q i t‖ < c / 2) :
    ∀ i j s t, q' i s = q' j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  refine eq_of_farSep_of_close hfar h'.periodic hclose fun i s t hst ht => ?_
  have := h.rate_pos
  have := h.speed_pos
  have e : μ / (4 * C ^ 2) = μ / (8 * C ^ 2) + μ / (8 * C ^ 2) := by ring
  exact (h'.monoRate i (x := s) (X := q' i s) (by rw [sub_self, norm_zero]; positivity)).ne
    (by positivity) (by linarith [show (0 : ℝ) < μ / (4 * C ^ 2) by positivity]) hst
    (by linarith [show (0 : ℝ) < μ / (8 * C ^ 2) by positivity])

/-- **A small displacement keeps the class.**  If two families of transverse polygonal paths with
the same bounds are close compared with the bounds and with the far separation of the first, and
the links near the first are transversely isotopic to `L`, so are the links near the second. -/
theorem nearTransverseIso_of_close (h : IsTransPath B γ μ C q) (h' : IsTransPath B' γ' μ C q')
    (hfar : FarSep q (μ / (8 * C ^ 2)) c) (hc : 0 < c)
    (hclose : ∀ i t, ‖q' i t - q i t‖ ≤ min (μ / (16 * C)) (c / 8)) {L : Link (𝓡 3) R3 n}
    (hL : NearTransverseIso q L) : NearTransverseIso q' L := by
  obtain ⟨ρ₀, hρ₀, ε₀, hε₀, H⟩ := hL
  have hμ := h.rate_pos
  have hC := h.speed_pos
  set r := μ / (8 * C ^ 2) with hrdef
  set η := min (μ / (16 * C)) (c / 8) with hηdef
  have hr : 0 < r := by positivity
  have hη : 0 < η := lt_min (by positivity) (by linarith)
  have hη1 : η ≤ μ / (16 * C) := min_le_left _ _
  have hη2 : η ≤ c / 8 := min_le_right _ _
  have e2 : μ / (4 * C ^ 2) = r + r := by rw [hrdef]; ring
  have e3 : μ / (4 * C) = 4 * (μ / (16 * C)) := by ring
  have hinj : ∀ i j s t, q i s = q j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
    h.injective_of_close h hfar fun i t => by rw [sub_self, norm_zero]; linarith
  obtain ⟨M, hM⟩ := Link.exists_isNear (fun i => h.continuous i) h.periodic
    (show 0 < μ / (4 * C ^ 2) by positivity) hinj (fun i => h.locDir i)
    (lt_min hρ₀ hr) (lt_min hε₀ hη)
  refine ⟨r, hr, η, hη, fun M' hM' => (H M (hM.mono (min_le_left _ _) (min_le_left _ _))).trans ?_⟩
  have hMn := hM.mono (ρ' := r) (ε' := η) (min_le_right _ _) (min_le_right _ _)
  -- a combination is within `2 η` of both paths
  have hX : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ i t,
      ‖(1 - a) • M i t + a • M' i t - q i t‖ ≤ 2 * η ∧
        ‖(1 - a) • M i t + a • M' i t - q' i t‖ ≤ 2 * η := by
    intro a ha i t
    have hconv : ∀ (p y z : R3), ‖y - p‖ ≤ 2 * η → ‖z - p‖ ≤ 2 * η →
        ‖(1 - a) • y + a • z - p‖ ≤ 2 * η := by
      intro p y z hy hz
      have e : (1 - a) • y + a • z - p = (1 - a) • (y - p) + a • (z - p) := by module
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.1, Real.norm_of_nonneg (sub_nonneg.2 ha.2)]
      have h1 := mul_le_mul_of_nonneg_left hy (sub_nonneg.2 ha.2)
      have h2 := mul_le_mul_of_nonneg_left hz ha.1
      linarith
    have h1 := hMn.1 i t
    have h2 := hM'.1 i t
    have h3 := hclose i t
    have h4 := norm_sub_le_norm_sub_add_norm_sub (M' i t) (q' i t) (q i t)
    have h5 := norm_sub_le_norm_sub_add_norm_sub (M i t) (q i t) (q' i t)
    rw [norm_sub_rev (q i t) (q' i t)] at h5
    exact ⟨hconv _ _ _ (by linarith) (by linarith), hconv _ _ _ (by linarith) (by linarith)⟩
  -- the velocities have positive component in the directions `contactDir` of nearby points
  have hdir : ∀ i x Y τ, x - r ≤ τ → τ ≤ x + r →
      ‖Y - q i x‖ ≤ μ / (4 * C) → ‖Y - q' i x‖ ≤ μ / (4 * C) →
      0 < ⟪deriv (M i) τ, contactDir Y⟫_ℝ ∧ 0 < ⟪deriv (M' i) τ, contactDir Y⟫_ℝ := fun i x Y τ
      h1 h2 hY hY' =>
    ⟨hMn.2 i τ (contactDir Y) (μ / 2) (by positivity)
      ((h.monoRate i hY).mono (by linarith) (by linarith)),
    hM'.2 i τ (contactDir Y) (μ / 2) (by positivity)
      ((h'.monoRate i hY').mono (by linarith) (by linarith))⟩
  refine Link.transverselyIsotopic_of_contactDir M M' hfar (e := 2 * η) (by linarith)
    (fun i t => (hMn.1 i t).trans (by linarith)) (fun i t => ?_) (fun a ha i t => ?_)
    fun i s τ h1 h2 => ?_
  · have h4 := norm_sub_le_norm_sub_add_norm_sub (M' i t) (q' i t) (q i t)
    linarith [hclose i t, hM'.1 i t]
  · obtain ⟨h1, h2⟩ := hX a ha i t
    exact hdir i t _ t (by linarith) (by linarith) (by linarith) (by linarith)
  · refine hdir i s _ τ (by linarith) h2 ?_ ?_
    · rw [sub_self, norm_zero]
      positivity
    · rw [norm_sub_rev]
      linarith [hclose i s]

/-- **A linear deformation keeps the class.**  If all members of the straight-line deformation
between two families of paths are injective families of transverse polygonal paths with the same
bounds, the links near both ends are transversely isotopic to the same links. -/
theorem nearTransverseIso_of_segment
    (h : ∀ u ∈ Set.Icc (0 : ℝ) 1, IsTransPath B γ μ C fun i t => (1 - u) • q i t + u • q' i t)
    (hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i j s t,
      (1 - u) • q i s + u • q' i s = (1 - u) • q j t + u • q' j t →
        i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    {L : Link (𝓡 3) R3 n} (hL : NearTransverseIso q L) : NearTransverseIso q' L := by
  set Q : ℝ → Fin n → ℝ → R3 := fun u i t => (1 - u) • q i t + u • q' i t with hQ
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e0 : Q 0 = q := by funext i t; simp [hQ]
  have e1 : Q 1 = q' := by funext i t; simp [hQ]
  have hq : IsTransPath B γ μ C q := e0 ▸ h 0 h0
  have hq' : IsTransPath B γ μ C q' := e1 ▸ h 1 h1
  have hμ := hq.rate_pos
  have hC := hq.speed_pos
  obtain ⟨c, hc, hfar⟩ := exists_farSep (K := Set.Icc (0 : ℝ) 1) (fun u => Q u.1)
    (fun i => by
      have h1 : Continuous fun x : Set.Icc (0 : ℝ) 1 × ℝ => (x.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub h1).smul ((hq.continuous i).comp continuous_snd)).add
        (h1.smul ((hq'.continuous i).comp continuous_snd)))
    (fun u i => (h u.1 u.2).periodic i) (fun u i j s t => hinj u.1 u.2 i j s t)
    (show 0 < μ / (8 * C ^ 2) by positivity)
  -- the paths differ by a bounded amount
  have hD : ∀ i, ∃ D, ∀ t, ‖q' i t - q i t‖ ≤ D := fun i => by
    have hper : Function.Periodic (fun t => ‖q' i t - q i t‖) (2 * Real.pi) := fun t => by
      simp only [hq.periodic i t, hq'.periodic i t]
    obtain ⟨D, hD⟩ := (hper.compact_of_continuous Real.two_pi_pos.ne'
      ((hq'.continuous i).sub (hq.continuous i)).norm).bddAbove
    exact ⟨D, fun t => hD ⟨t, rfl⟩⟩
  choose D hD using hD
  obtain ⟨D₀, hD₀⟩ := (Set.finite_range D).bddAbove
  set η := min (μ / (16 * C)) (c / 8) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (max D₀ 0 / η)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have key : ∀ k : ℕ, k ≤ N → NearTransverseIso (Q (k / N)) L := by
    intro k
    induction k with
    | zero => intro _; simpa [e0] using hL
    | succ k ih =>
      intro hk
      have hk' : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
      have hu : ((k : ℕ) / N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, by rw [div_le_one hN0]; linarith⟩
      have hu' : (((k + 1 : ℕ) : ℝ) / N) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, by rw [div_le_one hN0]; push_cast; linarith⟩
      refine (h _ hu).nearTransverseIso_of_close (h _ hu') (hfar ⟨_, hu⟩) hc (fun i t => ?_)
        (ih (by omega))
      have e : (1 - ((k + 1 : ℕ) : ℝ) / N) • q i t + (((k + 1 : ℕ) : ℝ) / N) • q' i t -
          ((1 - (k : ℝ) / N) • q i t + ((k : ℝ) / N) • q' i t) =
          (1 / (N : ℝ)) • (q' i t - q i t) := by
        rw [show ((k + 1 : ℕ) : ℝ) / N = (k : ℝ) / N + 1 / N by push_cast; ring]
        module
      rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
      have h2 : ‖q' i t - q i t‖ ≤ max D₀ 0 :=
        ((hD i t).trans (hD₀ ⟨i, rfl⟩)).trans (le_max_left _ _)
      rw [div_lt_iff₀ hη0] at hN
      rw [one_div, inv_mul_le_iff₀ hN0]
      linarith
  have hfin := key N le_rfl
  rwa [div_self hN0.ne', e1] at hfin

/-- **A counterclockwise transverse polygon gives a closed braid.**  If all edges of an injective
family of transverse polygonal paths run counterclockwise about the axis and the links near it
are transversely isotopic to `L`, then `L` is transversely isotopic to a transverse closed
braid. -/
theorem exists_closedBraid (h : IsTransPath B γ μ C q)
    (hinj : ∀ i j s t, q i s = q j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hpos : ∀ i a b, IsGap (B i) a b → 0 < cross2 (q i a) (q i b))
    {L : Link (𝓡 3) R3 n} (hL : NearTransverseIso q L) :
    ∃ X : Link (𝓡 3) R3 n,
      X.IsTransverse ∧ X.IsClosedBraidAboutAxis ∧ L.TransverselyIsotopic X := by
  obtain ⟨ρ₀, hρ₀, ε₀, hε₀, H⟩ := hL
  have hμ := h.rate_pos
  have hC := h.speed_pos
  have hμi : ∀ i, ∃ c, 0 < c ∧ ∀ a b, IsGap (B i) a b → True →
      c ≤ cross2 (q i a) (q i b) / (b - a) := fun i =>
    (h.breaks i).exists_pos_forall_le_gap (fun _ _ _ _ => trivial)
      (fun a b k => by
        rw [(h.periodic i).int_mul k, (h.periodic i).int_mul k]
        congr 1
        ring)
      fun a b hg _ => div_pos (hpos i a b hg) (sub_pos.2 hg.2.2.1)
  choose m hm0 hm using hμi
  obtain ⟨m₀, hm₀, hm₀le⟩ := exists_pos_forall_le_of_finite m hm0
  have hquarter : ∀ i x X, ‖X - q i x‖ ≤ m₀ / (4 * C) →
      MonoRate (q i) (quarterTurn X) (m₀ / 2) (x - m₀ / (4 * C ^ 2)) (x + m₀ / (4 * C ^ 2)) := by
    intro i x X hX
    have := (h.pl i).monoRate_quarterTurn_add (h.breaks i) (e := 0) hm₀ hC (fun a b hg => ?_)
      (h.speed i) hX
    · simpa using this
    · have h1 := (hm₀le i).trans (hm i a b hg trivial)
      rw [le_div_iff₀ (sub_pos.2 hg.2.2.1)] at h1
      rw [add_zero, inner_quarterTurn]
      simp only [PiLp.sub_apply]
      simp only [cross2] at h1
      linarith
  obtain ⟨M, hM⟩ := Link.exists_isNear (fun i => h.continuous i) h.periodic
    (show 0 < μ / (4 * C ^ 2) by positivity) hinj (fun i => h.locDir i)
    (lt_min hρ₀ (lt_min (show 0 < μ / (4 * C ^ 2) by positivity)
      (show 0 < m₀ / (4 * C ^ 2) by positivity)))
    (lt_min hε₀ (lt_min (show 0 < μ / (4 * C) by positivity)
      (show 0 < m₀ / (4 * C) by positivity)))
  refine ⟨M, fun i t => ?_, fun i t => ?_, H M (hM.mono (min_le_left _ _) (min_le_left _ _))⟩
  · rw [standardContactForm_eq_inner]
    exact hM.2 i t _ (μ / 2) (by positivity)
      ((h.monoRate i ((hM.1 i t).trans ((min_le_right _ _).trans (min_le_left _ _)))).mono
        (by linarith [(min_le_right ρ₀ _).trans (min_le_left (μ / (4 * C ^ 2)) (m₀ / (4 * C ^ 2)))])
        (by linarith [(min_le_right ρ₀ _).trans (min_le_left (μ / (4 * C ^ 2)) (m₀ / (4 * C ^ 2)))]))
  · rw [← inner_quarterTurn]
    exact hM.2 i t _ (m₀ / 2) (by positivity)
      ((hquarter i t _ ((hM.1 i t).trans ((min_le_right _ _).trans (min_le_right _ _)))).mono
        (by linarith [(min_le_right ρ₀ _).trans (min_le_right (μ / (4 * C ^ 2)) (m₀ / (4 * C ^ 2)))])
        (by linarith [(min_le_right ρ₀ _).trans (min_le_right (μ / (4 * C ^ 2)) (m₀ / (4 * C ^ 2)))]))

end IsTransPath

end Knot
