/-
Mixed discs over a thin knot do not turn on any arc.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.MixedTurns
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ChordLengths

/-!
# Turns along the arcs of mixed discs

A disc over a thin knot that joins a chord from the centre to another one does not turn on any arc
of its boundary, if the strands move little between neighbouring slices.  This is the theorem for
discs without an edge on a fibre, applied to the doubled disc.

## Main results

* `KnotContact.IsEdgedPath.abs_sub_le_of_places`: a disc with an edge between places that change
  little.
* `KnotContact.Thin.exists_margin_of_slow_mixed`
-/

open Filter Set Braid Braid.ClosedBraid Complex
open scoped ContDiff Topology ComplexConjugate RealInnerProductSpace

noncomputable section

namespace KnotContact

open Thin (IsAcross)

theorem exp_pi_sub_mul_I (φ : ℝ) : exp ((Real.pi - φ : ℝ) * I) = -conj (exp (φ * I)) := by
  rw [← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg, ofReal_sub, sub_mul, exp_sub, exp_pi_mul_I,
    exp_neg, div_eq_mul_inv, neg_one_mul]

/-- The mirror image of a chord. -/
theorem Thin.IsAcross.symm {φ ψ l : ℝ} {X Y : ℂ} (h : IsAcross φ ψ X Y l) :
    IsAcross (Real.pi - ψ) (Real.pi - φ) (conj Y) (conj X) l := by
  rw [IsAcross, exp_pi_sub_mul_I, exp_pi_sub_mul_I]
  refine h.imp (fun ⟨h1, h2⟩ => ⟨by rw [h1], ?_⟩) fun ⟨h1, h2⟩ => ⟨?_, ?_⟩
  · rw [h1, ← map_sub, ← neg_sub, h2]
    simp
  · rw [h1]
    simp
  · rw [conj_conj, add_comm, h2, h1]
    simp

/-- A chord through the axis. -/
theorem Thin.isAcross_axis {φ l : ℝ} {X : ℂ} (h : X = l * exp (φ * I)) :
    IsAcross (Real.pi - φ) φ (conj X) X (2 * l) := by
  refine .inr ⟨exp_pi_sub_mul_I φ, ?_⟩
  rw [conj_conj, h]
  push_cast
  ring

theorem mem_cutArc_doubledPoint {l : ℕ} {x : Fin (l + 1) → ℝ} {y : ℝ} {j : Fin (l + 1)} :
    (y ∈ cutArc (doubledPoint x) (Fin.castAdd (l + 1) j) → y < 0) ∧
      (y ∈ cutArc (doubledPoint x) (Fin.natAdd (l + 1) j) → 0 < y) := by
  have h1 : doubledPoint x (Fin.castAdd l (Fin.last l)) = 0 := by
    rw [doubledPoint, Fin.append_left, sub_self, Real.sqrt_zero, neg_zero]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h2 := h (Fin.castAdd l (Fin.last l))
    rw [if_neg (by simp [Fin.lt_def, Fin.is_le]), h1] at h2
    exact h2
  · have h2 := h (Fin.castAdd l (Fin.last l))
    rw [if_pos (by simp [Fin.lt_def]; omega), h1] at h2
    exact h2

/-- The equation of the quadric, for the doubled disc. -/
theorem doubled_mul_doubled {w : ℂ → Fin 3 → ℂ} (hw : ∀ y ∈ upperHalf, ∑ i, w y i ^ 2 = 1) (c : ℝ) :
    ∀ y ∈ upperHalf, (doubled c (fun z => w z 0) y + doubled c (fun z => w z 1) y * I) *
      (doubled c (fun z => w z 0) y - doubled c (fun z => w z 1) y * I) =
        1 - doubled c (fun z => w z 2) y ^ 2 := by
  intro y hy
  obtain ⟨y', hy', h2 | h2⟩ := exists_doubled_eq c hy
  · simp only [h2]
    have h3 := hw y' hy'
    rw [Fin.sum_univ_three] at h3
    linear_combination h3 - w y' 1 ^ 2 * I_sq
  · simp only [h2]
    have h3 := congrArg conj (hw y' hy')
    rw [Fin.sum_univ_three, map_add, map_add, map_pow, map_pow, map_pow, map_one] at h3
    linear_combination h3 - conj (w y' 1) ^ 2 * I_sq

/-- The doubled path comes back. -/
theorem sum_doubledEnd_sub {l : ℕ} (a b : Fin (l + 1) → ℝ) :
    ∑ i, (doubledEnd id b a i - doubledEnd id a b i) = 0 := by
  have h2 := Fin.sum_univ_add (a := l + 1) (b := l + 1) fun i =>
    doubledEnd id b a i - doubledEnd id a b i
  simp only [doubledEnd_castAdd, doubledEnd_natAdd, id] at h2
  refine h2.trans ?_
  rw [← Equiv.sum_comp Fin.revPerm fun i : Fin (l + 1) => a i.rev - b i.rev,
    ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ => by simp

/-- **No turn on any arc**, for a disc with an edge on the fibre and without zeros.  The places of
the knot change little between neighbouring slices, and the chords together are not longer than the
one at infinity. -/
theorem IsEdgedPath.abs_sub_le_of_places {w : ℂ → Fin 3 → ℂ} {l : ℕ} {x : Fin (l + 1) → ℝ}
    {Q : (Fin 3 → ℝ) → Fin 3 → ℂ} {lift : ℝ → Fin 3 → ℝ} {s t : Fin (l + 1) → Fin 3 → ℝ}
    (h : IsEdgedPath w x Q lift s t) {m : ℕ} (hm : 0 < m) (hw : ∀ y ∈ upperHalf, ∑ i, w y i ^ 2 = 1)
    {Λ : (Fin 3 → ℝ) → ℂ} {Ψ θ Θ : (Fin 3 → ℝ) → ℝ} (hA : HasAngles m Q Λ Ψ θ)
    (hst : ∀ j, Real.sin (2 * m * θ (s j)) = 0 ∧ Real.sin (2 * m * θ (t j)) = 0)
    (hne : ∀ y ∈ upperHalf, doubled (x (Fin.last l)) (fun z => w z 2) y ^ 2 ≠ 1)
    {X : ℝ → ℂ} {C μ α κ : ℝ} (hX : ∀ t, ‖X t‖ ≤ 3 ∧ 0 < (X t).re)
    (hXs : ∀ s t, |s - t| ≤ Real.pi / m → ‖X s - X t‖ ≤ μ)
    (hΛ : ∀ v, ‖Λ v - (Θ v + Real.arsinh (X (θ v) * exp (-Θ v * I)).im * I)‖ ≤ C)
    (hΛ' : ∀ v, Real.sin (2 * m * θ v) = 0 → (Λ v).re = Θ v ∧
      |(Λ v).im - Real.arsinh (-Real.sin (Θ v))| ≤ 1 / 10)
    {ℓ : Fin l → ℝ} {ℓ₀ ℓ₁ : ℝ} (hc : ∀ i : Fin l, IsAcross (Θ (s i.succ)) (Θ (t i.castSucc))
      (X (θ (s i.succ))) (X (θ (t i.castSucc))) (ℓ i))
    (h0 : X (θ (s 0)) = ℓ₀ * exp (Θ (s 0) * I))
    (h1 : X (θ (t (Fin.last l))) = ℓ₁ * exp (Θ (t (Fin.last l)) * I)) (hκ : 0 < κ)
    (hκ' : κ ≤ Real.pi / 3) (hα : 0 < α) (hαℓ : ∀ i, α ≤ ℓ i) (hα₁ : α ≤ 2 * ℓ₁)
    (hℓ : ∑ i, ℓ i + ℓ₁ ≤ ℓ₀) (hμ : (2 * l + 2) * (2 * μ) ≤ α * (1 - Real.cos κ))
    (hμ' : 16 * (2 * μ) ≤ α) (hC : 80 * (4 * C) ≤ α) (j : Fin (l + 1)) :
    |Θ (t j) - Θ (s j)| ≤ 2 * κ := by
  have key := Thin.abs_re_sub_le_of_places
    (θ := doubledPath (x (Fin.last l)) id fun y => θ (lift y))
    (φ := doubledPath (x (Fin.last l)) (fun φ => Real.pi - φ) fun y => Θ (lift y))
    (X := Fin.append (m := l + 1) (n := l + 1) (fun _ => X) fun _ a => conj (X a))
    (ℓ := Fin.append (m := l + 1) (n := l) (Fin.snoc ℓ (2 * ℓ₁)) fun i => ℓ i.rev) (ℓ₀ := 2 * ℓ₀)
    (κ := κ) (α := α) (μ := μ) (C := C) hm (h.isSineLift hA.continuous.1 hA.eq_sin)
    (h.isTurnLift hm hA.continuous.2 hA.ne_zero hA.eq_exp hA.abs_sub_le hA.norm_eq hst)
    (doubled_mul_doubled hw _) hne (sum_doubledEnd_sub _ _) ?_ ?_ ?_ ?_ ?_ ?_ hκ hκ' hα ?_ ?_ ?_ hμ'
    hC (Fin.castAdd (l + 1) j)
  · rw [doubledEnd_castAdd, doubledEnd_castAdd, (hΛ' _ (hst j).1).1, (hΛ' _ (hst j).2).1] at key
    exact key
  · intro i a
    induction i using Fin.addCases (m := l + 1) (n := l + 1) with
    | left i =>
      rw [Fin.append_left]
      exact hX a
    | right i =>
      rw [Fin.append_right, RCLike.norm_conj, conj_re]
      exact hX a
  · intro i a b hab
    induction i using Fin.addCases (m := l + 1) (n := l + 1) with
    | left i =>
      rw [Fin.append_left]
      exact hXs a b hab
    | right i =>
      rw [Fin.append_right, ← map_sub, RCLike.norm_conj]
      exact hXs a b hab
  · intro i y hy
    induction i using Fin.addCases (m := l + 1) (n := l + 1) with
    | left i =>
      have h2 := mem_cutArc_doubledPoint.1 hy
      simp only [doubledPath, if_pos h2, Fin.append_left]
      exact ⟨hA.abs_sub_le _, hΛ _⟩
    | right i =>
      have h2 := mem_cutArc_doubledPoint.2 hy
      simp only [doubledPath, if_neg h2.not_gt, Fin.append_right, id]
      refine ⟨hA.abs_sub_le _, ?_⟩
      rw [← RCLike.norm_conj, ← norm_neg]
      refine (congrArg norm ?_).trans_le (hΛ (lift (x (Fin.last l) - y ^ 2)))
      generalize lift (x (Fin.last l) - y ^ 2) = v
      have h3 : exp (-(Real.pi - Θ v : ℝ) * I) = -conj (exp (-Θ v * I)) := by
        rw [← exp_conj, map_mul, map_neg, conj_ofReal, conj_I, neg_mul_neg, ofReal_sub, neg_sub,
          sub_mul, exp_sub, exp_pi_mul_I, div_neg, div_one]
      rw [h3, mul_neg, ← map_mul, neg_im, conj_im, neg_neg]
      simp
      ring
  · intro i
    have h2 (v) (hv : Real.sin (2 * m * θ v) = 0) :
        |(Λ v).im - Real.arsinh (-Real.sin (Λ v).re)| ≤ 1 / 10 ∧
          |(Real.pi - conj (Λ v)).im - Real.arsinh (-Real.sin (Real.pi - conj (Λ v)).re)| ≤
            1 / 10 := by
      obtain ⟨h3, h4⟩ := hΛ' v hv
      simpa [h3, Real.sin_pi_sub] using h4
    induction i using Fin.addCases (m := l + 1) (n := l + 1) with
    | left i =>
      rw [doubledEnd_castAdd, doubledEnd_castAdd]
      exact ⟨(h2 _ (hst i).1).1, (h2 _ (hst i).2).1⟩
    | right i =>
      rw [doubledEnd_natAdd, doubledEnd_natAdd]
      exact ⟨(h2 _ (hst _).2).2, (h2 _ (hst _).1).2⟩
  · intro i
    induction i using Fin.addCases (m := l + 1) (n := l) with
    | left i =>
      rw [Fin.append_left]
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last,
          show (Fin.castAdd l (Fin.last l)).succ = Fin.natAdd (l + 1) (0 : Fin (l + 1)) from rfl,
          show (Fin.castAdd l (Fin.last l)).castSucc = Fin.castAdd (l + 1) (Fin.last l) from rfl]
        simp only [doubledEnd_castAdd, doubledEnd_natAdd, Fin.append_left, Fin.append_right, id]
        rw [Fin.rev_zero, sub_re, ofReal_re, conj_re, (hΛ' _ (hst _).2).1]
        exact Thin.isAcross_axis h1
      | cast i =>
        rw [Fin.snoc_castSucc,
          show (Fin.castAdd l i.castSucc).succ = Fin.castAdd (l + 1) i.succ from rfl,
          show (Fin.castAdd l i.castSucc).castSucc = Fin.castAdd (l + 1) i.castSucc from rfl]
        simp only [doubledEnd_castAdd, Fin.append_left]
        rw [(hΛ' _ (hst _).1).1, (hΛ' _ (hst _).2).1]
        exact hc i
    | right i =>
      rw [Fin.append_right, show (Fin.natAdd (l + 1) i).succ = Fin.natAdd (l + 1) i.succ from rfl,
        show (Fin.natAdd (l + 1) i).castSucc = Fin.natAdd (l + 1) i.castSucc from rfl]
      simp only [doubledEnd_natAdd, Fin.append_right, id]
      rw [Fin.rev_succ, Fin.rev_castSucc, sub_re, ofReal_re, conj_re, sub_re, ofReal_re, conj_re,
        (hΛ' _ (hst _).1).1, (hΛ' _ (hst _).2).1]
      exact (hc i.rev).symm
  · rw [show Fin.last ((l + 1).add l) = Fin.natAdd (l + 1) (Fin.last l) from rfl,
      show (0 : Fin ((l + 1).add l + 1)) = Fin.castAdd (l + 1) (0 : Fin (l + 1)) from rfl]
    simp only [doubledEnd_castAdd, doubledEnd_natAdd, Fin.append_left, Fin.append_right, id]
    rw [Fin.rev_last, sub_re, ofReal_re, conj_re, (hΛ' _ (hst _).1).1]
    exact Thin.isAcross_axis h0
  · intro i
    induction i using Fin.addCases (m := l + 1) (n := l) with
    | left i =>
      rw [Fin.append_left]
      induction i using Fin.lastCases with
      | last => rwa [Fin.snoc_last]
      | cast i =>
        rw [Fin.snoc_castSucc]
        exact hαℓ i
    | right i =>
      rw [Fin.append_right]
      exact hαℓ _
  · refine (Fin.sum_univ_add (a := l + 1) (b := l) _).trans_le ?_
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.append_left, Fin.append_right, Fin.snoc_castSucc, Fin.snoc_last]
    have h2 := Equiv.sum_comp Fin.revPerm ℓ
    simp only [Fin.revPerm_apply] at h2
    linarith
  · refine le_trans (le_of_eq ?_) hμ
    rw [show ((l + 1).add l : ℕ) = l + 1 + l from rfl]
    push_cast
    ring

namespace Thin

open Compactness (Chord stripCylinder)

variable {n : ℕ}

/-- The places where the chords from the origin to a thin knot end. -/
private theorem place_of_isToKnot {r z : Fin n → ℝ → ℝ} {ε : ℝ} {K : SpaceKnot} {i₀ : Fin n}
    (hK : ∀ a, K 0 a = point r z ε i₀ (n * a)) {S : LinkCoordinates K 0} {Θ : (Fin 3 → ℝ) → ℝ}
    (hΘ : ∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) {c : LinkChord K 0}
    (hc : c.IsToKnot) {f : S.FramedChord} (hf : f.IsOver (c.cylinder false)) (A : Fin 3 → ℤ) :
    (1 + ε * (r i₀ (n * (f.left + turns A) 0) + z i₀ (n * (f.left + turns A) 0) * I) : ℂ) =
      c.length * exp (Θ (f.left + turns A) * I) := by
  have hne : (f.curve Real.pi).1 ≠ 0 := by
    rw [hf.curve_ends.1]
    obtain ⟨s, hs, -⟩ := hc.2
    exact hs ▸ S.ne s
  have h1 := (f.torusPoint_left hne A).trans hf.curve_ends.1
  have h2 := hΘ (f.left + turns A)
  rw [h1] at h2
  have h3 : c.length • c.finish.2 = cyl (1 + ε * r i₀ (n * (f.left + turns A) 0),
      ε * z i₀ (n * (f.left + turns A) 0)) (n * (f.left + turns A) 0) := by
    refine Eq.trans ?_ ((congrArg Prod.fst h1).symm.trans (hK _))
    show c.length • c.start.2 = c.start.1 + c.length • c.start.2
    rw [hc.1.1, zero_add]
  rw [← h2.eq_mul_exp (Chord.ofLinkChord c).norm_start c.length_pos h3]
  push_cast
  ring

/-- **No turn on any arc** of a disc over a thin knot that joins a chord from the origin to another
one, if the strands move little between neighbouring slices. -/
theorem exists_margin_of_slow_mixed (n : ℕ) {g D κ : ℝ} (hg : 0 < g) (hκ : 0 < κ) :
    ∃ η > 0, ∀ {m : ℕ} (_ : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ} (_ : ContDiff ℝ ∞ k₀)
      (_ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (_ : ∀ a ≤ 4, k₀ a = 1),
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} (_ : IsTame m C ρ r z)
      (_ : ∀ i θ, |r i θ| ≤ D ∧ |z i θ| ≤ D)
      (_ : ∀ i j θ, i ≠ j → g ≤ |r i θ - r j θ| + |z i θ - z j θ|)
      (_ : ∀ i θ θ', |θ - θ'| ≤ Real.pi / m → |r i θ - r i θ'| ≤ η ∧ |z i θ - z i θ'| ≤ η)
      (_ : ∀ i t, ⟪point r z ε i t, deriv (point r z ε i) t⟫ = 0 → Real.sin (2 * m * t) = 0)
      (K : SpaceKnot) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      HasMorseLinkChords K 0 →
      ∀ (S : LinkCoordinates K 0) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ (l : ℕ) (x : Fin (l + 1) → ℝ) (u : ℂ → Phase) (c : LinkChord K 0)
        (e : Fin (l + 1) → LinkChord K 0),
      IsDisc (conormalCone K ∪ fibreCone 0) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
        (c.cylinder false) (fun i => (e i).cylinder false) →
      c.IsToKnot → (∀ i : Fin l, (e i.castSucc).IsPure) → (e (Fin.last l)).IsToKnot →
      ∀ (f : S.FramedChord) (F : Fin (l + 1) → S.FramedChord) (A : Fin (l + 2) → Fin 3 → ℤ),
      f.IsOver (c.cylinder false) → (∀ i, (F i).IsOver ((e i).cylinder false)) →
      S.HasClasses u x F f A → ∀ s t : Fin (l + 1) → Fin 3 → ℝ,
      s = Fin.cons f.left (fun i : Fin l => (F i.castSucc).right) →
      t = (fun j => (F j).left + turns (A j.castSucc)) →
      (∀ j, |Θ (t j) - Θ (s j)| < κ) ∧
        (∀ i, |∑ j ∈ Finset.Iic i, n * (t j 0 - s j 0)| ≤ Real.pi / (2 * m)) ∧
        ∀ j, Real.sin (2 * m * (n * s j 0)) = 0 ∧ Real.sin (2 * m * (n * t j 0)) = 0 := by
  set κ' := min (κ / 3) (Real.pi / 3) with hκ'
  have hκ0 : 0 < κ' := lt_min (by positivity) (by positivity)
  have hκ3 : κ' ≤ κ / 3 := min_le_left _ _
  have hκπ : κ' ≤ Real.pi / 3 := min_le_right _ _
  have hcos : 0 < 1 - Real.cos κ' := by
    have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hκ0
    rw [Real.cos_zero] at h1
    linarith
  set M := 4 * |D| / g + 1 with hM
  have hM0 : 0 < M := by positivity
  refine ⟨min (g / 128) (g * (1 - Real.cos κ') / (16 * M)), lt_min (by positivity) (by positivity),
    fun {m} hm C₀ {k₀} hk hk₀ h1 => ?_⟩
  set η := min (g / 128) (g * (1 - Real.cos κ') / (16 * M)) with hη'
  have hη1 : η ≤ g / 128 := min_le_left _ _
  have hη2 : η * (16 * M) ≤ g * (1 - Real.cos κ') :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨B, hB⟩ := IsSteep.eventually_mixed_turns (n := n) hm C₀ hk hk₀ h1
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 2 * ε * |D| ≤ 1 / 4 ∧ |B| * ε ≤ 1 / 10 ∧
      640 * (|B| * ε) ≤ g ∧ ε * g ≤ 1 := by
    have h2 : ∀ a b : ℝ, 0 < b → ∀ᶠ ε : ℝ in 𝓝[>] 0, a * ε ≤ b := fun a b hb =>
      nhdsWithin_le_nhds
        (((continuous_const_mul a).tendsto' 0 0 (mul_zero a)).eventually_le_const hb)
    filter_upwards [h2 |D| (1 / 8) (by norm_num), h2 |B| (1 / 10) (by norm_num), h2 |B| (g / 640)
      (by positivity), h2 g 1 one_pos] with ε h3 h4 h5 h6
    exact ⟨by linarith, h4, by linarith, by linarith⟩
  filter_upwards [self_mem_nhdsWithin, hB, IsSteep.eventually_length (n := n) hm C₀ g |D|,
    IsSteep.eventually_isAcross (n := n) hm C₀, hsmall]
    with ε (hε : 0 < ε) hT hlen hJ ⟨hεD, hεB, hεg, hεg'⟩ ρ r z h hD hgap hη hcrit K i₀ hK hnd S Θ
      hΘ hΘ' l x u c e hu hc hpure hlast f F A hf hF hA s t hs ht
  obtain ⟨w, lift, Λ, Ψ, hw, hang, hst, hw1, hΛ, hflat, -⟩ := hT h.toIsSteep hcrit K i₀ hK S Θ hΘ
    hΘ' l x u c e (fun _ => false) hu hc (fun i => ⟨hpure i, rfl⟩) (by simpa using hlast) f F A hf
    hF hA s t hs ht
  obtain ⟨hshort, -, hpart, hne⟩ := hflat (.inl rfl)
  refine ⟨fun j => ?_, hpart, hst⟩
  have hD' : ∀ i θ, |r i θ| ≤ |D| ∧ |z i θ| ≤ |D| := fun i θ =>
    ⟨(hD i θ).1.trans (le_abs_self D), (hD i θ).2.trans (le_abs_self D)⟩
  -- the places of the strand
  have hle : ∀ x y : ℝ, ‖(x + y * I : ℂ)‖ ≤ |x| + |y| := fun x y => by
    simpa using norm_le_abs_re_add_abs_im (x + y * I : ℂ)
  set X : ℝ → ℂ := fun θ => 1 + ε * (r i₀ θ + z i₀ θ * I) with hX
  have hX1 : ∀ θ, ‖X θ - 1‖ ≤ 2 * ε * |D| := fun θ => by
    have h2 := hle (r i₀ θ) (z i₀ θ)
    have h3 := hD' i₀ θ
    rw [hX, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hε.le]
    nlinarith
  have hX3 : ∀ θ, ‖X θ‖ ≤ 3 ∧ 0 < (X θ).re := fun θ => by
    have h2 := norm_sub_norm_le (X θ) 1
    have h3 := (abs_re_le_norm (X θ - 1)).trans (hX1 θ)
    rw [norm_one] at h2
    rw [sub_re, one_re, abs_le] at h3
    exact ⟨by linarith [hX1 θ], by linarith⟩
  have hXsub : ∀ s t, |s - t| ≤ Real.pi / m → ‖X s - X t‖ ≤ 2 * (ε * η) := fun s t hst => by
    have h2 := hle (r i₀ s - r i₀ t) (z i₀ s - z i₀ t)
    have h3 := hη i₀ s t hst
    have h4 : X s - X t = ε * ((r i₀ s - r i₀ t : ℝ) + (z i₀ s - z i₀ t : ℝ) * I) := by
      simp only [hX]
      push_cast
      ring
    rw [h4, norm_mul, norm_real, Real.norm_of_nonneg hε.le]
    nlinarith
  -- the lengths of the chords
  have htop := place_of_isToKnot hK hΘ' hc hf 0
  have hbot := place_of_isToKnot hK hΘ' hlast (hF (Fin.last l)) (A (Fin.last l).castSucc)
  rw [turns_zero, add_zero, show f.left = s 0 by rw [hs, Fin.cons_zero]] at htop
  rw [show (F (Fin.last l)).left + turns (A (Fin.last l).castSucc) = t (Fin.last l) by rw [ht]]
    at hbot
  have hnorm {l θ φ : ℝ} (hl : 0 < l) (h' : X θ = l * exp (φ * I)) :
      1 ≤ l ∧ l ≤ 1 + 2 * ε * |D| := by
    have h2 : ‖X θ‖ = l := by
      rw [h', norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hl.le]
    have h3 := norm_sub_norm_le (X θ) 1
    have h4 := re_le_norm (X θ)
    have h5 : (X θ).re = 1 + ε * r i₀ θ := by simp [hX]
    rw [norm_one] at h3
    constructor
    · linarith [mul_pos hε (h.pos i₀ θ)]
    · linarith [hX1 θ]
  obtain ⟨-, h2⟩ := hnorm c.length_pos htop
  obtain ⟨h3, -⟩ := hnorm (e (Fin.last l)).length_pos hbot
  have hsum := hu.sum_length_le_of_link hnd hk hk₀
  rw [Fin.sum_univ_castSucc] at hsum
  have hα (i : Fin l) : ε * g / 2 ≤ (e i.castSucc).length := by
    have h4 := (hlen h.toIsSteep hD' hgap K ⟨i₀, hK⟩
      (.ofReebChord ((e i.castSucc).toReebChord (hpure i)))).1
    have h5 : g / 2 * ε ≤ (e i.castSucc).length := h4
    linarith
  have hlM : (l + 1 : ℝ) ≤ M := by
    have h4 := Finset.card_nsmul_le_sum Finset.univ (fun i : Fin l => (e i.castSucc).length) _
      fun i _ => hα i
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
    have h5 : (l : ℝ) * g ≤ 4 * |D| := le_of_mul_le_mul_left (by linarith) hε
    rw [← le_div_iff₀ hg] at h5
    linarith
  have key := hw.abs_sub_le_of_places hm hw1 hang hst hne (X := X) (μ := 2 * (ε * η))
    (C := |B| * ε ^ 2) (α := ε * g / 2) hX3 hXsub (fun v => (hΛ v).1.trans
      (mul_le_mul_of_nonneg_right (le_abs_self B) (sq_nonneg ε)))
    (fun v hv => ((hΛ v).2 hv).imp_right fun h4 => h4.trans
      ((mul_le_mul_of_nonneg_right (le_abs_self B) hε.le).trans hεB))
    (ℓ := fun i => (e i.castSucc).length) (fun i => ?_) htop hbot hκ0 hκπ (by positivity) hα
    (by linarith) hsum ?_ ?_ ?_ j
  · linarith
  · have h4 : (F i.castSucc).IsOver (stripCylinder
        (.ofReebChord ((e i.castSucc).toReebChord (hpure i)), false)) := hF i.castSucc
    refine hJ h.toIsSteep K 0 i₀ hK S Θ hΘ'
      (.ofReebChord ((e i.castSucc).toReebChord (hpure i))) _ _ ?_ ?_
    · rw [hs, Fin.cons_succ]
      exact (torusPoint_ends h4).1
    · rw [ht]
      exact (h4.torusPoint_eq _).2
  · have h4 := mul_le_mul_of_nonneg_right hlM (by positivity : 0 ≤ 4 * (ε * η))
    have h5 := mul_le_mul_of_nonneg_left hη2 hε.le
    nlinarith [mul_pos (mul_pos hε hg) hcos]
  · nlinarith
  · nlinarith

end Thin

end KnotContact
