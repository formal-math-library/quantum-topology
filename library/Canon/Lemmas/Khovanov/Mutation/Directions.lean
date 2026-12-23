/-
The directions of two links that differ by a half turn inside a cylinder.
-/
import Canon.Lemmas.Khovanov.Mutation.TurnedPair
import Canon.Lemmas.Knot.SmoothingOrientation
import Canon.Lemmas.Knot.LinearIsotopy

/-!
# Directions of two links that differ by a half turn

A link that crosses the wall of the cylinder in the four points only does so twice inwards and
twice outwards, as it is closed.  Hence a half turn either keeps the four directions of crossing
or reverses all of them, and a second link which is the first outside and the turned first inside
can be directed as the first outside and, up to one common sign, as the turned first inside.

## Main result

* `Knot.Link.exists_turnedPair_reorient`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Real

noncomputable section

namespace Knot

namespace Link

/-- The distance from the vertical axis, as a continuous map. -/
theorem continuous_norm_vertProj :
    Continuous fun x : EuclideanSpace ℝ (Fin 3) => ‖Diagram.vertProj x‖ := by
  unfold Diagram.vertProj
  fun_prop

/-- The four points lie on the wall. -/
theorem norm_vertProj_smul_wallPoint {r : ℝ} (hr : 0 ≤ r) (k : ZMod 4) :
    ‖Diagram.vertProj (r • wallPoint k)‖ = r := by
  have h2 : (√2 / 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
  rw [← pow_left_inj₀ (norm_nonneg _) hr two_ne_zero]
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  simp only [Diagram.vertProj, wallPoint, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  split_ifs <;> simp [mul_pow, h2] <;> ring

/-- A wall point is not zero. -/
theorem wallPoint_ne_zero (k : ZMod 4) : wallPoint k ≠ 0 := fun h => by
  simpa [h, Diagram.vertProj, EuclideanSpace.norm_eq] using
    norm_vertProj_smul_wallPoint zero_le_one k

/-- The four wall points are distinct. -/
theorem wallPoint_injective : Function.Injective wallPoint := by
  intro k l h
  have hk : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  have hs : 0 < √2 / 2 := by positivity
  have h0 : wallPoint k 0 = wallPoint l 0 := by rw [h]
  have h1 : wallPoint k 1 = wallPoint l 1 := by rw [h]
  obtain rfl | rfl | rfl | rfl := hk k <;> obtain rfl | rfl | rfl | rfl := hk l <;>
    simp +decide [wallPoint] at h0 h1 ⊢ <;> linarith

/-- The permutation of the wall points by a half turn is an involution. -/
theorem axisPerm_axisPerm (a : Fin 3) (k : ZMod 4) : axisPerm a (axisPerm a k) = k := by
  revert a k; decide

/-- The half turn carries the segment at a point to the segment at its image. -/
theorem axisTurn_smul_wallPoint (a : Fin 3) (r : ℝ) (k : ZMod 4) :
    axisTurn a (r • wallPoint k) = r • wallPoint (axisPerm a k) := by
  rw [map_smul, axisTurn_wallPoint]

/-- Two of four directions being inwards and two outwards, a half turn keeps all or reverses all
of them. -/
theorem beq_axisPerm_eq (a : Fin 3) (d : ZMod 4 → Bool)
    (h : (Finset.univ.filter fun k => d k = true).card = 2) (k : ZMod 4) :
    (d k == d (axisPerm a k)) = (d 0 == d (axisPerm a 0)) := by
  revert h k d a
  decide

variable {n n' : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'} {a : Fin 3} {δ : ℝ}
  {v v' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The sign of a Boolean. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

/-- A sign squares to one. -/
theorem boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by cases b <;> simp [boolSign]

/-- The product of two signs is the sign of whether they agree. -/
theorem boolSign_mul (b c : Bool) : boolSign b * boolSign c = boolSign (b == c) := by
  cases b <;> cases c <;> simp [boolSign]

/-- A segment at a point of the wall is run through in one direction. -/
theorem exists_wallSign (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hwall : ∀ x, |‖Diagram.vertProj x‖ - 1| ≤ δ →
      (x ∈ L.carrier ↔ ∃ k, x = ‖Diagram.vertProj x‖ • wallPoint k))
    (hv : ∀ i s, v (L i s) = deriv (L i) s) (k : ZMod 4) :
    ∃ b : Bool, ∀ r : ℝ, |r - 1| < δ →
      r • wallPoint k ∈ L.carrier ∧
        ∃ c : ℝ, 0 < c ∧ v (r • wallPoint k) = (boolSign b * c) • wallPoint k := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun x => (1 + x) • wallPoint k
  have hγ : ContDiff ℝ ∞ γ := (contDiff_const.add contDiff_id).smul contDiff_const
  have hγ' : ∀ x, HasDerivAt γ (wallPoint k) x := fun x => by
    simpa [γ] using ((hasDerivAt_id x).const_add 1).smul_const (wallPoint k)
  have hmem : ∀ x ∈ Icc (-δ) δ, γ x ∈ L.carrier := by
    intro x hx
    have h1 : ‖Diagram.vertProj (γ x)‖ = 1 + x :=
      norm_vertProj_smul_wallPoint (by linarith [hx.1]) k
    exact (hwall _ (by rw [h1, add_sub_cancel_left]; exact abs_le.2 hx)).2 ⟨k, by rw [h1]⟩
  have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ0.le⟩
  obtain ⟨i, hi⟩ := L.exists_subset_range_of_subset_carrier
    (isPreconnected_Icc.image γ hγ.continuous.continuousOn) ⟨_, 0, h0, rfl⟩
    (image_subset_iff.2 hmem)
  obtain ⟨θ, hθ⟩ := hi ⟨0, h0, rfl⟩
  obtain ⟨σ, ψ, hσ, -, -, -, hψ, hder⟩ := exists_transport hγ
    (fun x => (hγ' x).deriv ▸ wallPoint_ne_zero k) (L.contDiff i) (L.periodic i)
    (L.deriv_ne_zero i) (fun s t h => (L.injective h).2) (a := -δ) (b := δ) (θ := θ)
    (by linarith) hδ0.le (by linarith) hθ.symm fun x hx => hi ⟨x, hx, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b, σ = boolSign b := by
    rcases hσ with rfl | rfl
    exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
  refine ⟨b, fun r hr => ?_⟩
  have hx : r - 1 ∈ Ioo (-δ) δ := abs_lt.1 hr
  have e : γ (r - 1) = r • wallPoint k := by simp [γ]
  obtain ⟨c, hc, hcd⟩ := hder _ hx
  refine ⟨e ▸ hmem _ (Ioo_subset_Icc_self hx), c, hc, ?_⟩
  rw [← e, hψ _ (Ioo_subset_Icc_self hx), hv, hcd, (hγ' _).deriv]

variable {d : ZMod 4 → Bool}

/-- The derivative of the squared distance from the axis at a crossing of the wall. -/
theorem hasDerivAt_wall_crossing {i : Fin n} {t c : ℝ} {k : ZMod 4} (he : L i t = wallPoint k)
    (hd : deriv (L i) t = c • wallPoint k) :
    HasDerivAt (fun s => L i s 0 ^ 2 + L i s 1 ^ 2 - 1) (2 * c) t := by
  have hj : ∀ j : Fin 3, HasDerivAt (fun s => L i s j) (c * wallPoint k j) t := fun j => by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
      ((L.contDiff i).differentiable (by simp) t).hasDerivAt
    rw [hd] at h
    simpa [Function.comp_def] using h
  refine ((((hj 0).fun_pow 2).fun_add ((hj 1).fun_pow 2)).sub_const 1).congr_deriv ?_
  have h1 : wallPoint k 0 ^ 2 + wallPoint k 1 ^ 2 = 1 := by
    have h := norm_vertProj_smul_wallPoint zero_le_one k
    rw [one_smul, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, one_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Diagram.vertProj, sq_abs] using h
  rw [he]
  simp only [Nat.cast_ofNat]
  linear_combination (2 * c) * h1

/-- To a crossing of the wall with one sign the next one along the link has the other sign, and
different crossings have different next ones. -/
theorem card_wallSign_le
    (hsign : ∀ k, ∀ r : ℝ, |r - 1| < δ → r • wallPoint k ∈ L.carrier ∧
      ∃ c : ℝ, 0 < c ∧ v (r • wallPoint k) = (boolSign (d k) * c) • wallPoint k)
    (hδ0 : 0 < δ) (hv : ∀ i s, v (L i s) = deriv (L i) s)
    (honly : ∀ x ∈ L.carrier, ‖Diagram.vertProj x‖ = 1 → ∃ k, x = wallPoint k) (b : Bool) :
    (Finset.univ.filter fun k => d k = b).card ≤ (Finset.univ.filter fun k => d k = !b).card := by
  have hparam : ∀ k, ∃ i t, L i t = wallPoint k := fun k => by
    have h := (hsign k 1 (by simpa using hδ0)).1
    rw [one_smul] at h
    exact mem_carrier.1 h
  -- the sign of the derivative of the distance at a crossing
  have hderiv : ∀ i t k, L i t = wallPoint k → ∃ c : ℝ, 0 < c ∧
      HasDerivAt (fun s => L i s 0 ^ 2 + L i s 1 ^ 2 - 1) (2 * (boolSign (d k) * c)) t := by
    intro i t k he
    obtain ⟨c, hc, hcv⟩ := (hsign k 1 (by simpa using hδ0)).2
    refine ⟨c, hc, hasDerivAt_wall_crossing he ?_⟩
    rw [← hv, he]
    simpa using hcv
  have hzero : ∀ i t, L i t 0 ^ 2 + L i t 1 ^ 2 - 1 = 0 → ∃ k, L i t = wallPoint k := by
    intro i t h
    refine honly _ (apply_mem_carrier L i t) ?_
    rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, one_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Diagram.vertProj, sq_abs]
    linarith
  -- the next crossing
  have hnext : ∀ k, d k = b → ∃ k', d k' = (!b) ∧ ∃ i t u, t < u ∧ L i t = wallPoint k ∧
      L i u = wallPoint k' ∧ ∀ s ∈ Ioo t u, L i s 0 ^ 2 + L i s 1 ^ 2 - 1 ≠ 0 := by
    intro k hk
    obtain ⟨i, t, ht⟩ := hparam k
    set g : ℝ → ℝ := fun s => boolSign b * (L i s 0 ^ 2 + L i s 1 ^ 2 - 1) with hg
    have hgc : Continuous g := continuous_const.mul
      (((contDiff_euclidean.1 (L.contDiff i) 0).continuous.pow 2).add
        ((contDiff_euclidean.1 (L.contDiff i) 1).continuous.pow 2) |>.sub continuous_const)
    have hgk : ∀ s k', L i s = wallPoint k' → g s = 0 := fun s k' he => by
      have h := norm_vertProj_smul_wallPoint zero_le_one k'
      rw [one_smul, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, one_pow,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
      simp [Diagram.vertProj, sq_abs] at h
      simp [g, he, h]
    have hgd : ∀ s k', L i s = wallPoint k' → ∃ c : ℝ, 0 < c ∧
        HasDerivAt g (boolSign b * (2 * (boolSign (d k') * c))) s := fun s k' he => by
      obtain ⟨c, hc, hcd⟩ := hderiv i s k' he
      exact ⟨c, hc, hcd.const_mul _⟩
    obtain ⟨c, hc, hcd⟩ := hgd t k ht
    have hgt : g t = 0 := hgk t k ht
    obtain ⟨η, hη, hηpos⟩ : ∃ η > 0, ∀ s ∈ Ioo t (t + η), 0 < g s := by
      have hpos : (0 : ℝ) < boolSign b * (2 * (boolSign (d k) * c)) := by
        rw [hk]; cases b <;> simp [boolSign] <;> linarith
      have h := (hasDerivAt_iff_tendsto_slope.1 hcd).mono_left
        (nhdsWithin_mono t (fun s (hs : s ∈ Ioi t) => ne_of_gt hs))
      obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h.eventually (lt_mem_nhds hpos))
      refine ⟨u - t, sub_pos.2 hu, fun s hs => ?_⟩
      have h1 : 0 < slope g t s := hsub ⟨hs.1, by linarith [hs.2]⟩
      rw [slope_def_field, hgt, sub_zero] at h1
      exact (div_pos_iff_of_pos_right (sub_pos.2 hs.1)).1 h1
    have hgper : g (t + 2 * π) = 0 := hgk _ k (by rw [L.periodic i t, ht])
    set η' := min η (2 * π) with hη'
    have hη'0 : 0 < η' := lt_min hη (by positivity)
    set S := Icc (t + η' / 2) (t + 2 * π) ∩ g ⁻¹' {0} with hS
    have hSne : S.Nonempty :=
      ⟨_, ⟨by linarith [min_le_right η (2 * π)], le_rfl⟩, hgper⟩
    obtain ⟨hu1, hu0⟩ : sInf S ∈ S :=
      (isCompact_Icc.inter_right (isClosed_singleton.preimage hgc)).sInf_mem hSne
    set u := sInf S with hu
    have hno : ∀ s ∈ Ioo t u, 0 < g s := by
      intro s hs
      rcases le_or_gt s (t + η' / 2) with h | h
      · exact hηpos s ⟨hs.1, by linarith [min_le_left η (2 * π)]⟩
      · by_contra hle
        obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' h.le hgc.continuousOn
          ⟨not_lt.1 hle, (hηpos _ ⟨by linarith, by linarith [min_le_left η (2 * π)]⟩).le⟩
        have := csInf_le (isCompact_Icc.bddBelow.mono inter_subset_left)
          (⟨⟨hz.1, by linarith [hz.2, hs.2, hu1.2]⟩, hz0⟩ : z ∈ S)
        linarith [hz.2, hs.2]
    obtain ⟨k', hk'⟩ := hzero i u (by
      have hb : boolSign b ≠ 0 := by cases b <;> simp [boolSign]
      exact (mul_eq_zero.1 hu0).resolve_left hb)
    refine ⟨k', ?_, i, t, u, by linarith [hu1.1], ht, hk', fun s hs h0 => ?_⟩
    · obtain ⟨c', hc', hcd'⟩ := hgd u k' hk'
      by_contra hne
      have hk'' : d k' = b := by cases hb : d k' <;> cases b <;> simp_all
      have hpos : (0 : ℝ) < boolSign b * (2 * (boolSign (d k') * c')) := by
        rw [hk'']; cases b <;> simp [boolSign] <;> linarith
      have h := (hasDerivAt_iff_tendsto_slope.1 hcd').mono_left
        (nhdsWithin_mono u (fun s (hs : s ∈ Iio u) => ne_of_lt hs))
      have hev : ∀ᶠ s in 𝓝[<] u, s ∈ Ioo t u := Ioo_mem_nhdsLT (by linarith [hu1.1])
      obtain ⟨s, hs1, hs2⟩ := ((h.eventually (lt_mem_nhds hpos)).and hev).exists
      rw [slope_def_field, show g u = 0 from hu0, sub_zero] at hs1
      have := div_pos_iff.1 hs1
      rcases this with ⟨-, h2⟩ | ⟨h2, -⟩
      · linarith [hs2.2]
      · linarith [hno s hs2]
    · exact (hno s hs).ne' (by simp [g, h0])
  choose! N hN hN' using hnext
  refine Finset.card_le_card_of_injOn N (fun k hk => ?_) ?_
  · simpa using hN k (by simpa using hk)
  intro k₁ hk₁ k₂ hk₂ e
  obtain ⟨i₁, t₁, u₁, ht₁, he₁, hu₁, hf₁⟩ := hN' k₁ (by simpa using hk₁)
  obtain ⟨i₂, t₂, u₂, ht₂, he₂, hu₂, hf₂⟩ := hN' k₂ (by simpa using hk₂)
  rw [← e] at hu₂
  obtain ⟨rfl, m, hm⟩ := L.injective (hu₁.trans hu₂.symm)
  have hz : ∀ {i t k}, L i t = wallPoint k → L i t 0 ^ 2 + L i t 1 ^ 2 - 1 = 0 := by
    intro i t k he
    have h := norm_vertProj_smul_wallPoint zero_le_one k
    rw [one_smul, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, one_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simp [Diagram.vertProj, sq_abs] at h
    rw [he]; linarith
  have he₂' : L i₁ (t₂ + m * (2 * π)) = wallPoint k₂ := by
    rw [(L.periodic i₁).int_mul m t₂, he₂]
  rcases lt_trichotomy t₁ (t₂ + m * (2 * π)) with h | h | h
  · exact absurd (hz he₂') (hf₁ _ ⟨h, by linarith⟩)
  · rw [← h, he₁] at he₂'
    exact wallPoint_injective he₂'
  · refine absurd (hz (?_ : L i₁ (t₁ - m * (2 * π)) = wallPoint k₁))
      (hf₂ _ ⟨by linarith, by linarith⟩)
    rw [(L.periodic i₁).sub_int_mul_eq m, he₁]

/-- **Directions of a turned pair.**  If the second link is the first outside the cylinder and the
turned first inside, and the first is four radial segments near the wall, then after directing
the components of the second suitably the two form a turned pair. -/
theorem exists_turnedPair_reorient (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hwall : ∀ x, |‖Diagram.vertProj x‖ - 1| ≤ δ →
      (x ∈ L.carrier ↔ ∃ k, x = ‖Diagram.vertProj x‖ • wallPoint k))
    (hin : ∀ x, ‖Diagram.vertProj x‖ < 1 → (x ∈ L'.carrier ↔ axisTurn a x ∈ L.carrier))
    (hout : ∀ x, 1 ≤ ‖Diagram.vertProj x‖ → (x ∈ L'.carrier ↔ x ∈ L.carrier)) :
    ∃ (e : Fin n' → Bool) (P : TurnedPair L (L'.reorient e)), P.axis = a := by
  obtain ⟨v, hv⟩ := L.exists_velocity_field
  obtain ⟨v', hv'⟩ := L'.exists_velocity_field
  choose d hd using fun k => exists_wallSign hδ0 hδ1 hwall hv k
  set p : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => ‖Diagram.vertProj x‖ with hp
  have honly : ∀ x ∈ L.carrier, p x = 1 → ∃ k, x = wallPoint k := fun x hx h1 => by
    simp only [p] at h1
    obtain ⟨k, hk⟩ := (hwall x (by rw [h1]; simpa using hδ0.le)).1 hx
    exact ⟨k, by rw [hk, h1, one_smul]⟩
  have hcard : (Finset.univ.filter fun k => d k = true).card = 2 := by
    have h1 := card_wallSign_le hd hδ0 hv honly true
    have h2 := card_wallSign_le hd hδ0 hv honly false
    simp only [Bool.not_true, Bool.not_false] at h1 h2
    have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod 4)))
      fun k => d k = true
    simp only [Bool.not_eq_true, Finset.card_univ, ZMod.card] at h3
    omega
  set keep : Bool := d 0 == d (axisPerm a 0) with hkeep
  -- both links near the wall
  have hseg : ∀ x ∈ L'.carrier, |p x - 1| < δ → x ∈ L.carrier ∧ ∃ k, x = p x • wallPoint k := by
    intro x hx hδx
    rcases lt_or_ge (p x) 1 with h | h
    · have hT := (hin x h).1 hx
      obtain ⟨k, hk⟩ := (hwall _ (by rw [norm_vertProj_axisTurn]; exact hδx.le)).1 hT
      rw [norm_vertProj_axisTurn] at hk
      have hxe : x = p x • wallPoint (axisPerm a k) := by
        calc x = axisTurn a (axisTurn a x) := (axisTurn_axisTurn a x).symm
          _ = p x • wallPoint (axisPerm a k) := by rw [hk, axisTurn_smul_wallPoint]
      exact ⟨(hwall x hδx.le).2 ⟨_, hxe⟩, _, hxe⟩
    · have hL := (hout x h).1 hx
      exact ⟨hL, (hwall x hδx.le).1 hL⟩
  -- the two conditions on a sign agree near the wall
  let Out : ℝ → EuclideanSpace ℝ (Fin 3) → Prop := fun σ x =>
    1 - δ < p x → ∃ c : ℝ, 0 < c ∧ v' x = (σ * c) • v x
  let In : ℝ → EuclideanSpace ℝ (Fin 3) → Prop := fun σ x =>
    p x < 1 + δ → ∃ c : ℝ, 0 < c ∧
      v' x = (σ * boolSign keep * c) • axisTurn a (v (axisTurn a x))
  have hOI : ∀ σ, ∀ x ∈ L'.carrier, |p x - 1| < δ → (Out σ x ↔ In σ x) := by
    intro σ x hx hδx
    obtain ⟨-, k, hk⟩ := hseg x hx hδx
    obtain ⟨-, c₁, hc₁, h₁⟩ := hd k (p x) hδx
    obtain ⟨-, c₂, hc₂, h₂⟩ := hd (axisPerm a k) (p x) hδx
    have hT : axisTurn a (v (axisTurn a x)) =
        (boolSign (d (axisPerm a k)) * c₂) • wallPoint k := by
      conv_lhs => rw [hk, axisTurn_smul_wallPoint, h₂, axisTurn_smul_wallPoint, axisPerm_axisPerm]
    have hvx : v x = (boolSign (d k) * c₁) • wallPoint k := by conv_lhs => rw [hk, h₁]
    have hk' : boolSign keep = boolSign (d k) * boolSign (d (axisPerm a k)) := by
      rw [boolSign_mul, hkeep, beq_axisPerm_eq a d hcard k]
    have hs := boolSign_mul_self (d k)
    have hs' := boolSign_mul_self (d (axisPerm a k))
    have h12 := abs_lt.1 hδx
    constructor
    · intro h _
      obtain ⟨c, hc, hcv⟩ := h (by linarith)
      refine ⟨c * c₁ / c₂, by positivity, ?_⟩
      rw [hcv, hT, hvx, smul_smul, smul_smul, hk']
      congr 1
      field_simp
      linear_combination (-(σ * boolSign (d k))) * hs'
    · intro h _
      obtain ⟨c, hc, hcv⟩ := h (by linarith)
      refine ⟨c * c₂ / c₁, by positivity, ?_⟩
      rw [hcv, hT, hvx, smul_smul, smul_smul, hk']
      congr 1
      field_simp
      linear_combination (σ * boolSign (d k)) * hs'
  -- locally one sign
  have hloc : ∀ j u₀, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ᶠ u in 𝓝 u₀, Out σ (L' j u) ∧ In σ (L' j u) := by
    intro j u₀
    have hc : Continuous fun u => p (L' j u) :=
      continuous_norm_vertProj.comp (L'.contDiff j).continuous
    rcases lt_or_ge (1 - δ) (p (L' j u₀)) with h | h
    · obtain ⟨i, σ, ρ, hσ, hρ, hrun⟩ := exists_deriv_eq_smul_of_carrier_diff_subset L L'
        (B := {x | p x ≤ 1 - δ}) (isClosed_le continuous_norm_vertProj continuous_const)
        (fun x ⟨hx, hxB⟩ => by
          rcases lt_or_ge (p x) 1 with h1 | h1
          · exact (hseg x hx (abs_lt.2 ⟨by simp at hxB; linarith, by linarith⟩)).1
          · exact (hout x h1).1 hx)
        (k := j) (u₀ := u₀) (not_le.2 h)
      refine ⟨σ, hσ, ?_⟩
      filter_upwards [Metric.ball_mem_nhds u₀ hρ, hc.continuousAt.eventually_const_lt h]
        with u hu hu1
      have hO : Out σ (L' j u) := fun _ => by
        obtain ⟨s, c, hc, he, hd'⟩ := hrun u (by rwa [Metric.mem_ball, Real.dist_eq] at hu)
        exact ⟨c, hc, by rw [hv', hd', ← hv, he]⟩
      exact ⟨hO, fun h2 => (hOI σ _ (apply_mem_carrier L' j u)
        (abs_lt.2 ⟨by linarith, by linarith⟩)).1 hO h2⟩
    · have h' : p (L' j u₀) < 1 + δ := by linarith
      obtain ⟨i, σ, ρ, hσ, hρ, hrun⟩ := exists_deriv_eq_smul_of_carrier_diff_subset
        (L.mapEquiv (axisTurn a)) L' (B := {x | 1 + δ ≤ p x})
        (isClosed_le continuous_const continuous_norm_vertProj)
        (fun x ⟨hx, hxB⟩ => by
          have hT : axisTurn a x ∈ L.carrier := by
            rcases lt_or_ge (p x) 1 with h1 | h1
            · exact (hin x h1).1 hx
            · have h2 : |p x - 1| < δ := abs_lt.2 ⟨by linarith, by simp at hxB; linarith⟩
              obtain ⟨-, k, hk⟩ := hseg x hx h2
              rw [hk, axisTurn_smul_wallPoint]
              exact (hd _ _ h2).1
          obtain ⟨i, s, hs⟩ := mem_carrier.1 hT
          exact mem_carrier.2 ⟨i, s, by rw [mapEquiv_apply, hs, axisTurn_axisTurn]⟩)
        (k := j) (u₀ := u₀) (not_le.2 h')
      refine ⟨σ * boolSign keep, ?_, ?_⟩
      · rcases hσ with rfl | rfl <;> cases keep <;> simp [boolSign]
      filter_upwards [Metric.ball_mem_nhds u₀ hρ, hc.continuousAt.eventually_lt_const h']
        with u hu hu1
      have hI : In (σ * boolSign keep) (L' j u) := fun _ => by
        obtain ⟨s, c, hc, he, hd'⟩ := hrun u (by rwa [Metric.mem_ball, Real.dist_eq] at hu)
        refine ⟨c, hc, ?_⟩
        rw [mapEquiv_apply] at he
        have hder : deriv (L.mapEquiv (axisTurn a) i) s = axisTurn a (deriv (L i) s) :=
          ((axisTurn a).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
            ((L.contDiff i).differentiable (by simp) s).hasDerivAt).deriv
        rw [hv', hd', hder, mul_assoc σ (boolSign keep), boolSign_mul_self, mul_one, he,
          axisTurn_axisTurn, hv]
      exact ⟨fun h2 => (hOI _ _ (apply_mem_carrier L' j u)
        (abs_lt.2 ⟨by linarith, by linarith⟩)).2 hI h2, hI⟩
  -- the sign is unique, so constant on each component
  choose σ hσ1 hσ using hloc
  have hsame : ∀ (σ₁ σ₂ c₁ c₂ : ℝ) (z : EuclideanSpace ℝ (Fin 3)), (σ₁ = 1 ∨ σ₁ = -1) →
      (σ₂ = 1 ∨ σ₂ = -1) → 0 < c₁ → 0 < c₂ → z ≠ 0 → (σ₁ * c₁) • z = (σ₂ * c₂) • z → σ₁ = σ₂ := by
    intro σ₁ σ₂ c₁ c₂ z h1 h2 hc₁ hc₂ hz e
    have := smul_left_injective ℝ hz e
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> linarith
  have huniq : ∀ j u s s', Out s (L' j u) ∧ In s (L' j u) → Out s' (L' j u) ∧ In s' (L' j u) →
      (s = 1 ∨ s = -1) → (s' = 1 ∨ s' = -1) → s = s' := by
    intro j u s s' ⟨hO, hI⟩ ⟨hO', hI'⟩ hs hs'
    have hne : v' (L' j u) ≠ 0 := by rw [hv']; exact L'.deriv_ne_zero j u
    rcases lt_or_ge (1 - δ) (p (L' j u)) with h | h
    · obtain ⟨c, hc, e⟩ := hO h
      obtain ⟨c', hc', e'⟩ := hO' h
      exact hsame s s' c c' _ hs hs' hc hc' (fun h0 => hne (by rw [e, h0, smul_zero]))
        (e.symm.trans e')
    · obtain ⟨c, hc, e⟩ := hI (by linarith)
      obtain ⟨c', hc', e'⟩ := hI' (by linarith)
      set w := axisTurn a (v (axisTurn a (L' j u)))
      have e2 : (s' * c') • boolSign keep • w = (s * c) • boolSign keep • w := by
        rw [smul_smul, smul_smul, mul_right_comm s', mul_right_comm s]
        exact e'.symm.trans e
      refine (hsame s' s c' c _ hs' hs hc' hc (fun h0 => hne ?_) e2).symm
      rw [e', mul_right_comm s', mul_smul, h0, smul_zero]
  have hconst : ∀ j u, σ j u = σ j 0 := fun j u => by
    refine (IsLocallyConstant.iff_eventually_eq _).2 (fun u₁ => ?_) |>.apply_eq_of_isPreconnected
      isPreconnected_univ (mem_univ u) (mem_univ 0)
    filter_upwards [hσ j u₁] with u₂ hu₂
    exact huniq j u₂ _ _ ((hσ j u₂).self_of_nhds) hu₂ (hσ1 j u₂) (hσ1 j u₁)
  have hall : ∀ j u, Out (σ j 0) (L' j u) ∧ In (σ j 0) (L' j u) := fun j u => by
    rw [← hconst j u]
    exact (hσ j u).self_of_nhds
  -- direct the second link
  refine ⟨fun j => decide (σ j 0 = -1), {
    axis := a
    width := δ
    width_pos := hδ0
    width_lt := hδ1
    mem_wall := hwall
    mem_inside := fun x hx => by rw [carrier_reorient]; exact hin x hx
    mem_outside := fun x hx => by rw [carrier_reorient]; exact hout x hx
    insideReversed := !keep
    deriv_inside := fun i s j u hlt he => ?_
    deriv_outside := fun i s j u hgt he => ?_ }, rfl⟩
  all_goals
    rw [reorient_apply] at he
    have hder : deriv ((L'.reorient fun j => decide (σ j 0 = -1)) j) u =
        σ j 0 • v' (L' j (flip (decide (σ j 0 = -1)) u)) := by
      rw [hv']
      rcases hσ1 j 0 with h1 | h1
      · simp only [reorient, h1]
        norm_num [flip]
      · simp only [reorient, h1]
        simp [flip, deriv_comp_neg]
  · have hlt' : p (L' j (flip (decide (σ j 0 = -1)) u)) < 1 + δ := by
      simp only [p, he, norm_vertProj_axisTurn]; linarith
    obtain ⟨c, hc, e⟩ := (hall j _).2 hlt'
    refine ⟨c, hc, ?_⟩
    rw [hder, e, he, axisTurn_axisTurn, hv, smul_smul]
    congr 1
    rcases hσ1 j 0 with h1 | h1 <;> rw [h1] <;> cases keep <;> simp [boolSign]
  · have hgt' : 1 - δ < p (L' j (flip (decide (σ j 0 = -1)) u)) := by
      simp only [p, he]; linarith
    obtain ⟨c, hc, e⟩ := (hall j _).1 hgt'
    refine ⟨c, hc, ?_⟩
    rw [hder, e, he, hv, smul_smul]
    congr 1
    rcases hσ1 j 0 with h1 | h1 <;> rw [h1] <;> ring

end Link

end Knot
