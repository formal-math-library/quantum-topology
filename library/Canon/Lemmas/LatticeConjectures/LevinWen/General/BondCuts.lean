import Canon.Lemmas.LatticeConjectures.LevinWen.General.EdgeGauge
import Canon.Lemmas.LatticeConjectures.LevinWen.General.GaugeInterface
import Canon.Lemmas.LatticeConjectures.LevinWen.Corner.Units

/-!
# The bond gauge at an edge cut at the vacuum

Where two strings on one side of an edge meet at the vacuum label of the edge, the change of
variables on the edge is a bend, and so its channels carry the weights `d_u / (d_s d_a)`.

## Main results

* `LatticeConjectures.LevinWenNet.bondGauge_left_cut`,
  `LatticeConjectures.LevinWenNet.bondGauge_right_cut`: the weights, on the left and on the right.
-/

open Matrix

namespace LatticeConjectures.LevinWenNet

open FusionTheory LevinWen

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- A junction of a vacuum string on the right that keeps the label of the edge is the unit. -/
theorem junction_vacuum_right {x o : M} (ho : o = T.one) (χ : T.V x o x) :
    (⟨x, o, x, χ⟩ : State T) = ⟨x, T.one, x, T.unitL x⟩ := by
  subst ho
  rw [T.unitL_unique x χ]

/-- There is one junction of a vacuum string on the right of an edge that keeps its label. -/
theorem eq_of_vacuum_right {x o : M} (ho : o = T.one) (p q : T.V x o x) : p = q := by
  subst ho
  rw [T.unitL_unique x p, T.unitL_unique x q]

/-- Two vacuum strings on the right of an edge fuse to one. -/
theorem rightFusion_vacuum (x : M) (i m : State T) :
    rightFusion T ⟨x, T.one, x, T.unitL x⟩ ⟨x, T.one, x, T.unitL x⟩ i m =
      if i = ⟨T.one, T.one, T.one, T.unitL T.one⟩ ∧ m = ⟨x, T.one, x, T.unitL x⟩ then 1 else 0 := by
  classical
  have hd := dual_vacuum T
  let χ : T.V x (T.dual T.one) x := hd.symm ▸ T.unitL x
  have hstate := junction_vacuum_right hd χ
  have h := rightFusion_apply (T := T) (s := T.one) (t := T.one) (a := x) (a'' := x) ⟨x, χ, χ⟩ i m
  dsimp only at h
  rw [hstate] at h
  rw [h, Finset.sum_eq_single ⟨T.one, T.unitL T.one, χ⟩]
  · rw [rightGauge_unitL, if_pos rfl]
    exact if_congr (by rw [hstate]) rfl rfl
  · rintro ⟨u, μ, g⟩ _ hne
    obtain rfl : T.one = u := T.vacuum_left _ _ μ
    refine absurd ?_ hne
    rw [T.unitL_unique _ μ]
    have hg : g = χ := eq_of_vacuum_right hd g χ
    rw [hg]
  · simp

/-- Two vacuum strings on the left of an edge fuse to one. -/
theorem leftFusion_vacuum (x : M) (i m : State T) :
    leftFusion T ⟨T.one, x, x, T.unitR x⟩ ⟨T.one, x, x, T.unitR x⟩ i m =
      if i = ⟨T.one, T.one, T.one, T.unitL T.one⟩ ∧ m = ⟨T.one, x, x, T.unitR x⟩ then 1 else 0 := by
  classical
  rw [leftFusion_apply (T := T) (a := x) (a'' := x) ⟨x, T.unitR x, T.unitR x⟩,
    Finset.sum_eq_single ⟨T.one, T.unitL T.one, T.unitR x⟩]
  · rw [leftGauge_unitL, if_pos rfl]
  · rintro ⟨u, μ, g⟩ _ hne
    obtain rfl : T.one = u := T.vacuum_left _ _ μ
    refine absurd ?_ hne
    rw [T.unitL_unique _ μ, T.unitR_unique _ g]
  · simp

/-- The bond gauge where strings on the left meet at the vacuum label: a bend of the channel. -/
theorem bondGauge_leftRise_leftFall (s a u : M) (i : T.V s (T.dual a) u) (m : Bond T) :
    bondGauge T (leftRise T s) (leftFall T a) ⟨s, T.dual a, u, i⟩
        ⟨T.one, T.one, T.one, T.unitR T.one⟩ m =
      ∑ g : T.V u a s, if m = (⟨u, a, s, g⟩, ⟨s, T.one, s, T.unitL s⟩) then
        T.bendRight (T.cupRev a) s u i g else 0 := by
  classical
  have hX : ∀ kl kr : State T,
      edgeExchange T (⟨s, T.one, s, T.unitL s⟩) ⟨T.one, T.one, T.one, T.unitL T.one⟩ kl kr =
        if kl = ⟨s, T.one, s, T.unitL s⟩ ∧ kr = ⟨s, T.one, s, T.unitL s⟩ then 1 else 0 := by
    intro kl kr
    rw [edgeExchange_apply (T := T) (a := T.one) (a'' := s) ⟨T.one, T.unitL s, T.unitL T.one⟩,
      Finset.sum_eq_single ⟨s, T.unitL s, T.unitL s⟩]
    · have h1 := T.triangle s T.one s (T.unitL s)
      rw [T.unitR_one] at h1
      rw [h1]
    · rintro ⟨x, l1, l2⟩ _ hne
      obtain rfl : s = x := T.vacuum_right _ _ l1
      exact absurd (by rw [T.unitL_unique _ l1, T.unitL_unique _ l2]) hne
    · simp
  have hL : ∀ (iL m₁ : State T),
      leftFusion T ⟨s, T.one, s, T.unitL s⟩ ⟨T.dual a, a, T.one, T.cupRev a⟩ iL m₁ =
        ∑ l : Σ v, T.V s (T.dual a) v × T.V v a s,
          if iL = ⟨s, T.dual a, l.1, l.2.1⟩ ∧ m₁ = ⟨l.1, a, s, l.2.2⟩ then
            T.bendRight (T.cupRev a) s l.1 l.2.1 l.2.2 else 0 := fun iL m₁ =>
    leftFusion_apply (T := T) (a := a) (a'' := s) ⟨T.one, T.unitL s, T.cupRev a⟩ iL m₁
  unfold bondGauge leftRise leftFall
  dsimp only
  rw [Finset.sum_eq_single ⟨s, T.one, s, T.unitL s⟩, Finset.sum_eq_single ⟨s, T.one, s, T.unitL s⟩]
  · rw [hX, if_pos ⟨rfl, rfl⟩, one_mul, rightFusion_vacuum, hL, Finset.sum_mul, Fintype.sum_sigma,
      Finset.sum_eq_single u, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun g _ => ?_
      simp only [T.unitR_one, true_and, Prod.ext_iff, mul_ite, mul_one, mul_zero]
      split_ifs <;> simp_all
    · intro i' _ hne
      refine Finset.sum_eq_zero fun g _ => ?_
      exact mul_eq_zero_of_left (if_neg fun h => hne (by simpa using h.1.symm)) _
    · simp
    · intro v _ hne
      refine Finset.sum_eq_zero fun l _ => ?_
      exact mul_eq_zero_of_left (if_neg fun h => hne
          (congrArg (fun z : State T => z.2.2.1) h.1).symm) _
    · simp
  · intro kr _ hne
    rw [hX, if_neg fun h => hne h.2, zero_mul, zero_mul]
  · simp
  · intro kl _ hne
    exact Finset.sum_eq_zero fun kr _ => by rw [hX, if_neg fun h => hne h.1, zero_mul, zero_mul]
  · simp

/-- The bond gauge where strings on the right meet at the vacuum label: a bend of the channel,
turned around. -/
theorem bondGauge_rightRise_rightFall (s a u : M) (i : T.V s a u) (m : Bond T) :
    bondGauge T (rightRise T s) (rightFall T a) ⟨T.one, T.one, T.one, T.unitR T.one⟩
        ⟨s, a, u, i⟩ m =
      ∑ g : T.V a (T.dual u) (T.dual s),
        if m = (⟨T.one, a, a, T.unitR a⟩, ⟨a, T.dual u, T.dual s, g⟩) then
          rightGauge T (T.unitR (T.dual s)) (T.cup a) i g else 0 := by
  classical
  have hX : ∀ kl kr : State T,
      edgeExchange T (⟨T.one, T.one, T.one, T.unitR T.one⟩) ⟨a, T.dual a, T.one, T.cup a⟩ kl kr =
        if kl = ⟨T.one, a, a, T.unitR a⟩ ∧ kr = ⟨a, T.dual a, T.one, T.cup a⟩ then 1 else 0 := by
    intro kl kr
    rw [edgeExchange_apply (T := T) (a := a) (a'' := T.one) ⟨T.one, T.unitR T.one, T.cup a⟩,
      Finset.sum_eq_single ⟨a, T.unitR a, T.cup a⟩]
    · rw [T.F_vacuum_left, if_pos rfl]
    · rintro ⟨x, l1, l2⟩ _ hne
      obtain rfl : a = x := T.vacuum_left _ _ l1
      exact absurd (by rw [T.unitR_unique _ l1, (T.subsingleton_V_one _ _).elim l2 (T.cup a)]) hne
    · simp
  have hR : ∀ (iR m₂ : State T),
      rightFusion T ⟨T.one, T.dual s, T.dual s, T.unitR (T.dual s)⟩ ⟨a, T.dual a, T.one, T.cup a⟩
          iR m₂ =
        ∑ l : Σ v, T.V s a v × T.V a (T.dual v) (T.dual s),
          if iR = ⟨s, a, l.1, l.2.1⟩ ∧ m₂ = ⟨a, T.dual l.1, T.dual s, l.2.2⟩ then
            rightGauge T (T.unitR (T.dual s)) (T.cup a) l.2.1 l.2.2 else 0 := fun iR m₂ =>
    rightFusion_apply (T := T) (a := a) (a'' := T.dual s)
      ⟨T.one, T.unitR (T.dual s), T.cup a⟩ iR m₂
  unfold bondGauge rightRise rightFall
  dsimp only
  rw [Finset.sum_eq_single ⟨T.one, a, a, T.unitR a⟩,
    Finset.sum_eq_single ⟨a, T.dual a, T.one, T.cup a⟩]
  · rw [hX, if_pos ⟨rfl, rfl⟩, one_mul, leftFusion_vacuum, hR, Finset.mul_sum, Fintype.sum_sigma,
      Finset.sum_eq_single u, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun g _ => ?_
      simp only [T.unitR_one, true_and, Prod.ext_iff, ite_mul, zero_mul, one_mul, mul_ite, mul_zero]
      split_ifs <;> simp_all
    · intro i' _ hne
      refine Finset.sum_eq_zero fun g _ => ?_
      exact mul_eq_zero_of_right _ (if_neg fun h => hne (by simpa using h.1.symm))
    · simp
    · intro v _ hne
      refine Finset.sum_eq_zero fun l _ => ?_
      exact mul_eq_zero_of_right _ (if_neg fun h => hne
          (congrArg (fun z : State T => z.2.2.1) h.1).symm)
    · simp
  · intro kr _ hne
    rw [hX, if_neg fun h => hne h.2, zero_mul, zero_mul]
  · simp
  · intro kl _ hne
    exact Finset.sum_eq_zero fun kr _ => by rw [hX, if_neg fun h => hne h.1, zero_mul, zero_mul]
  · simp

/-- **The weight of a channel at a cut edge,** for strings on the left. -/
theorem bondGauge_left_cut (s a u : M) (m m' : Bond T)
    (hm : IsChannelBond T ⟨T.one, u, u, T.unitR u⟩ ⟨T.one, T.one, T.one, T.unitR T.one⟩ m)
    (ha : m.1.2.1 = a) (hs : m.2.2.2.1 = s) :
    ∑ i : T.V s (T.dual a) u,
        bondGauge T (leftRise T s) (leftFall T a) ⟨s, T.dual a, u, i⟩
            ⟨T.one, T.one, T.one, T.unitR T.one⟩ m *
          star (bondGauge T (leftRise T s) (leftFall T a) ⟨s, T.dual a, u, i⟩
            ⟨T.one, T.one, T.one, T.unitR T.one⟩ m') =
      if m = m' then ((T.qdim u / (T.qdim s * T.qdim a) : ℝ) : ℂ) else 0 := by
  classical
  obtain ⟨⟨u', a', x, g⟩, ⟨x', o, s', χ⟩⟩ := m
  obtain ⟨h1, h2, h3⟩ := hm
  dsimp only at h1 h2 h3 ha hs
  obtain rfl : u = u' := h1.symm
  obtain rfl : a = a' := ha.symm
  obtain rfl : s = s' := hs.symm
  obtain rfl : T.one = o := (dual_vacuum T).symm.trans h2.symm
  obtain rfl : x' = s := T.vacuum_right _ _ χ
  subst h3
  rw [T.unitL_unique _ χ]
  simp only [bondGauge_leftRise_leftFall, star_sum, apply_ite star, star_zero]
  simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and, and_true, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  by_cases hm' : ∃ g', m' = (⟨u, a, x, g'⟩, ⟨x, T.one, x, T.unitL x⟩)
  · obtain ⟨g', rfl⟩ := hm'
    simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and, and_true, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    have hc := congrFun (congrFun (T.conjTranspose_mul_bendRight (T.cupRev a) x u) g') g
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      T.qdim_dual, smul_eq_mul, mul_ite, mul_one, mul_zero] at hc
    rw [← if_congr (eq_comm (a := g') (b := g)) rfl rfl, ← hc]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · push Not at hm'
    rw [if_neg fun h => hm' g h.symm]
    simp [hm']

/-- **The weight of a channel at a cut edge,** for strings on the right. -/
theorem bondGauge_right_cut (s a u : M) (m m' : Bond T)
    (hm : IsChannelBond T ⟨T.one, T.one, T.one, T.unitR T.one⟩ ⟨T.one, u, u, T.unitR u⟩ m)
    (ha : m.1.2.1 = a) (hs : m.2.2.2.1 = T.dual s) :
    ∑ i : T.V s a u,
        bondGauge T (rightRise T s) (rightFall T a) ⟨T.one, T.one, T.one, T.unitR T.one⟩
            ⟨s, a, u, i⟩ m *
          star (bondGauge T (rightRise T s) (rightFall T a) ⟨T.one, T.one, T.one, T.unitR T.one⟩
            ⟨s, a, u, i⟩ m') =
      if m = m' then ((T.qdim u / (T.qdim s * T.qdim a) : ℝ) : ℂ) else 0 := by
  classical
  obtain ⟨⟨o, a', x, χ⟩, ⟨x', v, t, g⟩⟩ := m
  obtain ⟨h1, h2, h3⟩ := hm
  dsimp only at h1 h2 h3 ha hs
  obtain rfl : T.one = o := h1.symm
  obtain rfl : a = a' := ha.symm
  obtain rfl : a = x := T.vacuum_left _ _ χ
  obtain rfl : T.dual u = v := h2.symm
  obtain rfl : T.dual s = t := hs.symm
  subst h3
  rw [T.unitR_unique _ χ]
  simp only [bondGauge_rightRise_rightFall, star_sum, apply_ite star, star_zero]
  simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  by_cases hm' : ∃ g', m' = (⟨T.one, a, a, T.unitR a⟩, ⟨a, T.dual u, T.dual s, g'⟩)
  · obtain ⟨g', rfl⟩ := hm'
    simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    -- the turn is unitary, and what is left is the bend of the channel
    let B := T.bendLeft (T.cup a) (T.dual s) (T.dual u)
    let U := turnGauge T s a u
    have hR : ∀ i h, rightGauge T (T.unitR (T.dual s)) (T.cup a) i h = (Bᴴ * U) h i := fun i h =>
      Finset.sum_congr rfl fun ν _ => mul_comm _ _
    have hBU : (Bᴴ * U) * (Bᴴ * U)ᴴ =
        ((T.qdim u / (T.qdim s * T.qdim a) : ℝ) : ℂ) • 1 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U,
        turnGauge_mul_conjTranspose, Matrix.one_mul, conjTranspose_conjTranspose,
        T.conjTranspose_mul_bendLeft, T.qdim_dual, T.qdim_dual, T.qdim_dual, mul_comm (T.qdim a)]
    have hc := congrFun (congrFun hBU g) g'
    simp only [Matrix.mul_apply (M := Bᴴ * U), conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at hc
    simp only [hR]
    exact hc
  · push Not at hm'
    rw [if_neg fun h => hm' g h.symm]
    simp [hm']

end LatticeConjectures.LevinWenNet
