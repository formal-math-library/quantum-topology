import Canon.Lemmas.LatticeConjectures.LevinWen.Corner.Exchange
import Canon.Lemmas.LatticeConjectures.LevinWen.General.EdgeGauge
import Canon.Lemmas.LatticeConjectures.LevinWen.General.NetSupport

/-!
# Products of two corners

The products of two corner matrices at one vertex, for all junctions: two corners of different
kinds are exchanged by `edgeExchange` on their common edge, two corners of one kind fuse by
`leftFusion` and `rightFusion`.

## Main results

* `LatticeConjectures.LevinWenNet.cornerL_mul_cornerR`, `cornerL_mul_cornerMid`,
  `cornerMid_mul_cornerR`: the exchanges.
* `LatticeConjectures.LevinWenNet.cornerL_mul_cornerL`, `cornerMid_mul_cornerMid`,
  `cornerR_mul_cornerR`: the fusions.
-/

namespace LatticeConjectures.LevinWenNet

open FusionTheory LevinWen

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The labels that a non-zero corner between the first leg and the root forces. -/
theorem cornerL_eq_zero {s : M} {j k : State T} (h : ¬(j.1 = s ∧ k.1 = s)) :
    cornerL T s j k = 0 := by
  ext x' x
  by_contra hne
  exact h ⟨(cornerL_ne_zero hne).1, (cornerL_ne_zero hne).2.1⟩

/-- The labels that a non-zero corner between the two legs forces. -/
theorem cornerMid_eq_zero {s : M} {j k : State T} (h : ¬(j.2.1 = T.dual s ∧ k.1 = s)) :
    cornerMid T s j k = 0 := by
  ext x' x
  by_contra hne
  exact h ⟨(cornerMid_ne_zero hne).1, (cornerMid_ne_zero hne).2.1⟩

/-- The labels that a non-zero corner between the second leg and the root forces. -/
theorem cornerR_eq_zero {s : M} {j k : State T} (h : ¬(j.2.1 = T.dual s ∧ k.2.1 = T.dual s)) :
    cornerR T s j k = 0 := by
  ext x' x
  by_contra hne
  exact h ⟨(cornerR_ne_zero hne).1, (cornerR_ne_zero hne).2.1⟩

/-- The corner between the first leg and the root at junctions with its string. -/
theorem cornerL_apply (s : M) {a a' c c' : M} (φ : T.V s a a') (ψ : T.V s c c') :
    cornerL T s ⟨s, a, a', φ⟩ ⟨s, c, c', ψ⟩ =
      T.moveL s (some ⟨a, a', φ⟩) (some ⟨c, c', ψ⟩) := by
  rw [cornerL, Finset.sum_eq_single ⟨a, a', φ⟩, Finset.sum_eq_single ⟨c, c', ψ⟩,
    if_pos ⟨rfl, rfl⟩]
  · exact fun g _ hg => if_neg fun e => hg (by cases e.2; rfl)
  · simp
  · exact fun g _ hg => Finset.sum_eq_zero fun g' _ =>
      if_neg fun e => hg (by cases e.1; rfl)
  · simp

/-- A junction on the right determines its fusion. -/
theorem rightJunction_injective (s : M) : Function.Injective (rightJunction T s) := by
  rintro ⟨x, x', χ⟩ ⟨y, y', χ'⟩ h
  cases h
  rfl

/-- The corner between the two legs at junctions with its string. -/
theorem cornerMid_apply (s : M) {a a' b b' : M} (φ : T.V a (T.dual s) a') (ψ : T.V s b b') :
    cornerMid T s ⟨a, T.dual s, a', φ⟩ ⟨s, b, b', ψ⟩ =
      T.moveMid s (some ⟨a, a', φ⟩) (some ⟨b, b', ψ⟩) := by
  rw [cornerMid, Finset.sum_eq_single ⟨a, a', φ⟩, Finset.sum_eq_single ⟨b, b', ψ⟩,
    if_pos ⟨rfl, rfl⟩]
  · exact fun g _ hg => if_neg fun e => hg (by cases e.2; rfl)
  · simp
  · exact fun g _ hg => Finset.sum_eq_zero fun g' _ =>
      if_neg fun e => hg (rightJunction_injective s e.1).symm
  · simp

/-- The corner between the second leg and the root at junctions with its string. -/
theorem cornerR_apply (s : M) {b b' c c' : M} (φ : T.V b (T.dual s) b')
    (ψ : T.V c (T.dual s) c') :
    cornerR T s ⟨b, T.dual s, b', φ⟩ ⟨c, T.dual s, c', ψ⟩ =
      T.moveR s (some ⟨b, b', φ⟩) (some ⟨c, c', ψ⟩) := by
  rw [cornerR, Finset.sum_eq_single ⟨b, b', φ⟩, Finset.sum_eq_single ⟨c, c', ψ⟩,
    if_pos ⟨rfl, rfl⟩]
  · exact fun g _ hg => if_neg fun e => hg (rightJunction_injective s e.2).symm
  · simp
  · exact fun g _ hg => Finset.sum_eq_zero fun g' _ =>
      if_neg fun e => hg (rightJunction_injective s e.1).symm
  · simp

/-- Matrices whose non-zero entries meet at no state have product zero. -/
theorem mul_eq_zero_of_meet {A B : Matrix (State T) (State T) ℂ}
    (h : ∀ x' y x, A x' y ≠ 0 → B y x ≠ 0 → False) : A * B = 0 := by
  ext x' x
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_contra hne
  exact h x' y x (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)

/-- A weighted sum of indicators, paired with a function of two junctions. -/
theorem sum_sum_smul_ite {ι N : Type*} [Fintype ι] [AddCommMonoid N] [Module ℂ N]
    (f g : ι → State T) (w : ι → ℂ) (A : State T → State T → N) :
    ∑ x, ∑ y, (∑ l, if x = f l ∧ y = g l then w l else 0) • A x y =
      ∑ l, w l • A (f l) (g l) := by
  simp only [Finset.sum_smul]
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single (f l), Finset.sum_eq_single (g l), if_pos ⟨rfl, rfl⟩]
  · exact fun y _ hy => by rw [if_neg fun e => hy e.2, zero_smul]
  · simp
  · exact fun x _ hx => Finset.sum_eq_zero fun y _ => by rw [if_neg fun e => hx e.1, zero_smul]
  · simp

/-- **Exchange on the root.** -/
theorem cornerL_mul_cornerR (s t : M) (j k j₁ k₁ : State T) :
    cornerL T s j k * cornerR T t j₁ k₁ =
      ∑ kl, ∑ kr,
        star (edgeExchange T k k₁ kl kr) • (cornerR T t j₁ kr * cornerL T s j kl) := by
  by_cases h : j.1 = s ∧ k.1 = s ∧ j₁.2.1 = T.dual t ∧ k₁.2.1 = T.dual t ∧ k₁.2.2.1 = k.2.1
  · obtain ⟨hj, hk, hj₁, hk₁, hm⟩ := h
    obtain ⟨s', a, a', φ⟩ := j
    obtain ⟨s'', c₂, c'', ψ⟩ := k
    obtain ⟨b, t', b', χ⟩ := j₁
    obtain ⟨c, t'', m, χc⟩ := k₁
    subst hj hj₁ hm
    change s'' = s' at hk
    change t'' = T.dual t at hk₁
    subst hk hk₁
    rw [cornerL_apply, cornerR_apply,
      moveL_mul_moveR T s'' t φ χ (⟨m, ψ, χc⟩ : Σ x, T.V s'' x c'' × T.V c (T.dual t) x)]
    simp only [edgeExchange_apply (⟨m, ψ, χc⟩ : Σ x, T.V s'' x c'' × T.V c (T.dual t) x),
      star_sum, apply_ite star, star_zero, sum_sum_smul_ite, cornerL_apply, cornerR_apply]
  · have hr : ∀ kl kr,
        star (edgeExchange T k k₁ kl kr) • (cornerR T t j₁ kr * cornerL T s j kl) = 0 := by
      intro kl kr
      by_contra hne
      obtain ⟨hX, hP⟩ := smul_ne_zero_iff.1 hne
      obtain ⟨e1, e2, e3, -⟩ := edgeExchange_ne_zero (star_ne_zero.1 hX)
      refine h ⟨?_, ?_, ?_, ?_, e3⟩
      · by_contra h0
        exact hP (by rw [cornerL_eq_zero fun e => h0 e.1, mul_zero])
      · by_contra h0
        exact hP (by rw [cornerL_eq_zero fun e => h0 (e1 ▸ e.2), mul_zero])
      · by_contra h0
        exact hP (by rw [cornerR_eq_zero fun e => h0 e.1, zero_mul])
      · by_contra h0
        exact hP (by rw [cornerR_eq_zero fun e => h0 (e2 ▸ e.2), zero_mul])
    simp only [hr, Finset.sum_const_zero]
    refine mul_eq_zero_of_meet fun x' y x hA hB => ?_
    obtain ⟨l1, l2, -, -, l5, -⟩ := cornerL_ne_zero hA
    obtain ⟨r1, r2, -, -, -, r6, -⟩ := cornerR_ne_zero hB
    exact h ⟨l1, l2, r1, r2, r6.symm.trans l5⟩

/-- **Exchange on the first leg.** -/
theorem cornerL_mul_cornerMid (s t : M) (j k j₁ k₁ : State T) :
    cornerL T s j k * cornerMid T t j₁ k₁ =
      ∑ kl, ∑ kr, edgeExchange T j j₁ kl kr • (cornerMid T t kr k₁ * cornerL T s kl k) := by
  by_cases h : j.1 = s ∧ k.1 = s ∧ j₁.2.1 = T.dual t ∧ k₁.1 = t ∧ j₁.2.2.1 = j.2.1
  · obtain ⟨hj, hk, hj₁, hk₁, hm⟩ := h
    obtain ⟨s', a₂, a'', φ⟩ := j
    obtain ⟨s'', c, c', ψ⟩ := k
    obtain ⟨a, t', m, χ⟩ := j₁
    obtain ⟨t'', b, b', ψb⟩ := k₁
    subst hj hk₁ hm
    change s'' = s' at hk
    change t' = T.dual t'' at hj₁
    subst hk hj₁
    rw [cornerL_apply, cornerMid_apply, moveL_mul_moveMid T s'' t'' ψ ψb
      (⟨m, φ, χ⟩ : Σ x, T.V s'' x a'' × T.V a (T.dual t'') x)]
    simp only [edgeExchange_apply (⟨m, φ, χ⟩ : Σ x, T.V s'' x a'' × T.V a (T.dual t'') x),
      sum_sum_smul_ite, cornerL_apply, cornerMid_apply]
  · have hr : ∀ kl kr,
        edgeExchange T j j₁ kl kr • (cornerMid T t kr k₁ * cornerL T s kl k) = 0 := by
      intro kl kr
      by_contra hne
      obtain ⟨hX, hP⟩ := smul_ne_zero_iff.1 hne
      obtain ⟨e1, e2, e3, -⟩ := edgeExchange_ne_zero hX
      refine h ⟨?_, ?_, ?_, ?_, e3⟩
      · by_contra h0
        exact hP (by rw [cornerL_eq_zero fun e => h0 (e1 ▸ e.1), mul_zero])
      · by_contra h0
        exact hP (by rw [cornerL_eq_zero fun e => h0 e.2, mul_zero])
      · by_contra h0
        exact hP (by rw [cornerMid_eq_zero fun e => h0 (e2 ▸ e.1), zero_mul])
      · by_contra h0
        exact hP (by rw [cornerMid_eq_zero fun e => h0 e.2, zero_mul])
    simp only [hr, Finset.sum_const_zero]
    refine mul_eq_zero_of_meet fun x' y x hA hB => ?_
    obtain ⟨l1, l2, l3, -⟩ := cornerL_ne_zero hA
    obtain ⟨m1, m2, -, m4, -⟩ := cornerMid_ne_zero hB
    exact h ⟨l1, l2, m1, m2, m4.symm.trans l3⟩

/-- **Exchange on the second leg.** -/
theorem cornerMid_mul_cornerR (s t : M) (j k j₁ k₁ : State T) :
    cornerMid T s j k * cornerR T t j₁ k₁ =
      ∑ kl, ∑ kr, edgeExchange T k j₁ kl kr • (cornerR T t kr k₁ * cornerMid T s j kl) := by
  by_cases h : j.2.1 = T.dual s ∧ k.1 = s ∧ j₁.2.1 = T.dual t ∧ k₁.2.1 = T.dual t ∧
      j₁.2.2.1 = k.2.1
  · obtain ⟨hj, hk, hj₁, hk₁, hm⟩ := h
    obtain ⟨a, s', a', φ⟩ := j
    obtain ⟨s'', b₂, b'', ψ⟩ := k
    obtain ⟨b, t', m, χ⟩ := j₁
    obtain ⟨c, t'', c', χc⟩ := k₁
    subst hk hj₁ hm
    change s' = T.dual s'' at hj
    change t'' = T.dual t at hk₁
    subst hj hk₁
    rw [cornerMid_apply, cornerR_apply, moveMid_mul_moveR T s'' t φ χc
      (⟨m, ψ, χ⟩ : Σ x, T.V s'' x b'' × T.V b (T.dual t) x)]
    simp only [edgeExchange_apply (⟨m, ψ, χ⟩ : Σ x, T.V s'' x b'' × T.V b (T.dual t) x),
      sum_sum_smul_ite, cornerMid_apply, cornerR_apply]
  · have hr : ∀ kl kr,
        edgeExchange T k j₁ kl kr • (cornerR T t kr k₁ * cornerMid T s j kl) = 0 := by
      intro kl kr
      by_contra hne
      obtain ⟨hX, hP⟩ := smul_ne_zero_iff.1 hne
      obtain ⟨e1, e2, e3, -⟩ := edgeExchange_ne_zero hX
      refine h ⟨?_, ?_, ?_, ?_, e3⟩
      · by_contra h0
        exact hP (by rw [cornerMid_eq_zero fun e => h0 e.1, mul_zero])
      · by_contra h0
        exact hP (by rw [cornerMid_eq_zero fun e => h0 (e1 ▸ e.2), mul_zero])
      · by_contra h0
        exact hP (by rw [cornerR_eq_zero fun e => h0 (e2 ▸ e.1), zero_mul])
      · by_contra h0
        exact hP (by rw [cornerR_eq_zero fun e => h0 e.2, zero_mul])
    simp only [hr, Finset.sum_const_zero]
    refine mul_eq_zero_of_meet fun x' y x hA hB => ?_
    obtain ⟨m1, m2, -, -, m5, -⟩ := cornerMid_ne_zero hA
    obtain ⟨r1, r2, -, r4, -⟩ := cornerR_ne_zero hB
    exact h ⟨m1, m2, r1, r2, r4.symm.trans m5⟩

/-- A sum over channels of indicators, paired with a function of the channel and two junctions. -/
theorem sum_channel_smul {ι κ N : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid N]
    [Module ℂ N] (f : ι → State T) (f' : κ → State T) (g : ι → State T) (g' : κ → State T)
    (v : ι → ℂ) (w : κ → ℂ) (A : State T → State T → State T → N) (P : State T → Prop)
    [DecidablePred P] (hP : ∀ l, P (f l)) :
    ∑ i, ∑ m, ∑ n, (if P i then (∑ l, if i = f l ∧ m = g l then v l else 0) *
        (∑ l', if i = f' l' ∧ n = g' l' then w l' else 0) else 0) • A i m n =
      ∑ l, ∑ l', (if f l = f' l' then v l * w l' else 0) • A (f l) (g l) (g' l') := by
  calc _ = ∑ i, ∑ m, (∑ l, if i = f l ∧ m = g l then v l else 0) •
        ∑ n, (∑ l', if i = f' l' ∧ n = g' l' then w l' else 0) • A i m n := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [smul_smul]
        by_cases hi : P i
        · rw [if_pos hi]
        · rw [if_neg hi, Finset.sum_eq_zero fun l _ => if_neg
            fun (e : i = f l ∧ m = g l) => hi (e.1 ▸ hP l), zero_mul]
    _ = ∑ l, v l • ∑ n, (∑ l', if f l = f' l' ∧ n = g' l' then w l' else 0) •
        A (f l) (g l) n :=
      sum_sum_smul_ite f g v fun i m =>
        ∑ n, (∑ l', if i = f' l' ∧ n = g' l' then w l' else 0) • A i m n
    _ = _ := by
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [Finset.smul_sum, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l' _ => ?_
        rw [Finset.sum_eq_single (g' l')]
        · by_cases hf : f l = f' l'
          · rw [if_pos ⟨hf, rfl⟩, if_pos hf, smul_smul]
          · simp [hf]
        · exact fun n _ hn => by rw [if_neg fun e => hn e.2, zero_smul, smul_zero]
        · simp

/-- The channel of a pair of data determines the pair. -/
theorem sum_pairs {s t : M} {α β : M → Type*} [∀ u, Fintype (α u)] [∀ u, Fintype (β u)]
    {N : Type*} [AddCommMonoid N] (F : ∀ u, T.V s t u → α u → ∀ u', T.V s t u' → β u' → N) :
    ∑ l : (Σ u, T.V s t u × α u), ∑ l' : (Σ u, T.V s t u × β u),
        (if (⟨s, t, l.1, l.2.1⟩ : State T) = ⟨s, t, l'.1, l'.2.1⟩ then
          F l.1 l.2.1 l.2.2 l'.1 l'.2.1 l'.2.2 else 0) =
      ∑ u, ∑ μ, ∑ g, ∑ g', F u μ g u μ g' := by
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun μ _ =>
    Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single u, Finset.sum_eq_single μ]
  · exact Finset.sum_congr rfl fun g' _ => if_pos rfl
  · exact fun μ' _ hμ => Finset.sum_eq_zero fun g' _ => if_neg fun e => hμ <| by
      cases e
      rfl
  · simp
  · exact fun u' _ hu => Finset.sum_eq_zero fun μ' _ => Finset.sum_eq_zero fun g' _ =>
      if_neg fun e => hu (congrArg (fun z : State T => z.2.2.1) e).symm
  · simp

/-- **Two strings on the corner between the first leg and the root.** -/
theorem cornerL_mul_cornerL (s t : M) (j k j₁ k₁ : State T) :
    cornerL T s j k * cornerL T t j₁ k₁ = ∑ i, ∑ m, ∑ n,
      (if IsChannel T s t i then leftFusion T j j₁ i m * star (leftFusion T k k₁ i n) else 0) •
        cornerL T i.2.2.1 m n := by
  by_cases h : j.1 = s ∧ k.1 = s ∧ j₁.1 = t ∧ k₁.1 = t ∧ j₁.2.2.1 = j.2.1 ∧ k₁.2.2.1 = k.2.1
  · obtain ⟨hj, hk, hj₁, hk₁, hm, hn⟩ := h
    obtain ⟨s', x, a'', φ⟩ := j
    obtain ⟨s'', y, c'', φc⟩ := k
    obtain ⟨t', a, x', ψ⟩ := j₁
    obtain ⟨t'', c, y', ψc⟩ := k₁
    subst hj hj₁ hm hn
    change s'' = s' at hk
    change t'' = t' at hk₁
    subst hk hk₁
    rw [cornerL_apply, cornerL_apply, moveL_mul_moveL]
    simp only [leftFusion_apply (⟨x', φ, ψ⟩ : Σ x, T.V s'' x a'' × T.V t'' a x),
      leftFusion_apply (⟨y', φc, ψc⟩ : Σ x, T.V s'' x c'' × T.V t'' c x), star_sum,
      apply_ite star, star_zero]
    rw [sum_channel_smul _ _ _ _ _ _ (fun i m n => cornerL T i.2.2.1 m n) _
      fun l => ⟨rfl, rfl⟩]
    simp only [ite_smul, zero_smul]
    symm
    refine Eq.trans (sum_pairs fun u μ g u' μ' g' =>
      (leftGauge T φ ψ μ g * star (leftGauge T φc ψc μ' g')) •
        cornerL T u ⟨u, a, a'', g⟩ ⟨u', c, c'', g'⟩) ?_
    simp only [cornerL_apply]
  · have hr : ∀ i m n, (if IsChannel T s t i then
        leftFusion T j j₁ i m * star (leftFusion T k k₁ i n) else 0) •
          cornerL T i.2.2.1 m n = 0 := by
      intro i m n
      split_ifs with hi
      · by_contra hne
        obtain ⟨hG, hG'⟩ := mul_ne_zero_iff.1 (smul_ne_zero_iff.1 hne).1
        obtain ⟨f1, f2, f3, -⟩ := leftFusion_ne_zero hG
        obtain ⟨g1, g2, g3, -⟩ := leftFusion_ne_zero (star_ne_zero.1 hG')
        exact h ⟨f1.symm.trans hi.1, g1.symm.trans hi.1, f2.symm.trans hi.2,
          g2.symm.trans hi.2, f3, g3⟩
      · exact zero_smul _ _
    simp only [hr, Finset.sum_const_zero]
    refine mul_eq_zero_of_meet fun x' y x hA hB => ?_
    obtain ⟨l1, l2, l3, -, l5, -⟩ := cornerL_ne_zero hA
    obtain ⟨n1, n2, -, n4, -, n6, -⟩ := cornerL_ne_zero hB
    exact h ⟨l1, l2, n1, n2, n4.symm.trans l3, n6.symm.trans l5⟩

/-- **Two strings on the corner between the two legs.** -/
theorem cornerMid_mul_cornerMid (s t : M) (j k j₁ k₁ : State T) :
    cornerMid T s j k * cornerMid T t j₁ k₁ = ∑ i, ∑ m, ∑ n,
      (if IsChannel T s t i then rightFusion T j j₁ i m * leftFusion T k k₁ i n else 0) •
        cornerMid T i.2.2.1 m n := by
  by_cases h : j.2.1 = T.dual s ∧ k.1 = s ∧ j₁.2.1 = T.dual t ∧ k₁.1 = t ∧ j₁.2.2.1 = j.1 ∧
      k₁.2.2.1 = k.2.1
  · obtain ⟨hj, hk, hj₁, hk₁, hm, hn⟩ := h
    obtain ⟨x, s', a'', φ⟩ := j
    obtain ⟨s'', y, b'', φb⟩ := k
    obtain ⟨a, t', x', ψ⟩ := j₁
    obtain ⟨t'', b, y', ψb⟩ := k₁
    subst hk hk₁ hm hn
    change s' = T.dual s'' at hj
    change t' = T.dual t'' at hj₁
    subst hj hj₁
    rw [cornerMid_apply, cornerMid_apply, moveMid_mul_moveMid]
    simp only [rightFusion_apply
        (⟨x', φ, ψ⟩ : Σ x, T.V x (T.dual s'') a'' × T.V a (T.dual t'') x),
      leftFusion_apply (⟨y', φb, ψb⟩ : Σ x, T.V s'' x b'' × T.V t'' b x)]
    rw [sum_channel_smul _ _ _ _ _ _ (fun i m n => cornerMid T i.2.2.1 m n) _
      fun l => ⟨rfl, rfl⟩]
    simp only [ite_smul, zero_smul]
    symm
    refine Eq.trans (sum_pairs fun u μ g u' μ' g' =>
      (rightGauge T φ ψ μ g * leftGauge T φb ψb μ' g') •
        cornerMid T u ⟨a, T.dual u, a'', g⟩ ⟨u', b, b'', g'⟩) ?_
    simp only [cornerMid_apply]
  · have hr : ∀ i m n, (if IsChannel T s t i then
        rightFusion T j j₁ i m * leftFusion T k k₁ i n else 0) •
          cornerMid T i.2.2.1 m n = 0 := by
      intro i m n
      split_ifs with hi
      · by_contra hne
        obtain ⟨hG, hG'⟩ := mul_ne_zero_iff.1 (smul_ne_zero_iff.1 hne).1
        obtain ⟨f1, f2, f3, -⟩ := rightFusion_ne_zero hG
        obtain ⟨g1, g2, g3, -⟩ := leftFusion_ne_zero hG'
        exact h ⟨f1.trans (congrArg T.dual hi.1), g1.symm.trans hi.1,
          f2.trans (congrArg T.dual hi.2), g2.symm.trans hi.2, f3, g3⟩
      · exact zero_smul _ _
    simp only [hr, Finset.sum_const_zero]
    refine mul_eq_zero_of_meet fun x' y x hA hB => ?_
    obtain ⟨l1, l2, l3, -, l5, -⟩ := cornerMid_ne_zero hA
    obtain ⟨n1, n2, -, n4, -, n6, -⟩ := cornerMid_ne_zero hB
    exact h ⟨l1, l2, n1, n2, n4.symm.trans l3, n6.symm.trans l5⟩

/-- **Two strings on the corner between the second leg and the root.** -/
theorem cornerR_mul_cornerR (s t : M) (j k j₁ k₁ : State T) :
    cornerR T s j k * cornerR T t j₁ k₁ = ∑ i, ∑ m, ∑ n,
      (if IsChannel T s t i then rightFusion T j j₁ i m * star (rightFusion T k k₁ i n) else 0) •
        cornerR T i.2.2.1 m n := by
  by_cases h : j.2.1 = T.dual s ∧ k.2.1 = T.dual s ∧ j₁.2.1 = T.dual t ∧ k₁.2.1 = T.dual t ∧
      j₁.2.2.1 = j.1 ∧ k₁.2.2.1 = k.1
  · obtain ⟨hj, hk, hj₁, hk₁, hm, hn⟩ := h
    obtain ⟨x, s', b'', φ⟩ := j
    obtain ⟨y, s'', c'', φc⟩ := k
    obtain ⟨b, t', x', ψ⟩ := j₁
    obtain ⟨c, t'', y', ψc⟩ := k₁
    subst hj hk hj₁ hk₁ hm hn
    rw [cornerR_apply, cornerR_apply, moveR_mul_moveR]
    simp only [rightFusion_apply (⟨x', φ, ψ⟩ : Σ x, T.V x (T.dual s) b'' × T.V b (T.dual t) x),
      rightFusion_apply (⟨y', φc, ψc⟩ : Σ x, T.V x (T.dual s) c'' × T.V c (T.dual t) x),
      star_sum, apply_ite star, star_zero]
    rw [sum_channel_smul _ _ _ _ _ _ (fun i m n => cornerR T i.2.2.1 m n) _
      fun l => ⟨rfl, rfl⟩]
    simp only [ite_smul, zero_smul]
    symm
    refine Eq.trans (sum_pairs fun u μ g u' μ' g' =>
      (rightGauge T φ ψ μ g * star (rightGauge T φc ψc μ' g')) •
        cornerR T u ⟨b, T.dual u, b'', g⟩ ⟨c, T.dual u', c'', g'⟩) ?_
    simp only [cornerR_apply]
  · have hr : ∀ i m n, (if IsChannel T s t i then
        rightFusion T j j₁ i m * star (rightFusion T k k₁ i n) else 0) •
          cornerR T i.2.2.1 m n = 0 := by
      intro i m n
      split_ifs with hi
      · by_contra hne
        obtain ⟨hG, hG'⟩ := mul_ne_zero_iff.1 (smul_ne_zero_iff.1 hne).1
        obtain ⟨f1, f2, f3, -⟩ := rightFusion_ne_zero hG
        obtain ⟨g1, g2, g3, -⟩ := rightFusion_ne_zero (star_ne_zero.1 hG')
        exact h ⟨f1.trans (congrArg T.dual hi.1), g1.trans (congrArg T.dual hi.1),
          f2.trans (congrArg T.dual hi.2), g2.trans (congrArg T.dual hi.2), f3, g3⟩
      · exact zero_smul _ _
    simp only [hr, Finset.sum_const_zero]
    refine mul_eq_zero_of_meet fun x' y x hA hB => ?_
    obtain ⟨l1, l2, l3, -, l5, -⟩ := cornerR_ne_zero hA
    obtain ⟨n1, n2, -, n4, -, n6, -⟩ := cornerR_ne_zero hB
    exact h ⟨l1, l2, n1, n2, n4.symm.trans l3, n6.symm.trans l5⟩

end LatticeConjectures.LevinWenNet
