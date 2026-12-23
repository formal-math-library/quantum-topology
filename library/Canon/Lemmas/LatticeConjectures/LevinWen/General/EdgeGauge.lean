import Canon.Lemmas.LatticeConjectures.LevinWen.General.Corners
import Canon.Lemmas.LatticeConjectures.LevinWen.Corner.Fusion

/-!
# The change of variables on one edge

Two bonds at one edge, `q` laid first and `p` after it, become one bond: the string of `p` on the
left is exchanged with the string of `q` on the right by an F-move, and then the two strings on
each side fuse. The three matrices involved are extended by zero to all junctions.

## Main definitions

* `LatticeConjectures.LevinWenNet.edgeExchange`: the exchange of a left and a right junction.
* `LatticeConjectures.LevinWenNet.leftFusion`, `rightFusion`: the fusion on either side.
* `LatticeConjectures.LevinWenNet.bondGauge`: the change of variables.
-/

-- the sums over junctions need a larger search for instances
set_option synthInstance.maxSize 1024

namespace LatticeConjectures.LevinWenNet

open FusionTheory LevinWen

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- The labels and junctions of an exchange: the pair with the right junction first and the pair
with the left junction first. -/
abbrev ExchangeData : Type u :=
  Σ s t a a'' : M, (Σ x, T.V s x a'' × T.V a t x) × (Σ x, T.V s a x × T.V x t a'')

/-- The four junctions of an exchange. -/
def exchangePlace (k : ExchangeData T) : (State T × State T) × (State T × State T) :=
  let ⟨s, t, a, a'', r, l⟩ := k
  ((⟨s, r.1, a'', r.2.1⟩, ⟨a, t, r.1, r.2.2⟩), (⟨s, a, l.1, l.2.1⟩, ⟨l.1, t, a'', l.2.2⟩))

/-- The F-symbol of an exchange. -/
def exchangeCoeff (k : ExchangeData T) : ℂ :=
  let ⟨s, t, a, a'', r, l⟩ := k
  T.F s a t a'' l r

/-- The exchange of the junction `p` on the left, outside, and `q` on the right into `kl` on the
left and `kr` on the right, outside: an F-symbol, and zero where the labels do not fit. -/
noncomputable def edgeExchange (p q kl kr : State T) : ℂ :=
  ∑ k : ExchangeData T, if exchangePlace T k = ((p, q), (kl, kr)) then exchangeCoeff T k else 0

/-- The labels and junctions of a fusion on the left: two junctions, and a channel with one. -/
abbrev LeftData : Type u :=
  Σ s t a a'' : M, (Σ x, T.V s x a'' × T.V t a x) × (Σ u, T.V s t u × T.V u a a'')

/-- The two junctions, the channel and the junction of a fusion on the left. -/
def leftPlace (k : LeftData T) : (State T × State T) × (State T × State T) :=
  let ⟨s, t, a, a'', j, i⟩ := k
  ((⟨s, j.1, a'', j.2.1⟩, ⟨t, a, j.1, j.2.2⟩), (⟨s, t, i.1, i.2.1⟩, ⟨i.1, a, a'', i.2.2⟩))

/-- The coefficient of a fusion on the left. -/
def leftCoeff (k : LeftData T) : ℂ :=
  let ⟨_, _, _, _, j, i⟩ := k
  leftGauge T j.2.1 j.2.2 i.2.1 i.2.2

/-- The junctions `p` and `q` on the left of an edge, `q` inside, against the channel `i` and the
junction `m`: `leftGauge`, and zero where the labels do not fit. -/
noncomputable def leftFusion (p q i m : State T) : ℂ :=
  ∑ k : LeftData T, if leftPlace T k = ((p, q), (i, m)) then leftCoeff T k else 0

/-- The labels and junctions of a fusion on the right: two junctions, and a channel with one. -/
abbrev RightData : Type u :=
  Σ s t a a'' : M, (Σ x, T.V x (T.dual s) a'' × T.V a (T.dual t) x) ×
    (Σ u, T.V s t u × T.V a (T.dual u) a'')

/-- The two junctions, the channel and the junction of a fusion on the right. -/
def rightPlace (k : RightData T) : (State T × State T) × (State T × State T) :=
  let ⟨s, t, a, a'', j, i⟩ := k
  ((⟨j.1, T.dual s, a'', j.2.1⟩, ⟨a, T.dual t, j.1, j.2.2⟩),
    (⟨s, t, i.1, i.2.1⟩, ⟨a, T.dual i.1, a'', i.2.2⟩))

/-- The coefficient of a fusion on the right. -/
noncomputable def rightCoeff (k : RightData T) : ℂ :=
  let ⟨_, _, _, _, j, i⟩ := k
  rightGauge T j.2.1 j.2.2 i.2.1 i.2.2

/-- The junctions `p` and `q` on the right of an edge, `q` inside, against the channel `i` and
the junction `m`: `rightGauge`, and zero where the labels do not fit. -/
noncomputable def rightFusion (p q i m : State T) : ℂ :=
  ∑ k : RightData T, if rightPlace T k = ((p, q), (i, m)) then rightCoeff T k else 0

/-- The change of variables from the bonds `p` and `q`, the latter laid first, to the channels
`iL`, `iR` and the bond `m`: the exchange of `p.1` and `q.2`, then the fusions on both sides. -/
noncomputable def bondGauge (p q : Bond T) (iL iR : State T) (m : Bond T) : ℂ :=
  ∑ kl : State T, ∑ kr : State T,
    edgeExchange T p.1 q.2 kl kr * leftFusion T kl q.1 iL m.1 * rightFusion T p.2 kr iR m.2

variable {T}

/-- An exchange is determined by its junctions. -/
theorem exchangePlace_injective : Function.Injective (exchangePlace T) := by
  rintro ⟨s, t, a, a'', ⟨x, r1, r2⟩, ⟨y, l1, l2⟩⟩ ⟨s', t', b, b'', ⟨x', r1', r2'⟩, ⟨y', l1', l2'⟩⟩ h
  simp only [exchangePlace, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  cases h1
  cases h2
  cases h3
  cases h4
  rfl

/-- A fusion on the left is determined by its junctions. -/
theorem leftPlace_injective : Function.Injective (leftPlace T) := by
  rintro ⟨s, t, a, a'', ⟨x, j1, j2⟩, ⟨u, i1, i2⟩⟩ ⟨s', t', b, b'', ⟨x', j1', j2'⟩, ⟨u', i1', i2'⟩⟩ h
  simp only [leftPlace, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  cases h1
  cases h2
  cases h3
  cases h4
  rfl

/-- A fusion on the right is determined by its junctions. -/
theorem rightPlace_injective : Function.Injective (rightPlace T) := by
  rintro ⟨s, t, a, a'', ⟨x, j1, j2⟩, ⟨u, i1, i2⟩⟩ ⟨s', t', b, b'', ⟨x', j1', j2'⟩, ⟨u', i1', i2'⟩⟩ h
  simp only [rightPlace, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have hd : ∀ {v w : M}, T.dual v = T.dual w → v = w := fun h =>
    (T.dual_dual _).symm.trans ((congrArg T.dual h).trans (T.dual_dual _))
  obtain rfl : x = x' := congrArg Sigma.fst h1
  obtain rfl : s = s' := hd (congrArg (fun z : State T => z.2.1) h1)
  obtain rfl : t = t' := hd (congrArg (fun z : State T => z.2.1) h2)
  obtain rfl : u = u' := congrArg (fun z : State T => z.2.2.1) h3
  cases h1
  cases h2
  cases h3
  cases h4
  rfl

/-- An exchange of junctions that fit is the F-symbol, read at the F-move of its labels. -/
theorem edgeExchange_apply {s t a a'' : M} (r : Σ x, T.V s x a'' × T.V a t x) (kl kr : State T) :
    edgeExchange T ⟨s, r.1, a'', r.2.1⟩ ⟨a, t, r.1, r.2.2⟩ kl kr =
      ∑ l : Σ x, T.V s a x × T.V x t a'',
        if kl = ⟨s, a, l.1, l.2.1⟩ ∧ kr = ⟨l.1, t, a'', l.2.2⟩ then T.F s a t a'' l r else 0 := by
  symm
  refine Finset.sum_of_injOn (fun l => (⟨s, t, a, a'', r, l⟩ : ExchangeData T)) ?_ (by simp) ?_ ?_
  · intro l _ l' _ h
    simpa using h
  · rintro ⟨s', t', b, b'', r', l⟩ _ h
    refine if_neg fun he => h ?_
    obtain ⟨x, r1, r2⟩ := r
    obtain ⟨x', r1', r2'⟩ := r'
    simp only [exchangePlace, Prod.mk.injEq] at he
    obtain ⟨⟨h1, h2⟩, -⟩ := he
    cases h1
    cases h2
    exact ⟨l, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩
  · intro l _
    simp [exchangePlace, exchangeCoeff, eq_comm]

/-- Junctions on the left that fit fuse by `leftGauge`. -/
theorem leftFusion_apply {s t a a'' : M} (j : Σ x, T.V s x a'' × T.V t a x) (i m : State T) :
    leftFusion T ⟨s, j.1, a'', j.2.1⟩ ⟨t, a, j.1, j.2.2⟩ i m =
      ∑ l : Σ u, T.V s t u × T.V u a a'',
        if i = ⟨s, t, l.1, l.2.1⟩ ∧ m = ⟨l.1, a, a'', l.2.2⟩ then
          leftGauge T j.2.1 j.2.2 l.2.1 l.2.2 else 0 := by
  symm
  refine Finset.sum_of_injOn (fun l => (⟨s, t, a, a'', j, l⟩ : LeftData T)) ?_ (by simp) ?_ ?_
  · intro l _ l' _ h
    simpa using h
  · rintro ⟨s', t', b, b'', j', l⟩ _ h
    refine if_neg fun he => h ?_
    obtain ⟨x, j1, j2⟩ := j
    obtain ⟨x', j1', j2'⟩ := j'
    simp only [leftPlace, Prod.mk.injEq] at he
    obtain ⟨⟨h1, h2⟩, -⟩ := he
    cases h1
    cases h2
    exact ⟨l, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩
  · intro l _
    simp [leftPlace, leftCoeff, eq_comm]

/-- Junctions on the right that fit fuse by `rightGauge`. -/
theorem rightFusion_apply {s t a a'' : M} (j : Σ x, T.V x (T.dual s) a'' × T.V a (T.dual t) x)
    (i m : State T) :
    rightFusion T ⟨j.1, T.dual s, a'', j.2.1⟩ ⟨a, T.dual t, j.1, j.2.2⟩ i m =
      ∑ l : Σ u, T.V s t u × T.V a (T.dual u) a'',
        if i = ⟨s, t, l.1, l.2.1⟩ ∧ m = ⟨a, T.dual l.1, a'', l.2.2⟩ then
          rightGauge T j.2.1 j.2.2 l.2.1 l.2.2 else 0 := by
  symm
  refine Finset.sum_of_injOn (fun l => (⟨s, t, a, a'', j, l⟩ : RightData T)) ?_ (by simp) ?_ ?_
  · intro l _ l' _ h
    simpa using h
  · rintro ⟨s', t', b, b'', j', l⟩ _ h
    refine if_neg fun he => h ?_
    obtain ⟨x, j1, j2⟩ := j
    obtain ⟨x', j1', j2'⟩ := j'
    simp only [rightPlace, Prod.mk.injEq] at he
    obtain ⟨⟨h1, h2⟩, -⟩ := he
    have hd : ∀ {v w : M}, T.dual v = T.dual w → v = w := fun h =>
      (T.dual_dual _).symm.trans ((congrArg T.dual h).trans (T.dual_dual _))
    obtain rfl : x' = x := congrArg Sigma.fst h1
    obtain rfl : s' = s := hd (congrArg (fun z : State T => z.2.1) h1)
    obtain rfl : t' = t := hd (congrArg (fun z : State T => z.2.1) h2)
    cases h1
    cases h2
    exact ⟨l, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩
  · intro l _
    simp [rightPlace, rightCoeff, eq_comm]

/-- The labels that a non-zero exchange forces. -/
theorem edgeExchange_ne_zero {p q kl kr : State T} (h : edgeExchange T p q kl kr ≠ 0) :
    kl.1 = p.1 ∧ kr.2.1 = q.2.1 ∧ q.2.2.1 = p.2.1 ∧ kl.2.1 = q.1 ∧ kr.2.2.1 = p.2.2.1 ∧
      kl.2.2.1 = kr.1 := by
  obtain ⟨⟨s, t, a, a'', r, l⟩, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hk, -⟩ := ite_ne_right_iff.1 hk
  simp only [exchangePlace, Prod.mk.injEq] at hk
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hk
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The labels that a non-zero fusion on the left forces. -/
theorem leftFusion_ne_zero {p q i m : State T} (h : leftFusion T p q i m ≠ 0) :
    i.1 = p.1 ∧ i.2.1 = q.1 ∧ q.2.2.1 = p.2.1 ∧ m.1 = i.2.2.1 ∧ m.2.1 = q.2.1 ∧
      m.2.2.1 = p.2.2.1 := by
  obtain ⟨⟨s, t, a, a'', j, l⟩, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hk, -⟩ := ite_ne_right_iff.1 hk
  simp only [leftPlace, Prod.mk.injEq] at hk
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hk
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The labels that a non-zero fusion on the right forces. -/
theorem rightFusion_ne_zero {p q i m : State T} (h : rightFusion T p q i m ≠ 0) :
    p.2.1 = T.dual i.1 ∧ q.2.1 = T.dual i.2.1 ∧ q.2.2.1 = p.1 ∧ m.2.1 = T.dual i.2.2.1 ∧
      m.1 = q.1 ∧ m.2.2.1 = p.2.2.1 := by
  obtain ⟨⟨s, t, a, a'', j, l⟩, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hk, -⟩ := ite_ne_right_iff.1 hk
  simp only [rightPlace, Prod.mk.injEq] at hk
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hk
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end LatticeConjectures.LevinWenNet
