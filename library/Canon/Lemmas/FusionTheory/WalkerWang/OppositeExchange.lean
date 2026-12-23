import Canon.Lemmas.FusionTheory.WalkerWang.Bend

/-!
# Exchanging strings on loops that run against each other

Where two loops run against each other on an edge, the string on the second one is read backwards
as a string with the dual label. Bending turns the exchange for that string into an exchange for
the original one, and keeps it unitary.

## Main definitions

* `FusionTheory.bentExchange`: the exchange of a string with one read backwards, bent.
* `FusionTheory.exchangeWeight`: the junctions that can meet on an edge of two loops.

## Main results

* `FusionTheory.sum_bentExchange_mul`, `FusionTheory.exchange_of_opposite`
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FusionTheory

open CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {T : FusionTheory M} {B : T.Braiding} {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*} {L : Γ.PlaquetteSystem P}
  {A : T.BondGauge} {w : M → Bool → Bool → (Σ a b c, T.V a b c) → ℝ}

variable (T Γ b L A w) in
/-- The exchange on an edge of two loops that run against each other: `Y` for the string
`dual t` read backwards, between bendings of that string to `t`. -/
noncomputable def bentExchange (p q : P) (t : M)
    (Y : E → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ) (d : D)
    (y z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) : ℂ :=
  ∑ r, ∑ r', bendDart T Γ b L A w q (T.dual t) d y.1 r *
    bendDart T Γ b L A w q (T.dual t) (Γ.flip d) z.2 r' *
      exchangeDart Γ L p Y d (r, y.2) (z.1, r')

variable (T Γ b L) in
/-- One at the pairs of junctions of strings `t` on `q` and `s` on `p` that can meet on the edge
`e`, the one of `t` changing the label that the one of `s` leaves. -/
noncomputable def exchangeWeight (p q : P) (s t : M) (e : E)
    (y : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) : ℂ :=
  if y.1.1 = t ∧ y.2.1 = s ∧
      junctionOld (loopAlong Γ b L q e) y.1 = junctionNew (loopAlong Γ b L p e) y.2 then 1 else 0

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Across an edge the sense of the loops is opposite. -/
theorem entryAlong_of_flip {x x' : Γ.SidePoint L.mid L.corner} (h : x'.1 = Γ.flip x.1) :
    entryAlong Γ b L x' = !entryAlong Γ b L x := by
  unfold entryAlong
  rw [h, Γ.edge_flip_apply]
  by_cases ho : b.1 (Γ.edge x.1) = x.1
  · rw [decide_eq_true ho, decide_eq_false fun e => Γ.flip_ne _ (e.symm.trans ho)]
    rfl
  · rw [decide_eq_false ho, decide_eq_true (b.2.dir_edge_eq_flip ho)]
    rfl

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- An exchange at an entry of the first loop. -/
theorem exchangeDart_entry {p : P} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p)
    (hx0 : x.2.1 = false)
    (Y : E → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ)
    (y z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    exchangeDart Γ L p Y x.1 y z = Y (Γ.edge x.1) y z := by
  rw [exchangeDart, if_pos ⟨x, hx, hx0, rfl⟩]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- An exchange across from an entry of the first loop. -/
theorem exchangeDart_flip {p : P} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p)
    (hx0 : x.2.1 = false)
    (Y : E → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ)
    (y z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    exchangeDart Γ L p Y (Γ.flip x.1) y z = star (Y (Γ.edge x.1) y z) := by
  rw [exchangeDart, if_neg (not_entry_flip hx hx0), Γ.edge_flip_apply]

/-- The exchanges at the two ends of an edge contract to the pairs with the labels. -/
theorem sum_mul_star_of_isExchangeGauge {o : Bool} {s t : M}
    {Y : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ}
    (hY : IsExchangeGauge o s t Y) (y y' : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    ∑ z, Y y z * star (Y y' z) = if y = y' then
      (if y.1.1 = t ∧ y.2.1 = s ∧ junctionOld o y.1 = junctionNew o y.2 then 1 else 0) else 0 := by
  by_cases h : y.1.1 = t ∧ y.2.1 = s ∧ junctionOld o y.1 = junctionNew o y.2
  · rw [if_pos h]
    exact hY.orthonormal y.1 y.2 y'.1 y'.2 h.1 h.2.1 h.2.2
  · rw [if_neg h, ite_self]
    refine Finset.sum_eq_zero fun z _ => mul_eq_zero_of_left (by_contra fun hne => h ?_) _
    obtain ⟨h1, h2, h3, -⟩ := hY.labels (k := y.1) (j := y.2) (j' := z.1) (k' := z.2) hne
    exact ⟨h1, h2, h3⟩

section Gauge

variable (hA : IsBondGauge A w)
include hA

omit hA in
/-- The order of the sums in the contraction of two bent exchanges. -/
theorem sum_bent_mul_bent {J : Type*} [Fintype J] (f f' : J → ℂ) (g g' : J → J → ℂ)
    (W W' : J → J → J → ℂ) :
    ∑ j', ∑ k', (∑ r, ∑ r', f r * g k' r' * W r j' r') *
        (∑ ρ, ∑ ρ', f' ρ * g' k' ρ' * W' ρ j' ρ') =
      ∑ r, ∑ ρ, f r * f' ρ * ∑ j', ∑ r', ∑ ρ', W r j' r' * W' ρ j' ρ' *
        ∑ k', g k' r' * g' k' ρ' := by
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    ⟨fun x => (x.2.2.1, x.2.2.2.2.1, x.1, x.2.2.2.1, x.2.2.2.2.2, x.2.1),
      fun x => (x.2.2.1, x.2.2.2.2.2, x.1, x.2.2.2.1, x.2.1, x.2.2.2.2.1),
      fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => by dsimp only [Equiv.coe_fn_mk]; ring

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- The bent exchanges at the two ends of an edge contract to the pairs with the labels. -/
theorem sum_bentExchange_mul {p q : P} {s t : M}
    {Y : E → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ}
    {x x' : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p) (hx0 : x.2.1 = false)
    (hx' : x' ∈ L.loop q) (hx'0 : x'.2.1 = false) (hflip : x'.1 = Γ.flip x.1)
    (hY : IsExchangeGauge (entryAlong Γ b L x) s (T.dual t) (Y (Γ.edge x.1)))
    (y y' : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    ∑ z, bentExchange T Γ b L A w p q t Y x.1 y z *
        bentExchange T Γ b L A w p q t Y (Γ.flip x.1) y' z =
      if y = y' then exchangeWeight T Γ b L p q s t (Γ.edge x.1) y else 0 := by
  obtain ⟨k, j⟩ := y
  obtain ⟨K, J⟩ := y'
  let G := bendDart T Γ b L A w q (T.dual t)
  let Y₀ := Y (Γ.edge x.1)
  have hd : ∃ z ∈ L.loop q, z.2.1 = false ∧ (z.1 = x.1 ∨ z.1 = Γ.flip x.1) :=
    ⟨x', hx', hx'0, Or.inr hflip⟩
  have hd' : ∃ z ∈ L.loop q, z.2.1 = false ∧
      (z.1 = Γ.flip x.1 ∨ z.1 = Γ.flip (Γ.flip x.1)) :=
    ⟨x', hx', hx'0, Or.inl hflip⟩
  have hcond : ∀ r, G x.1 k r ≠ 0 → r.1 = T.dual t ∧ k.1 = t ∧
      (junctionOld (entryAlong Γ b L x) r = junctionOld (loopAlong Γ b L q (Γ.edge x.1)) k) := by
    intro r hr
    obtain ⟨h1, h2, -, h4⟩ := labels_of_bendDart_ne_zero hA hr
    refine ⟨h1, h2.trans (T.dual_dual t), ?_⟩
    rw [← h4, ← Γ.edge_flip_apply x.1, ← hflip, loopAlong_entry hx' hx'0,
      entryAlong_of_flip hflip, junctionNew_not]
  calc ∑ z, bentExchange T Γ b L A w p q t Y x.1 (k, j) z *
        bentExchange T Γ b L A w p q t Y (Γ.flip x.1) (K, J) z
      = ∑ r, ∑ ρ, G x.1 k r * G (Γ.flip x.1) K ρ * ∑ j', ∑ r', ∑ ρ',
          Y₀ (r, j) (j', r') * star (Y₀ (ρ, J) (j', ρ')) *
            ∑ k', G (Γ.flip x.1) k' r' * G x.1 k' ρ' := by
        simp only [bentExchange, exchangeDart_entry hx hx0, exchangeDart_flip hx hx0,
          Γ.flip_flip, G, Y₀]
        rw [Fintype.sum_prod_type]
        exact sum_bent_mul_bent _ _ _ _ (fun r j' r' => Y₀ (r, j) (j', r'))
          fun ρ j' ρ' => star (Y₀ (ρ, J) (j', ρ'))
    _ = ∑ r, ∑ ρ, G x.1 k r * G (Γ.flip x.1) K ρ *
          ∑ z, Y₀ (r, j) z * star (Y₀ (ρ, J) z) := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ρ _ => congrArg _ ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun r' _ => ?_
        by_cases h : Y₀ (r, j) (j', r') = 0
        · simp [h]
        have hr' := (hY.labels h).2.2.2.2.1
        rw [Finset.sum_eq_single r']
        · have h' := sum_mul_bendDart (b := b) hA hd' hr' hr'
          rw [Γ.flip_flip, if_pos rfl] at h'
          rw [h', mul_one]
        · intro ρ' _ hne
          by_cases hρ : Y₀ (ρ, J) (j', ρ') = 0
          · simp [hρ]
          · have h' := sum_mul_bendDart (b := b) hA hd' hr' (hY.labels hρ).2.2.2.2.1
            rw [Γ.flip_flip, if_neg (Ne.symm hne)] at h'
            rw [h', mul_zero]
        · simp
    _ = ∑ r, G x.1 k r * G (Γ.flip x.1) K r *
          (if j = J then exchangeWeight T Γ b L p q s t (Γ.edge x.1) (k, j) else 0) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single r]
        · rw [sum_mul_star_of_isExchangeGauge hY]
          by_cases hr : G x.1 k r = 0
          · simp [hr]
          obtain ⟨h1, h2, h3⟩ := hcond r hr
          simp only [Prod.mk.injEq, true_and, exchangeWeight, h1, h2, h3, loopAlong_entry hx hx0]
        · intro ρ _ hne
          rw [sum_mul_star_of_isExchangeGauge hY,
            if_neg fun e => hne (Prod.mk.inj e).1.symm, mul_zero]
        · simp
    _ = _ := by
        rw [← Finset.sum_mul]
        by_cases hk : k.1 = t
        · rw [sum_bendDart_mul (b := b) hA hd (hk.trans (T.dual_dual t).symm)]
          simp only [Prod.mk.injEq, ite_and, ite_mul, one_mul, zero_mul]
        · have h0 : exchangeWeight T Γ b L p q s t (Γ.edge x.1) (k, j) = 0 :=
            if_neg fun h => hk h.1
          simp [h0]

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- Bending on both sides of the exchange at one slot of the second loop. -/
theorem sum_bendDart_mul_exchangeSlot {q : P} {v : M} {S : Finset E}
    {X Y : D → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ} {d : D}
    (hd : ∃ x ∈ L.loop q, x.2.1 = false ∧ (x.1 = d ∨ x.1 = Γ.flip d))
    {k₁ k : Σ a b c, T.V a b c} (hk : k₁.1 = T.dual v) (i i' : Option (Σ a b c, T.V a b c))
    (hX : i ≠ none → ∀ j j', X d (k₁, j) (j', k) = ∑ r, ∑ r',
      bendDart T Γ b L A w q v d k₁ r * bendDart T Γ b L A w q v (Γ.flip d) k r' *
        Y d (r, j) (j', r')) :
    ∑ r, ∑ r', bendDart T Γ b L A w q v d k₁ r * bendDart T Γ b L A w q v (Γ.flip d) k r' *
        exchangeSlot Γ S Y d (some r, i) (i', some r') =
      exchangeSlot Γ S X d (some k₁, i) (i', some k) := by
  rcases i with _ | j
  · have h := sum_bendDart_mul (b := b) hA hd (l' := k) hk
    rcases i' with _ | j'
    · simpa [exchangeSlot, eq_comm] using h
    · simp [exchangeSlot]
  · rcases i' with _ | j'
    · simp [exchangeSlot]
    · by_cases he : Γ.edge d ∈ S
      · simp [exchangeSlot, he, hX (Option.some_ne_none j)]
      · simp [exchangeSlot, he]

omit hA [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] in
/-- Where the first string is absent, an exchange does not depend on the exchanges of the
edges. -/
theorem exchangeSlot_none_left (S : Finset E)
    (X Y : D → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ) (d : D)
    (i : Option (Σ a b c, T.V a b c))
    (z : Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)) :
    exchangeSlot Γ S X d (none, i) z = exchangeSlot Γ S Y d (none, i) z := by
  rcases i with _ | j <;> rfl

variable (hΓ : Γ.IsTrivalent) (hf : FusesAtVisits B Γ b L A) (hu : IsUnitaryAtVisits B Γ b L)
  (hv : IsTrivialForVacuum B Γ b L)
include hΓ hf hu hv

omit [Fintype V] [Fintype E] in
/-- **At a vertex where two loops run against each other, the exchange with the string read
backwards gives the exchange of the strings.** -/
theorem exchange_of_opposite {q : P} {s t : M} {S : Finset E}
    {X Y : D → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ}
    {x x' : Γ.SidePoint L.mid L.corner} (hx' : x' ∈ L.loop q) (hx'0 : x'.2.1 = false)
    (hvx : Γ.vert x'.1 = Γ.vert x.1)
    (hY : ∀ y'' y j' j r' r : Σ a b c, T.V a b c,
      ∑ y', T.visitMatrix B Γ b L s x (y'', j') (y', j) *
          star (T.visitMatrix B Γ b L (T.dual t) x' (y, r') (y', r)) =
        ∑ r₁', ∑ r₁, ∑ j₁', ∑ j₁,
          (∑ y', star (T.visitMatrix B Γ b L (T.dual t) x' (y', r₁') (y'', r₁)) *
            T.visitMatrix B Γ b L s x (y', j₁') (y, j₁)) *
          exchangeFactor T L S Y x x' j₁' j₁ r₁' r₁ j' j r' r)
    (hX : ∀ d, (d = x'.1 ∨ d = (L.exitPoint x').1) → (d = x.1 ∨ d = (L.exitPoint x).1) →
      ∀ k₁ j j' k, X d (k₁, j) (j', k) = ∑ r, ∑ r',
        bendDart T Γ b L A w q (T.dual t) d k₁ r *
          bendDart T Γ b L A w q (T.dual t) (Γ.flip d) k r' * Y d (r, j) (j', r'))
    (y'' y j' j k' k : Σ a b c, T.V a b c) :
    ∑ y', T.visitMatrix B Γ b L s x (y'', j') (y', j) *
        T.visitMatrix B Γ b L t x' (y', k') (y, k) =
      ∑ k₁', ∑ k₁, ∑ j₁', ∑ j₁,
        (∑ y', T.visitMatrix B Γ b L t x' (y'', k₁') (y', k₁) *
          T.visitMatrix B Γ b L s x (y', j₁') (y, j₁)) *
        exchangeFactor T L S X x x' j₁' j₁ k₁' k₁ j' j k' k := by
  let G := bendDart T Γ b L A w q (T.dual t)
  let a := x'.1
  let z := (L.exitPoint x').1
  let Ks := T.visitMatrix B Γ b L s x
  let Kt := T.visitMatrix B Γ b L t x'
  let Ku := T.visitMatrix B Γ b L (T.dual t) x'
  have R1 : ∀ y' y r' r : Σ a b c, T.V a b c, star (Ku (y, r') (y', r)) =
      ∑ l', ∑ l, G z l' r' * G a l r * Kt (y', l') (y, l) := by
    intro y' y r' r
    have h := star_visitMatrix_eq_bend hA hΓ hf hu hv hx' hx'0 (T.dual t) y' y r' r
    rwa [T.dual_dual] at h
  have R2 : ∀ y' y l' l : Σ a b c, T.V a b c, Kt (y', l') (y, l) =
      ∑ r', ∑ r, G (Γ.flip z) l' r' * G (Γ.flip a) l r * star (Ku (y, r') (y', r)) := by
    intro y' y l' l
    have h := visitMatrix_dual_eq_bend hA hΓ hf hu hv hx' hx'0 (T.dual t) y' y l' l
    rwa [T.dual_dual] at h
  let Q : (Σ a b c, T.V a b c) → (Σ a b c, T.V a b c) → (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) → ℂ :=
    fun k₁' k₁ j₁' j₁ => ∑ y', Kt (y'', k₁') (y', k₁) * Ks (y', j₁') (y, j₁)
  calc ∑ y', Ks (y'', j') (y', j) * Kt (y', k') (y, k)
      = ∑ r', ∑ r, G (Γ.flip z) k' r' * G (Γ.flip a) k r *
          ∑ y', Ks (y'', j') (y', j) * star (Ku (y, r') (y', r)) := by
        simp only [R2, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r' _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun y' _ => by ring
    _ = ∑ r', ∑ r, G (Γ.flip z) k' r' * G (Γ.flip a) k r *
          ∑ r₁', ∑ r₁, ∑ j₁', ∑ j₁, (∑ k₁', ∑ k₁, G z k₁' r₁' * G a k₁ r₁ * Q k₁' k₁ j₁' j₁) *
            exchangeFactor T L S Y x x' j₁' j₁ r₁' r₁ j' j r' r := by
        refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun r _ => ?_
        rw [hY]
        refine congrArg _ (Finset.sum_congr rfl fun r₁' _ => Finset.sum_congr rfl fun r₁ _ =>
          Finset.sum_congr rfl fun j₁' _ => Finset.sum_congr rfl fun j₁ _ =>
            congrArg (· * _) ?_)
        refine (Finset.sum_congr rfl fun y' _ => congrArg (· * _) (R1 y'' y' r₁' r₁)).trans ?_
        simp only [Q, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₁' _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun y' _ => mul_assoc _ _ _
    _ = ∑ k₁', ∑ k₁, ∑ j₁', ∑ j₁, Q k₁' k₁ j₁' j₁ *
          ∑ r₁', ∑ r', ∑ r₁, ∑ r, G z k₁' r₁' * G (Γ.flip z) k' r' *
            (G a k₁ r₁ * G (Γ.flip a) k r) *
            exchangeFactor T L S Y x x' j₁' j₁ r₁' r₁ j' j r' r := by
        simp only [Finset.sum_mul]
        simp only [Finset.mul_sum]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv
          ⟨fun x => (x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.1, x.1,
              x.2.2.2.1, x.2.1),
            fun x => (x.2.2.2.2.2.1, x.2.2.2.2.2.2.2, x.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.1,
              x.2.2.2.1, x.1, x.2.1),
            fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => by dsimp only [Equiv.coe_fn_mk]; ring
    _ = _ := by
        refine Finset.sum_congr rfl fun k₁' _ => Finset.sum_congr rfl fun k₁ _ =>
          Finset.sum_congr rfl fun j₁' _ => Finset.sum_congr rfl fun j₁ _ => ?_
        by_cases hQ : Q k₁' k₁ j₁' j₁ = 0
        · exact (mul_eq_zero_of_left hQ _).trans (mul_eq_zero_of_left hQ _).symm
        refine congrArg _ ?_
        obtain ⟨y', -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hQ
        obtain ⟨⟨hk₁, -⟩, hk₁', -⟩ :=
          labels_of_visitMatrix_ne_zero hΓ hx' hx'0 (left_ne_zero_of_mul hne)
        obtain ⟨o, hov, hoa, hoz, ho⟩ := exists_third_dart hΓ hx' hx'0
        have hza : z ≠ a := (L.dart_ne_exitPoint_dart hx' hx' hx'0 hx'0).symm
        -- the exchange factor at the three darts of the second visit
        have hfac : ∀ (Z : D → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
            (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ) m₁' m₁ m' m,
            exchangeFactor T L S Z x x' j₁' j₁ m₁' m₁ j' j m' m =
              exchangeSlot Γ S Z a (some m₁, T.visitBond Γ L x j₁' j₁ a)
                  (T.visitBond Γ L x j' j a, some m) *
                exchangeSlot Γ S Z z (some m₁', T.visitBond Γ L x j₁' j₁ z)
                  (T.visitBond Γ L x j' j z, some m') *
                exchangeSlot Γ S Z o (none, T.visitBond Γ L x j₁' j₁ o)
                  (T.visitBond Γ L x j' j o, none) := by
          intro Z m₁' m₁ m' m
          rw [exchangeFactor, prod_darts_eq_mul_three (a := ⟨x'.1, hvx⟩)
            (z := ⟨_, (L.vert_exitPoint hx'0).trans hvx⟩) (w := ⟨o, hov.trans hvx⟩)
            (fun ⟨d, hd⟩ => by simpa using ho d (hd.trans hvx.symm))
            (fun e => hza (congrArg Subtype.val e).symm)
            (fun e => hoa (congrArg Subtype.val e).symm)
            (fun e => hoz (congrArg Subtype.val e).symm)]
          simp [visitBond, hza, hoa, hoz, a, z]
        have hat : ∀ d, (d = a ∨ d = z) → ∀ (m₁ m : Σ a b c, T.V a b c), m₁.1 = t →
            ∑ r₁, ∑ r, G d m₁ r₁ * G (Γ.flip d) m r *
              exchangeSlot Γ S Y d (some r₁, T.visitBond Γ L x j₁' j₁ d)
                (T.visitBond Γ L x j' j d, some r) =
            exchangeSlot Γ S X d (some m₁, T.visitBond Γ L x j₁' j₁ d)
              (T.visitBond Γ L x j' j d, some m) := by
          intro d hd m₁ m hm
          refine sum_bendDart_mul_exchangeSlot hA ?_ (hm.trans (T.dual_dual t).symm) _ _
            fun hi j j' => hX d hd ?_ _ _ _ _
          · rcases hd with rfl | rfl
            · exact ⟨x', hx', hx'0, Or.inl rfl⟩
            · exact ⟨_, L.nextEntry_mem_loop hx', (L.visitLength_spec hx'0).2,
                Or.inr (L.nextEntry_dart hx'0)⟩
          · unfold visitBond at hi
            by_contra hne
            rw [not_or] at hne
            exact hi (by rw [if_neg hne.1, if_neg hne.2])
        rw [hfac, ← hat a (Or.inl rfl) k₁ k hk₁, ← hat z (Or.inr rfl) k₁' k' hk₁',
          exchangeSlot_none_left S X Y]
        simp only [hfac]
        rw [mul_comm (∑ r₁, ∑ r, G a k₁ r₁ * _ * _)]
        simp only [Finset.sum_mul]
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r₁' _ => Finset.sum_congr rfl fun r' _ =>
          Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r _ => by ring

end Gauge

end FusionTheory
