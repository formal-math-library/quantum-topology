import Canon.Lemmas.FusionTheory.WalkerWang.VisitSlots

/-!
# Two strings on two loops

Two loops may share edges and vertices. If at every vertex that both pass the two orders of the
strings differ by an exchange of the junctions on the shared edges, and the exchanges at the two
ends of a shared edge are inverse to each other, then the two string operators commute.

## Main definitions

* `FusionTheory.exchangeSlot`: the exchange at one slot.

## Main results

* `FusionTheory.commute_walkerWangLoopOp_of_exchange`
-/

-- the sums over local configurations need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FusionTheory

open CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {T : FusionTheory M} {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*} {L : Γ.PlaquetteSystem P}

variable (Γ) in
/-- The exchange at a slot, from the order with the first string outside to the order with the
second outside: `X` on the edges `S` of both loops, the identity where one string alone is. -/
def exchangeSlot (S : Finset E)
    (X : D → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ) (d : D) :
    Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c) →
      Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c) → ℂ
  | (none, none), x => if x = (none, none) then 1 else 0
  | (some k, none), x => if x = (none, some k) then 1 else 0
  | (none, some j), x => if x = (some j, none) then 1 else 0
  | (some k, some j), (some j', some k') => if Γ.edge d ∈ S then X d (k, j) (j', k') else 0
  | (some _, some _), _ => 0

omit [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] in
/-- An exchange keeps the pattern of the strings. -/
theorem isSome_of_exchangeSlot_ne_zero {S : Finset E}
    {X : D → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ} {d : D}
    {y x : Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)}
    (h : exchangeSlot Γ S X d y x ≠ 0) :
    x.1.isSome = y.2.isSome ∧ x.2.isSome = y.1.isSome := by
  rcases y with ⟨_ | k, _ | j⟩ <;> simp only [exchangeSlot] at h
  case some.some =>
    rcases x with ⟨_ | j', _ | k'⟩
    case some.some => exact ⟨rfl, rfl⟩
    all_goals exact absurd rfl h
  all_goals
    split_ifs at h with hx
    · subst hx
      exact ⟨rfl, rfl⟩
    · exact absurd rfl h

omit [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] in
/-- The diagonal of the contraction of two exchanges. -/
theorem sum_exchangeSlot_mul {S : Finset E}
    {X : D → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ}
    {w : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ} {e : E} {d d' : D}
    (hd : Γ.edge d = e) (hd' : Γ.edge d' = e)
    (hX : e ∈ S → ∀ y y', ∑ x, X d y x * X d' y' x = if y = y' then w y else 0)
    (y y' : Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)) :
    ∑ x, exchangeSlot Γ S X d y x * exchangeSlot Γ S X d' y' x =
      if y = y' then
        match y with
        | (some k, some j) => if e ∈ S then w (k, j) else 0
        | _ => 1
      else 0 := by
  rcases y with ⟨_ | k, _ | j⟩
  case some.some =>
    rcases y' with ⟨_ | k', _ | j'⟩
    case some.some =>
      simp only [Fintype.sum_prod_type, Fintype.sum_option, exchangeSlot, hd, hd', mul_zero,
        zero_add, Finset.sum_const_zero, Prod.mk.injEq, Option.some.injEq]
      by_cases he : e ∈ S
      · simp only [if_pos he]
        have h := hX he (k, j) (k', j')
        simp only [Fintype.sum_prod_type, Prod.mk.injEq] at h
        exact h
      · simp [if_neg he]
    all_goals
      rw [if_neg (by simp)]
      refine Finset.sum_eq_zero fun x _ => by_contra fun hne => ?_
      have h1 := isSome_of_exchangeSlot_ne_zero (left_ne_zero_of_mul hne)
      have h2 := isSome_of_exchangeSlot_ne_zero (right_ne_zero_of_mul hne)
      simp [h1.1, h1.2] at h2
  all_goals
    simp only [exchangeSlot, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    rcases y' with ⟨_ | k', _ | j'⟩ <;> simp [eq_comm]

omit [Fintype V] [Fintype E] in
/-- Exchanging where the second string alone is. -/
theorem sum_mul_prod_exchangeSlot_right (S : Finset E)
    (X : D → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ) {v : V}
    (τ : ({d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)) → ℂ)
    (Z : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)) :
    ∑ Y : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c),
      (if ∀ d, (Y d).1 = none then τ fun d => (Y d).2 else 0) *
        ∏ d, exchangeSlot Γ S X d.1 (Y d) (Z d) =
      if ∀ d, (Z d).2 = none then τ fun d => (Z d).1 else 0 := by
  have hone : ∀ d y z, exchangeSlot Γ S X d (none, y) z = if z = (y, none) then 1 else 0 := by
    intro d y z
    cases y <;> rfl
  rw [Finset.sum_eq_single fun d => (none, (Z d).1)]
  · rw [if_pos fun _ => rfl]
    simp only [hone, Prod.ext_iff, true_and, Finset.prod_boole, Finset.mem_univ, forall_const]
    split_ifs <;> simp
  · intro Y _ hY
    by_cases hn : ∀ d, (Y d).1 = none
    · obtain ⟨d, hd⟩ := Function.ne_iff.1 hY
      rw [Finset.prod_eq_zero (Finset.mem_univ d), mul_zero]
      rw [← Prod.mk.eta (p := Y d), hn d, hone, if_neg]
      exact fun h => hd (Prod.ext (hn d) (congrArg Prod.fst h).symm)
    · rw [if_neg hn, zero_mul]
  · simp

omit [Fintype V] [Fintype E] in
/-- Exchanging where the first string alone is. -/
theorem sum_mul_prod_exchangeSlot_left (S : Finset E)
    (X : D → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ) {v : V}
    (τ : ({d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)) → ℂ)
    (Z : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)) :
    ∑ Y : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c),
      (if ∀ d, (Y d).2 = none then τ fun d => (Y d).1 else 0) *
        ∏ d, exchangeSlot Γ S X d.1 (Y d) (Z d) =
      if ∀ d, (Z d).1 = none then τ fun d => (Z d).2 else 0 := by
  have hone : ∀ d y z, exchangeSlot Γ S X d (y, none) z = if z = (none, y) then 1 else 0 := by
    intro d y z
    cases y <;> rfl
  rw [Finset.sum_eq_single fun d => ((Z d).2, none)]
  · rw [if_pos fun _ => rfl]
    simp only [hone, Prod.ext_iff, and_true, Finset.prod_boole, Finset.mem_univ, forall_const]
    split_ifs <;> simp
  · intro Y _ hY
    by_cases hn : ∀ d, (Y d).2 = none
    · obtain ⟨d, hd⟩ := Function.ne_iff.1 hY
      rw [Finset.prod_eq_zero (Finset.mem_univ d), mul_zero]
      rw [← Prod.mk.eta (p := Y d), hn d, hone, if_neg]
      exact fun h => hd (Prod.ext (congrArg Prod.snd h).symm (hn d))
    · rw [if_neg hn, zero_mul]
  · simp

variable (hΓ : Γ.IsTrivalent)
include hΓ

omit hΓ [DecidableEq E] [Fintype E] [Fintype V] in
/-- Where the second loop does not pass, a product with its string is the tensor of the first. -/
theorem mulTensor_loopTensor_of_not_mem_right {B : T.Braiding} {p q : P} {s t : M} {v : V}
    (hv : v ∉ plaquetteVertices Γ L q) (ℓ' ℓ : T.LocalConfig Γ v)
    (g : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)) :
    mulTensor Γ (T.loopTensor B Γ b L p s) (T.loopTensor B Γ b L q t) v ℓ' ℓ g =
      if ∀ d, (g d).2 = none then T.loopTensor B Γ b L p s v ℓ' ℓ fun d => (g d).1 else 0 := by
  rw [mulTensor, Finset.sum_eq_single ℓ]
  · by_cases h : ∀ d, (g d).2 = none
    · rw [if_pos h, show T.loopTensor B Γ b L q t v ℓ ℓ (fun d => (g d).2) = 1 by
        rw [loopTensor, if_neg hv, if_pos ⟨rfl, h⟩], mul_one]
    · rw [if_neg h, show T.loopTensor B Γ b L q t v ℓ ℓ (fun d => (g d).2) = 0 by
        rw [loopTensor, if_neg hv, if_neg fun h' => h h'.2], mul_zero]
  · intro ℓ'' _ hne
    rw [show T.loopTensor B Γ b L q t v ℓ'' ℓ (fun d => (g d).2) = 0 by
      rw [loopTensor, if_neg hv, if_neg fun h' => hne h'.1], mul_zero]
  · simp

omit hΓ [DecidableEq E] [Fintype E] [Fintype V] in
/-- Where the first loop does not pass, a product with its string is the tensor of the second. -/
theorem mulTensor_loopTensor_of_not_mem_left {B : T.Braiding} {p q : P} {s t : M} {v : V}
    (hv : v ∉ plaquetteVertices Γ L p) (ℓ' ℓ : T.LocalConfig Γ v)
    (g : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)) :
    mulTensor Γ (T.loopTensor B Γ b L p s) (T.loopTensor B Γ b L q t) v ℓ' ℓ g =
      if ∀ d, (g d).1 = none then T.loopTensor B Γ b L q t v ℓ' ℓ fun d => (g d).2 else 0 := by
  rw [mulTensor, Finset.sum_eq_single ℓ']
  · by_cases h : ∀ d, (g d).1 = none
    · rw [if_pos h, show T.loopTensor B Γ b L p s v ℓ' ℓ' (fun d => (g d).1) = 1 by
        rw [loopTensor, if_neg hv, if_pos ⟨rfl, h⟩], one_mul]
    · rw [if_neg h, show T.loopTensor B Γ b L p s v ℓ' ℓ' (fun d => (g d).1) = 0 by
        rw [loopTensor, if_neg hv, if_neg fun h' => h h'.2], zero_mul]
  · intro ℓ'' _ hne
    rw [show T.loopTensor B Γ b L p s v ℓ' ℓ'' (fun d => (g d).1) = 0 by
      rw [loopTensor, if_neg hv, if_neg fun h' => hne h'.1.symm], zero_mul]
  · simp

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The tensor of a product of two visits at one vertex, integrated against a function of its
slots. -/
theorem sum_mulTensor_visitTensor_mul {B : T.Braiding} {x x' : Γ.SidePoint L.mid L.corner}
    (s t : M) (v : V) (ℓ'' ℓ : T.LocalConfig Γ v)
    (Φ : ({d // Γ.vert d = v} →
      Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)) → ℂ) :
    ∑ Y, mulTensor Γ (fun v => T.visitTensor B Γ b L s x v)
        (fun v => T.visitTensor B Γ b L t x' v) v ℓ'' ℓ Y * Φ Y =
      ∑ y'', ∑ y, if stateConfig Γ b.1 v y'' = ℓ'' ∧ stateConfig Γ b.1 v y = ℓ then
        ∑ j', ∑ j, ∑ k', ∑ k,
          (∑ y', T.visitMatrix B Γ b L s x (y'', j') (y', j) *
            T.visitMatrix B Γ b L t x' (y', k') (y, k)) *
          Φ fun d => (T.visitBond Γ L x j' j d.1, T.visitBond Γ L x' k' k d.1)
      else 0 := by
  have hsplit : ∀ Ψ : ({d // Γ.vert d = v} →
      Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)) → ℂ,
      ∑ Y, Ψ Y = ∑ g : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c),
        ∑ g' : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c), Ψ fun d => (g d, g' d) := by
    intro Ψ
    rw [← Fintype.sum_prod_type']
    exact (Equiv.sum_comp (Equiv.arrowProdEquivProdArrow _
      (fun _ => Option (Σ a b c, T.V a b c)) fun _ => Option (Σ a b c, T.V a b c)).symm Ψ).symm
  simp only [mulTensor, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [hsplit, mul_assoc, ← Finset.mul_sum, sum_visitTensor_mul']
  refine Eq.trans (b := ∑ q : ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) ×
      ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)),
    (∑ ℓ' : T.LocalConfig Γ v,
      (∑ y', ∑ y, if stateConfig Γ b.1 v y' = ℓ'' ∧ stateConfig Γ b.1 v y = ℓ' then
        T.visitMatrix B Γ b L s x (y', q.1.1) (y, q.1.2) else 0) *
      (∑ y', ∑ y, if stateConfig Γ b.1 v y' = ℓ' ∧ stateConfig Γ b.1 v y = ℓ then
        T.visitMatrix B Γ b L t x' (y', q.2.1) (y, q.2.2) else 0)) *
      Φ fun d => (T.visitBond Γ L x q.1.1 q.1.2 d.1, T.visitBond Γ L x' q.2.1 q.2.2 d.1)) ?_ ?_
  · simp only [Finset.sum_mul (s := (Finset.univ : Finset (T.LocalConfig Γ v)))]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ' _ => ?_
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    refine Finset.sum_congr rfl fun jj _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun kk _ => (mul_assoc _ _ _).symm
  · simp only [sum_stateConfig_mul_stateConfig hΓ]
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y'' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with h
    · simp only [Fintype.sum_prod_type, mul_assoc]
    · exact Finset.sum_const_zero

variable (T L) in
/-- The exchange at the slots of a visit of a first and a visit of a second loop at one vertex,
from the junctions `k₁'`, `k₁` of the second and `j₁'`, `j₁` of the first to `j'`, `j`, `k'`, `k`. -/
noncomputable def exchangeFactor (S : Finset E)
    (X : D → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ)
    (x x' : Γ.SidePoint L.mid L.corner) (j₁' j₁ k₁' k₁ j' j k' k : Σ a b c, T.V a b c) : ℂ :=
  ∏ d : {d // Γ.vert d = Γ.vert x.1}, exchangeSlot Γ S X d.1
    (T.visitBond Γ L x' k₁' k₁ d.1, T.visitBond Γ L x j₁' j₁ d.1)
    (T.visitBond Γ L x j' j d.1, T.visitBond Γ L x' k' k d.1)

omit [Fintype E] in
/-- At a vertex of both loops the two orders differ by the exchanges. -/
theorem mulTensor_loopTensor_eq_exchange {B : T.Braiding} {p q : P} {s t : M} {S : Finset E}
    {X : D → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ}
    {x x' : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p) (hx0 : x.2.1 = false)
    (hx' : x' ∈ L.loop q) (hx'0 : x'.2.1 = false) (hv : Γ.vert x'.1 = Γ.vert x.1)
    (hex : ∀ y'' y j' j k' k : Σ a b c, T.V a b c,
      ∑ y', T.visitMatrix B Γ b L s x (y'', j') (y', j) *
          T.visitMatrix B Γ b L t x' (y', k') (y, k) =
        ∑ k₁', ∑ k₁, ∑ j₁', ∑ j₁,
          (∑ y', T.visitMatrix B Γ b L t x' (y'', k₁') (y', k₁) *
            T.visitMatrix B Γ b L s x (y', j₁') (y, j₁)) *
          exchangeFactor T L S X x x' j₁' j₁ k₁' k₁ j' j k' k)
    (ℓ'' ℓ : T.LocalConfig Γ (Γ.vert x.1))
    (Z : {d // Γ.vert d = Γ.vert x.1} →
      Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)) :
    mulTensor Γ (T.loopTensor B Γ b L p s) (T.loopTensor B Γ b L q t) _ ℓ'' ℓ Z =
      ∑ Y, mulTensor Γ (T.loopTensor B Γ b L q t) (T.loopTensor B Γ b L p s) _ ℓ'' ℓ Y *
        ∏ d, exchangeSlot Γ S X d.1 (Y d) (Z d) := by
  have hp : ∀ ℓ' ℓ g, T.loopTensor B Γ b L p s (Γ.vert x.1) ℓ' ℓ g =
      T.visitTensor B Γ b L s x _ ℓ' ℓ g := loopTensor_eq_visitTensor hΓ hx hx0 s
  have hq : ∀ ℓ' ℓ g, T.loopTensor B Γ b L q t (Γ.vert x.1) ℓ' ℓ g =
      T.visitTensor B Γ b L t x' _ ℓ' ℓ g := by
    have key : ∀ v (_ : Γ.vert x'.1 = v) (ℓ' ℓ : T.LocalConfig Γ v)
        (g : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)),
        T.loopTensor B Γ b L q t v ℓ' ℓ g = T.visitTensor B Γ b L t x' v ℓ' ℓ g := by
      rintro v rfl
      exact loopTensor_eq_visitTensor hΓ hx' hx'0 t
    exact key _ hv
  have hswap : mulTensor Γ (T.loopTensor B Γ b L q t) (T.loopTensor B Γ b L p s) (Γ.vert x.1) ℓ'' ℓ =
      mulTensor Γ (fun v => T.visitTensor B Γ b L t x' v)
        (fun v => T.visitTensor B Γ b L s x v) (Γ.vert x.1) ℓ'' ℓ := by
    funext Y
    simp only [mulTensor, hp, hq]
  rw [hswap, sum_mulTensor_visitTensor_mul hΓ]
  obtain ⟨w, hwv, hwa, hwz, hw⟩ := exists_third_dart hΓ hx hx0
  have hza : (L.exitPoint x).1 ≠ x.1 := (L.dart_ne_exitPoint_dart hx hx hx0 hx0).symm
  have hne' : (L.exitPoint x').1 ≠ x'.1 := (L.dart_ne_exitPoint_dart hx' hx' hx'0 hx'0).symm
  by_cases hpat : ∃ j' j k' k, ∀ d,
      Z d = (T.visitBond Γ L x j' j d.1, T.visitBond Γ L x' k' k d.1)
  · obtain ⟨j', j, k', k, hZ⟩ := hpat
    have hA : mulTensor Γ (T.loopTensor B Γ b L p s) (T.loopTensor B Γ b L q t) _ ℓ'' ℓ Z =
        ∑ y'', ∑ y, if stateConfig Γ b.1 _ y'' = ℓ'' ∧ stateConfig Γ b.1 _ y = ℓ then
          ∑ y', T.visitMatrix B Γ b L s x (y'', j') (y', j) *
            T.visitMatrix B Γ b L t x' (y', k') (y, k) else 0 := by
      rw [mulTensor]
      refine Eq.trans (Finset.sum_congr rfl fun ℓ' _ => ?_)
        (sum_stateConfig_mul_stateConfig hΓ _ _ ℓ'' ℓ)
      rw [hp, hq]
      refine congrArg₂ (· * ·) (visitTensor_apply hx hx0 s _ _ _ fun d => by rw [hZ d]) ?_
      have key : ∀ v (_ : Γ.vert x'.1 = v) (ℓ' ℓ : T.LocalConfig Γ v)
          (g : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)),
          (∀ d, g d = T.visitBond Γ L x' k' k d.1) →
          T.visitTensor B Γ b L t x' v ℓ' ℓ g = ∑ y', ∑ y,
            if stateConfig Γ b.1 v y' = ℓ' ∧ stateConfig Γ b.1 v y = ℓ then
              T.visitMatrix B Γ b L t x' (y', k') (y, k) else 0 := by
        rintro v rfl ℓ₁ ℓ₂ g hg
        exact visitTensor_apply hx' hx'0 t ℓ₁ ℓ₂ g hg
      exact key _ hv _ _ _ fun d => by rw [hZ d]
    rw [hA]
    refine Finset.sum_congr rfl fun y'' _ => Finset.sum_congr rfl fun y _ =>
      if_congr Iff.rfl ((hex y'' y j' j k' k).trans ?_) rfl
    refine Finset.sum_congr rfl fun k₁' _ => Finset.sum_congr rfl fun k₁ _ =>
      Finset.sum_congr rfl fun j₁' _ => Finset.sum_congr rfl fun j₁ _ => ?_
    exact congrArg _ (Finset.prod_congr rfl fun d _ => by rw [hZ d])
  · rw [show mulTensor Γ (T.loopTensor B Γ b L p s) (T.loopTensor B Γ b L q t) _ ℓ'' ℓ Z = 0 from
      ?_]
    · refine (Finset.sum_eq_zero fun y'' _ => Finset.sum_eq_zero fun y _ => ite_eq_right_iff.2
        fun _ => Finset.sum_eq_zero fun k₁' _ => Finset.sum_eq_zero fun k₁ _ =>
          Finset.sum_eq_zero fun j₁' _ => Finset.sum_eq_zero fun j₁ _ => ?_).symm
      refine by_contra fun hne => hpat ?_
      have hN : ∀ d : {d // Γ.vert d = Γ.vert x.1},
          (Z d).1.isSome = (T.visitBond Γ L x j₁' j₁ d.1).isSome ∧
            (Z d).2.isSome = (T.visitBond Γ L x' k₁' k₁ d.1).isSome := fun d =>
        isSome_of_exchangeSlot_ne_zero
          (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hne) d (Finset.mem_univ d))
      have hget : ∀ (z : Γ.SidePoint L.mid L.corner), z.2.1 = false →
          (hz : (L.exitPoint z).1 ≠ z.1) → Γ.vert z.1 = Γ.vert x.1 →
          ∀ (g : {d // Γ.vert d = Γ.vert x.1} → Option (Σ a b c, T.V a b c)) (i' i : Σ a b c, T.V a b c),
          (∀ d, (g d).isSome = (T.visitBond Γ L z i' i d.1).isSome) →
          ∃ k' k, ∀ d, g d = T.visitBond Γ L z k' k d.1 := by
        intro z hz0 hz hzv g i' i hg
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1
          (show (g ⟨z.1, hzv⟩).isSome by rw [hg]; simp [visitBond])
        obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1
          (show (g ⟨_, (L.vert_exitPoint hz0).trans hzv⟩).isSome by rw [hg]; simp [visitBond, hz])
        refine ⟨k', k, fun d => ?_⟩
        have h := hg d
        unfold visitBond at h ⊢
        split_ifs at h ⊢ with ha hb
        · rw [← hk]
          exact congrArg g (Subtype.ext ha)
        · rw [← hk']
          exact congrArg g (Subtype.ext hb)
        · simpa using h
      obtain ⟨j', j, h1⟩ := hget x hx0 hza rfl _ j₁' j₁ fun d => (hN d).1
      obtain ⟨k', k, h2⟩ := hget x' hx'0 hne' hv _ k₁' k₁ fun d => (hN d).2
      exact ⟨j', j, k', k, fun d => Prod.ext (h1 d) (h2 d)⟩
    · by_contra hne
      rw [mulTensor] at hne
      obtain ⟨ℓ', -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [hp, hq, visitTensor, visitTensor] at hne
      obtain ⟨y'', -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hne)
      obtain ⟨y₁, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      obtain ⟨j', -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      obtain ⟨j, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      obtain ⟨y₂, -, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hne)
      obtain ⟨y, -, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
      obtain ⟨k', -, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
      obtain ⟨k, -, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
      split_ifs at h1 with c1
      · split_ifs at h2 with c2
        · exact hpat ⟨j', j, k', k, fun d => Prod.ext (c1.2.2 d) (c2.2.2 d)⟩
        · exact h2 rfl
      · exact h1 rfl

/-- **Two strings commute.** -/
theorem commute_walkerWangLoopOp_of_exchange {B : T.Braiding}
    (hdual : ∀ a, T.dual (T.dual a) = a) (p q : P) (s t : M)
    (X : D → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ)
    (w : E → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ)
    (hX : ∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 ∈ loopEdges Γ L q → ∀ y y',
      ∑ z, X x.1 y z * X (Γ.flip x.1) y' z = if y = y' then w (Γ.edge x.1) y else 0)
    (hw : ∀ x ∈ L.loop p, x.2.1 = false → ∀ x' ∈ L.loop q, x'.2.1 = false →
      Γ.vert x'.1 = Γ.vert x.1 → ∀ y'' y j' j k' k : Σ a b c, T.V a b c,
      (∑ y', T.visitMatrix B Γ b L t x' (y'', k') (y', k) *
        T.visitMatrix B Γ b L s x (y', j') (y, j)) ≠ 0 →
      ∀ d, Γ.vert d = Γ.vert x.1 → ∀ i i', T.visitBond Γ L x' k' k d = some i →
        T.visitBond Γ L x j' j d = some i' → w (Γ.edge d) (i, i') = 1)
    (hex : ∀ x ∈ L.loop p, x.2.1 = false → ∀ x' ∈ L.loop q, x'.2.1 = false →
      Γ.vert x'.1 = Γ.vert x.1 → ∀ y'' y j' j k' k : Σ a b c, T.V a b c,
      ∑ y', T.visitMatrix B Γ b L s x (y'', j') (y', j) *
          T.visitMatrix B Γ b L t x' (y', k') (y, k) =
        ∑ k₁', ∑ k₁, ∑ j₁', ∑ j₁,
          (∑ y', T.visitMatrix B Γ b L t x' (y'', k₁') (y', k₁) *
            T.visitMatrix B Γ b L s x (y', j₁') (y, j₁)) *
          exchangeFactor T L (loopEdges Γ L p ∩ loopEdges Γ L q) X x x'
            j₁' j₁ k₁' k₁ j' j k' k) :
    Commute (T.walkerWangLoopOp B Γ b L p s) (T.walkerWangLoopOp B Γ b L q t) := by
  rw [Commute, SemiconjBy, walkerWangLoopOp_eq_tensorNetwork hΓ,
    walkerWangLoopOp_eq_tensorNetwork hΓ,
    tensorNetwork_mul hdual (determinesLabels_loopTensor hΓ q t),
    tensorNetwork_mul hdual (determinesLabels_loopTensor hΓ p s)]
  refine tensorNetwork_eq_of_gauge
    (fun d => exchangeSlot Γ (loopEdges Γ L p ∩ loopEdges Γ L q) X d)
    (fun e y => match y with
      | (some k, some j) => if e ∈ loopEdges Γ L p ∩ loopEdges Γ L q then w e (k, j) else 0
      | _ => 1) ?_ ?_ ?_
  · intro e y y'
    refine sum_exchangeSlot_mul (b.2.1 e) ((Γ.edge_flip_apply _).trans (b.2.1 e))
      (fun he y y' => ?_) y y'
    rw [Finset.mem_inter] at he
    obtain ⟨x, hx, hx0, hxe⟩ := exists_of_mem_loopEdges he.1
    have h0 := hX x hx hx0 (hxe ▸ he.2)
    rw [hxe] at h0
    rcases (Γ.edge_eq_iff x.1 (b.1 e)).1 (hxe.trans (b.2.1 e).symm) with h | h
    · rw [h]
      exact h0 y y'
    · rw [h, Γ.flip_flip]
      rw [Finset.sum_congr rfl fun z _ => mul_comm _ _, h0 y' y]
      rcases eq_or_ne y y' with rfl | hne
      · rfl
      · rw [if_neg hne, if_neg hne.symm]
  · intro c' c g hg e
    rcases hge : g e with ⟨_ | k, _ | j⟩
    case some.some =>
      have hd : g (Γ.edge (b.1 e)) = (some k, some j) := by rw [b.2.1 e]; exact hge
      have h := Finset.prod_ne_zero_iff.1 hg (Γ.vert (b.1 e)) (Finset.mem_univ _)
      have h' := h
      rw [mulTensor] at h'
      obtain ⟨ℓ', -, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
      have hkq := edge_mem_of_loopTensor_ne_zero hΓ (left_ne_zero_of_mul h')
        (d := ⟨b.1 e, rfl⟩) (j := k) (by rw [hd])
      have hjp := edge_mem_of_loopTensor_ne_zero hΓ (right_ne_zero_of_mul h')
        (d := ⟨b.1 e, rfl⟩) (j := j) (by rw [hd])
      simp only [b.2.1 e] at hkq hjp
      dsimp only
      rw [if_pos (Finset.mem_inter.2 ⟨hjp.1, hkq.1⟩)]
      have hvq : Γ.vert (b.1 e) ∈ plaquetteVertices Γ L q := by
        by_contra hv
        have h2 := left_ne_zero_of_mul h'
        rw [loopTensor, if_neg hv] at h2
        split_ifs at h2 with hc
        · have := hc.2 ⟨b.1 e, rfl⟩
          simp [hd] at this
        · exact h2 rfl
      have hvp : Γ.vert (b.1 e) ∈ plaquetteVertices Γ L p := by
        by_contra hv
        have h2 := right_ne_zero_of_mul h'
        rw [loopTensor, if_neg hv] at h2
        split_ifs at h2 with hc
        · have := hc.2 ⟨b.1 e, rfl⟩
          simp [hd] at this
        · exact h2 rfl
      obtain ⟨i, ⟨hi, hiv⟩, -⟩ := existsUnique_visit hΓ hvp
      obtain ⟨i', ⟨hi', hiv'⟩, -⟩ := existsUnique_visit hΓ hvq
      have hx := L.entryPoint_mem_loop p i
      have hx0 := L.entryPoint_side p i
      have hx' := L.entryPoint_mem_loop q i'
      have hx'0 := L.entryPoint_side q i'
      generalize L.entryPoint p i = x at hx hx0 hiv
      generalize L.entryPoint q i' = x' at hx' hx'0 hiv'
      have key : ∀ v (ℓ'' ℓ : T.LocalConfig Γ v) (Y : {d // Γ.vert d = v} → _),
          Γ.vert x.1 = v → Γ.vert x'.1 = v →
          mulTensor Γ (T.loopTensor B Γ b L q t) (T.loopTensor B Γ b L p s) v ℓ'' ℓ Y ≠ 0 →
          ∀ d i i', Y d = (some i, some i') → w (Γ.edge d.1) (i, i') = 1 := by
        rintro v ℓ'' ℓ₀ Y rfl hv' hne d i i' hY
        have hsum : ∑ Y', mulTensor Γ (fun v => T.visitTensor B Γ b L t x' v)
            (fun v => T.visitTensor B Γ b L s x v) _ ℓ'' ℓ₀ Y' *
              (if Y' = Y then 1 else 0) ≠ 0 := by
          rw [Finset.sum_eq_single Y (fun Y' _ h => by rw [if_neg h, mul_zero]) (by simp),
            if_pos rfl, mul_one]
          convert hne using 1
          simp only [mulTensor]
          refine Finset.sum_congr rfl fun ℓ' _ => ?_
          rw [loopTensor_eq_visitTensor hΓ hx hx0]
          refine congrArg (· * _) ?_
          have k' : ∀ v (_ : Γ.vert x'.1 = v) (ℓ' ℓ : T.LocalConfig Γ v)
              (g : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)),
              T.visitTensor B Γ b L t x' v ℓ' ℓ g = T.loopTensor B Γ b L q t v ℓ' ℓ g := by
            rintro v rfl ℓ₁ ℓ₂ g'
            exact (loopTensor_eq_visitTensor hΓ hx' hx'0 t ℓ₁ ℓ₂ g').symm
          exact k' _ hv' _ _ _
        rw [sum_mulTensor_visitTensor_mul hΓ] at hsum
        obtain ⟨y'', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
        obtain ⟨y, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        split_ifs at h with hc
        · obtain ⟨k', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
          obtain ⟨k, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
          obtain ⟨j', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
          obtain ⟨j, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
          have hY' := right_ne_zero_of_mul h
          simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hY'
          have hd' := congrFun hY' d
          rw [hY, Prod.mk.injEq] at hd'
          exact hw x hx hx0 x' hx' hx'0 hv' y'' y j' j k' k (left_ne_zero_of_mul h) d.1 d.2 i i'
            hd'.1 hd'.2
        · exact absurd rfl h
      have := key _ _ _ _ hiv hiv' h ⟨b.1 e, rfl⟩ k j hd
      simpa [b.2.1 e] using this
    all_goals rfl
  · intro v ℓ'' ℓ Z
    by_cases hp : v ∈ plaquetteVertices Γ L p
    · by_cases hq : v ∈ plaquetteVertices Γ L q
      · obtain ⟨i, ⟨hi, rfl⟩, -⟩ := existsUnique_visit hΓ hp
        obtain ⟨i', ⟨hi', hv'⟩, -⟩ := existsUnique_visit hΓ hq
        exact mulTensor_loopTensor_eq_exchange hΓ (L.entryPoint_mem_loop p i)
          (L.entryPoint_side p i) (L.entryPoint_mem_loop q i') (L.entryPoint_side q i') hv'
          (hex _ (L.entryPoint_mem_loop p i) (L.entryPoint_side p i) _
            (L.entryPoint_mem_loop q i') (L.entryPoint_side q i') hv') ℓ'' ℓ Z
      · simp only [mulTensor_loopTensor_of_not_mem_right hq,
          mulTensor_loopTensor_of_not_mem_left hq]
        exact (sum_mul_prod_exchangeSlot_right _ X _ Z).symm
    · simp only [mulTensor_loopTensor_of_not_mem_right hp,
        mulTensor_loopTensor_of_not_mem_left hp]
      exact (sum_mul_prod_exchangeSlot_left _ X _ Z).symm

end FusionTheory
