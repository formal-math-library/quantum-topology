import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.ExactFamily
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.Gauge

/-!
# Cups in two places made to commute

In a normalised family the units by which cups in two places commute satisfy the identity of the
cube and agree at the two ends of a dot that is not zero. So they are the coboundary of units on
cups, and the family multiplied by these satisfies all the laws.

## Main results

* `FoamCat.GenFamily.IsNormalised.exists_isExact`.
-/

noncomputable section

open CategoryTheory

namespace FoamCat

variable {r : ℕ}

/-- A dot past a turnback is on one of the strands. -/
theorem IsTurnStep.pastTurn_lt {i j : Fin r} {a p : ℕ} {m m' : Fin r → ℕ}
    (hs : IsTurnStep i m m') (hp : p < m j) : pastTurn i j a p < m' j := by
  have := hs.self
  rcases eq_or_ne j i with rfl | hij
  · unfold pastTurn
    split_ifs <;> omega
  · rw [pastTurn, if_neg fun h => hij h.1, hs.other j hij]
    exact hp

/-- A step in the lattice of the tuples of one parity is a turn. -/
theorem isTurnStep_of_stepUp (p : Fin r → ℕ) {s s' : Fin r → ℕ} {i : Fin r}
    (h : stepUp s i = s') : IsTurnStep i (p + 2 • s) (p + 2 • s') := by
  subst h
  constructor
  · simp [stepUp, add_assoc]
  · intro j hj
    simp [stepUp, hj]

namespace GenFamily.IsNormalised

variable {k : Type} [Field k] [CharZero k] {C : Type*} [Category C] [Preadditive C]
  [Linear k C] {F : GenFamily C r} (hF : F.IsNormalised k) {i j : Fin r} {a c : ℕ}
  {t t' : Fin r → ℤ} {m m' m₁ m₂ m₃ : Fin r → ℕ}

include hF

/-- The unit by which cups in two places at a tuple commute, `1` for one place twice. -/
def squareUnit (i j : Fin r) (t : Fin r → ℤ) (m : Fin r → ℕ) : kˣ :=
  if h : i = j then 1 else (hF.exists_square t m h).choose

/-- The defining property of the unit. -/
theorem squareUnit_spec (hij : i ≠ j) (ha : a ≤ m i) (hc : c ≤ m j) (hi : IsTurnStep i m m₁)
    (hj : IsTurnStep j m m₂) (ha' : a ≤ m₂ i) (hc' : c ≤ m₁ j) (hi' : IsTurnStep i m₂ m₃)
    (hj' : IsTurnStep j m₁ m₃) :
    F.cup t ha hi ≫ F.cup t hc' hj' =
      (hF.squareUnit i j t m : k) • (F.cup t hc hj ≫ F.cup t ha' hi') := by
  rw [squareUnit, dif_neg hij]
  exact (hF.exists_square t m hij).choose_spec ha hc hi hj ha' hc' hi' hj'

/-- One place twice. -/
@[simp]
theorem squareUnit_self (i : Fin r) (t : Fin r → ℤ) (m : Fin r → ℕ) :
    hF.squareUnit i i t m = 1 :=
  dif_pos rfl

/-- Above an object that is not zero lie objects that are not zero. -/
theorem id_ne_zero_of_step (hne : 𝟙 (F.obj t m) ≠ 0) (hs : IsTurnStep i m m') :
    𝟙 (F.obj t m') ≠ 0 := fun h0 => hF.cup_ne_zero hne (Nat.zero_le _) hs (by
  rw [← Category.comp_id (F.cup t (Nat.zero_le _) hs), h0, Limits.comp_zero])

/-- Two cups at an object that is not zero do not compose to zero. -/
theorem cup_comp_cup_ne_zero (hne : 𝟙 (F.obj t m) ≠ 0) (ha : a ≤ m i) (hs : IsTurnStep i m m₁)
    (hc : c ≤ m₁ j) (hs' : IsTurnStep j m₁ m₂) : F.cup t ha hs ≫ F.cup t hc hs' ≠ 0 :=
  fun h => hF.cup_ne_zero hne ha hs (hF.eq_zero_of_comp_cup hc hs' h)

/-- The units are skew. -/
theorem squareUnit_skew (hne : 𝟙 (F.obj t m) ≠ 0) (hi : IsTurnStep i m m₁)
    (hj : IsTurnStep j m m₂) (hi' : IsTurnStep i m₂ m₃) (hj' : IsTurnStep j m₁ m₃) :
    hF.squareUnit j i t m = (hF.squareUnit i j t m)⁻¹ := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  have e := hF.squareUnit_spec (t := t) hij (Nat.zero_le _) (Nat.zero_le _) hi hj
    (Nat.zero_le _) (Nat.zero_le _) hi' hj'
  rw [hF.squareUnit_spec (t := t) hij.symm (Nat.zero_le _) (Nat.zero_le _) hj hi
    (Nat.zero_le _) (Nat.zero_le _) hj' hi', smul_smul] at e
  have h := smul_left_injective k (hF.cup_comp_cup_ne_zero hne _ hi _ hj')
    ((one_smul k _).trans e)
  exact eq_inv_of_mul_eq_one_right (Units.ext h.symm)

/-- **The identity of the cube.** -/
theorem squareUnit_cube (hne : 𝟙 (F.obj t m) ≠ 0) {a b l : Fin r} (hab : a ≠ b) (hal : a ≠ l)
    (hbl : b ≠ l) {ma mb ml mab mal mbl mabl : Fin r → ℕ}
    (sa : IsTurnStep a m ma) (sb : IsTurnStep b m mb) (sl : IsTurnStep l m ml)
    (sab : IsTurnStep b ma mab) (sal : IsTurnStep l ma mal) (sba : IsTurnStep a mb mab)
    (sbl : IsTurnStep l mb mbl) (sla : IsTurnStep a ml mal) (slb : IsTurnStep b ml mbl)
    (sabl : IsTurnStep l mab mabl) (salb : IsTurnStep b mal mabl)
    (sbla : IsTurnStep a mbl mabl) :
    hF.squareUnit a b t m * hF.squareUnit a l t mb * hF.squareUnit b l t m =
      hF.squareUnit b l t ma * hF.squareUnit a l t m * hF.squareUnit a b t ml := by
  have z : ∀ {n n' : Fin r → ℕ} {d : Fin r} (_ : IsTurnStep d n n'), 0 ≤ n d :=
    fun _ => Nat.zero_le _
  have h₁ : F.cup t (z sa) sa ≫ F.cup t (z sab) sab ≫ F.cup t (z sabl) sabl =
      ((hF.squareUnit a b t m * hF.squareUnit a l t mb * hF.squareUnit b l t m : kˣ) : k) •
        (F.cup t (z sl) sl ≫ F.cup t (z slb) slb ≫ F.cup t (z sbla) sbla) := by
    rw [reassoc_of% (hF.squareUnit_spec (t := t) hab (z sa) (z sb) sa sb (z sba) (z sab) sba sab)]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, smul_smul,
      hF.squareUnit_spec (t := t) hal (z sba) (z sbl) sba sbl (z sbla) (z sabl) sbla sabl]
    rw [reassoc_of% (hF.squareUnit_spec (t := t) hbl (z sb) (z sl) sb sl (z slb) (z sbl) slb sbl)]
    simp only [Linear.smul_comp, Category.assoc, smul_smul, Units.val_mul]
  have h₂ : F.cup t (z sa) sa ≫ F.cup t (z sab) sab ≫ F.cup t (z sabl) sabl =
      ((hF.squareUnit b l t ma * hF.squareUnit a l t m * hF.squareUnit a b t ml : kˣ) : k) •
        (F.cup t (z sl) sl ≫ F.cup t (z slb) slb ≫ F.cup t (z sbla) sbla) := by
    rw [hF.squareUnit_spec (t := t) hbl (z sab) (z sal) sab sal (z salb) (z sabl) salb sabl,
      Linear.comp_smul,
      reassoc_of% (hF.squareUnit_spec (t := t) hal (z sa) (z sl) sa sl (z sla) (z sal) sla sal)]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, smul_smul,
      hF.squareUnit_spec (t := t) hab (z sla) (z slb) sla slb (z sbla) (z salb) sbla salb,
      Units.val_mul, mul_assoc]
  refine Units.ext (smul_left_injective k ?_ (h₁.symm.trans h₂))
  intro h0
  rw [← Category.assoc] at h0
  exact hF.cup_comp_cup_ne_zero hne _ sl _ slb (hF.eq_zero_of_comp_cup _ sbla h0)

/-- A dot that is not zero stays so after a cup. -/
theorem dot_ne_zero_of_step {p : ℕ} (hp : p < m j) (hd : IsDotStep j t t')
    (hne : F.dot m hp hd ≠ 0) (hs : IsTurnStep i m m') :
    F.dot m' (hs.pastTurn_lt (a := 0) hp) hd ≠ 0 := fun h0 =>
  hne (hF.eq_zero_of_comp_cup (Nat.zero_le _) hs (by
    rw [hF.dot_cup rfl (Nat.zero_le _) hs hp (hs.pastTurn_lt hp) hd, h0, Limits.comp_zero]))

/-- The units agree at the two ends of a dot that is not zero. -/
theorem squareUnit_eq_of_dot {a b : Fin r} {p : ℕ} (hp : p < m j) (hd : IsDotStep j t t')
    (hne : F.dot m hp hd ≠ 0) (ha : IsTurnStep a m m₁) (hb : IsTurnStep b m m₂)
    (ha' : IsTurnStep a m₂ m₃) (hb' : IsTurnStep b m₁ m₃) :
    hF.squareUnit a b t m = hF.squareUnit a b t' m := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  have hp₁ := ha.pastTurn_lt (a := 0) hp
  have hp₂ := hb.pastTurn_lt (a := 0) hp
  have hp₃ := hb'.pastTurn_lt (a := 0) hp₁
  have comm : pastTurn b j 0 (pastTurn a j 0 p) = pastTurn a j 0 (pastTurn b j 0 p) := by
    simp only [pastTurn, Nat.zero_le, and_true]
    split_ifs <;> rfl
  refine Units.ext (smul_left_injective k
    (show F.dot m hp hd ≫ F.cup t' (Nat.zero_le _) hb ≫ F.cup t' (Nat.zero_le _) ha' ≠ 0 from
      fun h0 => hne (hF.eq_zero_of_comp_cup _ hb
        (hF.eq_zero_of_comp_cup _ ha' ((Category.assoc _ _ _).trans h0)))) ?_)
  have e : ∀ {x y : Fin r} {n n₃ : Fin r → ℕ} (hx : IsTurnStep x m n) (hy : IsTurnStep y n n₃)
      (hq : pastTurn y j 0 (pastTurn x j 0 p) < n₃ j),
      F.dot m hp hd ≫ F.cup t' (Nat.zero_le _) hx ≫ F.cup t' (Nat.zero_le _) hy =
        F.cup t (Nat.zero_le _) hx ≫ F.cup t (Nat.zero_le _) hy ≫ F.dot n₃ hq hd := by
    intro x y n n₃ hx hy hq
    rw [reassoc_of% (hF.dot_cup rfl (Nat.zero_le _) hx hp (hx.pastTurn_lt hp) hd),
      hF.dot_cup rfl (Nat.zero_le _) hy (hx.pastTurn_lt hp) hq hd]
  calc (hF.squareUnit a b t m : k) •
        (F.dot m hp hd ≫ F.cup t' (Nat.zero_le _) hb ≫ F.cup t' (Nat.zero_le _) ha')
      = F.cup t (Nat.zero_le _) ha ≫ F.cup t (Nat.zero_le _) hb' ≫ F.dot m₃ hp₃ hd := by
        simp only [e hb ha' (comm ▸ hp₃), ← comm]
        rw [reassoc_of% (hF.squareUnit_spec (t := t) hab (Nat.zero_le _) (Nat.zero_le _) ha hb
          (Nat.zero_le _) (Nat.zero_le _) ha' hb'), Linear.smul_comp, Category.assoc]
    _ = (hF.squareUnit a b t' m : k) •
        (F.dot m hp hd ≫ F.cup t' (Nat.zero_le _) hb ≫ F.cup t' (Nat.zero_le _) ha') := by
        rw [← e ha hb' hp₃, hF.squareUnit_spec (t := t') hab (Nat.zero_le _) (Nat.zero_le _) ha hb
          (Nat.zero_le _) (Nat.zero_le _) ha' hb', Linear.comp_smul]

/-- Units on cups make cups in two places commute, and agree at the ends of a dot that is not
zero. -/
theorem exists_cupUnits : ∃ γ : Fin r → (Fin r → ℤ) → (Fin r → ℕ) → kˣ,
    (∀ {i j : Fin r} {t : Fin r → ℤ} {m m₁ m₂ : Fin r → ℕ}, IsTurnStep i m m₁ →
      IsTurnStep j m m₂ → 𝟙 (F.obj t m) ≠ 0 →
      hF.squareUnit i j t m * γ i t m * γ j t m₁ = γ j t m * γ i t m₂) ∧
    ∀ {j : Fin r} {p : ℕ} {t t' : Fin r → ℤ} {m : Fin r → ℕ} (hp : p < m j)
      (hd : IsDotStep j t t') (i : Fin r), F.dot m hp hd ≠ 0 → γ i t m = γ i t' m := by
  let M (τ : (Fin r → ℤ) × (Fin r → ℕ)) (s : Fin r → ℕ) : Fin r → ℕ := τ.2 + 2 • s
  have st : ∀ τ {s s' : Fin r → ℕ} {i}, stepUp s i = s' → IsTurnStep i (M τ s) (M τ s') :=
    fun τ _ _ _ h => isTurnStep_of_stepUp τ.2 h
  obtain ⟨γ, hγ, hγR⟩ := exists_gauge (fun a b τ s => hF.squareUnit a b τ.1 (M τ s))
    (fun τ s => 𝟙 (F.obj τ.1 (M τ s)) ≠ 0)
    (fun τ s i h => hF.id_ne_zero_of_step h (st τ rfl))
    (fun τ s a b h => hF.squareUnit_skew h (st τ rfl) (st τ rfl) (st τ (stepUp_comm s b a))
      (st τ rfl))
    (fun τ s a h => hF.squareUnit_self a _ _)
    (fun τ s a b l h => by
      rcases eq_or_ne a b with rfl | hab
      · simp only [squareUnit_self, one_mul, mul_one]
      rcases eq_or_ne a l with rfl | hal
      · simp only [squareUnit_self, mul_one]
        rw [hF.squareUnit_skew h (st τ rfl) (st τ rfl) (st τ (stepUp_comm s b a)) (st τ rfl),
          hF.squareUnit_skew (hF.id_ne_zero_of_step h (st τ rfl (i := a))) (st τ rfl) (st τ rfl)
            (st τ (stepUp_comm (stepUp s a) b a)) (st τ rfl)]
        simp
      rcases eq_or_ne b l with rfl | hbl
      · simp only [squareUnit_self, one_mul, mul_one]
      exact hF.squareUnit_cube h hab hal hbl (st τ rfl) (st τ rfl) (st τ rfl) (st τ rfl)
        (st τ rfl) (st τ (stepUp_comm s b a)) (st τ rfl) (st τ (stepUp_comm s l a))
        (st τ (stepUp_comm s l b)) (st τ (s' := stepUp (stepUp (stepUp s a) b) l) rfl)
        (st τ (stepUp_comm (stepUp s a) l b))
        (st τ (by rw [stepUp_comm (stepUp s b) l a, stepUp_comm s b a])))
    (fun τ τ' s => τ.2 = τ'.2 ∧ ∃ (j : Fin r) (p : ℕ) (hp : p < M τ s j)
      (hd : IsDotStep j τ.1 τ'.1), F.dot (M τ s) hp hd ≠ 0)
    (fun τ τ' s ⟨e, j, p, hp, hd, hne⟩ => by
      refine ⟨fun h0 => hne (by rw [← Category.id_comp (F.dot _ hp hd), h0, Limits.zero_comp]),
        fun h0 => hne ?_⟩
      replace h0 : 𝟙 (F.obj τ'.1 (M τ s)) = 0 := by
        change 𝟙 (F.obj τ'.1 (τ.2 + 2 • s)) = 0
        rw [e]
        exact h0
      rw [← Category.comp_id (F.dot _ hp hd), h0, Limits.comp_zero])
    (fun τ τ' s ⟨e, j, p, hp, hd, hne⟩ => by
      refine ⟨fun i => ⟨e, j, _, _, hd, hF.dot_ne_zero_of_step hp hd hne (st τ rfl)⟩,
        fun a b => ?_⟩
      simp only [M, ← e]
      exact hF.squareUnit_eq_of_dot hp hd hne (st τ rfl) (st τ rfl) (st τ (stepUp_comm s b a))
        (st τ rfl))
  let par (m : Fin r → ℕ) : Fin r → ℕ := fun l => m l % 2
  let half (m : Fin r → ℕ) : Fin r → ℕ := fun l => m l / 2
  have hM : ∀ (t : Fin r → ℤ) m, M (t, par m) (half m) = m := fun _ m => funext fun l => by
    simpa [M, par, half] using Nat.mod_add_div (m l) 2
  have step : ∀ {i : Fin r} {m m' : Fin r → ℕ}, IsTurnStep i m m' →
      par m' = par m ∧ half m' = stepUp (half m) i := by
    intro i m m' h
    constructor <;> funext l <;> rcases eq_or_ne l i with rfl | hl
    · simp [par, h.self]
    · simp [par, h.other l hl]
    · simp [half, stepUp, h.self]
    · simp [half, stepUp, h.other l hl, hl]
  refine ⟨fun i t m => γ i (t, par m) (half m), fun {i j t m m₁ m₂} hi hj hne => ?_,
    fun {j p t t' m} hp hd i hne => hγR (t, par m) (t', par m) (half m) i ⟨rfl, ?_⟩⟩
  · have h := hγ (t, par m) (half m) i j (by rwa [hM])
    simp only [hM, ← (step hi).2, ← (step hj).2] at h
    simpa only [(step hi).1, (step hj).1] using h
  · have hex : ∃ (j : Fin r) (p : ℕ) (hp : p < m j) (hd : IsDotStep j t t'),
        F.dot m hp hd ≠ 0 := ⟨j, p, hp, hd, hne⟩
    rwa [← hM t m] at hex

/-- **A normalised family becomes exact** when multiplied by units on cups and caps. -/
theorem exists_isExact :
    ∃ w : Scalars k r, (∀ i p t m, w i .dot p t m = 1) ∧ (F.rescale w).IsExact k := by
  obtain ⟨γ, hγ, hγR⟩ := hF.exists_cupUnits
  let w : Scalars k r := fun i g _ t m => match g with
    | .dot => 1
    | .cup => γ i t m
    | .cap => (γ i t (Function.update m i (m i - 2)))⁻¹
  refine ⟨w, fun _ _ _ _ => rfl, ?_⟩
  have cupW : ∀ {i : Fin r} {a : ℕ} {t : Fin r → ℤ} {m m' : Fin r → ℕ} (h : a ≤ m i)
      (hs : IsTurnStep i m m'), (F.rescale w).cup t h hs = (γ i t m : k) • F.cup t h hs :=
    fun _ _ => rfl
  have capW : ∀ {i : Fin r} {a : ℕ} {t : Fin r → ℤ} {m m' : Fin r → ℕ} (h : a ≤ m i)
      (hs : IsTurnStep i m m'),
      (F.rescale w).cap t h hs = (((γ i t m)⁻¹ : kˣ) : k) • F.cap t h hs := by
    intro i a t m m' h hs
    have e : Function.update m' i (m' i - 2) = m := funext fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self, hs.self]; omega
      · rw [Function.update_of_ne hj, hs.other j hj]
    change (((γ i t (Function.update m' i (m' i - 2)))⁻¹ : kˣ) : k) • _ = _
    rw [e]
    rfl
  have dotW : ∀ {j : Fin r} {p : ℕ} {t t' : Fin r → ℤ} {m : Fin r → ℕ} (h : p < m j)
      (hd : IsDotStep j t t'), (F.rescale w).dot m h hd = F.dot m h hd :=
    fun _ _ => one_smul k _
  have G : (F.rescale w).IsNormalised k := by
    constructor
    case circle =>
      intro i a t m m' h hs
      rw [cupW, capW, Linear.smul_comp, Linear.comp_smul, smul_smul, Units.mul_inv, one_smul,
        hF.circle t h hs]
    case zigzag =>
      intro i a t m m' h hs
      rw [cupW, capW, Linear.smul_comp, Linear.comp_smul, smul_smul, Units.mul_inv, one_smul,
        hF.zigzag t h hs]
    case zigzag' =>
      intro i a t m m' h hs
      rw [cupW, capW, Linear.smul_comp, Linear.comp_smul, smul_smul, Units.mul_inv, one_smul,
        hF.zigzag' t h hs]
    case dotCap =>
      intro i a t t' m m' h hs hd h₁ h₂
      rw [dotW, dotW, capW, Linear.comp_smul, Linear.comp_smul, hF.dotCap h hs hd h₁ h₂]
    case dotCup =>
      intro i a t t' m m' h hs hd h₁ h₂
      rw [dotW, dotW, cupW, Linear.smul_comp, Linear.smul_comp, hF.dotCup h hs hd h₁ h₂]
    case dotSq =>
      intro i p t t' t'' m h hd hd'
      rw [dotW, dotW, hF.dotSq h hd hd']
    case dot_dot =>
      intro i j p q t t₁ t₂ t₃ m h h' hd hd₁ hd' hd₂
      rw [dotW, dotW, dotW, dotW, hF.dot_dot h h' hd hd₁ hd' hd₂]
    case dot_cup =>
      intro i j a p p' t t' m m' hp₀ h hs hp hp' hd
      rw [dotW, dotW, cupW, cupW, Linear.comp_smul, Linear.smul_comp,
        ← hF.dot_cup hp₀ h hs hp hp' hd]
      by_cases h0 : F.dot m hp hd = 0
      · rw [h0, Limits.zero_comp, smul_zero, smul_zero]
      · rw [hγR hp hd i h0]
    case cap_dot =>
      intro i j a p p' t t' m m' hp₀ h hs hp hp' hd
      rw [dotW, dotW, capW, capW, Linear.comp_smul, Linear.smul_comp,
        ← hF.cap_dot hp₀ h hs hp hp' hd]
      by_cases h0 : F.dot m hp hd = 0
      · rw [h0, Limits.comp_zero, smul_zero, smul_zero]
      · rw [hγR hp hd i h0]
    case neck =>
      intro i a t t' m m' h hs hd h₁ h₂
      obtain ⟨α, β, e⟩ := hF.neck h hs hd h₁ h₂
      refine ⟨α, β, ?_⟩
      rw [dotW, dotW, cupW, cupW, capW, capW, e]
      simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, Units.mul_inv, mul_one]
    case cup_cup =>
      intro i a c c' t m m₁ m₃ hc₀ hac ha hc hs ha' hc' hs'
      simp only [cupW]
      exact exists_unit_smul_comp (hF.cup_cup t hc₀ hac ha hc hs ha' hc' hs') _ _ _ _
    case cup_cap =>
      intro i a c c' t m m₁ m₃ hc₀ hac ha hc hs ha' hc' hs'
      simp only [cupW, capW]
      exact exists_unit_smul_comp (hF.cup_cap t hc₀ hac ha hc hs ha' hc' hs') _ _ _ _
    case cap_cup =>
      intro i a c c' t m m₁ m₃ hc₀ hac ha hc hs ha' hc' hs'
      simp only [cupW, capW]
      exact exists_unit_smul_comp (hF.cap_cup t hc₀ hac ha hc hs ha' hc' hs') _ _ _ _
    case cap_cap =>
      intro i a c c' t m m₁ m₃ hc₀ hac ha hc hs ha' hc' hs'
      simp only [capW]
      exact exists_unit_smul_comp (hF.cap_cap t hc₀ hac ha hc hs ha' hc' hs') _ _ _ _
    case cup_cup_comm =>
      intro i j a c t m m₁ m₂ m₃ hij ha hc hi hj ha' hc' hi' hj'
      simp only [cupW]
      exact exists_unit_smul_comp (hF.cup_cup_comm t hij ha hc hi hj ha' hc' hi' hj') _ _ _ _
    case cup_cap_comm =>
      intro i j a c t m m₁ m₂ m₃ hij ha hc hi hj ha' hc' hi' hj'
      simp only [cupW, capW]
      exact exists_unit_smul_comp (hF.cup_cap_comm t hij ha hc hi hj ha' hc' hi' hj') _ _ _ _
    case cap_cap_comm =>
      intro i j a c t m m₁ m₂ m₃ hij ha hc hi hj ha' hc' hi' hj'
      simp only [capW]
      exact exists_unit_smul_comp (hF.cap_cap_comm t hij ha hc hi hj ha' hc' hi' hj') _ _ _ _
  refine G.isExact fun {i j a c t m m₁ m₂ m₃} hij ha hc hi hj ha' hc' hi' hj' => ?_
  simp only [cupW, Linear.smul_comp, Linear.comp_smul, smul_smul]
  by_cases hne : 𝟙 (F.obj t m) = 0
  · rw [← Category.id_comp (F.cup t ha hi), ← Category.id_comp (F.cup t hc hj), hne]
    simp
  rw [hF.squareUnit_spec hij ha hc hi hj ha' hc' hi' hj', smul_smul]
  refine congrArg (· • _) ?_
  simp only [← Units.val_mul]
  refine congrArg Units.val (Eq.trans ?_ ((hγ hi hj hne).trans (mul_comm _ _)))
  ac_rfl

end GenFamily.IsNormalised

end FoamCat
