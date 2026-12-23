/-
The last stage of a scan is an integer matrix.
-/
import Canon.Lemmas.Khovanov.ColourScan.Stage

/-!
# The last stage of a scan

When every crossing is scanned and every point is dead, a chain of a generator is a number and the
differential is a matrix of integers, divided by the denominator.  Checks on these numbers say
whether a graded piece has a generator, a class, or a long differential.

* `KhovanovB.ColourScan.Stage.lastOK`: the check of a last stage.
* `KhovanovB.ColourScan.Stage.complex_le_of_noGenAt`: a graded piece without generators.
* `KhovanovB.ColourScan.Stage.exists_class_of_classAt`: a graded piece with a class.
* `KhovanovB.ColourScan.Stage.exists_shift_of_shiftAt`: a long differential.
-/

namespace KhovanovB

namespace ColourScan

open ColourCycle Diagram Equiv

/-- The number of a coefficient at the colouring `false`, for an even number of saddles. -/
def numberOf (E : Coefficient) : ℤ :=
  2 ^ (E.flips.length / 2) * (E.terms.map Prod.fst).sum

/-- The number of the entries from one generator to another. -/
def Stage.entryNumber (T : Stage) (g g' : ℕ) : ℤ :=
  ((T.gen g).out.map fun e => Bool.rec 0 (numberOf e.2) (Nat.beq e.1 g')).sum

/-- The check of a last stage on `N` points: all crossings are scanned, all points are dead, the
moves of each generator undo the table and entries have an even number of saddles. -/
def Stage.lastOK (T : Stage) (N n : ℕ) (t₀ : List (ℕ × ℕ)) : Bool :=
  Nat.beq T.pos n && Nat.beq N (2 * n) && !(T.delta == 0) &&
    (List.range N).all (fun x => T.dead.any (Nat.beq x)) &&
    (List.range T.size).all fun g =>
      pairsBelow N (T.gen g).moves &&
        (List.range N).all (fun x => Nat.beq (follow t₀ (swaps (T.gen g).moves x)) x) &&
        allOf (fun e => Nat.beq (Nat.mod e.2.flips.length 2) 0) (T.gen g).out

/-- The check that no generator has the height `h` and the degree `p`. -/
def Stage.noGenAt (T : Stage) (h : ℕ) (p : ℤ) : Bool :=
  (List.range T.size).all fun g => !(Nat.beq (T.gen g).height h && decide ((T.gen g).deg = p))

/-- The check that the nonzero entries of a generator go to the height `h` and a degree at
least `q`. -/
def Stage.outBelow (T : Stage) (g h : ℕ) (q : ℤ) : Bool :=
  allOf (fun e => decide (numberOf e.2 = 0) || (Nat.blt e.1 T.size &&
    Nat.beq (T.gen e.1).height h && decide (q ≤ (T.gen e.1).deg))) (T.gen g).out

/-- The check that the generator `g` has the height `h` and the degree `p`, leaves its degree and
is reached by nothing of its degree or higher. -/
def Stage.classAt (T : Stage) (g h : ℕ) (p : ℤ) : Bool :=
  Nat.blt g T.size && Nat.beq (T.gen g).height h && decide ((T.gen g).deg = p) &&
    T.outBelow g (h + 1) (p + 1) &&
    (List.range T.size).all fun j => !(Nat.beq ((T.gen j).height + 1) h &&
      decide (p ≤ (T.gen j).deg)) || decide (T.entryNumber j g = 0)

/-- A functional given by weights, on the boundary of a generator. -/
def Stage.pairing (T : Stage) (φ : List (ℕ × ℤ)) (j : ℕ) : ℤ :=
  (φ.map fun t => t.2 * T.entryNumber j t.1).sum

/-- The check that the boundary of the generator `g` of height `h` and degree `p` starts in degree
`p + 8`, where the functional `φ` tells it from the boundaries of later degrees. -/
def Stage.shiftAt (T : Stage) (φ : List (ℕ × ℤ)) (g h : ℕ) (p : ℤ) : Bool :=
  Nat.blt g T.size && Nat.beq (T.gen g).height h && decide ((T.gen g).deg = p) &&
    T.outBelow g (h + 1) (p + 8) &&
    allOf (fun t => decide ((T.gen t.1).deg ≤ p + 8)) φ &&
    !(decide (T.pairing φ g = 0)) &&
    (List.range T.size).all fun j => !(Nat.beq (T.gen j).height h &&
      decide (p + 1 ≤ (T.gen j).deg)) || decide (T.pairing φ j = 0)

variable {N : ℕ}

/-- The colouring `false`. -/
def allFalse (N : ℕ) : Fin N → Bool := fun _ => false

/-- The value of a chain of a last stage at a generator. -/
def valueAt (w : Chain N) (g : ℕ) : ℂ := w g (fun _ => false) (allFalse N)

/-- The chain that is `1` at a generator. -/
noncomputable def basisChain (N g : ℕ) : Chain N :=
  open Classical in
  fun g' s κ => if g' = g ∧ s = (fun _ => false) ∧ κ = allFalse N then 1 else 0

/-- The only admissible state with nothing left to smooth. -/
theorem admissible_self_iff {n : ℕ} {s : ℕ → Bool} :
    Admissible n n s ↔ s = fun _ => false := by
  refine ⟨fun h => funext fun c => ?_, ?_⟩
  · cases hc : s c
    · rfl
    · obtain ⟨h1, h2⟩ := h c hc
      omega
  · rintro rfl c hc
    exact absurd hc Bool.false_ne_true

variable [NeZero N]

/-- The value of a coefficient with an even number of saddles at the colouring `false`. -/
theorem value_allFalse {E : Coefficient} (h : E.flips.length % 2 = 0) :
    E.value (onNumbers (allFalse N)) = (numberOf E : ℂ) := by
  obtain ⟨k, hk⟩ : ∃ k, E.flips.length = 2 * k := ⟨E.flips.length / 2, by omega⟩
  have hsq : root false * root false = 2 := by simp [root_mul_root, LeeCube.sg]
  have hflips : (E.flips.map (pairValue (onNumbers (allFalse N)))).prod = (2 : ℂ) ^ k := by
    rw [show pairValue (onNumbers (allFalse N)) = fun _ => root false from
      funext fun q => by simp [pairValue, onNumbers, allFalse], List.map_const', hk,
      List.prod_replicate, pow_mul, sq, hsq]
  have hterms : (E.terms.map fun t => (t.1 : ℂ) * monValue (onNumbers (allFalse N)) t.2).sum =
      (((E.terms.map Prod.fst).sum : ℤ) : ℂ) := by
    induction E.terms with
    | nil => simp
    | cons t ts ih =>
      have hm : monValue (onNumbers (allFalse N)) t.2 = 1 := by
        refine List.prod_eq_one fun x hx => ?_
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
        simp [onNumbers, allFalse, LeeCube.sg]
      simp [ih, hm]
  rw [Coefficient.value, hflips, hterms, numberOf, hk, Nat.mul_div_cancel_left k two_pos]
  push_cast
  ring

omit [NeZero N] in
/-- With all points dead and every point a circle the chains of a degree at most `0` are the
multiples of the colouring `false`, and there are none of a positive degree. -/
theorem mem_rfil_univ {M : ℤ} {v : (Fin N → Bool) → ℂ} :
    v ∈ RFil Finset.univ (1 : Perm (Fin N)) M ↔
      ∀ κ, v κ ≠ 0 → κ = allFalse N ∧ M ≤ 0 := by
  have hN : (numCycles (1 : Perm (Fin N)) : ℤ) = N := by
    rw [numCycles_eq_natCard, Perm.card_cycles_one]
    simp
  constructor
  · intro hv κ hκ
    refine rfil_induction (p := fun v => v κ ≠ 0 → κ = allFalse N ∧ M ≤ 0)
      (fun S hS hne => ?_) (fun hne => absurd rfl hne)
      (fun u w hu hw hne => by_cases (fun h0 : u κ = 0 => hw (by simpa [h0] using hne)) hu)
      (fun c u hu hne => hu (right_ne_zero_of_mul hne)) hv hκ
    rw [Finset.card_univ, Fintype.card_fin, hN] at hS
    refine ⟨funext fun x => ?_, by omega⟩
    by_contra hx
    exact hne (by
      rw [term, restrict_apply, if_neg fun hall => hx (hall x (Finset.mem_univ x))])
  · intro hv
    by_cases hM : M ≤ 0
    · have hbase : term Finset.univ (1 : Perm (Fin N)) [] (allFalse N) ≠ 0 := by
        rw [term, restrict_apply,
          if_pos (c := ∀ x ∈ Finset.univ, allFalse N x = false) fun _ _ => rfl,
          Set.indicator_of_mem (show allFalse N ∈ {κ | Invariant (1 : Perm (Fin N)) κ} from
            fun _ => rfl)]
        exact div_ne_zero (by simp [mon]) (cycleRoot_ne_zero _ _)
      have he : v = (v (allFalse N) / term Finset.univ (1 : Perm (Fin N)) [] (allFalse N)) •
          term Finset.univ (1 : Perm (Fin N)) [] := by
        funext κ
        by_cases hκ : κ = allFalse N
        · rw [hκ, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hbase]
        · have h1 : term Finset.univ (1 : Perm (Fin N)) [] κ = 0 := by
            rw [term, restrict_apply,
              if_neg fun hall => hκ (funext fun x => hall x (Finset.mem_univ x))]
          rw [Pi.smul_apply, h1, smul_zero]
          by_contra h0
          exact hκ (hv κ h0).1
      rw [he]
      refine Submodule.smul_mem _ _ (term_mem ?_)
      rw [Finset.card_univ, Fintype.card_fin, hN]
      simp only [List.length_nil]
      omega
    · rw [show v = 0 from funext fun κ => by_contra fun h0 => hM (hv κ h0).2]
      exact Submodule.zero_mem _

variable {n : ℕ} {π : (ℕ → Bool) → Perm (Fin N)} {t₀ : List (ℕ × ℕ)} {T : Stage}

/-- What a checked last stage satisfies. -/
theorem Stage.of_lastOK (hπ : IsSetting n t₀ π) (hlast : T.lastOK N n t₀ = true) :
    T.pos = n ∧ T.delta ≠ 0 ∧ T.deadSet N = Finset.univ ∧
      (∀ g < T.size, T.perm π g (fun _ => false) = 1) ∧
      ∀ g < T.size, ∀ e ∈ (T.gen g).out, e.2.flips.length % 2 = 0 := by
  simp only [Stage.lastOK, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    Nat.beq_eq, allOf_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hlast
  obtain ⟨⟨⟨⟨hpos, hN⟩, hdelta⟩, hdead⟩, hgen⟩ := hlast
  refine ⟨hpos, hdelta, Finset.eq_univ_iff_forall.2 fun z => ?_, fun g hg => ?_,
    fun g hg => (hgen g hg).2⟩
  · obtain ⟨x, hx, rfl⟩ := hdead z.val z.isLt
    rw [Stage.deadSet, List.mem_toFinset, List.mem_map]
    exact ⟨z.val, hx, Fin.ext (Nat.mod_eq_of_lt z.isLt)⟩
  · obtain ⟨⟨hmoves, hfix⟩, -⟩ := hgen g hg
    have hlt := of_pairsBelow hmoves
    refine Equiv.ext fun z => ?_
    obtain ⟨x, hx, rfl⟩ : ∃ x, x < N ∧ point N x = z :=
      ⟨z.val, z.isLt, Fin.ext (Nat.mod_eq_of_lt z.isLt)⟩
    have h1 := swapsPerm_point (fun q hq => ⟨(hlt q hq).1, (hlt q hq).2.1⟩) hx
    rw [Stage.perm, Perm.mul_apply, h1.1, hπ.table _ _ (by omega) rfl, hfix x hx, Perm.one_apply]

/-- The chains of a last stage: values at generators of the height and a degree at least that of
the filtration, at the colouring `false`. -/
theorem Stage.mem_complex_last (hπ : IsSetting n t₀ π) (hlast : T.lastOK N n t₀ = true)
    {h p : ℤ} {w : Chain N} :
    w ∈ T.complex n π h p ↔ ∀ g s κ, w g s κ ≠ 0 →
      g < T.size ∧ s = (fun _ => false) ∧ κ = allFalse N ∧ ((T.gen g).height : ℤ) = h ∧
        p ≤ (T.gen g).deg := by
  obtain ⟨hpos, -, hdead, hperm, -⟩ := Stage.of_lastOK hπ hlast
  have hones : ∀ s, ones n T.pos s = 0 := fun s => by simp [ones, tail, hpos]
  have hplace : ∀ g s, T.InPlace n h g s ↔
      g < T.size ∧ s = (fun _ => false) ∧ ((T.gen g).height : ℤ) = h := fun g s => by
    rw [Stage.InPlace, hones, hpos, admissible_self_iff, Nat.cast_zero, add_zero]
  rw [Stage.mem_complex]
  refine forall₂_congr fun g s => ?_
  rw [hplace, hones, hdead, Nat.cast_zero, sub_zero]
  constructor
  · rintro ⟨hin, hout⟩ κ hne
    by_cases hc : g < T.size ∧ s = (fun _ => false) ∧ ((T.gen g).height : ℤ) = h
    · have hmem := hin hc
      obtain ⟨hg, rfl, hh⟩ := hc
      rw [hperm g hg, mem_rfil_univ] at hmem
      obtain ⟨h1, h2⟩ := hmem κ hne
      exact ⟨hg, rfl, h1, hh, by omega⟩
    · exact absurd (congrFun (hout hc) κ) hne
  · intro hw
    refine ⟨fun hc => ?_, fun hc => funext fun κ => by_contra fun hne => ?_⟩
    · obtain ⟨hg, rfl, -⟩ := hc
      rw [hperm g hg, mem_rfil_univ]
      exact fun κ hne => ⟨(hw κ hne).2.2.1, by have := (hw κ hne).2.2.2.2; omega⟩
    · exact hc ⟨(hw κ hne).1, (hw κ hne).2.1, (hw κ hne).2.2.2.1⟩

/-- A value at a generator of a lower degree vanishes. -/
theorem Stage.valueAt_eq_zero (hπ : IsSetting n t₀ π) (hlast : T.lastOK N n t₀ = true)
    {h p : ℤ} {w : Chain N} (hw : w ∈ T.complex n π h p) {g : ℕ} (hg : (T.gen g).deg < p) :
    valueAt w g = 0 := by
  by_contra hne
  exact absurd ((Stage.mem_complex_last hπ hlast).1 hw g _ _ hne).2.2.2.2 (by omega)

/-- **The differential of a last stage is its matrix.** -/
theorem Stage.valueAt_diff (hπ : IsSetting n t₀ π) (hlast : T.lastOK N n t₀ = true)
    (w : Chain N) (g' : ℕ) : valueAt (T.diff n w) g' =
      (T.delta : ℂ)⁻¹ * ∑ g ∈ Finset.range T.size, (T.entryNumber g g' : ℂ) * valueAt w g := by
  obtain ⟨hpos, -, -, -, heven⟩ := Stage.of_lastOK hπ hlast
  simp only [valueAt, Stage.diff, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Stage.inner, Stage.outer, LinearMap.coe_mk, AddHom.coe_mk, tail,
    hpos, Nat.sub_self, List.range'_zero, edgeSum, mul_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [Stage.entryNumber]
  have h0 := heven g (Finset.mem_range.1 hg)
  revert h0
  generalize (T.gen g).out = l
  intro h0
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.forall_mem_cons] at h0
    simp only [List.map_cons, List.sum_cons, ih h0.2, Int.cast_add, add_mul]
    congr 1
    by_cases he : e.1 = g'
    · simp [he, value_allFalse h0.1]
    · have hb : Nat.beq e.1 g' = false := by simpa [← Bool.not_eq_true, Nat.beq_eq] using he
      simp [he, hb]

omit [NeZero N] in
/-- The value of the chain that is `1` at a generator. -/
theorem valueAt_basisChain (g j : ℕ) :
    valueAt (basisChain N g) j = if j = g then 1 else 0 := by
  simp [valueAt, basisChain]

/-- The chain that is `1` at a generator lies in its place. -/
theorem Stage.basisChain_mem (hπ : IsSetting n t₀ π) (hlast : T.lastOK N n t₀ = true) {g : ℕ}
    (hg : g < T.size) :
    basisChain N g ∈ T.complex n π (T.gen g).height (T.gen g).deg := by
  rw [Stage.mem_complex_last hπ hlast]
  intro g' s κ hne
  simp only [basisChain, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hne
  obtain ⟨rfl, rfl, rfl⟩ := hne
  exact ⟨hg, rfl, rfl, rfl, le_rfl⟩

/-- The boundary of the chain at a generator lies where its nonzero entries go. -/
theorem Stage.diff_basisChain_mem (hπ : IsSetting n t₀ π) (hlast : T.lastOK N n t₀ = true)
    {g h : ℕ} (hg : g < T.size) {q : ℤ} (hout : T.outBelow g h q = true) :
    T.diff n (basisChain N g) ∈ T.complex n π h q := by
  obtain ⟨hpos, -, -, -, -⟩ := Stage.of_lastOK hπ hlast
  rw [Stage.mem_complex_last hπ hlast]
  intro g' s κ hne
  have hd : T.diff n (basisChain N g) g' s κ = (T.delta : ℂ)⁻¹ *
      ∑ j ∈ Finset.range T.size, ((T.gen j).out.map fun e =>
        if e.1 = g' then e.2.value (onNumbers κ) * basisChain N g j s κ else 0).sum := by
    simp [Stage.diff, Stage.inner, Stage.outer, tail, hpos, edgeSum]
  have hzero : ∀ (hsκ : ¬ (s = (fun _ => false) ∧ κ = allFalse N)) (j : ℕ),
      basisChain N g j s κ = 0 := fun hsκ j => if_neg fun hc => hsκ hc.2
  by_cases hsκ : s = (fun _ => false) ∧ κ = allFalse N
  swap
  · exact absurd (by simp [hd, hzero hsκ]) hne
  obtain ⟨rfl, rfl⟩ := hsκ
  change valueAt (T.diff n (basisChain N g)) g' ≠ 0 at hne
  simp only [Stage.valueAt_diff hπ hlast, valueAt_basisChain, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_range, hg, if_true, mul_ne_zero_iff, Int.cast_ne_zero] at hne
  obtain ⟨x, hx, hx0⟩ := List.exists_mem_ne_zero_of_sum_ne_zero hne.2
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  cases hb : Nat.beq e.1 g'
  · simp [hb] at hx0
  obtain rfl : e.1 = g' := Nat.eq_of_beq_eq_true hb
  simp only [hb] at hx0
  have hcheck := allOf_eq_true.1 hout e he
  simp only [Bool.or_eq_true, decide_eq_true_eq, hx0, false_or, Bool.and_eq_true, Nat.blt_eq,
    Nat.beq_eq] at hcheck
  exact ⟨hcheck.1.1, rfl, rfl, by exact_mod_cast hcheck.1.2, hcheck.2⟩

/-- **A graded piece without generators.** -/
theorem Stage.complex_le_of_noGenAt (hπ : IsSetting n t₀ π) (hlast : T.lastOK N n t₀ = true)
    {h : ℕ} {p : ℤ} (hno : T.noGenAt h p = true) :
    T.complex n π h p ≤ T.complex n π h (p + 1) := by
  intro w hw
  rw [Stage.mem_complex_last hπ hlast] at hw ⊢
  intro g s κ hne
  obtain ⟨hg, h1, h2, h3, h4⟩ := hw g s κ hne
  simp only [Stage.noGenAt, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    ← Bool.not_eq_true, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq, not_and] at hno
  have := hno g hg (by exact_mod_cast h3)
  exact ⟨hg, h1, h2, h3, by omega⟩

/-- **A graded piece with a class.** -/
theorem Stage.exists_class_of_classAt (hπ : IsSetting n t₀ π) (hlast : T.lastOK N n t₀ = true)
    {g h : ℕ} {p : ℤ} (hclass : T.classAt g h p = true) :
    ∃ v ∈ T.complex n π h p, T.diff n v ∈ T.complex n π (h + 1) (p + 1) ∧
      ∀ w ∈ T.complex n π (h - 1) p, v - T.diff n w ∉ T.complex n π h (p + 1) := by
  simp only [Stage.classAt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, List.all_eq_true, List.mem_range, Nat.blt_eq, Nat.beq_eq,
    decide_eq_true_eq] at hclass
  obtain ⟨⟨⟨⟨hg, rfl⟩, rfl⟩, hout⟩, hin⟩ := hclass
  have hd := T.diff_basisChain_mem hπ hlast hg hout
  rw [Nat.cast_add, Nat.cast_one] at hd
  refine ⟨_, T.basisChain_mem hπ hlast hg, hd, fun w hw hmem => ?_⟩
  have h0 := T.valueAt_eq_zero hπ hlast hmem (g := g) (by omega)
  have h1 : valueAt (T.diff n w) g = 0 := by
    rw [T.valueAt_diff hπ hlast, Finset.sum_eq_zero, mul_zero]
    intro j hj
    by_cases hv : valueAt w j = 0
    · rw [hv, mul_zero]
    obtain ⟨-, -, -, hj1, hj2⟩ := (Stage.mem_complex_last hπ hlast).1 hw j _ _ hv
    rcases hin j (Finset.mem_range.1 hj) with hno | he
    · exact absurd ⟨by omega, hj2⟩ hno
    · simp [he]
  have h2 : valueAt (basisChain N g - T.diff n w) g =
      valueAt (basisChain N g) g - valueAt (T.diff n w) g := rfl
  rw [h2, h1, valueAt_basisChain, if_pos rfl, sub_zero] at h0
  exact one_ne_zero h0

/-- **A long differential.** -/
theorem Stage.exists_shift_of_shiftAt (hπ : IsSetting n t₀ π) (hlast : T.lastOK N n t₀ = true)
    {φ : List (ℕ × ℤ)} {g h : ℕ} {p : ℤ} (hshift : T.shiftAt φ g h p = true) :
    ∃ v ∈ T.complex n π h p, T.diff n v ∈ T.complex n π (h + 1) (p + 8) ∧
      ∀ w ∈ T.complex n π h (p + 1),
        T.diff n v - T.diff n w ∉ T.complex n π (h + 1) (p + 9) := by
  simp only [Stage.shiftAt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, List.all_eq_true, List.mem_range, Nat.blt_eq, Nat.beq_eq,
    decide_eq_true_eq, allOf_eq_true] at hshift
  obtain ⟨⟨⟨⟨⟨⟨hg, rfl⟩, rfl⟩, hout⟩, hφ⟩, hne⟩, hker⟩ := hshift
  have hd := T.diff_basisChain_mem hπ hlast hg hout
  rw [Nat.cast_add, Nat.cast_one] at hd
  refine ⟨_, T.basisChain_mem hπ hlast hg, hd, fun w hw hmem => ?_⟩
  obtain ⟨-, hdelta, -, -, -⟩ := Stage.of_lastOK hπ hlast
  -- the functional on a boundary
  have hfun : ∀ u : Chain N, (φ.map fun t => (t.2 : ℂ) * valueAt (T.diff n u) t.1).sum =
      (T.delta : ℂ)⁻¹ * ∑ j ∈ Finset.range T.size, (T.pairing φ j : ℂ) * valueAt u j := by
    intro u
    simp only [Stage.pairing]
    clear hφ hne hker
    induction φ with
    | nil => simp
    | cons t φ ih =>
      rw [List.map_cons, List.sum_cons, ih, T.valueAt_diff hπ hlast]
      simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, add_mul,
        Finset.sum_add_distrib, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
  have hlow : (φ.map fun t => (t.2 : ℂ) * valueAt (T.diff n (basisChain N g) - T.diff n w) t.1) =
      φ.map fun _ => (0 : ℂ) := List.map_congr_left fun t ht => by
    rw [T.valueAt_eq_zero hπ hlast hmem (g := t.1) (by have := hφ t ht; omega), mul_zero]
  have hsum := congrArg List.sum hlow
  rw [← map_sub, hfun] at hsum
  have hval : ∀ j, valueAt (basisChain N g - w) j = valueAt (basisChain N g) j - valueAt w j :=
    fun _ => rfl
  simp only [hval, valueAt_basisChain, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_range, hg, if_true, List.map_const',
    List.sum_replicate, smul_zero] at hsum
  rw [Finset.sum_eq_zero (f := fun j => (T.pairing φ j : ℂ) * valueAt w j) fun j hj => ?_,
    mul_zero, sub_zero, mul_eq_zero, inv_eq_zero] at hsum
  · exact hsum.elim (Int.cast_ne_zero.2 hdelta) (Int.cast_ne_zero.2 hne)
  by_cases hv : valueAt w j = 0
  · rw [hv, mul_zero]
  obtain ⟨-, -, -, hj1, hj2⟩ := (Stage.mem_complex_last hπ hlast).1 hw j _ _ hv
  rcases hker j (Finset.mem_range.1 hj) with hno | he
  · exact absurd ⟨by omega, hj2⟩ hno
  · simp [he]

end ColourScan

end KhovanovB
