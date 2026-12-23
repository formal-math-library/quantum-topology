/-
Left orders of filled pairs of pants times the circle.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeOrderRest
import Canon.Lemmas.FurtherProofs.GraphManifold.FilledOrders
import Canon.Lemmas.FurtherProofs.GraphManifold.Realisation
import Canon.Lemmas.FurtherProofs.GraphManifold.TorusAmalgam
import Mathlib.GroupTheory.NoncommCoprod

/-!
# Left orders of the pieces of graph manifolds

Solid tori are glued to some of the boundary tori of a pair of pants times the circle.  If the
slopes of the three tori fit together, the left orders of each free torus with the given slope
extend to the group of the piece, in such a way that the conjugates of all free tori have the given
slopes.

If no slope is the fibre, the group acts on the line so that the fibre is the translation by one,
and the translation numbers of the boundary circles are the slopes.  The elements are ordered by the
motion of a point that is fixed by the elements on the line of one of the tori, so that the order on
this line can be prescribed.  If two of the slopes are the fibre, the elements are compared by two
real functionals, one after the other.

## Main definitions

* `GraphManifold.valueCone`: the order that compares by the values of a function first.

## Main results

* `GraphManifold.IsFilled.exists_monoidHom`: the homomorphisms of the group of a piece.
* `GraphManifold.IsFilled.hasExtension`: the extension of orders.
-/

open Group Function CircleDeg1Lift
open scoped OnePoint Pointwise

noncomputable section

namespace FurtherProofs.GraphManifold

/-! ### Positive cones -/

section Cone

variable {G : Type*} [Group G] {P K : Set G}

/-- The signs of sets are kept when the order is reversed. -/
theorem HasSign.inv (h : HasSign P K) : HasSign P⁻¹ K := by
  rcases h with h | h
  · exact .inr fun k hk => by simpa using h hk
  · exact .inl h

/-- The sign of a power. -/
theorem zpow_mem_cone_iff (hP : IsPositiveCone P) (w : G) (n : ℤ) :
    w ^ n ∈ P ↔ 0 < n ∧ w ∈ P ∨ n < 0 ∧ w⁻¹ ∈ P := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  have hpow : ∀ g ∈ P, ∀ m : ℕ, 0 < m → g ^ m ∈ P := fun g hg m hm =>
    Nat.le_induction (by simpa) (fun k _ hk => by rw [pow_succ]; exact h1 _ hk _ hg) m hm
  have key : ∀ g : G, ∀ m : ℕ, 0 < m → (g ^ m ∈ P ↔ g ∈ P) := fun g m hm => by
    refine ⟨fun h => ?_, fun h => hpow g h m hm⟩
    rcases h4 g with rfl | h5 | h5
    · rw [one_pow] at h
      exact absurd h h2
    · exact h5
    · have := h3 _ (hpow _ h5 m hm)
      rw [inv_pow, inv_inv] at this
      exact absurd h this
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -m := ⟨n.natAbs, by omega⟩
    have hm : 0 < m := by omega
    rw [zpow_neg, ← inv_zpow, zpow_natCast, key _ _ hm]
    simp [hm]
  · simp [h2]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.natAbs, by omega⟩
    have hm : 0 < m := by omega
    rw [zpow_natCast, key _ _ hm]
    simp [hm]

/-- The positive elements for the order that compares by the values of the function `φ` first, and
by the positive cone `P` when they are equal. -/
def valueCone (φ : G → ℝ) (P : Set G) : Set G :=
  {g | φ 1 < φ g ∨ φ g = φ 1 ∧ g ∈ P}

/-- If multiplication from the left keeps the order of the values, this is a positive cone. -/
theorem isPositiveCone_valueCone {φ : G → ℝ} (hφ : ∀ a b b', φ b < φ b' → φ (a * b) < φ (a * b'))
    (hP : IsPositiveCone P) : IsPositiveCone (valueCone φ P) := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  have hφ' : ∀ a b b', φ b = φ b' → φ (a * b) = φ (a * b') := fun a b b' h => by
    rcases lt_trichotomy (φ (a * b)) (φ (a * b')) with h5 | h5 | h5
    · have := hφ a⁻¹ _ _ h5
      simp [h] at this
    · exact h5
    · have := hφ a⁻¹ _ _ h5
      simp [h] at this
  refine ⟨?_, ?_, ?_, fun g => ?_⟩
  · rintro a ha b (hb | ⟨hb, hb'⟩)
    · have h5 := hφ a 1 b hb
      rw [mul_one] at h5
      exact .inl ((ha.elim (·.le) (·.1.ge)).trans_lt h5)
    · have h5 := hφ' a b 1 hb
      rw [mul_one] at h5
      rcases ha with ha | ⟨ha, ha'⟩
      · exact .inl (h5 ▸ ha)
      · exact .inr ⟨h5.trans ha, h1 _ ha' _ hb'⟩
  · rintro (h | ⟨-, h⟩)
    · exact h.false
    · exact h2 h
  · rintro g hg (h | ⟨h, h'⟩)
    · have h5 := hφ g _ _ h
      rw [mul_one, mul_inv_cancel] at h5
      rcases hg with hg | hg
      · exact h5.not_gt hg
      · exact h5.ne hg.1
    · have h5 := hφ' g _ _ h
      rw [mul_one, mul_inv_cancel] at h5
      rcases hg with hg | hg
      · exact hg.ne h5
      · exact h3 _ hg.2 h'
  · rcases lt_trichotomy (φ g) (φ 1) with h | h | h
    · have h5 := hφ g⁻¹ _ _ h
      rw [mul_one, inv_mul_cancel] at h5
      exact .inr (.inr (.inl h5))
    · have h5 := hφ' g⁻¹ _ _ h
      rw [mul_one, inv_mul_cancel] at h5
      exact (h4 g).imp_right (Or.imp (fun h6 => .inr ⟨h, h6⟩) fun h6 => .inr ⟨h5.symm, h6⟩)
    · exact .inr (.inl (.inl h))

end Cone

/-! ### Lines in the group of a torus -/

/-- The functional of a slope at a power. -/
theorem slopeForm_pow (s : OnePoint ℝ) (v : Lattice) (n : ℕ) :
    slopeForm s (v ^ n).toAdd = n * slopeForm s v.toAdd := by
  induction n with
  | zero => simpa using slopeForm_add s 0 0
  | succ n ih =>
    rw [pow_succ, toAdd_mul, slopeForm_add, ih]
    push_cast
    ring

/-- The elements on a line are the powers of one of them. -/
theorem exists_forall_eq_zpow (s : OnePoint ℝ) : ∃ w : Lattice, slopeForm s w.toAdd = 0 ∧
    ∀ v : Lattice, slopeForm s v.toAdd = 0 → ∃ n : ℤ, v = w ^ n := by
  let L : Subgroup Lattice :=
    { carrier := {v | slopeForm s v.toAdd = 0}
      mul_mem' := fun {a b} ha hb => by
        rw [Set.mem_ofPred_eq] at *
        rw [toAdd_mul, slopeForm_add, ha, hb, add_zero]
      one_mem' := by simpa using slopeForm_add s 0 0
      inv_mem' := fun {a} ha => by
        rw [Set.mem_ofPred_eq] at *
        rw [toAdd_inv, slopeForm_neg, ha, neg_zero] }
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, ∀ v ∈ L, v.toAdd i = 0 → v = 1 := by
    induction s using OnePoint.rec with
    | infty =>
      refine ⟨1, fun v hv h => ?_⟩
      have h0 : v.toAdd 0 = 0 := by exact_mod_cast (show (v.toAdd 0 : ℝ) = 0 from hv)
      exact Multiplicative.toAdd.injective (funext fun j => by fin_cases j <;> simpa)
    | coe t =>
      refine ⟨0, fun v hv h => ?_⟩
      have h0 : v.toAdd 1 = 0 := by
        have := (show (v.toAdd 0 * t + v.toAdd 1 : ℝ) = 0 from hv)
        rw [h] at this
        simpa using this
      exact Multiplicative.toAdd.injective (funext fun j => by fin_cases j <;> simpa)
  let g : L →* Multiplicative ℤ :=
    { toFun := fun v => .ofAdd (v.1.toAdd i)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hg : Injective g := (injective_iff_map_eq_one g).2 fun v hv =>
    Subtype.ext (hi v v.2 (congrArg Multiplicative.toAdd hv))
  have := isCyclic_of_injective g hg
  obtain ⟨w, hw⟩ := IsCyclic.exists_generator (α := L)
  refine ⟨w, w.2, fun v hv => ?_⟩
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hw ⟨v, hv⟩)
  exact ⟨n, by rw [← Subgroup.coe_zpow, hn]⟩

/-! ### Extension of orders -/

section Extension

variable {V : Type*} [Group V] {P : Set Lattice} {ψ : Lattice →* V} {s : OnePoint ℝ} {R : Set V}

/-- The trace on a torus of an order that compares by the values of a function first. -/
theorem preimage_valueCone {φ : V → ℝ} (hφ : ∀ a b b', φ b < φ b' → φ (a * b) < φ (a * b'))
    (hP : IsPositiveCone P) (hs : side s ⊆ P) (hup : ∀ v ∈ side s, φ 1 < φ (ψ v))
    (hline : ∀ v : Lattice, slopeForm s v.toAdd = 0 → φ (ψ v) = φ 1)
    (hR : ∀ v : Lattice, slopeForm s v.toAdd = 0 → (ψ v ∈ R ↔ v ∈ P)) :
    ψ ⁻¹' valueCone φ R = P := by
  ext v
  rcases lt_trichotomy (slopeForm s v.toAdd) 0 with h | h | h
  · have h1 : v⁻¹ ∈ side s := by rwa [mem_side_iff, toAdd_inv, slopeForm_neg, neg_pos]
    have h2 := hφ (ψ v) _ _ (hup _ h1)
    rw [mul_one, ← map_mul, mul_inv_cancel, map_one] at h2
    refine iff_of_false ?_ fun h3 => hP.2.2.1 _ h3 (hs h1)
    rintro (h3 | h3)
    · exact h3.not_gt h2
    · exact h2.ne h3.1
  · rw [← hR v h]
    refine ⟨?_, fun h3 => .inr ⟨hline v h, h3⟩⟩
    rintro (h3 | h3)
    · exact absurd (hline v h) h3.ne'
    · exact h3.2
  · rw [← mem_side_iff] at h
    exact iff_of_true (.inl (hup v h)) (hs h)

/-- An order or its reverse has the given signs on a line of a torus. -/
theorem exists_cone_line (hR : IsPositiveCone R) (hP : IsPositiveCone P) (hψ : Injective ψ)
    (s : OnePoint ℝ) : ∃ R' : Set V, (R' = R ∨ R' = R⁻¹) ∧
      ∀ v : Lattice, slopeForm s v.toAdd = 0 → (ψ v ∈ R' ↔ v ∈ P) := by
  obtain ⟨w, -, hw⟩ := exists_forall_eq_zpow s
  obtain ⟨R', h, h1, h2⟩ : ∃ R' : Set V, (R' = R ∨ R' = R⁻¹) ∧ (ψ w ∈ R' ↔ w ∈ P) ∧
      (ψ w⁻¹ ∈ R' ↔ w⁻¹ ∈ P) := by
    have h3 := hR.2.1
    have h4 := hP.2.1
    by_cases h5 : w = 1
    · exact ⟨R, .inl rfl, by simp [h3, h4, h5], by simp [h3, h4, h5]⟩
    have h6 : ψ w ≠ 1 := fun h => h5 (hψ (h.trans (map_one ψ).symm))
    have h7 := hR.2.2.1 (ψ w)
    have h8 := hR.2.2.2 (ψ w)
    have h9 := hP.2.2.1 w
    have h10 := hP.2.2.2 w
    by_cases h11 : ψ w ∈ R ↔ w ∈ P
    · refine ⟨R, .inl rfl, h11, ?_⟩
      rw [map_inv]
      tauto
    · refine ⟨R⁻¹, .inr rfl, ?_, ?_⟩ <;>
      · simp only [map_inv, Set.mem_inv, inv_inv]
        tauto
  refine ⟨R', h, fun v hv => ?_⟩
  have hR' : IsPositiveCone R' := by
    rcases h with rfl | rfl
    · exact hR
    · exact isPositiveCone_inv hR
  obtain ⟨n, rfl⟩ := hw v hv
  rw [map_zpow, zpow_mem_cone_iff hR', zpow_mem_cone_iff hP, h1, ← h2, map_inv]

end Extension

/-- It is enough to extend the orders for which one side of the line is positive, and to look at the
conjugates of the sides of the lines. -/
theorem exists_hasExtension {ι : Type*} {W : Type*} [Group W] {ψ : ι → Lattice →* W}
    {s : ι → OnePoint ℝ} (hψ : ∀ i, Injective (ψ i))
    (h : ∀ i, ∀ P : Set Lattice, IsPositiveCone P → side (s i) ⊆ P → ∃ Q : Set W,
      IsPositiveCone Q ∧ (∀ j g, HasSign Q ((fun v => g * ψ j v * g⁻¹) '' side (s j))) ∧
        ψ i ⁻¹' Q = P) :
    ∃ 𝒩, HasExtension ψ s 𝒩 := by
  refine ⟨{K | ∃ i g, ∃ H : Set Lattice, (H = side (s i) ∨ H = (side (s i))⁻¹) ∧
    K = (fun v => g * ψ i v * g⁻¹) '' H}, ⟨?_, ?_⟩, hψ, fun i => ⟨i, 1, _, .inl rfl, by simp⟩,
    fun i => ⟨i, 1, _, .inr rfl, ?_⟩, fun i P hP hPs => ?_⟩
  · rintro _ ⟨i, g, H, hH, rfl⟩ g'
    refine ⟨i, g' * g, H, hH, ?_⟩
    rw [Set.image_image]
    simp only [mul_inv_rev, mul_assoc]
  · rintro _ ⟨i, g, H, hH, rfl⟩ _ ⟨k, hk, rfl⟩ _ ⟨l, hl, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, k⁻¹ * l ^ n ∈ H := by
      rcases hH with rfl | rfl
      · rw [mem_side_iff] at hk hl
        obtain ⟨n, hn⟩ := Archimedean.arch (slopeForm (s i) k.toAdd + 1) hl
        refine ⟨n, ?_⟩
        rw [mem_side_iff, toAdd_mul, slopeForm_add, toAdd_inv, slopeForm_neg, slopeForm_pow]
        rw [nsmul_eq_mul] at hn
        linarith
      · rw [Set.mem_inv, mem_side_iff, toAdd_inv, slopeForm_neg] at hk hl
        obtain ⟨n, hn⟩ := Archimedean.arch (-slopeForm (s i) k.toAdd + 1) hl
        refine ⟨n, ?_⟩
        rw [Set.mem_inv, mem_side_iff, toAdd_inv, slopeForm_neg, toAdd_mul, slopeForm_add,
          toAdd_inv, slopeForm_neg, slopeForm_pow]
        rw [nsmul_eq_mul] at hn
        linarith
    refine ⟨n, k⁻¹ * l ^ n, hn, ?_⟩
    simp only [map_mul, map_inv, map_pow, conj_pow, mul_inv_rev, inv_inv]
    group
  · ext x
    simp only [Set.mem_inv, Set.mem_image]
    constructor
    · rintro ⟨v, hv, h⟩
      exact ⟨v⁻¹, by simpa using hv, by simp [h]⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v⁻¹, hv, by simp⟩
  · have key : ∀ Q : Set W, (∀ j g, HasSign Q ((fun v => g * ψ j v * g⁻¹) '' side (s j))) →
        ∀ K ∈ {K | ∃ i g, ∃ H : Set Lattice, (H = side (s i) ∨ H = (side (s i))⁻¹) ∧
          K = (fun v => g * ψ i v * g⁻¹) '' H}, HasSign Q K := by
      rintro Q hQ _ ⟨j, g, H, rfl | rfl, rfl⟩
      · exact hQ j g
      · have h1 : ∀ v, (g * ψ j v * g⁻¹)⁻¹ = g * ψ j v⁻¹ * g⁻¹ := fun v => by
          rw [map_inv]
          group
        rcases hQ j g with h | h
        · refine .inr ?_
          rintro _ ⟨v, hv, rfl⟩
          rw [h1]
          exact h ⟨v⁻¹, hv, rfl⟩
        · refine .inl ?_
          rintro _ ⟨v, hv, rfl⟩
          have h2 := h _ ⟨v⁻¹, hv, rfl⟩
          rwa [h1, inv_inv] at h2
    rcases hPs with hPs | hPs
    · obtain ⟨Q, hQ, hQs, hQP⟩ := h i P hP hPs
      exact ⟨Q, hQ, key Q hQs, hQP⟩
    · obtain ⟨Q, hQ, hQs, hQP⟩ := h i P⁻¹ (isPositiveCone_inv hP) hPs
      refine ⟨Q⁻¹, isPositiveCone_inv hQ, key _ fun j g => (hQs j g).inv, ?_⟩
      rw [← inv_inv P, ← hQP]
      ext v
      simp

/-! ### Homomorphisms of the groups of filled pieces -/

variable {V : Type*} [Group V] {F : Set (Fin 3)} {v : Fin 3 → Lattice} {p : PantsGroup →* V}

/-- Elements `f j` with product `1` and an element `z` that commutes with them are the images of the
boundary circles and the fibre, if they satisfy the relations of the solid tori. -/
theorem IsFilled.exists_monoidHom (h : IsFilled F v p) {X : Type*} [Group X] {f : Fin 3 → X}
    (hf : f 0 * f 1 * f 2 = 1) {z : X} (hz : ∀ j, Commute (f j) z)
    (hF : ∀ j ∈ F, f j ^ (v j).toAdd 0 * z ^ (v j).toAdd 1 = 1) :
    ∃ q : V →* X, ∀ j w, q (p (peripheral j w)) = f j ^ w.toAdd 0 * z ^ w.toAdd 1 := by
  obtain ⟨q₁, hq₁⟩ := exists_map_boundaryWord 0 ((mul_assoc _ _ _).symm.trans hf)
  have hcomm : ∀ x n, Commute (q₁ x) (zpowersHom X z n) := fun x n => by
    rw [zpowersHom_apply]
    refine Commute.zpow_right ?_ _
    induction x using FreeGroup.induction_on with
    | C1 => simp
    | of i =>
      fin_cases i
      · exact (hq₁ 1).symm ▸ hz 1
      · exact (hq₁ 2).symm ▸ hz 2
    | inv_of i hi =>
      rw [map_inv]
      exact hi.inv_left
    | mul x y hx hy =>
      rw [map_mul]
      exact hx.mul_left hy
  have hq₀ : ∀ j w, MonoidHom.noncommCoprod q₁ (zpowersHom X z) hcomm (peripheral j w) =
      f j ^ w.toAdd 0 * z ^ w.toAdd 1 := fun j w => by
    change q₁ (boundaryWord j ^ w.toAdd 0) * z ^ w.toAdd 1 = _
    rw [map_zpow, hq₁]
  refine ⟨p.liftOfSurjective h.surjective ⟨_, fun x hx => h.map_eq_one
    (fun j hj => (hq₀ j (v j)).trans (hF j hj)) hx⟩, fun j w => ?_⟩
  rw [← hq₀]
  exact p.liftOfRightInverse_comp_apply _ _ _ _

/-- The homomorphisms of the group of a filled piece to the real numbers. -/
theorem IsFilled.exists_functional (h : IsFilled F v p) {x : Fin 3 → ℝ} (hx : ∑ j, x j = 0) {z : ℝ}
    (hF : ∀ j ∈ F, (v j).toAdd 0 * x j + (v j).toAdd 1 * z = 0) :
    ∃ q : V →* Multiplicative ℝ,
      ∀ j w, (q (p (peripheral j w))).toAdd = w.toAdd 0 * x j + w.toAdd 1 * z := by
  have key : ∀ j (w : Lattice), (.ofAdd (x j) : Multiplicative ℝ) ^ w.toAdd 0 *
      (.ofAdd z : Multiplicative ℝ) ^ w.toAdd 1 = .ofAdd (w.toAdd 0 * x j + w.toAdd 1 * z) :=
    fun j w => by rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add, zsmul_eq_mul, zsmul_eq_mul]
  obtain ⟨q, hq⟩ := h.exists_monoidHom (f := fun j => (.ofAdd (x j) : Multiplicative ℝ))
    (z := .ofAdd z) (by rw [← ofAdd_add, ← ofAdd_add, ← Fin.sum_univ_three, hx, ofAdd_zero])
    (fun j => Commute.all _ _) fun j hj => by rw [key, hF j hj, ofAdd_zero]
  exact ⟨q, fun j w => by rw [hq, key, toAdd_ofAdd]⟩

/-! ### Slopes other than the fibre -/

/-- A homeomorphism with positive translation number moves every point up. -/
theorem lt_of_translationNumber_pos {f : CircleDeg1Lift} (h : 0 < translationNumber f) (x : ℝ) :
    x < f x := by
  simpa using lt_map_of_int_lt_translationNumber f (n := 0) (by simpa using h) x

/-- The powers of a homeomorphism keep its fixed points. -/
theorem zpow_apply_eq_self {g : CircleDeg1Liftˣ} {x : ℝ} (h : g x = x) (n : ℤ) :
    (g ^ n : CircleDeg1Liftˣ) x = x := by
  have h' : (g⁻¹ : CircleDeg1Liftˣ) x = x := by
    conv_lhs => rw [← h]
    exact units_inv_apply_apply g x
  induction n with
  | zero => simp
  | succ n ih => rw [zpow_add_one, Units.val_mul, mul_apply, h, ih]
  | pred n ih => rw [zpow_sub_one, Units.val_mul, mul_apply, h', ih]

/-- Orders extend from the free tori of a filled piece if no slope is the fibre. -/
theorem IsFilled.hasExtension_coe (h : IsFilled F v p)
    (hinj : ∀ i ∉ F, Injective (p.comp (peripheral i))) {R : Set V} (hR : IsPositiveCone R)
    {t : Fin 3 → ℝ} (hs : IsCoherent F fun j => (t j : OnePoint ℝ))
    (hsv : ∀ j ∈ F, ((v j).toAdd 0 : ℝ) * t j + (v j).toAdd 1 = 0) :
    ∃ 𝒩, HasExtension (fun i : {i // i ∉ F} => p.comp (peripheral i))
      (fun i => (t i : OnePoint ℝ)) 𝒩 := by
  obtain ⟨f, hf, hτ, hconj⟩ := hs.exists_mul_mul_eq_one
  set T : CircleDeg1Liftˣ := translate (.ofAdd 1) with hT
  have hTc : ∀ g : CircleDeg1Liftˣ, Commute g T := fun g => by
    simpa using (commute_translate_intCast 1 g).symm
  -- the action on the line
  obtain ⟨q, hq⟩ := h.exists_monoidHom hf (fun j => hTc (f j)) fun j hj => by
    obtain ⟨g, hg⟩ := hconj j hj
    have h1 : T ^ (v j).toAdd 1 = g * T ^ (v j).toAdd 1 * g⁻¹ := by
      rw [((hTc g).zpow_right _).eq, mul_inv_cancel_right]
    rw [hg, conj_zpow, h1, conj_mul, hT, translate_zpow, translate_zpow, ← map_mul, ← ofAdd_add,
      mul_one, hsv j hj, ofAdd_zero, map_one, mul_one, mul_inv_cancel]
  have hτq : ∀ j w, translationNumber (q (p (peripheral j w)) : CircleDeg1Lift) =
      slopeForm (t j) w.toAdd := fun j w => by
    rw [hq, Units.val_mul, translationNumber_mul_of_commute, translationNumber_zpow,
      translationNumber_zpow, hτ, hT, translationNumber_translate, mul_one]
    · rfl
    · exact ((hTc (f j)).zpow_zpow _ _).map (Units.coeHom _)
  have hup : ∀ j, ∀ w ∈ side (t j), ∀ y, y < (q (p (peripheral j w)) : CircleDeg1Lift) y :=
    fun j w hw => lt_of_translationNumber_pos (by rwa [hτq, ← mem_side_iff])
  refine exists_hasExtension (fun i => hinj i i.2) fun ⟨i, hi⟩ P hP hsP => ?_
  obtain ⟨R', hR', hline⟩ := exists_cone_line hR hP (hinj i hi) (t i : OnePoint ℝ)
  replace hR' : IsPositiveCone R' := by
    rcases hR' with rfl | rfl
    · exact hR
    · exact isPositiveCone_inv hR
  -- a point that is fixed by the elements on the line
  obtain ⟨w, hw0, hw⟩ := exists_forall_eq_zpow (t i : OnePoint ℝ)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, (q (p (peripheral i w)) : CircleDeg1Lift) x = x := by
    obtain ⟨x, hx⟩ := exists_eq_add_translationNumber (q (p (peripheral i w)) : CircleDeg1Lift)
      (toOrderIso (q (p (peripheral i w)))).continuous
    exact ⟨x, by rw [hx, hτq, hw0, add_zero]⟩
  have hφ : ∀ a b b' : V, (q b : CircleDeg1Lift) x < (q b' : CircleDeg1Lift) x →
      (q (a * b) : CircleDeg1Lift) x < (q (a * b') : CircleDeg1Lift) x := fun a b b' hb => by
    rw [map_mul, map_mul]
    exact (toOrderIso (q a)).strictMono hb
  refine ⟨valueCone (fun g => (q g : CircleDeg1Lift) x) R', isPositiveCone_valueCone hφ hR',
    fun j g => .inl ?_, preimage_valueCone hφ hP hsP (fun w hw => ?_) (fun u hu => ?_) hline⟩
  · rintro _ ⟨w, hw, rfl⟩
    have h1 := (toOrderIso (q g)).strictMono (hup j w hw (((q g)⁻¹ : CircleDeg1Liftˣ) x))
    exact .inl (by simpa using h1)
  · simpa using hup i w hw x
  · obtain ⟨n, rfl⟩ := hw u hu
    simpa using zpow_apply_eq_self hx n

/-! ### Two slopes equal to the fibre -/

/-- Multiplication from the left keeps the order of the values of a functional. -/
theorem mul_toAdd_map_lt (q : V →* Multiplicative ℝ) (a : ℝ) (b c c' : V)
    (h : a * (q c).toAdd < a * (q c').toAdd) :
    a * (q (b * c)).toAdd < a * (q (b * c')).toAdd := by
  simp only [map_mul, toAdd_mul, mul_add]
  linarith

/-- Orders extend from the free tori of a filled piece if some slopes are the fibre, where `x` and
`y` are the values at the boundary circles of two functionals, the first one zero and the second one
equal to `1` at the fibre. -/
theorem IsFilled.hasExtension_infty (h : IsFilled F v p)
    (hinj : ∀ i ∉ F, Injective (p.comp (peripheral i))) {R : Set V} (hR : IsPositiveCone R)
    {s : Fin 3 → OnePoint ℝ} (hsv : ∀ j ∈ F, IsOnLine (v j) (s j)) {x y : Fin 3 → ℝ}
    (hx : ∑ j, x j = 0) (hy : ∑ j, y j = 0)
    (hs : ∀ j, s j = ∞ ∧ x j ≠ 0 ∨ s j = y j ∧ x j = 0) :
    ∃ 𝒩, HasExtension (fun i : {i // i ∉ F} => p.comp (peripheral i)) (fun i => s i) 𝒩 := by
  have hsF : ∀ j ∈ F, x j = 0 ∧ (v j).toAdd 0 * y j + (v j).toAdd 1 = 0 := fun j hj => by
    obtain ⟨t, ht, hv⟩ := hsv j hj
    rcases hs j with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact absurd (h1.symm.trans ht) (OnePoint.infty_ne_coe t)
    · rw [OnePoint.coe_injective (ht.symm.trans h1)] at hv
      exact ⟨h2, hv⟩
  obtain ⟨q, hq⟩ := h.exists_functional hx (z := 0) fun j hj => by rw [(hsF j hj).1]; ring
  obtain ⟨r, hr⟩ := h.exists_functional hy (z := 1) fun j hj => by rw [mul_one]; exact (hsF j hj).2
  have hconj : ∀ (q : V →* Multiplicative ℝ) (g k : V), q (g * k * g⁻¹) = q k := fun q g k => by
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  -- the signs of the sides of the lines
  have hr' : ∀ S : Set V, ∀ j, s j = y j → ∀ g, HasSign (valueCone (fun g => 1 * (r g).toAdd) S)
      ((fun v => g * p (peripheral j v) * g⁻¹) '' side (s j)) := fun S j hj g => by
    refine .inl ?_
    rintro _ ⟨w, hw, rfl⟩
    refine .inl ?_
    rw [hj, mem_side_iff] at hw
    simp only [hconj, hr, map_one, toAdd_one, mul_one, one_mul]
    exact hw
  have hq' : ∀ {a : ℝ}, a ≠ 0 → ∀ {S : Set V},
      (∀ j, s j = y j → ∀ g, HasSign S ((fun v => g * p (peripheral j v) * g⁻¹) '' side (s j))) →
      ∀ j g, HasSign (valueCone (fun g => a * (q g).toAdd) S)
        ((fun v => g * p (peripheral j v) * g⁻¹) '' side (s j)) := by
    intro a ha S hS j g
    have h0 : ∀ w, a * (q (g * p (peripheral j w) * g⁻¹)).toAdd = a * x j * w.toAdd 0 := fun w => by
      rw [hconj, hq]
      ring
    have h1 : a * (q 1).toAdd = 0 := by simp
    rcases hs j with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · have h4 : ∀ w ∈ side (s j), (0 : ℝ) < w.toAdd 0 := fun w hw => by
        rw [h2, mem_side_iff] at hw
        exact hw
      rcases (mul_ne_zero ha h3).lt_or_gt with h5 | h5
      · refine .inr ?_
        rintro _ ⟨w, hw, rfl⟩
        refine .inl ?_
        simp only [h1, map_inv, toAdd_inv, mul_neg, h0]
        exact neg_pos.2 (mul_neg_of_neg_of_pos h5 (h4 w hw))
      · refine .inl ?_
        rintro _ ⟨w, hw, rfl⟩
        refine .inl ?_
        simp only [h1, h0]
        exact mul_pos h5 (h4 w hw)
    · have h4 : ∀ w, a * (q (g * p (peripheral j w) * g⁻¹)).toAdd = 0 := fun w => by
        rw [h0, h3]
        ring
      refine (hS j h2 g).imp (fun h5 => ?_) fun h5 => ?_
      · rintro _ ⟨w, hw, rfl⟩
        exact .inr ⟨(h4 w).trans h1.symm, h5 ⟨w, hw, rfl⟩⟩
      · rintro _ ⟨w, hw, rfl⟩
        refine .inr ⟨?_, h5 _ ⟨w, hw, rfl⟩⟩
        simp only [h1, map_inv, toAdd_inv, mul_neg, h4, neg_zero]
  refine exists_hasExtension (fun i => hinj i i.2) fun ⟨i, hi⟩ P hP hsP => ?_
  simp only at hsP ⊢
  rcases hs i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨S, hS, hline⟩ := exists_cone_line
      (isPositiveCone_valueCone (mul_toAdd_map_lt r 1) hR) hP (hinj i hi) (s i)
    refine ⟨valueCone (fun g => x i * (q g).toAdd) S,
      isPositiveCone_valueCone (mul_toAdd_map_lt q _) ?_, ?_,
      preimage_valueCone (mul_toAdd_map_lt q _) hP hsP (fun w hw => ?_) (fun w hw => ?_) hline⟩
    · rcases hS with rfl | rfl
      · exact isPositiveCone_valueCone (mul_toAdd_map_lt r 1) hR
      · exact isPositiveCone_inv (isPositiveCone_valueCone (mul_toAdd_map_lt r 1) hR)
    · refine fun j g => hq' h2 (fun j hj g => ?_) j g
      rcases hS with rfl | rfl
      · exact hr' R j hj g
      · exact (hr' R j hj g).inv
    · rw [h1, mem_side_iff] at hw
      simp only [MonoidHom.comp_apply, hq, map_one, toAdd_one, mul_zero, add_zero]
      have h3 := mul_pos (show (0 : ℝ) < w.toAdd 0 from hw) (mul_self_pos.2 h2)
      linarith
    · rw [h1] at hw
      have h3 : (w.toAdd 0 : ℝ) = 0 := hw
      simp only [MonoidHom.comp_apply, hq, map_one, toAdd_one, h3]
      ring
  · obtain ⟨S, hS, hline⟩ := exists_cone_line hR hP (hinj i hi) (s i)
    replace hS : IsPositiveCone S := by
      rcases hS with rfl | rfl
      · exact hR
      · exact isPositiveCone_inv hR
    refine ⟨valueCone (fun g => 1 * (q g).toAdd) (valueCone (fun g => 1 * (r g).toAdd) S),
      isPositiveCone_valueCone (mul_toAdd_map_lt q _)
        (isPositiveCone_valueCone (mul_toAdd_map_lt r _) hS),
      fun j g => hq' one_ne_zero (hr' S) j g, ?_⟩
    rw [← preimage_valueCone (mul_toAdd_map_lt r 1) hP hsP (fun w hw => ?_) (fun w hw => ?_) hline]
    · ext w
      have h3 : 1 * (q (p (peripheral i w))).toAdd = 1 * (q 1).toAdd := by simp [hq, h2]
      exact ⟨fun h4 => (h4.resolve_left h3.not_gt).2, fun h4 => .inr ⟨h3, h4⟩⟩
    · rw [h1, mem_side_iff] at hw
      simp only [MonoidHom.comp_apply, hr, map_one, toAdd_one, mul_one, one_mul]
      exact hw
    · rw [h1] at hw
      simp only [MonoidHom.comp_apply, hr, map_one, toAdd_one, mul_one, one_mul]
      exact hw

/-- Orders extend from each free torus of a filled piece if the slopes fit together and the group
has a left order. -/
theorem IsFilled.hasExtension_of_isPositiveCone (h : IsFilled F v p)
    (hv : ∀ j ∈ F, IsExceptional (v j)) {R : Set V} (hR : IsPositiveCone R) {s : Fin 3 → OnePoint ℝ}
    (hs : IsCoherent F s) (hsv : ∀ j ∈ F, IsOnLine (v j) (s j)) :
    ∃ 𝒩, HasExtension (fun i : {i // i ∉ F} => p.comp (peripheral i)) (fun i => s i) 𝒩 := by
  have hinj : ∀ i ∉ F, Injective (p.comp (peripheral i)) := fun i => h.injective hv
  by_cases hfin : ∃ t : Fin 3 → ℝ, ∀ j, s j = t j
  · obtain ⟨t, ht⟩ := hfin
    obtain rfl : s = fun j => (t j : OnePoint ℝ) := funext ht
    refine h.hasExtension_coe hinj hR hs fun j hj => ?_
    obtain ⟨t', ht', hv⟩ := hsv j hj
    rw [OnePoint.coe_injective ht']
    exact hv
  · obtain ⟨i, j, hij, hi, hj⟩ := hs.resolve_right fun ⟨t, ht, _⟩ => hfin ⟨t, ht⟩
    by_cases hk : ∃ k, ∃ t : ℝ, s k = t
    · obtain ⟨k, t, hk⟩ := hk
      have hik : i ≠ k := by
        rintro rfl
        exact OnePoint.infty_ne_coe t (hi.symm.trans hk)
      have hjk : j ≠ k := by
        rintro rfl
        exact OnePoint.infty_ne_coe t (hj.symm.trans hk)
      have hall : ∀ l, l = i ∨ l = j ∨ l = k := by
        clear hi hj hk
        revert i j k
        decide
      refine h.hasExtension_infty hinj hR hsv (x := Pi.single i 1 - Pi.single j 1)
        (y := Pi.single k t - Pi.single i t) (by simp) (by simp) fun l => ?_
      rcases hall l with rfl | rfl | rfl
      · exact .inl ⟨hi, by simp [hij]⟩
      · exact .inl ⟨hj, by simp [hij.symm]⟩
      · exact .inr ⟨by simpa [hik.symm] using hk, by simp [hik.symm, hjk.symm]⟩
    · refine h.hasExtension_infty hinj hR hsv (x := ![1, 1, -2]) (y := 0)
        (by simp [Fin.sum_univ_three]; norm_num) (by simp) fun l => .inl ⟨?_, ?_⟩
      · induction hl : s l using OnePoint.rec with
        | infty => rfl
        | coe t => exact absurd ⟨l, t, hl⟩ hk
      · fin_cases l <;> simp

/-- **Orders extend from each free torus of a filled piece** if the slopes fit together. -/
theorem IsFilled.hasExtension (h : IsFilled F v p) (hv : ∀ j ∈ F, IsExceptional (v j))
    {s : Fin 3 → OnePoint ℝ} (hs : IsCoherent F s) (hsv : ∀ j ∈ F, IsOnLine (v j) (s j)) :
    ∃ 𝒩, HasExtension (fun i : {i // i ∉ F} => p.comp (peripheral i)) (fun i => s i) 𝒩 := by
  by_cases hF : F = Set.univ
  · exact exists_hasExtension (fun i => (i.2 (hF ▸ trivial)).elim)
      fun i => (i.2 (hF ▸ trivial)).elim
  · obtain ⟨R, hR⟩ := exists_isPositiveCone (h.leftOrderable hv hF)
    exact h.hasExtension_of_isPositiveCone hv hR hs hsv

end FurtherProofs.GraphManifold
