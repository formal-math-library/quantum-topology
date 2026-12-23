/-
Cochains and coverings of the flag surfaces of the proofs, and voltages on surfaces given by flags.
-/
import Canon.Lemmas.Combinatorics.FlagSurfaceCover
import Canon.Lemmas.Links3.Surface.FlagSurfaceBoundary
import Canon.Published3.Surface.FlagSurfaceVoltage

/-!
# Coverings of flag surfaces and derived maps

The proofs use cochains on the sides of a flag surface, with values in a commutative group that is
written additively, and the coverings that belong to them.  Officially these are the voltage
assignments on a surface given by flags and their derived maps, where the group is written
multiplicatively.

## Main statements

* `Published2.Links.FlagSurface.isCochain_iff`: the cochains are the voltage assignments.
* `Published2.Links.FlagSurface.liftPerm_eq_prodShear`,
  `Published2.Links.FlagSurface.derivedMap_switch`: the lifted permutations of the proofs are
  sheared products, and those of the switches are the switches of the derived map.
* `Published2.Links.FlagSurface.coverSetoid_iff`: the classes of flags on sheets are the components
  of the derived map.
* `Published2.Links.FlagSurface.isClosed_iff`, `Published2.Links.FlagSurface.isExact_iff`: the
  closed cochains are the cocycles and the exact ones are the coboundaries.
-/

open Equiv Set StateCircles _root_.FlagSurface

namespace Published2.Links.FlagSurface

variable {Φ G : Type*} [AddCommGroup G] {S : Published3.FlagSurface Φ}
  (v : S.Voltage (Multiplicative G))

/-- The values of a voltage assignment, written additively. -/
def cochain (φ : Φ) : G := (v.toFun φ).toAdd

/-- A function on the flags of a surface is a cochain in the sense of the proofs exactly when its
values are those of a voltage assignment, which is then the only one. -/
theorem isCochain_iff (c : Φ → G) :
    IsCochain (S.switch 0) (S.switch 2) c ↔ ∃! v : S.Voltage (Multiplicative G), cochain v = c := by
  constructor
  · intro h
    refine ⟨⟨fun φ => .ofAdd (c φ), fun φ => congrArg _ (h.apply₀ φ),
      fun φ => congrArg _ (h.apply₂ φ)⟩, rfl, ?_⟩
    rintro ⟨f, _, _⟩ rfl
    rfl
  · rintro ⟨v, rfl, -⟩
    exact ⟨fun φ => congrArg Multiplicative.toAdd (v.map_switch_zero φ),
      fun φ => congrArg Multiplicative.toAdd (v.map_switch_two φ)⟩

/-- A permutation lifted to the sheets is Mathlib's sheared product of this permutation with the
translations of the sheets. -/
theorem liftPerm_eq_prodShear (r : Perm Φ) (u : Φ → G) :
    liftPerm r u = r.prodShear fun φ => Equiv.addRight (u φ) :=
  Equiv.ext fun _ => rfl

/-- A flag on a sheet, with the sheet written multiplicatively. -/
def sheet : Φ × G ≃ Φ × Multiplicative G := (Equiv.refl Φ).prodCongr Multiplicative.ofAdd

/-- The switches of the derived map are the lifts of the switches of the surface, where only the one
that changes the end of an edge changes the sheet. -/
theorem derivedMap_switch (i : Fin 3) : v.derivedMap.switch i =
    sheet.permCongr (liftPerm (S.switch i) (if i = 0 then cochain v else 0)) := by
  refine Equiv.ext fun x => Prod.ext rfl ?_
  by_cases h : i = 0
  · subst h
    rfl
  · simp [h, sheet, Published3.FlagSurface.Voltage.derivedMap]

/-- Two flags on sheets are joined in the sense of the proofs exactly when they lie in one component
of the derived map. -/
theorem coverSetoid_iff (x y : Φ × G) :
    coverSetoid (S.switch 0) (S.switch 1) (S.switch 2) (cochain v) x y ↔
      sheet y ∈ v.derivedMap.component (sheet x) := by
  have hr (i : Fin 3) (z : Φ × G) : v.derivedMap.switch i (sheet z) =
      sheet (liftPerm (S.switch i) (if i = 0 then cochain v else 0) z) := by
    rw [derivedMap_switch, permCongr_apply, symm_apply_apply]
  rw [Published3.FlagSurface.mem_component_iff]
  constructor
  · let R := Relation.EqvGen.setoid fun a b => ∃ j, b = v.derivedMap.switch j a
    have h (i : Fin 3) (z : Φ × G) :
        R (sheet z) (sheet (liftPerm (S.switch i) (if i = 0 then cochain v else 0) z)) :=
      .rel _ _ ⟨i, (hr i z).symm⟩
    exact fun hxy => flagSetoid_le (r := Setoid.comap sheet R) (h 0) (h 1) (h 2) hxy
  · suffices ∀ a b, Relation.EqvGen (fun a b => ∃ j, b = v.derivedMap.switch j a) a b →
        coverSetoid (S.switch 0) (S.switch 1) (S.switch 2) (cochain v) (sheet.symm a)
          (sheet.symm b) by simpa using this (sheet x) (sheet y)
    intro a b h
    induction h with
    | rel a b h =>
      obtain ⟨i, rfl⟩ := h
      obtain ⟨z, rfl⟩ := sheet.surjective a
      rw [hr, symm_apply_apply, symm_apply_apply]
      fin_cases i
      exacts [flagSetoid_apply₀ _ _ _ z, flagSetoid_apply₁ _ _ _ z, flagSetoid_apply₂ _ _ _ z]
    | refl a => exact Setoid.refl' _ _
    | symm a b _ ih => exact Setoid.symm' _ ih
    | trans a b c _ _ ih ih' => exact Setoid.trans' _ ih ih'

/-- The exact cochains of the proofs are the coboundaries. -/
theorem isExact_iff :
    IsExact (S.switch 0) (S.switch 1) (S.switch 2) (cochain v) ↔ v.IsCoboundary := by
  constructor
  · rintro ⟨P, h₁, h₂, h⟩
    have hP (j : Fin 3) (hj : j ≠ 0) (φ : Φ) : P (S.switch j φ) = P φ := by
      fin_cases j
      exacts [absurd rfl hj, h₁ φ, h₂ φ]
    refine ⟨fun x => .ofAdd (Quotient.lift P
      (fun _ _ e => Published3.FlagSurface.eq_of_cellOf_eq (S := S) hP (Quotient.sound e)) x),
      fun φ => ?_⟩
    exact congrArg Multiplicative.ofAdd ((h φ).trans (sub_eq_neg_add _ _))
  · rintro ⟨f, hf⟩
    have hr (i : Fin 3) (hi : i ≠ 0) (φ : Φ) : S.cellOf 0 (S.switch i φ) = S.cellOf 0 φ :=
      Published3.FlagSurface.cellOf_switch hi φ
    exact ⟨fun φ => (f (S.cellOf 0 φ)).toAdd,
      fun φ => congrArg (fun q => (f q).toAdd) (hr 1 (by decide) φ),
      fun φ => congrArg (fun q => (f q).toAdd) (hr 2 (by decide) φ),
      fun φ => (congrArg Multiplicative.toAdd (hf φ)).trans (sub_eq_neg_add _ _).symm⟩

/-- The orbits of the group generated by two permutations are the closed curves on which the proofs
count flags. -/
theorem orbitRel_closure_pair (a b : Perm Φ) :
    MulAction.orbitRel (Subgroup.closure {a, b}) Φ = circleSetoid a b := by
  ext x y
  have : (fun x y => ∃ g ∈ ({a, b} : Set (Perm Φ)), y = g x) = fun x y => y = a x ∨ y = b x := by
    ext
    simp
  rw [Published3.FlagSurface.orbitRel_closure_iff, this]
  rfl

/-- The points that two involutions join to `x` are the images of `x` under the powers of their
product, perhaps followed by the first involution. -/
theorem exists_zpow_of_circleSetoid {X : Type*} {a b : Perm X} (ha : a * a = 1) (hb : b * b = 1)
    {x y : X} (h : circleSetoid a b x y) :
    ∃ n : ℤ, y = ((b * a) ^ n) x ∨ y = (a * (b * a) ^ n) x := by
  rw [← orbitRel_closure_pair] at h
  obtain ⟨⟨g, hg⟩, rfl⟩ := Setoid.symm' _ h
  suffices ∃ n : ℤ, g = (b * a) ^ n ∨ g = a * (b * a) ^ n from
    this.imp fun n => .imp (fun e => congrArg (· x) e) fun e => congrArg (· x) e
  have hs : ∀ c ∈ ({a, b} : Set (Perm X)), ∀ g : Perm X,
      (∃ n : ℤ, g = (b * a) ^ n ∨ g = a * (b * a) ^ n) →
        ∃ n : ℤ, c * g = (b * a) ^ n ∨ c * g = a * (b * a) ^ n := by
    rintro _ (rfl | rfl) _ ⟨n, rfl | rfl⟩
    · exact ⟨n, .inr rfl⟩
    · exact ⟨n, .inl (by rw [← mul_assoc, ha, one_mul])⟩
    · refine ⟨n - 1, .inr ?_⟩
      nth_rw 1 [← add_sub_cancel 1 n]
      rw [zpow_one_add, ← mul_assoc, ← mul_assoc, hb, one_mul]
    · exact ⟨n + 1, .inl (by rw [← mul_assoc, add_comm, zpow_one_add])⟩
  refine Subgroup.closure_induction_left ⟨0, .inl rfl⟩ (fun c hc g _ => hs c hc g)
    (fun c hc g _ hg => ?_) hg
  rw [inv_eq_of_mul_eq_one_left (by rcases hc with rfl | rfl <;> assumption)]
  exact hs c hc g hg

/-- A product of an odd number of factors that alternate between two involutions without fixed
points has no fixed point. -/
theorem mul_zpow_apply_ne {X : Type*} {a b : Perm X} (ha : a * a = 1) (hb : b * b = 1)
    (ha' : ∀ x, a x ≠ x) (hb' : ∀ x, b x ≠ x) (n : ℤ) (x : X) : (a * (b * a) ^ n) x ≠ x := by
  have hc (k : ℤ) : a * (b * a) ^ k = ((b * a) ^ k)⁻¹ * a := by
    have h : SemiconjBy a (b * a) (b * a)⁻¹ := by
      rw [SemiconjBy, mul_inv_rev, inv_eq_of_mul_eq_one_left ha, inv_eq_of_mul_eq_one_left hb,
        mul_assoc]
    rw [(h.zpow_right k).eq, inv_zpow]
  intro h
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · rw [two_mul, zpow_add, ← mul_assoc, hc, mul_assoc, Perm.mul_apply, Perm.inv_eq_iff_eq] at h
    exact ha' _ h
  · rw [two_mul, add_assoc, zpow_add, ← mul_assoc, hc, mul_assoc, Perm.mul_apply,
      Perm.inv_eq_iff_eq, add_comm, zpow_one_add] at h
    refine hb' (a (((b * a) ^ m) x)) ?_
    exact (congrArg (· (b (a (((b * a) ^ m) x)))) ha).symm.trans (congrArg a h)

/-- The closed cochains of the proofs are the voltage assignments that obey Kirchhoff's law. -/
theorem isClosed_iff : IsClosed (S.switch 0) (S.switch 1) (cochain v) ↔ v.IsCocycle := by
  set A := liftPerm (S.switch 0) (cochain v) with hA
  set B := liftPerm (S.switch 1) (0 : Φ → G) with hB
  have hpow (φ : Φ) (s : G) (n : ℕ) : ((B * A) ^ n) (φ, s) = (((S.switch 1 * S.switch 0) ^ n) φ,
      s + (((List.range n).map
        fun k => v.toFun (((S.switch 1 * S.switch 0) ^ k) φ)).prod).toAdd) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, ih, List.range_succ, List.map_append, List.prod_append]
      refine Prod.ext (by rw [pow_succ']; rfl) ?_
      simp [hA, hB, cochain, add_assoc]
  constructor
  · intro h φ n hn
    have e : circleSetoid A B (φ, 0) (((B * A) ^ n) (φ, 0)) := by
      rw [← orbitRel_closure_pair]
      exact Setoid.symm' _ ⟨⟨(B * A) ^ n, pow_mem (mul_mem (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))) n⟩, rfl⟩
    rw [hpow, hn, zero_add] at e
    exact (congrArg Multiplicative.ofAdd (h φ 0 _ e)).symm
  · intro h φ s s' e
    have key (k : ℕ) (s s' : G) (e : (φ, s') = ((B * A) ^ k) (φ, s)) : s = s' := by
      rw [hpow, Prod.mk.injEq] at e
      rw [e.2, h φ k e.1.symm, toAdd_one, add_zero]
    have hfst (n : ℤ) (x : Φ × G) : (((B * A) ^ n) x).1 = ((S.switch 1 * S.switch 0) ^ n) x.1 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [add_comm, zpow_one_add, zpow_one_add]
        exact congrArg (S.switch 1 * S.switch 0) ih
      | pred n ih =>
        rw [sub_eq_neg_add, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one]
        exact congrArg ((S.switch 1 * S.switch 0)⁻¹ : Perm Φ) ih
    have hA2 : A * A = 1 := Equiv.ext fun x => by
      simp [hA, S.switch_switch 0, cochain, v.map_switch_zero]
    have hB2 : B * B = 1 := Equiv.ext fun x => by simp [hB, S.switch_switch 1]
    obtain ⟨n, hn | hn⟩ := exists_zpow_of_circleSetoid hA2 hB2 e
    · obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
      · exact key k s s' (by rwa [zpow_natCast] at hn)
      · rw [zpow_neg, zpow_natCast, Perm.eq_inv_iff_eq] at hn
        exact (key k s' s hn.symm).symm
    · refine absurd ((congrArg (S.switch 0) (hfst n (φ, s))).symm.trans
        (congrArg Prod.fst hn).symm) ?_
      exact mul_zpow_apply_ne (Equiv.ext (S.switch_switch 0)) (Equiv.ext (S.switch_switch 1))
        S.switch_zero_ne S.switch_one_ne n φ

end Published2.Links.FlagSurface
