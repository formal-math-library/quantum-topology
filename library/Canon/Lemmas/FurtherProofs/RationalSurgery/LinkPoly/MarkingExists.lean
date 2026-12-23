/-
Markings of oriented link diagrams: existence, and moving the first passage of a component to
the end.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.DescentValue

/-!
# Existence of markings and rotation of a component

A marking of an oriented diagram (`LinkPoly.Descent.IsMarking`) gives a time to every passage of a
strand through a crossing, so that the times rise along every component from a first passage to a
last one and the components occupy disjoint intervals of time.

## Main results

* `LinkPoly.Descent.exists_cycle_times`: times with these properties exist for the cycles of any
  permutation of a finite set.
* `LinkPoly.Descent.exists_isMarking`: every oriented diagram has a marking.
* `LinkPoly.Descent.exists_isMarking_of_point`: there is a marking in which a given passage is
  the first passage of the last component.
* `LinkPoly.Descent.exists_rotate`: the first passage of a component of a marked diagram can be
  made its last passage, without changing the order of the other passages.
-/

namespace FurtherProofs.RationalSurgery.LinkPoly

open FurtherProofs.RationalSurgery

namespace Descent

open _root_.Diagram PD

/-- Times for the cycles of a permutation `σ` of a finite set, with given base points and a given
order of the cycles.  For a function `b` that chooses a point on the cycle of every point and an
injective numbering `e` of the points there is an injective function `t` to the natural numbers
that rises from each point to its image under `σ`, except at one point of every cycle, where it
falls from the largest value on the cycle to the smallest, and whose values on one cycle are all
smaller or all larger than its values on another cycle; on every cycle it is least at the base
point, and a cycle whose base point has a smaller number comes earlier. -/
theorem exists_cycle_times_of_base {α : Type*} [Finite α] (σ : Equiv.Perm α) (b : α → α)
    (hb : ∀ x, σ.SameCycle x (b x)) (hbc : ∀ x y, σ.SameCycle x y → b x = b y)
    (e : α → ℕ) (he : Function.Injective e) :
    ∃ t : α → ℕ, Function.Injective t ∧
      (∀ i, t i < t (σ i) ∨ ∀ j, σ.SameCycle i j → t (σ i) ≤ t j ∧ t j ≤ t i) ∧
      (∀ i j, ¬ σ.SameCycle i j → t i < t j → ∀ i' j', σ.SameCycle i i' → σ.SameCycle j j' →
        t i' < t j') ∧
      (∀ x, t (b x) ≤ t x) ∧ ∀ x y, e (b x) < e (b y) → t x < t y := by
  classical
  have hbσ : ∀ x, b (σ x) = b x := fun x =>
    hbc _ _ (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl σ x))
  -- the number of steps back to the base point
  have hex : ∀ x, ∃ k, ((σ⁻¹) ^ k) x = b x := fun x => by
    obtain ⟨k, -, hk⟩ := (Equiv.Perm.sameCycle_inv.2 (hb x)).exists_pow_eq'
    exact ⟨k, hk⟩
  let pos : α → ℕ := fun x => Nat.find (hex x)
  have hpos : ∀ x, ((σ⁻¹) ^ pos x) x = b x := fun x => Nat.find_spec (hex x)
  have hposM : ∀ x, pos x < orderOf σ⁻¹ := fun x => by
    obtain ⟨k, hkM, hk⟩ := (Equiv.Perm.sameCycle_inv.2 (hb x)).exists_pow_eq'
    exact lt_of_le_of_lt (Nat.find_min' (hex x) hk) hkM
  have hmin : ∀ x m, m < pos x → ((σ⁻¹) ^ m) x ≠ b x := fun x m hm => Nat.find_min (hex x) hm
  have hstep : ∀ x k, ((σ⁻¹) ^ (k + 1)) (σ x) = ((σ⁻¹) ^ k) x := fun x k => by
    rw [pow_succ, Equiv.Perm.mul_apply]
    exact congrArg _ (σ.symm_apply_apply x)
  have hsucc : ∀ x, σ x ≠ b x → pos (σ x) = pos x + 1 := by
    intro x hx
    apply le_antisymm
    · exact Nat.find_min' (hex (σ x)) (by rw [hstep, hpos x, hbσ])
    · by_contra hlt
      have h0 : pos (σ x) ≠ 0 := by
        intro h0
        have := hpos (σ x)
        rw [h0, pow_zero, Equiv.Perm.one_apply, hbσ] at this
        exact hx this
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have := hpos (σ x)
      rw [hk, hstep, hbσ] at this
      exact hmin x k (by omega) this
  have hlast : ∀ x, σ x = b x → pos (σ x) = 0 ∧ ∀ j, σ.SameCycle x j → pos j ≤ pos x := by
    intro x hx
    refine ⟨(Nat.find_eq_zero (hex (σ x))).2 (by rw [pow_zero, Equiv.Perm.one_apply, hbσ, hx]),
      fun j hj => ?_⟩
    by_contra hlt
    have hbj : b j = b x := (hbc x j hj).symm
    have h1 : ((σ⁻¹) ^ (pos x + 1)) (σ x) = b x := by rw [hstep, hpos x]
    rw [hx] at h1
    have hsplit : ((σ⁻¹) ^ pos j) j =
        ((σ⁻¹) ^ (pos x + 1)) (((σ⁻¹) ^ (pos j - (pos x + 1))) j) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add]
      congr 2
      omega
    have h2 : ((σ⁻¹) ^ (pos j - (pos x + 1))) j = b x :=
      ((σ⁻¹) ^ (pos x + 1)).injective (by rw [← hsplit, hpos j, hbj, h1])
    exact hmin j _ (by omega) (h2.trans hbj.symm)
  refine ⟨fun x => orderOf σ⁻¹ * e (b x) + pos x, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have hM : 0 < orderOf σ⁻¹ := lt_of_le_of_lt (Nat.zero_le _) (hposM x)
    have hdiv : ∀ z, (orderOf σ⁻¹ * e (b z) + pos z) / orderOf σ⁻¹ = e (b z) := fun z => by
      rw [Nat.mul_add_div hM, Nat.div_eq_of_lt (hposM z), add_zero]
    have hmod : ∀ z, (orderOf σ⁻¹ * e (b z) + pos z) % orderOf σ⁻¹ = pos z := fun z => by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (hposM z)]
    have hbxy : b x = b y := he (by rw [← hdiv x, ← hdiv y]; exact congrArg (· / orderOf σ⁻¹) hxy)
    have hpxy : pos x = pos y := by
      rw [← hmod x, ← hmod y]
      exact congrArg (· % orderOf σ⁻¹) hxy
    exact ((σ⁻¹) ^ pos x).injective (by rw [hpos x, hpxy, hpos y, hbxy])
  · intro i
    by_cases hi : σ i = b i
    · right
      intro j hj
      obtain ⟨h0, hle⟩ := hlast i hi
      have hbj : b j = b i := (hbc i j hj).symm
      have := hle j hj
      simp only [hbσ, hbj, h0]
      omega
    · left
      have hs := hsucc i hi
      simp only [hbσ, hs]
      omega
  · intro i j hij hlt i' j' hi' hj'
    have hbi' : b i' = b i := (hbc i i' hi').symm
    have hbj' : b j' = b j := (hbc j j' hj').symm
    have hne : e (b i) ≠ e (b j) := fun h =>
      hij ((hb i).trans ((he h) ▸ (hb j).symm))
    simp only [hbi', hbj']
    simp only at hlt
    have hpi := hposM i
    have hpi' := hposM i'
    have hpj := hposM j
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 : orderOf σ⁻¹ * (e (b i) + 1) ≤ orderOf σ⁻¹ * e (b j) := Nat.mul_le_mul_left _ h
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    · have h1 : orderOf σ⁻¹ * (e (b j) + 1) ≤ orderOf σ⁻¹ * e (b i) := Nat.mul_le_mul_left _ h
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
  · intro x
    have hbb : b (b x) = b x := (hbc x (b x) (hb x)).symm
    have h0 : pos (b x) = 0 :=
      (Nat.find_eq_zero (hex (b x))).2 (by rw [pow_zero, Equiv.Perm.one_apply, hbb])
    simp only [hbb, h0]
    omega
  · intro x y hxy
    have hpx := hposM x
    have h1 : orderOf σ⁻¹ * (e (b x) + 1) ≤ orderOf σ⁻¹ * e (b y) := Nat.mul_le_mul_left _ hxy
    rw [Nat.mul_add, Nat.mul_one] at h1
    show orderOf σ⁻¹ * e (b x) + pos x < orderOf σ⁻¹ * e (b y) + pos y
    omega

/-- Times for the cycles of a permutation `σ` of a finite set: an injective function `t` to the
natural numbers that rises from each point to its image under `σ`, except at one point of every
cycle, where it falls from the largest value on the cycle to the smallest, and whose values on one
cycle are all smaller or all larger than its values on another cycle. -/
theorem exists_cycle_times {α : Type*} [Finite α] (σ : Equiv.Perm α) :
    ∃ t : α → ℕ, Function.Injective t ∧
      (∀ i, t i < t (σ i) ∨ ∀ j, σ.SameCycle i j → t (σ i) ≤ t j ∧ t j ≤ t i) ∧
      ∀ i j, ¬ σ.SameCycle i j → t i < t j → ∀ i' j', σ.SameCycle i i' → σ.SameCycle j j' →
        t i' < t j' := by
  obtain ⟨t, h1, h2, h3, -, -⟩ := exists_cycle_times_of_base σ
    (fun x => (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x).out)
    (fun x => Equiv.Perm.SameCycle.symm
      (Quotient.exact (Quotient.out_eq (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x))))
    (fun x y h => congrArg Quotient.out (Quotient.sound (s := Equiv.Perm.SameCycle.setoid σ) h))
    (fun x => (Finite.equivFin α x : ℕ)) (Fin.val_injective.comp (Finite.equivFin α).injective)
  exact ⟨t, h1, h2, h3⟩

/-- Times for the cycles of a permutation `σ` of a finite set in which a given point `p` is the
first point of the last cycle: the time is least at `p` on the cycle of `p`, and the points of
the other cycles are earlier than `p`. -/
theorem exists_cycle_times_of_point {α : Type*} [Finite α] (σ : Equiv.Perm α) (p : α) :
    ∃ t : α → ℕ, Function.Injective t ∧
      (∀ i, t i < t (σ i) ∨ ∀ j, σ.SameCycle i j → t (σ i) ≤ t j ∧ t j ≤ t i) ∧
      (∀ i j, ¬ σ.SameCycle i j → t i < t j → ∀ i' j', σ.SameCycle i i' → σ.SameCycle j j' →
        t i' < t j') ∧
      (∀ j, σ.SameCycle p j → t p ≤ t j) ∧ ∀ j, ¬ σ.SameCycle p j → t j < t p := by
  classical
  have hout : ∀ x, σ.SameCycle x (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x).out := fun x =>
    Equiv.Perm.SameCycle.symm
      (Quotient.exact (Quotient.out_eq (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x)))
  obtain ⟨b, hbdef⟩ : ∃ b : α → α, b = fun x =>
      if σ.SameCycle p x then p else (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x).out :=
    ⟨_, rfl⟩
  have hbp : ∀ x, σ.SameCycle p x → b x = p := fun x hx => by rw [hbdef]; exact if_pos hx
  have hb : ∀ x, σ.SameCycle x (b x) := fun x => by
    by_cases hx : σ.SameCycle p x
    · rw [hbp x hx]; exact hx.symm
    · rw [hbdef]; simp only [if_neg hx]; exact hout x
  have hbc : ∀ x y, σ.SameCycle x y → b x = b y := fun x y hxy => by
    by_cases hx : σ.SameCycle p x
    · rw [hbp x hx, hbp y (hx.trans hxy)]
    · have hy : ¬ σ.SameCycle p y := fun hy => hx (hy.trans hxy.symm)
      rw [hbdef]
      simp only [if_neg hx, if_neg hy]
      exact congrArg Quotient.out (Quotient.sound (s := Equiv.Perm.SameCycle.setoid σ) hxy)
  obtain ⟨e, hedef⟩ : ∃ e : α → ℕ, e = fun x =>
      if x = p then Nat.card α else (Finite.equivFin α x : ℕ) := ⟨_, rfl⟩
  have hep : e p = Nat.card α := by rw [hedef]; exact if_pos rfl
  have hene : ∀ x, x ≠ p → e x = (Finite.equivFin α x : ℕ) := fun x hx => by
    rw [hedef]; exact if_neg hx
  have helt : ∀ x, x ≠ p → e x < Nat.card α := fun x hx => by
    rw [hene x hx]; exact (Finite.equivFin α x).isLt
  have he : Function.Injective e := by
    intro x y hxy
    by_cases hx : x = p
    · by_cases hy : y = p
      · rw [hx, hy]
      · have := helt y hy
        rw [hx, hep] at hxy
        omega
    · by_cases hy : y = p
      · have := helt x hx
        rw [hy, hep] at hxy
        omega
      · rw [hene x hx, hene y hy] at hxy
        exact (Finite.equivFin α).injective (Fin.val_injective hxy)
  obtain ⟨t, h1, h2, h3, h4, h5⟩ := exists_cycle_times_of_base σ b hb hbc e he
  have hpp : b p = p := hbp p (Equiv.Perm.SameCycle.refl σ p)
  refine ⟨t, h1, h2, h3, fun j hj => ?_, fun j hj => ?_⟩
  · have := h4 j
    rwa [hbp j hj] at this
  · refine h5 j p ?_
    rw [hpp, hep]
    refine helt _ fun hbj => hj ?_
    have := hb j
    rw [hbj] at this
    exact this.symm

/-- Every oriented diagram has a marking: on each component the passages are numbered from a
base passage on, and the components are put one after the other. -/
theorem exists_isMarking (X : Σ D : PD, D.Orientation) : ∃ t, IsMarking X t := by
  obtain ⟨t, hinj, hstep, hsep⟩ := exists_cycle_times (nextPass X.1)
  exact ⟨t, ⟨fun i j _ _ h => hinj h, fun i _ => hstep i,
    fun i j _ _ hij hlt => hsep i j hij hlt⟩⟩

/-- Every oriented diagram has a marking in which a given passage `p` is the first passage of
the last component: `p` has the least time on its component, and the passages of the other
components are earlier than `p`. -/
theorem exists_isMarking_of_point (X : Σ D : PD, D.Orientation) (p : X.1.Dart) :
    ∃ t, IsMarking X t ∧ (∀ j, (nextPass X.1).SameCycle p j → t p ≤ t j) ∧
      ∀ j, ¬ (nextPass X.1).SameCycle p j → t j < t p := by
  obtain ⟨t, hinj, hstep, hsep, h4, h5⟩ := exists_cycle_times_of_point (nextPass X.1) p
  exact ⟨t, ⟨fun i j _ _ h => hinj h, fun i _ => hstep i,
    fun i j _ _ hij hlt => hsep i j hij hlt⟩, h4, h5⟩

/-- Moving the base point of a component: if `p` is the first passage of its component for the
marking `t`, there is a marking `t'` for which `p` is the last passage of its component, while
the order of all other passages, and the position of the component of `p` among the other
components, are those of `t`. -/
theorem exists_rotate {X : Σ D : PD, D.Orientation} {t : X.1.Dart → ℕ} (ht : IsMarking X t)
    {p : X.1.Dart} (hp : X.2.out p = false)
    (hmin : ∀ j, (nextPass X.1).SameCycle p j → t p ≤ t j) :
    ∃ t' : X.1.Dart → ℕ, IsMarking X t' ∧ (∀ j, (nextPass X.1).SameCycle p j → t' j ≤ t' p) ∧
      (∀ i j, X.2.out i = false → X.2.out j = false → i ≠ p → j ≠ p → (t' i < t' j ↔ t i < t j)) ∧
      ∀ j, X.2.out j = false → ¬ (nextPass X.1).SameCycle p j → (t' p < t' j ↔ t p < t j) := by
  classical
  -- a passage of the component of `p` with the largest time
  obtain ⟨x, hxp, hxmax⟩ : ∃ x, (nextPass X.1).SameCycle p x ∧
      ∀ j, (nextPass X.1).SameCycle p j → t j ≤ t x := by
    have : Nonempty {j // (nextPass X.1).SameCycle p j} :=
      ⟨⟨p, Equiv.Perm.SameCycle.refl _ p⟩⟩
    obtain ⟨x, hx⟩ := Finite.exists_max fun j : {j // (nextPass X.1).SameCycle p j} => t j.1
    exact ⟨x.1, x.2, fun j hj => hx ⟨j, hj⟩⟩
  have hout : ∀ j, (nextPass X.1).SameCycle p j → X.2.out j = false := by
    intro j hj
    obtain ⟨n, rfl⟩ := hj.exists_nat_pow_eq
    induction n with
    | zero => exact hp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, out_nextPass]
      exact ih (Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ p))
  have hpp : (nextPass X.1).SameCycle p p := Equiv.Perm.SameCycle.refl _ p
  -- a passage of the component of `p` with the time of `p` is `p`
  have heq : ∀ j, (nextPass X.1).SameCycle p j → t j ≤ t p → j = p := fun j hj hle =>
    ht.injective j p (hout j hj) hp (le_antisymm hle (hmin j hj))
  -- the passage after `p` is the earliest of the other passages of the component
  have hsecond : ∀ j, (nextPass X.1).SameCycle p j → j ≠ p → t (nextPass X.1 p) ≤ t j := by
    intro j hj hjp
    have : Nonempty {k // (nextPass X.1).SameCycle p k ∧ k ≠ p} := ⟨⟨j, hj, hjp⟩⟩
    obtain ⟨m, hm⟩ :=
      Finite.exists_min fun k : {k // (nextPass X.1).SameCycle p k ∧ k ≠ p} => t k.1
    obtain ⟨m, hmp, hmne⟩ := m
    -- the passage `q` before `m`
    obtain ⟨q, hq⟩ : ∃ q, nextPass X.1 q = m := ⟨(nextPass X.1).symm m, Equiv.apply_symm_apply _ m⟩
    have hpq : (nextPass X.1).SameCycle p q := by
      rw [← hq] at hmp
      exact Equiv.Perm.sameCycle_apply_right.1 hmp
    have hqm : t q < t m := by
      rcases ht.step q (hout q hpq) with h | h
      · rwa [hq] at h
      · rw [hq] at h
        exact absurd (heq m hmp (h p hpq.symm).1) hmne
    have hqp : q = p := by
      by_contra hne
      exact absurd (hm ⟨q, hpq, hne⟩) (not_le.2 hqm)
    rw [← hqp, hq]
    exact hm ⟨j, hj, hjp⟩
  obtain ⟨t', ht'⟩ : ∃ t' : X.1.Dart → ℕ, t' = fun d => if d = p then 2 * t x + 1 else 2 * t d :=
    ⟨_, rfl⟩
  have tp : t' p = 2 * t x + 1 := by rw [ht']; exact if_pos rfl
  have tne : ∀ d, d ≠ p → t' d = 2 * t d := fun d hd => by rw [ht']; exact if_neg hd
  refine ⟨t', ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- different passages have different times
    intro i j hi hj hij
    by_cases hip : i = p
    · by_cases hjp : j = p
      · rw [hip, hjp]
      · rw [hip, tp, tne j hjp] at hij
        omega
    · by_cases hjp : j = p
      · rw [hjp, tp, tne i hip] at hij
        omega
      · rw [tne i hip, tne j hjp] at hij
        exact ht.injective i j hi hj (by omega)
  · -- the times rise along the components, with one fall
    intro i hi
    by_cases hip : i = p
    · rw [hip]
      right
      intro j hj
      by_cases hfix : nextPass X.1 p = p
      · have hjp : p = j := hj.eq_of_left hfix
        rw [hfix, ← hjp]
        exact ⟨le_rfl, le_rfl⟩
      · have hnext : (nextPass X.1).SameCycle p (nextPass X.1 p) :=
          Equiv.Perm.sameCycle_apply_right.2 hpp
        rw [tne _ hfix, tp]
        have hxn := hxmax _ hnext
        by_cases hjp : j = p
        · rw [hjp, tp]
          omega
        · rw [tne j hjp]
          have hxj := hxmax j hj
          have := hsecond j hj hjp
          omega
    · by_cases hsp : nextPass X.1 i = p
      · left
        have hpi : (nextPass X.1).SameCycle p i := by
          rw [← hsp]
          exact Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ i)
        have := hxmax i hpi
        rw [tne i hip, hsp, tp]
        omega
      · rw [tne i hip, tne _ hsp]
        rcases ht.step i hi with h | h
        · left
          omega
        · right
          have hnot : ¬ (nextPass X.1).SameCycle p i := by
            intro hpi
            have hpn : (nextPass X.1).SameCycle p (nextPass X.1 i) :=
              hpi.trans (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ i))
            exact hsp (heq _ hpn (h p hpi.symm).1)
          intro j hj
          have hjp : j ≠ p := by
            rintro rfl
            exact hnot hj.symm
          have := h j hj
          rw [tne j hjp]
          omega
  · -- the components occupy disjoint intervals
    intro i j hi hj hij hlt i' j' hi' hj'
    by_cases hpi : (nextPass X.1).SameCycle p i
    · have hpj : ¬ (nextPass X.1).SameCycle p j := fun h => hij (hpi.symm.trans h)
      have hjp : j ≠ p := by
        rintro rfl
        exact hpj hpp
      have hj'p : j' ≠ p := by
        rintro rfl
        exact hpj hj'.symm
      have hpj_lt : t p < t j := by
        by_cases hip : i = p
        · rw [hip, tp, tne j hjp] at hlt
          have := hxmax p hpp
          omega
        · rw [tne i hip, tne j hjp] at hlt
          exact ht.separated i j hi hj hij (by omega) p j hpi.symm (Equiv.Perm.SameCycle.refl _ j)
      have hall : ∀ y, (nextPass X.1).SameCycle p y → t y < t j' := fun y hy =>
        ht.separated p j hp hj hpj hpj_lt y j' hy hj'
      rw [tne j' hj'p]
      by_cases hi'p : i' = p
      · rw [hi'p, tp]
        have := hall x hxp
        omega
      · rw [tne i' hi'p]
        have := hall i' (hpi.trans hi')
        omega
    · have hip : i ≠ p := by
        rintro rfl
        exact hpi hpp
      have hi'p : i' ≠ p := by
        rintro rfl
        exact hpi hi'.symm
      by_cases hpj : (nextPass X.1).SameCycle p j
      · have hix : t i < t x := by
          by_cases hjp : j = p
          · rw [hjp, tne i hip, tp] at hlt
            have hne : t i ≠ t x := fun h =>
              hpi ((ht.injective i x hi (hout x hxp) h) ▸ hxp)
            omega
          · rw [tne i hip, tne j hjp] at hlt
            have := hxmax j hpj
            omega
        have hall : ∀ y, (nextPass X.1).SameCycle p y → t i' < t y := fun y hy =>
          ht.separated i x hi (hout x hxp) (fun h => hpi (hxp.trans h.symm)) hix i' y hi'
            (hxp.symm.trans hy)
        rw [tne i' hi'p]
        by_cases hj'p : j' = p
        · rw [hj'p, tp]
          have := hall x hxp
          omega
        · rw [tne j' hj'p]
          have := hall j' (hpj.trans hj')
          omega
      · have hjp : j ≠ p := by
          rintro rfl
          exact hpj hpp
        have hj'p : j' ≠ p := by
          rintro rfl
          exact hpj hj'.symm
        rw [tne i hip, tne j hjp] at hlt
        rw [tne i' hi'p, tne j' hj'p]
        have := ht.separated i j hi hj hij (by omega) i' j' hi' hj'
        omega
  · -- `p` is the last passage of its component
    intro j hj
    by_cases hjp : j = p
    · rw [hjp]
    · rw [tne j hjp, tp]
      have := hxmax j hj
      omega
  · -- the order of the other passages is kept
    intro i j _ _ hip hjp
    rw [tne i hip, tne j hjp]
    omega
  · -- the position of the component of `p` among the other components is kept
    intro j hj hpj
    have hjp : j ≠ p := by
      rintro rfl
      exact hpj hpp
    rw [tp, tne j hjp]
    constructor
    · intro h
      exact ht.separated x j (hout x hxp) hj (fun hxj => hpj (hxp.trans hxj)) (by omega) p j
        hxp.symm (Equiv.Perm.SameCycle.refl _ j)
    · intro h
      have := ht.separated p j hp hj hpj h x j hxp (Equiv.Perm.SameCycle.refl _ j)
      omega

end Descent

end FurtherProofs.RationalSurgery.LinkPoly
