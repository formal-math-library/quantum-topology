/-
Contraction of the value of a surface datum computes the datum of the glued surface.
-/
import Canon.Lemmas.Frobenius.OpenClosed.StateSumValue

/-!
# Gluing and the value of a surface datum

If two circles, or two intervals, of a datum are evaluated at two arguments and the other pieces
avoid these arguments, then plugging the copairing into the two arguments gives the value of the
datum of the glued surface.  With the five rules of `StateSumRules` this is bookkeeping of the
components and of the boundary cycles.

## Main results

* `OpenClosedTFT.StateSum.value_glueCircles`
* `OpenClosedTFT.StateSum.value_glueIntervals`
-/

open CategoryTheory MonoidalCategory SymmetricWord

universe w₁ w₂ w₃ w w' v u

namespace SymmetricWord.Multi

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  {ν : Type w} [DecidableEq ν] {X : ν → V} {M : V} [MonObj M]

/-- A list product avoids a name which all factors avoid. -/
theorem Avoids.listProd {x : ν} : ∀ {l : List (Multi X M)}, (∀ f ∈ l, Avoids x f) → Avoids x l.prod
  | [], _ => by rw [List.prod_nil]; exact avoids_one x
  | a :: l, h => by
    rw [List.prod_cons]
    exact (h a List.mem_cons_self).mul
      (Avoids.listProd fun f hf => h f (List.mem_cons_of_mem a hf))

/-- A power avoids a name which the base avoids. -/
theorem Avoids.pow {x : ν} {f : Multi X M} (h : Avoids x f) (n : ℕ) : Avoids x (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact avoids_one x
  | succ n ih => rw [pow_succ]; exact ih.mul h

/-- A finite product avoids a name which all factors avoid. -/
theorem Avoids.finsetProd [IsCommMonObj M] {ι : Type*} {x : ν} {s : Finset ι}
    {f : ι → Multi X M} (h : ∀ i ∈ s, Avoids x (f i)) : Avoids x (∏ i ∈ s, f i) := by
  rw [← Finset.prod_map_toList]
  exact Avoids.listProd fun g hg => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
    exact h i (Finset.mem_toList.1 hi)

end SymmetricWord.Multi

namespace OpenClosedTFT

section CycleProd

variable {α : Type*} [Finite α] [DecidableEq α] {β : Type*} [CommMonoid β] {σ : Equiv.Perm α}
  {f : List α → β}

/-- The product over the cycles in a disjoint union of closed sets. -/
theorem cycleProd_union (hf : ∀ L n, f (L.rotate n) = f L) {s t : Finset α}
    (hs : ∀ x, σ x ∈ s ↔ x ∈ s) (ht : ∀ x, σ x ∈ t ↔ x ∈ t) (hd : Disjoint s t) :
    cycleProd σ f (s ∪ t) = cycleProd σ f s * cycleProd σ f t := by
  obtain ⟨Ls, a₁, a₂, a₃, a₄⟩ := exists_cycleLists s hs
  obtain ⟨Lt, b₁, b₂, b₃, b₄⟩ := exists_cycleLists t ht
  rw [← prod_map_eq_cycleProd hf a₁ a₂ a₃ a₄, ← prod_map_eq_cycleProd hf b₁ b₂ b₃ b₄,
    ← prod_map_eq_cycleProd hf (Ls := Ls ++ Lt), List.map_append, List.prod_append]
  · exact fun L hL => (List.mem_append.1 hL).elim (a₁ L) (b₁ L)
  · exact fun L hL => (List.mem_append.1 hL).elim (a₂ L) (b₂ L)
  · rw [List.flatten_append, List.nodup_append]
    exact ⟨a₃, b₃, fun x hx y hy e =>
      Finset.disjoint_left.1 hd ((a₄ x).1 hx) (e ▸ (b₄ y).1 hy)⟩
  · intro x; simp [a₄, b₄]

/-- A set closed under a permutation stays closed when a cycle is taken out. -/
theorem mem_sdiff_cycle {s : Finset α} (hs : ∀ x, σ x ∈ s ↔ x ∈ s) {L : List α}
    (hL : IsCycleList σ L) (x : α) : σ x ∈ s \ L.toFinset ↔ x ∈ s \ L.toFinset := by
  simp only [Finset.mem_sdiff, hs, List.mem_toFinset]
  refine and_congr_right fun _ => not_congr ⟨fun h => ?_, hL.apply_mem⟩
  rw [hL.mem_iff_sameCycle σ h]
  exact Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl σ x)

omit [DecidableEq α] in
/-- The cycle of a point in a closed set lies in the set. -/
theorem orbitList_subset {s : Finset α} (hs : ∀ x, σ x ∈ s ↔ x ∈ s) {a : α} (ha : a ∈ s) :
    ∀ x ∈ orbitList σ a, x ∈ s := by
  intro x hx
  obtain ⟨k, rfl⟩ :=
    (((isCycleList_orbitList σ a).mem_iff_sameCycle σ (mem_orbitList σ a)).1 hx).exists_nat_pow_eq
  clear hx
  induction k with
  | zero => simpa using ha
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact (hs _).2 ih

/-- The cycle of a point splits off. -/
theorem cycleProd_eq_mul (hf : ∀ L n, f (L.rotate n) = f L) {s : Finset α}
    (hs : ∀ x, σ x ∈ s ↔ x ∈ s) {a : α} (ha : a ∈ s) :
    cycleProd σ f s =
      f (orbitList σ a) * cycleProd σ f (s \ (orbitList σ a).toFinset) := by
  have h := cycleProd_split (σ := σ) (s := s) hf (mem_sdiff_cycle hs (isCycleList_orbitList σ a))
    (isCycleList_orbitList σ a) (nodup_orbitList σ a) (fun x hx => by simp [hx]) fun x => by
      simp only [Finset.mem_sdiff, List.mem_toFinset]
      by_cases hx : x ∈ orbitList σ a <;> simp [hx, orbitList_subset hs ha]
  rw [h, if_neg (List.ne_nil_of_mem (mem_orbitList σ a)), pow_zero, one_mul]

end CycleProd

namespace SurfaceDatum

variable {γ : Type w₁} {α : Type w₂} (d : SurfaceDatum.{w₁, w₂, w₃} γ α) {p q : d.Comp}

/-- The components which merge to a given one. -/
theorem merge_eq_iff {z : d.Comp} {r : d.Merged p q} :
    d.merge p q z = r ↔ ((r : d.Comp) = p ∧ (z = p ∨ z = q)) ∨ ((r : d.Comp) ≠ p ∧ z = r) := by
  rw [Subtype.ext_iff]
  by_cases hz : z = q
  · subst hz
    rw [merge_right]
    constructor
    · intro h; exact Or.inl ⟨h.symm, Or.inr rfl⟩
    · rintro (h | h)
      · exact h.1.symm
      · exact absurd h.2 ((r.2.resolve_left h.1).symm)
  · rw [d.merge_of_ne p q hz]
    constructor
    · intro h
      by_cases hp : (r : d.Comp) = p
      · exact Or.inl ⟨hp, Or.inl (h.trans hp)⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (h | h)
      · exact (h.2.resolve_right hz).trans h.1.symm
      · exact h.2

end SurfaceDatum

/-- A product over merged components and the product over all components share the factor of
the components which are not merged. -/
theorem prod_merged {γ : Type w₁} {α : Type w₂} {d : SurfaceDatum.{w₁, w₂, w₃} γ α} {p q : d.Comp}
    [Fintype d.Comp] [DecidableEq d.Comp] [Fintype (d.Merged p q)] {β : Type*} [CommMonoid β]
    (f : d.Comp → β) (f' : d.Merged p q → β) (h : ∀ r : d.Merged p q, (r : d.Comp) ≠ p → f' r = f r) :
    ∏ r, f r = (f p * if p = q then 1 else f q) * ∏ r ∈ (Finset.univ.erase p).erase q, f r ∧
      ∏ r, f' r = f' ⟨p, Or.inl rfl⟩ * ∏ r ∈ (Finset.univ.erase p).erase q, f r := by
  classical
  constructor
  · rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ p)]
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [if_neg hpq, mul_assoc]
      congr 1
      exact (Finset.mul_prod_erase _ f (by simp [Ne.symm hpq])).symm
  · rw [← Finset.mul_prod_erase Finset.univ f' (Finset.mem_univ ⟨p, Or.inl rfl⟩)]
    congr 1
    refine Finset.prod_bij (fun r _ => (r : d.Comp)) ?_ ?_ ?_ ?_
    · intro r hr
      have hne : (r : d.Comp) ≠ p := fun e => (Finset.mem_erase.1 hr).1 (Subtype.ext e)
      simp [hne, r.2.resolve_left hne]
    · exact fun r _ r' _ e => Subtype.ext e
    · intro z hz
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hz
      exact ⟨⟨z, Or.inr hz.1⟩, by simpa [Subtype.ext_iff] using hz.2, rfl⟩
    · intro r hr
      exact h r fun e => (Finset.mem_erase.1 hr).1 (Subtype.ext e)

namespace StateSum

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  (K : KnowledgeableFrobenius V)

section

variable {ν : Type w} [DecidableEq ν] {X : ν → V} {γ : Type w₁} {α : Type w₂} [Finite α]
  (P : γ → Multi X K.C) (Q : α → Multi X K.A)

/-- The element of a component with given genus, windows, circles and intervals. -/
noncomputable abbrev bodyValue (σ : Equiv.Perm α) (g n : ℕ) (S : Finset γ) (T : Finset α) :
    Multi X K.C :=
  handleElement K ^ g * cycleValue K Q [] ^ n * (∏ c ∈ S, P c) * cycleProd σ (cycleValue K Q) T

variable {K P Q}

omit [Finite α] in
/-- A cycle value avoids a name which its factors avoid. -/
theorem avoids_cycleValue {x : ν} {L : List α} (h : ∀ a ∈ L, (Q a).Avoids x) :
    (cycleValue K Q L).Avoids x :=
  (Multi.Avoids.listProd fun f hf => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hf
    exact h a ha).map _

/-- The element of a component avoids a name which its pieces avoid. -/
theorem avoids_bodyValue {x : ν} {σ : Equiv.Perm α} (g n : ℕ) {S : Finset γ} {T : Finset α}
    (hT : ∀ a, σ a ∈ T ↔ a ∈ T) (hP : ∀ c ∈ S, (P c).Avoids x) (hQ : ∀ a ∈ T, (Q a).Avoids x) :
    (bodyValue K P Q σ g n S T).Avoids x := by
  refine Multi.Avoids.mul (Multi.Avoids.mul (Multi.Avoids.mul ?_ ?_) ?_) ?_
  · exact (Multi.avoids_point x _).pow _
  · exact (avoids_cycleValue fun a ha => absurd ha List.not_mem_nil).pow _
  · exact Multi.Avoids.finsetProd hP
  · obtain ⟨Ls, h₁, h₂, h₃, h₄⟩ := exists_cycleLists T hT
    rw [← prod_map_eq_cycleProd (cycleValue_rotate K Q) h₁ h₂ h₃ h₄]
    exact Multi.Avoids.listProd fun f hf => by
      obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hf
      exact avoids_cycleValue fun a ha => hQ a ((h₄ a).1 (List.mem_flatten.2 ⟨L, hL, ha⟩))

/-- The elements of two components multiply to the element of their union. -/
theorem bodyValue_mul [DecidableEq γ] [DecidableEq α] {σ : Equiv.Perm α} (g g' n n' : ℕ)
    {S S' : Finset γ} {T T' : Finset α} (hS : Disjoint S S') (hT : Disjoint T T')
    (hTσ : ∀ a, σ a ∈ T ↔ a ∈ T) (hT'σ : ∀ a, σ a ∈ T' ↔ a ∈ T') :
    bodyValue K P Q σ g n S T * bodyValue K P Q σ g' n' S' T' =
      bodyValue K P Q σ (g + g') (n + n') (S ∪ S') (T ∪ T') := by
  rw [bodyValue, bodyValue, bodyValue, Finset.prod_union hS,
    cycleProd_union (cycleValue_rotate K Q) hTσ hT'σ hT, pow_add, pow_add]
  simp only [mul_assoc, mul_comm, mul_left_comm]

omit [Finite α] in
/-- An element of a component in which a circle is split off. -/
theorem bodyValue_erase [DecidableEq γ] (σ : Equiv.Perm α) (g n : ℕ) {S : Finset γ} (T : Finset α)
    {c : γ} (hc : c ∈ S) :
    bodyValue K P Q σ g n S T = bodyValue K P Q σ g n (S.erase c) T * P c := by
  rw [bodyValue, bodyValue, ← Finset.mul_prod_erase S P hc]
  simp only [mul_assoc, mul_comm]

/-- An element of a component in which a boundary cycle is split off. -/
theorem bodyValue_cycle [DecidableEq α] (σ : Equiv.Perm α) (g n : ℕ) (S : Finset γ)
    {T : Finset α} (hT : ∀ a, σ a ∈ T ↔ a ∈ T) {a : α} (ha : a ∈ T) :
    bodyValue K P Q σ g n S T =
      bodyValue K P Q σ g n S (T \ (orbitList σ a).toFinset) *
        cycleValue K Q (orbitList σ a) := by
  rw [bodyValue, bodyValue, cycleProd_eq_mul (cycleValue_rotate K Q) hT ha]
  simp only [mul_assoc, mul_comm, mul_left_comm]

end

variable {γ₀ : Type w} {α₀ : Type w'} [DecidableEq γ₀] [DecidableEq α₀] {γ : Type w₁}
  {α : Type w₂} [Fintype γ] [Fintype α] (d : SurfaceDatum.{w₁, w₂, w₃} γ α)
  {P : γ → Multi (pieceObj K (γ := γ₀) (α := α₀)) K.C}
  {Q : α → Multi (pieceObj K (γ := γ₀) (α := α₀)) K.A}

open Classical in
/-- Plugging the copairing into two circles of a value gives the value of the glued datum. -/
theorem value_glueCircles {x y : γ₀} (hxy : x ≠ y) {c c' : γ} (hcc : c ≠ c')
    (hc : P c = circleArg K x) (hc' : P c' = circleArg K y)
    (hP : ∀ z, z ≠ c → z ≠ c' → (P z).Avoids (.inl x) ∧ (P z).Avoids (.inl y))
    (hQ : ∀ z, (Q z).Avoids (.inl x) ∧ (Q z).Avoids (.inl y)) :
    glueCirclesMap K x y (value K d P Q) =
      value K (d.glueCircles c c') (fun z => P z.1) Q := by
  let := Fintype.ofFinite d.Comp
  let : Fintype (d.glueCircles c c').Comp := Fintype.ofFinite _
  set p := d.circ c with hp
  set q := d.circ c' with hq
  let S := fun r => Finset.univ.filter fun z => d.circ z = r
  let T := fun r => Finset.univ.filter fun z => d.intv z = r
  let f := fun r => counitC K (componentValue K d P Q r)
  let f' : d.Merged p q → Multi (pieceObj K) (𝟙_ V) := fun r =>
    counitC K (componentValue K (d.glueCircles c c') (fun z => P z.1) Q r)
  -- the new component value
  have hnew : ∀ r : d.Merged p q,
      componentValue K (d.glueCircles c c') (fun z => P z.1) Q r =
        bodyValue K P Q d.succ ((d.glueCircles c c').genus r) ((d.glueCircles c c').windows r)
          ((Finset.univ.filter fun z => d.merge p q (d.circ z) = r).filter
            fun z => z ≠ c ∧ z ≠ c')
          (Finset.univ.filter fun z => d.merge p q (d.intv z) = r) := by
    intro r
    unfold componentValue
    rw [bodyValue]
    congr 2
    refine Finset.prod_bij (fun z _ => (z.1 : γ)) ?_ ?_ ?_ ?_
    · intro z hz
      erw [Finset.mem_filter] at hz
      simpa [SurfaceDatum.glueCircles, z.2] using hz.2
    · exact fun z _ z' _ e => Subtype.ext e
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨⟨z, hz.2⟩, ?_, rfl⟩
      erw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hz.1⟩
    · exact fun _ _ => rfl
    · ext z
      erw [Finset.mem_filter, Finset.mem_filter]
      rfl
  have hother : ∀ r : d.Merged p q, (r : d.Comp) ≠ p → f' r = f r := by
    intro r hr
    have hrq : (r : d.Comp) ≠ q := r.2.resolve_left hr
    simp only [f, f', hnew]
    congr 1
    have e₁ : (d.glueCircles c c').genus r = d.genus r := by
      simp [SurfaceDatum.glueCircles, SurfaceDatum.mergeCount, ← hp, hr]
    have e₂ : (d.glueCircles c c').windows r = d.windows r := by
      simp [SurfaceDatum.glueCircles, SurfaceDatum.mergeCount, ← hp, hr]
    rw [e₁, e₂, componentValue, bodyValue]
    congr 2
    · refine Finset.prod_congr ?_ fun _ _ => rfl
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SurfaceDatum.merge_eq_iff]
      constructor
      · rintro ⟨h | h, -⟩
        · exact absurd h.1 hr
        · exact h.2
      · intro h
        exact ⟨Or.inr ⟨hr, h⟩, fun e => hr (by rw [← h, e]), fun e => hrq (by rw [← h, e])⟩
    · ext z
      simp [SurfaceDatum.merge_eq_iff, hr]
  let : Fintype (d.Merged p q) := Fintype.ofFinite _
  obtain ⟨h₁, h₂⟩ := prod_merged f f' hother
  rw [value_eq K d P Q, h₁]
  refine Eq.trans ?_ (Eq.trans h₂.symm (value_eq K (d.glueCircles c c') _ Q).symm)
  have hTσ : ∀ r a, d.succ a ∈ T r ↔ a ∈ T r := fun r a => by simp [T, d.intv_succ]
  have hcompat : ∀ r, r ≠ p → r ≠ q → (f r).Avoids (.inl x) ∧ (f r).Avoids (.inl y) := by
    intro r h₁ h₂
    have : ∀ z ∈ S r, z ≠ c ∧ z ≠ c' := fun z hz => by
      simp only [S, Finset.mem_filter] at hz
      exact ⟨fun e => h₁ (by rw [← hz.2, e]), fun e => h₂ (by rw [← hz.2, e])⟩
    exact ⟨(avoids_bodyValue _ _ (hTσ r)
        (fun z hz => (hP z (this z hz).1 (this z hz).2).1) (fun a _ => (hQ a).1)).map _,
      (avoids_bodyValue _ _ (hTσ r)
        (fun z hz => (hP z (this z hz).1 (this z hz).2).2) (fun a _ => (hQ a).2)).map _⟩
  rw [glueCirclesMap, Multi.contract_mul_left (M := 𝟙_ V)]
  rotate_left
  · exact Multi.Avoids.finsetProd fun r hr => by
      simp only [Finset.mem_erase] at hr
      exact (hcompat r hr.2.1 hr.1).1
  · exact Multi.Avoids.finsetProd fun r hr => by
      simp only [Finset.mem_erase] at hr
      exact (hcompat r hr.2.1 hr.1).2
  congr 1
  have hcS : c ∈ S p := by simp [S, ← hp]
  have hc'S : c' ∈ S q := by simp [S, ← hq]
  have hgen : (d.glueCircles c c').genus ⟨p, Or.inl rfl⟩ =
      d.genus p + (if p = q then 0 else d.genus q) + if p = q then 1 else 0 := by
    simp only [SurfaceDatum.glueCircles, SurfaceDatum.mergeCount, ← hp, ← hq]
    by_cases h : p = q <;> simp [h]
  have hwin : (d.glueCircles c c').windows ⟨p, Or.inl rfl⟩ =
      d.windows p + if p = q then 0 else d.windows q := by
    simp only [SurfaceDatum.glueCircles, SurfaceDatum.mergeCount, ← hp, ← hq]
    by_cases h : p = q <;> simp [h]
  simp only [f, f', hnew, hgen, hwin]
  by_cases hpq : p = q
  · rw [if_pos hpq, if_pos hpq, if_pos hpq, if_pos hpq, mul_one, add_zero, add_zero]
    have e₁ : ((Finset.univ.filter fun z => d.merge p q (d.circ z) = ⟨p, Or.inl rfl⟩).filter
        fun z => z ≠ c ∧ z ≠ c') = ((S p).erase c).erase c' := by
      ext z
      simp [S, SurfaceDatum.merge_eq_iff, ← hpq]
      tauto
    have e₂ : (Finset.univ.filter fun z => d.merge p q (d.intv z) = ⟨p, Or.inl rfl⟩) = T p := by
      ext z
      simp [T, SurfaceDatum.merge_eq_iff, ← hpq]
    rw [e₁, e₂]
    have hold : componentValue K d P Q p =
        bodyValue K P Q d.succ (d.genus p) (d.windows p) (((S p).erase c).erase c') (T p) *
          circleArg K x * circleArg K y := by
      rw [← hc, ← hc', mul_assoc, mul_comm (P c), ← mul_assoc,
        ← bodyValue_erase _ _ _ _ (Finset.mem_erase.2 ⟨hcc.symm, hpq ▸ hc'S⟩),
        ← bodyValue_erase _ _ _ _ hcS]
      rfl
    have hav : ∀ n : γ₀, n = x ∨ n = y →
        (bodyValue K P Q d.succ (d.genus p) (d.windows p) (((S p).erase c).erase c') (T p)).Avoids
          (.inl n) := by
      intro n hn
      refine avoids_bodyValue _ _ (hTσ p) (fun z hz => ?_) (fun a _ => ?_)
      · simp only [Finset.mem_erase] at hz
        rcases hn with rfl | rfl
        · exact (hP z hz.2.1 hz.1).1
        · exact (hP z hz.2.1 hz.1).2
      · rcases hn with rfl | rfl
        · exact (hQ a).1
        · exact (hQ a).2
    rw [hold, counitC, Multi.contract_map, ← glueCirclesMap,
      contract_circles_same K hxy (hav x (Or.inl rfl)) (hav y (Or.inr rfl))]
    congr 1
    rw [bodyValue, bodyValue, pow_succ]
    simp only [mul_assoc, mul_comm, mul_left_comm]
  · rw [if_neg hpq, if_neg hpq, if_neg hpq, if_neg hpq, add_zero]
    have e₁ : ((Finset.univ.filter fun z => d.merge p q (d.circ z) = ⟨p, Or.inl rfl⟩).filter
        fun z => z ≠ c ∧ z ≠ c') = (S p).erase c ∪ (S q).erase c' := by
      ext z
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, SurfaceDatum.merge_eq_iff,
        ne_eq, not_true_eq_false, false_and, or_false, Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro ⟨h | h, h₁, h₂⟩
        · exact Or.inl ⟨h₁, h⟩
        · exact Or.inr ⟨h₂, h⟩
      · rintro (⟨h₁, h⟩ | ⟨h₁, h⟩)
        · exact ⟨Or.inl h, h₁, fun e => hpq (by rw [← h, e])⟩
        · exact ⟨Or.inr h, fun e => hpq (by rw [← h, e]), h₁⟩
    have e₂ : (Finset.univ.filter fun z => d.merge p q (d.intv z) = ⟨p, Or.inl rfl⟩) =
        T p ∪ T q := by
      ext z
      simp [T, SurfaceDatum.merge_eq_iff]
    have hdS : Disjoint ((S p).erase c) ((S q).erase c') := by
      simp only [Finset.disjoint_left, Finset.mem_erase, S, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact fun z h h' => hpq (h.2.symm.trans h'.2)
    have hdT : Disjoint (T p) (T q) := by
      simp only [Finset.disjoint_left, T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun z h h' => hpq (h.symm.trans h')
    have hav : ∀ r (k : γ) (n : γ₀), (r = p ∧ k = c ∨ r = q ∧ k = c') → (n = x ∨ n = y) →
        (bodyValue K P Q d.succ (d.genus r) (d.windows r) ((S r).erase k) (T r)).Avoids
          (.inl n) := by
      intro r k n hr hn
      refine avoids_bodyValue _ _ (hTσ r) (fun z hz => ?_) (fun a _ => ?_)
      · simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        have hz' : z ≠ c ∧ z ≠ c' := by
          rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hz.1, fun e => hpq (by rw [← hz.2, e])⟩
          · exact ⟨fun e => hpq (by rw [← hz.2, e]), hz.1⟩
        rcases hn with rfl | rfl
        · exact (hP z hz'.1 hz'.2).1
        · exact (hP z hz'.1 hz'.2).2
      · rcases hn with rfl | rfl
        · exact (hQ a).1
        · exact (hQ a).2
    rw [show componentValue K d P Q p = _ * P c from bodyValue_erase _ _ _ _ hcS,
      show componentValue K d P Q q = _ * P c' from bodyValue_erase _ _ _ _ hc'S, hc, hc',
      ← glueCirclesMap,
      contract_circles_ne K hxy (hav p c x (Or.inl ⟨rfl, rfl⟩) (Or.inl rfl))
        (hav p c y (Or.inl ⟨rfl, rfl⟩) (Or.inr rfl)) (hav q c' x (Or.inr ⟨rfl, rfl⟩) (Or.inl rfl))
        (hav q c' y (Or.inr ⟨rfl, rfl⟩) (Or.inr rfl)),
      bodyValue_mul _ _ _ _ hdS hdT (hTσ p) (hTσ q), e₁, e₂]

omit [Fintype γ] in
/-- The intervals outside the glued cycles keep their cycles. -/
theorem cycleProd_gluedSucc [DecidableEq α] {a b : α} (hab : a ≠ b) {U : Finset α}
    (hU : ∀ z, d.succ z ∈ U ↔ z ∈ U) (haU : a ∉ U) (hbU : b ∉ U) :
    cycleProd (SurfaceDatum.gluedSucc d.succ a b) (cycleValue K Q) U =
        cycleProd d.succ (cycleValue K Q) U ∧
      ∀ z, SurfaceDatum.gluedSucc d.succ a b z ∈ U ↔ z ∈ U := by
  have key : ∀ z ∈ U, SurfaceDatum.gluedSucc d.succ a b z = d.succ z := fun z hz => by
    rw [gluedSucc_apply hab (fun e => haU (e ▸ hz)) (fun e => hbU (e ▸ hz)),
      if_neg fun e : d.succ z = a => haU (e ▸ (hU z).2 hz),
      if_neg fun e : d.succ z = b => hbU (e ▸ (hU z).2 hz)]
  refine ⟨cycleProd_congr (cycleValue_rotate K Q) hU key, fun z => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h' : d.succ.symm (SurfaceDatum.gluedSucc d.succ a b z) ∈ U :=
      (hU _).1 (by rwa [Equiv.apply_symm_apply])
    have e := key _ h'
    rw [Equiv.apply_symm_apply] at e
    rwa [(SurfaceDatum.gluedSucc d.succ a b).injective e] at h'
  · rw [key z h]; exact (hU z).2 h

variable {d}

omit [Fintype γ] in
/-- A component element avoids the glued arguments when its intervals avoid them. -/
theorem avoids_glued {x y : α₀} {a b : α} (hP : ∀ z, (P z).Avoids (.inr x) ∧ (P z).Avoids (.inr y))
    (hQ : ∀ z, z ≠ a → z ≠ b → (Q z).Avoids (.inr x) ∧ (Q z).Avoids (.inr y)) (g n : ℕ)
    (S : Finset γ) {U : Finset α} (hU : ∀ z, d.succ z ∈ U ↔ z ∈ U) (haU : a ∉ U) (hbU : b ∉ U) :
    (bodyValue K P Q d.succ g n S U).Avoids (.inr x) ∧
      (bodyValue K P Q d.succ g n S U).Avoids (.inr y) :=
  ⟨avoids_bodyValue g n hU (fun z _ => (hP z).1)
      (fun z hz => (hQ z (fun e => haU (e ▸ hz)) (fun e => hbU (e ▸ hz))).1),
    avoids_bodyValue g n hU (fun z _ => (hP z).2)
      (fun z hz => (hQ z (fun e => haU (e ▸ hz)) (fun e => hbU (e ▸ hz))).2)⟩

omit [Fintype α] in
/-- A product of intervals other than the glued ones avoids their arguments. -/
theorem avoids_glued_list {x y : α₀} {a b : α}
    (hQ : ∀ z, z ≠ a → z ≠ b → (Q z).Avoids (.inr x) ∧ (Q z).Avoids (.inr y)) {L : List α}
    (hL : ∀ z ∈ L, z ≠ a ∧ z ≠ b) :
    ((L.map Q).prod).Avoids (.inr x) ∧ ((L.map Q).prod).Avoids (.inr y) :=
  ⟨Multi.Avoids.listProd fun g hg => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hg
      exact (hQ z (hL z hz).1 (hL z hz).2).1,
    Multi.Avoids.listProd fun g hg => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hg
      exact (hQ z (hL z hz).1 (hL z hz).2).2⟩

variable (d)

omit [Fintype γ] in
/-- Gluing two intervals of one boundary cycle. -/
theorem contract_sameCycle [DecidableEq α] {x y : α₀} (hxy : x ≠ y) {a b : α} (hab : a ≠ b)
    (ha : Q a = intervalArg K x) (hb : Q b = intervalArg K y)
    (hP : ∀ z, (P z).Avoids (.inr x) ∧ (P z).Avoids (.inr y))
    (hQ : ∀ z, z ≠ a → z ≠ b → (Q z).Avoids (.inr x) ∧ (Q z).Avoids (.inr y)) (g n : ℕ)
    (S : Finset γ) {T : Finset α} (hT : ∀ z, d.succ z ∈ T ↔ z ∈ T) (haT : a ∈ T)
    (hs : d.succ.SameCycle a b) :
    glueIntervalsMap K x y (counitC K (bodyValue K P Q d.succ g n S T)) =
      counitC K (bodyValue K P Q (SurfaceDatum.gluedSucc d.succ a b) g
        (n + SurfaceDatum.newWindows d.succ a b) S (T.filter fun z => z ≠ a ∧ z ≠ b)) := by
  obtain ⟨L, hL⟩ := exists_orbitList_eq_cons d.succ a
  have hcA : IsCycleList d.succ (a :: L) := hL ▸ isCycleList_orbitList d.succ a
  have hnA : (a :: L).Nodup := hL ▸ nodup_orbitList d.succ a
  have hbL : b ∈ L := by
    have := (hcA.mem_iff_sameCycle d.succ List.mem_cons_self).2 hs
    exact (List.mem_cons.1 this).resolve_left hab.symm
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hbL
  obtain ⟨hc₁, hc₂⟩ := hcA.glue_split hnA
  have hrot : cycleValue K Q (a :: (L₁ ++ b :: L₂)) =
      pull K ((L₂.map Q).prod * intervalArg K x * (L₁.map Q).prod * intervalArg K y) := by
    rw [← ha, ← hb]
    change pull K ((List.map Q (a :: (L₁ ++ b :: L₂))).prod) = _
    rw [show a :: (L₁ ++ b :: L₂) = (a :: L₁ ++ [b]) ++ L₂ by simp, List.map_append,
      List.prod_append, pull_mul_comm]
    simp only [List.map_cons, List.map_append, List.map_nil, List.prod_cons, List.prod_append,
      List.prod_nil, mul_one, mul_assoc]
  set R := T \ (a :: (L₁ ++ b :: L₂)).toFinset with hR
  have hRσ : ∀ z, d.succ z ∈ R ↔ z ∈ R := mem_sdiff_cycle hT hcA
  have hRa : a ∉ R := by simp [hR]
  have hRb : b ∉ R := by simp [hR]
  have hsub : ∀ z ∈ a :: (L₁ ++ b :: L₂), z ∈ T := by
    rw [← hL]; exact orbitList_subset hT haT
  have hn : L₁.Nodup ∧ L₂.Nodup ∧ (∀ z ∈ L₁, z ≠ a ∧ z ≠ b ∧ z ∉ L₂) ∧
      (∀ z ∈ L₂, z ≠ a ∧ z ≠ b) := by
    simp only [List.nodup_cons, List.mem_append, List.mem_cons, List.nodup_append] at hnA
    exact ⟨hnA.2.1, hnA.2.2.1.2, fun z hz => ⟨fun e => hnA.1 (Or.inl (e ▸ hz)),
      hnA.2.2.2 z hz b (Or.inl rfl), fun h => hnA.2.2.2 z hz z (Or.inr h) rfl⟩,
      fun z hz => ⟨fun e => hnA.1 (Or.inr (Or.inr (e ▸ hz))), fun e => hnA.2.2.1.1 (e ▸ hz)⟩⟩
  have h₁ := avoids_glued_list K hQ fun z hz => ⟨(hn.2.2.1 z hz).1, (hn.2.2.1 z hz).2.1⟩
  have h₂ := avoids_glued_list K hQ hn.2.2.2
  have hav := avoids_glued K hP hQ g n S hRσ hRa hRb
  rw [bodyValue_cycle _ _ _ _ hT haT, hL, hrot, counitC, glueIntervalsMap, Multi.contract_map,
    Multi.contract_mul_right _ _ hav.1 hav.2, ← glueIntervalsMap,
    contract_intervals_cycle K hxy h₂.1 h₂.2 h₁.1 h₁.2]
  congr 1
  have e₂ : (T.filter fun z => z ≠ a ∧ z ≠ b) = L₁.toFinset ∪ (L₂.toFinset ∪ R) := by
    ext z
    simp only [hR, Finset.mem_filter, Finset.mem_union, List.mem_toFinset, Finset.mem_sdiff,
      List.mem_cons, List.mem_append]
    constructor
    · rintro ⟨h, h₁, h₂⟩
      tauto
    · rintro (h | h | ⟨h, h'⟩)
      · exact ⟨hsub z (by simp [h]), (hn.2.2.1 z h).1, (hn.2.2.1 z h).2.1⟩
      · exact ⟨hsub z (by simp [h]), hn.2.2.2 z h⟩
      · exact ⟨h, fun e => h' (Or.inl e), fun e => h' (Or.inr (Or.inr (Or.inl e)))⟩
  obtain ⟨hkeep, hτR⟩ := cycleProd_gluedSucc K (Q := Q) d hab hRσ hRa hRb
  set τ := SurfaceDatum.gluedSucc d.succ a b
  have hdisj : ∀ z, (z ∈ L₁ ∨ z ∈ L₂) → z ∉ R := by
    intro z hz h
    simp only [hR, Finset.mem_sdiff, List.mem_toFinset, List.mem_cons, List.mem_append] at h
    tauto
  have hτ₂ : ∀ z, τ z ∈ L₂.toFinset ∪ R ↔ z ∈ L₂.toFinset ∪ R := by
    intro z
    simp only [Finset.mem_union, List.mem_toFinset, hτR]
    refine or_congr_left ⟨fun h => ?_, hc₂.apply_mem⟩
    rw [hc₂.mem_iff_sameCycle τ h]
    exact Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl τ z)
  have k₁ := cycleProd_split (cycleValue_rotate K Q) (s := L₁.toFinset ∪ (L₂.toFinset ∪ R))
    hτ₂ hc₁ hn.1
    (fun z hz => by
      simp only [Finset.mem_union, List.mem_toFinset, not_or]
      exact ⟨(hn.2.2.1 z hz).2.2, hdisj z (Or.inl hz)⟩)
    (fun z => by simp [Finset.mem_union])
  have k₂ := cycleProd_split (cycleValue_rotate K Q) (s := L₂.toFinset ∪ R) hτR hc₂ hn.2.1
    (fun z hz => hdisj z (Or.inr hz)) (fun z => by simp [Finset.mem_union])
  rw [e₂, bodyValue, bodyValue, ← hkeep, newWindows_split hcA (hL ▸ nodup_orbitList d.succ a),
    pow_add, pow_add]
  generalize handleElement (X := pieceObj K (γ := γ₀) (α := α₀)) K ^ g = G
  generalize ∏ c ∈ S, P c = Z
  change G * _ * Z * _ * (cycleValue K Q L₂ * cycleValue K Q L₁) = _
  generalize cycleValue K Q [] ^ n = W
  generalize cycleValue K Q [] ^ (if L₂ = [] then 1 else 0) = W₂ at k₂ ⊢
  generalize cycleValue K Q [] ^ (if L₁ = [] then 1 else 0) = W₁ at k₁ ⊢
  generalize cycleProd τ (cycleValue K Q) R = CR at k₂ ⊢
  generalize cycleProd τ (cycleValue K Q) (L₂.toFinset ∪ R) = C₂ at k₁ k₂ ⊢
  generalize cycleValue K Q L₁ = A₁ at k₁ ⊢
  generalize cycleValue K Q L₂ = A₂ at k₂ ⊢
  calc G * W * Z * CR * (A₂ * A₁) = G * W * Z * (A₁ * (A₂ * CR)) := by
        simp only [mul_comm, mul_left_comm]
    _ = G * W * Z * (W₂ * (A₁ * C₂)) := by rw [k₂]; simp only [mul_comm, mul_left_comm]
    _ = _ := by rw [k₁]; simp only [mul_assoc, mul_comm, mul_left_comm]

omit [Fintype γ] in
/-- The value of the cycle made by gluing two cycles. -/
theorem cycleValue_glue [DecidableEq α] {a b : α} {L M : List α}
    (hcA : IsCycleList d.succ (a :: L)) (hcB : IsCycleList d.succ (b :: M))
    (hn : ((a :: L) ++ (b :: M)).Nodup) (g n : ℕ) (S : Finset γ) {R : Finset α}
    (hR : ∀ z, d.succ z ∈ R ↔ z ∈ R) (hRA : ∀ z ∈ a :: L, z ∉ R) (hRB : ∀ z ∈ b :: M, z ∉ R) :
    bodyValue K P Q d.succ g n S R * pull K ((L.map Q).prod * (M.map Q).prod) =
      bodyValue K P Q (SurfaceDatum.gluedSucc d.succ a b) g
        (n + SurfaceDatum.newWindows d.succ a b) S ((L ++ M).toFinset ∪ R) := by
  have hab : a ≠ b := fun e => (List.nodup_append.1 hn).2.2 a (by simp) b (by simp) e
  obtain ⟨hkeep, hτR⟩ := cycleProd_gluedSucc K (Q := Q) d hab hR (hRA a List.mem_cons_self)
    (hRB b List.mem_cons_self)
  have hnLM : (L ++ M).Nodup := by
    refine hn.sublist ?_
    exact ((List.sublist_cons_self a L).append (List.sublist_cons_self b M))
  have k := cycleProd_split (cycleValue_rotate K Q) (s := (L ++ M).toFinset ∪ R) hτR
    (hcA.glue_append hcB hn) hnLM
    (fun z hz => by
      rcases List.mem_append.1 hz with h | h
      exacts [hRA z (List.mem_cons_of_mem a h), hRB z (List.mem_cons_of_mem b h)])
    (fun z => by simp only [Finset.mem_union, List.mem_toFinset])
  have e : cycleValue K Q (L ++ M) = pull K ((L.map Q).prod * (M.map Q).prod) := by
    simp only [cycleValue, List.map_append, List.prod_append]
  rw [e] at k
  have hnw : SurfaceDatum.newWindows d.succ a b = if L ++ M = [] then 1 else 0 := by
    rw [newWindows_append hcA hcB hn]
    simp
  rw [bodyValue, bodyValue, hnw, ← hkeep, pow_add]
  generalize handleElement (X := pieceObj K (γ := γ₀) (α := α₀)) K ^ g = G
  generalize ∏ c ∈ S, P c = Z
  generalize cycleValue K Q [] ^ n = W
  generalize cycleValue K Q [] ^ (if L ++ M = [] then 1 else 0) = W₁ at k ⊢
  generalize pull K ((L.map Q).prod * (M.map Q).prod) = A₁ at k ⊢
  generalize cycleProd _ (cycleValue K Q) R = CR at k ⊢
  calc G * W * Z * CR * A₁ = G * W * Z * (A₁ * CR) := by
        simp only [mul_comm, mul_left_comm]
    _ = _ := by rw [k]; simp only [mul_assoc, mul_comm, mul_left_comm]

omit [Fintype γ] in
/-- Gluing intervals of two boundary cycles of one component. -/
theorem contract_cycles [DecidableEq α] {x y : α₀} (hxy : x ≠ y) {a b : α}
    (ha : Q a = intervalArg K x) (hb : Q b = intervalArg K y)
    (hP : ∀ z, (P z).Avoids (.inr x) ∧ (P z).Avoids (.inr y))
    (hQ : ∀ z, z ≠ a → z ≠ b → (Q z).Avoids (.inr x) ∧ (Q z).Avoids (.inr y)) (g n : ℕ)
    (S : Finset γ) {T : Finset α} (hT : ∀ z, d.succ z ∈ T ↔ z ∈ T) (haT : a ∈ T) (hbT : b ∈ T)
    (hs : ¬ d.succ.SameCycle a b) :
    glueIntervalsMap K x y (counitC K (bodyValue K P Q d.succ g n S T)) =
      counitC K (bodyValue K P Q (SurfaceDatum.gluedSucc d.succ a b) (g + 1)
        (n + SurfaceDatum.newWindows d.succ a b) S (T.filter fun z => z ≠ a ∧ z ≠ b)) := by
  obtain ⟨L, hL⟩ := exists_orbitList_eq_cons d.succ a
  obtain ⟨M, hM⟩ := exists_orbitList_eq_cons d.succ b
  have hcA : IsCycleList d.succ (a :: L) := hL ▸ isCycleList_orbitList d.succ a
  have hcB : IsCycleList d.succ (b :: M) := hM ▸ isCycleList_orbitList d.succ b
  have hAB : ∀ z ∈ a :: L, z ∉ b :: M := fun z hz hz' =>
    hs (((hcA.mem_iff_sameCycle d.succ List.mem_cons_self).1 hz).trans
      ((hcB.mem_iff_sameCycle d.succ List.mem_cons_self).1 hz').symm)
  have hn : ((a :: L) ++ (b :: M)).Nodup := List.nodup_append.2 ⟨hL ▸ nodup_orbitList d.succ a,
    hM ▸ nodup_orbitList d.succ b, fun z hz z' hz' e => hAB z hz (e ▸ hz')⟩
  have hLn : ∀ z ∈ L, z ≠ a ∧ z ≠ b := fun z hz => by
    simp only [List.cons_append, List.nodup_cons, List.mem_append] at hn
    exact ⟨fun e => hn.1 (Or.inl (e ▸ hz)),
      fun e => hAB z (List.mem_cons_of_mem a hz) (e ▸ List.mem_cons_self)⟩
  have hMn : ∀ z ∈ M, z ≠ a ∧ z ≠ b := fun z hz =>
    ⟨fun e => hAB a List.mem_cons_self (List.mem_cons_of_mem b (e ▸ hz)),
      fun e => ((List.nodup_cons.1 (List.nodup_append.1 hn).2.1).1 (e ▸ hz))⟩
  set R := (T \ (a :: L).toFinset) \ (b :: M).toFinset with hR
  have hT' : ∀ z, d.succ z ∈ T \ (a :: L).toFinset ↔ z ∈ T \ (a :: L).toFinset :=
    mem_sdiff_cycle hT hcA
  have hRσ : ∀ z, d.succ z ∈ R ↔ z ∈ R := mem_sdiff_cycle hT' hcB
  have hRA : ∀ z ∈ a :: L, z ∉ R := fun z hz h =>
    (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 h).1).2 (List.mem_toFinset.2 hz)
  have hRB : ∀ z ∈ b :: M, z ∉ R := fun z hz h =>
    (Finset.mem_sdiff.1 h).2 (List.mem_toFinset.2 hz)
  have hbT' : b ∈ T \ (a :: L).toFinset :=
    Finset.mem_sdiff.2 ⟨hbT, fun h => hAB b (List.mem_toFinset.1 h) List.mem_cons_self⟩
  have hrotA : cycleValue K Q (a :: L) = pull K ((L.map Q).prod * intervalArg K x) := by
    rw [← ha]
    change pull K ((List.map Q (a :: L)).prod) = _
    rw [List.map_cons, List.prod_cons, pull_mul_comm]
  have hrotB : cycleValue K Q (b :: M) = pull K ((M.map Q).prod * intervalArg K y) := by
    rw [← hb]
    change pull K ((List.map Q (b :: M)).prod) = _
    rw [List.map_cons, List.prod_cons, pull_mul_comm]
  have hav := avoids_glued K hP hQ g n S hRσ (hRA a List.mem_cons_self) (hRB b List.mem_cons_self)
  have hl := avoids_glued_list K hQ hLn
  have hm := avoids_glued_list K hQ hMn
  rw [bodyValue_cycle _ _ _ _ hT haT, hL, bodyValue_cycle _ _ _ _ hT' hbT', hM, hrotA, hrotB,
    mul_assoc, mul_comm (pull K ((M.map Q).prod * intervalArg K y)), counitC, glueIntervalsMap,
    Multi.contract_map, Multi.contract_mul_right _ _ hav.1 hav.2, ← glueIntervalsMap,
    contract_intervals_cycles K hxy hl.1 hl.2 hm.1 hm.2]
  · congr 1
    have e₂ : (T.filter fun z => z ≠ a ∧ z ≠ b) = (L ++ M).toFinset ∪ R := by
      ext z
      simp only [hR, Finset.mem_filter, Finset.mem_union, List.mem_toFinset, Finset.mem_sdiff,
        List.mem_cons, List.mem_append]
      constructor
      · rintro ⟨h, h₁, h₂⟩
        tauto
      · rintro ((h | h) | ⟨⟨h, h'⟩, h''⟩)
        · exact ⟨orbitList_subset hT haT z (by rw [hL]; exact List.mem_cons_of_mem a h), hLn z h⟩
        · exact ⟨orbitList_subset hT hbT z (by rw [hM]; exact List.mem_cons_of_mem b h), hMn z h⟩
        · exact ⟨h, fun e => h' (Or.inl e), fun e => h'' (Or.inl e)⟩
    rw [e₂, ← mul_assoc, cycleValue_glue K d hcA hcB hn g n S hRσ hRA hRB, bodyValue, bodyValue,
      pow_succ]
    generalize handleElement (X := pieceObj K (γ := γ₀) (α := α₀)) K ^ g = G
    simp only [mul_assoc, mul_comm, mul_left_comm]

omit [Fintype γ] in
/-- Gluing intervals of two components. -/
theorem contract_components [DecidableEq γ] [DecidableEq α] {x y : α₀} (hxy : x ≠ y) {a b : α}
    (ha : Q a = intervalArg K x) (hb : Q b = intervalArg K y)
    (hP : ∀ z, (P z).Avoids (.inr x) ∧ (P z).Avoids (.inr y))
    (hQ : ∀ z, z ≠ a → z ≠ b → (Q z).Avoids (.inr x) ∧ (Q z).Avoids (.inr y)) (g g' n n' : ℕ)
    {S S' : Finset γ} (hS : Disjoint S S') {T T' : Finset α} (hTT : Disjoint T T')
    (hT : ∀ z, d.succ z ∈ T ↔ z ∈ T) (hT' : ∀ z, d.succ z ∈ T' ↔ z ∈ T') (haT : a ∈ T)
    (hbT : b ∈ T') :
    glueIntervalsMap K x y (counitC K (bodyValue K P Q d.succ g n S T) *
        counitC K (bodyValue K P Q d.succ g' n' S' T')) =
      counitC K (bodyValue K P Q (SurfaceDatum.gluedSucc d.succ a b) (g + g')
        (n + n' + SurfaceDatum.newWindows d.succ a b) (S ∪ S')
        ((T ∪ T').filter fun z => z ≠ a ∧ z ≠ b)) := by
  obtain ⟨L, hL⟩ := exists_orbitList_eq_cons d.succ a
  obtain ⟨M, hM⟩ := exists_orbitList_eq_cons d.succ b
  have hcA : IsCycleList d.succ (a :: L) := hL ▸ isCycleList_orbitList d.succ a
  have hcB : IsCycleList d.succ (b :: M) := hM ▸ isCycleList_orbitList d.succ b
  have hsA : ∀ z ∈ a :: L, z ∈ T := by rw [← hL]; exact orbitList_subset hT haT
  have hsB : ∀ z ∈ b :: M, z ∈ T' := by rw [← hM]; exact orbitList_subset hT' hbT
  have hAB : ∀ z ∈ a :: L, z ∉ b :: M := fun z hz hz' =>
    Finset.disjoint_left.1 hTT (hsA z hz) (hsB z hz')
  have hn : ((a :: L) ++ (b :: M)).Nodup := List.nodup_append.2 ⟨hL ▸ nodup_orbitList d.succ a,
    hM ▸ nodup_orbitList d.succ b, fun z hz z' hz' e => hAB z hz (e ▸ hz')⟩
  have hLn : ∀ z ∈ L, z ≠ a ∧ z ≠ b := fun z hz =>
    ⟨fun e => (List.nodup_cons.1 (List.nodup_append.1 hn).1).1 (e ▸ hz),
      fun e => hAB z (List.mem_cons_of_mem a hz) (e ▸ List.mem_cons_self)⟩
  have hMn : ∀ z ∈ M, z ≠ a ∧ z ≠ b := fun z hz =>
    ⟨fun e => hAB a List.mem_cons_self (List.mem_cons_of_mem b (e ▸ hz)),
      fun e => ((List.nodup_cons.1 (List.nodup_append.1 hn).2.1).1 (e ▸ hz))⟩
  set R := T \ (a :: L).toFinset with hR
  set R' := T' \ (b :: M).toFinset with hR'
  have hRσ : ∀ z, d.succ z ∈ R ↔ z ∈ R := mem_sdiff_cycle hT hcA
  have hR'σ : ∀ z, d.succ z ∈ R' ↔ z ∈ R' := mem_sdiff_cycle hT' hcB
  have hRa : a ∉ R := by simp [hR]
  have hR'b : b ∉ R' := by simp [hR']
  have hRb : b ∉ R := fun h => Finset.disjoint_left.1 hTT (Finset.mem_sdiff.1 h).1 hbT
  have hR'a : a ∉ R' := fun h => Finset.disjoint_left.1 hTT haT (Finset.mem_sdiff.1 h).1
  have hd : Disjoint R R' := hTT.mono Finset.sdiff_subset Finset.sdiff_subset
  have hRU : ∀ z, d.succ z ∈ R ∪ R' ↔ z ∈ R ∪ R' := fun z => by
    simp [hRσ, hR'σ]
  have hRA : ∀ z ∈ a :: L, z ∉ R ∪ R' := fun z hz h => by
    rcases Finset.mem_union.1 h with h | h
    · exact (Finset.mem_sdiff.1 h).2 (List.mem_toFinset.2 hz)
    · exact Finset.disjoint_left.1 hTT (hsA z hz) (Finset.mem_sdiff.1 h).1
  have hRB : ∀ z ∈ b :: M, z ∉ R ∪ R' := fun z hz h => by
    rcases Finset.mem_union.1 h with h | h
    · exact Finset.disjoint_left.1 hTT (Finset.mem_sdiff.1 h).1 (hsB z hz)
    · exact (Finset.mem_sdiff.1 h).2 (List.mem_toFinset.2 hz)
  have hrotA : cycleValue K Q (a :: L) = pull K ((L.map Q).prod * intervalArg K x) := by
    rw [← ha]
    change pull K ((List.map Q (a :: L)).prod) = _
    rw [List.map_cons, List.prod_cons, pull_mul_comm]
  have hrotB : cycleValue K Q (b :: M) = pull K ((M.map Q).prod * intervalArg K y) := by
    rw [← hb]
    change pull K ((List.map Q (b :: M)).prod) = _
    rw [List.map_cons, List.prod_cons, pull_mul_comm]
  have hav := avoids_glued K hP hQ g n S hRσ hRa hRb
  have hav' := avoids_glued K hP hQ g' n' S' hR'σ hR'a hR'b
  have hl := avoids_glued_list K hQ hLn
  have hm := avoids_glued_list K hQ hMn
  have e₂ : ((T ∪ T').filter fun z => z ≠ a ∧ z ≠ b) = (L ++ M).toFinset ∪ (R ∪ R') := by
    ext z
    simp only [hR, hR', Finset.mem_filter, Finset.mem_union, List.mem_toFinset,
      Finset.mem_sdiff, List.mem_cons, List.mem_append]
    constructor
    · rintro ⟨h, h₁, h₂⟩
      tauto
    · rintro ((h | h) | ⟨h, h'⟩ | ⟨h, h'⟩)
      · exact ⟨Or.inl (hsA z (List.mem_cons_of_mem a h)), hLn z h⟩
      · exact ⟨Or.inr (hsB z (List.mem_cons_of_mem b h)), hMn z h⟩
      · exact ⟨Or.inl h, fun e => h' (Or.inl e),
          fun e => Finset.disjoint_left.1 hTT h (e ▸ hbT)⟩
      · exact ⟨Or.inr h, fun e => Finset.disjoint_left.1 hTT haT (e ▸ h),
          fun e => h' (Or.inl e)⟩
  rw [bodyValue_cycle _ _ _ _ hT haT, hL, bodyValue_cycle _ _ _ _ hT' hbT, hM, hrotA, hrotB,
    contract_intervals_ne K hxy hav.1 hav.2 hav'.1 hav'.2 hl.1 hl.2 hm.1 hm.2,
    bodyValue_mul _ _ _ _ hS hd hRσ hR'σ, e₂,
    cycleValue_glue K d hcA hcB hn (g + g') (n + n') (S ∪ S') hRU hRA hRB]

open Classical in
/-- Plugging the copairing into two intervals of a value gives the value of the glued datum. -/
theorem value_glueIntervals {x y : α₀} (hxy : x ≠ y) {a b : α} (hab : a ≠ b)
    (ha : Q a = intervalArg K x) (hb : Q b = intervalArg K y)
    (hP : ∀ z, (P z).Avoids (.inr x) ∧ (P z).Avoids (.inr y))
    (hQ : ∀ z, z ≠ a → z ≠ b → (Q z).Avoids (.inr x) ∧ (Q z).Avoids (.inr y)) :
    glueIntervalsMap K x y (value K d P Q) =
      value K (d.glueIntervals a b) P (fun z => Q z.1) := by
  let := Fintype.ofFinite d.Comp
  let : Fintype (d.glueIntervals a b).Comp := Fintype.ofFinite _
  set p := d.intv a with hp
  set q := d.intv b with hq
  let : Fintype (d.Merged p q) := Fintype.ofFinite _
  let S := fun r => Finset.univ.filter fun z => d.circ z = r
  let T := fun r => Finset.univ.filter fun z => d.intv z = r
  have hTσ : ∀ r a, d.succ a ∈ T r ↔ a ∈ T r := fun r a => by simp [T, d.intv_succ]
  let τ := SurfaceDatum.gluedSucc d.succ a b
  let f := fun r => counitC K (componentValue K d P Q r)
  let f' : d.Merged p q → Multi (pieceObj K) (𝟙_ V) := fun r =>
    counitC K (componentValue K (d.glueIntervals a b) P (fun z => Q z.1) r)
  -- the new component value
  have hnew : ∀ r : d.Merged p q,
      componentValue K (d.glueIntervals a b) P (fun z => Q z.1) r =
        bodyValue K P Q τ ((d.glueIntervals a b).genus r) ((d.glueIntervals a b).windows r)
          (Finset.univ.filter fun z => d.merge p q (d.circ z) = r)
          ((Finset.univ.filter fun z => d.merge p q (d.intv z) = r).filter
            fun z => z ≠ a ∧ z ≠ b) := by
    intro r
    have hw := cycleProd_map (σ := τ) (σ' := (d.glueIntervals a b).succ)
      (cycleValue_rotate K Q) (Function.Embedding.subtype fun z => z ≠ a ∧ z ≠ b) (fun z => rfl)
      (succ_mem_component (d.glueIntervals a b) r)
    unfold componentValue
    rw [bodyValue]
    simp only [cycleValue, List.map_map] at hw ⊢
    congr 1
    · congr 1
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext z
      erw [Finset.mem_filter, Finset.mem_filter]
      rfl
    · refine hw.trans (congrArg _ ?_)
      ext z
      erw [Finset.mem_map]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨z', hz', rfl⟩
        exact ⟨hz', z'.2⟩
      · rintro ⟨h, h'⟩
        exact ⟨⟨z, h'⟩, h, rfl⟩
  have hother : ∀ r : d.Merged p q, (r : d.Comp) ≠ p → f' r = f r := by
    intro r hr
    have hrq : (r : d.Comp) ≠ q := r.2.resolve_left hr
    simp only [f, f', hnew]
    congr 1
    have e₁ : (d.glueIntervals a b).genus r = d.genus r := by
      simp [SurfaceDatum.glueIntervals, SurfaceDatum.mergeCount, ← hp, hr]
    have e₂ : (d.glueIntervals a b).windows r = d.windows r := by
      simp [SurfaceDatum.glueIntervals, SurfaceDatum.mergeCount, ← hp, hr]
    have e₃ : (Finset.univ.filter fun z => d.merge p q (d.circ z) = r) = S r := by
      ext z; simp [S, SurfaceDatum.merge_eq_iff, hr]
    have e₄ : ((Finset.univ.filter fun z => d.merge p q (d.intv z) = r).filter
        fun z => z ≠ a ∧ z ≠ b) = T r := by
      ext z
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, SurfaceDatum.merge_eq_iff]
      constructor
      · rintro ⟨h | h, -⟩
        · exact absurd h.1 hr
        · exact h.2
      · intro h
        exact ⟨Or.inr ⟨hr, h⟩, fun e => hr (by rw [← h, e]), fun e => hrq (by rw [← h, e])⟩
    rw [e₁, e₂, e₃, e₄, bodyValue, (cycleProd_gluedSucc K d hab (hTσ r) ?_ ?_).1]
    · rfl
    · simpa [T, ← hp] using fun e => hr e.symm
    · simpa [T, ← hq] using fun e => hrq e.symm
  obtain ⟨h₁, h₂⟩ := prod_merged f f' hother
  rw [value_eq K d P Q, h₁]
  refine Eq.trans ?_ (Eq.trans h₂.symm (value_eq K (d.glueIntervals a b) P _).symm)
  have hcompat : ∀ r, r ≠ p → r ≠ q → (f r).Avoids (.inr x) ∧ (f r).Avoids (.inr y) := by
    intro r h₁ h₂
    have haT : a ∉ T r := by simpa [T, ← hp] using fun e => h₁ e.symm
    have hbT : b ∉ T r := by simpa [T, ← hq] using fun e => h₂ e.symm
    exact ⟨(avoids_glued K hP hQ _ _ _ (hTσ r) haT hbT).1.map _,
      (avoids_glued K hP hQ _ _ _ (hTσ r) haT hbT).2.map _⟩
  rw [glueIntervalsMap, Multi.contract_mul_left (M := 𝟙_ V)]
  rotate_left
  · exact Multi.Avoids.finsetProd fun r hr => by
      simp only [Finset.mem_erase] at hr
      exact (hcompat r hr.2.1 hr.1).1
  · exact Multi.Avoids.finsetProd fun r hr => by
      simp only [Finset.mem_erase] at hr
      exact (hcompat r hr.2.1 hr.1).2
  congr 1
  rw [← glueIntervalsMap]
  have haT : a ∈ T p := by simp [T, ← hp]
  have hbT : b ∈ T q := by simp [T, ← hq]
  have hgen : (d.glueIntervals a b).genus ⟨p, Or.inl rfl⟩ =
      d.genus p + (if p = q then 0 else d.genus q) +
        if p = q ∧ ¬ d.succ.SameCycle a b then 1 else 0 := by
    simp only [SurfaceDatum.glueIntervals, SurfaceDatum.mergeCount, ← hp, ← hq]
    by_cases h : p = q <;> simp [h]
  have hwin : (d.glueIntervals a b).windows ⟨p, Or.inl rfl⟩ =
      d.windows p + (if p = q then 0 else d.windows q) + SurfaceDatum.newWindows d.succ a b := by
    simp only [SurfaceDatum.glueIntervals, SurfaceDatum.mergeCount, ← hp, ← hq]
    by_cases h : p = q <;> simp [h]
  simp only [f, f', hnew, hgen, hwin]
  by_cases hpq : p = q
  · have e₁ : (Finset.univ.filter fun z => d.merge p q (d.circ z) = ⟨p, Or.inl rfl⟩) = S p := by
      ext z; simp [S, SurfaceDatum.merge_eq_iff, ← hpq]
    have e₂ : (Finset.univ.filter fun z => d.merge p q (d.intv z) = ⟨p, Or.inl rfl⟩) = T p := by
      ext z; simp [T, SurfaceDatum.merge_eq_iff, ← hpq]
    rw [if_pos hpq, if_pos hpq, if_pos hpq, mul_one, add_zero, add_zero, e₁, e₂]
    by_cases hs : d.succ.SameCycle a b
    · rw [if_neg (fun h => h.2 hs), add_zero]
      exact contract_sameCycle K d hxy hab ha hb hP hQ _ _ _ (hTσ p) haT hs
    · rw [if_pos ⟨hpq, hs⟩]
      exact contract_cycles K d hxy ha hb hP hQ _ _ _ (hTσ p) haT (hpq ▸ hbT) hs
  · have e₁ : (Finset.univ.filter fun z => d.merge p q (d.circ z) = ⟨p, Or.inl rfl⟩) =
        S p ∪ S q := by
      ext z; simp [S, SurfaceDatum.merge_eq_iff]
    have e₂ : (Finset.univ.filter fun z => d.merge p q (d.intv z) = ⟨p, Or.inl rfl⟩) =
        T p ∪ T q := by
      ext z; simp [T, SurfaceDatum.merge_eq_iff]
    have hdS : Disjoint (S p) (S q) := by
      simp only [Finset.disjoint_left, S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun z h h' => hpq (h.symm.trans h')
    have hdT : Disjoint (T p) (T q) := by
      simp only [Finset.disjoint_left, T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun z h h' => hpq (h.symm.trans h')
    rw [if_neg hpq, if_neg hpq, if_neg hpq, if_neg (fun h => hpq h.1), add_zero, e₁, e₂]
    exact contract_components K d hxy ha hb hP hQ _ _ _ _ hdS hdT (hTσ p) (hTσ q) haT hbT

end StateSum

end OpenClosedTFT
