import Canon.Lemmas.Khovanov.ArcAlgebra.MergeAlong

/-!
# The centre of the arc algebra

The corner `_a(Aⁿ)_a` is the tensor power of `A` over the arcs of `a`. Against such a corner the
contraction surface has genus zero and one output circle on each component, so the product
merges each arc into the circle through it and multiplies. Hence an element commutes with all of
`Aⁿ` exactly when it is supported on the corners and its components `uₐ` agree after merging on
every `_b(Aⁿ)_a`: the centre is the equaliser of the maps `_a(Aⁿ)_a → _b(Aⁿ)_a ← _b(Aⁿ)_b`.
-/

open scoped TensorProduct Classical

noncomputable section

namespace CrossinglessMatching

variable {n : ℕ}

/-- Against itself a matching has one circle for each arc. -/
theorem circles_self (a : CrossinglessMatching n) {i j : Fin (2 * n)} :
    (a.circles a) i j ↔ i = j ∨ a.pair i = j := by
  constructor
  · intro h
    induction h with
    | rel i j h => exact Or.inr (h.elim id id)
    | refl i => exact Or.inl rfl
    | symm i j _ ih =>
      rcases ih with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [← h, a.involutive])
    | trans i j k _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | h₁
      · exact ih₂
      rcases ih₂ with rfl | h₂
      · exact Or.inr h₁
      · exact Or.inl (by rw [← h₂, ← h₁, a.involutive])
  · rintro (rfl | h)
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ (Or.inl h)

/-- An arc of either matching lies on one circle. -/
theorem circles_pair_left (a b : CrossinglessMatching n) (i : Fin (2 * n)) :
    (a.circles b) i (a.pair i) :=
  Relation.EqvGen.rel _ _ (Or.inl rfl)

/-- The two ends of an arc of the upper matching lie on one circle. -/
theorem circles_pair_right (a b : CrossinglessMatching n) (i : Fin (2 * n)) :
    (a.circles b) i (b.pair i) :=
  Relation.EqvGen.rel _ _ (Or.inr rfl)

/-- Points on one arc of the lower matching lie on one circle. -/
theorem circles_mono_left (a b : CrossinglessMatching n) {i j : Fin (2 * n)}
    (h : (a.circles a) i j) : (a.circles b) i j := by
  rcases (circles_self a).1 h with rfl | h
  · exact Relation.EqvGen.refl _
  · exact h ▸ circles_pair_left a b i

/-- Points on one arc of the upper matching lie on one circle. -/
theorem circles_mono_right (a b : CrossinglessMatching n) {i j : Fin (2 * n)}
    (h : (b.circles b) i j) : (a.circles b) i j := by
  rcases (circles_self b).1 h with rfl | h
  · exact Relation.EqvGen.refl _
  · exact h ▸ circles_pair_right a b i

/-- The circle through an arc of the lower matching. -/
def arcCircleLeft (a b : CrossinglessMatching n) :
    Quotient (a.circles a) → Quotient (a.circles b) :=
  Quotient.map' id fun _ _ h => circles_mono_left a b h

/-- The circle through an arc of the upper matching. -/
def arcCircleRight (a b : CrossinglessMatching n) :
    Quotient (b.circles b) → Quotient (a.circles b) :=
  Quotient.map' id fun _ _ h => circles_mono_right a b h

/-- The circle of a lower arc is the circle of either of its ends. -/
theorem arcCircleLeft_mk (a b : CrossinglessMatching n) (i : Fin (2 * n)) :
    arcCircleLeft a b (Quotient.mk _ i) = Quotient.mk _ i := rfl

/-- The circle of an upper arc is the circle of either of its ends. -/
theorem arcCircleRight_mk (a b : CrossinglessMatching n) (i : Fin (2 * n)) :
    arcCircleRight a b (Quotient.mk _ i) = Quotient.mk _ i := rfl

end CrossinglessMatching

namespace ArcAlgebra

open CrossinglessMatching

section Combinatorics

variable {n : ℕ}

/-- With the first two matchings equal the components are the circles. -/
theorem contractionComponents_left (b a : CrossinglessMatching n) :
    contractionComponents b b a = a.circles b := by
  show Relation.EqvGen.setoid _ = Relation.EqvGen.setoid _
  congr 1
  funext i j
  simp only [or_self]

/-- With the last two matchings equal the components are the circles. -/
theorem contractionComponents_right (b a : CrossinglessMatching n) :
    contractionComponents b a a = a.circles b := by
  show Relation.EqvGen.setoid _ = Relation.EqvGen.setoid _
  congr 1
  funext i j
  rw [← or_assoc, or_self]

variable {c b a : CrossinglessMatching n}

/-- When the components are the output circles, the base circle of a component is itself. -/
theorem outCircle_eq_mk (h : contractionComponents c b a = a.circles c)
    {s : Setoid (Fin (2 * n))} (x : Quotient s) :
    outCircle c b a x = Quotient.mk _ x.out := by
  refine Quotient.sound (s := a.circles c) ?_
  have := Quotient.mk_out (s := contractionComponents c b a) x.out
  rw [h] at this ⊢
  exact this

/-- When the components are the output circles, each circle is its own output circle. -/
theorem outCircle_self (h : contractionComponents c b a = a.circles c)
    (o : Quotient (a.circles c)) : outCircle c b a o = o := by
  rw [outCircle_eq_mk h, Quotient.out_eq]

/-- A class containing both ends of each of its arcs has at most twice as many points as arcs. -/
theorem card_points_le (d : CrossinglessMatching n) {t : Setoid (Fin (2 * n))}
    (ht : ∀ i, t i (d.pair i)) (K : Quotient t) :
    Nat.card {i // Quotient.mk t i = K} ≤
      2 * Nat.card {x : Quotient (d.circles d) // Quotient.mk t x.out = K} := by
  have hmem : ∀ x : Quotient (d.circles d), ∀ i, Quotient.mk _ i = x →
      Quotient.mk t i = Quotient.mk t x.out := by
    intro x i hi
    have h := (circles_self d).1 (Quotient.exact (hi.trans (Quotient.out_eq x).symm))
    rcases h with h | h
    · rw [h]
    · exact Quotient.sound (h ▸ ht i)
  let f : {x : Quotient (d.circles d) // Quotient.mk t x.out = K} × Bool →
      {i // Quotient.mk t i = K} := fun p =>
    if p.2 then ⟨p.1.1.out, p.1.2⟩
    else ⟨d.pair p.1.1.out, by rw [← Quotient.sound (ht p.1.1.out)]; exact p.1.2⟩
  have hf : Function.Surjective f := by
    rintro ⟨i, hi⟩
    let x : Quotient (d.circles d) := Quotient.mk _ i
    have hx : Quotient.mk t x.out = K := (hmem x i rfl).symm.trans hi
    rcases (circles_self d).1 (Quotient.exact (Quotient.out_eq x)) with h | h
    · exact ⟨(⟨x, hx⟩, true), Subtype.ext h⟩
    · exact ⟨(⟨x, hx⟩, false), Subtype.ext h⟩
  have := Nat.card_le_card_of_surjective f hf
  simpa [Nat.card_prod, mul_comm] using this

/-- When the components are the output circles, each has exactly one of them. -/
theorem card_outCircles (h : contractionComponents c b a = a.circles c)
    (K : Quotient (contractionComponents c b a)) :
    1 ≤ Nat.card {x : Quotient (a.circles c) //
      Quotient.mk (contractionComponents c b a) x.out = K} := by
  refine Nat.one_le_iff_ne_zero.2 (Nat.card_ne_zero.2 ⟨⟨⟨Quotient.mk _ K.out, ?_⟩⟩, inferInstance⟩)
  conv_rhs => rw [← Quotient.out_eq K]
  refine Quotient.sound ?_
  show contractionComponents c b a _ _
  exact (Setoid.ext_iff.1 h _ _).2 (Quotient.mk_out (s := a.circles c) K.out)

/-- The contraction against a corner on the left has genus zero on each component. -/
theorem genus_left (b a : CrossinglessMatching n)
    (K : Quotient (contractionComponents b b a)) : genus b b b a K = 0 := by
  have h1 := card_points_le b (t := contractionComponents b b a)
    (fun i => by rw [contractionComponents_left]; exact circles_pair_right a b i) K
  have h2 := card_outCircles (contractionComponents_left b a) K
  unfold genus
  omega

/-- The contraction against a corner on the right has genus zero on each component. -/
theorem genus_right (b a : CrossinglessMatching n)
    (K : Quotient (contractionComponents b a a)) : genus b a a a K = 0 := by
  have h1 := card_points_le a (t := contractionComponents b a a)
    (fun i => by rw [contractionComponents_right]; exact circles_pair_left a b i) K
  have h2 := card_outCircles (contractionComponents_right b a) K
  unfold genus
  omega

end Combinatorics

variable {R : Type*} [CommRing R] {A : Type*} [CommRing A] [Algebra R A] {n : ℕ}
  (Δ : A →ₗ[R] A ⊗[R] A)

variable (R A) in
/-- Merging the arcs of `a` into the circles of `W(b)a`. -/
def resLeft (b a : CrossinglessMatching n) : Summand R A a a →ₐ[R] Summand R A b a :=
  mergeHom R A (arcCircleLeft a b)

variable (R A) in
/-- Merging the arcs of `b` into the circles of `W(b)a`. -/
def resRight (b a : CrossinglessMatching n) : Summand R A b b →ₐ[R] Summand R A b a :=
  mergeHom R A (arcCircleRight a b)

/-- A corner multiplies a block from the left through its restriction to the circles. -/
theorem mulSummand_corner_left (b a : CrossinglessMatching n) (u : Summand R A b b)
    (x : Summand R A b a) : mulSummand Δ b b b a u x = resRight R A b a u * x := by
  have h := contractionComponents_left b a
  have he : contractionElement Δ b b b a = 1 := by
    refine Finset.prod_eq_one fun o _ => ?_
    rw [if_pos (outCircle_self h o), genus_left, pow_zero, map_one]
  have h1 : (outCircle b b a (s := b.circles b) : Quotient (b.circles b) → _) =
      arcCircleRight a b := funext fun q => by
    rw [outCircle_eq_mk h]
    conv_rhs => rw [← Quotient.out_eq q, arcCircleRight_mk]
  simp only [mulSummand, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    LinearMap.mulRight_apply, LinearMap.mul_apply', he, mul_one]
  rw [mergeAlong_eq_self R A (outCircle_self h) x, h1]
  rfl

/-- A corner multiplies a block from the right through its restriction to the circles. -/
theorem mulSummand_corner_right (b a : CrossinglessMatching n) (x : Summand R A b a)
    (u : Summand R A a a) : mulSummand Δ b a a a x u = x * resLeft R A b a u := by
  have h := contractionComponents_right b a
  have he : contractionElement Δ b a a a = 1 := by
    refine Finset.prod_eq_one fun o _ => ?_
    rw [if_pos (outCircle_self h o), genus_right, pow_zero, map_one]
  have h1 : (outCircle b a a (s := a.circles a) : Quotient (a.circles a) → _) =
      arcCircleLeft a b := funext fun q => by
    rw [outCircle_eq_mk h]
    conv_rhs => rw [← Quotient.out_eq q, arcCircleLeft_mk]
  simp only [mulSummand, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    LinearMap.mulRight_apply, LinearMap.mul_apply', he, mul_one]
  rw [mergeAlong_eq_self R A (outCircle_self h) x, h1]
  rfl

/-- Two single blocks multiply inside one block if their inner matchings agree, else to zero. -/
theorem mul_single_single (p q : CrossinglessMatching n × CrossinglessMatching n)
    (x : Summand R A p.1 p.2) (y : Summand R A q.1 q.2) :
    mul Δ (single R A p.1 p.2 x) (single R A q.1 q.2 y) =
      if q.1 = p.2 then single R A p.1 q.2 (mulSummand Δ p.1 p.2 q.1 q.2 x y) else 0 := by
  simp only [mul, single, DirectSum.toModule_lof, LinearMap.flip_apply]
  split_ifs with h
  · simp [LinearMap.flip_apply]
  · simp

variable (R A n) in
/-- The element of `Aⁿ` with the given components on the corners. -/
def diagonal : ((a : CrossinglessMatching n) → Summand R A a a) →ₗ[R] ArcAlgebra R A n :=
  ∑ᶠ a, (single R A a a).comp (LinearMap.proj a)

variable [Fintype (CrossinglessMatching n)]

/-- A diagonal element is the sum of its corner blocks. -/
theorem diagonal_apply (u : (a : CrossinglessMatching n) → Summand R A a a) :
    diagonal R A n u = ∑ a, single R A a a (u a) := by
  rw [diagonal, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
  rfl

/-- The component of an element in the block `_b(Aⁿ)_a`. -/
def component (b a : CrossinglessMatching n) : ArcAlgebra R A n →ₗ[R] Summand R A b a :=
  DirectSum.component R _
    (fun p : CrossinglessMatching n × CrossinglessMatching n => Summand R A p.1 p.2) (b, a)

omit [Fintype (CrossinglessMatching n)] in
/-- The component of a single block at its own place is its entry. -/
theorem component_single_self (b a : CrossinglessMatching n) (x : Summand R A b a) :
    component b a (single R A b a x) = x := by
  simp [component, single]

omit [Fintype (CrossinglessMatching n)] in
/-- The components of a single block at other places vanish. -/
theorem component_single_of_ne {b a b' a' : CrossinglessMatching n} (x : Summand R A b' a')
    (h : ¬(b' = b ∧ a' = a)) : component b a (single R A b' a' x) = 0 := by
  simp only [component, single]
  rw [DirectSum.component.of, dif_neg]
  exact fun e => h ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

/-- The corner components of a diagonal element are its entries. -/
theorem component_diagonal (u : (a : CrossinglessMatching n) → Summand R A a a)
    (a : CrossinglessMatching n) : component a a (diagonal R A n u) = u a := by
  rw [diagonal_apply, map_sum, Finset.sum_eq_single a]
  · exact component_single_self a a _
  · exact fun c _ hc => component_single_of_ne _ fun e => hc e.1
  · simp

/-- A diagonal element has no components off the corners. -/
theorem component_diagonal_of_ne (u : (a : CrossinglessMatching n) → Summand R A a a)
    {b a : CrossinglessMatching n} (h : b ≠ a) : component b a (diagonal R A n u) = 0 := by
  rw [diagonal_apply, map_sum]
  exact Finset.sum_eq_zero fun c _ => component_single_of_ne _ fun e => h (e.1.symm.trans e.2)

omit [Fintype (CrossinglessMatching n)] in
/-- An element of the arc algebra is determined by its components. -/
theorem ext_component {x y : ArcAlgebra R A n} (h : ∀ b a, component b a x = component b a y) :
    x = y :=
  DFinsupp.ext fun p => h p.1 p.2

/-- Multiplying on the left by an element on the corners. -/
theorem diagonal_mul_single (u : (a : CrossinglessMatching n) → Summand R A a a)
    (b a : CrossinglessMatching n) (x : Summand R A b a) :
    mul Δ (diagonal R A n u) (single R A b a x) =
      single R A b a (resRight R A b a (u b) * x) := by
  rw [diagonal_apply, map_sum, LinearMap.sum_apply, Finset.sum_eq_single b]
  · rw [mul_single_single Δ (b, b) (b, a), if_pos rfl, mulSummand_corner_left]
  · intro c _ hc
    rw [mul_single_single Δ (c, c) (b, a), if_neg fun e => hc e.symm]
  · simp

/-- Multiplying on the right by an element on the corners. -/
theorem single_mul_diagonal (u : (a : CrossinglessMatching n) → Summand R A a a)
    (b a : CrossinglessMatching n) (x : Summand R A b a) :
    mul Δ (single R A b a x) (diagonal R A n u) =
      single R A b a (x * resLeft R A b a (u a)) := by
  rw [diagonal_apply, map_sum, Finset.sum_eq_single a]
  · rw [mul_single_single Δ (b, a) (a, a), if_pos rfl, mulSummand_corner_right]
  · intro c _ hc
    rw [mul_single_single Δ (b, a) (c, c), if_neg hc]
  · simp

variable (R A n) in
/-- The families on the corners that agree on every block: Khovanov's equaliser of `γ`. -/
def compatibleFamilies : Subalgebra R ((a : CrossinglessMatching n) → Summand R A a a) :=
  ⨅ p : CrossinglessMatching n × CrossinglessMatching n,
    AlgHom.equalizer ((resLeft R A p.1 p.2).comp (Pi.evalAlgHom R _ p.2))
      ((resRight R A p.1 p.2).comp (Pi.evalAlgHom R _ p.1))

omit [Fintype (CrossinglessMatching n)] in
/-- A family is compatible when its entries agree after restriction to every block. -/
theorem mem_compatibleFamilies {u : (a : CrossinglessMatching n) → Summand R A a a} :
    u ∈ compatibleFamilies R A n ↔ ∀ b a, resLeft R A b a (u a) = resRight R A b a (u b) := by
  simp [compatibleFamilies, Algebra.mem_iInf]

/-- The product of two elements on the corners is taken componentwise. -/
theorem mul_diagonal (u v : (a : CrossinglessMatching n) → Summand R A a a) :
    mul Δ (diagonal R A n u) (diagonal R A n v) = diagonal R A n (u * v) := by
  conv_lhs => arg 2; rw [diagonal_apply]
  rw [map_sum, diagonal_apply (u * v)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [diagonal_mul_single]
  congr 1
  rw [Pi.mul_apply]
  congr 1
  exact mergeAlong_eq_self R A (fun q => by
    conv_lhs => rw [← Quotient.out_eq q, arcCircleRight_mk]
    exact Quotient.out_eq q) _

/-- An element that commutes with the idempotents `1_a` is supported on the corners. -/
theorem diagonal_component_of_commute (z : ArcAlgebra R A n)
    (hz : ∀ a, mul Δ z (single R A a a 1) = mul Δ (single R A a a 1) z) :
    diagonal R A n (fun a => component a a z) = z := by
  refine ext_component fun b a => ?_
  by_cases h : b = a
  · subst h
    rw [component_diagonal]
  · rw [component_diagonal_of_ne _ h]
    -- the block `(b, a)` of `z` is that of `z 1_a = 1_a z`, which vanishes
    have h1 := congrArg (component b a) (hz a)
    have key : ∀ w : ArcAlgebra R A n,
        component b a (mul Δ w (single R A a a 1)) = component b a w ∧
        component b a (mul Δ (single R A a a 1) w) = 0 := by
      intro w
      induction w using DirectSum.induction_on with
      | zero => simp
      | of p x =>
        obtain ⟨p1, p2⟩ := p
        change component b a (mul Δ (single R A p1 p2 x) (single R A a a 1)) =
            component b a (single R A p1 p2 x) ∧
          component b a (mul Δ (single R A a a 1) (single R A p1 p2 x)) = 0
        rw [mul_single_single Δ (p1, p2) (a, a), mul_single_single Δ (a, a) (p1, p2)]
        refine ⟨?_, ?_⟩
        · by_cases e : a = p2
          · subst e
            rw [if_pos rfl, mulSummand_corner_right, map_one, mul_one]
          · rw [if_neg e, map_zero, component_single_of_ne _ fun c => e c.2.symm]
        · by_cases e : p1 = a
          · rw [if_pos e]
            exact component_single_of_ne _ fun c => h c.1.symm
          · rw [if_neg e, map_zero]
      | add w₁ w₂ h₁ h₂ =>
        simp only [map_add, LinearMap.add_apply, h₁.1, h₂.1, h₁.2, h₂.2, add_zero, and_self]
    rw [(key z).1, (key z).2] at h1
    exact h1.symm

/-- The centre of the arc algebra consists of the compatible families on the corners. -/
theorem commutes_iff (z : ArcAlgebra R A n) :
    (∀ x, mul Δ z x = mul Δ x z) ↔ ∃ u ∈ compatibleFamilies R A n, diagonal R A n u = z := by
  constructor
  · intro hz
    have hdiag := diagonal_component_of_commute Δ z fun a => hz _
    refine ⟨_, mem_compatibleFamilies.2 fun b a => ?_, hdiag⟩
    have h1 := congrArg (component b a) (hz (single R A b a 1))
    conv at h1 => lhs; rw [← hdiag, diagonal_mul_single, component_single_self, mul_one]
    conv at h1 => rhs; rw [← hdiag, single_mul_diagonal, component_single_self, one_mul]
    exact h1.symm
  · rintro ⟨u, hu, rfl⟩ x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of p x =>
      obtain ⟨b, a⟩ := p
      change mul Δ (diagonal R A n u) (single R A b a x) =
        mul Δ (single R A b a x) (diagonal R A n u)
      rw [diagonal_mul_single, single_mul_diagonal, mem_compatibleFamilies.1 hu b a]
      exact congrArg _ (mul_comm _ _)
    | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

end ArcAlgebra
