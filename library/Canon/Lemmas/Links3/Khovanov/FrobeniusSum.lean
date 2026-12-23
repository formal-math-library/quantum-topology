/-
Gluing the values of a commutative Frobenius algebra along the edges of a graph.
-/
import Canon.Lemmas.BarNatan.MarkSum
import Mathlib.Algebra.Algebra.Basic

/-!
# State sums of a commutative Frobenius algebra on a graph

Let `A` be a commutative algebra over `R` with a linear form `ε` and let the bases `1`, `v` and
`u`, `1` be dual for the pairing `ε (p * q)`.  Put an element of `A` at every vertex of a finite
graph, and sum over the ways to label every edge by one of the two pairs of dual basis vectors,
the first vector going to one end and the second vector to the other end.  The sum of the products
of the values of `ε` at the vertices is a product over the connected components of the graph: a
component with first Betti number `γ` gives the value of `ε` at the product of the elements of its
vertices with `(u + v) ^ γ`.

The graph is that of the components of two surfaces glued along circles, and the statement is the
gluing law of the two-dimensional field theory of `A`; the case `ε (v ^ n) = 0` for `n ≠ 1` is
`BarNatan.exists_markSum_eq`.

## Main results

* `Published3.exists_frobeniusSum_eq`: the state sum as a product over the components.
-/

namespace Published3

open Finset

variable {V ι Λ R A : Type*} [DecidableEq V] [DecidableEq ι] [DecidableEq Λ] [CommRing R]
  [CommRing A] [Algebra R A]

/-- The element at the vertex `x` when the edges in `S` carry the vectors `1`, `v` and the other
edges in `E` the vectors `u`, `1`: the element `P x` times `u` for each edge of the second kind
that starts at `x` and times `v` for each edge of the first kind that ends at `x`. -/
def vertexElement (u v : A) (a b : ι → V) (P : V → A) (E S : Finset ι) (x : V) : A :=
  P x * (u ^ #{e ∈ E \ S | a e = x} * v ^ #{e ∈ S | b e = x})

/-- The sum over the labellings of the edges in `E` of the products of the values of `ε` at the
vertices in `𝒱`. -/
def frobeniusSum (ε : A →ₗ[R] R) (u v : A) (𝒱 : Finset V) (a b : ι → V) (P : V → A)
    (E : Finset ι) : R :=
  ∑ S ∈ E.powerset, ∏ x ∈ 𝒱, ε (vertexElement u v a b P E S x)

variable (ε : A →ₗ[R] R) (u v : A)

/-- A further factor at the vertices. -/
theorem vertexElement_mul (a b : ι → V) (P c : V → A) (E S : Finset ι) (x : V) :
    vertexElement u v a b (fun x => P x * c x) E S x = vertexElement u v a b P E S x * c x := by
  simp only [vertexElement]
  ring

/-- The state sum after adding an edge. -/
theorem frobeniusSum_insert (𝒱 : Finset V) (a b : ι → V) (P : V → A) {e : ι} {E : Finset ι}
    (he : e ∉ E) :
    frobeniusSum ε u v 𝒱 a b P (insert e E) =
      ∑ S ∈ E.powerset,
        (∏ x ∈ 𝒱, ε (vertexElement u v a b P E S x * if a e = x then u else 1) +
          ∏ x ∈ 𝒱, ε (vertexElement u v a b P E S x * if b e = x then v else 1)) := by
  rw [frobeniusSum, sum_powerset_insert he, ← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  rw [mem_powerset] at hS
  have heS : e ∉ S := fun h => he (hS h)
  congr 1
  · refine prod_congr rfl fun x _ => congrArg ε ?_
    simp only [vertexElement]
    rw [insert_sdiff_of_notMem _ heS, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp [he]), pow_succ]
      ring
    · rw [mul_one]
  · refine prod_congr rfl fun x _ => congrArg ε ?_
    simp only [vertexElement]
    rw [insert_sdiff_insert, sdiff_insert_of_notMem he, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp [heS]), pow_succ]
      ring
    · rw [mul_one]

/-- An edge with two different ends can be contracted. -/
theorem frobeniusSum_insert_of_ne (hε : ∀ p q : A, ε (p * u) * ε q + ε p * ε (q * v) = ε (p * q))
    (𝒱 : Finset V) (a b : ι → V) (P : V → A) {e : ι} {E : Finset ι} (he : e ∉ E)
    (hab : a e ≠ b e) (ha : a e ∈ 𝒱) (hb : b e ∈ 𝒱) :
    frobeniusSum ε u v 𝒱 a b P (insert e E) =
      frobeniusSum ε u v (𝒱.erase (b e)) (fun i => if a i = b e then a e else a i)
        (fun i => if b i = b e then a e else b i)
        (fun x => P x * if x = a e then P (b e) else 1) E := by
  rw [frobeniusSum_insert ε u v 𝒱 a b P he, frobeniusSum]
  refine sum_congr rfl fun S _ => ?_
  have hu : a e ∈ 𝒱.erase (b e) := mem_erase.2 ⟨hab, ha⟩
  obtain ⟨Q, h𝒱', h2, h1, hQ⟩ : ∃ Q : Finset V, 𝒱.erase (b e) = insert (a e) Q ∧ a e ∉ Q ∧
      b e ∉ insert (a e) Q ∧ ∀ x ∈ Q, x ≠ a e ∧ x ≠ b e :=
    ⟨(𝒱.erase (b e)).erase (a e), (insert_erase hu).symm, by simp, by simp [hab.symm],
      fun x hx => ⟨(mem_erase.1 hx).1, (mem_erase.1 (mem_erase.1 hx).2).1⟩⟩
  have h𝒱 : 𝒱 = insert (b e) (insert (a e) Q) := by rw [← h𝒱', insert_erase hb]
  rw [h𝒱', h𝒱, prod_insert h1, prod_insert h1, prod_insert h2, prod_insert h2, prod_insert h2]
  have e1 : ∀ x ∈ Q, ε (vertexElement u v a b P E S x * if a e = x then u else 1) =
      ε (vertexElement u v a b P E S x) := fun x hx => by
    rw [if_neg (Ne.symm (hQ x hx).1), mul_one]
  have e2 : ∀ x ∈ Q, ε (vertexElement u v a b P E S x * if b e = x then v else 1) =
      ε (vertexElement u v a b P E S x) := fun x hx => by
    rw [if_neg (Ne.symm (hQ x hx).2), mul_one]
  have e3 : ∀ x ∈ Q, ε (vertexElement u v (fun i => if a i = b e then a e else a i)
        (fun i => if b i = b e then a e else b i) (fun x => P x * if x = a e then P (b e) else 1)
        E S x) = ε (vertexElement u v a b P E S x) := fun x hx => by
    have key : ∀ (c : ι → V) (T : Finset ι),
        (T.filter fun i => (if c i = b e then a e else c i) = x) = T.filter fun i => c i = x :=
      fun c T => filter_congr fun i _ => by
        by_cases h : c i = b e
        · rw [if_pos h, h]
          exact ⟨fun h' => absurd h'.symm (hQ x hx).1, fun h' => absurd h'.symm (hQ x hx).2⟩
        · rw [if_neg h]
    simp only [vertexElement, key, if_neg (hQ x hx).1, mul_one]
  have e4 : vertexElement u v (fun i => if a i = b e then a e else a i)
        (fun i => if b i = b e then a e else b i) (fun x => P x * if x = a e then P (b e) else 1)
        E S (a e) = vertexElement u v a b P E S (a e) * vertexElement u v a b P E S (b e) := by
    simp only [vertexElement, if_true]
    rw [BarNatan.card_filter_contract a _ hab, BarNatan.card_filter_contract b _ hab, pow_add,
      pow_add]
    ring
  rw [prod_congr rfl e1, prod_congr rfl e2, prod_congr rfl e3, e4, if_neg hab, if_pos rfl,
    if_pos rfl, if_neg hab.symm, mul_one, mul_one,
    ← hε (vertexElement u v a b P E S (a e)) (vertexElement u v a b P E S (b e))]
  ring

/-- **The gluing law of a commutative Frobenius algebra on a graph.**  Let a graph have the vertices
in `𝒱` and the edges in `E`, the edge `e` joining `a e` and `b e`, and let `κ` label its connected
components.  Let the bases `1`, `v` and `u`, `1` of the algebra be dual for the pairing
`ε (p * q)`.  Then the state sum of the elements `P x` at the vertices is a product over the
components: a component with first Betti number `γ` contributes the value of `ε` at the product of
`(u + v) ^ γ` with the elements of its vertices. -/
theorem exists_frobeniusSum_eq
    (hε : ∀ p q : A, ε (p * u) * ε q + ε p * ε (q * v) = ε (p * q)) (κ : V → Λ) (E : Finset ι) :
    ∀ (𝒱 : Finset V) (a b : ι → V),
      (∀ e ∈ E, a e ∈ 𝒱 ∧ b e ∈ 𝒱) → (∀ e ∈ E, κ (a e) = κ (b e)) →
      (∀ x ∈ 𝒱, ∀ y ∈ 𝒱, κ x = κ y →
        Relation.EqvGen (fun x y => ∃ e ∈ E, a e = x ∧ b e = y) x y) →
      ∃ γ : Λ → ℕ,
        (∀ l ∈ 𝒱.image κ, γ l + #{x ∈ 𝒱 | κ x = l} = #{e ∈ E | κ (a e) = l} + 1) ∧
        ∀ P : V → A, frobeniusSum ε u v 𝒱 a b P E =
          ∏ l ∈ 𝒱.image κ, ε ((∏ x ∈ 𝒱 with κ x = l, P x) * (u + v) ^ γ l) := by
  induction E using Finset.induction_on with
  | empty =>
    intro 𝒱 a b _ _ h2
    have key : ∀ x y, Relation.EqvGen
        (fun x y => ∃ e ∈ (∅ : Finset ι), a e = x ∧ b e = y) x y → x = y := by
      intro x y h
      induction h with
      | rel _ _ h => obtain ⟨e, he, _⟩ := h; simp at he
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have hinj : ∀ x ∈ 𝒱, ∀ y ∈ 𝒱, κ x = κ y → x = y := fun x hx y hy h =>
      key x y (h2 x hx y hy h)
    have hfib : ∀ x ∈ 𝒱, 𝒱.filter (fun y => κ y = κ x) = {x} := fun x hx => by
      ext y
      simp only [mem_filter, mem_singleton]
      exact ⟨fun h => hinj y h.1 x hx h.2, fun h => by subst h; exact ⟨hx, rfl⟩⟩
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro l hl
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hl
      simp [hfib x hx]
    · intro P
      rw [frobeniusSum, powerset_empty, sum_singleton, prod_image hinj]
      refine prod_congr rfl fun x hx => ?_
      simp [vertexElement, hfib x hx]
  | insert e E he ih =>
    intro 𝒱 a b h0 h1 h2
    have hu : a e ∈ 𝒱 := (h0 e (mem_insert_self _ _)).1
    have hv : b e ∈ 𝒱 := (h0 e (mem_insert_self _ _)).2
    have hκ : κ (a e) = κ (b e) := h1 e (mem_insert_self _ _)
    by_cases hab : a e = b e
    · have h2' : ∀ x ∈ 𝒱, ∀ y ∈ 𝒱, κ x = κ y →
          Relation.EqvGen (fun x y => ∃ e ∈ E, a e = x ∧ b e = y) x y := by
        intro x hx y hy h
        have := h2 x hx y hy h
        clear hx hy h
        induction this with
        | rel x y h =>
          obtain ⟨e', he', rfl, rfl⟩ := h
          rcases mem_insert.1 he' with rfl | he'
          · rw [hab]
            exact Relation.EqvGen.refl _
          · exact Relation.EqvGen.rel _ _ ⟨e', he', rfl, rfl⟩
        | refl => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
      obtain ⟨γ₀, hγ₀, hP⟩ := ih 𝒱 a b (fun e' he' => h0 e' (mem_insert_of_mem he'))
        (fun e' he' => h1 e' (mem_insert_of_mem he')) h2'
      refine ⟨fun l => γ₀ l + if κ (a e) = l then 1 else 0, ?_, ?_⟩
      · intro l hl
        have := hγ₀ l hl
        beta_reduce
        rw [filter_insert]
        split_ifs with h
        · rw [card_insert_of_notMem (by simp [he])]
          omega
        · omega
      · intro P
        have hl : κ (a e) ∈ 𝒱.image κ := mem_image_of_mem κ hu
        -- a factor `c` at the vertex `a e` goes to the component of this vertex
        have hc : ∀ c : A, frobeniusSum ε u v 𝒱 a b (fun x => P x * if a e = x then c else 1) E =
            ε ((∏ x ∈ 𝒱 with κ x = κ (a e), P x) * (u + v) ^ γ₀ (κ (a e)) * c) *
              ∏ l ∈ (𝒱.image κ).erase (κ (a e)),
                ε ((∏ x ∈ 𝒱 with κ x = l, P x) * (u + v) ^ γ₀ l) := by
          intro c
          rw [hP, ← mul_prod_erase _ _ hl]
          congr 1
          · have hmem : a e ∈ 𝒱.filter fun x => κ x = κ (a e) := mem_filter.2 ⟨hu, rfl⟩
            rw [prod_mul_distrib, prod_ite_eq, if_pos hmem]
            congr 1
            ring
          · refine prod_congr rfl fun l hl' => ?_
            rw [prod_mul_distrib, prod_ite_eq, if_neg, mul_one]
            exact fun h => (ne_of_mem_erase hl') (mem_filter.1 h).2.symm
        have hsplit : frobeniusSum ε u v 𝒱 a b P (insert e E) =
            frobeniusSum ε u v 𝒱 a b (fun x => P x * if a e = x then u else 1) E +
              frobeniusSum ε u v 𝒱 a b (fun x => P x * if a e = x then v else 1) E := by
          rw [frobeniusSum_insert ε u v 𝒱 a b P he, sum_add_distrib, frobeniusSum, frobeniusSum]
          simp only [vertexElement_mul, hab]
        rw [hsplit, hc, hc, ← add_mul, ← map_add, ← mul_add, ← mul_prod_erase _ _ hl]
        beta_reduce
        rw [if_pos rfl, pow_succ, mul_assoc]
        congr 1
        refine prod_congr rfl fun l hl' => ?_
        rw [if_neg (ne_of_mem_erase hl').symm, add_zero]
    · have hρκ : ∀ y, κ (if y = b e then a e else y) = κ y := fun y => by
        split_ifs with h
        · rw [h, hκ]
        · rfl
      have h0' : ∀ e' ∈ E, (if a e' = b e then a e else a e') ∈ 𝒱.erase (b e) ∧
          (if b e' = b e then a e else b e') ∈ 𝒱.erase (b e) := by
        intro e' he'
        have := h0 e' (mem_insert_of_mem he')
        constructor
        · split_ifs with h
          · exact mem_erase.2 ⟨hab, hu⟩
          · exact mem_erase.2 ⟨h, this.1⟩
        · split_ifs with h
          · exact mem_erase.2 ⟨hab, hu⟩
          · exact mem_erase.2 ⟨h, this.2⟩
      have h1' : ∀ e' ∈ E, κ (if a e' = b e then a e else a e') =
          κ (if b e' = b e then a e else b e') := fun e' he' => by
        rw [hρκ, hρκ]
        exact h1 e' (mem_insert_of_mem he')
      have h2' : ∀ x ∈ 𝒱.erase (b e), ∀ y ∈ 𝒱.erase (b e), κ x = κ y →
          Relation.EqvGen (fun x y => ∃ e' ∈ E, (if a e' = b e then a e else a e') = x ∧
            (if b e' = b e then a e else b e') = y) x y := by
        intro x hx y hy h
        have key : ∀ x y, Relation.EqvGen
            (fun x y => ∃ e' ∈ insert e E, a e' = x ∧ b e' = y) x y →
            Relation.EqvGen (fun x y => ∃ e' ∈ E, (if a e' = b e then a e else a e') = x ∧
              (if b e' = b e then a e else b e') = y)
              (if x = b e then a e else x) (if y = b e then a e else y) := by
          intro x y h
          induction h with
          | rel x y h =>
            obtain ⟨e', he', rfl, rfl⟩ := h
            rcases mem_insert.1 he' with rfl | he'
            · rw [if_neg hab, if_pos rfl]
              exact Relation.EqvGen.refl _
            · exact Relation.EqvGen.rel _ _ ⟨e', he', rfl, rfl⟩
          | refl => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
        have := key x y (h2 x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) h)
        rwa [if_neg (ne_of_mem_erase hx), if_neg (ne_of_mem_erase hy)] at this
      obtain ⟨γ₀, hγ₀, hP⟩ := ih (𝒱.erase (b e)) _ _ h0' h1' h2'
      have himg : (𝒱.erase (b e)).image κ = 𝒱.image κ := by
        ext l
        simp only [mem_image, mem_erase]
        constructor
        · rintro ⟨x, ⟨_, hx⟩, rfl⟩
          exact ⟨x, hx, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          by_cases h : x = b e
          · exact ⟨a e, ⟨hab, hu⟩, by rw [h, hκ]⟩
          · exact ⟨x, ⟨h, hx⟩, rfl⟩
      have hfil : ∀ l, 𝒱.filter (fun x => κ x = l) =
          if κ (b e) = l then insert (b e) ((𝒱.erase (b e)).filter fun x => κ x = l)
          else (𝒱.erase (b e)).filter fun x => κ x = l := by
        intro l
        nth_rewrite 1 [← insert_erase hv]
        rw [filter_insert]
      have hnot : ∀ l, b e ∉ (𝒱.erase (b e)).filter fun x => κ x = l := by simp
      refine ⟨γ₀, ?_, ?_⟩
      · intro l hl
        have := hγ₀ l (himg ▸ hl)
        simp only [hρκ] at this
        rw [hfil, filter_insert, hκ]
        split_ifs with h
        · rw [card_insert_of_notMem (hnot l), card_insert_of_notMem (by simp [he])]
          omega
        · omega
      · intro P
        rw [frobeniusSum_insert_of_ne ε u v hε 𝒱 a b P he hab hu hv, hP, himg]
        refine prod_congr rfl fun l _ => ?_
        have : ∏ x ∈ 𝒱.erase (b e) with κ x = l, (P x * if x = a e then P (b e) else 1) =
            ∏ x ∈ 𝒱 with κ x = l, P x := by
          rw [prod_mul_distrib, prod_ite_eq', hfil]
          by_cases h : κ (b e) = l
          · rw [if_pos h, prod_insert (hnot l), if_pos, mul_comm]
            exact mem_filter.2 ⟨mem_erase.2 ⟨hab, hu⟩, hκ.trans h⟩
          · rw [if_neg h, if_neg, mul_one]
            exact fun h' => h (hκ.symm.trans (mem_filter.1 h').2)
        rw [this]

end Published3
