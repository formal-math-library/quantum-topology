/-
Dotted curls in the 2-category of Khovanov and Lauda, and the round trip of the second duality.
-/
import Canon.Lemmas.KacMoody.Brundan.USide

/-!
# Brundan's isomorphism: dotted curls in `U`

In the 2-category `KacMoody.U` of Khovanov and Lauda, a curl carrying the right number of
dots is a scalar: with `d = ⟨h_i, λ⟩`,

* for `d ≤ 0`, the left curl `(η E_i) ; (F_i x^{-d} E_i) ; (F_i τ) ; (ε' E_i)` on the strand
  `E_i` ending in the region `λ` is `c⁻¹` (`KacMoody.U.unit_dots_cross_lcounit_sub_mem_rel`);
* for `d ≥ 0`, the right curl `(E_i η') ; (τ F_i) ; (E_i x^d F_i) ; (E_i ε)` on the strand
  `E_i` starting in the region `λ` is `-c` (`KacMoody.U.lunit_cross_dots_counit_add_mem_rel`),

where `c = c lam i`. It follows that the composite of the substitutions along `imgUA` and
`imgAU` fixes the cups `η'` and the caps `ε'` of the second duality up to the relations of `U`
(`KacMoody.U.subst_imgAU_imgUA_sub_mem_rel`).
-/

universe u v w

open PresentedBicategory

namespace PresentedBicategory

universe u₁ u₂ u₃ u₄

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {k : Type u₄} [CommRing k]
  {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell k L G)}

/-- A relation `m = n` may be used between two spans of diagrams. -/
theorem mul_sub_mul_mem_ideal {a : X} {w x y z : List L} {α β m n : PreCell k L G}
    (hα : α ∈ cells k act reg dom cod a w x) (h : m - n ∈ ideal k act reg dom cod R a x y)
    (hβ : β ∈ cells k act reg dom cod a y z) :
    α * m * β - α * n * β ∈ ideal k act reg dom cod R a w z := by
  have e := mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hα h) hβ
  have e' : α * m * β - α * n * β = α * (m - n) * β := by noncomm_ring
  rw [e']
  exact e

/-- A relation `m = n` may be used after a span of diagrams. -/
theorem mul_left_sub_mem_ideal {a : X} {w x y : List L} {α m n : PreCell k L G}
    (hα : α ∈ cells k act reg dom cod a w x) (h : m - n ∈ ideal k act reg dom cod R a x y) :
    α * m - α * n ∈ ideal k act reg dom cod R a w y := by
  have e := mul_mem_ideal_of_mem_cells' hα h
  rwa [mul_sub] at e

/-- A relation `m = n` may be used before a span of diagrams. -/
theorem mul_right_sub_mem_ideal {a : X} {x y z : List L} {β m n : PreCell k L G}
    (h : m - n ∈ ideal k act reg dom cod R a x y) (hβ : β ∈ cells k act reg dom cod a y z) :
    m * β - n * β ∈ ideal k act reg dom cod R a x z := by
  have e := mul_mem_ideal_of_mem_cells h hβ
  rwa [sub_mul] at e

end PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (c : X → I → kˣ) (Q : I → I → MvPolynomial (Fin 2) k)

section Whisk

variable {Ex : Type*}

/-- Writing a word before a one-layer diagram. -/
theorem whisk_left_gen (u' : List (Letter I)) (lam : X) (u : List (Letter I))
    (g : X → Gen I X Ex) (v : List (Letter I)) :
    whisk k u' [] (gen k α lam u g v) = gen k α lam (u' ++ u) g v := by
  rw [gen, gen, whisk_ι, List.append_nil]

/-- Writing a word after a one-layer diagram over the weight reached by that word. -/
theorem whisk_right_gen (v' : List (Letter I)) (lam : X) (u : List (Letter I))
    (g : X → Gen I X Ex) (v : List (Letter I)) :
    whisk k [] v' (gen k α (wordAct (act α) v' lam) u g v) = gen k α lam u g (v ++ v') := by
  rw [gen, gen, whisk_ι, wordAct_append, List.nil_append]

end Whisk

/-- One more dot on a left curl: modulo the relations of `U`, the curl
`(η E_i) ; (F_i x^{m+1} E_i) ; (F_i τ) ; (ε' E_i)` is the curl with `m` dots followed by a dot,
plus the counterclockwise bubble with `m` dots on the left of the strand. -/
theorem U.unit_dots_cross_lcounit_succ (μ : X) (i : I) (m : ℕ) :
    gen k α μ [] (Gen.unit i) [(1, i)] * gen k α μ [(-1, i)] (Gen.dot i) [(1, i)] ^ (m + 1) *
          gen k α μ [(-1, i)] (Gen.cross i i) [] * gen k α μ [] (Gen.lcounit i) [(1, i)] -
        (gen k α μ [] (Gen.unit i) [(1, i)] * gen k α μ [(-1, i)] (Gen.dot i) [(1, i)] ^ m *
            gen k α μ [(-1, i)] (Gen.cross i i) [] * gen k α μ [] (Gen.lcounit i) [(1, i)] *
            gen k α μ [] (Gen.dot i) [] +
          whisk k [] [(1, i)] (bubbleCCW k α (act α (1, i) μ) i m)) ∈
      U.rel α h k Q c μ [(1, i)] [(1, i)] := by
  have hηE : gen k α μ [] (Gen.unit i) [(1, i)] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) μ [(1, i)] [(-1, i), (1, i), (1, i)] :=
    gen_unit_mem_cells μ [] i [(1, i)]
  have hxL : gen k α μ [(-1, i)] (Gen.dot i) [(1, i)] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) μ [(-1, i), (1, i), (1, i)] [(-1, i), (1, i), (1, i)] :=
    gen_dot_mem_cells μ [(-1, i)] i [(1, i)]
  have hτ : gen k α μ [(-1, i)] (Gen.cross i i) [] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) μ [(-1, i), (1, i), (1, i)] [(-1, i), (1, i), (1, i)] :=
    gen_cross_mem_cells μ [(-1, i)] i i []
  have hε' : gen k α μ [] (Gen.lcounit i) [(1, i)] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) μ [(-1, i), (1, i), (1, i)] [(1, i)] :=
    gen_lcounit_mem_cells μ [] i [(1, i)]
  have hx : gen k α μ [] (Gen.dot i) [] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) μ [(1, i)] [(1, i)] :=
    gen_dot_mem_cells μ [] i []
  -- the quiver Hecke relation with `F_i` on the left
  have hNH : gen k α μ [(-1, i)] (Gen.dot i) [(1, i)] * gen k α μ [(-1, i)] (Gen.cross i i) [] -
      (gen k α μ [(-1, i)] (Gen.cross i i) [] * gen k α μ [(-1, i), (1, i)] (Gen.dot i) [] + 1) ∈
      U.rel α h k Q c μ [(-1, i), (1, i), (1, i)] [(-1, i), (1, i), (1, i)] := by
    have h0 : gen k α μ [] (Gen.dot i) [(1, i)] * gen k α μ [] (Gen.cross i i) [] -
        gen k α μ [] (Gen.cross i i) [] * gen k α μ [(1, i)] (Gen.dot i) [] - 1 ∈
        coreRel (Ex := LeftGen I X) k α Q μ [(1, i), (1, i)] [(1, i), (1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
    have h1 := whisk_mem_ideal (a := μ) [(-1, i)] []
      (U.mem_ideal_of_mem_coreRel (h := h) (c := c) h0)
    rw [map_sub, map_sub, map_mul, map_mul, map_one, whisk_left_gen, whisk_left_gen,
      whisk_left_gen, sub_sub] at h1
    exact h1
  -- the dot on the right strand slides through the cap
  have hex : gen k α μ [(-1, i), (1, i)] (Gen.dot i) [] * gen k α μ [] (Gen.lcounit i) [(1, i)] -
      gen k α μ [] (Gen.lcounit i) [(1, i)] * gen k α μ [] (Gen.dot i) [] ∈
      U.rel α h k Q c μ [(-1, i), (1, i), (1, i)] [(1, i)] := by
    have hn : gen k α (wordAct (act α) [(1, i)] μ) [] (Gen.lcounit i) [] ∈ cells k (act α)
        (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) (wordAct (act α) [(1, i)] μ)
        [(-1, i), (1, i)] [] :=
      gen_lcounit_mem_cells _ [] i []
    have h1 := exchange_mem_ideal
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) hx hn
    rw [whisk_right_gen, whisk_nil, whisk_left_gen] at h1
    have h2 := neg_mem h1
    rw [neg_sub] at h2
    exact h2
  have hB : whisk k [] [(1, i)] (bubbleCCW k α (act α (1, i) μ) i m) =
      gen k α μ [] (Gen.unit i) [(1, i)] * gen k α μ [(-1, i)] (Gen.dot i) [(1, i)] ^ m *
        gen k α μ [] (Gen.lcounit i) [(1, i)] := by
    have e : act α (1, i) μ = wordAct (act α) [(1, i)] μ := rfl
    rw [e, bubbleCCW, map_mul, map_mul, map_pow, whisk_right_gen, whisk_right_gen,
      whisk_right_gen]
    rfl
  rw [hB]
  have s1 := mul_sub_mul_mem_ideal (mul_mem_cells hηE (pow_mem_cells hxL m)) hNH hε'
  have s2 := mul_left_sub_mem_ideal (mul_mem_cells (mul_mem_cells hηE (pow_mem_cells hxL m)) hτ)
    hex
  have s3 := add_mem s1 s2
  have key : gen k α μ [] (Gen.unit i) [(1, i)] *
          gen k α μ [(-1, i)] (Gen.dot i) [(1, i)] ^ (m + 1) *
          gen k α μ [(-1, i)] (Gen.cross i i) [] * gen k α μ [] (Gen.lcounit i) [(1, i)] -
        (gen k α μ [] (Gen.unit i) [(1, i)] * gen k α μ [(-1, i)] (Gen.dot i) [(1, i)] ^ m *
            gen k α μ [(-1, i)] (Gen.cross i i) [] * gen k α μ [] (Gen.lcounit i) [(1, i)] *
            gen k α μ [] (Gen.dot i) [] +
          gen k α μ [] (Gen.unit i) [(1, i)] * gen k α μ [(-1, i)] (Gen.dot i) [(1, i)] ^ m *
            gen k α μ [] (Gen.lcounit i) [(1, i)]) =
      gen k α μ [] (Gen.unit i) [(1, i)] * gen k α μ [(-1, i)] (Gen.dot i) [(1, i)] ^ m *
            (gen k α μ [(-1, i)] (Gen.dot i) [(1, i)] * gen k α μ [(-1, i)] (Gen.cross i i) []) *
            gen k α μ [] (Gen.lcounit i) [(1, i)] -
          gen k α μ [] (Gen.unit i) [(1, i)] * gen k α μ [(-1, i)] (Gen.dot i) [(1, i)] ^ m *
            (gen k α μ [(-1, i)] (Gen.cross i i) [] *
              gen k α μ [(-1, i), (1, i)] (Gen.dot i) [] + 1) *
            gen k α μ [] (Gen.lcounit i) [(1, i)] +
        (gen k α μ [] (Gen.unit i) [(1, i)] * gen k α μ [(-1, i)] (Gen.dot i) [(1, i)] ^ m *
            gen k α μ [(-1, i)] (Gen.cross i i) [] *
            (gen k α μ [(-1, i), (1, i)] (Gen.dot i) [] * gen k α μ [] (Gen.lcounit i) [(1, i)]) -
          gen k α μ [] (Gen.unit i) [(1, i)] * gen k α μ [(-1, i)] (Gen.dot i) [(1, i)] ^ m *
            gen k α μ [(-1, i)] (Gen.cross i i) [] *
            (gen k α μ [] (Gen.lcounit i) [(1, i)] * gen k α μ [] (Gen.dot i) [])) := by
    rw [pow_succ]
    noncomm_ring
  rw [key]
  exact s3

/-- In a region `λ + α_i` with `⟨h_i, λ + α_i⟩ < 0`, a left curl on `E_i 1_λ` with fewer than
`-⟨h_i, λ + α_i⟩` dots vanishes modulo the relations of `U`. -/
theorem U.unit_dots_cross_lcounit_mem_rel_of_lt (μ : X) (i : I) (m : ℕ)
    (hm : (m : ℤ) < -h i (act α (1, i) μ)) :
    gen k α μ [] (Gen.unit i) [(1, i)] * gen k α μ [(-1, i)] (Gen.dot i) [(1, i)] ^ m *
        gen k α μ [(-1, i)] (Gen.cross i i) [] * gen k α μ [] (Gen.lcounit i) [(1, i)] ∈
      U.rel α h k Q c μ [(1, i)] [(1, i)] := by
  induction m with
  | zero =>
    have hmem : gen k α μ [] (Gen.unit i) [(1, i)] * gen k α μ [(-1, i)] (Gen.cross i i) [] *
          gen k α μ [] (Gen.lcounit i) [(1, i)] -
        ∑ g ∈ Finset.range (h i (act α (1, i) μ) + 1).toNat,
          whisk k [] [(1, i)] (ccwBubble k α h c (act α (1, i) μ) i g) *
            gen k α μ [] (Gen.dot i) [] ^ ((h i (act α (1, i) μ) + 1).toNat - 1 - g) ∈
        extendedRel k α h c μ [(1, i)] [(1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, rfl, rfl, rfl⟩)))))))))))
    have h3 := U.mem_ideal_of_mem_extendedRel (Q := Q) hmem
    have h0 : (h i (act α (1, i) μ) + 1).toNat = 0 := by omega
    rw [h0, Finset.range_zero, Finset.sum_empty, sub_zero] at h3
    rw [pow_zero, mul_one]
    exact h3
  | succ m ih =>
    have hrec := U.unit_dots_cross_lcounit_succ k α h c Q μ i m
    have hA := mul_mem_ideal_of_mem_cells (ih (by omega))
      (gen_dot_mem_cells (k := k) (regEx := leftReg) (domEx := leftDom)
          (codEx := leftCod) μ [] i [])
    have hmem : bubbleCCW k α (act α (1, i) μ) i m ∈ extendedRel k α h c (act α (1, i) μ) [] [] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, m, by omega, rfl, rfl, rfl⟩))))))
    have hB := whisk_mem_ideal (a := μ) [] [(1, i)] (U.mem_ideal_of_mem_extendedRel (Q := Q) hmem)
    have e := add_mem hrec (add_mem hA hB)
    rw [sub_add_cancel] at e
    exact e

/-- In a region `λ + α_i` with `d = ⟨h_i, λ + α_i⟩ ≤ 0`, the left curl on `E_i 1_λ` with `-d`
dots is the scalar `c⁻¹` modulo the relations of `U`:
`(η E_i) ; (F_i x^{-d} E_i) ; (F_i τ) ; (ε' E_i) = c⁻¹`. -/
theorem U.unit_dots_cross_lcounit_sub_mem_rel (μ : X) (i : I)
    (hd : h i (act α (1, i) μ) ≤ 0) :
    gen k α μ [] (Gen.unit i) [(1, i)] *
          gen k α μ [(-1, i)] (Gen.dot i) [(1, i)] ^ (-h i (act α (1, i) μ)).toNat *
          gen k α μ [(-1, i)] (Gen.cross i i) [] * gen k α μ [] (Gen.lcounit i) [(1, i)] -
        algebraMap k _ (((c (act α (1, i) μ) i)⁻¹ : kˣ) : k) ∈
      U.rel α h k Q c μ [(1, i)] [(1, i)] := by
  rcases hd.lt_or_eq with hlt | heq
  · obtain ⟨n, hn⟩ : ∃ n, (-h i (act α (1, i) μ)).toNat = n + 1 :=
      ⟨(-h i (act α (1, i) μ)).toNat - 1, by omega⟩
    rw [hn]
    have hrec := U.unit_dots_cross_lcounit_succ k α h c Q μ i n
    have hA := mul_mem_ideal_of_mem_cells
      (U.unit_dots_cross_lcounit_mem_rel_of_lt k α h c Q μ i n (by omega))
      (gen_dot_mem_cells (k := k) (regEx := leftReg) (domEx := leftDom)
          (codEx := leftCod) μ [] i [])
    have hmem : bubbleCCW k α (act α (1, i) μ) i n -
        algebraMap k _ (((c (act α (1, i) μ) i)⁻¹ : kˣ) : k) ∈
        extendedRel k α h c (act α (1, i) μ) [] [] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, n, by omega, rfl, rfl, rfl⟩)))))))
    have hB := whisk_mem_ideal (a := μ) [] [(1, i)] (U.mem_ideal_of_mem_extendedRel (Q := Q) hmem)
    rw [map_sub, AlgHom.commutes] at hB
    have e := add_mem hrec (add_mem hA hB)
    have key : gen k α μ [] (Gen.unit i) [(1, i)] *
            gen k α μ [(-1, i)] (Gen.dot i) [(1, i)] ^ (n + 1) *
            gen k α μ [(-1, i)] (Gen.cross i i) [] * gen k α μ [] (Gen.lcounit i) [(1, i)] -
          algebraMap k _ (((c (act α (1, i) μ) i)⁻¹ : kˣ) : k) =
        gen k α μ [] (Gen.unit i) [(1, i)] *
              gen k α μ [(-1, i)] (Gen.dot i) [(1, i)] ^ (n + 1) *
              gen k α μ [(-1, i)] (Gen.cross i i) [] * gen k α μ [] (Gen.lcounit i) [(1, i)] -
            (gen k α μ [] (Gen.unit i) [(1, i)] * gen k α μ [(-1, i)] (Gen.dot i) [(1, i)] ^ n *
                gen k α μ [(-1, i)] (Gen.cross i i) [] * gen k α μ [] (Gen.lcounit i) [(1, i)] *
                gen k α μ [] (Gen.dot i) [] +
              whisk k [] [(1, i)] (bubbleCCW k α (act α (1, i) μ) i n)) +
          (gen k α μ [] (Gen.unit i) [(1, i)] * gen k α μ [(-1, i)] (Gen.dot i) [(1, i)] ^ n *
              gen k α μ [(-1, i)] (Gen.cross i i) [] * gen k α μ [] (Gen.lcounit i) [(1, i)] *
              gen k α μ [] (Gen.dot i) [] +
            (whisk k [] [(1, i)] (bubbleCCW k α (act α (1, i) μ) i n) -
              algebraMap k _ (((c (act α (1, i) μ) i)⁻¹ : kˣ) : k))) := by
      abel
    rw [key]
    exact e
  · have hmem : gen k α μ [] (Gen.unit i) [(1, i)] * gen k α μ [(-1, i)] (Gen.cross i i) [] *
          gen k α μ [] (Gen.lcounit i) [(1, i)] -
        ∑ g ∈ Finset.range (h i (act α (1, i) μ) + 1).toNat,
          whisk k [] [(1, i)] (ccwBubble k α h c (act α (1, i) μ) i g) *
            gen k α μ [] (Gen.dot i) [] ^ ((h i (act α (1, i) μ) + 1).toNat - 1 - g) ∈
        extendedRel k α h c μ [(1, i)] [(1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, rfl, rfl, rfl⟩)))))))))))
    have h3 := U.mem_ideal_of_mem_extendedRel (Q := Q) hmem
    have h1 : (h i (act α (1, i) μ) + 1).toNat = 1 := by omega
    have h0 : (-h i (act α (1, i) μ)).toNat = 0 := by omega
    rw [h1, Finset.sum_range_one, Nat.sub_self, pow_zero, mul_one,
      ccwBubble_zero_of_nonneg k α h c _ i (by omega), AlgHom.commutes] at h3
    rw [h0, pow_zero, mul_one]
    exact h3

/-- Writing a word after a one-layer diagram, when the word leads from the base weight back
to itself. -/
theorem whisk_right_gen_of_eq {Ex : Type*} (v' : List (Letter I)) (lam : X)
    (hv : wordAct (act α) v' lam = lam) (u : List (Letter I)) (g : X → Gen I X Ex)
    (v : List (Letter I)) :
    whisk k [] v' (gen k α lam u g v) = gen k α lam u g (v ++ v') := by
  rw [gen, gen, whisk_ι, wordAct_append, hv, List.nil_append]

/-- One more dot on a right curl: modulo the relations of `U`, the curl
`(E_i η') ; (τ F_i) ; (E_i x^{m+1} F_i) ; (E_i ε)` is a dot followed by the curl with `m` dots,
minus the clockwise bubble with `m` dots on the right of the strand. -/
theorem U.lunit_cross_dots_counit_succ (lam : X) (i : I) (m : ℕ) :
    gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.cross i i) [(-1, i)] *
          gen k α lam [(1, i)] (Gen.dot i) [(-1, i)] ^ (m + 1) *
          gen k α lam [(1, i)] (Gen.counit i) [] -
        (gen k α lam [] (Gen.dot i) [] *
            (gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.cross i i) [(-1, i)] *
              gen k α lam [(1, i)] (Gen.dot i) [(-1, i)] ^ m *
              gen k α lam [(1, i)] (Gen.counit i) []) -
          whisk k [(1, i)] [] (bubbleCW k α lam i m)) ∈
      U.rel α h k Q c lam [(1, i)] [(1, i)] := by
  have hη' : gen k α lam [(1, i)] (Gen.lunit i) [] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) lam [(1, i)] [(1, i), (1, i), (-1, i)] :=
    gen_lunit_mem_cells lam [(1, i)] i []
  have hτ : gen k α lam [] (Gen.cross i i) [(-1, i)] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) lam [(1, i), (1, i), (-1, i)] [(1, i), (1, i), (-1, i)] :=
    gen_cross_mem_cells lam [] i i [(-1, i)]
  have hx₂ : gen k α lam [(1, i)] (Gen.dot i) [(-1, i)] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) lam [(1, i), (1, i), (-1, i)] [(1, i), (1, i), (-1, i)] :=
    gen_dot_mem_cells lam [(1, i)] i [(-1, i)]
  have hε : gen k α lam [(1, i)] (Gen.counit i) [] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) lam [(1, i), (1, i), (-1, i)] [(1, i)] :=
    gen_counit_mem_cells lam [(1, i)] i []
  have hEF : wordAct (act α) [(1, i), (-1, i)] lam = lam := by simp [wordAct]
  -- the quiver Hecke relation with `F_i` on the right
  have hNH : gen k α lam [] (Gen.cross i i) [(-1, i)] * gen k α lam [(1, i)] (Gen.dot i) [(-1, i)] -
      (gen k α lam [] (Gen.dot i) [(1, i), (-1, i)] * gen k α lam []
          (Gen.cross i i) [(-1, i)] - 1) ∈
      U.rel α h k Q c lam [(1, i), (1, i), (-1, i)] [(1, i), (1, i), (-1, i)] := by
    have h0 : gen k α (wordAct (act α) [(-1, i)] lam) [] (Gen.dot i) [(1, i)] *
          gen k α (wordAct (act α) [(-1, i)] lam) [] (Gen.cross i i) [] -
        gen k α (wordAct (act α) [(-1, i)] lam) [] (Gen.cross i i) [] *
          gen k α (wordAct (act α) [(-1, i)] lam) [(1, i)] (Gen.dot i) [] - 1 ∈
        coreRel (Ex := LeftGen I X) k α Q (wordAct (act α) [(-1, i)] lam)
          [(1, i), (1, i)] [(1, i), (1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
    have h1 := whisk_mem_ideal (a := lam) [] [(-1, i)]
      (U.mem_ideal_of_mem_coreRel (h := h) (c := c) h0)
    rw [map_sub, map_sub, map_mul, map_mul, map_one, whisk_right_gen, whisk_right_gen,
      whisk_right_gen] at h1
    simp only [List.nil_append, List.cons_append] at h1
    have h2 := neg_mem h1
    have e : ∀ a b : PreCell k (Letter I) (Gen I X (LeftGen I X)), -(a - b - 1) = b - (a - 1) :=
      fun a b => by abel
    rw [e] at h2
    exact h2
  -- the dot on the left strand slides through the cup
  have hex : gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.dot i) [(1, i), (-1, i)] -
      gen k α lam [] (Gen.dot i) [] * gen k α lam [(1, i)] (Gen.lunit i) [] ∈
      U.rel α h k Q c lam [(1, i)] [(1, i), (1, i), (-1, i)] := by
    have hm : gen k α lam [] (Gen.lunit i) [] ∈ cells k (act α) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod) lam [] [(1, i), (-1, i)] :=
      gen_lunit_mem_cells lam [] i []
    have hn : gen k α lam [] (Gen.dot i) [] ∈ cells k (act α) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod) (wordAct (act α) [] lam) [(1, i)] [(1, i)] :=
      gen_dot_mem_cells lam [] i []
    have h1 := exchange_mem_ideal
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) hm hn
    rw [whisk_nil, whisk_left_gen, whisk_right_gen_of_eq k α _ lam hEF] at h1
    have h2 := neg_mem h1
    rw [neg_sub] at h2
    exact h2
  have hB : whisk k [(1, i)] [] (bubbleCW k α lam i m) =
      gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [(1, i)] (Gen.dot i) [(-1, i)] ^ m *
        gen k α lam [(1, i)] (Gen.counit i) [] := by
    rw [bubbleCW, map_mul, map_mul, map_pow, whisk_left_gen, whisk_left_gen, whisk_left_gen]
    rfl
  rw [hB]
  have s1 := mul_sub_mul_mem_ideal hη' hNH (mul_mem_cells (pow_mem_cells hx₂ m) hε)
  have s2 := mul_right_sub_mem_ideal hex
    (mul_mem_cells (mul_mem_cells hτ (pow_mem_cells hx₂ m)) hε)
  have s3 := add_mem s1 s2
  have key : gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.cross i i) [(-1, i)] *
          gen k α lam [(1, i)] (Gen.dot i) [(-1, i)] ^ (m + 1) *
          gen k α lam [(1, i)] (Gen.counit i) [] -
        (gen k α lam [] (Gen.dot i) [] *
            (gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.cross i i) [(-1, i)] *
              gen k α lam [(1, i)] (Gen.dot i) [(-1, i)] ^ m *
              gen k α lam [(1, i)] (Gen.counit i) []) -
          gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [(1, i)] (Gen.dot i) [(-1, i)] ^ m *
            gen k α lam [(1, i)] (Gen.counit i) []) =
      gen k α lam [(1, i)] (Gen.lunit i) [] *
            (gen k α lam [] (Gen.cross i i) [(-1, i)] *
              gen k α lam [(1, i)] (Gen.dot i) [(-1, i)]) *
            (gen k α lam [(1, i)] (Gen.dot i) [(-1, i)] ^ m *
              gen k α lam [(1, i)] (Gen.counit i) []) -
          gen k α lam [(1, i)] (Gen.lunit i) [] *
            (gen k α lam [] (Gen.dot i) [(1, i), (-1, i)] *
              gen k α lam [] (Gen.cross i i) [(-1, i)] - 1) *
            (gen k α lam [(1, i)] (Gen.dot i) [(-1, i)] ^ m *
              gen k α lam [(1, i)] (Gen.counit i) []) +
        (gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.dot i) [(1, i), (-1, i)] *
            (gen k α lam [] (Gen.cross i i) [(-1, i)] *
              gen k α lam [(1, i)] (Gen.dot i) [(-1, i)] ^ m *
              gen k α lam [(1, i)] (Gen.counit i) []) -
          gen k α lam [] (Gen.dot i) [] * gen k α lam [(1, i)] (Gen.lunit i) [] *
            (gen k α lam [] (Gen.cross i i) [(-1, i)] *
              gen k α lam [(1, i)] (Gen.dot i) [(-1, i)] ^ m *
              gen k α lam [(1, i)] (Gen.counit i) [])) := by
    rw [pow_succ']
    noncomm_ring
  rw [key]
  exact s3

/-- In a region `λ` with `⟨h_i, λ⟩ > 0`, a right curl on `E_i 1_λ` with fewer than `⟨h_i, λ⟩`
dots vanishes modulo the relations of `U`. -/
theorem U.lunit_cross_dots_counit_mem_rel_of_lt (lam : X) (i : I) (m : ℕ)
    (hm : (m : ℤ) < h i lam) :
    gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.cross i i) [(-1, i)] *
        gen k α lam [(1, i)] (Gen.dot i) [(-1, i)] ^ m * gen k α lam [(1, i)] (Gen.counit i) [] ∈
      U.rel α h k Q c lam [(1, i)] [(1, i)] := by
  induction m with
  | zero =>
    have hmem : gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.cross i i) [(-1, i)] *
          gen k α lam [(1, i)] (Gen.counit i) [] +
        ∑ f ∈ Finset.range (1 - h i lam).toNat,
          gen k α lam [] (Gen.dot i) [] ^ ((1 - h i lam).toNat - 1 - f) *
            whisk k [(1, i)] [] (cwBubble k α h c lam i f) ∈
        extendedRel k α h c lam [(1, i)] [(1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, rfl, rfl, rfl⟩))))))))))
    have h3 := U.mem_ideal_of_mem_extendedRel (Q := Q) hmem
    have h0 : (1 - h i lam).toNat = 0 := by omega
    rw [h0, Finset.range_zero, Finset.sum_empty, add_zero] at h3
    rw [pow_zero, mul_one]
    exact h3
  | succ m ih =>
    have hrec := U.lunit_cross_dots_counit_succ k α h c Q lam i m
    have hA := mul_mem_ideal_of_mem_cells'
      (gen_dot_mem_cells (k := k) (regEx := leftReg) (domEx := leftDom)
          (codEx := leftCod) lam [] i [])
      (ih (by omega))
    have hmem : bubbleCW k α lam i m ∈ extendedRel k α h c lam [] [] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, by omega, rfl, rfl, rfl⟩))))
    have hB := whisk_mem_ideal (a := lam) [(1, i)] [] (U.mem_ideal_of_mem_extendedRel (Q := Q) hmem)
    have e := add_mem hrec (sub_mem hA hB)
    rw [sub_add_cancel] at e
    exact e

/-- In a region `λ` with `d = ⟨h_i, λ⟩ ≥ 0`, the right curl on `E_i 1_λ` with `d` dots is the
scalar `-c` modulo the relations of `U`:
`(E_i η') ; (τ F_i) ; (E_i x^d F_i) ; (E_i ε) = -c`. -/
theorem U.lunit_cross_dots_counit_add_mem_rel (lam : X) (i : I) (hd : 0 ≤ h i lam) :
    gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.cross i i) [(-1, i)] *
          gen k α lam [(1, i)] (Gen.dot i) [(-1, i)] ^ (h i lam).toNat *
          gen k α lam [(1, i)] (Gen.counit i) [] +
        algebraMap k _ (c lam i : k) ∈
      U.rel α h k Q c lam [(1, i)] [(1, i)] := by
  rcases hd.lt_or_eq with hlt | heq
  · obtain ⟨n, hn⟩ : ∃ n, (h i lam).toNat = n + 1 := ⟨(h i lam).toNat - 1, by omega⟩
    rw [hn]
    have hrec := U.lunit_cross_dots_counit_succ k α h c Q lam i n
    have hA := mul_mem_ideal_of_mem_cells'
      (gen_dot_mem_cells (k := k) (regEx := leftReg) (domEx := leftDom)
          (codEx := leftCod) lam [] i [])
      (U.lunit_cross_dots_counit_mem_rel_of_lt k α h c Q lam i n (by omega))
    have hmem : bubbleCW k α lam i n - algebraMap k _ (c lam i : k) ∈
        extendedRel k α h c lam [] [] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, n, by omega, rfl, rfl, rfl⟩)))))
    have hB := whisk_mem_ideal (a := lam) [(1, i)] [] (U.mem_ideal_of_mem_extendedRel (Q := Q) hmem)
    rw [map_sub, AlgHom.commutes] at hB
    have e := add_mem hrec (sub_mem hA hB)
    have key : gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.cross i i) [(-1, i)] *
            gen k α lam [(1, i)] (Gen.dot i) [(-1, i)] ^ (n + 1) *
            gen k α lam [(1, i)] (Gen.counit i) [] +
          algebraMap k _ (c lam i : k) =
        gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.cross i i) [(-1, i)] *
              gen k α lam [(1, i)] (Gen.dot i) [(-1, i)] ^ (n + 1) *
              gen k α lam [(1, i)] (Gen.counit i) [] -
            (gen k α lam [] (Gen.dot i) [] *
                (gen k α lam [(1, i)] (Gen.lunit i) [] *
                  gen k α lam [] (Gen.cross i i) [(-1, i)] *
                  gen k α lam [(1, i)] (Gen.dot i) [(-1, i)] ^ n *
                  gen k α lam [(1, i)] (Gen.counit i) []) -
              whisk k [(1, i)] [] (bubbleCW k α lam i n)) +
          (gen k α lam [] (Gen.dot i) [] *
              (gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.cross i i) [(-1, i)] *
                gen k α lam [(1, i)] (Gen.dot i) [(-1, i)] ^ n *
                gen k α lam [(1, i)] (Gen.counit i) []) -
            (whisk k [(1, i)] [] (bubbleCW k α lam i n) - algebraMap k _ (c lam i : k))) := by
      abel
    rw [key]
    exact e
  · have hmem : gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.cross i i) [(-1, i)] *
          gen k α lam [(1, i)] (Gen.counit i) [] +
        ∑ f ∈ Finset.range (1 - h i lam).toNat,
          gen k α lam [] (Gen.dot i) [] ^ ((1 - h i lam).toNat - 1 - f) *
            whisk k [(1, i)] [] (cwBubble k α h c lam i f) ∈
        extendedRel k α h c lam [(1, i)] [(1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, rfl, rfl, rfl⟩))))))))))
    have h3 := U.mem_ideal_of_mem_extendedRel (Q := Q) hmem
    have h1 : (1 - h i lam).toNat = 1 := by omega
    have h0 : (h i lam).toNat = 0 := by omega
    rw [h1, Finset.sum_range_one, Nat.sub_self, pow_zero, one_mul,
      cwBubble_zero_of_nonpos k α h c lam i (by omega), AlgHom.commutes] at h3
    rw [h0, pow_zero, mul_one]
    exact h3

/-- In a region `λ` with `d = ⟨h_i, λ⟩ ≤ 0`, the cup `η'` of the second duality is, modulo the
relations of `U`, the cup `η` followed by `-d` dots and the sideways crossing `σ'`, times `c`:
`c (η ; x^{-d} ; σ') = η'`. -/
theorem U.unit_dots_sigma'_sub_lunit_mem_rel (lam : X) (i : I) (hd : h i lam ≤ 0) :
    (c lam i : k) • (gen k α lam [] (Gen.unit i) [] *
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ (-h i lam).toNat * sigma' k α lam i i) -
        gen k α lam [] (Gen.lunit i) [] ∈
      U.rel α h k Q c lam [] [(1, i), (-1, i)] := by
  have hEF : wordAct (act α) [(1, i), (-1, i)] lam = lam := by simp [wordAct]
  have hν : act α (1, i) (wordAct (act α) [(-1, i)] lam) = lam := hEF
  have CA := U.unit_dots_cross_lcounit_sub_mem_rel k α h c Q (wordAct (act α) [(-1, i)] lam) i
    (by rw [hν]; exact hd)
  rw [hν] at CA
  have W := whisk_mem_ideal (a := lam) [] [(-1, i)] CA
  rw [map_sub, map_mul, map_mul, map_mul, map_pow, AlgHom.commutes, whisk_right_gen,
    whisk_right_gen, whisk_right_gen, whisk_right_gen] at W
  simp only [List.nil_append, List.cons_append] at W
  have hη' : gen k α lam [] (Gen.lunit i) [] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) lam [] [(1, i), (-1, i)] :=
    gen_lunit_mem_cells lam [] i []
  have hn : gen k α lam [] (Gen.unit i) [] *
      gen k α lam [(-1, i)] (Gen.dot i) [] ^ (-h i lam).toNat ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) (wordAct (act α) [] lam) [] [(-1, i), (1, i)] :=
    mul_mem_cells (gen_unit_mem_cells lam [] i [])
      (pow_mem_cells (gen_dot_mem_cells lam [(-1, i)] i []) _)
  have hex := exchange_mem_ideal
    (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) hη' hn
  rw [whisk_nil, whisk_nil, whisk_left_gen, map_mul, map_pow,
    whisk_right_gen_of_eq k α _ lam hEF, whisk_right_gen_of_eq k α _ lam hEF] at hex
  simp only [List.nil_append, List.cons_append, List.append_nil] at hex
  have hA : gen k α lam [(-1, i)] (Gen.cross i i) [(-1, i)] *
      gen k α lam [] (Gen.lcounit i) [(1, i), (-1, i)] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) lam [(-1, i), (1, i), (1, i), (-1, i)]
      [(1, i), (-1, i)] :=
    mul_mem_cells (gen_cross_mem_cells lam [(-1, i)] i i [(-1, i)])
      (gen_lcounit_mem_cells lam [] i [(1, i), (-1, i)])
  have e1 := mul_right_sub_mem_ideal hex hA
  have e2 := mul_left_sub_mem_ideal hη' W
  have e3 := Submodule.smul_mem _ (c lam i : k) (add_mem e1 e2)
  have e4 : (c lam i : k) • (gen k α lam [] (Gen.lunit i) [] *
      algebraMap k (PreCell k (Letter I) (Gen I X (LeftGen I X))) (((c lam i)⁻¹ : kˣ) : k)) =
      gen k α lam [] (Gen.lunit i) [] := by
    rw [← Algebra.commutes, ← Algebra.smul_def, smul_smul, Units.mul_inv, one_smul]
  have e5 : gen k α lam [] (Gen.unit i) [] * gen k α lam [(-1, i)] (Gen.dot i)
      [] ^ (-h i lam).toNat *
            gen k α lam [(-1, i), (1, i)] (Gen.lunit i) [] *
            (gen k α lam [(-1, i)] (Gen.cross i i) [(-1, i)] *
              gen k α lam [] (Gen.lcounit i) [(1, i), (-1, i)]) -
          gen k α lam [] (Gen.lunit i) [] *
            (gen k α lam [] (Gen.unit i) [(1, i), (-1, i)] *
              gen k α lam [(-1, i)] (Gen.dot i) [(1, i), (-1, i)] ^ (-h i lam).toNat) *
            (gen k α lam [(-1, i)] (Gen.cross i i) [(-1, i)] *
              gen k α lam [] (Gen.lcounit i) [(1, i), (-1, i)]) +
        (gen k α lam [] (Gen.lunit i) [] *
            (gen k α lam [] (Gen.unit i) [(1, i), (-1, i)] *
              gen k α lam [(-1, i)] (Gen.dot i) [(1, i), (-1, i)] ^ (-h i lam).toNat *
              gen k α lam [(-1, i)] (Gen.cross i i) [(-1, i)] *
              gen k α lam [] (Gen.lcounit i) [(1, i), (-1, i)]) -
          gen k α lam [] (Gen.lunit i) [] *
            algebraMap k (PreCell k (Letter I) (Gen I X (LeftGen I X)))
              (((c lam i)⁻¹ : kˣ) : k)) =
      gen k α lam [] (Gen.unit i) [] * gen k α lam [(-1, i)] (Gen.dot i) [] ^ (-h i lam).toNat *
          sigma' k α lam i i -
        gen k α lam [] (Gen.lunit i) [] *
          algebraMap k (PreCell k (Letter I) (Gen I X (LeftGen I X)))
            (((c lam i)⁻¹ : kˣ) : k) := by
    rw [sigma']
    noncomm_ring
  rw [e5, smul_sub, e4] at e3
  exact e3

/-- In a region `λ` with `d = ⟨h_i, λ⟩ ≥ 0`, the cap `ε'` of the second duality is, modulo the
relations of `U`, minus the sideways crossing `σ'` followed by `d` dots and the cap `ε`, times
`c⁻¹`: `c⁻¹ (-σ' ; x^d ; ε) = ε'`. -/
theorem U.neg_sigma'_dots_counit_sub_lcounit_mem_rel (lam : X) (i : I) (hd : 0 ≤ h i lam) :
    (((c lam i)⁻¹ : kˣ) : k) • (-sigma' k α lam i i *
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ (h i lam).toNat *
          gen k α lam [] (Gen.counit i) []) -
        gen k α lam [] (Gen.lcounit i) [] ∈
      U.rel α h k Q c lam [(-1, i), (1, i)] [] := by
  have hEF : wordAct (act α) [(1, i), (-1, i)] lam = lam := by simp [wordAct]
  have CB := U.lunit_cross_dots_counit_add_mem_rel k α h c Q lam i hd
  have W := whisk_mem_ideal (a := lam) [(-1, i)] [] CB
  rw [map_add, map_mul, map_mul, map_mul, map_pow, AlgHom.commutes, whisk_left_gen,
    whisk_left_gen, whisk_left_gen, whisk_left_gen] at W
  simp only [List.nil_append, List.cons_append, List.append_nil] at W
  have hm : gen k α lam [] (Gen.dot i) [(-1, i)] ^ (h i lam).toNat *
      gen k α lam [] (Gen.counit i) [] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) lam [(1, i), (-1, i)] [] :=
    mul_mem_cells (pow_mem_cells (gen_dot_mem_cells lam [] i [(-1, i)]) _)
      (gen_counit_mem_cells lam [] i [])
  have hε' : gen k α lam [] (Gen.lcounit i) [] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) lam [(-1, i), (1, i)] [] :=
    gen_lcounit_mem_cells lam [] i []
  have hn : gen k α lam [] (Gen.lcounit i) [] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) (wordAct (act α) [(1, i), (-1, i)] lam)
      [(-1, i), (1, i)] [] := by
    rw [hEF]
    exact hε'
  have hex := exchange_mem_ideal
    (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) hm hn
  rw [whisk_nil, whisk_nil, whisk_right_gen_of_eq k α _ lam hEF, map_mul, map_pow,
    whisk_left_gen, whisk_left_gen] at hex
  simp only [List.nil_append, List.cons_append, List.append_nil] at hex
  have hA : gen k α lam [(-1, i), (1, i)] (Gen.lunit i) [] *
      gen k α lam [(-1, i)] (Gen.cross i i) [(-1, i)] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) lam [(-1, i), (1, i)]
      [(-1, i), (1, i), (1, i), (-1, i)] :=
    mul_mem_cells (gen_lunit_mem_cells lam [(-1, i), (1, i)] i [])
      (gen_cross_mem_cells lam [(-1, i)] i i [(-1, i)])
  have e1 := mul_left_sub_mem_ideal hA hex
  have e2 := mul_mem_ideal_of_mem_cells W hε'
  have e3 := Submodule.smul_mem _ (-(((c lam i)⁻¹ : kˣ) : k)) (add_mem e1 e2)
  have e5 : gen k α lam [(-1, i), (1, i)] (Gen.lunit i) [] *
            gen k α lam [(-1, i)] (Gen.cross i i) [(-1, i)] *
            (gen k α lam [] (Gen.lcounit i) [(1, i), (-1, i)] *
              (gen k α lam [] (Gen.dot i) [(-1, i)] ^ (h i lam).toNat *
                gen k α lam [] (Gen.counit i) [])) -
          gen k α lam [(-1, i), (1, i)] (Gen.lunit i) [] *
            gen k α lam [(-1, i)] (Gen.cross i i) [(-1, i)] *
            (gen k α lam [(-1, i), (1, i)] (Gen.dot i) [(-1, i)] ^ (h i lam).toNat *
              gen k α lam [(-1, i), (1, i)] (Gen.counit i) [] *
              gen k α lam [] (Gen.lcounit i) []) +
        (gen k α lam [(-1, i), (1, i)] (Gen.lunit i) [] *
              gen k α lam [(-1, i)] (Gen.cross i i) [(-1, i)] *
              gen k α lam [(-1, i), (1, i)] (Gen.dot i) [(-1, i)] ^ (h i lam).toNat *
              gen k α lam [(-1, i), (1, i)] (Gen.counit i) [] +
            algebraMap k (PreCell k (Letter I) (Gen I X (LeftGen I X))) (c lam i : k)) *
          gen k α lam [] (Gen.lcounit i) [] =
      sigma' k α lam i i * gen k α lam [] (Gen.dot i) [(-1, i)] ^ (h i lam).toNat *
          gen k α lam [] (Gen.counit i) [] +
        algebraMap k (PreCell k (Letter I) (Gen I X (LeftGen I X))) (c lam i : k) *
          gen k α lam [] (Gen.lcounit i) [] := by
    rw [sigma']
    noncomm_ring
  rw [e5, smul_add, neg_smul, neg_smul, ← Algebra.smul_def, smul_smul, Units.inv_mul,
    one_smul] at e3
  rw [neg_mul, neg_mul, smul_neg, sub_eq_add_neg]
  exact e3

/-- The composite of the substitutions along `imgUA` and `imgAU` fixes the cups `η'` and the
caps `ε'` of the second duality up to the relations of `U`: the 2-functor from `U` to `A`
followed by the 2-functor from `A` to `U` is the identity on the further generators of `U`. -/
theorem U.subst_imgAU_imgUA_sub_mem_rel (e : LeftGen I X) :
    subst (imgAU k α h c) (imgUA k α h c (Gen.extra e)) -
        FreeAlgebra.ι k (([] : List (Letter I)), Gen.extra e, ([] : List (Letter I))) ∈
      U.rel α h k Q c (leftReg e) (leftDom e) (leftCod e) := by
  rcases e with ⟨i, lam⟩ | ⟨i, lam⟩
  · show subst (imgAU k α h c) (imgUA k α h c (Gen.extra (Sum.inl (i, lam)))) -
        gen k α lam [] (Gen.lunit i) [] ∈ U.rel α h k Q c lam [] [(1, i), (-1, i)]
    by_cases hd : 0 < h i lam
    · have e1 := imgUA_lunit_of_pos (k := k) (α := α) (c := c) i lam hd
      rw [Gen.lunit] at e1
      have h1 : (h i lam).toNat - ((h i lam).toNat - 1) = 1 := by omega
      rw [e1, map_smul, subst_imgAU_phi, imgAU_phi]
      dsimp only
      rw [h1, Finset.sum_range_one, Nat.sub_self, Nat.zero_sub, pow_zero, mul_one,
        ccwBubble_zero_of_nonneg k α h c lam i hd.le, ← Algebra.smul_def, smul_smul,
        Units.mul_inv, one_smul, sub_self]
      exact zero_mem _
    · have e1 := imgUA_lunit_of_nonpos (k := k) (α := α) (c := c) i lam (not_lt.1 hd)
      rw [Gen.lunit] at e1
      rw [e1, map_neg, map_smul, map_mul, map_mul, map_pow, subst_imgAU_gen_unit,
        subst_imgAU_gen_dot, subst_imgAU_psi, imgAU_psi_self, mul_neg, smul_neg, neg_neg]
      exact U.unit_dots_sigma'_sub_lunit_mem_rel k α h c Q lam i (not_lt.1 hd)
  · show subst (imgAU k α h c) (imgUA k α h c (Gen.extra (Sum.inr (i, lam)))) -
        gen k α lam [] (Gen.lcounit i) [] ∈ U.rel α h k Q c lam [(-1, i), (1, i)] []
    by_cases hd : h i lam < 0
    · have e1 := imgUA_lcounit_of_neg (k := k) (α := α) (c := c) i lam hd
      rw [Gen.lcounit] at e1
      have h1 : (-h i lam).toNat - ((-h i lam).toNat - 1) = 1 := by omega
      rw [e1, map_smul, subst_imgAU_chi, imgAU_chi]
      dsimp only
      rw [h1, Finset.sum_range_one, Nat.sub_self, Nat.zero_sub, pow_zero, one_mul,
        cwBubble_zero_of_nonpos k α h c lam i hd.le, ← Algebra.commutes, ← Algebra.smul_def,
        smul_smul, Units.inv_mul, one_smul, sub_self]
      exact zero_mem _
    · have e1 := imgUA_lcounit_of_nonneg (k := k) (α := α) (c := c) i lam (not_lt.1 hd)
      rw [Gen.lcounit] at e1
      rw [e1, map_smul, map_mul, map_mul, map_pow, subst_imgAU_psi, subst_imgAU_gen_dot,
        subst_imgAU_gen_counit, imgAU_psi_self]
      exact U.neg_sigma'_dots_counit_sub_lcounit_mem_rel k α h c Q lam i (not_lt.1 hd)

end KacMoody
