import Canon.Lemmas.Links2.Proofs.StrandShift.Projection
import Canon.Lemmas.Links2.Proofs.TemperleyLieb.CapCup
import Canon.Lemmas.Links2.Proofs.TemperleyLieb.CapRelations
import Canon.Lemmas.TemperleyLieb.TensorLaws

/-!
# The value of a diagram in an algebra with a strand shift

An algebra with a strand shift has a cup, a cap and a map that puts a strand on the left. The
official Temperley–Lieb diagrams have values in it: a diagram is built from cups and caps behind
strands, the product of these is its value, and the value does not depend on the way in which the
diagram is built. So an algebra with a strand shift is a model of the official Temperley–Lieb
category.

## Main results

* `evaluate`: the value of a combination of diagrams between any numbers of points.
* `evaluate_id`, `evaluate_capAt`, `evaluate_cupAt`: the values of strands, caps and cups.
* `evaluate_compose`: stacked diagrams have the product of the values, and a loop counts `δ`.
* `evaluate_tensor_id`, `evaluate_id_tensor`: strands beside a diagram.
* `tlHom_eq_evaluate`: on the Temperley–Lieb algebras this is the homomorphism `tlHom`.
-/

noncomputable section

namespace Published2.Links.StrandShift

open Canon Canon.PlanarMatching Published2.Links.TemperleyLieb Sum

universe u v

variable {n m k : ℕ}

variable {K : Type u} [CommRing K] {δ : K} {A : Type v} [Ring A] [Algebra K A]
  (S : Canon.StrandShift δ A)

/-- The element `f` is built from cups and caps as the matching `D` is. -/
inductive IsValue : {n m : ℕ} → PlanarMatching n m → A → Prop
  | id (n : ℕ) : IsValue (PlanarMatching.id n) 1
  | cap {n m : ℕ} (i : Fin (n + 1)) {D : PlanarMatching n m} {f : A} (h : IsValue D f) :
      IsValue (insertCap i D) (f * S.sh i S.cap)
  | cup {n m : ℕ} (i : Fin (m + 1)) {D : PlanarMatching n m} {f : A} (h : IsValue D f) :
      IsValue (D.comp (cupAt i)) (S.sh i S.cup * f)

variable {S}

/-- Every value of a matching with a cap below it has that cap as its right factor. -/
theorem IsValue.exists_of_insertCap {c : ℕ} {D₀ : PlanarMatching c m} {g : A}
    (h : IsValue S D₀ g) : ∀ {n : ℕ} (i : Fin (n + 1)) (D : PlanarMatching n m), c = n + 2 →
      HEq D₀ (insertCap i D) → ∃ f, IsValue S D f ∧ f * S.sh i S.cap = g := by
  induction h with
  | id c =>
    rintro n i D rfl h
    have := insertCap_partner_castSucc i D
    rw [← eq_of_heq h] at this
    exact absurd this inr_ne_inl
  | @cap n₁ m j D₁ f₁ h₁ ih =>
    rintro n i D hn h
    obtain rfl : n₁ = n := by omega
    have h := eq_of_heq h
    rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
    · obtain ⟨k, i', j', E, rfl, hi, hj, hle, rfl, hD⟩ := exists_of_insertCap_eq hij h.symm
      obtain ⟨e, he, rfl⟩ := ih i' E rfl hD
      refine ⟨_, he.cap j', ?_⟩
      rw [mul_assoc, mul_assoc, hi, S.sh_cap_mul_sh S.cap (i := i) (j := j' - i) (by omega),
        Nat.add_sub_cancel' hle]
    · obtain rfl := Fin.ext hij
      exact ⟨f₁, insertCap_injective i h ▸ h₁, rfl⟩
    · obtain ⟨k, j', i', E, rfl, hj, hi, hle, hD, rfl⟩ := exists_of_insertCap_eq hij h
      obtain ⟨e, he, rfl⟩ := ih i' E rfl hD
      refine ⟨_, he.cap j', ?_⟩
      rw [mul_assoc, mul_assoc, hj, S.sh_cap_mul_sh S.cap (i := j) (j := i' - j) (by omega),
        Nat.add_sub_cancel' hle]
  | @cup n₁ m₁ j D₁ f₁ h₁ ih =>
    rintro n i D rfl h
    have h := eq_of_heq h
    have hD₁ := insertCap_partner_castSucc i D
    rw [← h] at hD₁
    obtain ⟨E, rfl⟩ := exists_eq_insertCap D₁ i (partner_of_comp_cupAt hD₁)
    obtain ⟨e, he, rfl⟩ := ih i E rfl .rfl
    refine ⟨S.sh j S.cup * e, ?_, mul_assoc _ _ _⟩
    rw [← capAt_comp_eq, comp_assoc, capAt_comp_eq] at h
    exact insertCap_injective i h ▸ he.cup j

/-- Reflected diagrams have the same values in the opposite algebra. -/
theorem IsValue.op {D : PlanarMatching n m} {f : A} (h : IsValue S D f) :
    IsValue S.op D.reflect (.op f) := by
  induction h with
  | id n =>
    rw [reflect_id]
    exact .id n
  | @cap n m i D f _ ih =>
    have := ih.cup i
    rwa [comp_cupAt_eq, PlanarMatching.reflect_reflect, show S.op.cup = .op S.cap from rfl,
      S.op_sh] at this
  | @cup n m i D f _ ih =>
    have := ih.cap i
    rwa [← PlanarMatching.reflect_reflect (insertCap i D.reflect), ← comp_cupAt_eq,
      show S.op.cap = .op S.cup from rfl, S.op_sh] at this

/-- Values in the opposite algebra are values of the reflected diagram. -/
theorem IsValue.unop {D : PlanarMatching n m} {f : Aᵐᵒᵖ} (h : IsValue S.op D f) :
    IsValue S D.reflect f.unop := by
  induction h with
  | id n =>
    rw [reflect_id]
    exact .id n
  | @cap n m i D f _ ih =>
    have := ih.cup i
    rwa [comp_cupAt_eq, PlanarMatching.reflect_reflect, ← MulOpposite.unop_op (S.sh i S.cup),
      ← S.op_sh, ← MulOpposite.unop_mul] at this
  | @cup n m i D f _ ih =>
    have := ih.cap i
    rwa [← PlanarMatching.reflect_reflect (insertCap i D.reflect), ← comp_cupAt_eq,
      ← MulOpposite.unop_op (S.sh i S.cap), ← S.op_sh, ← MulOpposite.unop_mul] at this

/-- The vertical strands have no other value than the unit. -/
theorem IsValue.eq_one {c : ℕ} {D : PlanarMatching c m} {f : A} (h : IsValue S D f)
    (hc : c = m) (hD : HEq D (PlanarMatching.id m)) : f = 1 := by
  induction h with
  | id n => rfl
  | @cap n m i D f _ ih =>
    subst hc
    have := insertCap_partner_castSucc i D
    rw [eq_of_heq hD] at this
    exact absurd this inr_ne_inl
  | @cup n m i D f _ ih =>
    subst hc
    have := insertCap_partner_castSucc i D.reflect
    rw [← PlanarMatching.reflect_reflect (insertCap i D.reflect), ← comp_cupAt_eq,
      eq_of_heq hD] at this
    exact absurd this inr_ne_inl

/-- **The value of a diagram is unique.** -/
theorem IsValue.unique {D : PlanarMatching n m} {f g : A} (h : IsValue S D f)
    (h' : IsValue S D g) : f = g := by
  induction h generalizing g with
  | id n => exact (h'.eq_one rfl .rfl).symm
  | @cap n m i D f _ ih =>
    obtain ⟨e, he, rfl⟩ := h'.exists_of_insertCap i D rfl .rfl
    rw [ih he]
  | @cup n m i D f _ ih =>
    have h := h'.op
    rw [comp_cupAt_eq, PlanarMatching.reflect_reflect] at h
    obtain ⟨e, he, h⟩ := h.exists_of_insertCap i D.reflect rfl .rfl
    have he := he.unop
    rw [PlanarMatching.reflect_reflect] at he
    rw [ih he]
    have := congrArg MulOpposite.unop h
    rw [show S.op.cap = .op S.cup from rfl, S.op_sh] at this
    exact this

/-- Every diagram has a value. -/
theorem exists_isValue (S : Canon.StrandShift δ A) (D : PlanarMatching n m) :
    ∃ f, IsValue S D f := by
  induction D using matching_induction with
  | id n => exact ⟨1, .id n⟩
  | cap i D h => exact h.imp' _ fun f hf => hf.cap i
  | cup i D h => exact h.imp' _ fun f hf => hf.cup i

/-- A cap stacked on a diagram multiplies the value from the left, with a factor `δ` for a loop. -/
theorem IsValue.comp_capAt {c : ℕ} {D₀ : PlanarMatching n c} {f : A} (h : IsValue S D₀ f) :
    ∀ {m : ℕ} (D : PlanarMatching n (m + 2)) (j : Fin (m + 1)), c = m + 2 → HEq D₀ D →
      ∃ g, IsValue S (D.comp (capAt j)) g ∧
        S.sh j S.cap * f = δ ^ loopCount D (capAt j) • g := by
  induction h with
  | id c =>
    rintro m D j rfl h
    rw [← eq_of_heq h, id_comp, loopCount_id_left, pow_zero]
    exact ⟨_, (IsValue.id m).cap j, by rw [one_mul, mul_one, one_smul]⟩
  | @cap n c i D₁ f₁ _ ih =>
    rintro m D j rfl h
    obtain ⟨g, hg, e⟩ := ih D₁ j rfl .rfl
    have l := loopCount_assoc (capAt i) D₁ (capAt j)
    rw [loopCount_capAt, loopCount_capAt, capAt_comp_eq, zero_add, add_zero] at l
    rw [← eq_of_heq h, l, ← capAt_comp_eq, comp_assoc, capAt_comp_eq]
    exact ⟨_, hg.cap i, by rw [← mul_assoc, e, smul_mul_assoc]⟩
  | @cup n c i D₁ f₁ h₁ ih =>
    rintro m D j hc h
    obtain rfl : c = m := by omega
    have l := loopCount_assoc D₁ (cupAt i) (capAt j)
    rw [loopCount_cupAt, zero_add] at l
    rw [← eq_of_heq h, l, comp_assoc, ← mul_assoc]
    have near (e : (cupAt i).comp (capAt j) = PlanarMatching.id c ∧
        loopCount (cupAt i) (capAt j) = 0) (e' : S.sh j S.cap * S.sh i S.cup = 1) :
        ∃ g, IsValue S (D₁.comp ((cupAt i).comp (capAt j))) g ∧
          S.sh j S.cap * S.sh i S.cup * f₁ = δ ^ (loopCount (cupAt i) (capAt j) +
            loopCount D₁ ((cupAt i).comp (capAt j))) • g := by
      rw [e.1, e.2, e', comp_id, loopCount_id_right, pow_zero]
      exact ⟨f₁, h₁, by rw [one_mul, one_smul]⟩
    obtain hij | hij | hij | hij : (i : ℕ) = j ∨ (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 ∨
        ((i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) := by omega
    · obtain rfl := Fin.ext hij
      rw [(cupAt_comp_capAt_self i).1, (cupAt_comp_capAt_self i).2, comp_id, loopCount_id_right,
        S.sh_cap_mul_sh_cup, add_zero, pow_one]
      exact ⟨f₁, h₁, by rw [smul_mul_assoc, one_mul]⟩
    · exact near (cupAt_comp_capAt_succ hij) (hij ▸ S.sh_succ_cap_mul_sh_cup i)
    · exact near (cupAt_comp_capAt_pred hij) (hij ▸ S.sh_cap_mul_sh_cup_succ j)
    · obtain ⟨k, rfl⟩ : ∃ k, c = k + 2 := ⟨c - 2, by omega⟩
      obtain ⟨i₀, j₀, e, e'⟩ : ∃ i₀ j₀ : Fin (k + 1),
          ((cupAt i).comp (capAt j) = (capAt j₀).comp (cupAt i₀) ∧
            loopCount (cupAt i) (capAt j) = 0) ∧
          S.sh j S.cap * S.sh i S.cup = S.sh i₀ S.cup * S.sh j₀ S.cap := by
        rcases hij with hij | hij
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
          refine ⟨⟨i, by omega⟩, ⟨i + d, by omega⟩, cupAt_comp_capAt_of_lt rfl ?_ ?_, ?_⟩
          · simp only; omega
          · simp
          · exact S.sh_mul_sh_cup _ (by omega)
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
          refine ⟨⟨j + d, by omega⟩, ⟨j, by omega⟩, cupAt_comp_capAt_of_gt ?_ rfl ?_, ?_⟩
          · simp only; omega
          · simp
          · exact S.sh_cap_mul_sh _ (by omega)
      obtain ⟨g, hg, e''⟩ := ih D₁ j₀ rfl .rfl
      have l' := loopCount_assoc D₁ (capAt j₀) (cupAt i₀)
      rw [loopCount_cupAt, loopCount_capAt, add_zero, zero_add] at l'
      rw [e.1, e.2, e', zero_add, ← l', ← comp_assoc, mul_assoc, e'']
      exact ⟨_, hg.cup i₀, mul_smul_comm _ _ _⟩

/-- **The value of a stack** is the product of the values, the right factor first, with a factor `δ`
for each loop. -/
theorem IsValue.comp {E : PlanarMatching m k} {g : A} (hg : IsValue S E g) :
    ∀ {n : ℕ} {D : PlanarMatching n m} {f : A}, IsValue S D f →
      ∃ h, IsValue S (D.comp E) h ∧ g * f = δ ^ loopCount D E • h := by
  induction hg with
  | id n =>
    intro _ D f hf
    exact ⟨f, by rwa [comp_id], by rw [loopCount_id_right, pow_zero, one_mul, one_smul]⟩
  | @cap m k i E g _ ih =>
    intro _ D f hf
    obtain ⟨h₁, hh₁, e₁⟩ := hf.comp_capAt D i rfl .rfl
    obtain ⟨h₂, hh₂, e₂⟩ := ih hh₁
    have l := loopCount_assoc D (capAt i) E
    rw [loopCount_capAt, zero_add, capAt_comp_eq] at l
    rw [← l, ← capAt_comp_eq, ← comp_assoc, mul_assoc, e₁, mul_smul_comm, e₂, smul_smul, ← pow_add]
    exact ⟨h₂, hh₂, rfl⟩
  | @cup m k i E g _ ih =>
    intro _ D f hf
    obtain ⟨h₁, hh₁, e₁⟩ := ih hf
    have l := loopCount_assoc D E (cupAt i)
    rw [loopCount_cupAt, loopCount_cupAt, zero_add, add_zero] at l
    rw [← l, ← comp_assoc, mul_assoc, e₁, mul_smul_comm]
    exact ⟨_, hh₁.cup i, rfl⟩

/-- A strand on the right of a diagram does not change the value. -/
theorem IsValue.tensor_id {D : PlanarMatching n m} {f : A} (h : IsValue S D f) :
    IsValue S (D.tensor (PlanarMatching.id 1)) f := by
  induction h with
  | id n =>
    rw [PlanarMatching.tensor_id]
    exact .id _
  | @cap n m i D f _ ih =>
    have h := tensor_comp (capAt i) D (PlanarMatching.id 1) (PlanarMatching.id 1)
    rw [id_comp, capAt_comp_eq] at h
    rw [← h]
    have := ih.cap i.castSucc
    rwa [← capAt_comp_eq, ← capAt_tensor_id] at this
  | @cup n m i D f _ ih =>
    have h := tensor_comp D (cupAt i) (PlanarMatching.id 1) (PlanarMatching.id 1)
    rw [id_comp] at h
    rw [← h]
    have := ih.cup i.castSucc
    rwa [← cupAt_tensor_id] at this

/-- A strand on the left of a diagram shifts the value. -/
theorem IsValue.id_tensor {D : PlanarMatching n m} {f : A} (h : IsValue S D f) :
    IsValue S ((PlanarMatching.id 1).tensor D) (S.shift f) := by
  induction h with
  | id n =>
    rw [PlanarMatching.tensor_id, map_one]
    exact .id _
  | @cap n m i D f _ ih =>
    have h := tensor_comp (PlanarMatching.id 1) (PlanarMatching.id 1) (capAt i) D
    rw [id_comp, capAt_comp_eq] at h
    rw [← h, map_mul, ← S.sh_succ']
    have := ih.cap ⟨i + 1, by omega⟩
    rwa [← capAt_comp_eq, ← id_tensor_capAt] at this
  | @cup n m i D f _ ih =>
    have h := tensor_comp (PlanarMatching.id 1) (PlanarMatching.id 1) D (cupAt i)
    rw [id_comp] at h
    rw [← h, map_mul, ← S.sh_succ']
    have := ih.cup ⟨i + 1, by omega⟩
    rwa [← id_tensor_cupAt] at this

variable (S) in
/-- The value of a combination of official Temperley–Lieb diagrams in an algebra with a strand
shift. -/
def evaluate (n m : ℕ) : (TemperleyLiebB.Diagram n m →₀ K) →ₗ[K] A :=
  Finsupp.linearCombination K fun a => (exists_isValue S ((matchingEquiv n m).symm a)).choose

/-- The value of a diagram is any element that is built from cups and caps as the diagram is. -/
theorem evaluate_single {D : PlanarMatching n m} {f : A} (h : IsValue S D f) :
    evaluate S n m (Finsupp.single (matchingEquiv n m D) 1) = f := by
  rw [evaluate, Finsupp.linearCombination_single, one_smul]
  refine IsValue.unique (exists_isValue S _).choose_spec ?_
  rwa [Equiv.symm_apply_apply]

/-- The value of vertical strands is the unit. -/
theorem evaluate_id (n : ℕ) :
    evaluate S n n (Finsupp.single (TemperleyLiebB.Diagram.id n) 1) = 1 := by
  rw [← matchingEquiv_id]
  exact evaluate_single (.id n)

/-- The value of a cap with `i` strands on its left. -/
theorem evaluate_capAt {i : ℕ} (h : i ≤ n) :
    evaluate S (n + 2) n (Finsupp.single (Published2.TemperleyLieb.capAt i h) 1) =
      S.sh i S.cap := by
  rw [← matchingEquiv_capAt ⟨i, Nat.lt_succ_of_le h⟩]
  exact (evaluate_single ((IsValue.id n).cap ⟨i, Nat.lt_succ_of_le h⟩)).trans (one_mul _)

/-- The value of a cup with `i` strands on its left. -/
theorem evaluate_cupAt {i : ℕ} (h : i ≤ n) :
    evaluate S n (n + 2) (Finsupp.single (Published2.TemperleyLieb.cupAt i h) 1) =
      S.sh i S.cup := by
  rw [← matchingEquiv_cupAt ⟨i, Nat.lt_succ_of_le h⟩,
    ← PlanarMatching.id_comp (cupAt ⟨i, Nat.lt_succ_of_le h⟩)]
  exact (evaluate_single ((IsValue.id n).cup ⟨i, Nat.lt_succ_of_le h⟩)).trans (mul_one _)

/-- Composites have the product of the values as their value, the right factor first. -/
theorem evaluate_compose (x : TemperleyLiebB.Diagram n m →₀ K)
    (y : TemperleyLiebB.Diagram m k →₀ K) :
    evaluate S n k (TemperleyLiebB.compose δ x y) = evaluate S m k y * evaluate S n m x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', mul_add]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy', add_mul]
    | single b s =>
      obtain ⟨D, rfl⟩ := (matchingEquiv n m).surjective a
      obtain ⟨E, rfl⟩ := (matchingEquiv m k).surjective b
      obtain ⟨f, hf⟩ := exists_isValue S D
      obtain ⟨g, hg⟩ := exists_isValue S E
      obtain ⟨h, hh, e⟩ := hg.comp hf
      rw [TemperleyLiebB.compose_single_single, ← matchingEquiv_comp, ← loopCount_eq,
        ← Finsupp.smul_single_one, ← Finsupp.smul_single_one (matchingEquiv n m D),
        ← Finsupp.smul_single_one (matchingEquiv m k E), map_smul, map_smul, map_smul,
        evaluate_single hh, evaluate_single hf, evaluate_single hg, smul_mul_smul_comm, e,
        smul_smul, mul_comm r s]

/-- A strand on the right does not change the value. -/
theorem evaluate_tensor_id (x : TemperleyLiebB.Diagram n m →₀ K) :
    evaluate S (n + 1) (m + 1)
        (TemperleyLiebB.tensorLin x (Finsupp.single (TemperleyLiebB.Diagram.id 1) 1)) =
      evaluate S n m x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | single a r =>
    obtain ⟨D, rfl⟩ := (matchingEquiv n m).surjective a
    obtain ⟨f, hf⟩ := exists_isValue S D
    rw [← Finsupp.smul_single_one, map_smul, map_smul, LinearMap.smul_apply, map_smul,
      TemperleyLiebB.tensorLin_single_single, ← matchingEquiv_id, ← matchingEquiv_tensor, mul_one,
      evaluate_single hf, evaluate_single hf.tensor_id]

/-- A strand on the left shifts the value. -/
theorem evaluate_id_tensor (x : TemperleyLiebB.Diagram n m →₀ K) :
    evaluate S (1 + n) (1 + m)
        (TemperleyLiebB.tensorLin (Finsupp.single (TemperleyLiebB.Diagram.id 1) 1) x) =
      S.shift (evaluate S n m x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single a r =>
    obtain ⟨D, rfl⟩ := (matchingEquiv n m).surjective a
    obtain ⟨f, hf⟩ := exists_isValue S D
    rw [← Finsupp.smul_single_one (matchingEquiv n m D), map_smul, map_smul, map_smul, map_smul,
      TemperleyLiebB.tensorLin_single_single, ← matchingEquiv_id, ← matchingEquiv_tensor, mul_one,
      evaluate_single hf, evaluate_single hf.id_tensor]

/-- On the official Temperley–Lieb algebras the value is the homomorphism that sends the generators
to a cap and a cup at their places. -/
theorem tlHom_eq_evaluate {K : Type u} [Field K] {δ : K} {A : Type v} [Ring A] [Algebra K A]
    (S : Canon.StrandShift δ A) (x : TemperleyLiebB.TL K δ n) :
    tlHom S n x = evaluate S n n (x : TemperleyLiebB.Diagram n n →₀ K) := by
  let F : TemperleyLiebB.TL K δ n →ₐ[K] A :=
    AlgHom.ofLinearMap (evaluate S n n) (evaluate_id n) fun x y => evaluate_compose y x
  have h : tlHom S n = F := by
    refine AlgHom.ext_of_adjoin_eq_top TemperleyLiebB.TL.adjoin_gen_eq_top ?_
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hi' : i ≤ m := by omega
    have hg : F (TemperleyLiebB.TL.gen K δ i hi) = evaluate S (m + 2) (m + 2)
        (Finsupp.single (TemperleyLiebB.Diagram.cupCap i hi) 1) :=
      congrArg F (congrFun Finsupp.coe_basisSingleOne _)
    obtain ⟨h₁, h₂⟩ : (Published2.TemperleyLieb.capAt i hi').comp
          (Published2.TemperleyLieb.cupAt i hi') = TemperleyLiebB.Diagram.cupCap i hi ∧
        (Published2.TemperleyLieb.capAt i hi').loops (Published2.TemperleyLieb.cupAt i hi') = 0 :=
      TemperleyLiebB.Diagram.capAt_comp_cupAt i hi'
    have h := evaluate_compose (S := S)
      (Finsupp.single (Published2.TemperleyLieb.capAt i hi') 1)
      (Finsupp.single (Published2.TemperleyLieb.cupAt i hi') 1)
    rw [evaluate_capAt, evaluate_cupAt, TemperleyLiebB.compose_single_single] at h
    rw [tlHom_gen, gen, map_mul, hg, ← h, ← h₁, h₂, pow_zero, mul_one, mul_one]
  exact DFunLike.congr_fun h x

end Published2.Links.StrandShift
