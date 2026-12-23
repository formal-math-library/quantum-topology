import Canon.Lemmas.KLR.FlipJuxtaposition
import Canon.Lemmas.KLR.K0.Ring
import Canon.Lemmas.KLR.SerreRelation

/-!
# The classes of the divided power sequences in `K₀(R)`

The class `[P_i]` of a divided power sequence: the empty sequence gives the unit and a vertex
`i` the class of `R(i)`; the class of a concatenation is the product of the classes, so that
`[P_i]` is the product of the classes of its divided powers; `[P_i] [P_i] = (q + q⁻¹) [P_{i^(2)}]`;
the classes of two vertices `i`, `j` commute for `i · j = 0` and satisfy the quantum Serre
relation `[P_i] [P_j] [P_i] = [P_{i^(2)}] [P_j] + [P_j] [P_{i^(2)}]` for `i · j = -1`, as for the
vertices of a graph.
-/

namespace KLRAlgebra.K0

universe u v

open scoped TensorProduct DirectSum

open KTheory.GradedK0 IdemModule LaurentPolynomial

section Divided

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] [DecidableEq I]
  [hc : Fact (∀ i j, c i j = c j i)] [hd : Fact (∀ i, c i i = 2)]

/-- Value. The class of the empty sequence is the unit `[R(0)]`. -/
theorem divClass_nil : K0.divClass c Q ([] : List (I × ℕ)) = 1 := by
  rw [one_eq]
  exact congrArg (DirectSum.of (K₀ c Q) 0)
    (ofMatrix_congr (funext fun _ => neg_zero) (by
      ext
      exact psi_one Q) _ _ _ _)

omit [Fact (IsHomogeneous c Q)] [DecidableEq I] hc hd in
/-- `1_i = 1` for the sequence `i` of a single vertex. -/
theorem divIdem_single (i : I) : divIdem Q [(i, 1)] = 1 := by
  have h := juxt_tmul_one Q (ν := (1 : ℕ) • ({i} : Multiset I)) 1
  change juxt Q _ _ (nilIdem Q i 1 ⊗ₜ[k] (1 : KLRAlgebra Q 0)) = 1
  rw [nilIdem_one]
  exact (congr Q (add_zero _)).injective (h.trans (map_one _).symm)

/-- Value. For a single vertex `i` the class `[P_i]` is the class of `R(i)`, free of rank one
without shift. -/
theorem divClass_single (i : I) :
    K0.divClass c Q [(i, 1)] = DirectSum.of (K₀ c Q) (divContent [(i, 1)])
      (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => 1)
        (single_mul_single (mul_one 1))
        (IsHomog.single (one_mem_grading c Q (divContent [(i, 1)])) 0)) := by
  refine congrArg (DirectSum.of (K₀ c Q) (divContent [(i, 1)])) (ofMatrix_congr ?_ ?_ _ _ _ _)
  · funext _
    simp [divShift]
  · ext
    rw [Matrix.of_apply, Matrix.of_apply, divIdem_single, psi_one]

/-- Value. The class `[P_i]` of a divided power sequence `i` is `q ^ (-⟨i⟩)` times the class
of `R(ν) ψ(1_i)`: the grading is shifted down by `⟨i⟩`. -/
theorem divClass_eq_T_smul (w : List (I × ℕ)) :
    K0.divClass c Q w = DirectSum.of (K₀ c Q) (divContent w)
      ((T (-divShift w) : ℤ[T;T⁻¹]) • ofMatrix (fun _ : Unit => 0)
        (Matrix.of fun _ _ : Unit => psi Q (divContent w) (divIdem Q w))
        (divMatrix_mul_self Q w) (divMatrix_isHomog c Q w 0)) := by
  refine congrArg (DirectSum.of (K₀ c Q) (divContent w)) ?_
  refine Eq.trans ?_ (T_smul_ofIdem (-divShift w)
    ⟨_, _, divMatrix_mul_self Q w, divMatrix_isHomog c Q w 0⟩).symm
  rw [ofIdem_eq_ofMatrix]
  exact ofMatrix_congr (funext fun _ => (zero_add _).symm) rfl _ _ _ _

/-- Value. The class of `P_{i^(2)}` is `q⁻¹` times the class of `R(2i) ψ(e_{i,2})`. -/
theorem divClass_two (i : I) :
    K0.divClass c Q [(i, 2)] = DirectSum.of (K₀ c Q) (divContent [(i, 2)])
      ((T (-1) : ℤ[T;T⁻¹]) • ofMatrix (fun _ : Unit => 0)
        (Matrix.of fun _ _ : Unit => psi Q (divContent [(i, 2)]) (divIdem Q [(i, 2)]))
        (divMatrix_mul_self Q [(i, 2)]) (divMatrix_isHomog c Q [(i, 2)] 0)) := by
  rw [divClass_eq_T_smul c Q [(i, 2)], divShift_two]

/-- For a single vertex `i` the class `[P_i]` is the class of `R(i) 1_s` for a sequence `s`
with the only entry `i`. -/
theorem exists_divClass_single_eq (l : I) :
    ∃ s : Seq (divContent [(l, 1)]), (∀ a, s a = l) ∧
      K0.divClass c Q [(l, 1)] = DirectSum.of (K₀ c Q) (divContent [(l, 1)])
        (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q s)
          (single_mul_single (KLRAlgebra.idem_mul_idem Q s))
          (IsHomog.single (idem_mem_grading c Q (divContent [(l, 1)]) s) 0)) := by
  obtain ⟨s⟩ := Seq.nonempty (divContent [(l, 1)])
  have hmem : ∀ x ∈ divContent [(l, 1)], x = l := fun x hx => by
    rw [divContent_single] at hx
    exact Multiset.mem_singleton.1 hx
  refine ⟨s, fun a => hmem _ (s.mem a), ?_⟩
  rw [divClass_single]
  exact congrArg _ (ofMatrix_congr rfl (by
    rw [idem_eq_one_of_forall_eq Q (fun x hx y hy => (hmem x hx).trans (hmem y hy).symm) s])
    _ _ _ _)

omit [DecidableEq I] in
theorem card_divContent_single (l : I) : Multiset.card (divContent [(l, 1)]) = 1 := by
  rw [divContent_single, Multiset.card_singleton]

/-- Value. `[P_i] [P_j] = [P_j] [P_i]` for vertices `i ≠ j` with `i · j = 0` and
`Q_{ij} = Q_{ji} = 1`: the relation `θ_i θ_j = θ_j θ_i` of Lusztig's algebra holds for the
classes `[P_i]` in the ring `K₀(R)`, the modules `P_{ij}` and `P_{ji}` being isomorphic. -/
theorem divClass_single_mul_comm {i j : I} (hij : i ≠ j) (hQ : Q i j = 1) (hQ' : Q j i = 1)
    (h0 : c i j = 0) :
    K0.divClass c Q [(i, 1)] * K0.divClass c Q [(j, 1)] =
      K0.divClass c Q [(j, 1)] * K0.divClass c Q [(i, 1)] := by
  have h0' : c j i = 0 := (hc.out j i).trans h0
  obtain ⟨s, hs, e⟩ := exists_divClass_single_eq c Q i
  obtain ⟨s', hs', e'⟩ := exists_divClass_single_eq c Q j
  rw [e, e', idem_mul_idem c Q s s' 0 0, idem_mul_idem c Q s' s 0 0]
  refine DirectSum.of_eq_of_gradedMonoid_eq ?_
  rw [← K0.castHom_ofMatrix_idem_append_comm c Q (card_divContent_single i)
    (card_divContent_single j) s s' hs hs' hij hQ hQ' h0 h0' (0 + 0)]
  exact mk_castHom (fun ν : Multiset I => grading c Q ν) _ _

omit [Fact (IsHomogeneous c Q)] [DecidableEq I] hc hd in
/-- `1_i = e_{i,2}` for the sequence `i^(2)`, under the identification of `R(2i + 0)` with
`R(2i)`. -/
theorem divIdem_two (i : I) :
    divIdem Q [(i, 2)] = congr Q (add_zero ((2 : ℕ) • ({i} : Multiset I))).symm
      (nilIdem Q i 2) := by
  have h := juxt_tmul_one Q (ν := (2 : ℕ) • ({i} : Multiset I)) (nilIdem Q i 2)
  change juxt Q _ _ (nilIdem Q i 2 ⊗ₜ[k] (1 : KLRAlgebra Q 0)) = _
  rw [← congr_symm_apply Q (add_zero ((2 : ℕ) • ({i} : Multiset I)))]
  exact (AlgEquiv.eq_symm_apply _).2 h

omit [DecidableEq I] in
theorem forall_mem_divContent_two (i : I) : ∀ x ∈ divContent [(i, 2)], x = i := fun x hx => by
  have h : divContent [(i, 2)] = {i, i} := by simp [divContent, two_nsmul]
  rw [h] at hx
  simpa using hx

omit [DecidableEq I] in
theorem card_divContent_two (i : I) : Multiset.card (divContent [(i, 2)]) = 2 := by
  simp [divContent]

/-- Value. `[P_i] [P_i] = (q + q⁻¹) [P_{i^(2)}]`: the relation `θ_i θ_i = (q + q⁻¹) θ_i^(2)` of
the divided power holds for the classes in the ring `K₀(R)`, by the decomposition
`P_{ii} ≅ P_{i^(2)}{1} ⊕ P_{i^(2)}{-1}`. -/
theorem divClass_single_mul_self (i : I) :
    K0.divClass c Q [(i, 1)] * K0.divClass c Q [(i, 1)] =
      (T 1 + T (-1) : ℤ[T;T⁻¹]) • K0.divClass c Q [(i, 2)] := by
  obtain ⟨s, -, e⟩ := exists_divClass_single_eq c Q i
  have hμ : divContent [(i, 1)] + divContent [(i, 1)] = divContent [(i, 2)] := by
    simp [divContent, two_nsmul]
  have hi := forall_mem_divContent_two i
  have hi' : ∀ x ∈ divContent [(i, 2)], ∀ y ∈ divContent [(i, 2)], x = y :=
    fun x hx y hy => (hi x hx).trans (hi y hy).symm
  let a : Fin (Multiset.card (divContent [(i, 2)]) - 1) :=
    ⟨0, by rw [card_divContent_two]; decide⟩
  have hψ : psi Q (divContent [(i, 2)]) (divIdem Q [(i, 2)]) =
      crossSum Q a * dotSum Q (lo a) := by
    rw [divIdem_two]
    exact psi_congr_nilIdem_two Q i _ a
  have hone : idem Q ((s.append s).cast hμ) = 1 := idem_eq_one_of_forall_eq Q hi' _
  have key := K0.ofMatrix_one_eq_add c Q hi a 0
  rw [hd.out i] at key
  rw [e, idem_mul_idem c Q s s 0 0, divClass_two, ← DirectSum.of_smul]
  refine DirectSum.of_eq_of_gradedMonoid_eq ?_
  refine (mk_castHom (fun ν : Multiset I => grading c Q ν) hμ _).symm.trans (congrArg _ ?_)
  rw [K0.castHom_ofMatrix_single c Q hμ (KLRAlgebra.idem_mul_idem Q (s.append s))
    (idem_mem_grading c Q _ (s.append s)) (0 + 0)]
  refine Eq.trans (ofMatrix_congr (funext fun _ => add_zero 0) (by rw [congr_idem, hone])
    _ _ _ _) (key.trans ?_)
  rw [smul_smul, add_mul, ← T_add, ← T_add, add_smul]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [show (1 : ℤ) + -1 = 0 from rfl, T_zero, one_smul]
    exact ofMatrix_congr rfl (by rw [hψ]) _ _ _ _
  · refine Eq.trans ?_ (T_smul_ofIdem (-1 + -1)
      ⟨_, _, divMatrix_mul_self Q [(i, 2)], divMatrix_isHomog c Q [(i, 2)] 0⟩).symm
    rw [ofIdem_eq_ofMatrix]
    exact ofMatrix_congr (funext fun _ => rfl) (congrArg (fun x => Matrix.of fun _ _ : Unit => x)
      hψ.symm) _ _ _ _

/-- Value. The quantum Serre relation `[P_i] [P_j] [P_i] = [P_{i^(2)}] [P_j] + [P_j] [P_{i^(2)}]`
for vertices `i ≠ j` with `i · j = -1` and `Q_{ij} = Q_{ji} = u + v`: the relation
`θ_i θ_j θ_i = θ_i^(2) θ_j + θ_j θ_i^(2)` of Lusztig's algebra holds for the classes in the ring
`K₀(R)`, by the decomposition `P_{iji} ≅ P_{i^(2)j} ⊕ P_{ji^(2)}` of Khovanov and Lauda. -/
theorem divClass_single_mul_single_mul_single {i j : I} (hij : i ≠ j)
    (hQ : Q i j = MvPolynomial.X 0 + MvPolynomial.X 1)
    (hQ' : Q j i = MvPolynomial.X 0 + MvPolynomial.X 1) (h1 : c i j = -1) :
    K0.divClass c Q [(i, 1)] * K0.divClass c Q [(j, 1)] * K0.divClass c Q [(i, 1)] =
      K0.divClass c Q [(i, 2)] * K0.divClass c Q [(j, 1)] +
        K0.divClass c Q [(j, 1)] * K0.divClass c Q [(i, 2)] := by
  have h1' : c j i = -1 := (hc.out j i).trans h1
  have hcc : c i i = -(c i j + c j i) := by rw [hd.out i, h1, h1']; norm_num
  obtain ⟨s₁, -, e₁⟩ := exists_divClass_single_eq c Q i
  obtain ⟨s₂, -, e₂⟩ := exists_divClass_single_eq c Q j
  have hi := forall_mem_divContent_two i
  let a₀ : Fin (Multiset.card (divContent [(i, 2)]) - 1) :=
    ⟨0, by rw [card_divContent_two]; decide⟩
  have hψ : psi Q (divContent [(i, 2)]) (divIdem Q [(i, 2)]) =
      crossSum Q a₀ * dotSum Q (lo a₀) := by
    rw [divIdem_two]
    exact psi_congr_nilIdem_two Q i _ a₀
  have e₃ : K0.divClass c Q [(i, 2)] = DirectSum.of (K₀ c Q) (divContent [(i, 2)])
      (ofMatrix (fun _ : Unit => -1)
        (Matrix.of fun _ _ : Unit => crossSum Q a₀ * dotSum Q (lo a₀))
        (single_mul_single (crossSum_mul_dotSum_lo_mul_self Q
          (fun x hx y hy => (hi x hx).trans (hi y hy).symm) a₀))
        (IsHomog.single (crossSum_mul_dotSum_lo_mem_grading Q c hi a₀) (-1))) :=
    congrArg (DirectSum.of (K₀ c Q) (divContent [(i, 2)]))
      (ofMatrix_congr (funext fun _ => by rw [divShift_two]) (by rw [hψ]) _ _ _ _)
  have hν₃ : divContent [(i, 2)] = {i, i} := by simp [divContent, two_nsmul]
  have h₁ : divContent [(i, 2)] + divContent [(j, 1)] =
      divContent [(i, 1)] + divContent [(j, 1)] + divContent [(i, 1)] := by
    rw [hν₃, divContent_single, divContent_single]
    exact add_right_comm ({i} : Multiset I) {i} {j}
  have h₂ : divContent [(j, 1)] + divContent [(i, 2)] =
      divContent [(i, 1)] + divContent [(j, 1)] + divContent [(i, 1)] := by
    rw [hν₃, divContent_single, divContent_single]
    exact (add_comm ({j} : Multiset I) ({i} + {i})).trans (add_right_comm {i} {i} {j})
  have key := K0.ofMatrix_idem_append_append_eq_add Q c hij hQ hQ' hcc (divContent_single i)
    (divContent_single j) hν₃ s₁ s₂ a₀ 0 h₁ h₂ hi
  have eA : ∀ r : ℤ, r = -1 → (ofMatrix (fun _ : Unit => 0 + r)
      (Matrix.of fun _ _ : Unit => crossSum Q a₀ * dotSum Q (lo a₀))
      (single_mul_single (crossSum_mul_dotSum_lo_mul_self Q
        (fun x hx y hy => (hi x hx).trans (hi y hy).symm) a₀))
      (IsHomog.single (crossSum_mul_dotSum_lo_mem_grading Q c hi a₀) (0 + r)) :
      K₀ c Q (divContent [(i, 2)])) =
      ofMatrix (fun _ : Unit => -1)
        (Matrix.of fun _ _ : Unit => crossSum Q a₀ * dotSum Q (lo a₀))
        (single_mul_single (crossSum_mul_dotSum_lo_mul_self Q
          (fun x hx y hy => (hi x hx).trans (hi y hy).symm) a₀))
        (IsHomog.single (crossSum_mul_dotSum_lo_mem_grading Q c hi a₀) (-1)) := fun r hr =>
    ofMatrix_congr (funext fun _ => by rw [hr, zero_add]) rfl _ _ _ _
  rw [eA _ h1, eA _ h1'] at key
  rw [e₁, e₂, e₃, idem_mul_idem c Q s₁ s₂ 0 0, idem_mul_idem c Q (s₁.append s₂) s₁ (0 + 0) 0,
    of_mul_of, of_mul_of,
    ← DirectSum.of_eq_of_gradedMonoid_eq (mk_castHom (fun ν : Multiset I => grading c Q ν) h₁ _),
    ← DirectSum.of_eq_of_gradedMonoid_eq (mk_castHom (fun ν : Multiset I => grading c Q ν) h₂ _),
    ← map_add]
  exact congrArg _ ((ofMatrix_congr (funext fun _ => by norm_num) rfl _ _ _ _).trans key)

omit [Fact (IsHomogeneous c Q)] [DecidableEq I] hc hd in
/-- `1_i = e_{i,n}` for the sequence `i^(n)`, under the identification of `R(n i + 0)` with
`R(n i)`. -/
theorem divIdem_singleton (p : I × ℕ) :
    divIdem Q [p] = congr Q (add_zero (p.2 • ({p.1} : Multiset I))).symm
      (nilIdem Q p.1 p.2) := by
  have h := juxt_tmul_one Q (ν := p.2 • ({p.1} : Multiset I)) (nilIdem Q p.1 p.2)
  change juxt Q _ _ (nilIdem Q p.1 p.2 ⊗ₜ[k] (1 : KLRAlgebra Q 0)) = _
  rw [← congr_symm_apply Q (add_zero (p.2 • ({p.1} : Multiset I)))]
  exact (AlgEquiv.eq_symm_apply _).2 h

/-- Property. `[P_{i^(n) j}] = [P_{i^(n)}] [P_j]` for a vertex `i` and a divided power sequence
`j`: the idempotent of `i^(n) j` is `e_{i,n} ⊗ 1_j`, the flip `ψ` of two diagrams side by side is
made of their flips, and the shifts add up. -/
theorem divClass_cons (p : I × ℕ) (w : List (I × ℕ)) :
    K0.divClass c Q (p :: w) = K0.divClass c Q [p] * K0.divClass c Q w := by
  have hμ : divContent [p] + divContent w = divContent (p :: w) := by
    simp [divContent]
  have he : juxt Q (divContent [p]) (divContent w)
      (psi Q _ (divIdem Q [p]) ⊗ₜ[k] psi Q _ (divIdem Q w)) *
      juxt Q (divContent [p]) (divContent w)
        (psi Q _ (divIdem Q [p]) ⊗ₜ[k] psi Q _ (divIdem Q w)) =
      juxt Q (divContent [p]) (divContent w)
        (psi Q _ (divIdem Q [p]) ⊗ₜ[k] psi Q _ (divIdem Q w)) := by
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, ← psi_mul, ← psi_mul, divIdem_mul_self,
      divIdem_mul_self]
  have hdeg : juxt Q (divContent [p]) (divContent w)
      (psi Q _ (divIdem Q [p]) ⊗ₜ[k] psi Q _ (divIdem Q w)) ∈
      grading c Q (divContent [p] + divContent w) 0 := by
    have h := juxt_mem_grading Q c (psi_mem_grading Q c hc.out (divIdem_mem_grading c Q [p]))
      (psi_mem_grading Q c hc.out (divIdem_mem_grading c Q w))
    rwa [add_zero] at h
  unfold K0.divClass
  rw [of_mul_of]
  refine (DirectSum.of_eq_of_gradedMonoid_eq ?_).symm
  refine (mk_castHom (fun ν : Multiset I => grading c Q ν) hμ _).symm.trans (congrArg _ ?_)
  rw [K0.ind_ofMatrix_unit c Q _ _ _ _ _ _ _ _ (single_mul_single he)
    (IsHomog.single hdeg _)]
  rw [K0.castHom_ofMatrix_single c Q hμ he hdeg]
  refine ofMatrix_congr ?_ ?_ _ _ _ _
  · funext _
    simp [divShift]
    ring
  · ext
    rw [Matrix.of_apply, Matrix.of_apply]
    have key : psi Q (divContent [p]) (divIdem Q [p]) =
        congr Q (add_zero (p.2 • ({p.1} : Multiset I))).symm (psi Q _ (nilIdem Q p.1 p.2)) :=
      (congrArg (psi Q _) (divIdem_singleton Q p)).trans (psi_congr Q _ _)
    refine (congrArg (fun z => congr Q hμ (juxt Q (divContent [p]) (divContent w)
      (z ⊗ₜ[k] psi Q _ (divIdem Q w)))) key).trans ?_
    refine (congrArg (congr Q hμ) (juxt_congr_left Q
      (add_zero (p.2 • ({p.1} : Multiset I))).symm (psi Q _ (nilIdem Q p.1 p.2))
      (psi Q _ (divIdem Q w)))).trans ?_
    refine (congr_congr Q _ _ _).trans ?_
    exact (congr_self Q _ _).trans (psi_juxt Q (nilIdem Q p.1 p.2) (divIdem Q w)).symm

/-- Property. `[P_{ij}] = [P_i] [P_j]` for divided power sequences `i`, `j` and their
concatenation `ij`: the module `P_{ij}` is induced from the outer tensor product of `P_i` and
`P_j`. -/
theorem divClass_append (w w' : List (I × ℕ)) :
    K0.divClass c Q (w ++ w') = K0.divClass c Q w * K0.divClass c Q w' := by
  induction w with
  | nil => rw [List.nil_append, divClass_nil, one_mul]
  | cons p w ih => rw [List.cons_append, divClass_cons, ih, ← mul_assoc, ← divClass_cons]

/-- Property. `[P_i] = [P_{i₁^(n₁)}] ⋯ [P_{i_r^(n_r)}]` for `i = i₁^(n₁) ⋯ i_r^(n_r)`: the class of
a divided power sequence is the product in `K₀(R)` of the classes of its divided powers, as
`θ_{i₁}^(n₁) ⋯ θ_{i_r}^(n_r)` is in Lusztig's algebra. -/
theorem divClass_eq_prod (w : List (I × ℕ)) :
    K0.divClass c Q w = (w.map fun p => K0.divClass c Q [p]).prod := by
  induction w with
  | nil => rw [List.map_nil, List.prod_nil, divClass_nil]
  | cons p w ih => rw [List.map_cons, List.prod_cons, divClass_cons, ih]

/-- Value. `[P_{ii}] = (q + q⁻¹) [P_{i^(2)}]` for the sequence `ii` of a vertex taken twice, by
the decomposition `P_{ii} ≅ P_{i^(2)}{1} ⊕ P_{i^(2)}{-1}` of Khovanov and Lauda. -/
theorem divClass_single_single (i : I) :
    K0.divClass c Q [(i, 1), (i, 1)] = (T 1 + T (-1) : ℤ[T;T⁻¹]) • K0.divClass c Q [(i, 2)] := by
  rw [divClass_cons, divClass_single_mul_self]

/-- Example. For two different vertices `i`, `j` of a graph that are not joined by an edge, the
classes `[P_i]` and `[P_j]` commute in the ring `K₀(R)` of the graph. -/
theorem divClass_single_mul_comm_graph (G : SimpleGraph I) {i j : I} (hij : i ≠ j)
    (hadj : ¬ G.Adj i j) :
    K0.divClass (graphForm G) (graphDatum (k := k) G) [(i, 1)] *
        K0.divClass (graphForm G) (graphDatum G) [(j, 1)] =
      K0.divClass (graphForm G) (graphDatum G) [(j, 1)] *
        K0.divClass (graphForm G) (graphDatum G) [(i, 1)] := by
  refine divClass_single_mul_comm (graphForm G) (graphDatum G) hij ?_ ?_ ?_
  · unfold graphDatum
    rw [if_neg hij, if_neg hadj]
  · unfold graphDatum
    rw [if_neg hij.symm, if_neg fun h => hadj h.symm]
  · unfold graphForm
    rw [if_neg hij, if_neg hadj]

/-- Example. For two vertices `i`, `j` of a graph that are joined by an edge, the classes
satisfy the quantum Serre relation `[P_i] [P_j] [P_i] = [P_{i^(2)}] [P_j] + [P_j] [P_{i^(2)}]`
in the ring `K₀(R)` of the graph. -/
theorem divClass_single_mul_single_mul_single_graph (G : SimpleGraph I) {i j : I}
    (hadj : G.Adj i j) :
    K0.divClass (graphForm G) (graphDatum (k := k) G) [(i, 1)] *
        K0.divClass (graphForm G) (graphDatum G) [(j, 1)] *
        K0.divClass (graphForm G) (graphDatum G) [(i, 1)] =
      K0.divClass (graphForm G) (graphDatum G) [(i, 2)] *
          K0.divClass (graphForm G) (graphDatum G) [(j, 1)] +
        K0.divClass (graphForm G) (graphDatum G) [(j, 1)] *
          K0.divClass (graphForm G) (graphDatum G) [(i, 2)] := by
  refine divClass_single_mul_single_mul_single (graphForm G) (graphDatum G) hadj.ne ?_ ?_ ?_
  · unfold graphDatum
    rw [if_neg hadj.ne, if_pos hadj]
  · unfold graphDatum
    rw [if_neg hadj.ne.symm, if_pos hadj.symm]
  · unfold graphForm
    rw [if_neg hadj.ne, if_pos hadj]

end Divided

end KLRAlgebra.K0
