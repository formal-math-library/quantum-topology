import Canon.Lemmas.KhovanovRozansky.CircleSplitting
import Canon.Lemmas.KhovanovRozansky.LinkCube
import Canon.Lemmas.KhovanovRozansky.TwoStep
import Canon.Lemmas.MatrixFactorization.CyclicCohomology

/-!
# Nested tensor products of factorizations of Koszul type

The right-nested tensor product of factorizations of Koszul type of rank `2 + 2`, followed by
factorizations with zero differential, is in Koszul form over the product of the latter
(`KhovanovRozansky.complex.exists_isKoszulOver_nestedTensor`); a product of factorizations of
rank one with zero differential has zero differential and one generator
(`KhovanovRozansky.complex.exists_gen_nestedTensor_zeroDifferential`).  Together: when the chosen
elements of the pairs form a regular sequence in some order, the cohomology of such a product is
cyclic (`KhovanovRozansky.complex.exists_isCyclicCohomology_nestedTensor`).

The terms of the complex of a crossing are of Koszul type
(`KhovanovRozansky.isTwoStep_crossingSplitting_obj`), so this applies to the factorization at
every vertex of a cube whose directions are the crossings of a marked diagram and its circles
(`KhovanovRozansky.complex.exists_isCyclicCohomology_vertex`, for `n = 2`).
-/

open MatrixFactorization GradedFactorization RingTheory.Sequence

namespace KhovanovRozansky

namespace complex

variable {ι : Type} {n : ℕ}

/-- The concatenation of a family of lists of two elements, indexed by `Fin (c + 1)`, starts
with the two elements of index `0`. -/
theorem flatten_ofFn_pair_succ {α : Type} {c : ℕ} (p q : Fin (c + 1) → α) :
    (List.ofFn fun i => [p i, q i]).flatten
      = p 0 :: q 0 :: (List.ofFn fun i : Fin c => [p i.succ, q i.succ]).flatten := by
  rw [List.ofFn_succ, List.flatten_cons]
  rfl

/-- The right-nested tensor product of factorizations `K i` of Koszul type of rank `2 + 2`,
followed by factorizations whose product has zero differential, is in Koszul form over that
product, for the list of the two pairs of every `K i` and any flags; the generators are those
selected by the flags in every `K i`, and their parities and degrees are the sums of the
parities and of the degrees of the selected basis elements. -/
theorem exists_isKoszulOver_nestedTensor
    (T₀ : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w))
    (hT₀ : ∀ z, (nestedTensor T₀).2.d z = 0) :
    ∀ (c : ℕ) (K : Fin c → Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)
      (a₁ b₁ a₂ b₂ : Fin c → MvPolynomial ι ℚ) (gen : ∀ i, Fin 2 ⊕ Fin 2 → (K i).2.Gen)
      (_ : ∀ i, (K i).2.IsTwoStep (a₁ i) (b₁ i) (a₂ i) (b₂ i) (gen i)) (f₁ f₂ : Fin c → Bool)
      (L : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)),
      L = List.ofFn K ++ T₀ →
      ∃ emb : (nestedTensor T₀).2.Gen → (nestedTensor L).2.Gen,
        (nestedTensor L).2.IsKoszulOver (nestedTensor T₀).2
          (List.ofFn fun i => [(a₁ i, b₁ i, f₁ i), (a₂ i, b₂ i, f₂ i)]).flatten emb ∧
        (∀ g₀, (nestedTensor L).2.parity (emb g₀)
          = ∑ i, (K i).2.parity (gen i (twoStepSel (f₁ i) (f₂ i)))
            + (nestedTensor T₀).2.parity g₀) ∧
        ∀ g₀, (nestedTensor L).2.deg (emb g₀)
          = ∑ i, (K i).2.deg (gen i (twoStepSel (f₁ i) (f₂ i))) + (nestedTensor T₀).2.deg g₀ := by
  intro c
  induction c with
  | zero =>
    intro K a₁ b₁ a₂ b₂ gen _ f₁ f₂ L hL
    rw [List.ofFn_zero, List.nil_append] at hL
    subst hL
    refine ⟨id, ?_, fun g₀ => ?_, fun g₀ => ?_⟩
    · rw [List.ofFn_zero, List.flatten_nil]
      exact isKoszulOver_self _ hT₀
    · rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      rfl
    · rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      rfl
  | succ c ih =>
    intro K a₁ b₁ a₂ b₂ gen hK f₁ f₂ L hL
    obtain ⟨L', hL'⟩ : ∃ L', L' = List.ofFn (fun i : Fin c => K i.succ) ++ T₀ := ⟨_, rfl⟩
    have hL2 : L = K 0 :: L' := by rw [hL, hL', List.ofFn_succ]; rfl
    subst hL2
    obtain ⟨emb', hF', hpar', hdeg'⟩ := ih (fun i => K i.succ) (fun i => a₁ i.succ)
      (fun i => b₁ i.succ) (fun i => a₂ i.succ) (fun i => b₂ i.succ) (fun i => gen i.succ)
      (fun i => hK i.succ) (fun i => f₁ i.succ) (fun i => f₂ i.succ) L' hL'
    rw [flatten_ofFn_pair_succ (fun i => (a₁ i, b₁ i, f₁ i)) (fun i => (a₂ i, b₂ i, f₂ i))]
    have hlen := congrArg List.length hL'
    simp only [List.length_append, List.length_ofFn] at hlen
    rcases L' with _ | ⟨q, L''⟩
    · simp only [List.length_nil] at hlen
      have hc : c = 0 := by omega
      have hT0 : T₀ = [] := List.length_eq_zero_iff.mp (by omega)
      subst hc hT0
      refine ⟨fun _ => gen 0 (twoStepSel (f₁ 0) (f₂ 0)), ?_, fun g₀ => ?_, fun g₀ => ?_⟩
      · rw [List.ofFn_zero, List.flatten_nil]
        exact (hK 0).isKoszulOver_unit (fun _ => 0) (fun _ => 0) (f₁ 0) (f₂ 0)
      · rw [Fin.sum_univ_one]
        exact (add_zero _).symm
      · rw [Fin.sum_univ_one]
        exact (add_zero _).symm
    · rw [nestedTensor_cons_of_ne_nil _ _ (List.cons_ne_nil q L'')]
      refine ⟨fun g₀ => ((gen 0 (twoStepSel (f₁ 0) (f₂ 0)), emb' g₀) :
        (K 0).2.Gen × (nestedTensor (q :: L'')).2.Gen), ?_, fun g₀ => ?_, fun g₀ => ?_⟩
      · exact (hK 0).isKoszulOver_tensor hF' (f₁ 0) (f₂ 0)
      · rw [Fin.sum_univ_succ, add_assoc, ← hpar' g₀]
        rfl
      · rw [Fin.sum_univ_succ, add_assoc, ← hdeg' g₀]
        rfl

/-- The tensor product of two factorizations with zero differential has zero differential. -/
theorem tensor_d_eq_zero {w₁ w₂ : MvPolynomial ι ℚ} (M : GradedFactorization ι n w₁)
    (N : GradedFactorization ι n w₂) (hM : ∀ z, M.d z = 0) (hN : ∀ z, N.d z = 0)
    (z : (M.tensor N).carrier) : (M.tensor N).d z = 0 := by
  have h1 : M.d = 0 := LinearMap.ext hM
  have h2 : N.d = 0 := LinearMap.ext hN
  have e : (TensorProduct.map M.d LinearMap.id + TensorProduct.map M.sign N.d :
      TensorProduct (MvPolynomial ι ℚ) M.carrier N.carrier →ₗ[MvPolynomial ι ℚ]
        TensorProduct (MvPolynomial ι ℚ) M.carrier N.carrier) = 0 := by
    rw [h1, h2, TensorProduct.map_zero_left, TensorProduct.map_zero_right, add_zero]
  exact LinearMap.congr_fun e z

/-- The right-nested tensor product of factorizations of rank one with zero differential has
zero differential and only one generator, whose parity and degree are the sums of the parities
and of the degrees of the factors. -/
theorem exists_gen_nestedTensor_zeroDifferential :
    ∀ (l : ℕ) (p : Fin l → ZMod 2) (dg : Fin l → ℤ)
      (T : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)),
      T = List.ofFn (fun i => (⟨0, zeroDifferential ι n Unit (fun _ => p i) fun _ => dg i⟩ :
        Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)) →
      (∀ z, (nestedTensor T).2.d z = 0) ∧ ∃ g₀ : (nestedTensor T).2.Gen, (∀ g, g = g₀) ∧
        (nestedTensor T).2.parity g₀ = ∑ i, p i ∧ (nestedTensor T).2.deg g₀ = ∑ i, dg i := by
  intro l
  induction l with
  | zero =>
    intro p dg T hT
    rw [List.ofFn_zero] at hT
    subst hT
    refine ⟨fun z => rfl, (), fun g => rfl, ?_, ?_⟩
    · rw [Finset.univ_eq_empty, Finset.sum_empty]
      rfl
    · rw [Finset.univ_eq_empty, Finset.sum_empty]
      rfl
  | succ l ih =>
    intro p dg T hT
    obtain ⟨T', hT'⟩ : ∃ T', T' = List.ofFn (fun i : Fin l =>
      (⟨0, zeroDifferential ι n Unit (fun _ => p i.succ) fun _ => dg i.succ⟩ :
        Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)) := ⟨_, rfl⟩
    have hT2 : T = ⟨0, zeroDifferential ι n Unit (fun _ => p 0) fun _ => dg 0⟩ :: T' := by
      rw [hT, hT', List.ofFn_succ]
    subst hT2
    obtain ⟨hd', g₀', hg₀', hpar', hdeg'⟩ := ih (fun i => p i.succ) (fun i => dg i.succ) T' hT'
    have hlen := congrArg List.length hT'
    simp only [List.length_ofFn] at hlen
    rcases T' with _ | ⟨q, T''⟩
    · simp only [List.length_nil] at hlen
      subst hlen
      refine ⟨fun z => rfl, (), fun g => rfl, ?_, ?_⟩
      · rw [Fin.sum_univ_one]
        rfl
      · rw [Fin.sum_univ_one]
        rfl
    · rw [nestedTensor_cons_of_ne_nil _ _ (List.cons_ne_nil q T'')]
      refine ⟨fun z => ?_, (((), g₀') : Unit × (nestedTensor (q :: T'')).2.Gen),
        fun g => Prod.ext rfl (hg₀' g.2), ?_, ?_⟩
      · exact tensor_d_eq_zero _ _ (fun _ => rfl) hd' z
      · rw [Fin.sum_univ_succ, ← hpar']
        rfl
      · rw [Fin.sum_univ_succ, ← hdeg']
        rfl

/-- The cohomology of a nested tensor product of factorizations of Koszul type of rank `2 + 2`
followed by factorizations of rank one with zero differential: for any flags there is a generator
`G`, of parity and degree the sums of those of the basis elements that the flags select and of
those of the factors of rank one, such that the cohomology is cyclic for the ideal of the chosen
elements and `G` as soon as the potential vanishes and the chosen elements form a regular
sequence in some order. -/
theorem exists_isCyclicCohomology_nestedTensor {c l : ℕ}
    (K : Fin c → Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)
    (a₁ b₁ a₂ b₂ : Fin c → MvPolynomial ι ℚ) (gen : ∀ i, Fin 2 ⊕ Fin 2 → (K i).2.Gen)
    (hK : ∀ i, (K i).2.IsTwoStep (a₁ i) (b₁ i) (a₂ i) (b₂ i) (gen i)) (f₁ f₂ : Fin c → Bool)
    (p : Fin l → ZMod 2) (dg : Fin l → ℤ)
    (L : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w))
    (hL : L = List.ofFn K ++ List.ofFn (fun i =>
      (⟨0, zeroDifferential ι n Unit (fun _ => p i) fun _ => dg i⟩ :
        Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w))) :
    ∃ G : (nestedTensor L).2.Gen,
      (nestedTensor L).2.parity G
        = ∑ i, (K i).2.parity (gen i (twoStepSel (f₁ i) (f₂ i))) + ∑ i, p i ∧
      (nestedTensor L).2.deg G
        = ∑ i, (K i).2.deg (gen i (twoStepSel (f₁ i) (f₂ i))) + ∑ i, dg i ∧
      ((nestedTensor L).1 = 0 →
        (∃ l', (List.ofFn fun i => [(a₁ i, b₁ i, f₁ i), (a₂ i, b₂ i, f₂ i)]).flatten.Perm l' ∧
          IsWeaklyRegular (MvPolynomial ι ℚ) (l'.map Kos.chosen)) →
        (nestedTensor L).2.IsCyclicCohomology (Ideal.ofList
          ((List.ofFn fun i => [(a₁ i, b₁ i, f₁ i), (a₂ i, b₂ i, f₂ i)]).flatten.map Kos.chosen))
          G) := by
  obtain ⟨hd₀, g₀, hg₀, hpar₀, hdeg₀⟩ := exists_gen_nestedTensor_zeroDifferential (ι := ι)
    (n := n) l p dg _ rfl
  obtain ⟨emb, hF, hpar, hdeg⟩ := exists_isKoszulOver_nestedTensor _ hd₀ c K a₁ b₁ a₂ b₂ gen hK
    f₁ f₂ L hL
  exact ⟨emb g₀, by rw [hpar, hpar₀], by rw [hdeg, hdeg₀],
    fun hw hreg => hF.isCyclicCohomology hw g₀ hg₀ hreg⟩

end complex

section crossing

variable {ι : Type}

/-- The standard basis of a term of the complex of a crossing: the two even and the two odd basis
elements of the factorization of a resolution. -/
def crossingGen (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    ∀ positive b : Bool,
      Fin 2 ⊕ Fin 2 → ((crossingSplitting n i₁ i₂ i₃ i₄ positive).obj b).Gen
  | true, false => id
  | true, true => id
  | false, false => id
  | false, true => id

/-- The first pair of the factorization of a resolution of a crossing: `(u₁, x₁ + x₂ - x₃ - x₄)`
for the resolution with a wide edge and `(π₁₄, x₁ - x₄)` for the oriented resolution. -/
noncomputable def crossingPair₁ (n : ℕ) (i₁ i₂ i₃ i₄ : ι) (wide : Bool) :
    MvPolynomial ι ℚ × MvPolynomial ι ℚ :=
  bif wide then
    (wideEdgeU₁ n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃) (MvPolynomial.X i₄),
      MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃ - MvPolynomial.X i₄)
  else (arcPoly n (MvPolynomial.X i₁) (MvPolynomial.X i₄), MvPolynomial.X i₁ - MvPolynomial.X i₄)

/-- The second pair of the factorization of a resolution of a crossing: `(u₂, x₁ x₂ - x₃ x₄)`
for the resolution with a wide edge and `(π₂₃, x₂ - x₃)` for the oriented resolution. -/
noncomputable def crossingPair₂ (n : ℕ) (i₁ i₂ i₃ i₄ : ι) (wide : Bool) :
    MvPolynomial ι ℚ × MvPolynomial ι ℚ :=
  bif wide then
    (wideEdgeU₂ n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃) (MvPolynomial.X i₄),
      MvPolynomial.X i₁ * MvPolynomial.X i₂ - MvPolynomial.X i₃ * MvPolynomial.X i₄)
  else (arcPoly n (MvPolynomial.X i₂) (MvPolynomial.X i₃), MvPolynomial.X i₂ - MvPolynomial.X i₃)

/-- The degrees of the standard basis elements of the terms of the complex of a crossing. -/
def crossingGenDeg (n : ℕ) : Bool → Bool → Fin 2 ⊕ Fin 2 → ℤ
  | true, false => fun s => Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n] s + (1 - n)
  | true, true => fun s => Sum.elim ![0, 4 - 2 * (n : ℤ)] ![1 - (n : ℤ), 3 - n] s + -1 + -n
  | false, false => fun s => Sum.elim ![0, 4 - 2 * (n : ℤ)] ![1 - (n : ℤ), 3 - n] s + -1 + n
  | false, true => fun s => Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n] s + (n - 1)

/-- Each term of the complex of a crossing is of Koszul type of rank `2 + 2` in its standard
basis: the term `b` of a positive or negative crossing is the factorization of the resolution
with a wide edge exactly when `b` is the sign of the crossing. -/
theorem isTwoStep_crossingSplitting_obj (n : ℕ) (i₁ i₂ i₃ i₄ : ι) (positive b : Bool) :
    ((crossingSplitting n i₁ i₂ i₃ i₄ positive).obj b).IsTwoStep
      (crossingPair₁ n i₁ i₂ i₃ i₄ (positive == b)).1
      (crossingPair₁ n i₁ i₂ i₃ i₄ (positive == b)).2
      (crossingPair₂ n i₁ i₂ i₃ i₄ (positive == b)).1
      (crossingPair₂ n i₁ i₂ i₃ i₄ (positive == b)).2 (crossingGen n i₁ i₂ i₃ i₄ positive b) := by
  cases positive <;> cases b
  · exact (isTwoStep_resolutionOne n i₁ i₂ i₃ i₄).gradingShift n
  · exact (isTwoStep_resolutionZero n i₁ i₂ i₃ i₄).gradingShift (n - 1)
  · exact (isTwoStep_resolutionZero n i₁ i₂ i₃ i₄).gradingShift (1 - n)
  · exact (isTwoStep_resolutionOne n i₁ i₂ i₃ i₄).gradingShift (-n)

/-- The standard basis elements of a term of the complex of a crossing: the first two are even
and the last two are odd. -/
theorem parity_crossingGen (n : ℕ) (i₁ i₂ i₃ i₄ : ι) (positive b : Bool) (s : Fin 2 ⊕ Fin 2) :
    ((crossingSplitting n i₁ i₂ i₃ i₄ positive).obj b).parity
      (crossingGen n i₁ i₂ i₃ i₄ positive b s) = Sum.elim (fun _ => 0) (fun _ => 1) s := by
  cases positive <;> cases b <;> rfl

/-- The degrees of the standard basis elements of a term of the complex of a crossing. -/
theorem deg_crossingGen (n : ℕ) (i₁ i₂ i₃ i₄ : ι) (positive b : Bool) (s : Fin 2 ⊕ Fin 2) :
    ((crossingSplitting n i₁ i₂ i₃ i₄ positive).obj b).deg
      (crossingGen n i₁ i₂ i₃ i₄ positive b s) = crossingGenDeg n positive b s := by
  cases positive <;> cases b <;> rfl

/-- The elements of the two pairs of the factorization of a resolution of a crossing are
homogeneous. -/
theorem exists_hasDegree_crossingPair (n : ℕ) (i₁ i₂ i₃ i₄ : ι) (wide : Bool) :
    (∃ k, HasDegree (crossingPair₁ n i₁ i₂ i₃ i₄ wide).1 k) ∧
      (∃ k, HasDegree (crossingPair₁ n i₁ i₂ i₃ i₄ wide).2 k) ∧
      (∃ k, HasDegree (crossingPair₂ n i₁ i₂ i₃ i₄ wide).1 k) ∧
      ∃ k, HasDegree (crossingPair₂ n i₁ i₂ i₃ i₄ wide).2 k := by
  have hx : ∀ i : ι, HasDegree (MvPolynomial.X i : MvPolynomial ι ℚ) 2 := HasDegree.X
  cases wide
  · exact ⟨⟨_, hasDegree_arcPoly n (hx i₁) (hx i₄)⟩, ⟨_, (hx i₁).sub (hx i₄)⟩,
      ⟨_, hasDegree_arcPoly n (hx i₂) (hx i₃)⟩, ⟨_, (hx i₂).sub (hx i₃)⟩⟩
  · exact ⟨⟨_, hasDegree_wideEdgeU₁ n i₁ i₂ i₃ i₄⟩,
      ⟨_, (((hx i₁).add (hx i₂)).sub (hx i₃)).sub (hx i₄)⟩,
      ⟨_, hasDegree_wideEdgeU₂ n i₁ i₂ i₃ i₄⟩,
      ⟨_, ((hx i₁).mul (hx i₂)).sub ((hx i₃).mul (hx i₄))⟩⟩

end crossing

namespace complex

variable {a b : ℕ}

/-- The pairs, with flags, of the factorization at a vertex `t` of the cube of resolutions of a
marked oriented diagram: for every crossing, the two pairs of the resolution that the vertex
picks, the one with a wide edge exactly when the coordinate of the vertex is the sign of the
crossing. -/
noncomputable def vertexPairs (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D)
    (t f₁ f₂ : Fin D.numCrossings → Bool) :
    List (MvPolynomial (m.Mark o) ℚ × MvPolynomial (m.Mark o) ℚ × Bool) :=
  (List.ofFn fun c : Fin D.numCrossings =>
    [((crossingPair₁ n (crossingMarks D o m c).1 (crossingMarks D o m c).2.1
          (crossingMarks D o m c).2.2.1 (crossingMarks D o m c).2.2.2 (isPositive D o c == t c)).1,
        (crossingPair₁ n (crossingMarks D o m c).1 (crossingMarks D o m c).2.1
          (crossingMarks D o m c).2.2.1 (crossingMarks D o m c).2.2.2 (isPositive D o c == t c)).2,
        f₁ c),
      ((crossingPair₂ n (crossingMarks D o m c).1 (crossingMarks D o m c).2.1
          (crossingMarks D o m c).2.2.1 (crossingMarks D o m c).2.2.2 (isPositive D o c == t c)).1,
        (crossingPair₂ n (crossingMarks D o m c).1 (crossingMarks D o m c).2.1
          (crossingMarks D o m c).2.2.1 (crossingMarks D o m c).2.2.2 (isPositive D o c == t c)).2,
        f₂ c)]).flatten

/-- The chosen elements of the pairs of a vertex of the cube of resolutions are homogeneous. -/
theorem exists_hasDegree_of_mem_vertexPairs (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation)
    (m : Marking D) (t f₁ f₂ : Fin D.numCrossings → Bool) (r : MvPolynomial (m.Mark o) ℚ)
    (hr : r ∈ (vertexPairs n D o m t f₁ f₂).map Kos.chosen) : ∃ k, HasDegree r k := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
  obtain ⟨L, hL, hpL⟩ := List.mem_flatten.1 hp
  obtain ⟨c, rfl⟩ := (List.mem_ofFn' _ _).1 hL
  obtain ⟨h1, h2, h3, h4⟩ := exists_hasDegree_crossingPair n (crossingMarks D o m c).1
    (crossingMarks D o m c).2.1 (crossingMarks D o m c).2.2.1 (crossingMarks D o m c).2.2.2
    (isPositive D o c == t c)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpL
  rcases hpL with rfl | rfl
  · cases hf : f₁ c
    · simpa [Kos.chosen, hf] using h2
    · simpa [Kos.chosen, hf] using h1
  · cases hf : f₂ c
    · simpa [Kos.chosen, hf] using h4
    · simpa [Kos.chosen, hf] using h3

/-- The factorization at a vertex of a cube whose directions are the crossings of a marked
oriented diagram, each with the two terms of its complex, followed by `l` circles, each with its
two summands of rank one (`n = 2`): for any flags there is a generator `G`, of explicit parity
and degree, such that the cohomology is cyclic for the ideal of the chosen elements of the pairs
of the vertex and `G`, as soon as the potential vanishes and the chosen elements form a regular
sequence in some order. -/
theorem exists_isCyclicCohomology_vertex (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D)
    {l : ℕ} (f : Fin (D.numCrossings + l) → Σ P : Piece (m.Mark o) 2, Splitting P.2 Bool)
    (hf₁ : ∀ c, f (Fin.castAdd l c) = crossingCube 2 D o m c)
    (hf₂ : ∀ j, f (Fin.natAdd D.numCrossings j)
      = ⟨Piece.ofFactorization (loopFactor (m.Mark o) 2), circleSplitting (m.Mark o)⟩)
    (t : Fin (D.numCrossings + l) → Bool) (f₁ f₂ : Fin D.numCrossings → Bool)
    (P : Σ w : MvPolynomial (m.Mark o) ℚ, GradedFactorization (m.Mark o) 2 w)
    (hP : P = nestedTensor (vertexList [] f t)) :
    ∃ G : P.2.Gen,
      P.2.parity G = ∑ c : Fin D.numCrossings,
          Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) (twoStepSel (f₁ c) (f₂ c))
        + (l : ZMod 2) ∧
      P.2.deg G = ∑ c : Fin D.numCrossings, crossingGenDeg 2 (isPositive D o c)
          (t (Fin.castAdd l c)) (twoStepSel (f₁ c) (f₂ c))
        + ∑ j : Fin l, (bif t (Fin.natAdd D.numCrossings j) then 1 else -1) ∧
      (P.1 = 0 →
        (∃ l', (vertexPairs 2 D o m (fun c => t (Fin.castAdd l c)) f₁ f₂).Perm l' ∧
          IsWeaklyRegular (MvPolynomial (m.Mark o) ℚ) (l'.map Kos.chosen)) →
        P.2.IsCyclicCohomology (Ideal.ofList
          ((vertexPairs 2 D o m (fun c => t (Fin.castAdd l c)) f₁ f₂).map Kos.chosen)) G) := by
  subst hP
  have hlist : vertexList [] f t
      = List.ofFn (fun c : Fin D.numCrossings =>
          (⟨(crossingCube 2 D o m c).1.1, (crossingCube 2 D o m c).2.obj (t (Fin.castAdd l c))⟩ :
            Σ w : MvPolynomial (m.Mark o) ℚ, GradedFactorization (m.Mark o) 2 w))
        ++ List.ofFn (fun j : Fin l =>
          (⟨0, zeroDifferential (m.Mark o) 2 Unit (fun _ => 1)
            fun _ => bif t (Fin.natAdd D.numCrossings j) then 1 else -1⟩ :
            Σ w : MvPolynomial (m.Mark o) ℚ, GradedFactorization (m.Mark o) 2 w)) := by
    rw [vertexList, List.append_nil, ← List.ofFn_fin_append]
    congr 1
    funext i
    refine Fin.addCases (fun c => ?_) (fun j => ?_) i
    · rw [Fin.append_left, hf₁]
    · rw [Fin.append_right, hf₂]
      cases t (Fin.natAdd D.numCrossings j) <;> rfl
  obtain ⟨G, hpar, hdeg, hcyc⟩ := exists_isCyclicCohomology_nestedTensor
    (fun c : Fin D.numCrossings =>
      (⟨(crossingCube 2 D o m c).1.1, (crossingCube 2 D o m c).2.obj (t (Fin.castAdd l c))⟩ :
        Σ w : MvPolynomial (m.Mark o) ℚ, GradedFactorization (m.Mark o) 2 w))
    _ _ _ _
    (fun c => crossingGen 2 (crossingMarks D o m c).1 (crossingMarks D o m c).2.1
      (crossingMarks D o m c).2.2.1 (crossingMarks D o m c).2.2.2 (isPositive D o c)
      (t (Fin.castAdd l c)))
    (fun c => isTwoStep_crossingSplitting_obj 2 _ _ _ _ (isPositive D o c) (t (Fin.castAdd l c)))
    f₁ f₂ (fun _ => 1) (fun j => bif t (Fin.natAdd D.numCrossings j) then 1 else -1)
    (vertexList [] f t) hlist
  refine ⟨G, ?_, ?_, hcyc⟩
  · rw [hpar]
    congr 1
    · exact Finset.sum_congr rfl fun c _ => parity_crossingGen 2 _ _ _ _ _ _ _
    · simp
  · rw [hdeg]
    congr 1
    exact Finset.sum_congr rfl fun c _ => deg_crossingGen 2 _ _ _ _ _ _ _

end complex

end KhovanovRozansky
