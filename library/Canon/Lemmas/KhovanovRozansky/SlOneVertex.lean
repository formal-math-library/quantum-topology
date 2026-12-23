import Canon.Lemmas.KhovanovRozansky.SlTwoComparison
import Canon.Lemmas.KhovanovRozansky.OneCrossing

/-!
# The factorizations at the vertices of the cube of resolutions of a link diagram, for `n = 1`

For `n = 1` the polynomial `u₂` of a wide edge is a non-zero constant, so the factorization at a
vertex of the cube of resolutions of a link diagram at which some crossing has the resolution
with a wide edge has no cohomology
(`KhovanovRozansky.subsingleton_cohomology_vertex_one`).  At the one remaining vertex every
crossing has the oriented resolution; the factorization there is a Koszul factorization of
linear forms that span all the variables, and its cohomology is the field `ℚ`, in degree `0` and
in one parity (`KhovanovRozansky.exists_finrank_cohomology_vertex_one`).
-/

open MatrixFactorization GradedFactorization RingTheory.Sequence MvPolynomial

/-- Every sequence is weakly regular on a module with one element. -/
theorem RingTheory.Sequence.isWeaklyRegular_of_subsingleton {R : Type*} [CommRing R]
    (M : Type*) [AddCommGroup M] [Module R M] [Subsingleton M] (rs : List R) :
    IsWeaklyRegular M rs := by
  refine ⟨fun i _ => ?_⟩
  intro a b _
  exact Subsingleton.elim _ _

/-- A sequence that begins with a unit is weakly regular, on every module. -/
theorem RingTheory.Sequence.isWeaklyRegular_cons_of_isUnit {R : Type*} [CommRing R]
    (M : Type*) [AddCommGroup M] [Module R M] {u : R} (hu : IsUnit u) (rs : List R) :
    IsWeaklyRegular M (u :: rs) := by
  rw [isWeaklyRegular_cons_iff]
  refine ⟨?_, ?_⟩
  · intro a b hab
    obtain ⟨v, rfl⟩ := hu
    have := congrArg (fun x => (↑v⁻¹ : R) • x) hab
    simpa [smul_smul] using this
  · have : Subsingleton (QuotSMulTop u M) := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      rw [Submodule.Quotient.eq]
      obtain ⟨v, rfl⟩ := hu
      have h : a - b = (v : R) • ((↑v⁻¹ : R) • (a - b)) := by
        rw [smul_smul, Units.mul_inv, one_smul]
      rw [h]
      exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
    exact isWeaklyRegular_of_subsingleton _ rs

namespace MatrixFactorization

/-- A homogeneous polynomial of non-zero degree lies in every ideal that contains all the
variables. -/
theorem HasDegree.mem_of_forall_X_mem {ι : Type} {I : Ideal (MvPolynomial ι ℚ)}
    (hI : ∀ i, (MvPolynomial.X i : MvPolynomial ι ℚ) ∈ I) {p : MvPolynomial ι ℚ} {k : ℤ}
    (hp : HasDegree p k) (hk : k ≠ 0) : p ∈ I := by
  rw [p.as_sum]
  refine I.sum_mem fun d hd => ?_
  have hd0 : d ≠ 0 := by
    rintro rfl
    have := (hasDegree_iff p k).1 hp 0 (MvPolynomial.mem_support_iff.1 hd)
    simp at this
    exact hk this.symm
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra h
    exact hd0 (Finsupp.ext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  have e : monomial d (coeff d p)
      = monomial (d - Finsupp.single i 1) (coeff d p) * MvPolynomial.X i := by
    rw [MvPolynomial.X, monomial_mul, mul_one,
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))]
  rw [e]
  exact I.mul_mem_left _ (hI i)

end MatrixFactorization

namespace KhovanovRozansky

/-- For `n = 1` the polynomial of an arc is the sum of the variables at its two ends. -/
theorem arcPoly_one {A : Type*} [CommRing A] (x y : A) : arcPoly 1 x y = y + x := by
  simp [arcPoly, Finset.sum_range_succ]

namespace ClosedGraph

variable {M : Type} (Γ : ClosedGraph M)

/-- For `n = 1`, on a closed graph without wide edges, the chosen elements of the Koszul pairs
with the flags of the closing pieces: the sum of the two variables at the closing arc of each
circle and the difference of the two variables at every other arc.  They form a weakly regular
sequence, they generate an ideal that contains all the variables, and the quotient of the
polynomial ring by this ideal has dimension `1` over `ℚ`. -/
theorem isWeaklyRegular_koszulPairs_one (hw : Γ.wide = []) (fA fB : (Fin 4 → M) → Bool) :
    IsWeaklyRegular (MvPolynomial M ℚ)
        ((koszulPairs 1 Γ.wide Γ.arcs fA fB fun a => Γ.isClosing (Sum.inr a)).map Kos.chosen) ∧
      (∀ i, (X i : MvPolynomial M ℚ) ∈ Ideal.ofList
        ((koszulPairs 1 Γ.wide Γ.arcs fA fB
          fun a => Γ.isClosing (Sum.inr a)).map Kos.chosen)) ∧
      Module.Finite ℚ (MvPolynomial M ℚ ⧸ Ideal.ofList
        ((koszulPairs 1 Γ.wide Γ.arcs fA fB
          fun a => Γ.isClosing (Sum.inr a)).map Kos.chosen)) ∧
      Module.finrank ℚ (MvPolynomial M ℚ ⧸ Ideal.ofList
        ((koszulPairs 1 Γ.wide Γ.arcs fA fB fun a => Γ.isClosing (Sum.inr a)).map Kos.chosen))
        = 1 := by
  have := Γ.finite
  set Lc : List (MvPolynomial M ℚ) := Γ.arcs.map fun a =>
    if Γ.isClosing (Sum.inr a) = true then X a.2 + X a.1 else X a.1 - X a.2 with hLc
  have hchosen : (koszulPairs 1 Γ.wide Γ.arcs fA fB fun a => Γ.isClosing (Sum.inr a)).map
      Kos.chosen = Lc := by
    unfold koszulPairs
    rw [hw, List.flatMap_nil, List.nil_append, List.map_map, hLc]
    refine List.map_congr_left fun a _ => ?_
    cases h : Γ.isClosing (Sum.inr a) <;> simp [Kos.chosen, h, arcPoly_one]
  rw [hchosen]
  have hlen : Lc.length = Nat.card M := by
    rw [hLc, List.length_map, Γ.natCard_eq_two_mul_add, hw, List.length_nil, mul_zero, zero_add]
  have hX : ∀ i : M, (X i : MvPolynomial M ℚ) ∈
      Submodule.span ℚ (Set.range (X : M → MvPolynomial M ℚ)) :=
    fun i => Submodule.subset_span ⟨i, rfl⟩
  have hmemLc : ∀ a ∈ Γ.arcs, (if Γ.isClosing (Sum.inr a) = true then
      (X a.2 + X a.1 : MvPolynomial M ℚ) else X a.1 - X a.2) ∈ Lc := fun a ha =>
    List.mem_map.2 ⟨a, ha, rfl⟩
  -- the linear forms of the graph are among the chosen elements
  have hle : Γ.linearSpan ≤ Submodule.span ℚ {x | x ∈ Lc} := by
    refine Submodule.span_le.2 fun x hx => ?_
    obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 (show x ∈ Γ.linearForms from hx)
    rcases p with t | a
    · have := Γ.inl_mem_markedPieces.1 hp
      rw [hw] at this
      exact absurd this List.not_mem_nil
    · have ha := Γ.inr_mem_markedPieces.1 hp
      simp only [linearPart] at hxp
      split_ifs at hxp with hcl
      · exact absurd hxp List.not_mem_nil
      · rw [List.mem_singleton.1 hxp]
        have := hmemLc a ha
        rw [if_neg hcl] at this
        exact Submodule.subset_span (show _ ∈ {x | x ∈ Lc} from this)
  -- the variable at the closing mark of every circle
  have hclosing : ∀ c : Quot Γ.Joined,
      (X (pieceHead (Γ.closingPiece c)) : MvPolynomial M ℚ) ∈
        Submodule.span ℚ {x | x ∈ Lc} := by
    intro c
    have hmem := Γ.closingPiece_mem c
    have hcl := Γ.isClosing_closingPiece c
    have hhead := Γ.headForm_mem_linearSpan hmem
    generalize Γ.closingPiece c = p at hmem hcl hhead
    rcases p with t | a
    · have := Γ.inl_mem_markedPieces.1 hmem
      rw [hw] at this
      exact absurd this List.not_mem_nil
    · have ha := Γ.inr_mem_markedPieces.1 hmem
      have h1 := hmemLc a ha
      rw [if_pos hcl] at h1
      have h2 : (X a.1 - X a.2 : MvPolynomial M ℚ) ∈ Submodule.span ℚ {x | x ∈ Lc} :=
        hle hhead
      have h3 := Submodule.add_mem _
        (Submodule.subset_span (show _ ∈ {x | x ∈ Lc} from h1)) h2
      have e : (X a.2 + X a.1 + (X a.1 - X a.2) : MvPolynomial M ℚ) = (2 : ℚ) • X a.1 := by
        rw [two_smul]
        ring
      rw [e] at h3
      exact (Submodule.smul_mem_iff _ (by norm_num)).1 h3
  have hspan : ∀ i : M, (X i : MvPolynomial M ℚ) ∈ Submodule.span ℚ {x | x ∈ Lc} := by
    intro i
    have hc := hclosing (Γ.circleOf i)
    rcases Γ.sub_or_add_mem_linearSpan
      (Quot.eqvGen_exact (Γ.circleOf_closingPiece (Γ.circleOf i)).symm) with h | h
    · have h' := Submodule.add_mem _ (hle h) hc
      rwa [sub_add_cancel] at h'
    · have h' := Submodule.sub_mem _ (hle h) hc
      rwa [add_sub_cancel_right] at h'
  have key := isWeaklyRegular_and_finrank_of_linear_of_sub_sq_mem (σ := M) Lc.length 0
    (by rw [add_zero, hlen]) Lc.get (fun c : Fin 0 => c.elim0) ?_ ?_ 1 one_ne_zero
    (fun c : Fin 0 => c.elim0) (fun c => c.elim0)
  · rw [List.ofFn_get, List.ofFn_zero, List.append_nil, pow_zero] at key
    refine ⟨key.1, fun i => ?_, key.2.1, key.2.2⟩
    have hle' : Submodule.span ℚ {x | x ∈ Lc} ≤ (Ideal.ofList Lc).restrictScalars ℚ :=
      Submodule.span_le.2 fun x hx => Ideal.subset_span hx
    exact hle' (hspan i)
  · intro p
    obtain ⟨a, ha, hpa⟩ := List.mem_map.1 (List.get_mem Lc p)
    rw [← hpa]
    split_ifs
    · exact Submodule.add_mem _ (hX _) (hX _)
    · exact Submodule.sub_mem _ (hX _) (hX _)
  · intro i
    rw [Set.range_list_get]
    exact Submodule.span_mono Set.subset_union_left (hspan i)

end ClosedGraph

namespace complex

variable {ι : Type}

/-- For `n = 1` the right-nested tensor product of factorizations of circles without marks has
zero differential and only one generator, of degree `0`. -/
theorem exists_gen_nestedTensor_circle_one :
    ∀ (l : ℕ) (T : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι 1 w)),
      T = List.replicate l (⟨0, loopFactor ι 1⟩ :
        Σ w : MvPolynomial ι ℚ, GradedFactorization ι 1 w) →
      (∀ z, (nestedTensor T).2.d z = 0) ∧
        ∃ g₀ : (nestedTensor T).2.Gen, (∀ g, g = g₀) ∧ (nestedTensor T).2.deg g₀ = 0 := by
  intro l
  induction l with
  | zero =>
    intro T hT
    rw [List.replicate_zero] at hT
    subst hT
    exact ⟨fun z => rfl, (), fun g => rfl, rfl⟩
  | succ l ih =>
    intro T hT
    rw [List.replicate_succ] at hT
    obtain ⟨hd', g₀', hg₀', hdeg'⟩ := ih _ rfl
    have hlen : (List.replicate l (⟨0, loopFactor ι 1⟩ :
        Σ w : MvPolynomial ι ℚ, GradedFactorization ι 1 w)).length = l := List.length_replicate
    generalize List.replicate l (⟨0, loopFactor ι 1⟩ :
        Σ w : MvPolynomial ι ℚ, GradedFactorization ι 1 w) = T'
      at hT hd' g₀' hg₀' hdeg' hlen
    subst hT
    rcases T' with _ | ⟨q, T''⟩
    · refine ⟨fun z => rfl, (0 : Fin 1), fun g => Subsingleton.elim (α := Fin 1) _ _, ?_⟩
      show (2 * ((0 : Fin 1) : ℤ) + 1 - ((1 : ℕ) : ℤ)) = 0
      norm_num
    · rw [nestedTensor_cons_of_ne_nil _ _ (List.cons_ne_nil q T'')]
      refine ⟨fun z => ?_, (((0 : Fin 1), g₀') : Fin 1 × (nestedTensor (q :: T'')).2.Gen),
        fun g => Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (hg₀' g.2), ?_⟩
      · exact tensor_d_eq_zero _ _ (fun _ => rfl) hd' z
      · show (2 * ((0 : Fin 1) : ℤ) + 1 - ((1 : ℕ) : ℤ)) +
          (nestedTensor (q :: T'')).2.deg g₀' = 0
        rw [hdeg']
        norm_num

variable {a b : ℕ}

/-- The factorization at a vertex `t` of the cube of resolutions of a marked oriented diagram
without arcs, for `n = 1`: for any flags there is a generator `G`, whose degree is the sum of the
degrees of the basis elements that the flags select at the crossings, such that the cohomology
is cyclic for the ideal of the chosen elements of the pairs of the vertex and `G`, as soon as
the potential vanishes and the chosen elements form a regular sequence in some order. -/
theorem exists_isCyclicCohomology_vertex_one (D : TangleB.PD a b) (o : D.Orientation)
    (m : Marking D) (hm : m.arcs o = []) (t f₁ f₂ : Fin D.numCrossings → Bool)
    (P : Σ w : MvPolynomial (m.Mark o) ℚ, GradedFactorization (m.Mark o) 1 w)
    (hP : P = nestedTensor (vertexList (tailFactors 1 D o m) (crossingCube 1 D o m) t)) :
    ∃ G : P.2.Gen,
      P.2.deg G = ∑ c : Fin D.numCrossings, crossingGenDeg 1 (isPositive D o c) (t c)
        (twoStepSel (f₁ c) (f₂ c)) ∧
      (P.1 = 0 →
        (∃ l', (vertexPairs 1 D o m t f₁ f₂).Perm l' ∧
          IsWeaklyRegular (MvPolynomial (m.Mark o) ℚ) (l'.map Kos.chosen)) →
        P.2.IsCyclicCohomology
          (Ideal.ofList ((vertexPairs 1 D o m t f₁ f₂).map Kos.chosen)) G) := by
  subst hP
  have hlist : vertexList (tailFactors 1 D o m) (crossingCube 1 D o m) t
      = List.ofFn (fun c : Fin D.numCrossings =>
          (⟨(crossingCube 1 D o m c).1.1, (crossingCube 1 D o m c).2.obj (t c)⟩ :
            Σ w : MvPolynomial (m.Mark o) ℚ, GradedFactorization (m.Mark o) 1 w))
        ++ List.replicate m.marklessLoops.length (⟨0, loopFactor (m.Mark o) 1⟩ :
            Σ w : MvPolynomial (m.Mark o) ℚ, GradedFactorization (m.Mark o) 1 w) := by
    rw [vertexList, tailFactors, hm, List.map_nil, List.nil_append, List.map_const']
  obtain ⟨hd₀, g₀, hg₀, hdeg₀⟩ := exists_gen_nestedTensor_circle_one (ι := m.Mark o)
    m.marklessLoops.length _ rfl
  obtain ⟨emb, hF, -, hdeg⟩ := exists_isKoszulOver_nestedTensor _ hd₀ D.numCrossings
    (fun c : Fin D.numCrossings =>
      (⟨(crossingCube 1 D o m c).1.1, (crossingCube 1 D o m c).2.obj (t c)⟩ :
        Σ w : MvPolynomial (m.Mark o) ℚ, GradedFactorization (m.Mark o) 1 w))
    _ _ _ _
    (fun c => crossingGen 1 (crossingMarks D o m c).1 (crossingMarks D o m c).2.1
      (crossingMarks D o m c).2.2.1 (crossingMarks D o m c).2.2.2 (isPositive D o c) (t c))
    (fun c => isTwoStep_crossingSplitting_obj 1 _ _ _ _ (isPositive D o c) (t c))
    f₁ f₂ (vertexList (tailFactors 1 D o m) (crossingCube 1 D o m) t) hlist
  refine ⟨emb g₀, ?_, fun hw hreg => hF.isCyclicCohomology hw g₀ hg₀ hreg⟩
  rw [hdeg, hdeg₀, add_zero]
  exact Finset.sum_congr rfl fun c _ => deg_crossingGen 1 _ _ _ _ _ _ _

end complex

open complex

/-- For `n = 1` the degree of a standard basis element of the factorization of the oriented
resolution of a crossing, as a term of the complex of the crossing, is `0`. -/
theorem crossingGenDeg_one_of_ne {p b : Bool} (h : (p == b) = false) (s : Fin 2 ⊕ Fin 2) :
    crossingGenDeg 1 p b s = 0 := by
  cases p <;> cases b <;> simp at h <;> rcases s with i | i <;> fin_cases i <;>
    simp [crossingGenDeg]

variable (D : Diagram.PD) (o : D.Orientation)

/-- For `n = 1` the factorization at a vertex of the cube of resolutions of a link diagram at
which some crossing has the resolution with a wide edge, regarded over the rational numbers, has
no cohomology: the polynomial `u₂` of the wide edge is a non-zero constant. -/
theorem subsingleton_cohomology_vertex_one
    (S : Splitting (Piece.tensorList (pieces 1 (TangleB.PD.ofLinkCode D) (linkOrientation D o)
        (Marking.minimal (TangleB.PD.ofLinkCode D)))).2
      (Fin (TangleB.PD.ofLinkCode D).numCrossings → Bool))
    (hobj : ∀ t, (⟨_, S.obj t⟩ : Σ w : MvPolynomial ((Marking.minimal
        (TangleB.PD.ofLinkCode D)).Mark (linkOrientation D o)) ℚ, GradedFactorization _ 1 w)
      = nestedTensor (vertexList (tailFactors 1 (TangleB.PD.ofLinkCode D) (linkOrientation D o)
          (Marking.minimal (TangleB.PD.ofLinkCode D)))
        (crossingCube 1 (TangleB.PD.ofLinkCode D) (linkOrientation D o)
          (Marking.minimal (TangleB.PD.ofLinkCode D))) t))
    (t : Fin (TangleB.PD.ofLinkCode D).numCrossings → Bool)
    (c₀ : Fin (TangleB.PD.ofLinkCode D).numCrossings)
    (hc₀ : (isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c₀ == t c₀) = true)
    (ε : ZMod 2) (j : ℤ) :
    Subsingleton ((((S.obj t).ofEq (complex.tensorList_pieces_fst 1 (TangleB.PD.ofLinkCode D)
          (linkOrientation D o) (Marking.minimal (TangleB.PD.ofLinkCode D)) (fun _ => false)
          (fun p => p.elim (fun i => i.elim0) fun i => i.elim0))).restrict
        ((Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark (linkOrientation D o))
        ((Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark_injective
          (linkOrientation D o))).cohomology ε j) := by
  classical
  obtain ⟨G, -, hcyc⟩ := exists_isCyclicCohomology_vertex_one (TangleB.PD.ofLinkCode D)
    (linkOrientation D o) (Marking.minimal (TangleB.PD.ofLinkCode D))
    (Marking.arcs_minimal (TangleB.PD.ofLinkCode D) (linkOrientation D o)) t (fun _ => false)
    (fun _ => true) ⟨_, S.obj t⟩ (hobj t)
  set l := vertexPairs 1 (TangleB.PD.ofLinkCode D) (linkOrientation D o)
    (Marking.minimal (TangleB.PD.ofLinkCode D)) t (fun _ => false) (fun _ => true) with hl
  obtain ⟨p₀, hmem, hp₀⟩ : ∃ p₀ ∈ l, Kos.chosen p₀ = -2 := by
    refine ⟨_, List.mem_flatten.2 ⟨_, (List.mem_ofFn' _ _).2 ⟨c₀, rfl⟩,
      List.mem_cons_of_mem _ List.mem_cons_self⟩, ?_⟩
    simp only [Kos.chosen, cond_true, hc₀, crossingPair₂]
    exact wideEdgeU₂_one _ _ _ _
  have hunit : IsUnit (Kos.chosen p₀) := by
    rw [hp₀]
    have : (-2 : MvPolynomial ((Marking.minimal (TangleB.PD.ofLinkCode D)).Mark
        (linkOrientation D o)) ℚ) = C (-2 : ℚ) := by
      rw [map_neg, map_ofNat]
    rw [this]
    exact (IsUnit.mk0 (-2 : ℚ) (by norm_num)).map C
  have hreg : ∃ l', l.Perm l' ∧ IsWeaklyRegular (MvPolynomial ((Marking.minimal
      (TangleB.PD.ofLinkCode D)).Mark (linkOrientation D o)) ℚ) (l'.map Kos.chosen) :=
    ⟨p₀ :: l.erase p₀, List.perm_cons_erase hmem, by
      rw [List.map_cons]
      exact isWeaklyRegular_cons_of_isUnit _ hunit _⟩
  have hI : Ideal.ofList (l.map Kos.chosen) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (List.mem_map_of_mem hmem)) hunit
  have hcyc' := (hcyc (tensorList_pieces_fst_eq_zero D o 1) hreg).ofEq
    (complex.tensorList_pieces_fst 1 (TangleB.PD.ofLinkCode D)
      (linkOrientation D o) (Marking.minimal (TangleB.PD.ofLinkCode D)) (fun _ => false)
      (fun p => p.elim (fun i => i.elim0) fun i => i.elim0))
  by_cases hε : (S.obj t).parity G = ε
  · subst hε
    have hsub : Subsingleton (MvPolynomial ((Marking.minimal (TangleB.PD.ofLinkCode D)).Mark
        (linkOrientation D o)) ℚ ⧸ Ideal.ofList (l.map Kos.chosen)) := by
      rw [hI]
      exact Ideal.Quotient.subsingleton_iff.2 rfl
    exact (hcyc'.cyclicCoefficient_injective j).subsingleton
  · exact hcyc'.subsingleton_cohomology hε j

/-- For `n = 1` the factorization at the vertex of the cube of resolutions of a link diagram at
which every crossing has the oriented resolution, regarded over the rational numbers: its
cohomology is of dimension `1` in one parity and the degree `0`, and vanishes otherwise. -/
theorem exists_finrank_cohomology_vertex_one
    (S : Splitting (Piece.tensorList (pieces 1 (TangleB.PD.ofLinkCode D) (linkOrientation D o)
        (Marking.minimal (TangleB.PD.ofLinkCode D)))).2
      (Fin (TangleB.PD.ofLinkCode D).numCrossings → Bool))
    (hobj : ∀ t, (⟨_, S.obj t⟩ : Σ w : MvPolynomial ((Marking.minimal
        (TangleB.PD.ofLinkCode D)).Mark (linkOrientation D o)) ℚ, GradedFactorization _ 1 w)
      = nestedTensor (vertexList (tailFactors 1 (TangleB.PD.ofLinkCode D) (linkOrientation D o)
          (Marking.minimal (TangleB.PD.ofLinkCode D)))
        (crossingCube 1 (TangleB.PD.ofLinkCode D) (linkOrientation D o)
          (Marking.minimal (TangleB.PD.ofLinkCode D))) t))
    (t : Fin (TangleB.PD.ofLinkCode D).numCrossings → Bool)
    (ht : ∀ c, (isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c == t c) = false) :
    ∃ ε₀ : ZMod 2, ∀ (ε : ZMod 2) (j : ℤ),
      Module.finrank ℚ ((((S.obj t).ofEq (complex.tensorList_pieces_fst 1
          (TangleB.PD.ofLinkCode D) (linkOrientation D o)
          (Marking.minimal (TangleB.PD.ofLinkCode D)) (fun _ => false)
          (fun p => p.elim (fun i => i.elim0) fun i => i.elim0))).restrict
        ((Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark (linkOrientation D o))
        ((Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark_injective
          (linkOrientation D o))).cohomology ε j) = if ε = ε₀ ∧ j = 0 then 1 else 0 := by
  classical
  have hw : (vertexClosedGraph D o t).wide = [] := by
    show vertexWide (vertexMarks D o) (fun c =>
      isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c == t c) = []
    unfold vertexWide
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro c _
    rw [ht c]
    exact Bool.false_ne_true
  obtain ⟨hreg0, hXmem, hfin, hrank⟩ :=
    (vertexClosedGraph D o t).isWeaklyRegular_koszulPairs_one hw (fun _ => false) (fun _ => true)
  set f₁ : Fin (TangleB.PD.ofLinkCode D).numCrossings → Bool := fun c =>
    bif isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c == t c then false
    else (vertexClosedGraph D o t).isClosing (Sum.inr (vertexMarks D o c 0, vertexMarks D o c 3))
    with hf₁
  set f₂ : Fin (TangleB.PD.ofLinkCode D).numCrossings → Bool := fun c =>
    bif isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c == t c then true
    else (vertexClosedGraph D o t).isClosing (Sum.inr (vertexMarks D o c 1, vertexMarks D o c 2))
    with hf₂
  have hperm : (vertexPairs 1 (TangleB.PD.ofLinkCode D) (linkOrientation D o)
      (Marking.minimal _) t f₁ f₂).Perm
      (koszulPairs 1 (vertexClosedGraph D o t).wide (vertexClosedGraph D o t).arcs
        (fun _ => false) (fun _ => true)
        fun a => (vertexClosedGraph D o t).isClosing (Sum.inr a)) := by
    unfold vertexPairs
    rw [List.ofFn_eq_map, ← List.flatMap_def]
    exact perm_flatMap_crossingPair_koszulPairs 1 (vertexMarks D o)
      (fun c => isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c == t c)
      (fun _ => false) (fun _ => true)
      fun a => (vertexClosedGraph D o t).isClosing (Sum.inr a)
  have hIeq : Ideal.ofList ((vertexPairs 1 (TangleB.PD.ofLinkCode D) (linkOrientation D o)
      (Marking.minimal _) t f₁ f₂).map Kos.chosen)
      = Ideal.ofList ((koszulPairs 1 (vertexClosedGraph D o t).wide
        (vertexClosedGraph D o t).arcs (fun _ => false) (fun _ => true)
        fun a => (vertexClosedGraph D o t).isClosing (Sum.inr a)).map Kos.chosen) :=
    congrArg Ideal.span (Set.ext fun _ => (hperm.map _).mem_iff)
  rw [← hIeq] at hXmem hfin hrank
  obtain ⟨G, hdegG, hcyc⟩ := exists_isCyclicCohomology_vertex_one (TangleB.PD.ofLinkCode D)
    (linkOrientation D o) (Marking.minimal (TangleB.PD.ofLinkCode D))
    (Marking.arcs_minimal (TangleB.PD.ofLinkCode D) (linkOrientation D o)) t f₁ f₂
    ⟨_, S.obj t⟩ (hobj t)
  have hdeg0 : (S.obj t).deg G = 0 :=
    hdegG.trans (Finset.sum_eq_zero fun c _ => crossingGenDeg_one_of_ne (ht c) _)
  have hcyc' := (hcyc (tensorList_pieces_fst_eq_zero D o 1) ⟨_, hperm, hreg0⟩).ofEq
    (complex.tensorList_pieces_fst 1 (TangleB.PD.ofLinkCode D)
      (linkOrientation D o) (Marking.minimal (TangleB.PD.ofLinkCode D)) (fun _ => false)
      (fun p => p.elim (fun i => i.elim0) fun i => i.elim0))
  have h1 : (1 : MvPolynomial ((Marking.minimal (TangleB.PD.ofLinkCode D)).Mark
      (linkOrientation D o)) ℚ) ∉ Ideal.ofList ((vertexPairs 1 (TangleB.PD.ofLinkCode D)
        (linkOrientation D o) (Marking.minimal _) t f₁ f₂).map Kos.chosen) := by
    intro h
    have hsub : Subsingleton (MvPolynomial ((Marking.minimal (TangleB.PD.ofLinkCode D)).Mark
        (linkOrientation D o)) ℚ ⧸ Ideal.ofList ((vertexPairs 1 (TangleB.PD.ofLinkCode D)
        (linkOrientation D o) (Marking.minimal _) t f₁ f₂).map Kos.chosen)) :=
      Ideal.Quotient.subsingleton_iff.2 ((Ideal.eq_top_iff_one _).2 h)
    rw [Module.finrank_zero_of_subsingleton] at hrank
    exact zero_ne_one hrank
  refine ⟨((S.obj t).ofEq (complex.tensorList_pieces_fst 1 (TangleB.PD.ofLinkCode D)
      (linkOrientation D o) (Marking.minimal (TangleB.PD.ofLinkCode D)) (fun _ => false)
      (fun p => p.elim (fun i => i.elim0) fun i => i.elim0))).parity G, fun ε j => ?_⟩
  by_cases hε : ((S.obj t).ofEq (complex.tensorList_pieces_fst 1 (TangleB.PD.ofLinkCode D)
      (linkOrientation D o) (Marking.minimal (TangleB.PD.ofLinkCode D)) (fun _ => false)
      (fun p => p.elim (fun i => i.elim0) fun i => i.elim0))).parity G = ε
  · subst hε
    by_cases hj : j = 0
    · subst hj
      rw [if_pos ⟨rfl, rfl⟩]
      have hinj := hcyc'.cyclicCoefficient_injective
        (f := (Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark (linkOrientation D o))
        (hf := (Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark_injective
          (linkOrientation D o)) 0
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      rw [hrank] at hle
      have hfin' := Module.Finite.of_injective _ hinj
      obtain ⟨c, hc⟩ := hcyc'.exists_cyclicCoefficient_eq
        (f := (Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark (linkOrientation D o))
        (hf := (Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark_injective
          (linkOrientation D o))
        (T := {r | r ∈ (vertexPairs 1 (TangleB.PD.ofLinkCode D) (linkOrientation D o)
          (Marking.minimal _) t f₁ f₂).map Kos.chosen})
        (fun r hr => exists_hasDegree_of_mem_vertexPairs 1 _ _ _ _ _ _ r hr) rfl 0
        (p := 1) (HasDegree.one.congr (by
          show (0 : ℤ) = 0 - (S.obj t).deg G
          rw [hdeg0, sub_zero]))
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [map_zero] at hc
        exact h1 (Ideal.Quotient.eq_zero_iff_mem.1 hc.symm)
      exact le_antisymm hle
        (Nat.succ_le_of_lt ((Module.finrank_pos_iff_exists_ne_zero (R := ℚ)).2 ⟨c, hc0⟩))
    · have hsub : Subsingleton ((((S.obj t).ofEq (complex.tensorList_pieces_fst 1
          (TangleB.PD.ofLinkCode D) (linkOrientation D o)
          (Marking.minimal (TangleB.PD.ofLinkCode D)) (fun _ => false)
          (fun p => p.elim (fun i => i.elim0) fun i => i.elim0))).restrict
        ((Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark (linkOrientation D o))
        ((Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark_injective
          (linkOrientation D o))).cohomology (((S.obj t).ofEq (complex.tensorList_pieces_fst 1
            (TangleB.PD.ofLinkCode D) (linkOrientation D o)
            (Marking.minimal (TangleB.PD.ofLinkCode D)) (fun _ => false)
            (fun p => p.elim (fun i => i.elim0) fun i => i.elim0))).parity G) j) := by
        refine ⟨fun x y => hcyc'.cyclicCoefficient_injective j ?_⟩
        have key : ∀ c, hcyc'.cyclicCoefficient
            (f := (Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark
              (linkOrientation D o))
            (hf := (Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark_injective
              (linkOrientation D o)) j c = 0 := by
          intro c
          obtain ⟨p, hp, hpc⟩ := hcyc'.exists_hasDegree_cyclicCoefficient j c
          rw [hpc, Ideal.Quotient.eq_zero_iff_mem]
          refine HasDegree.mem_of_forall_X_mem hXmem hp ?_
          show j - (S.obj t).deg G ≠ 0
          rw [hdeg0, sub_zero]
          exact hj
        rw [key x, key y]
      rw [Module.finrank_zero_of_subsingleton, if_neg fun h => hj h.2]
  · have hsub := hcyc'.subsingleton_cohomology
      (f := (Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark (linkOrientation D o))
      (hf := (Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark_injective
        (linkOrientation D o)) hε j
    rw [Module.finrank_zero_of_subsingleton, if_neg fun h => hε h.1.symm]

end KhovanovRozansky
