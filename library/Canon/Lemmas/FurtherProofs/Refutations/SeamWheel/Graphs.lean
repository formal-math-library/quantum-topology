/-
The graphs of BF theory in dimension four with three vertices and three boundary fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexThree.Weights

/-!
# Graphs with three vertices and three boundary fields

In the state of non-abelian BF theory in dimension four the terms with three vertices on three
fields `[𝔸^i]` of one letter are given by the ways of joining the six places of an `A` at the
vertices to the three places of a `B` there and to the three boundary fields.

## Main definitions

* `FurtherProofs.threeFields`: the three boundary fields.
* `FurtherProofs.IsJoin`: the ways of joining the places.
* `FurtherProofs.joinFactors`: the factors of the integrand.

## Main result

* `FurtherProofs.exists_coeff_feynmanState_threeFields`: these terms of the state.
-/

open scoped Manifold ContDiff
open Module BVBFV
open QuantisationTheory.BVBFV.TwoVertexThree (signatureSign parameterSign_eq_signatureSign)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs

/-- Factors of even degree do not matter for the sign of sorting. -/
private theorem sortingSign_filter {α : Type*} [LinearOrder α] (l : List (ℤ × α)) :
    sortingSign (l.filter fun x => Odd x.1) = sortingSign l := by
  have hs (m : List (ℤ × α)) : Even ((m.filter fun x => Odd x.1).map Prod.fst).sum ↔
      Even (m.map Prod.fst).sum := by
    induction m with
    | nil => rfl
    | cons x m ih =>
      by_cases hx : Odd x.1
      · simp [hx, Int.even_add, ih]
      · simp [hx, Int.even_add, ih, Int.not_odd_iff_even.1 hx]
  rw [sortingSign, sortingSign, Int.negOnePow_eq_iff, Int.even_sub]
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hx : Odd x.1
    · simp only [List.filter_cons, hx, decide_true, if_true, sortingParity, Int.even_add,
        Int.even_mul, ih, List.filter_comm, hs]
    · simp [hx, sortingParity, Int.even_add, ih, Int.not_odd_iff_even.1 hx]

variable {ι 𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {Q : PolarisedManifold 3}

/-- Three boundary fields `[𝔸^i]` of one letter, forms of the degrees `q`. -/
def threeFields (G : GaugeData 3 Q.M Q.N) (i : Fin 3 → ι) (q : Fin 3 → ℕ)
    (α : ∀ a, sideForms 3 Q.N G.aPart (q a)) : List (G.variables ι).Point :=
  List.ofFn fun a => ⟨Sum.inr (true, ⟨[i a], List.cons_ne_nil _ _⟩, q a), α a⟩

/-- The letter at a place of an `A`: the two of a vertex are numbered from `0`. -/
def startLetter (τ : Fin 3 → ι × ι × ι) (s : Fin 3 × Fin 2) : ι :=
  ![(τ s.1).2.1, (τ s.1).2.2] s.2

/-- The letter at the place of the `B` at a vertex or at a boundary field. -/
def endLetter (τ : Fin 3 → ι × ι × ι) (i : Fin 3 → ι) : Fin 3 ⊕ Fin 3 → ι :=
  Sum.elim (fun v => (τ v).1) i

/-- The places of the `A` may be joined to those of the `B` by `T`. -/
def IsJoin (τ : Fin 3 → ι × ι × ι) (i : Fin 3 → ι) (T : Fin 3 × Fin 2 ≃ Fin 3 ⊕ Fin 3) : Prop :=
  ∀ s, T s ≠ Sum.inl s.1 ∧ startLetter τ s = endLetter τ i (T s)

variable {G : GaugeData 3 Q.M Q.N} {i : Fin 3 → ι} {q : Fin 3 → ℕ}

/-- The factors of the integrand: the boundary fields and a propagator for each `A`. -/
def joinFactors (α : ∀ a, sideForms 3 Q.N G.aPart (q a)) (T : Fin 3 × Fin 2 ≃ Fin 3 ⊕ Fin 3) :
    List (PointFactor 3 3 3 Q.M Q.N) :=
  (List.finRange 3).map (fun a => PointFactor.boundary a (q a) (α a).1) ++
    [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)].map fun s =>
      PointFactor.edge (Sum.inl s.1) (T s)

variable {α : ∀ a, sideForms 3 Q.N G.aPart (q a)} {τ : Fin 3 → ι × ι × ι}

private theorem blockAt_threeFields (a : Fin 3) :
    blockAt G (threeFields G i q α) a = (true, [i a]) := by
  fin_cases a <;> rfl

variable [Fintype ι] {b : Basis ι ℝ 𝔤}

/-- The places: those of the `A`, and those of the `B`. -/
private abbrev Place : Type :=
  (Fin 3 × Fin 2) ⊕ (Fin 3 ⊕ Fin 3)

variable (G i q α τ b) in
/-- The field insertions of the graphs. -/
private abbrev Insertion : Type :=
  HalfEdge (Interaction.bf 3 Q.M b) G τ (threeFields G i q α)

/-- The insertions are at the places. -/
private def placeEquiv : Place ≃ Insertion G i q α τ b where
  toFun := Sum.elim (fun s => Sum.inl ⟨s.1, s.2.succ⟩) (Sum.elim (fun v => Sum.inl ⟨v, (0 : Fin 3)⟩)
    fun a => Sum.inr ⟨a, ⟨0, by rw [blockAt_threeFields]; exact one_pos⟩⟩)
  invFun := Sum.elim (fun h => ![Sum.inr (Sum.inl h.1), Sum.inl (h.1, 0), Sum.inl (h.1, 1)] h.2)
    fun h => Sum.inr (Sum.inr h.1)
  left_inv := by
    rintro (⟨v, p⟩ | v | a)
    · fin_cases p <;> rfl
    · rfl
    · rfl
  right_inv := by
    rintro (⟨v, p⟩ | ⟨a, p⟩)
    · revert p
      show ∀ p : Fin 3, _
      intro p
      fin_cases p <;> rfl
    · have h : (p : ℕ) < 1 := p.2.trans_eq
        (congrArg (fun c : Bool × List ι => c.2.length) (blockAt_threeFields a))
      exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.lt_one_iff.1 h).symm)))

private theorem field_placeEquiv (z : Place) : (placeEquiv z : Insertion G i q α τ b).field =
    Sum.map (startLetter τ) (endLetter τ i) z := by
  rcases z with ⟨v, p⟩ | v | a
  · fin_cases p <;> rfl
  · rfl
  · fin_cases a <;> rfl

private theorem canJoin_placeEquiv {z z' : Place} :
    (placeEquiv z : Insertion G i q α τ b).CanJoin (placeEquiv z') ↔
      ∃ s x, (z = Sum.inl s ∧ z' = Sum.inr x ∨ z = Sum.inr x ∧ z' = Sum.inl s) ∧
        x ≠ Sum.inl s.1 ∧ startLetter τ s = endLetter τ i x := by
  unfold HalfEdge.CanJoin
  rw [field_placeEquiv, field_placeEquiv]
  rcases z with s | x <;> rcases z' with s' | x'
  · simp
  · rcases x' with v | a <;> simp [placeEquiv, eq_comm, and_comm]
  · rcases x with v | a <;> simp [placeEquiv, eq_comm, and_comm]
  · simp

/-! ### The graphs -/

/-- The graph in which the places are joined by `T`. -/
private def graphOf (T : Fin 3 × Fin 2 ≃ Fin 3 ⊕ Fin 3) (h : Insertion G i q α τ b) :
    Insertion G i q α τ b ⊕ Fin (threeFields G i q α).length :=
  Sum.inl (placeEquiv (Sum.elim (Sum.inr ∘ T) (Sum.inl ∘ T.symm) (placeEquiv.symm h)))

variable (T : Fin 3 × Fin 2 ≃ Fin 3 ⊕ Fin 3)

private theorem graphOf_placeEquiv (z : Place) :
    graphOf T (placeEquiv z : Insertion G i q α τ b) =
      Sum.inl (placeEquiv (Sum.elim (Sum.inr ∘ T) (Sum.inl ∘ T.symm) z)) := by
  rw [graphOf, Equiv.symm_apply_apply]

private theorem graphOf_injective :
    Function.Injective (graphOf (b := b) (G := G) (i := i) (α := α) (τ := τ)) := by
  refine fun T T' h => Equiv.ext fun s => ?_
  have h := congrFun h (placeEquiv (Sum.inl s))
  rw [graphOf_placeEquiv, graphOf_placeEquiv] at h
  exact Sum.inr_injective (placeEquiv.injective (Sum.inl_injective h))

/-- **The graphs** are given by the ways of joining the places. -/
private theorem isGraph_iff
    {P : Insertion G i q α τ b → Insertion G i q α τ b ⊕ Fin (threeFields G i q α).length} :
    IsGraph (Interaction.bf 3 Q.M b) G τ (threeFields G i q α) P ↔
      ∃ T, IsJoin τ i T ∧ graphOf T = P := by
  constructor
  · intro h
    have hf (z : Place) : ∃ z', P (placeEquiv z) = Sum.inl (placeEquiv z') := by
      rcases e : P (placeEquiv z) with h' | a
      · exact ⟨placeEquiv.symm h', by simp⟩
      · obtain ⟨j, r, ⟨-, h⟩ | ⟨-, h⟩⟩ := h.2.1 _ _ e
        all_goals
          clear e
          revert a
          show ∀ a : Fin 3, _
          intro a
          fin_cases a <;> exact fun h => absurd h Sum.inr_ne_inl
    choose f hf using hf
    have hff z : f (f z) = z := placeEquiv.injective (Sum.inl_injective
      ((hf (f z)).symm.trans (h.1 _ _ (hf z)).1))
    have hj z := canJoin_placeEquiv.1 (h.1 _ _ (hf z)).2
    have h1 (s : Fin 3 × Fin 2) : ∃ x, f (Sum.inl s) = Sum.inr x ∧ x ≠ Sum.inl s.1 ∧
        startLetter τ s = endLetter τ i x := by
      obtain ⟨s', x, ⟨h', h⟩ | ⟨h', -⟩, hx⟩ := hj (Sum.inl s)
      · exact ⟨x, h, Sum.inl_injective h' ▸ hx⟩
      · exact absurd h' Sum.inl_ne_inr
    have h2 (x : Fin 3 ⊕ Fin 3) : ∃ s, f (Sum.inr x) = Sum.inl s := by
      obtain ⟨s, x', ⟨h, -⟩ | ⟨-, h⟩, -⟩ := hj (Sum.inr x)
      · exact absurd h Sum.inr_ne_inl
      · exact ⟨s, h⟩
    choose T hT hT' using h1
    choose S hS using h2
    refine ⟨⟨T, S, fun s => ?_, fun x => ?_⟩, hT', funext fun h => ?_⟩
    · exact Sum.inl_injective ((hS _).symm.trans ((congrArg f (hT s)).symm.trans (hff _)))
    · exact Sum.inr_injective ((hT _).symm.trans ((congrArg f (hS x)).symm.trans (hff _)))
    · obtain ⟨s | x, rfl⟩ := placeEquiv.surjective h <;> rw [graphOf_placeEquiv, hf]
      · exact congrArg (fun z => Sum.inl (placeEquiv z)) (hT s).symm
      · exact congrArg (fun z => Sum.inl (placeEquiv z)) (hS x).symm
  · rintro ⟨T, hT, rfl⟩
    refine ⟨fun h h' e => ?_, fun h a e => absurd e Sum.inl_ne_inr, ?_⟩
    · obtain ⟨z, rfl⟩ := placeEquiv.surjective h
      rw [graphOf_placeEquiv, Sum.inl.injEq] at e
      subst e
      rw [graphOf_placeEquiv, canJoin_placeEquiv]
      rcases z with s | x
      · exact ⟨by simp, s, T s, Or.inl ⟨rfl, rfl⟩, hT s⟩
      · exact ⟨by simp, T.symm x, x, Or.inr ⟨rfl, rfl⟩, by simpa using hT (T.symm x)⟩
    · show ∀ a : Fin 3, _
      intro a
      fin_cases a <;> exact fun h => absurd h (Option.some_ne_none _)

private theorem edgeCount_graphOf :
    edgeCount (Interaction.bf 3 Q.M b) G τ (threeFields G i q α) (graphOf T) = 6 := by
  have h : Fintype.card (Insertion G i q α τ b) = 12 := Fintype.card_congr placeEquiv.symm
  simp [edgeCount, graphOf, h]

/-! ### The integrand -/

variable (x : Fin 3 → Q.M) (y : Fin 3 → Q.N)

private theorem filterMap_factor :
    (insertionList (Interaction.bf 3 Q.M b) G τ (threeFields G i q α)).filterMap
        (HalfEdge.factor (graphOf T) x y) =
      [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)].map fun s =>
        (⟨_, (PointFactor.edge (Sum.inl s.1) (T s)).value G x y⟩, none) := by
  have h (z : Place) : HalfEdge.factor (graphOf T) x y (placeEquiv z : Insertion G i q α τ b) =
      Sum.elim (fun s => some (⟨_, (PointFactor.edge (Sum.inl s.1) (T s)).value G x y⟩, none))
        (fun _ => none) z := by
    unfold HalfEdge.factor
    rw [graphOf_placeEquiv, field_placeEquiv]
    rcases z with s | z
    · show some (HalfEdge.edgeForm x y (placeEquiv (Sum.inl s)) (placeEquiv (Sum.inr (T s))),
        none) = _
      simp only [Sum.elim_inl]
      rcases T s with v | a <;> rfl
    · rfl
  show (List.map placeEquiv [Sum.inr (Sum.inl 0), Sum.inl (0, 0), Sum.inl (0, 1),
    Sum.inr (Sum.inl 1), Sum.inl (1, 0), Sum.inl (1, 1), Sum.inr (Sum.inl 2), Sum.inl (2, 0),
    Sum.inl (2, 1), Sum.inr (Sum.inr 0), Sum.inr (Sum.inr 1), Sum.inr (Sum.inr 2)]).filterMap _ = _
  rw [List.filterMap_map]
  simp only [Function.comp_def, h]
  rfl

private theorem sortingSign_graphOf : sortingSign (actionOrder (Interaction.bf 3 Q.M b) G τ
    (threeFields G i q α) (HalfEdge.rank (graphOf T))) = 1 := by
  let r (z : Place) : ℕ := HalfEdge.rank (graphOf T) (placeEquiv z : Insertion G i q α τ b)
  have hr (s : Fin 3 × Fin 2) : r (Sum.inl s) = 8 + 6 * s.1 + 2 * s.2 := by
    rcases s with ⟨v, p⟩
    fin_cases v <;> fin_cases p <;> rfl
  have h : actionOrder (Interaction.bf 3 Q.M b) G τ (threeFields G i q α)
      (HalfEdge.rank (graphOf T)) = [((0 : ℤ), 0), (2, r (Sum.inr (Sum.inl 0))),
      (1, r (Sum.inl (0, 0))), (1, r (Sum.inl (0, 1))), (0, 1), (2, r (Sum.inr (Sum.inl 1))),
      (1, r (Sum.inl (1, 0))), (1, r (Sum.inl (1, 1))), (0, 2), (2, r (Sum.inr (Sum.inl 2))),
      (1, r (Sum.inl (2, 0))), (1, r (Sum.inl (2, 1))), (1, 3), (2, r (Sum.inr (Sum.inr 0))),
      (1, 4), (2, r (Sum.inr (Sum.inr 1))), (1, 5), (2, r (Sum.inr (Sum.inr 2)))] := rfl
  rw [h, ← sortingSign_filter]
  simp only [hr]
  rfl

/-- The sign of the parameters of the boundary fields. -/
private def fieldSign (q : Fin 3 → ℕ) : ℤˣ :=
  signatureSign (fun a => compositeDegree 3 true 1 - q a)
    ([(0, none), (0, none), (0, none), (q 0, some 0), (q 1, some 1), (q 2, some 2)] ++
      List.replicate 6 (3, none)) 21

private theorem parameterSign_graphOf : parameterSign (graphFactors (Interaction.bf 3 Q.M b) G τ
    (threeFields G i q α) (graphOf T) x y) 21 = fieldSign q := by
  refine (congrArg (fun L => parameterSign (vertexFactors (Interaction.bf 3 Q.M b) G τ
    (threeFields G i q α) x y ++ L) 21) (filterMap_factor T x y)).trans
      ((parameterSign_eq_signatureSign _ _).trans
        (congr (congrArg₂ signatureSign (funext fun a => ?_) rfl) rfl))
  revert a
  show ∀ a : Fin 3, _
  intro a
  fin_cases a <;> rfl

private theorem graphIntegrand_graphOf (w : Fin 21 → ConfigurationVector 3 3 3) :
    graphIntegrand (Interaction.bf 3 Q.M b) G τ (threeFields G i q α) (graphOf T) x y w =
      ((fieldSign q : ℤ) : ℂ) * 2⁻¹ ^ 3 *
        (∏ v, b.repr ⁅b (τ v).2.1, b (τ v).2.2⁆ (τ v).1 : ℝ) *
          (wedgeValue ((joinFactors α T).map fun s => (⟨s.degree, s.value G x y⟩ :
            HomForm (ConfigurationVector 3 3 3))) w : ℂ) := by
  let f (v : Fin 3) : ℝ := 2⁻¹ * b.repr ⁅b (τ v).2.1, b (τ v).2.2⁆ (τ v).1
  have h : wedgeValue ((graphFactors (Interaction.bf 3 Q.M b) G τ (threeFields G i q α) (graphOf T)
      x y).map Prod.fst) w = f 0 * (f 1 * (f 2 * wedgeValue ((joinFactors α T).map fun s =>
        (⟨s.degree, s.value G x y⟩ : HomForm (ConfigurationVector 3 3 3))) w)) :=
    (congrArg (fun L => wedgeValue ((vertexFactors (Interaction.bf 3 Q.M b) G τ
      (threeFields G i q α) x y ++ L).map Prod.fst) w) (filterMap_factor T x y)).trans
        ((wedgeValue_cons_scalar _ _ _).trans (congrArg (f 0 * ·)
          ((wedgeValue_cons_scalar _ _ _).trans
            (congrArg (f 1 * ·) (wedgeValue_cons_scalar _ _ _)))))
  refine (congrArg₂ (fun (s : ℤˣ) (r : ℝ) => ((s : ℤ) : ℂ) * (r : ℂ))
    (congrArg₂ (· * ·) (sortingSign_graphOf T) (parameterSign_graphOf T x y)) h).trans ?_
  simp only [f, Fin.prod_univ_three]
  push_cast
  ring

/-! ### The state -/

private theorem graphWeight_graphOf : graphWeight (Interaction.bf 3 Q.M b) G Q.orientation
    Q.boundaryOrientation τ (threeFields G i q α) (graphOf T) =
      hbarMonomial (Complex.I ^ 12 * (fieldSign q : ℤ) * 2⁻¹ ^ 3 *
        ((∏ v, b.repr ⁅b (τ v).2.1, b (τ v).2.2⁆ (τ v).1 : ℝ) *
          configurationIntegral Q.orientation Q.boundaryOrientation fun x y w =>
            (wedgeValue ((joinFactors α T).map fun s => (⟨s.degree, s.value G x y⟩ :
              HomForm (ConfigurationVector 3 3 3))) w : ℂ))) 0 := by
  have hb : ∏ a : Fin 3, blockConstant 3 (blockAt G (threeFields G i q α) a).1
      (blockAt G (threeFields G i q α) a).2.length = Complex.I ^ 3 := by
    simp [blockAt_threeFields, blockConstant]
  have hs : ∑ a : Fin 3, ((blockAt G (threeFields G i q α) a).2.length : ℤ) = 3 := by
    simp [blockAt_threeFields]
  have hi := (congrArg (configurationIntegral Q.orientation Q.boundaryOrientation)
    (funext fun x => funext fun y => funext fun w =>
      graphIntegrand_graphOf (b := b) (i := i) (α := α) (τ := τ) T x y w)).trans
        (configurationIntegral_mul_left _ _ _ _)
  have he := edgeCount_graphOf (b := b) (α := α) (i := i) (τ := τ) T
  refine congrArg₂ hbarMonomial ((congr (congrArg₂ (fun (c : ℂ) (e : ℕ) (z : ℂ) =>
    Complex.I ^ 3 * c * ((-1) ^ 4 * Complex.I) ^ e * z) hb he) hi).trans ?_)
      ((congrArg₂ (fun (e : ℕ) (s : ℤ) => (e : ℤ) - (3 : ℕ) - s) he hs).trans (by norm_num))
  ring

open Classical in
/-- **The state on three boundary fields of one letter**: the terms with three vertices. -/
theorem exists_coeff_feynmanState_threeFields (G : GaugeData 3 Q.M Q.N) (b : Basis ι ℝ 𝔤)
    (i : Fin 3 → ι) (q : Fin 3 → ℕ) : ∃ C : ℂ, C ≠ 0 ∧ ∀ α : ∀ a, sideForms 3 Q.N G.aPart (q a),
      PowerSeries.coeff 3 (feynmanState (Interaction.bf 3 Q.M b) G Q.orientation
        Q.boundaryOrientation (threeFields G i q α)) =
      hbarMonomial (C * ∑ τ : Fin 3 → ι × ι × ι, ∑ T with IsJoin τ i T,
        ((∏ v, b.repr ⁅b (τ v).2.1, b (τ v).2.2⁆ (τ v).1 : ℝ) : ℂ) *
          configurationIntegral Q.orientation Q.boundaryOrientation fun x y w =>
            (wedgeValue ((joinFactors α T).map fun s => (⟨s.degree, s.value G x y⟩ :
              HomForm (ConfigurationVector 3 3 3))) w : ℂ)) 0 := by
  refine ⟨6⁻¹ * (Complex.I ^ 12 * (fieldSign q : ℤ) * 2⁻¹ ^ 3), by simp, fun α => ?_⟩
  have h (τ : Fin 3 → ι × ι × ι) : Finset.univ.filter (IsGraph (Interaction.bf 3 Q.M b) G τ
      (threeFields G i q α)) = (Finset.univ.filter (IsJoin τ i)).image graphOf := by
    ext P
    simp [isGraph_iff]
  rw [coeff_feynmanState]
  refine (congrArg _ (Finset.sum_congr rfl fun τ _ => (Finset.sum_congr (h τ) fun _ _ => rfl).trans
    ((Finset.sum_image graphOf_injective.injOn).trans
      (Finset.sum_congr rfl fun T _ => graphWeight_graphOf T)))).trans ?_
  have hC (c : ℂ) : hbarMonomial c 0 = LaurentPolynomial.C c := by simp [hbarMonomial]
  have h6 : ((Nat.factorial 3 : ℕ) : ℂ) = 6 := by norm_num [Nat.factorial]
  show _ • ∑ τ : Fin 3 → ι × ι × ι, ∑ T with IsJoin τ i T, hbarMonomial (_ * _) 0 = _
  simp only [hC, ← map_sum, ← Finset.mul_sum, LaurentPolynomial.smul_eq_C_mul, ← map_mul]
  refine congrArg _ ?_
  rw [h6, ← mul_assoc]

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
