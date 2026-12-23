import Canon.KhovanovRozansky.Trace
import Canon.Lemmas.KhovanovRozansky.InsideGenerators
import Canon.Lemmas.KhovanovRozansky.MorseUnique

/-!
# The maps of Morse moves as tensor products

Khovanov and Rozansky assign to a Morse move a map of the parts of two link diagrams inside a disc:
the unit `ι` to a creation of a circle, the trace `ε` to an annihilation, the map `η` to a saddle.
The map of the diagrams is the identity of the part outside tensored with it.

## Main definitions

* `Supplements.IsMorseInside`: the maps `ι`, `ε` and `η` of the parts inside.

## Main results

* `Supplements.isMorseMap_iff`: the maps of Morse moves are those of the form `1 ⊗ F`, where `F`
  is `ι`, `ε` or `η` up to sign.
-/

noncomputable section

open KhovanovRozansky LinkMarking FurtherTheorems.TangleCobordism MvPolynomial TensorProduct

namespace Supplements

variable {Z Z' : Σ P : Diagram.PD, P.Orientation} {n : ℕ}

section disc

open DividedDiagram

variable {L : DiscMatching Z Z'}
  (hL : ∀ r r', r' ∈ L.positions r → L.marking.kind r = L.marking'.kind r' ∧
    List.Forall₂ (fun x x' => x' ∈ L.marks x) (L.marking.ends r) (L.marking'.ends r'))

/-- Putting in the odd generator of an arc inside the first diagram in place of `1`. -/
abbrev sourceArc (n : ℕ) (j : Fin L.marking.linkArcs.length)
    (hj : L.positions (.inr (.inl j)) = none) :=
  (discSource L).arcInside (n := n) ⟨.inr (.inl j), hj⟩ rfl

/-- Putting in the odd generator of an arc inside the second diagram in place of `1`. -/
abbrev targetArc (n : ℕ) (j : Fin L.marking'.linkArcs.length)
    (hj : L.positions.symm (.inr (.inl j)) = none) :=
  (discTarget hL).arcInside (n := n) ⟨.inr (.inl j), hj⟩ rfl

/-- The map `F` of the parts inside is, up to sign, the one that Khovanov and Rozansky assign to a
Morse move: the unit `ι`, which takes `1` to the odd generator of the new circle; the trace `ε`,
which takes `p` times the odd generator of the circle to the trace of the class of `p` in
`ℚ[X] / (Xⁿ)`; or the map `η` of the factorizations of the two pairs of arcs. -/
def IsMorseInside (hn : 0 < n) (F : DiscMap hL n) : Knot.MoveKind → Prop
  | .birth => ∃ (j : _) (hj : _) (x : L.marking'.MarkVar) (c : ℚ),
      L.marks.symm x = none ∧ L.marking'.linkArcs.get j = (x, x) ∧ (c = 1 ∨ c = -1) ∧
      F ((discSource L).one hn) = c • targetArc hL n j hj ((discTarget hL).one hn)
  | .death => ∃ (j : _) (hj : _) (x : {x // L.marks x = none}) (ζ : ℚ),
      L.marking.linkArcs.get j = (x.1, x.1) ∧
      (ζ * ((n : ℚ) + 1) = 1 ∨ ζ * ((n : ℚ) + 1) = -1) ∧ ∀ p : Polynomial ℚ,
        let P : MvPolynomial _ (MvPolynomial (BoundaryMark L) ℚ) := Polynomial.aeval (X x) p
        F (P • (discSource L).one hn) = 0 ∧
        F (P • sourceArc n j hj ((discSource L).one hn)) =
          CohomologyRing.trace n ζ (AdjoinRoot.mk _ p) • (discTarget hL).one hn
  | .saddle => ∃ (r : MvPolynomial (Fin 4) ℚ) (hr : _) (j₁ j₂ : _) (h₁ : _) (h₂ : _)
      (j₁' j₂' : _) (h₁' : _) (h₂' : _) (x : Fin 4 → BoundaryMark L) (c : ℚ),
      (c = 1 ∨ c = -1) ∧ j₁ ≠ j₂ ∧ j₁' ≠ j₂' ∧
      L.marking.linkArcs.get j₁ = ((x 3).1.1.1, (x 0).1.1.1) ∧
      L.marking.linkArcs.get j₂ = ((x 1).1.1.1, (x 2).1.1.1) ∧
      L.marking'.linkArcs.get j₁' = ((x 1).1.1.2, (x 0).1.1.2) ∧
      L.marking'.linkArcs.get j₂' = ((x 3).1.1.2, (x 2).1.1.2) ∧
      ∀ v, F ((discSource L).twoArcs hn (sourceArc n j₁ h₁) (sourceArc n j₂ h₂) x v) =
        c • (discTarget hL).twoArcs hn (targetArc hL n j₁' h₁') (targetArc hL n j₂' h₂') x
          ((saddleMap n r hr).1 v)
  | .isotopy | .reidemeister => False

/-- If all components are marked, no factor is a circle without marks. -/
theorem kind_ne_circle {m : LinkMarking Z} (hm : ∀ l, 0 < m.loopMarks l) :
    ∀ r : m.Position, m.kind r ≠ .inr (.inr ())
  | .inl _ => by simp
  | .inr (.inl _) => by simp
  | .inr (.inr q) => Fin.elim0 (Fin.cast (congrArg List.length (marklessLoops_eq_nil hm)) q)

/-- If all components are marked, the basis element `1` is that of every factor. -/
theorem isBase_iff_eq {m : LinkMarking Z} (hm : ∀ l, 0 < m.loopMarks l) (hn : 0 < n)
    {γ : m.Index n} : m.IsBase n γ ↔ γ = fun r => oneGen hn (m.kind r) := by
  have h₀ : m.IsBase n fun r => oneGen hn (m.kind r) := ⟨fun _ => rfl, fun _ => rfl⟩
  exact ⟨fun h => (existsUnique_isBase n hm).unique h h₀, fun h => h ▸ h₀⟩

section values

variable {hL} {hn : 0 < n} {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}
  (hM : L.MatchesOutside)

include hM in
theorem kind_matched_ne (z : MatchedPair L.positions) : L.marking.kind z.1.1 ≠ .inr (.inr ()) :=
  kind_ne_circle hM.1 _

include hM in
theorem extend_source_one : (discSource L).extend hn (outsideOrder L) ((discSource L).one hn) =
    Finsupp.single (fun r => oneGen hn (L.marking.kind r)) 1 :=
  extend_one (kind_ne_circle hM.1)

include hM in
theorem extend_target_one : (discTarget hL).extend hn (outsideOrder L) ((discTarget hL).one hn) =
    Finsupp.single (fun r => oneGen hn (L.marking'.kind r)) 1 :=
  extend_one (kind_ne_circle hM.2.1)

include hM in
theorem extend_sourceArc (j : Fin L.marking.linkArcs.length)
    (hj : L.positions (.inr (.inl j)) = none) (v : (discSource L).InsideChain n) :
    (discSource L).extend hn (outsideOrder L) (sourceArc n j hj v) =
      L.marking.arcUp n j ((discSource L).extend hn (outsideOrder L) v) :=
  extend_arcInside _ (isOrder_outsideOrder L) (kind_matched_ne hM) rfl rfl v

include hM in
theorem extend_targetArc (j : Fin L.marking'.linkArcs.length)
    (hj : L.positions.symm (.inr (.inl j)) = none) (v : (discTarget hL).InsideChain n) :
    (discTarget hL).extend hn (outsideOrder L) (targetArc hL n j hj v) =
      L.marking'.arcUp n j ((discTarget hL).extend hn (outsideOrder L) v) :=
  extend_arcInside _ (isOrder_outsideOrder L) (kind_matched_ne hM) rfl rfl v

include hM in
/-- Without crossings inside, all factors inside are arcs. -/
theorem exists_arc_of_eq_none {a k : ℕ} (hI : L.HasInside 0 a k) {r : L.marking.Position}
    (hr : L.positions r = none) : ∃ j, r = .inr (.inl j) := by
  rcases r with c | j | q
  · exact absurd hr ((DiscMatching.not_inside_of_hasInside_zero hI).1 rfl c)
  · exact ⟨j, rfl⟩
  · exact absurd rfl (kind_ne_circle hM.1 (.inr (.inr q)))

/-- Of two arcs inside each is one of the two. -/
theorem eq_or_eq_of_hasInside_two {c k : ℕ} (hI : L.HasInside c 2 k)
    {j₁ j₂ j : Fin L.marking.linkArcs.length} (hne : j₁ ≠ j₂)
    (h₁ : L.positions (.inr (.inl j₁)) = none) (h₂ : L.positions (.inr (.inl j₂)) = none)
    (h : L.positions (.inr (.inl j)) = none) : j = j₁ ∨ j = j₂ := by
  by_contra! H
  exact H.2 (congrArg Subtype.val (((Nat.card_eq_two_iff' ⟨j₁, h₁⟩).1 hI.2.1).unique
    (y₁ := ⟨j, h⟩) (y₂ := ⟨j₂, h₂⟩) (fun e => H.1 (congrArg Subtype.val e))
    fun e => hne (congrArg Subtype.val e).symm))

include hM in
/-- The map of a circle creation. -/
theorem isUnitMap_iff (hn : 0 < n) (hI : L.HasInside 0 0 0) : L.IsUnitMap n f ↔
    ∃ F : DiscMap hM.2.2.1 n, IsMorseInside hM.2.2.1 hn F .birth ∧
      (discSource L).idTensor n (discTarget hM.2.2.1) (outsideOrder L) (1, 0) F = f := by
  have hk := kind_matched_ne hM
  have hlin := isOutsideLinear_iff (n := n) (f := f) (p := 1) (h := 0) (outsideEquiv L)
    fun r r' hr => (hM.2.2.1 r r' hr).1
  rw [Int.cast_zero] at hlin
  constructor
  · rintro ⟨hf, j, x, c, hj, hx, hjx, hc, hv⟩
    replace hv := hv _ _ ((isBase_iff_eq hM.1 hn).2 rfl) ((isBase_iff_eq hM.2.1 hn).2 rfl)
    rw [← extend_source_one hM, ← extend_target_one (hL := hM.2.2.1) hM,
      ← extend_targetArc hM j hj, ← map_smul] at hv
    obtain ⟨F, hF⟩ := (hlin.1 hf).exists_idTensor (hn := hn) (isOrder_outsideOrder L) fun i d => by
      obtain ⟨-, ha, hx⟩ := DiscMatching.not_inside_of_hasInside_zero hI
      have h₁ : IsEmpty {r // L.positions r = none} := ⟨fun r => by
        obtain ⟨j, hj⟩ := exists_arc_of_eq_none hM hI r.2
        exact ha rfl j (hj ▸ r.2)⟩
      have h₂ : IsEmpty {x // L.marks x = none} := ⟨fun x => hx rfl x.1 x.2⟩
      obtain rfl : i = fun _ => oneGen hn _ := funext fun q => h₁.elim q
      obtain rfl := Subsingleton.elim d 0
      exact ⟨_, hv.symm⟩
    exact ⟨F, ⟨j, hj, x, c, hx, hjx, hc, (apply_eq_iff hk hF).2 hv⟩, hF⟩
  · rintro ⟨F, ⟨j, hj, x, c, hx, hjx, hc, hF⟩, rfl⟩
    refine ⟨hlin.2 (isOutsideLinear_of_inside (isOrder_outsideOrder L) (idTensor_eq_iff.1 rfl)),
      j, x, c, hj, hx, hjx, hc, fun γ γ' hγ hγ' => ?_⟩
    rw [(isBase_iff_eq hM.1 hn).1 hγ, (isBase_iff_eq hM.2.1 hn).1 hγ', ← extend_source_one hM,
      ← extend_target_one (hL := hM.2.2.1) hM, idTensor_extend hk, hF, map_smul,
      extend_targetArc hM]

/-- The trace of the class of a polynomial. -/
theorem trace_mk_eq (hn : 0 < n) (ζ : ℚ) (p : Polynomial ℚ) :
    CohomologyRing.trace n ζ (AdjoinRoot.mk (Polynomial.X ^ n : Polynomial ℚ) p) =
      ζ * p.coeff (n - 1) := by
  change ζ * (AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow n) (AdjoinRoot.mk _ p)).coeff _ = _
  rw [AdjoinRoot.modByMonicHom_mk]
  congr 1
  conv_rhs => rw [← Polynomial.modByMonic_add_div p (Polynomial.X ^ n : Polynomial ℚ)]
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', if_neg (by omega), add_zero]

/-- A power of a mark inside. -/
theorem extend_X_pow_smul (x : {x // L.marks x = none}) (k : ℕ)
    (v : (discSource L).InsideChain n) :
    (discSource L).extend hn (outsideOrder L)
        ((X x ^ k : MvPolynomial _ (MvPolynomial (BoundaryMark L) ℚ)) • v) =
      (X x.1 ^ k : MvPolynomial L.marking.MarkVar ℚ) •
        (discSource L).extend hn (outsideOrder L) v := by
  have h : (discSource L).polynomialEquiv (1 ⊗ₜ (X x ^ k)) = X x.1 ^ k :=
    (map_pow ((discSource L).polynomialEquiv.toAlgHom.comp
      (Algebra.TensorProduct.includeRight.restrictScalars ℚ)) (X x) k).trans
      (congrArg (· ^ k) ((discSource L).polynomialEquiv_one_tmul_X x))
  rw [extend_smul, h]

include hM in
/-- The map of a circle annihilation. -/
theorem isTraceMap_iff (hn : 0 < n) (hI : L.HasInside 0 1 1) : L.IsTraceMap n f ↔
    ∃ F : DiscMap hM.2.2.1 n, IsMorseInside hM.2.2.1 hn F .death ∧
      (discSource L).idTensor n (discTarget hM.2.2.1) (outsideOrder L) (1, 0) F = f := by
  have hk := kind_matched_ne hM
  have hlin := isOutsideLinear_iff (n := n) (f := f) (p := 1) (h := 0) (outsideEquiv L)
    fun r r' hr => (hM.2.2.1 r r' hr).1
  rw [Int.cast_zero] at hlin
  have hs : ∀ (x : {x // L.marks x = none}) (k : ℕ),
      (Finsupp.single (fun r => oneGen hn (L.marking.kind r)) (X x.1 ^ k) : L.marking.Chain n) =
        (discSource L).extend hn (outsideOrder L)
          ((X x ^ k : MvPolynomial _ (MvPolynomial (BoundaryMark L) ℚ)) •
            (discSource L).one hn) := fun x k => by
    rw [extend_X_pow_smul, extend_source_one hM, Finsupp.smul_single, smul_eq_mul, mul_one]
  constructor
  · rintro ⟨hf, j, x, ζ, hj, hx, hjx, hζ, hv⟩
    replace hv := hv _ _ ((isBase_iff_eq hM.1 hn).2 rfl) ((isBase_iff_eq hM.2.1 hn).2 rfl)
    dsimp only at hv
    obtain ⟨y, rfl⟩ : ∃ y : {x // L.marks x = none}, y.1 = x := ⟨⟨x, hx⟩, rfl⟩
    have h₁ : ∀ k, f ((discSource L).extend hn (outsideOrder L)
        ((X y ^ k : MvPolynomial _ (MvPolynomial (BoundaryMark L) ℚ)) •
          (discSource L).one hn)) =
        (discTarget hM.2.2.1).extend hn (outsideOrder L) 0 := fun k => by
      rw [← hs, (hv k).1, map_zero]
    have h₂ : ∀ k, f ((discSource L).extend hn (outsideOrder L)
        ((X y ^ k : MvPolynomial _ (MvPolynomial (BoundaryMark L) ℚ)) •
          sourceArc n j hj ((discSource L).one hn))) =
        (discTarget hM.2.2.1).extend hn (outsideOrder L)
          ((ζ * (Polynomial.X ^ k : Polynomial ℚ).coeff (n - 1)) • (discTarget _).one hn) :=
      fun k => by
        rw [← map_smul, extend_sourceArc hM, ← hs, (hv k).2, Polynomial.coeff_X_pow, map_smul,
          extend_target_one hM]
        by_cases h : k + 1 = n
        · rw [if_pos h, if_pos (by omega), mul_one]
        · rw [if_neg h, if_neg (by omega), mul_zero, zero_smul]
    obtain ⟨hj', hx'⟩ := DiscMatching.eq_of_hasInside_one hI
    obtain ⟨F, hF⟩ := (hlin.1 hf).exists_idTensor (hn := hn) (isOrder_outsideOrder L) fun i d => by
      have hd : d = Finsupp.single y (d y) := Finsupp.ext fun z => by
        rw [Subtype.ext (hx' rfl z.1 y.1 z.2 y.2), Finsupp.single_eq_same]
      rw [hd, ← X_pow_eq_monomial]
      generalize d y = k
      let N := (LinearMap.range ((discTarget hM.2.2.1).extend hn (outsideOrder L))).comap
        (f ∘ₗ (discSource L).extend hn (outsideOrder L))
      let q : {r // L.positions r = none} := ⟨.inr (.inl j), hj⟩
      have hi : Function.update i q (oneGen hn _) = fun _ => oneGen hn _ := by
        refine (Function.update_eq_iff).2 ⟨rfl, fun r hr => absurd ?_ hr⟩
        obtain ⟨j', e⟩ := exists_arc_of_eq_none hM hI r.2
        exact Subtype.ext (e.trans (by rw [hj' rfl j' j (e ▸ r.2) hj]))
      have hone : ∀ P : MvPolynomial _ (MvPolynomial (BoundaryMark L) ℚ),
          Finsupp.single (fun _ => oneGen hn _) P = P • (discSource L).one hn := fun P => by
        rw [one, Finsupp.smul_single, smul_eq_mul, mul_one]
      change _ ∈ N
      rcases (discSource L).single_eq_or_eq_arcInside hn (q := q) rfl i (X y ^ k)
        with e | ⟨z, e⟩ <;> rw [e, hi, hone]
      · exact ⟨_, (h₁ k).symm⟩
      · rw [map_smul]
        exact N.smul_of_tower_mem _ ⟨_, (h₂ k).symm⟩
    refine ⟨F, ⟨j, hj, y, ζ, hjx, hζ, fun p => ?_⟩, hF⟩
    dsimp only
    rw [trace_mk_eq hn]
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, add_smul, add_smul, map_add, map_add, hp.1, hq.1, hp.2, hq.2, add_zero,
        Polynomial.coeff_add, mul_add, add_smul]
      exact ⟨rfl, rfl⟩
    | monomial k a =>
      have hw : ∀ w : (discSource L).InsideChain n,
          F ((algebraMap ℚ (MvPolynomial _ (MvPolynomial (BoundaryMark L) ℚ)) a * X y ^ k) • w) =
            a • F ((X y ^ k : MvPolynomial _ (MvPolynomial (BoundaryMark L) ℚ)) • w) := fun w => by
        rw [← Algebra.smul_def, smul_assoc]
        exact LinearMap.map_smul_of_tower F a _
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
        Polynomial.aeval_X, Polynomial.coeff_C_mul, hw, hw, (apply_eq_iff hk hF).2 (h₁ k),
        (apply_eq_iff hk hF).2 (h₂ k), smul_zero, smul_smul, mul_left_comm]
      exact ⟨rfl, rfl⟩
  · rintro ⟨F, ⟨j, hj, x, ζ, hjx, hζ, hF⟩, rfl⟩
    refine ⟨hlin.2 (isOutsideLinear_of_inside (isOrder_outsideOrder L) (idTensor_eq_iff.1 rfl)),
      j, x.1, ζ, hj, x.2, hjx, hζ, fun γ γ' hγ hγ' k => ?_⟩
    obtain ⟨h₁, h₂⟩ := hF (Polynomial.X ^ k)
    rw [map_pow, Polynomial.aeval_X] at h₁ h₂
    rw [(isBase_iff_eq hM.1 hn).1 hγ, (isBase_iff_eq hM.2.1 hn).1 hγ', hs,
      ← extend_target_one (hL := hM.2.2.1) hM]
    dsimp only
    rw [idTensor_extend hk, h₁, map_zero, ← extend_sourceArc hM j hj, idTensor_extend hk, map_smul,
      h₂, trace_mk_eq hn, Polynomial.coeff_X_pow]
    refine ⟨rfl, ?_⟩
    by_cases h : k + 1 = n
    · rw [if_pos h, if_pos (by omega), mul_one, map_smul]
    · rw [if_neg h, if_neg (by omega), mul_zero, zero_smul, map_zero]

/-- Polynomials in the marks on the boundary of the second diagram. -/
theorem extend_target_rename (x : Fin 4 → BoundaryMark L) (r : MvPolynomial (Fin 4) ℚ)
    (v : (discTarget hL).InsideChain n) :
    (discTarget hL).extend hn (outsideOrder L) (rename x r • v) =
      rename (fun i => (x i).1.1.2) r • (discTarget hL).extend hn (outsideOrder L) v := by
  rw [extend_boundary_smul, rename_rename]
  rfl

/-- A map of the chains of two arcs, given by two matrices, is told by its values at the four basis
elements. -/
theorem twoArcs_iff {η₀ η₁ : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) ℚ)}
    {a₁ a₂ : (discSource L).InsideChain n →ₗ[MvPolynomial _ (MvPolynomial (BoundaryMark L) ℚ)]
      (discSource L).InsideChain n}
    {b₁ b₂ : (discTarget hL).InsideChain n →ₗ[MvPolynomial _ (MvPolynomial (BoundaryMark L) ℚ)]
      (discTarget hL).InsideChain n} {x : Fin 4 → BoundaryMark L} {c : ℚ} {F : DiscMap hL n} :
    (∀ v, F ((discSource L).twoArcs hn a₁ a₂ x v) =
      c • (discTarget hL).twoArcs hn b₁ b₂ x (Matrix.toLin' (Matrix.fromBlocks 0 η₁ η₀ 0) v)) ↔
    let v := (discSource L).one hn
    let w := (discTarget hL).one hn
    F v = c • (rename x (η₀ 0 0) • b₁ w + rename x (η₀ 1 0) • b₂ w) ∧
      F (a₂ (a₁ v)) = c • (rename x (η₀ 0 1) • b₁ w + rename x (η₀ 1 1) • b₂ w) ∧
      F (a₁ v) = c • (rename x (η₁ 0 0) • w + rename x (η₁ 1 0) • b₂ (b₁ w)) ∧
      F (a₂ v) = c • (rename x (η₁ 0 1) • w + rename x (η₁ 1 1) • b₂ (b₁ w)) := by
  constructor
  · intro h
    have h₀ := h (Pi.single (.inl 0) 1)
    have h₁ := h (Pi.single (.inl 1) 1)
    have h₂ := h (Pi.single (.inr 0) 1)
    have h₃ := h (Pi.single (.inr 1) 1)
    simp only [twoArcs, Matrix.toLin'_apply, Matrix.mulVec_single_one] at h₀ h₁ h₂ h₃
    simp only [Pi.single_eq_same, map_one, one_smul, ne_eq, Sum.inl.injEq, one_ne_zero,
      not_false_eq_true, Pi.single_eq_of_ne, map_zero, zero_smul, add_zero, reduceCtorEq,
      Matrix.col_apply, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, Matrix.fromBlocks_apply₂₁,
      zero_add, zero_ne_one, Sum.inr.injEq, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₂] at h₀ h₁ h₂ h₃
    exact ⟨h₀, h₁, h₂, h₃⟩
  · rintro ⟨h₀, h₁, h₂, h₃⟩ v
    simp only [twoArcs, map_add, map_smul, h₀, h₁, h₂, h₃, Matrix.toLin'_apply]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, add_zero, zero_add, map_add, map_mul]
    simp only [smul_comm _ c, ← smul_add]
    simp only [smul_add, add_smul, mul_smul, smul_comm (rename x (v _))]
    abel

include hM in
/-- The map of a saddle. -/
theorem isSaddleMap_iff (hn : 0 < n) (hI : L.HasInside 0 2 0) :
    (∃ r, IsWeightedHomogeneous (fun _ => 2) r (2 * n - 4 : ℤ) ∧ L.IsSaddleMap n r f) ↔
    ∃ F : DiscMap hM.2.2.1 n, IsMorseInside hM.2.2.1 hn F .saddle ∧
      (discSource L).idTensor n (discTarget hM.2.2.1) (outsideOrder L) (1, 0) F = f := by
  have hk := kind_matched_ne hM
  have hlin := isOutsideLinear_iff (n := n) (f := f) (p := 1) (h := 0) (outsideEquiv L)
    fun r r' hr => (hM.2.2.1 r r' hr).1
  rw [Int.cast_zero] at hlin
  constructor
  · rintro ⟨r, hr, hf, j₁, j₂, j₁', j₂', x, x', c, hc, h₁₂, h₁₂', h₁, h₂, h₁', h₂', hx, e₁, e₂,
      e₁', e₂', hv⟩
    replace hv := hv _ _ ((isBase_iff_eq hM.1 hn).2 rfl) ((isBase_iff_eq hM.2.1 hn).2 rfl)
    have hm : ∀ {j a b}, L.marking.linkArcs.get j = (a, b) →
        a ∈ L.marking.ends (.inr (.inl j)) ∧ b ∈ L.marking.ends (.inr (.inl j)) := fun e => by
      rw [LinkMarking.ends, e]
      simp
    have hend : ∀ i, ¬AreOutside L (x i) (x' i) := fun i h => by
      fin_cases i
      exacts [h.2.1 _ h₁ (hm e₁).2, h.2.1 _ h₂ (hm e₂).1, h.2.1 _ h₂ (hm e₂).2,
        h.2.1 _ h₁ (hm e₁).1]
    obtain ⟨y, rfl, rfl⟩ : ∃ y : Fin 4 → BoundaryMark L,
        (fun i => (y i).1.1.1) = x ∧ (fun i => (y i).1.1.2) = x' :=
      ⟨fun i => ⟨⟨(x i, x' i), hx i⟩, hend i⟩, rfl, rfl⟩
    rw [← extend_source_one hM, ← extend_target_one (hL := hM.2.2.1) hM] at hv
    dsimp only at hv
    simp only [← extend_sourceArc hM _ h₁, ← extend_sourceArc hM _ h₂,
      ← extend_targetArc hM _ h₁', ← extend_targetArc hM _ h₂', ← extend_target_rename,
      ← map_add, ← map_smul] at hv
    obtain ⟨v₀, v₁, v₂, v₃⟩ := hv
    obtain ⟨F, hF⟩ := (hlin.1 hf).exists_idTensor (hn := hn) (isOrder_outsideOrder L) fun i d => by
      have : IsEmpty {x // L.marks x = none} :=
        ⟨fun x => (DiscMatching.not_inside_of_hasInside_zero hI).2.2 rfl x.1 x.2⟩
      obtain rfl := Subsingleton.elim d 0
      let N := (LinearMap.range ((discTarget hM.2.2.1).extend hn (outsideOrder L))).comap
        (f ∘ₗ (discSource L).extend hn (outsideOrder L))
      refine (discSource L).single_mem_of_twoArcs (N := N) (q₁ := ⟨.inr (.inl j₁), h₁⟩)
        (q₂ := ⟨.inr (.inl j₂), h₂⟩) rfl rfl (fun q => ?_) ⟨_, v₀.symm⟩ ⟨_, v₂.symm⟩ ⟨_, v₃.symm⟩
        ⟨_, v₁.symm⟩ i
      obtain ⟨j, e⟩ := exists_arc_of_eq_none hM hI q.2
      rcases eq_or_eq_of_hasInside_two hI h₁₂ h₁ h₂ (e ▸ q.2) with rfl | rfl
      exacts [.inl (Subtype.ext e), .inr (Subtype.ext e)]
    exact ⟨F, ⟨r, hr, j₁, j₂, h₁, h₂, j₁', j₂', h₁', h₂', y, c, hc, h₁₂, h₁₂', e₁, e₂, e₁', e₂',
      twoArcs_iff.2 ⟨(apply_eq_iff hk hF).2 v₀, (apply_eq_iff hk hF).2 v₁,
        (apply_eq_iff hk hF).2 v₂, (apply_eq_iff hk hF).2 v₃⟩⟩, hF⟩
  · rintro ⟨F, ⟨r, hr, j₁, j₂, h₁, h₂, j₁', j₂', h₁', h₂', y, c, hc, h₁₂, h₁₂', e₁, e₂, e₁', e₂',
      hv⟩, rfl⟩
    obtain ⟨v₀, v₁, v₂, v₃⟩ := twoArcs_iff.1 hv
    refine ⟨r, hr, hlin.2 (isOutsideLinear_of_inside (isOrder_outsideOrder L)
      (idTensor_eq_iff.1 rfl)), j₁, j₂, j₁', j₂', fun i => (y i).1.1.1, fun i => (y i).1.1.2, c, hc,
      h₁₂, h₁₂', h₁, h₂, h₁', h₂', fun i => (y i).1.2, e₁, e₂, e₁', e₂', fun γ γ' hγ hγ' => ?_⟩
    rw [(isBase_iff_eq hM.1 hn).1 hγ, (isBase_iff_eq hM.2.1 hn).1 hγ', ← extend_source_one hM,
      ← extend_target_one (hL := hM.2.2.1) hM]
    dsimp only
    simp only [← extend_sourceArc hM _ h₁, ← extend_sourceArc hM _ h₂,
      ← extend_targetArc hM _ h₁', ← extend_targetArc hM _ h₂', ← extend_target_rename,
      ← map_add, ← map_smul]
    exact ⟨(apply_eq_iff hk rfl).1 v₀, (apply_eq_iff hk rfl).1 v₁, (apply_eq_iff hk rfl).1 v₂,
      (apply_eq_iff hk rfl).1 v₃⟩

end values

/-- The map of a Morse move is the identity of the part outside the disc tensored with the map of
the parts inside that Khovanov and Rozansky assign to the move. -/
theorem isMorseMap_iff (hn : 0 < n) {k : Knot.MoveKind}
    {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n} : L.IsMorseMap n k f ↔
    ∃ hM : L.MatchesOutside, L.HasShape k ∧
      L.marking.IsChainMap n L.marking' 1 0 ((1 - (n : ℤ)) * stepEulerCharacteristic k) f ∧
      ∃ F : DiscMap hM.2.2.1 n, IsMorseInside hM.2.2.1 hn F k ∧
        (discSource L).idTensor n (discTarget hM.2.2.1) (outsideOrder L) (1, 0) F = f := by
  unfold DiscMatching.IsMorseMap
  rw [← exists_prop]
  refine exists_congr fun hM => and_congr_right fun hS => and_congr_right fun _ => ?_
  cases k with
  | isotopy | reidemeister => exact ⟨False.elim, fun ⟨_, h, _⟩ => h⟩
  | birth => exact isUnitMap_iff hM hn hS.1
  | death => exact isTraceMap_iff hM hn hS.1
  | saddle => exact isSaddleMap_iff hM hn hS.1

end disc

end Supplements
