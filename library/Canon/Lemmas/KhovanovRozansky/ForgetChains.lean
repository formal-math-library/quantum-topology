import Canon.Lemmas.KhovanovRozansky.ChainClasses
import Canon.Lemmas.KhovanovRozansky.DifferentialEntries
import Canon.Lemmas.KhovanovRozansky.LoopCube
import Canon.Lemmas.KhovanovRozansky.Moves.RenamePiece

/-!
# Erasing marks as a map of chains

For a marking with marks on every component without crossings, erasing all marks but one on
every segment commutes with both differentials and keeps the three degrees.  The crossings come
first among the factors, so no sign enters: an arc on a segment becomes zero modulo the
identification of its ends, and the arc that closes a component gives a multiple of `xⁿ`, which
is zero in `A⟨1⟩`.

## Main definitions

* `KhovanovRozansky.LinkMarking.survivor`: the basis element that survives over one of the
  minimal marking.

## Main results

* `KhovanovRozansky.LinkMarking.forget_factorDifferential`,
  `KhovanovRozansky.LinkMarking.forget_edgeDifferential`: the two differentials commute.
* `KhovanovRozansky.LinkMarking.HasTridegree.forget`: the degrees are kept.
* `KhovanovRozansky.LinkMarking.exists_lift`: with one mark everywhere there is a lift.
-/

noncomputable section

open MatrixFactorization

namespace KhovanovRozansky

/-- The polynomial of an arc from a mark to itself. -/
theorem arcPoly_diagonal {A : Type*} [CommRing A] (n : ℕ) (x : A) :
    arcPoly n x x = (n + 1 : ℕ) * x ^ n := by
  rw [arcPoly, Finset.sum_congr rfl fun k hk => by
    rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_range_succ_iff.1 hk)]]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- The number of list entries with a property, as a number of indices. -/
theorem card_filter_get {α : Type*} (L : List α) (P : α → Bool) :
    (Finset.univ.filter fun a : Fin L.length => P (L.get a) = true).card = L.countP P := by
  conv_rhs => rw [← List.map_get_finRange L, List.countP_map]
  rw [List.countP_eq_length_filter]
  simp only [Finset.card, Finset.filter_val, Fin.univ_def, Multiset.filter_coe, Multiset.coe_card]
  simp [Function.comp_def]

namespace LinkMarking

variable {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) (n : ℕ)

/-- The minimal marking has no arcs. -/
theorem linkArcs_minimalMarking : (minimalMarking X).linkArcs = [] :=
  Marking.arcs_minimal _ _

instance : IsEmpty (Fin (minimalMarking X).linkArcs.length) := by
  rw [linkArcs_minimalMarking]
  exact inferInstanceAs (IsEmpty (Fin 0))

/-- In the minimal marking every component without crossings is a circle. -/
theorem marklessLoops_minimalMarking :
    (minimalMarking X).marklessLoops = List.finRange X.1.loops :=
  List.filter_eq_self.2 fun l _ => by simp [minimalMarking, Marking.minimal]

theorem get_marklessLoops_bijective :
    Function.Bijective (minimalMarking X).marklessLoops.get := by
  rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin, Fintype.card_fin]
  refine ⟨List.nodup_iff_injective_get.1 ?_, Marking.length_marklessLoops_minimal _⟩
  rw [marklessLoops_minimalMarking]
  exact List.nodup_finRange _

/-- The exponent of the variables of the components without crossings in the basis element. -/
def loopExponent (μ : (minimalMarking X).Index n) : Fin X.1.loops →₀ ℕ :=
  ∑ q, Finsupp.single ((minimalMarking X).marklessLoops.get q)
    ((show Fin n from μ (.inr (.inr q))) : ℕ)

theorem loopExponent_get (μ : (minimalMarking X).Index n)
    (q : Fin (minimalMarking X).marklessLoops.length) :
    loopExponent n μ ((minimalMarking X).marklessLoops.get q) =
      ((show Fin n from μ (.inr (.inr q))) : ℕ) := by
  rw [loopExponent, Finsupp.finsetSum_apply, Finset.sum_eq_single q]
  · exact Finsupp.single_eq_same
  · exact fun p _ hp => Finsupp.single_eq_of_ne'
      fun e => hp (get_marklessLoops_bijective.1 e)
  · exact fun h => absurd (Finset.mem_univ q) h

theorem loopExponent_lt (μ : (minimalMarking X).Index n) (l : Fin X.1.loops) :
    loopExponent n μ l < n := by
  obtain ⟨q, rfl⟩ := get_marklessLoops_bijective.2 l
  rw [loopExponent_get]
  exact Fin.is_lt _

open Classical in
/-- The basis element over one of the minimal marking that survives when the marks are erased,
all components being marked. -/
def survivor (hm : ∀ l, 0 < m.loopMarks l) (μ : (minimalMarking X).Index n) : m.Index n
  | .inl c => (μ (.inl c) : Bool × (Fin 2 ⊕ Fin 2))
  | .inr (.inl a) => ((if m.IsClosingArc a then 1 else 0) : Fin 2)
  | .inr (.inr q) => absurd (List.of_mem_filter (List.get_mem m.marklessLoops q)) (by
      simpa using (hm _).ne')

variable {m} {n}

theorem isEmpty_marklessLoops (hm : ∀ l, 0 < m.loopMarks l) :
    IsEmpty (Fin m.marklessLoops.length) :=
  ⟨fun q => absurd (List.of_mem_filter (List.get_mem m.marklessLoops q))
    (by simpa using (hm _).ne')⟩

/-- The coefficients of an erased chain. -/
theorem forget_apply (hm : ∀ l, 0 < m.loopMarks l) (v : m.Chain n)
    (μ : (minimalMarking X).Index n) :
    m.forget n v μ = (m.collapse (v (m.survivor n hm μ))).coeff (loopExponent n μ) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single γ p =>
    rw [forget, Finsupp.lsum_single]
    have hmin : ∀ (k : Fin (minimalMarking X).marklessLoops.length → Fin n),
        (∀ a, (show Fin 2 from γ (.inr (.inl a))) = if m.IsClosingArc a then 1 else 0) →
        minimalIndex m n γ k = μ →
        γ = m.survivor n hm μ ∧ k = fun q => (μ (.inr (.inr q)) : Fin n) := by
      rintro k h rfl
      refine ⟨funext fun r => ?_, rfl⟩
      rcases r with c | a | q
      · rfl
      · exact h a
      · exact (isEmpty_marklessLoops hm).elim q
    by_cases e : γ = m.survivor n hm μ
    · subst e
      rw [Finsupp.single_eq_same]
      split
      · rw [LinearMap.sum_apply, Finsupp.finsetSum_apply,
          Finset.sum_eq_single (fun q => (μ (.inr (.inr q)) : Fin n))]
        · have hμ : minimalIndex m n (m.survivor n hm μ) (fun q => (μ (.inr (.inr q)) : Fin n)) =
              μ := by
            funext r
            rcases r with c | a | q
            · rfl
            · exact isEmptyElim a
            · rfl
          have := isEmpty_marklessLoops hm
          simp [hμ, loopExponent, MvPolynomial.lcoeff_apply]
        · intro k _ hk
          simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
          rw [Finsupp.single_eq_of_ne']
          intro h
          exact hk (hmin k (fun a => rfl) h).2
        · exact fun h => absurd (Finset.mem_univ _) h
      · next h => exact absurd (fun a => rfl) h
    · rw [Finsupp.single_eq_of_ne' e]
      split
      · next h =>
        rw [LinearMap.sum_apply, Finsupp.finsetSum_apply, Finset.sum_eq_zero]
        · simp
        · intro k _
          simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
          rw [Finsupp.single_eq_of_ne']
          exact fun h' => e (hmin k h h').1
      · simp

/-- The marks on a segment of a link diagram are marks inside it. -/
theorem exists_eq_arcMark (m : LinkMarking X)
    {e : {d : (TangleB.PD.ofLinkCode X.1).Dart // (linkOrientation X.1 X.2).out d = true}}
    {x : m.MarkVar} (hx : x ∈ m.arcMarks (linkOrientation X.1 X.2) e) :
    ∃ r, x = m.arcMark (linkOrientation X.1 X.2) e r := by
  simp only [Marking.arcMarks, List.mem_append, List.mem_ofFn] at hx
  rcases hx with (hx | ⟨r, rfl⟩) | hx
  · split at hx
    · next q _ => exact isEmptyElim q
    · simp at hx
  · exact ⟨r, rfl⟩
  · split at hx
    · next q _ => exact isEmptyElim q
    · simp at hx

/-- Erasing marks identifies the ends of every arc. -/
theorem collapse_arc (a : Fin m.linkArcs.length) :
    m.collapse (MvPolynomial.X (m.linkArcs.get a).1) =
      m.collapse (MvPolynomial.X (m.linkArcs.get a).2) := by
  have h := List.get_mem m.linkArcs a
  generalize m.linkArcs.get a = p at h ⊢
  rcases List.mem_append.1 h with h | h
  · obtain ⟨d, -, h⟩ := List.mem_flatMap.1 h
    unfold Marking.arcsAt at h
    split at h
    · next hd =>
      have hmem := List.of_mem_zip h
      have key : ∀ x ∈ m.arcMarks (linkOrientation X.1 X.2) ⟨d, hd⟩,
          m.collapse (MvPolynomial.X x) = MvPolynomial.C (MvPolynomial.X
            ((minimalMarking X).arcMark (linkOrientation X.1 X.2) ⟨d, hd⟩
              ⟨0, minimalMarking_marks_pos X ⟨d, hd⟩⟩)) := by
        intro x hx
        obtain ⟨r, rfl⟩ := exists_eq_arcMark m hx
        simp [collapse, Marking.arcMark]
      rw [key _ hmem.1, key _ (List.mem_of_mem_tail hmem.2)]
    · simp at h
  · obtain ⟨L, hL, h⟩ := List.mem_flatten.1 h
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hL
    obtain ⟨r, rfl⟩ := List.mem_ofFn.1 h
    simp [collapse, Marking.loopMark]

/-- Erasing marks takes the mark next to a crossing to the one of the minimal marking. -/
theorem collapse_nearMark (d : X.1.Dart) :
    m.collapse (MvPolynomial.X (m.nearMark (linkOrientation X.1 X.2) (Sum.inl d))) =
      MvPolynomial.C (MvPolynomial.X
        ((minimalMarking X).nearMark (linkOrientation X.1 X.2) (Sum.inl d))) := by
  have main : ∀ (e : {d : (TangleB.PD.ofLinkCode X.1).Dart //
      (linkOrientation X.1 X.2).out d = true}) (x : m.MarkVar)
      (x' : (minimalMarking X).MarkVar), x ∈ m.arcMarks (linkOrientation X.1 X.2) e →
      x' ∈ (minimalMarking X).arcMarks (linkOrientation X.1 X.2) e →
      m.collapse (MvPolynomial.X x) = MvPolynomial.C (MvPolynomial.X x') := by
    intro e x x' hx hx'
    obtain ⟨r, rfl⟩ := exists_eq_arcMark m hx
    obtain ⟨r', rfl⟩ := exists_eq_arcMark (minimalMarking X) hx'
    have hle : (minimalMarking X).marks e.1 ≤ 1 := by
      unfold minimalMarking Marking.minimal
      dsimp only
      split <;> omega
    obtain rfl : r' = ⟨0, minimalMarking_marks_pos X e⟩ := Fin.ext (by have := r'.2; simp; omega)
    simp [collapse, Marking.arcMark]
  unfold Marking.nearMark
  split
  · exact main _ _ _ (List.head_mem _) (List.head_mem _)
  · exact main _ _ _ (List.getLast_mem _) (List.getLast_mem _)

/-- The matrices of a crossing under erasing of marks. -/
theorem collapse_dEntry_crossing (c : X.1.Crossing) (g h : Bool × (Fin 2 ⊕ Fin 2)) :
    m.collapse (m.dEntry n (.inl c) g h) =
      MvPolynomial.C ((minimalMarking X).dEntry n (.inl c) g h) := by
  let x : ∀ k : LinkMarking X, Fin 4 → MvPolynomial k.MarkVar ℚ := fun k i => MvPolynomial.X
    (![(complex.crossingMarks _ (linkOrientation X.1 X.2) k c).1,
      (complex.crossingMarks _ (linkOrientation X.1 X.2) k c).2.1,
      (complex.crossingMarks _ (linkOrientation X.1 X.2) k c).2.2.1,
      (complex.crossingMarks _ (linkOrientation X.1 X.2) k c).2.2.2] i)
  have hx : ∀ i, m.collapse.toRingHom (x m i) = MvPolynomial.C (x (minimalMarking X) i) := by
    intro i
    fin_cases i <;> simp [x, complex.crossingMarks, collapse_nearMark]
  have hz :=
    ((map_resolutionZeroMatrices m.collapse.toRingHom n (x m 0) (x m 1) (x m 2) (x m 3)).symm.trans
    (by rw [hx, hx, hx, hx])).trans
      (map_resolutionZeroMatrices (MvPolynomial.C (σ := Fin X.1.loops)) n
      (x (minimalMarking X) 0) (x (minimalMarking X) 1) (x (minimalMarking X) 2)
      (x (minimalMarking X) 3))
  have ho :=
    ((map_resolutionOneMatrices m.collapse.toRingHom n (x m 0) (x m 1) (x m 2) (x m 3)).symm.trans
    (by rw [hx, hx, hx, hx])).trans
      (map_resolutionOneMatrices (MvPolynomial.C (σ := Fin X.1.loops)) n
      (x (minimalMarking X) 0) (x (minimalMarking X) 1) (x (minimalMarking X) 2)
      (x (minimalMarking X) 3))
  simp only [x, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one, Prod.ext_iff, ← Matrix.ext_iff, Matrix.map_apply] at hz ho
  simp only [dEntry, resolutionBlocks]
  split
  · rcases g with ⟨_, i | i⟩ <;> rcases h with ⟨_ | _, j | j⟩ <;>
      simp [hz.1, hz.2, ho.1, ho.2]
  · simp

/-- The maps `χ` of a crossing under erasing of marks. -/
theorem collapse_eEntry_crossing (c : X.1.Crossing) (g h : Bool × (Fin 2 ⊕ Fin 2)) :
    m.collapse (m.eEntry n (.inl c) g h) =
      MvPolynomial.C ((minimalMarking X).eEntry n (.inl c) g h) := by
  let x : ∀ k : LinkMarking X, Fin 4 → MvPolynomial k.MarkVar ℚ := fun k i => MvPolynomial.X
    (![(complex.crossingMarks _ (linkOrientation X.1 X.2) k c).1,
      (complex.crossingMarks _ (linkOrientation X.1 X.2) k c).2.1,
      (complex.crossingMarks _ (linkOrientation X.1 X.2) k c).2.2.1,
      (complex.crossingMarks _ (linkOrientation X.1 X.2) k c).2.2.2] i)
  have hx : ∀ i, m.collapse.toRingHom (x m i) = MvPolynomial.C (x (minimalMarking X) i) := by
    intro i
    fin_cases i <;> simp [x, complex.crossingMarks, collapse_nearMark]
  have hz :=
    ((map_chiZeroMatrices m.collapse.toRingHom n (x m 0) (x m 1) (x m 2) (x m 3) 0).symm.trans
    (by rw [hx, hx, hx, hx])).trans (map_chiZeroMatrices (MvPolynomial.C (σ := Fin X.1.loops)) n
      (x (minimalMarking X) 0) (x (minimalMarking X) 1) (x (minimalMarking X) 2)
      (x (minimalMarking X) 3) 0)
  have ho :=
    ((map_chiOneMatrices m.collapse.toRingHom n (x m 0) (x m 1) (x m 2) (x m 3) 0).symm.trans
    (by rw [hx, hx, hx, hx])).trans (map_chiOneMatrices (MvPolynomial.C (σ := Fin X.1.loops)) n
      (x (minimalMarking X) 0) (x (minimalMarking X) 1) (x (minimalMarking X) 2)
      (x (minimalMarking X) 3) 0)
  simp only [x, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one, Prod.ext_iff, ← Matrix.ext_iff, Matrix.map_apply] at hz ho
  simp only [eEntry, chiBlocks]
  split
  · rcases g with ⟨_, i | i⟩ <;> rcases h with ⟨_ | _, j | j⟩ <;>
      simp [hz.1, hz.2, ho.1, ho.2]
  · simp

/-- Only crossings come before a crossing. -/
theorem sum_before_crossing (m : LinkMarking X) {A : Type*} [AddCommMonoid A]
    (F : m.Position → A) (c : X.1.Crossing) :
    (∑ s, if m.positionEquiv s < m.positionEquiv (.inl c) then F s else 0) =
      ∑ c', if c' < c then F (.inl c') else 0 := by
  rw [Fintype.sum_sum_type]
  refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun c' _ => if_congr ?_ rfl rfl)
    (Finset.sum_eq_zero fun s _ => if_neg ?_)).trans (add_zero _)
  · rw [Fin.lt_def, Fin.lt_def]
    simp [positionEquiv]
  · rcases s with a | q <;> rw [Fin.lt_def] <;> simp [positionEquiv] <;> omega

/-- A map given by entries at the crossings commutes with erasing the marks. -/
theorem forget_eq_of_entries (hm : ∀ l, 0 < m.loopMarks l)
    (F : m.Chain n →ₗ[MvPolynomial m.MarkVar ℚ] m.Chain n)
    (G : (minimalMarking X).Chain n →ₗ[MvPolynomial (minimalMarking X).MarkVar ℚ]
      (minimalMarking X).Chain n)
    (M : ∀ (k : LinkMarking X) (r : k.Position), FactorGen n (k.kind r) → FactorGen n (k.kind r) →
      MvPolynomial k.MarkVar ℚ)
    (σ : ∀ k : LinkMarking X, k.Position → k.Index n → ℤ)
    (hF : ∀ v γ, F v γ = ∑ r, σ m r γ • ∑ h ∈ genFinset n (m.kind r),
      M m r (γ r) h * v (open Classical in Function.update γ r h))
    (hG : ∀ v γ, G v γ = ∑ r, σ (minimalMarking X) r γ • ∑ h ∈
      genFinset n ((minimalMarking X).kind r),
      M (minimalMarking X) r (γ r) h * v (open Classical in Function.update γ r h))
    (hσ : ∀ μ c, σ m (.inl c) (m.survivor n hm μ) = σ (minimalMarking X) (.inl c) μ)
    (hc : ∀ (c : X.1.Crossing) (g h : Bool × (Fin 2 ⊕ Fin 2)),
      m.collapse (M m (.inl c) g h) = MvPolynomial.C (M (minimalMarking X) (.inl c) g h))
    (ha : ∀ μ a (h : Fin 2) (p : MvPolynomial m.MarkVar ℚ),
      (m.collapse (M m (.inr (.inl a)) (m.survivor n hm μ (.inr (.inl a))) h * p)).coeff
        (loopExponent n μ) = 0)
    (hl : ∀ q g h, M (minimalMarking X) (.inr (.inr q)) g h = 0)
    (v : m.Chain n) : m.forget n (F v) = G (m.forget n v) := by
  classical
  refine Finsupp.ext fun μ => ?_
  have := isEmpty_marklessLoops hm
  rw [forget_apply hm, hF, hG, map_sum, MvPolynomial.coeff_sum]
  refine ((Fintype.sum_sum_type _).trans (congrArg₂ _
    (Finset.sum_congr rfl fun c _ => ?_) ?_)).trans
    (Fintype.sum_sum_type _).symm
  · rw [map_zsmul, MvPolynomial.coeff_smul, map_sum, MvPolynomial.coeff_sum, hσ]
    refine congrArg (_ • ·) (Finset.sum_congr rfl fun h _ => ?_)
    rw [map_mul, forget_apply hm]
    refine (congrArg (fun x => MvPolynomial.coeff _ (x * _)) (hc c _ h)).trans ?_
    rw [MvPolynomial.coeff_C_mul]
    refine congrArg₂ (· * ·) rfl (congrArg₂ (fun e γ => (m.collapse (v γ)).coeff e) ?_ ?_)
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [Function.update_of_ne (by simp)]
    · funext r
      rcases r with c' | a | q
      · by_cases e : c' = c
        · subst e
          simp [survivor]
        · rw [Function.update_of_ne (by simpa using e)]
          show (μ (.inl c') : Bool × (Fin 2 ⊕ Fin 2)) = Function.update μ (.inl c) h (.inl c')
          rw [Function.update_of_ne (by simpa using e)]
      · rw [Function.update_of_ne (by simp)]
        rfl
      · exact isEmptyElim q
  · refine Eq.trans (Finset.sum_eq_zero fun s _ => ?_) (Finset.sum_eq_zero fun s _ => ?_).symm
    · rcases s with a | q
      · rw [map_zsmul, MvPolynomial.coeff_smul, map_sum, MvPolynomial.coeff_sum,
          Finset.sum_eq_zero fun h _ => ha μ a h _, smul_zero]
      · exact isEmptyElim q
    · rcases s with a | q
      · exact isEmptyElim a
      · simp [hl]

/-- Erasing marks commutes with the differential of the factorizations. -/
theorem forget_factorDifferential (hm : ∀ l, 0 < m.loopMarks l) (v : m.Chain n) :
    m.forget n (m.factorDifferential n v) =
      (minimalMarking X).factorDifferential n (m.forget n v) := by
  refine forget_eq_of_entries hm _ _ (fun k => k.dEntry n) (fun k r γ =>
    paritySign (∑ s, if k.positionEquiv s < k.positionEquiv r then
      genParity n (k.kind s) (γ s) else 0)) (fun v γ => m.factorDifferential_apply n v γ)
    (fun v γ => (minimalMarking X).factorDifferential_apply n v γ)
    (fun μ c => congrArg paritySign ((sum_before_crossing m _ c).trans
      (sum_before_crossing (minimalMarking X)
        (fun s => genParity n ((minimalMarking X).kind s) (μ s)) c).symm))
    (fun c g h => collapse_dEntry_crossing c g h) (fun μ a h p => ?_) (fun _ _ _ => rfl) v
  rw [map_mul]
  by_cases hcl : m.IsClosingArc a
  · have hs : (show Fin 2 from m.survivor n hm μ (.inr (.inl a))) = 1 := if_pos hcl
    obtain ⟨l, first, last, -, -, he⟩ := id hcl
    have hX : ∀ r, m.collapse (MvPolynomial.X (m.loopMark (linkOrientation X.1 X.2) l r)) =
        MvPolynomial.X l := fun r => by simp [collapse, Marking.loopMark]
    show MvPolynomial.coeff _ (m.collapse (!![0, _; _, 0]
      (show Fin 2 from m.survivor n hm μ (.inr (.inl a))) h) * _) = 0
    rw [hs]
    fin_cases h
    · simp only [Fin.zero_eta, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [show m.collapse (arcPoly n _ _) = _ from map_arcPoly m.collapse.toRingHom n _ _, he]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hX, arcPoly_diagonal, mul_assoc]
      rw [← map_natCast MvPolynomial.C, MvPolynomial.coeff_C_mul,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul', if_neg, mul_zero]
      intro hle
      have := hle l
      rw [Finsupp.single_eq_same] at this
      exact absurd (loopExponent_lt n μ l) (not_lt.2 this)
    · simp
  · have hs : (show Fin 2 from m.survivor n hm μ (.inr (.inl a))) = 0 := if_neg hcl
    show MvPolynomial.coeff _ (m.collapse (!![0, _; _, 0]
      (show Fin 2 from m.survivor n hm μ (.inr (.inl a))) h) * _) = 0
    rw [hs]
    have e := collapse_arc a
    simp only [List.get_eq_getElem] at e
    fin_cases h <;> simp [e]

/-- Erasing marks commutes with the differential of the complex. -/
theorem forget_edgeDifferential (hm : ∀ l, 0 < m.loopMarks l) (v : m.Chain n) :
    m.forget n (m.edgeDifferential n v) =
      (minimalMarking X).edgeDifferential n (m.forget n v) := by
  refine forget_eq_of_entries hm _ _ (fun k => k.eEntry n) (fun k r γ =>
    ((∑ s, if k.positionEquiv s < k.positionEquiv r then
      genHeight n (k.kind s) (γ s) else 0).negOnePow : ℤ))
    (fun v γ => m.edgeDifferential_apply n v γ)
    (fun v γ => (minimalMarking X).edgeDifferential_apply n v γ)
    (fun μ c => congrArg (fun a => (Int.negOnePow a : ℤ)) ((sum_before_crossing m _ c).trans
      (sum_before_crossing (minimalMarking X)
        (fun s => genHeight n ((minimalMarking X).kind s) (μ s))
        c).symm))
    (fun c g h => collapse_eEntry_crossing c g h) (fun μ a h p => ?_) (fun _ _ _ => rfl) v
  show MvPolynomial.coeff _ (m.collapse (0 * p)) = 0
  simp

/-- One arc of each component without crossings closes it, and no other. -/
theorem card_isClosingArc (hm : ∀ l, 0 < m.loopMarks l) [DecidablePred m.IsClosingArc] :
    (Finset.univ.filter m.IsClosingArc).card = X.1.loops := by
  classical
  let o := linkOrientation X.1 X.2
  let P : m.MarkVar × m.MarkVar → Bool := fun p => decide (∃ (l : Fin X.1.loops)
    (first last : Fin (m.loopMarks l)), (first : ℕ) = 0 ∧ (last : ℕ) + 1 = m.loopMarks l ∧
      p = (m.loopMark o l last, m.loopMark o l first))
  have hP : Finset.univ.filter m.IsClosingArc =
      Finset.univ.filter fun a => P (m.linkArcs.get a) = true :=
    Finset.filter_congr fun a _ => by simp [P, IsClosingArc, o]
  rw [hP, card_filter_get]
  show List.countP P (_ ++ _) = _
  rw [List.countP_append, List.countP_eq_zero.2 ?_, zero_add, List.countP_flatten, List.map_ofFn,
    List.sum_ofFn]
  · refine (Finset.sum_congr rfl fun l _ => ?_).trans
      ((Finset.sum_const 1).trans ((smul_eq_mul _ _).trans
        ((mul_one _).trans (Finset.card_fin _))))
    let last : Fin (m.loopMarks l) := ⟨m.loopMarks l - 1, Nat.sub_lt (hm l) one_pos⟩
    show List.countP P (m.loopArcs o l) = 1
    rw [Marking.loopArcs, List.ofFn_eq_map, List.countP_map,
      List.countP_congr (q := (· == last)) fun r _ => ?_]
    · rw [← List.count_eq_countP]
      exact List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange _)
    · simp only [Function.comp_apply, P, decide_eq_true_iff, beq_iff_eq]
      constructor
      · rintro ⟨l', first, la, -, hla, he⟩
        obtain ⟨rfl, h⟩ := Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj (Prod.ext_iff.1 he).1))
        cases eq_of_heq h
        exact Fin.ext (by simp only [last]; omega)
      · rintro rfl
        refine ⟨l, finRotate _ last, last, ?_, by simp only [last]; have := hm l; omega, rfl⟩
        have key : ∀ (N : ℕ) (hN : N - 1 < N), ((finRotate N ⟨N - 1, hN⟩ : Fin N) : ℕ) = 0 := by
          rintro (_ | N) hN
          · exact absurd hN (by omega)
          · simp [finRotate_apply, Fin.val_add]
        exact key _ _
  · intro p hp
    obtain ⟨d, -, hp⟩ := List.mem_flatMap.1 hp
    unfold Marking.arcsAt at hp
    split at hp
    · next hd =>
      simp only [P, decide_eq_true_iff]
      rintro ⟨l, first, la, -, -, rfl⟩
      obtain ⟨r, hr⟩ := exists_eq_arcMark m (List.of_mem_zip hp).1
      simp [Marking.arcMark, Marking.loopMark, o] at hr
    · simp at hp

/-- The sum over the factors of a degree of the surviving basis element. -/
theorem sum_survivor (hm : ∀ l, 0 < m.loopMarks l) {A : Type*} [AddCommMonoid A]
    (F : ∀ k : Bool ⊕ (Unit ⊕ Unit), FactorGen n k → A) (c : A)
    (h0 : F (.inr (.inl ())) (0 : Fin 2) = 0) (h1 : F (.inr (.inl ())) (1 : Fin 2) = c)
    (μ : (minimalMarking X).Index n) :
    (∑ r, F (m.kind r) (m.survivor n hm μ r)) +
        ∑ q : Fin (minimalMarking X).marklessLoops.length,
          F (.inr (.inr ())) (show Fin n from μ (.inr (.inr q))) =
      (∑ r, F ((minimalMarking X).kind r) (μ r)) + X.1.loops • c := by
  classical
  have := isEmpty_marklessLoops hm
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type (f := fun r => F _ (μ r)),
    Fintype.sum_sum_type (α₁ := Fin m.linkArcs.length),
    Fintype.sum_sum_type (α₁ := Fin (minimalMarking X).linkArcs.length)]
  have hA : ∑ a : Fin m.linkArcs.length,
      F (m.kind (.inr (.inl a))) (m.survivor n hm μ (.inr (.inl a))) = X.1.loops • c := by
    rw [← card_isClosingArc hm, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    show F (.inr (.inl ())) ((if m.IsClosingArc a then 1 else 0 : Fin 2)) = _
    split <;> simp [*]
  have hC : ∀ x : X.1.Crossing, F (m.kind (.inl x)) (m.survivor n hm μ (.inl x)) =
      F ((minimalMarking X).kind (.inl x)) (μ (.inl x)) := fun x => rfl
  simp only [hA, hC, Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add]
  abel_nf

/-- The parity and the degrees of the surviving basis element. -/
theorem degrees_survivor (hm : ∀ l, 0 < m.loopMarks l) (μ : (minimalMarking X).Index n) :
    pieceParity (m.tensorProduct n) (m.indexEquiv n (m.survivor n hm μ)) =
        pieceParity ((minimalMarking X).tensorProduct n) ((minimalMarking X).indexEquiv n μ) ∧
      (m.indexEquiv n (m.survivor n hm μ)).1 = ((minimalMarking X).indexEquiv n μ).1 ∧
      pieceDeg (m.tensorProduct n) (m.indexEquiv n (m.survivor n hm μ)) +
          2 * ((loopExponent n μ).degree : ℤ) =
        pieceDeg ((minimalMarking X).tensorProduct n) ((minimalMarking X).indexEquiv n μ) := by
  classical
  obtain ⟨dp, di, dj⟩ := m.degrees_indexEquiv n (m.survivor n hm μ)
  obtain ⟨ep, ei, ej⟩ := (minimalMarking X).degrees_indexEquiv n μ
  have hk : (loopExponent n μ).degree = ∑ q, ((show Fin n from μ (.inr (.inr q))) : ℕ) := by
    simp [loopExponent]
  have hp' := sum_survivor hm (genParity n) 1 (by simp [genParity]) (by simp [genParity]) μ
  have hi' := sum_survivor hm (genHeight n) 0 rfl rfl μ
  have hj' := sum_survivor hm (genDeg n) (1 - (n : ℤ)) rfl
    (show (if (1 : Fin 2) = 0 then (0 : ℤ) else n + 1 - 2 * n) = _ by simp; ring) μ
  have hlen : (minimalMarking X).marklessLoops.length = X.1.loops :=
    Marking.length_marklessLoops_minimal _
  simp only [show ∀ g, genParity n (.inr (.inr ())) g = 1 from fun _ => rfl,
    show ∀ g, genHeight n (.inr (.inr ())) g = 0 from fun _ => rfl,
    show ∀ g, genDeg n (.inr (.inr ())) g = 2 * ((g : Fin n) : ℕ) + 1 - (n : ℤ) from fun _ => rfl,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, smul_zero, add_zero] at hp' hi' hj'
  refine ⟨dp.trans (Eq.trans ?_ ep.symm), di.trans (hi'.trans ei.symm), ?_⟩
  · exact add_right_cancel (hp'.trans (congrArg (fun L : ℕ => _ + L • (1 : ZMod 2)) hlen.symm))
  · have hlen' : ((minimalMarking X).marklessLoops.length : ℤ) = (X.1.loops : ℤ) :=
      congrArg Nat.cast hlen
    simp only [nsmul_eq_mul, hlen', mul_one] at hj'
    rw [dj, ej, hk]
    push_cast
    linarith

/-- The variable that a mark becomes when the marks are erased. -/
def markImage : m.MarkVar → Fin X.1.loops ⊕ (minimalMarking X).MarkVar :=
  Sum.elim (fun p => isEmptyElim p) (Sum.elim (fun x => .inr ((minimalMarking X).arcMark _ x.1
    ⟨0, minimalMarking_marks_pos X x.1⟩)) fun x => .inl x.1)

theorem collapse_eq_rename (p : MvPolynomial m.MarkVar ℚ) :
    m.collapse p = MvPolynomial.sumAlgEquiv ℚ (Fin X.1.loops) (minimalMarking X).MarkVar
      (MvPolynomial.rename markImage p) := by
  refine AlgHom.congr_fun (φ₁ := m.collapse)
    (φ₂ := (MvPolynomial.sumAlgEquiv ℚ _ _).toAlgHom.comp (MvPolynomial.rename markImage)) ?_ p
  refine MvPolynomial.algHom_ext fun x => ?_
  rcases x with p | x | x
  · exact isEmptyElim p
  all_goals simp [collapse, markImage]

/-- Erasing marks keeps the three degrees. -/
theorem HasTridegree.forget (hm : ∀ l, 0 < m.loopMarks l) {ε : ZMod 2} {i j : ℤ} {v : m.Chain n}
    (h : m.HasTridegree n ε i j v) :
    (minimalMarking X).HasTridegree n ε i j (m.forget n v) := by
  classical
  intro μ a ha
  rw [MvPolynomial.mem_support_iff, forget_apply hm, collapse_eq_rename, coeff_sumAlgEquiv] at ha
  obtain ⟨b, hb, hbne⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ ha
  obtain ⟨hp, hi, hj⟩ := h _ b (MvPolynomial.mem_support_iff.2 hbne)
  obtain ⟨dp, di, dj⟩ := degrees_survivor hm μ
  have hdeg := congrArg Finsupp.degree hb
  rw [Finsupp.degree_mapDomain, Finsupp.sumElim_eq_add, map_add, Finsupp.degree_mapDomain,
    Finsupp.degree_mapDomain] at hdeg
  refine ⟨dp.symm.trans hp, di.symm.trans hi, ?_⟩
  refine Eq.trans (congrArg (· + _) dj.symm) (Eq.trans ?_ hj)
  rw [hdeg, Nat.cast_add, mul_add, add_assoc]
  rfl

/-- A cycle stays one when the marks are erased. -/
theorem IsCycle.forget (hm : ∀ l, 0 < m.loopMarks l) {ε : ZMod 2} {i j : ℤ} {v : m.Chain n}
    (h : m.IsCycle n ε i j v) : (minimalMarking X).IsCycle n ε i j (m.forget n v) := by
  obtain ⟨ht, hd, u, hu⟩ := h
  refine ⟨ht.forget hm, by rw [← forget_factorDifferential hm, hd, map_zero], m.forget n u, ?_⟩
  rw [← forget_factorDifferential hm, hu, forget_edgeDifferential hm]

section Lift

/-- With one mark on every segment and every component, each chain of the minimal marking comes
from one with the same differentials and degrees. -/
theorem exists_lift (hm : ∀ l, 0 < m.loopMarks l) (hA : ∀ a, m.IsClosingArc a)
    (hθ : Function.Bijective (markImage (m := m))) :
    ∃ Ω : (minimalMarking X).Chain n →+ m.Chain n, (∀ u, m.forget n (Ω u) = u) ∧
      (∀ u, m.factorDifferential n (Ω u) = Ω ((minimalMarking X).factorDifferential n u)) ∧
      (∀ u, m.edgeDifferential n (Ω u) = Ω ((minimalMarking X).edgeDifferential n u)) ∧
      ∀ ε i j u, (minimalMarking X).HasTridegree n ε i j u → m.HasTridegree n ε i j (Ω u) := by
  classical
  have hC : Function.Bijective m.collapse := by
    convert (MvPolynomial.sumAlgEquiv ℚ (Fin X.1.loops) (minimalMarking X).MarkVar).bijective.comp
      (MvPolynomial.renameEquiv ℚ (Equiv.ofBijective _ hθ)).bijective using 1
    exact funext collapse_eq_rename
  let C : MvPolynomial m.MarkVar ℚ ≃ₐ[ℚ] _ := AlgEquiv.ofBijective m.collapse hC
  have : IsEmpty (Fin m.marklessLoops.length) := isEmpty_marklessLoops hm
  have : ∀ r : m.Position, Finite (FactorGen n (m.kind r)) := by
    rintro (c | a | q) <;> dsimp only [kind, FactorGen] <;> infer_instance
  let K := Fin (minimalMarking X).marklessLoops.length → Fin n
  let val : (minimalMarking X).Chain n → m.Index n → MvPolynomial (Fin X.1.loops)
      (MvPolynomial (minimalMarking X).MarkVar ℚ) := fun u γ =>
    if ∀ a, (show Fin 2 from γ (.inr (.inl a))) = 1 then
      ∑ k : K, MvPolynomial.monomial (loopExponent n (minimalIndex m n γ k))
        (u (minimalIndex m n γ k))
    else 0
  let Ω : (minimalMarking X).Chain n →+ m.Chain n :=
    { toFun := fun u => Finsupp.equivFunOnFinite.symm fun γ => C.symm (val u γ)
      map_zero' := Finsupp.ext fun γ => by simp [val]
      map_add' := fun u u' => Finsupp.ext fun γ => by
        show C.symm (val (u + u') γ) = C.symm (val u γ) + C.symm (val u' γ)
        rw [← map_add]
        congr 1
        simp only [val]
        split <;> simp [Finset.sum_add_distrib] }
  have hΩ : ∀ u γ, m.collapse (Ω u γ) = val u γ := fun u γ =>
    C.apply_symm_apply (val u γ)
  have hon : ∀ u γ, (∀ a, (show Fin 2 from γ (.inr (.inl a))) = 1) →
      m.collapse (Ω u γ) = ∑ k : K, MvPolynomial.monomial (loopExponent n (minimalIndex m n γ k))
        (u (minimalIndex m n γ k)) := fun u γ h => (hΩ u γ).trans (if_pos h)
  have hoff : ∀ u γ a, (show Fin 2 from γ (.inr (.inl a))) ≠ 1 → Ω u γ = 0 := fun u γ a h =>
    hC.1 (((hΩ u γ).trans (if_neg fun h' => h (h' a))).trans (map_zero _).symm)
  refine ⟨Ω, fun u => Finsupp.ext fun μ => ?_, ?_⟩
  · rw [forget_apply hm, hon u _ fun a => if_pos (hA a), MvPolynomial.coeff_sum,
      Finset.sum_eq_single (fun q => (μ (.inr (.inr q)) : Fin n))]
    · have hμ : minimalIndex m n (m.survivor n hm μ) 
        (fun q => (μ (.inr (.inr q)) : Fin n)) = μ := by
        funext r
        rcases r with c | a | q
        · rfl
        · exact isEmptyElim a
        · rfl
      rw [MvPolynomial.coeff_monomial, hμ, if_pos rfl]
    · intro k _ hk
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro h
      refine hk (funext fun q => Fin.ext ?_)
      have := congrArg (fun e => e ((minimalMarking X).marklessLoops.get q)) h
      exact (loopExponent_get n (minimalIndex m n _ k) q).symm.trans
        (this.trans (loopExponent_get n μ q))
    · exact fun h => absurd (Finset.mem_univ _) h
  have hcomm : ∀ (F : m.Chain n →ₗ[MvPolynomial m.MarkVar ℚ] m.Chain n)
      (G : (minimalMarking X).Chain n →ₗ[MvPolynomial (minimalMarking X).MarkVar ℚ]
        (minimalMarking X).Chain n)
      (M : ∀ (k : LinkMarking X) (r : k.Position), FactorGen n (k.kind r) →
        FactorGen n (k.kind r) → MvPolynomial k.MarkVar ℚ)
      (σ : ∀ k : LinkMarking X, k.Position → k.Index n → ℤ)
      (_ : ∀ v γ, F v γ = ∑ r, σ m r γ • ∑ h ∈ genFinset n (m.kind r),
        M m r (γ r) h * v (Function.update γ r h))
      (_ : ∀ v γ, G v γ = ∑ r, σ (minimalMarking X) r γ • ∑ h ∈
        genFinset n ((minimalMarking X).kind r),
        M (minimalMarking X) r (γ r) h * v (Function.update γ r h))
      (_ : ∀ γ k c, σ m (.inl c) γ = σ (minimalMarking X) (.inl c) (minimalIndex m n γ k))
      (_ : ∀ (c : X.1.Crossing) (g h : Bool × (Fin 2 ⊕ Fin 2)),
        m.collapse (M m (.inl c) g h) = MvPolynomial.C (M (minimalMarking X) (.inl c) g h))
      (_ : ∀ a, m.collapse (M m (.inr (.inl a)) (0 : Fin 2) (1 : Fin 2)) = 0 ∧
        m.collapse (M m (.inr (.inl a)) (1 : Fin 2) (1 : Fin 2)) = 0)
      (_ : ∀ q g h, M (minimalMarking X) (.inr (.inr q)) g h = 0) (u : (minimalMarking X).Chain n),
      F (Ω u) = Ω (G u) := by
    intro F G M σ hF hG hσ hc ha hl u
    refine Finsupp.ext fun γ => hC.1 ?_
    rw [hF, map_sum, Fintype.sum_sum_type]
    have harc : ∀ s : Fin m.linkArcs.length ⊕ Fin m.marklessLoops.length,
        m.collapse (σ m (.inr s) γ • ∑ h ∈ genFinset n (m.kind (.inr s)),
          M m (.inr s) (γ (.inr s)) h * Ω u (Function.update γ (.inr s) h)) = 0 := by
      rintro (a | q)
      swap
      · exact isEmptyElim q
      rw [map_zsmul, map_sum, Finset.sum_eq_zero fun h _ => ?_, smul_zero]
      by_cases h1 : (show Fin 2 from h) = 1
      · rw [map_mul, show h = (1 : Fin 2) from h1]
        obtain ⟨e0, e1⟩ := ha a
        rcases (show ∀ x : Fin 2, x = 0 ∨ x = 1 by decide) (γ (.inr (.inl a))) with e | e <;>
          rw [e] <;> simp [e0, e1]
      · rw [hoff u _ a (by rwa [Function.update_self]), mul_zero, map_zero]
    rw [Finset.sum_eq_zero fun s _ => harc s, add_zero]
    by_cases hγ : ∀ a, (show Fin 2 from γ (.inr (.inl a))) = 1
    · rw [hon _ γ hγ]
      have hupd : ∀ c (h : Bool × (Fin 2 ⊕ Fin 2)) (k : K),
          minimalIndex m n (Function.update γ (.inl c) h) k =
            Function.update (minimalIndex m n γ k) (.inl c) h := by
        intro c h k
        funext r
        rcases r with c' | a | q
        · by_cases e : c' = c
          · subst e
            show (Function.update γ (.inl c') h (.inl c') : Bool × (Fin 2 ⊕ Fin 2)) = _
            rw [Function.update_self, Function.update_self]
          · show (Function.update γ (.inl c) h (.inl c') : Bool × (Fin 2 ⊕ Fin 2)) = _
            rw [Function.update_of_ne (by simpa using e), Function.update_of_ne (by simpa using e)]
            rfl
        · exact isEmptyElim a
        · rw [Function.update_of_ne (by simp)]
          rfl
      have hexp : ∀ c (h : Bool × (Fin 2 ⊕ Fin 2)) (k : K),
          loopExponent n (Function.update (minimalIndex m n γ k) (.inl c) h) =
            loopExponent n (minimalIndex m n γ k) := fun c h k =>
        Finset.sum_congr rfl fun q _ => by rw [Function.update_of_ne (by simp)]
      refine Eq.trans (b := ∑ c, ∑ k : K, MvPolynomial.monomial
        (loopExponent n (minimalIndex m n γ k))
          (σ (minimalMarking X) (.inl c) (minimalIndex m n γ k) •
            ∑ h : Bool × (Fin 2 ⊕ Fin 2),
              M (minimalMarking X) (.inl c) (minimalIndex m n γ k (.inl c)) h *
                u (Function.update (minimalIndex m n γ k) (.inl c) h)))
        (Finset.sum_congr rfl fun c _ => ?_)
        (Eq.trans Finset.sum_comm (Finset.sum_congr rfl fun k _ => ?_))
      · rw [map_zsmul, map_sum]
        simp only [map_mul]
        rw [Finset.sum_congr rfl fun h _ => congrArg₂ (· * ·) (hc c _ h)
          (hon u (Function.update γ (.inl c) h)
            fun a => by rw [Function.update_of_ne (by simp)]; exact hγ a)]
        simp only [Finset.mul_sum, MvPolynomial.C_mul_monomial, hupd, hexp]
        rw [Finset.sum_comm, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_zsmul, map_sum, hσ γ k c]
        rfl
      · rw [hG, map_sum, Fintype.sum_sum_type]
        refine (add_eq_left.2 (Finset.sum_eq_zero fun s _ => ?_)).symm
        rcases s with a | q
        · exact isEmptyElim a
        · simp [hl]
    · obtain ⟨a, ha'⟩ := not_forall.1 hγ
      rw [hoff (G u) γ a ha', map_zero]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [map_zsmul, map_sum, Finset.sum_eq_zero fun h _ => ?_, smul_zero]
      rw [hoff u _ a (by rwa [Function.update_of_ne (by simp)]), mul_zero, map_zero]
  have hsum : ∀ (F : ∀ k : Bool ⊕ (Unit ⊕ Unit), FactorGen n k → ZMod 2) (G : ∀
      k : Bool ⊕ (Unit ⊕ Unit), FactorGen n k → ℤ) γ k c,
      (∑ s, if m.positionEquiv s < m.positionEquiv (.inl c) then F (m.kind s) (γ s) else 0) =
        (∑ s, if (minimalMarking X).positionEquiv s < (minimalMarking X).positionEquiv (.inl c) then
          F ((minimalMarking X).kind s) (minimalIndex m n γ k s) else 0) ∧
      (∑ s, if m.positionEquiv s < m.positionEquiv (.inl c) then G (m.kind s) (γ s) else 0) =
        (∑ s, if (minimalMarking X).positionEquiv s < (minimalMarking X).positionEquiv (.inl c) then
          G ((minimalMarking X).kind s) (minimalIndex m n γ k s) else 0) := fun F G γ k c =>
    ⟨(sum_before_crossing m _ c).trans
        (sum_before_crossing (minimalMarking X)
          (fun s => F _ (minimalIndex m n γ k s)) c).symm,
      (sum_before_crossing m _ c).trans
        (sum_before_crossing (minimalMarking X)
          (fun s => G _ (minimalIndex m n γ k s)) c).symm⟩
  have harc0 : ∀ a, m.collapse (MvPolynomial.X (m.linkArcs.get a).2 -
      MvPolynomial.X (m.linkArcs.get a).1) = 0 := fun a => by
    rw [map_sub, collapse_arc a, sub_self]
  refine ⟨hcomm _ _ (fun k => k.dEntry n) (fun k r γ => paritySign
      (∑ s, if k.positionEquiv s < k.positionEquiv r then genParity n (k.kind s) (γ s) else 0))
      (fun v γ => m.factorDifferential_apply n v γ)
      (fun v γ => (minimalMarking X).factorDifferential_apply n v γ)
      (fun γ k c => congrArg paritySign (hsum (genParity n) (genHeight n) γ k c).1)
      (fun c g h => collapse_dEntry_crossing c g h)
      (fun a => ⟨harc0 a, (map_zero _ : m.collapse 0 = 0)⟩) (fun _ _ _ => rfl),
    hcomm _ _ (fun k => k.eEntry n) (fun k r γ =>
      ((∑ s, if k.positionEquiv s < k.positionEquiv r then
        genHeight n (k.kind s) (γ s) else 0).negOnePow : ℤ))
      (fun v γ => m.edgeDifferential_apply n v γ)
      (fun v γ => (minimalMarking X).edgeDifferential_apply n v γ)
      (fun γ k c => congrArg (fun a => (Int.negOnePow a : ℤ))
        (hsum (genParity n) (genHeight n) γ k c).2)
      (fun c g h => collapse_eEntry_crossing c g h)
      (fun a => ⟨map_zero _, map_zero _⟩) (fun _ _ _ => rfl), ?_⟩
  intro ε i j u hu γ b hb
  rw [MvPolynomial.mem_support_iff] at hb
  have hγ : ∀ a, (show Fin 2 from γ (.inr (.inl a))) = 1 := fun a =>
    by_contra fun e => hb (by rw [hoff u γ a e, MvPolynomial.coeff_zero])
  obtain ⟨c, hc⟩ : ∃ c, Finsupp.mapDomain markImage b = c := ⟨_, rfl⟩
  obtain ⟨⟨e, a⟩, rfl⟩ := Finsupp.sumFinsuppAddEquivProdFinsupp.symm.surjective c
  rw [Finsupp.sumFinsuppAddEquivProdFinsupp_symm_apply] at hc
  have h1 := hon u γ hγ
  rw [collapse_eq_rename] at h1
  have h2 := congrArg (fun p => (p.coeff e).coeff a) h1
  simp only [coeff_sumAlgEquiv, ← hc, MvPolynomial.coeff_rename_mapDomain _ hθ.1,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at h2
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h2 ▸ hb)
  split at hk
  swap
  · simp at hk
  next he =>
    obtain ⟨hp, hi, hj⟩ := hu _ a (MvPolynomial.mem_support_iff.2 hk)
    have hγs : m.survivor n hm (minimalIndex m n γ k) = γ := funext fun r => by
      rcases r with c | a' | q
      · rfl
      · exact (if_pos (hA a')).trans (hγ a').symm
      · exact isEmptyElim q
    obtain ⟨dp, di, dj⟩ := degrees_survivor hm (minimalIndex m n γ k)
    rw [hγs] at dp di dj
    have hdeg := congrArg Finsupp.degree hc
    rw [Finsupp.degree_mapDomain, Finsupp.sumElim_eq_add, map_add, Finsupp.degree_mapDomain,
      Finsupp.degree_mapDomain, ← he] at hdeg
    refine ⟨dp.trans hp, di.trans hi, ?_⟩
    refine Eq.trans ?_ hj
    refine Eq.trans ?_ (congrArg (· + _) dj)
    rw [hdeg, Nat.cast_add, mul_add, add_assoc]
    rfl

end Lift

end LinkMarking

end KhovanovRozansky
