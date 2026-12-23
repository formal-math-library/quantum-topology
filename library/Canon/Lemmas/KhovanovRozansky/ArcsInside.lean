import Canon.Lemmas.KhovanovRozansky.DifferentialEntries
import Canon.Lemmas.KhovanovRozansky.DiscComposition
import Canon.Lemmas.KhovanovRozansky.ReplaceGen

/-!
# Endomorphisms over the outside of a disc that contains arcs

If all that one side of a disc contains are arcs whose end marks, all on the boundary, are
distinct, then the constant terms of a morphism of complexes inside the disc from this side to
itself form a multiple of the identity.  If moreover there are at most two arcs, the morphism is
that multiple of the identity.  The identity of this side is not null homotopic inside the disc.

## Main results

* `KhovanovRozansky.ArcsInside.exists_constantCoeff_eq`: the constant terms.
* `KhovanovRozansky.ArcsInside.eq_smul_id`: at most two arcs.
* `KhovanovRozansky.ArcsInside.constantCoeff_eq_zero_of_isNullHomotopic`: the identity is not
  null homotopic.
-/

noncomputable section

open MatrixFactorization MvPolynomial

namespace KhovanovRozansky

variable {X : Σ P : Diagram.PD, P.Orientation} {n : ℕ}

/-- All that the disc contains of the diagram are arcs, with distinct end marks on its boundary:
the matching of the diagram with itself keeps every mark, and every factor except these arcs. -/
structure ArcsInside (m : LinkMarking X) (Q : m.Position ≃. m.Position)
    (N : m.MarkVar ≃. m.MarkVar) : Prop where
  marks_self : ∀ x, x ∈ N x
  self_or_none : ∀ r, r ∈ Q r ∨ Q r = none
  exists_arc : ∀ r, Q r = none → ∃ a, r = .inr (.inl a)
  ends_eq : ∀ r r', Q r = none → Q r' = none → ∀ (i i' : ℕ) x,
    (m.ends r)[i]? = some x → (m.ends r')[i']? = some x → r = r' ∧ i = i'

namespace ArcsInside

variable {m : LinkMarking X} {Q : m.Position ≃. m.Position} {N : m.MarkVar ≃. m.MarkVar}

/-! ### Polynomials -/

/-- The linear term of a product whose first factor has no constant term. -/
theorem coeff_single_mul {ι : Type} (x : ι) {p : MvPolynomial ι ℚ} (hp : constantCoeff p = 0)
    (q : MvPolynomial ι ℚ) :
    coeff (Finsupp.single x 1) (p * q) = coeff (Finsupp.single x 1) p * constantCoeff q := by
  classical
  induction q using MvPolynomial.induction_on with
  | C r => rw [constantCoeff_C, mul_comm, coeff_C_mul, mul_comm]
  | add q q' hq hq' => rw [mul_add, coeff_add, map_add, hq, hq', mul_add]
  | mul_X q y _ =>
    rw [← mul_assoc, coeff_mul_X', map_mul, constantCoeff_X, mul_zero, mul_zero]
    split_ifs with h
    · obtain rfl : y = x := by simpa using Finsupp.support_single_subset h
      rw [tsub_self, ← constantCoeff_eq, map_mul, hp, zero_mul]
    · rfl

/-- The sum of two linear terms, the first with a sign. -/
def linearTerm {ι : Type} (s : ℚ) (x y : ι) : MvPolynomial ι ℚ →+ ℚ where
  toFun p := s * coeff (Finsupp.single x 1) p + coeff (Finsupp.single y 1) p
  map_zero' := by simp
  map_add' p q := by rw [coeff_add, coeff_add]; ring

/-- The linear term of a product with a factor without constant term scales by the other constant
term. -/
theorem linearTerm_mul {ι : Type} (s : ℚ) (x y : ι) {p : MvPolynomial ι ℚ}
    (hp : constantCoeff p = 0) (q : MvPolynomial ι ℚ) :
    linearTerm s x y (p * q) = linearTerm s x y p * constantCoeff q := by
  show s * _ + _ = (s * _ + _) * _
  rw [coeff_single_mul x hp, coeff_single_mul y hp]
  ring

/-- The polynomial of an arc has no constant term. -/
theorem constantCoeff_arcPoly {ι : Type} (hn : 0 < n) (x y : ι) :
    constantCoeff (arcPoly n (MvPolynomial.X x : MvPolynomial ι ℚ) (MvPolynomial.X y)) = 0 := by
  rw [arcPoly, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [zero_pow hn.ne']
  · simp [zero_pow hi.ne']

/-- The linear term of the polynomial of an arc. -/
theorem coeff_single_arcPoly {ι : Type} [DecidableEq ι] (hn : 0 < n) (x y z : ι) :
    coeff (Finsupp.single z 1) (arcPoly n (MvPolynomial.X x : MvPolynomial ι ℚ) (MvPolynomial.X y))
      = if n = 1 then (if x = z then 1 else 0) + (if y = z then 1 else 0) else 0 := by
  rcases eq_or_ne n 1 with rfl | h1
  · rw [if_pos rfl]
    simp [arcPoly, Finset.sum_range_succ, coeff_X, Finsupp.single_eq_single_iff, add_comm]
  · rw [if_neg h1, arcPoly, coeff_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, monomial_mul,
      coeff_monomial, if_neg]
    intro e
    have := congrArg Finsupp.degree e
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single, Finsupp.degree_single] at this
    simp only [Finset.mem_range] at hi
    omega

/-! ### The entries of the factorizations -/

/-- No entry on the diagonal. -/
theorem dEntry_self : ∀ (r : m.Position) (g : FactorGen n (m.kind r)), m.dEntry n r g g = 0
  | .inl c, (b, g) => by
    rcases g with g | g <;> cases b <;>
      simp [LinkMarking.dEntry, resolutionBlocks]
  | .inr (.inl a), g => by
    revert g
    exact fun (g : Fin 2) => by fin_cases g <;> simp [LinkMarking.dEntry]
  | .inr (.inr _), _ => rfl

/-- The entries of an arc have no constant term. -/
theorem constantCoeff_dEntry (hn : 0 < n) (a : Fin m.linkArcs.length) (h g : Fin 2) :
    constantCoeff (m.dEntry n (.inr (.inl a)) h g) = 0 := by
  fin_cases h <;> fin_cases g <;> simp [LinkMarking.dEntry, constantCoeff_arcPoly hn]

/-- The functional that detects the arc `a` by the difference or, if `s` is `1`, by the sum of
its two linear terms. -/
abbrev arcTerm (m : LinkMarking X) (s : ℚ) (a : Fin m.linkArcs.length) :
    MvPolynomial m.MarkVar ℚ →+ ℚ :=
  linearTerm s (m.linkArcs.get a).1 (m.linkArcs.get a).2

variable (hA : ArcsInside m Q N)

include hA

/-- The two end marks of an arc inside are distinct. -/
theorem fst_ne_snd {a : Fin m.linkArcs.length} (ha : Q (.inr (.inl a)) = none) :
    (m.linkArcs.get a).1 ≠ (m.linkArcs.get a).2 := fun e =>
  absurd (hA.ends_eq _ _ ha ha 0 1 _ rfl (congrArg some e.symm)).2 (by decide)

/-- The end marks of two arcs inside are four marks. -/
theorem ne_ends {a b : Fin m.linkArcs.length} (ha : Q (.inr (.inl a)) = none)
    (hb : Q (.inr (.inl b)) = none) (hne : b ≠ a) :
    (m.linkArcs.get b).2 ≠ (m.linkArcs.get a).1 ∧ (m.linkArcs.get b).1 ≠ (m.linkArcs.get a).2 ∧
      (m.linkArcs.get b).1 ≠ (m.linkArcs.get a).1 ∧
      (m.linkArcs.get b).2 ≠ (m.linkArcs.get a).2 := by
  have key : ∀ (i i' : ℕ) x, (m.ends (.inr (.inl a)))[i]? = some x →
      (m.ends (.inr (.inl b)))[i']? ≠ some x := fun i i' x e e' =>
    hne (Sum.inl_injective (Sum.inr_injective (hA.ends_eq _ _ ha hb i i' x e e').1)).symm
  exact ⟨fun e => key 0 1 _ rfl (congrArg some e), fun e => key 1 0 _ rfl (congrArg some e),
    fun e => key 0 0 _ rfl (congrArg some e), fun e => key 1 1 _ rfl (congrArg some e)⟩

/-- The detector of an arc on the upper entry of an arc inside. -/
theorem arcTerm_dEntry_up {a b : Fin m.linkArcs.length} (ha : Q (.inr (.inl a)) = none)
    (hb : Q (.inr (.inl b)) = none) :
    arcTerm m (-1) a (m.dEntry n (.inr (.inl b)) (0 : Fin 2) (1 : Fin 2)) =
      if b = a then 2 else 0 := by
  classical
  have n₁ := fst_ne_snd hA ha
  rcases eq_or_ne b a with rfl | hne
  · simp [-List.get_eq_getElem, arcTerm, linearTerm, LinkMarking.dEntry, coeff_X,
      Finsupp.single_eq_single_iff, n₁,
      n₁.symm]
    norm_num
  · obtain ⟨e₀, e₁, e₂, e₃⟩ := ne_ends hA ha hb hne
    simp [-List.get_eq_getElem, arcTerm, linearTerm, LinkMarking.dEntry, coeff_X,
      Finsupp.single_eq_single_iff, hne,
      e₀, e₁, e₂, e₃]

/-- The detector of an arc kills the lower entry of every arc inside. -/
theorem arcTerm_dEntry_down (hn : 0 < n) {a b : Fin m.linkArcs.length}
    (ha : Q (.inr (.inl a)) = none) (hb : Q (.inr (.inl b)) = none) :
    arcTerm m (-1) a (m.dEntry n (.inr (.inl b)) (1 : Fin 2) (0 : Fin 2)) = 0 := by
  classical
  have n₁ := fst_ne_snd hA ha
  rcases eq_or_ne b a with rfl | hne
  · simp [-List.get_eq_getElem, arcTerm, linearTerm, LinkMarking.dEntry, coeff_single_arcPoly hn,
      n₁, n₁.symm]
  · obtain ⟨e₁, e₂, e₃, e₄⟩ := ne_ends hA ha hb hne
    simp [-List.get_eq_getElem, arcTerm, linearTerm, LinkMarking.dEntry, coeff_single_arcPoly hn,
      e₁, e₂, e₃, e₄]

/-- For `n = 1` the sum of the two linear terms detects the lower entry of an arc and kills the
other entries. -/
theorem arcTerm_one_dEntry {a b : Fin m.linkArcs.length}
    (ha : Q (.inr (.inl a)) = none) (hb : Q (.inr (.inl b)) = none) :
    arcTerm m 1 a (m.dEntry 1 (.inr (.inl b)) (0 : Fin 2) (1 : Fin 2)) = 0 ∧
      arcTerm m 1 a (m.dEntry 1 (.inr (.inl b)) (1 : Fin 2) (0 : Fin 2)) =
        if b = a then 2 else 0 := by
  classical
  have n₁ := fst_ne_snd hA ha
  rcases eq_or_ne b a with rfl | hne
  · constructor
    · simp [-List.get_eq_getElem, arcTerm, linearTerm, LinkMarking.dEntry,
        coeff_X, Finsupp.single_eq_single_iff, n₁, n₁.symm]
    · simp [-List.get_eq_getElem, arcTerm, linearTerm, LinkMarking.dEntry,
        coeff_single_arcPoly one_pos, n₁, n₁.symm]
      norm_num
  · obtain ⟨e₁, e₂, e₃, e₄⟩ := ne_ends hA ha hb hne
    constructor <;>
      simp [-List.get_eq_getElem, arcTerm, linearTerm, LinkMarking.dEntry,
        coeff_single_arcPoly one_pos, coeff_X, Finsupp.single_eq_single_iff, hne, e₁, e₂, e₃, e₄]

/-! ### Maps linear over the outside -/

section

variable {π : ZMod 2} {h : ℤ} {T : m.Chain n →ₗ[ℚ] m.Chain n}
  (hT : DiscMatching.IsOutsideLinear (X := X) (Y := X) ⟨m, m, Q, N⟩ n π h T)

include hT

/-- As every mark is kept, such a map is linear over the polynomial ring of the marks. -/
theorem map_smul_poly (q : MvPolynomial m.MarkVar ℚ) (v : m.Chain n) : T (q • v) = q • T v := by
  induction q using MvPolynomial.induction_on generalizing v with
  | C r => rw [← MvPolynomial.algebraMap_eq, algebraMap_smul, algebraMap_smul, map_smul]
  | add q q' hq hq' => rw [add_smul, add_smul, map_add, hq, hq']
  | mul_X q x hq =>
    rw [mul_smul, mul_smul, hq]
    exact congrArg (q • ·) (hT.1 x x (hA.marks_self x) v)

/-- The image of a chain in coordinates. -/
theorem apply_eq_sum (v : m.Chain n) (δ : m.Index n) :
    T v δ = v.sum fun γ q => q * T (Finsupp.single γ 1) δ := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    rw [map_add, Finsupp.add_apply, hv, hw,
      Finsupp.sum_add_index' (by simp) fun _ _ _ => add_mul _ _ _]
  | single γ q =>
    rw [Finsupp.sum_single_index (zero_mul _)]
    conv_lhs => rw [← mul_one q, ← smul_eq_mul, ← Finsupp.smul_single]
    rw [map_smul_poly hA hT, Finsupp.smul_apply, smul_eq_mul]

omit hA in
/-- Outside the disc nothing changes. -/
theorem apply_eq_zero {γ δ : m.Index n} {r : m.Position} (hr : r ∈ Q r) (hne : δ r ≠ γ r) :
    T (Finsupp.single γ 1) δ = 0 := by
  classical
  have e := hT.2 r r hr rfl (γ r) (γ r) (Finsupp.single γ 1)
  change T (m.replaceGen n r (γ r) (γ r) (Finsupp.single γ 1)) =
    _ • m.replaceGen n r (γ r) (γ r) (T (Finsupp.single γ 1)) at e
  have hs : m.replaceGen n r (γ r) (γ r) (Finsupp.single γ 1) = Finsupp.single γ 1 := by
    ext1 η
    rw [LinkMarking.replaceGen_apply]
    by_cases hη : η r = γ r
    · rw [if_pos hη, CharTwo.add_self_eq_zero, sub_self, LinkMarking.passSign, zero_mul, zero_mul,
        Int.negOnePow_zero, Units.val_one, mul_one, paritySign, if_pos rfl, one_smul]
      rw [← hη, Function.update_eq_self]
    · rw [if_neg hη, Finsupp.single_eq_of_ne fun e => hη (by rw [e])]
  rw [hs] at e
  rw [e, Finsupp.smul_apply, LinkMarking.replaceGen_apply, if_neg hne, smul_zero]

end

end ArcsInside

namespace ArcsInside

variable {m : LinkMarking X} {Q : m.Position ≃. m.Position} {N : m.MarkVar ≃. m.MarkVar}

/-- The choice of basis elements with the one on an arc exchanged. -/
def flipArc (γ : m.Index n) (a : Fin m.linkArcs.length) : m.Index n :=
  open Classical in Function.update γ (.inr (.inl a)) (1 - (γ (.inr (.inl a)) : Fin 2) : Fin 2)

/-- Flipping an arc exchanges the basis element on that arc. -/
theorem flipArc_same (γ : m.Index n) (a : Fin m.linkArcs.length) :
    flipArc γ a (.inr (.inl a)) = (1 - (γ (.inr (.inl a)) : Fin 2) : Fin 2) := by
  rw [flipArc, Function.update_self]

/-- Flipping an arc keeps the basis elements at the other positions. -/
theorem flipArc_of_ne (γ : m.Index n) (a : Fin m.linkArcs.length) {r : m.Position}
    (h : r ≠ .inr (.inl a)) : flipArc γ a r = γ r := by
  rw [flipArc, Function.update_of_ne h]

/-- Flipping an arc twice gives back the choice. -/
theorem flipArc_flipArc (γ : m.Index n) (a : Fin m.linkArcs.length) :
    flipArc (flipArc γ a) a = γ := by
  funext r
  by_cases h : r = .inr (.inl a)
  · subst h
    rw [flipArc_same, flipArc_same]
    exact (show ∀ x : Fin 2, 1 - (1 - x) = x by decide) _
  · rw [flipArc_of_ne _ _ h, flipArc_of_ne _ _ h]

/-- A sum over the two basis elements of an arc with no term at one of them. -/
theorem sum_genFinset_arc {A : Type*} [AddCommMonoid A] (a : Fin m.linkArcs.length)
    (F : FactorGen n (m.kind (.inr (.inl a))) → A) (g : Fin 2) (h : F g = 0) :
    ∑ x ∈ LinkMarking.genFinset n (m.kind (.inr (.inl a))), F x = F (1 - g : Fin 2) := by
  show ∑ x ∈ (Finset.univ : Finset (Fin 2)), F x = _
  rw [Fin.sum_univ_two]
  fin_cases g
  · exact (congrArg (· + F (1 : Fin 2)) h).trans (zero_add _)
  · exact (congrArg (F (0 : Fin 2) + ·) h).trans (add_zero _)

/-- A sign is not zero. -/
theorem paritySign_ne_zero (a : ZMod 2) : paritySign a ≠ 0 := by
  revert a; decide

/-- The Koszul sign of a factor. -/
abbrev factorSign (γ : m.Index n) (r : m.Position) : ℤ :=
  paritySign (∑ s, if m.positionEquiv s < m.positionEquiv r then
    LinkMarking.genParity n (m.kind s) (γ s) else 0)

/-- Flipping an arc does not change the sign of the factor at that arc. -/
theorem factorSign_flipArc (γ : m.Index n) (a : Fin m.linkArcs.length) :
    factorSign (flipArc γ a) (.inr (.inl a)) = factorSign γ (.inr (.inl a)) := by
  classical
  exact congrArg paritySign (m.sum_lt_update n (fun s => LinkMarking.genParity n (m.kind s)) _ γ _)

variable (hA : ArcsInside m Q N) {π : ZMod 2} {h h' q : ℤ} {T : m.Chain n →ₗ[ℚ] m.Chain n}

/-- The degrees at which the image of a basis element lives. -/
theorem degrees_of_mem_support
    (hT : DiscMatching.IsHomogeneous (X := X) (Y := X) ⟨m, m, Q, N⟩ n π h' q T)
    {γ δ : m.Index n} {d : m.MarkVar →₀ ℕ} (hd : d ∈ (T (Finsupp.single γ 1) δ).support) :
    ∑ r, LinkMarking.genParity n (m.kind r) (δ r) =
        ∑ r, LinkMarking.genParity n (m.kind r) (γ r) + π ∧
      ∑ r, LinkMarking.genHeight n (m.kind r) (δ r) =
        ∑ r, LinkMarking.genHeight n (m.kind r) (γ r) + h' ∧
      ∑ r, LinkMarking.genDeg n (m.kind r) (δ r) + 2 * (d.degree : ℕ) =
        ∑ r, LinkMarking.genDeg n (m.kind r) (γ r) + q := by
  classical
  obtain ⟨p₁, p₂, p₃⟩ := m.degrees_indexEquiv n γ
  obtain ⟨q₁, q₂, q₃⟩ := m.degrees_indexEquiv n δ
  rw [← p₁, ← p₂, ← p₃, ← q₁, ← q₂, ← q₃]
  refine hT _ _ _ (Finsupp.single γ 1) (fun η a ha => ?_) δ d hd
  change a ∈ ((Finsupp.single γ (1 : MvPolynomial m.MarkVar ℚ)) η).support at ha
  rw [Finsupp.single_apply] at ha
  split_ifs at ha with e
  · subst e
    obtain rfl : a = 0 := by simpa using ha
    exact ⟨rfl, rfl, by rw [map_zero, Nat.cast_zero, mul_zero, add_zero]; rfl⟩
  · simp at ha

/-- An entry is zero unless the parities fit. -/
theorem apply_eq_zero_of_parity
    (hT : DiscMatching.IsHomogeneous (X := X) (Y := X) ⟨m, m, Q, N⟩ n π h' q T)
    {γ δ : m.Index n} (hne : ∑ r, LinkMarking.genParity n (m.kind r) (δ r) ≠
      ∑ r, LinkMarking.genParity n (m.kind r) (γ r) + π) : T (Finsupp.single γ 1) δ = 0 := by
  rw [← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  exact fun d hd => hne (degrees_of_mem_support hT hd).1

section

variable (hTl : DiscMatching.IsOutsideLinear (X := X) (Y := X) ⟨m, m, Q, N⟩ n π h T)

include hTl

/-- A factor outside adds nothing to the coefficient of the differential of an image. -/
theorem sum_dEntry_apply_outside {γ δ : m.Index n} {r : m.Position} (hr : r ∈ Q r)
    (hag : δ r = γ r) : ∑ x ∈ LinkMarking.genFinset n (m.kind r), m.dEntry n r (δ r) x *
      T (Finsupp.single γ 1) (open Classical in Function.update δ r x) = 0 := by
  classical
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x = δ r
  · rw [hx, dEntry_self, zero_mul]
  · rw [apply_eq_zero hTl hr (by rw [Function.update_self, ← hag]; exact hx), mul_zero]

/-- A factor outside adds nothing to the coefficient of the image of a differential. -/
theorem sum_apply_dEntry_outside {γ δ : m.Index n} {r : m.Position} (hr : r ∈ Q r)
    (hag : δ r = γ r) : ∑ x ∈ LinkMarking.genFinset n (m.kind r), m.dEntry n r x (γ r) *
      T (Finsupp.single (open Classical in Function.update γ r x) 1) δ = 0 := by
  classical
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x = γ r
  · rw [hx, dEntry_self, zero_mul]
  · rw [apply_eq_zero hTl hr (by rw [Function.update_self, hag]; exact fun e => hx e.symm),
      mul_zero]

include hA

/-- The coefficients of the image of the differential of a basis element. -/
theorem apply_factorDifferential (γ δ : m.Index n) :
    T (m.factorDifferential n (Finsupp.single γ 1)) δ =
      ∑ r, factorSign γ r • ∑ x ∈ LinkMarking.genFinset n (m.kind r), m.dEntry n r x (γ r) *
        T (Finsupp.single (open Classical in Function.update γ r x) 1) δ := by
  classical
  rw [m.factorDifferential_single n γ]
  simp only [map_sum, map_zsmul, Finsupp.finsetSum_apply, Finsupp.smul_apply]
  refine Finset.sum_congr rfl fun r _ => congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  conv_lhs => rw [← mul_one (m.dEntry n r x (γ r)), ← smul_eq_mul, ← Finsupp.smul_single]
  rw [map_smul_poly hA hTl, Finsupp.smul_apply, smul_eq_mul]

variable (hd : ∀ v, m.factorDifferential n (T v) = paritySign π • T (m.factorDifferential n v))

include hd

/-- A functional that sees the entries of one arc inside alone, applied to the equation of a
morphism of factorizations, relates two entries. -/
theorem arc_relation {γ δ : m.Index n} (hag : ∀ r, r ∈ Q r → δ r = γ r)
    {a : Fin m.linkArcs.length} {A : Type} [AddCommGroup A] (Λ : MvPolynomial m.MarkVar ℚ →+ A)
    (hΛ : ∀ b, Q (.inr (.inl b)) = none → b ≠ a →
      Λ (m.dEntry n (.inr (.inl b)) (δ (.inr (.inl b))) (1 - (δ (.inr (.inl b)) : Fin 2) : Fin 2) *
          T (Finsupp.single γ 1) (flipArc δ b)) = 0 ∧
        Λ (m.dEntry n (.inr (.inl b)) (1 - (γ (.inr (.inl b)) : Fin 2) : Fin 2)
            (γ (.inr (.inl b))) *
          T (Finsupp.single (flipArc γ b) 1) δ) = 0) :
    factorSign δ (.inr (.inl a)) • Λ (m.dEntry n (.inr (.inl a)) (δ (.inr (.inl a)))
        (1 - (δ (.inr (.inl a)) : Fin 2) : Fin 2) * T (Finsupp.single γ 1) (flipArc δ a)) =
      (paritySign π * factorSign γ (.inr (.inl a))) • Λ (m.dEntry n (.inr (.inl a))
        (1 - (γ (.inr (.inl a)) : Fin 2) : Fin 2) (γ (.inr (.inl a))) *
          T (Finsupp.single (flipArc γ a) 1) δ) := by
  classical
  have e := congrArg Λ (congrArg (fun v : m.Chain n => v δ) (hd (Finsupp.single γ 1)))
  simp only [Finsupp.smul_apply, m.factorDifferential_apply n, apply_factorDifferential hA hTl]
    at e
  rw [map_sum, map_zsmul, map_sum] at e
  have vanish : ∀ r, r ≠ .inr (.inl a) →
      Λ (∑ x ∈ LinkMarking.genFinset n (m.kind r), m.dEntry n r (δ r) x *
        T (Finsupp.single γ 1) (Function.update δ r x)) = 0 ∧
      Λ (∑ x ∈ LinkMarking.genFinset n (m.kind r), m.dEntry n r x (γ r) *
        T (Finsupp.single (Function.update γ r x) 1) δ) = 0 := fun r hr => by
    rcases hA.self_or_none r with h | h
    · rw [sum_dEntry_apply_outside hTl h (hag r h), sum_apply_dEntry_outside hTl h (hag r h)]
      exact ⟨map_zero _, map_zero _⟩
    · obtain ⟨b, rfl⟩ := hA.exists_arc r h
      have hb : b ≠ a := fun e => hr (by rw [e])
      constructor
      · rw [sum_genFinset_arc b _ (δ (.inr (.inl b))) (by rw [dEntry_self, zero_mul])]
        exact (hΛ b h hb).1
      · rw [sum_genFinset_arc b _ (γ (.inr (.inl b))) (by rw [dEntry_self, zero_mul])]
        exact (hΛ b h hb).2
  refine ((Eq.trans ?_ e).trans (congrArg (paritySign π • ·) ?_)).trans (smul_smul _ _ _)
  · refine (Eq.trans (Fintype.sum_eq_single (Sum.inr (Sum.inl a) : m.Position) fun r hr => ?_)
      ?_).symm
    · rw [map_zsmul, (vanish r hr).1, smul_zero]
    · rw [map_zsmul, sum_genFinset_arc a _ (δ (.inr (.inl a))) (by rw [dEntry_self, zero_mul])]
      rfl
  · refine (Fintype.sum_eq_single (Sum.inr (Sum.inl a) : m.Position) fun r hr => ?_).trans ?_
    · rw [map_zsmul, (vanish r hr).2, smul_zero]
    · rw [map_zsmul, sum_genFinset_arc a _ (γ (.inr (.inl a))) (by rw [dEntry_self, zero_mul])]
      rfl

/-- The relation that the difference, or for `n = 1` the sum, of the linear terms of an arc
gives between two constant terms. -/
theorem arcTerm_relation (hn : 0 < n) {γ δ : m.Index n} (hag : ∀ r, r ∈ Q r → δ r = γ r)
    {a : Fin m.linkArcs.length} {s : ℚ}
    (hs : ∀ b, Q (.inr (.inl b)) = none → b ≠ a → ∀ i j : Fin 2,
      arcTerm m s a (m.dEntry n (.inr (.inl b)) i j) = 0) :
    factorSign δ (.inr (.inl a)) • (arcTerm m s a (m.dEntry n (.inr (.inl a)) (δ (.inr (.inl a)))
        (1 - (δ (.inr (.inl a)) : Fin 2) : Fin 2)) *
          constantCoeff (T (Finsupp.single γ 1) (flipArc δ a))) =
      (paritySign π * factorSign γ (.inr (.inl a))) • (arcTerm m s a
        (m.dEntry n (.inr (.inl a)) (1 - (γ (.inr (.inl a)) : Fin 2) : Fin 2) (γ (.inr (.inl a)))) *
          constantCoeff (T (Finsupp.single (flipArc γ a) 1) δ)) := by
  have e := arc_relation hA hTl hd hag (a := a) (arcTerm m s a) fun b hb hne => by
    simp only [linearTerm_mul _ _ _ (constantCoeff_dEntry hn _ _ _)]
    exact ⟨mul_eq_zero_of_left (hs b hb hne _ _) _, mul_eq_zero_of_left (hs b hb hne _ _) _⟩
  rwa [linearTerm_mul _ _ _ (constantCoeff_dEntry hn _ _ _),
    linearTerm_mul _ _ _ (constantCoeff_dEntry hn _ _ _)] at e

/-- A constant term vanishes when the source has `1` and the target the odd generator on an arc
inside. -/
theorem constantCoeff_eq_zero_up (hn : 0 < n) {γ δ : m.Index n}
    (hag : ∀ r, r ∈ Q r → δ r = γ r) {a : Fin m.linkArcs.length}
    (ha : Q (.inr (.inl a)) = none) (hγ : γ (.inr (.inl a)) = (0 : Fin 2))
    (hδ : δ (.inr (.inl a)) = (1 : Fin 2)) :
    constantCoeff (T (Finsupp.single γ 1) δ) = 0 := by
  have hag' : ∀ r, r ∈ Q r → flipArc δ a r = γ r := fun r hr => by
    rw [flipArc_of_ne _ _ fun e => ?_, hag r hr]
    subst e
    rw [ha] at hr
    cases hr
  have e := arcTerm_relation hA hTl hd hn hag' (a := a) (s := (-1)) fun b hb hne i j => by
    revert i j
    simp only [Fin.forall_fin_two]
    exact ⟨⟨by rw [dEntry_self, map_zero], by rw [arcTerm_dEntry_up hA ha hb, if_neg hne]⟩,
      arcTerm_dEntry_down hA hn ha hb, by rw [dEntry_self, map_zero]⟩
  rw [flipArc_flipArc, flipArc_same, hγ, hδ] at e
  erw [show ((1 : Fin 2) - 1) = 0 from rfl, show ((1 : Fin 2) - 0) = 1 from rfl,
    arcTerm_dEntry_up hA ha ha, arcTerm_dEntry_down hA hn ha ha] at e
  simp at e
  rcases e with e | e
  · exact absurd e (paritySign_ne_zero _)
  · exact e

/-- For `n = 1` a constant term vanishes also the other way round. -/
theorem constantCoeff_eq_zero_down (hn : n = 1) {γ δ : m.Index n}
    (hag : ∀ r, r ∈ Q r → δ r = γ r) {a : Fin m.linkArcs.length}
    (ha : Q (.inr (.inl a)) = none) (hγ : γ (.inr (.inl a)) = (1 : Fin 2))
    (hδ : δ (.inr (.inl a)) = (0 : Fin 2)) :
    constantCoeff (T (Finsupp.single γ 1) δ) = 0 := by
  subst hn
  have hag' : ∀ r, r ∈ Q r → flipArc δ a r = γ r := fun r hr => by
    rw [flipArc_of_ne _ _ fun e => ?_, hag r hr]
    subst e
    rw [ha] at hr
    cases hr
  have e := arcTerm_relation hA hTl hd one_pos hag' (a := a) (s := 1) fun b hb hne i j => by
    revert i j
    simp only [Fin.forall_fin_two]
    exact ⟨⟨by rw [dEntry_self, map_zero], (arcTerm_one_dEntry hA ha hb).1⟩,
      by rw [(arcTerm_one_dEntry hA ha hb).2, if_neg hne], by rw [dEntry_self, map_zero]⟩
  rw [flipArc_flipArc, flipArc_same, hγ, hδ] at e
  erw [show ((1 : Fin 2) - 1) = 0 from rfl, show ((1 : Fin 2) - 0) = 1 from rfl,
    (arcTerm_one_dEntry hA ha ha).1, (arcTerm_one_dEntry hA ha ha).2] at e
  simp at e
  rcases e with e | e
  · exact absurd e (paritySign_ne_zero _)
  · exact e

variable (hh : DiscMatching.IsHomogeneous (X := X) (Y := X) ⟨m, m, Q, N⟩ n π h' 0 T)

include hh

/-- The constant terms off the diagonal vanish. -/
theorem constantCoeff_eq_zero_of_ne (hn : 0 < n) {γ δ : m.Index n} (hne : δ ≠ γ) :
    constantCoeff (T (Finsupp.single γ 1) δ) = 0 := by
  by_contra h0
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hne
  have hag : ∀ r, r ∈ Q r → δ r = γ r := fun r hr => by
    by_contra he
    exact h0 (by rw [apply_eq_zero hTl hr he, map_zero])
  have hin : ∀ r, δ r ≠ γ r → Q r = none := fun r hr =>
    (hA.self_or_none r).resolve_left fun h => hr (hag r h)
  have hup : ∀ r, δ r ≠ γ r → ∃ a, r = .inr (.inl a) ∧ γ (.inr (.inl a)) = (1 : Fin 2) ∧
      δ (.inr (.inl a)) = (0 : Fin 2) := fun r hr => by
    obtain ⟨a, rfl⟩ := hA.exists_arc r (hin r hr)
    refine ⟨a, rfl, ?_⟩
    rcases (show ∀ x y : Fin 2, y ≠ x → (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) by decide)
      (γ (.inr (.inl a))) (δ (.inr (.inl a))) hr with ⟨h₁, h₂⟩ | h
    · exact absurd (constantCoeff_eq_zero_up hA hTl hd hn hag (hin _ hr) h₁ h₂) h0
    · exact h
  obtain rfl | hn2 : n = 1 ∨ 2 ≤ n := by omega
  · obtain ⟨a, rfl, h₁, h₂⟩ := hup r hr
    exact h0 (constantCoeff_eq_zero_down hA hTl hd rfl hag (hin _ hr) h₁ h₂)
  · rw [constantCoeff_eq] at h0
    obtain ⟨-, -, hdeg⟩ := degrees_of_mem_support hh (MvPolynomial.mem_support_iff.2 h0)
    rw [map_zero, Nat.cast_zero, mul_zero, add_zero, add_zero] at hdeg
    refine absurd hdeg (ne_of_gt (Finset.sum_lt_sum (fun s _ => ?_) ⟨r, Finset.mem_univ r, ?_⟩))
    · by_cases hs : δ s = γ s
      · rw [hs]
      · obtain ⟨a, rfl, h₁, h₂⟩ := hup s hs
        rw [h₁, h₂]
        show ((if (1 : Fin 2) = 0 then 0 else (n : ℤ) + 1 - 2 * n) ≤
          if (0 : Fin 2) = 0 then 0 else (n : ℤ) + 1 - 2 * n)
        simp; omega
    · obtain ⟨a, rfl, h₁, h₂⟩ := hup r hr
      rw [h₁, h₂]
      show ((if (1 : Fin 2) = 0 then 0 else (n : ℤ) + 1 - 2 * n) <
          if (0 : Fin 2) = 0 then 0 else (n : ℤ) + 1 - 2 * n)
      simp; omega

omit hA hd hTl in
/-- The entries of degree zero are numbers. -/
theorem eq_C_of_genDeg_le {γ δ : m.Index n}
    (hle : ∑ r, LinkMarking.genDeg n (m.kind r) (γ r) ≤
      ∑ r, LinkMarking.genDeg n (m.kind r) (δ r)) :
    T (Finsupp.single γ 1) δ = C (constantCoeff (T (Finsupp.single γ 1) δ)) := by
  classical
  refine MvPolynomial.ext _ _ fun d => ?_
  rw [coeff_C, constantCoeff_eq]
  split_ifs with h0
  · rw [← h0]
  · by_contra hne
    obtain ⟨-, -, h3⟩ := degrees_of_mem_support hh (MvPolynomial.mem_support_iff.2 hne)
    have : d.degree = 0 := by omega
    exact h0 ((Finsupp.degree_eq_zero_iff d).1 this).symm

omit hA hd hTl in
/-- The constant terms on the diagonal of an odd map vanish. -/
theorem apply_self_eq_zero (hπ : π ≠ 0) (γ : m.Index n) : T (Finsupp.single γ 1) γ = 0 :=
  apply_eq_zero_of_parity hh fun e => hπ (by simpa using e)

omit hh in
/-- Exchanging an arc inside does not change a constant term on the diagonal of an even map. -/
theorem constantCoeff_self_flipArc (hn : 0 < n) (hπ : π = 0) (γ : m.Index n)
    {a : Fin m.linkArcs.length} (ha : Q (.inr (.inl a)) = none) :
    constantCoeff (T (Finsupp.single (flipArc γ a) 1) (flipArc γ a)) =
      constantCoeff (T (Finsupp.single γ 1) γ) := by
  suffices H : ∀ γ : m.Index n, γ (.inr (.inl a)) = (1 : Fin 2) →
      constantCoeff (T (Finsupp.single (flipArc γ a) 1) (flipArc γ a)) =
        constantCoeff (T (Finsupp.single γ 1) γ) by
    rcases (show ∀ x : Fin 2, x = 0 ∨ x = 1 by decide) (γ (.inr (.inl a))) with h | h
    · have e := H (flipArc γ a) (by rw [flipArc_same, h]; rfl)
      rw [flipArc_flipArc] at e
      exact e.symm
    · exact H γ h
  intro γ hγ
  have hag : ∀ r, r ∈ Q r → flipArc γ a r = γ r := fun r hr =>
    flipArc_of_ne _ _ fun e => by subst e; rw [ha] at hr; cases hr
  have e := arcTerm_relation hA hTl hd hn hag (a := a) (s := (-1)) fun b hb hne i j => by
    revert i j
    simp only [Fin.forall_fin_two]
    exact ⟨⟨by rw [dEntry_self, map_zero], by rw [arcTerm_dEntry_up hA ha hb, if_neg hne]⟩,
      arcTerm_dEntry_down hA hn ha hb, by rw [dEntry_self, map_zero]⟩
  rw [flipArc_flipArc, flipArc_same, hγ, factorSign_flipArc,
    hπ] at e
  erw [show ((1 : Fin 2) - 1) = 0 from rfl, show ((1 : Fin 2) - 0) = 1 from rfl,
    arcTerm_dEntry_up hA ha ha] at e
  simp [paritySign_ne_zero, show paritySign (0 : ZMod 2) = 1 from rfl] at e
  exact e.symm

end

/-- A basis element exists. -/
theorem nonempty_index (hn : 0 < n) : Nonempty (m.Index n) :=
  ⟨fun r => match r with
    | .inl _ => ((false, .inl 0) : Bool × (Fin 2 ⊕ Fin 2))
    | .inr (.inl _) => (0 : Fin 2)
    | .inr (.inr _) => (⟨0, hn⟩ : Fin n)⟩

/-- An exchange outside the disc does not change a diagonal entry of an even map. -/
theorem apply_self_update
    (hTl : DiscMatching.IsOutsideLinear (X := X) (Y := X) ⟨m, m, Q, N⟩ n 0 0 T) (γ : m.Index n)
    {r : m.Position} (hr : r ∈ Q r) (b : FactorGen n (m.kind r)) :
    T (Finsupp.single (open Classical in Function.update γ r b) 1)
        (open Classical in Function.update γ r b) =
      T (Finsupp.single γ 1) γ := by
  classical
  set γ' := Function.update γ r b with hγ'
  set s := m.passSign n r γ (LinkMarking.genParity n (m.kind r) (γ r) +
      LinkMarking.genParity n (m.kind r) b)
    (LinkMarking.genHeight n (m.kind r) b - LinkMarking.genHeight n (m.kind r) (γ r)) with hsdef
  have e := hTl.2 r r hr rfl (γ r) b (Finsupp.single γ 1)
  change T (m.replaceGen n r (γ r) b (Finsupp.single γ 1)) =
    _ • m.replaceGen n r (γ r) b (T (Finsupp.single γ 1)) at e
  rw [zero_mul, zero_mul, show paritySign (0 : ZMod 2) = 1 from rfl, Int.negOnePow_zero,
    Units.val_one, one_mul, one_smul] at e
  have hsingle : m.replaceGen n r (γ r) b (Finsupp.single γ 1) = s • Finsupp.single γ' 1 := by
    rw [LinkMarking.replaceGen, Finsupp.linearCombination_single, if_pos rfl, one_smul]
  rw [hsingle, map_zsmul] at e
  have e' := DFunLike.congr_fun e γ'
  have hback : Function.update γ' r (γ r) = γ := by
    rw [hγ', Function.update_idem, Function.update_eq_self]
  rw [Finsupp.smul_apply, LinkMarking.replaceGen_apply, if_pos (Function.update_self _ _ _),
    hback, hγ', LinkMarking.passSign_update, ← hγ', ← hsdef] at e'
  have hu : IsUnit s := by
    rw [hsdef, LinkMarking.passSign]
    refine IsUnit.mul ?_ (Units.isUnit _)
    rcases DiscMatching.paritySign_eq_one_or (((LinkMarking.genParity n (m.kind r) (γ r) +
      LinkMarking.genParity n (m.kind r) b)) * ∑ t, if m.positionEquiv t < m.positionEquiv r then
        LinkMarking.genParity n (m.kind t) (γ t) else 0) with h | h <;> rw [h] <;> simp
  exact hu.smul_left_cancel.1 e'

include hA

/-- The constant terms of a morphism of complexes inside the disc form a multiple of the
identity, zero if it is odd. -/
theorem exists_constantCoeff_eq (hn : 0 < n)
    (hT : DiscMatching.IsInsideMap (X := X) (Y := X) ⟨m, m, Q, N⟩ n π 0 0 T) :
    ∃ c : ℚ, (π ≠ 0 → c = 0) ∧ ∀ γ δ, constantCoeff (T (Finsupp.single γ 1) δ) =
      open Classical in if δ = γ then c else 0 := by
  classical
  obtain ⟨hTl, hh, hd, -⟩ := DiscMatching.isInsideMap_zero_iff.1 hT
  by_cases hπ : π = 0
  · obtain ⟨γ₀⟩ := nonempty_index (m := m) hn
    refine ⟨constantCoeff (T (Finsupp.single γ₀ 1) γ₀), fun h => absurd hπ h, fun γ δ => ?_⟩
    split_ifs with hδ
    · subst hδ
      suffices H : ∀ (S : Finset m.Position) (γ : m.Index n), (∀ r ∉ S, γ r = γ₀ r) →
          constantCoeff (T (Finsupp.single γ 1) γ) =
            constantCoeff (T (Finsupp.single γ₀ 1) γ₀) from
        H Finset.univ δ fun r hr => absurd (Finset.mem_univ r) hr
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro γ h
        obtain rfl : γ = γ₀ := funext fun r => h r (Finset.notMem_empty r)
        rfl
      | insert r S hrS ih =>
        intro γ h
        have h' : ∀ r' ∉ S, Function.update γ r (γ₀ r) r' = γ₀ r' := fun r' hr' => by
          by_cases e : r' = r
          · subst e; rw [Function.update_self]
          · rw [Function.update_of_ne e, h r' (by simp [hr', e])]
        rw [← ih _ h']
        rcases hA.self_or_none r with hr | hr
        · subst hπ
          rw [apply_self_update hTl γ hr]
        · obtain ⟨a, rfl⟩ := hA.exists_arc r hr
          by_cases hg : γ (.inr (.inl a)) = γ₀ (.inr (.inl a))
          · rw [← hg, Function.update_eq_self]
          · rw [← constantCoeff_self_flipArc hA hTl hd hn hπ γ hr, flipArc,
              (show ∀ x y : Fin 2, x ≠ y → 1 - x = y by decide) _ _ hg]
    · exact constantCoeff_eq_zero_of_ne hA hTl hd hh hn hδ
  · refine ⟨0, fun _ => rfl, fun γ δ => ?_⟩
    rw [ite_self]
    by_cases hδ : δ = γ
    · rw [hδ, apply_self_eq_zero hh hπ, map_zero]
    · exact constantCoeff_eq_zero_of_ne hA hTl hd hh hn hδ

omit hA in
/-- A sum over the factors after an exchange on an arc. -/
theorem sum_flipArc {A : Type*} [AddCommGroup A] (F : ∀ r, FactorGen n (m.kind r) → A)
    (γ : m.Index n) (a : Fin m.linkArcs.length) :
    ∑ r, F r (flipArc γ a r) = ∑ r, F r (γ r) +
      (F (.inr (.inl a)) (1 - (γ (.inr (.inl a)) : Fin 2) : Fin 2) -
        F (.inr (.inl a)) (γ (.inr (.inl a)))) := by
  classical
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
    Fintype.sum_eq_single (.inr (.inl a) : m.Position) fun r hr => by
      rw [flipArc_of_ne _ _ hr, sub_self], flipArc_same]

omit hA in
/-- The degree of the two basis elements of an arc. -/
theorem genDeg_arc (a : Fin m.linkArcs.length) :
    LinkMarking.genDeg n (m.kind (.inr (.inl a))) (0 : Fin 2) = 0 ∧
      LinkMarking.genDeg n (m.kind (.inr (.inl a))) (1 : Fin 2) = 1 - (n : ℤ) :=
  ⟨rfl, (show ((n : ℤ) + 1 - 2 * n) = 1 - n by ring)⟩

/-- With at most two arcs inside, a morphism of complexes inside the disc is a rational multiple
of the identity, given the constant terms of a nonzero multiple. -/
theorem eq_smul_id (hn : 0 < n)
    (h2 : ∀ r s t, Q r = none → Q s = none → Q t = none → r = s ∨ r = t ∨ s = t)
    (hT : DiscMatching.IsInsideMap (X := X) (Y := X) ⟨m, m, Q, N⟩ n 0 0 0 T) {c : ℚ}
    (hc : ∀ γ δ, constantCoeff (T (Finsupp.single γ 1) δ) =
      open Classical in if δ = γ then c else 0) : T = c • LinearMap.id := by
  classical
  obtain ⟨hTl, hh, hd, -⟩ := DiscMatching.isInsideMap_zero_iff.1 hT
  have hzero : ∀ γ δ, δ ≠ γ → ∑ r, LinkMarking.genDeg n (m.kind r) (γ r) ≤
      ∑ r, LinkMarking.genDeg n (m.kind r) (δ r) → T (Finsupp.single γ 1) δ = 0 :=
    fun γ δ hne hle => by rw [eq_C_of_genDeg_le hh hle, hc, if_neg hne, map_zero]
  have hdiag : ∀ γ, T (Finsupp.single γ 1) γ = C c := fun γ => by
    rw [eq_C_of_genDeg_le hh le_rfl, hc, if_pos rfl]
  set S := T - c • LinearMap.id with hS
  have hSv : ∀ γ δ, S (Finsupp.single γ 1) δ =
      T (Finsupp.single γ 1) δ - c • Finsupp.single γ (1 : MvPolynomial m.MarkVar ℚ) δ :=
    fun γ δ => by rw [hS]; rfl
  have hSdiag : ∀ γ, S (Finsupp.single γ 1) γ = 0 := fun γ => by
    rw [hSv, hdiag, Finsupp.single_eq_same, smul_eq_C_mul, mul_one, sub_self]
  have hSoff : ∀ γ δ, δ ≠ γ → S (Finsupp.single γ 1) δ = T (Finsupp.single γ 1) δ :=
    fun γ δ hne => by rw [hSv, Finsupp.single_eq_of_ne hne, smul_zero, sub_zero]
  have hSl : DiscMatching.IsOutsideLinear (X := X) (Y := X) ⟨m, m, Q, N⟩ n 0 0 S := by
    refine ⟨fun x x' hx v => ?_, fun r r' hr e g g' v => ?_⟩
    · obtain rfl : x = x' := Option.some.inj ((hA.marks_self x).symm.trans hx)
      rw [hS, LinearMap.sub_apply, LinearMap.sub_apply, hTl.1 x x (hA.marks_self x) v,
        LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.id_apply,
        smul_sub, smul_comm c]
    · obtain rfl : r = r' := by
        rcases hA.self_or_none r with h | h
        · exact Option.some.inj (h.symm.trans hr)
        · rw [h] at hr; cases hr
      have hT' := hTl.2 r r hr e g g' v
      simp only [zero_mul, show paritySign (0 : ZMod 2) = 1 from rfl, Int.negOnePow_zero,
        Units.val_one, one_mul, one_smul] at hT' ⊢
      rw [hS, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, LinearMap.id_apply, LinearMap.id_apply, hT', map_sub,
        LinearMap.map_smul_of_tower]
  have hSd : ∀ v, m.factorDifferential n (S v) =
      paritySign 0 • S (m.factorDifferential n v) := fun v => by
    rw [hS, LinearMap.sub_apply, LinearMap.sub_apply, map_sub, LinearMap.smul_apply,
      LinearMap.smul_apply, LinearMap.id_apply, LinearMap.id_apply, LinearMap.map_smul_of_tower,
      show paritySign (0 : ZMod 2) = 1 from rfl, one_smul]
    exact congrArg (· - _) ((hd v).trans (one_smul ℤ _))
  have hoff : ∀ γ δ, δ ≠ γ → T (Finsupp.single γ 1) δ = 0 := fun γ δ hne => by
    by_contra h0
    have hag : ∀ r, r ∈ Q r → δ r = γ r := fun r hr => by
      by_contra he
      exact h0 (apply_eq_zero hTl hr he)
    have hlt : ∑ r, LinkMarking.genDeg n (m.kind r) (δ r) <
        ∑ r, LinkMarking.genDeg n (m.kind r) (γ r) := not_le.1 fun h => h0 (hzero γ δ hne h)
    have hin : ∀ r, δ r ≠ γ r → ∃ a, r = .inr (.inl a) ∧ Q r = none := fun r hr => by
      have h := (hA.self_or_none r).resolve_left fun h => hr (hag r h)
      obtain ⟨a, rfl⟩ := hA.exists_arc r h
      exact ⟨a, rfl, h⟩
    have hf : ∀ x y : Fin 2, x ≠ y → x = 1 - y := by decide
    obtain ⟨r, hr⟩ := Function.ne_iff.1 hne
    obtain ⟨a, rfl, ha⟩ := hin r hr
    obtain ⟨t, ht, hta⟩ : ∃ t, δ t ≠ γ t ∧ t ≠ .inr (.inl a) := by
      by_contra! hcon
      have e : δ = flipArc γ a := funext fun t => by
        by_cases h : t = .inr (.inl a)
        · subst h; rw [flipArc_same]; exact hf _ _ hr
        · rw [flipArc_of_ne _ _ h]; by_contra h'; exact h (hcon t h')
      refine h0 (apply_eq_zero_of_parity hh ?_)
      rw [e, sum_flipArc (fun r g => LinkMarking.genParity n (m.kind r) g), add_zero, ne_eq,
        add_eq_left]
      exact (show ∀ x : Fin 2, (((1 - x : Fin 2) : ℕ) : ZMod 2) - ((x : ℕ) : ZMod 2) ≠ 0 by
        decide) _
    obtain ⟨b, rfl, hb⟩ := hin t ht
    have hba : b ≠ a := fun e => hta (by rw [e])
    have eδ : δ = flipArc (flipArc γ a) b := funext fun u => by
      by_cases hub : u = .inr (.inl b)
      · subst hub; rw [flipArc_same, flipArc_of_ne _ _ hta]; exact hf _ _ ht
      · rw [flipArc_of_ne _ _ hub]
        by_cases hua : u = .inr (.inl a)
        · subst hua; rw [flipArc_same]; exact hf _ _ hr
        · rw [flipArc_of_ne _ _ hua]
          by_contra hu
          obtain ⟨v, rfl, hv⟩ := hin u hu
          rcases h2 _ _ _ hv ha hb with e | e | e
          exacts [hua e, hub e, hta e.symm]
    have hsum : ∀ η : m.Index n, ∀ u, ∑ r, LinkMarking.genDeg n (m.kind r) (flipArc η u r) = _ :=
      fun η u => sum_flipArc (fun r g => LinkMarking.genDeg n (m.kind r) g) η u
    have hdiff : ∀ (u : Fin m.linkArcs.length) (x : Fin 2),
        LinkMarking.genDeg n (m.kind (.inr (.inl u))) (1 - x : Fin 2) -
          LinkMarking.genDeg n (m.kind (.inr (.inl u))) x =
            if x = 0 then 1 - (n : ℤ) else (n : ℤ) - 1 := fun u x => by
      obtain ⟨u₀, u₁⟩ := genDeg_arc (m := m) (n := n) u
      rcases (show ∀ x : Fin 2, x = 0 ∨ x = 1 by decide) x with rfl | rfl
      · erw [u₀, u₁]; simp
      · erw [u₀, u₁]; simp
    obtain ⟨hga, hgb⟩ : γ (.inr (.inl a)) = (0 : Fin 2) ∧ γ (.inr (.inl b)) = (0 : Fin 2) := by
      rw [eδ, hsum, hsum, flipArc_of_ne _ _ hta] at hlt
      rw [hdiff, hdiff] at hlt
      rcases (show ∀ x : Fin 2, x = 0 ∨ x = 1 by decide) (γ (.inr (.inl a))) with h | h <;>
        rcases (show ∀ x : Fin 2, x = 0 ∨ x = 1 by decide) (γ (.inr (.inl b))) with h' | h' <;>
        rw [h, h'] at hlt <;> simp at hlt <;> first | exact ⟨h, h'⟩ | omega
    have hfa : δ (.inr (.inl a)) = (1 : Fin 2) := by
      rw [eδ, flipArc_of_ne _ _ hta.symm, flipArc_same, hga]; rfl
    -- the equation at `δ` with the arc `a` exchanged back
    have hδa : flipArc δ a = flipArc γ b := funext fun u => by
      by_cases hua : u = .inr (.inl a)
      · subst hua; rw [flipArc_same, hfa, flipArc_of_ne _ _ hta.symm, hga]; rfl
      · by_cases hub : u = .inr (.inl b)
        · subst hub; rw [flipArc_of_ne _ _ hua, eδ, flipArc_same, flipArc_same,
            flipArc_of_ne _ _ hua]
        · rw [flipArc_of_ne _ _ hua, eδ, flipArc_of_ne _ _ hub, flipArc_of_ne _ _ hua,
            flipArc_of_ne _ _ hub]
    have hab : flipArc γ b ≠ flipArc γ a := fun e => by
      have := congrFun e (.inr (.inl a))
      rw [flipArc_of_ne _ _ hta.symm, flipArc_same, hga] at this
      exact absurd this (show (0 : Fin 2) ≠ 1 by decide)
    have hag' : ∀ r, r ∈ Q r → flipArc γ b r = γ r := fun r hr =>
      flipArc_of_ne _ _ fun e => by subst e; rw [hb] at hr; cases hr
    have hsame : ∑ r, LinkMarking.genDeg n (m.kind r) (flipArc γ a r) =
        ∑ r, LinkMarking.genDeg n (m.kind r) (flipArc γ b r) := by
      rw [hsum, hsum, hga, hgb]
    have hra : T (Finsupp.single (flipArc γ a) 1) (flipArc γ b) = 0 :=
      hzero _ _ hab hsame.le
    have e := arc_relation hA hSl hSd hag' (a := a) (AddMonoidHom.id _) fun u hu hua => by
      have hub : u = b := by
        rcases h2 _ _ _ hu ha hb with e | e | e
        · exact absurd (Sum.inl_injective (Sum.inr_injective e)) hua
        · exact Sum.inl_injective (Sum.inr_injective e)
        · exact absurd e.symm hta
      subst hub
      simp only [AddMonoidHom.id_apply, flipArc_flipArc, hSdiag, mul_zero, and_self]
    rw [AddMonoidHom.id_apply, AddMonoidHom.id_apply, hSoff _ _ hab, hra, mul_zero, smul_zero,
      ← hδa, flipArc_flipArc, flipArc_same, hfa, hSoff _ _ hne] at e
    rw [smul_eq_zero_iff_right (paritySign_ne_zero _)] at e
    rcases mul_eq_zero.1 e with e | e
    · have := congrArg (arcTerm m (-1) a) e
      erw [map_zero, arcTerm_dEntry_up hA ha ha] at this
      simp at this
    · exact h0 e
  refine Finsupp.lhom_ext fun γ p => ?_
  rw [← mul_one p, ← smul_eq_mul, ← Finsupp.smul_single, map_smul_poly hA hTl]
  ext1 δ
  by_cases hδ : δ = γ
  · subst hδ
    rw [Finsupp.smul_apply, hdiag, LinearMap.smul_apply, LinearMap.id_apply, Finsupp.smul_apply,
      Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one, smul_eq_C_mul,
      mul_comm]
  · rw [Finsupp.smul_apply, hoff γ δ hδ, LinearMap.smul_apply, LinearMap.id_apply,
      Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne hδ]
    simp

/-- A null homotopic even endomorphism inside the disc has no constant terms on the diagonal.
In particular it is not the identity. -/
theorem constantCoeff_eq_zero_of_isNullHomotopic (hn : 0 < n)
    (hT : DiscMatching.IsNullHomotopic (X := X) (Y := X) ⟨m, m, Q, N⟩ n 0 T) (γ : m.Index n) :
    constantCoeff (T (Finsupp.single γ 1) γ) = 0 := by
  classical
  obtain ⟨η, K, hη, hηh, -, hK, -, hrep⟩ := hT
  have hη₀ : ∀ v, η v = 0 := fun v => Finsupp.ext fun δ => by
    rw [apply_eq_sum hA hη, Finsupp.zero_apply]
    refine Finset.sum_eq_zero fun μ _ => mul_eq_zero_of_right _ ?_
    by_contra h0
    obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.2 h0
    have hheight := (degrees_of_mem_support hηh hd).2.1
    rw [Fintype.sum_congr (fun r => LinkMarking.genHeight n (m.kind r) (δ r))
      (fun r => LinkMarking.genHeight n (m.kind r) (μ r)) fun r => ?_] at hheight
    · omega
    · rcases hA.self_or_none r with h | h
      · by_cases he : δ r = μ r
        · rw [he]
        · exact absurd (apply_eq_zero hη h he) h0
      · obtain ⟨a, rfl⟩ := hA.exists_arc r h
        rfl
  rw [hrep, hη₀, hη₀, map_zero, add_zero, zero_add, show paritySign (0 : ZMod 2) = 1 from rfl,
    one_smul, Finsupp.add_apply, m.factorDifferential_apply n, apply_factorDifferential hA hK,
    map_add, map_sum, map_sum, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
  all_goals
    intro r _
    rcases hA.self_or_none r with h | h
    · simp [sum_dEntry_apply_outside hK h rfl, sum_apply_dEntry_outside hK h rfl]
    · obtain ⟨a, rfl⟩ := hA.exists_arc r h
      rw [map_zsmul, map_sum]
      refine (congrArg _ (Finset.sum_eq_zero fun x _ => ?_)).trans (smul_zero _)
      rw [map_mul, constantCoeff_dEntry hn, zero_mul]

end ArcsInside

end KhovanovRozansky
