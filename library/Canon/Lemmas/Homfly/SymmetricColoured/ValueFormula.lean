/-
The satellite values of symmetric colours as the coloured sum.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.ColouredSumGrowth
import Canon.Lemmas.Homfly.SymmetricColoured.ModelTrace
import Canon.Lemmas.Homfly.SymmetricColoured.SatelliteValue
import Canon.Lemmas.QuantumInvariant.UnknotValue
import Canon.Lemmas.RootSystem.TypeAForm

/-!
# One formula for the values of the symmetric colours

The braiding on monomials, the weight traces and `colourDim` commute with specialisation at
parameters that are not roots of unity.  A knot of framing zero presented by a word of writhe
zero has, for the row of `r` cells, the satellite value `colouredSum q a r` of the word, as both
sides give the invariant of `sl_N` at `a = q ^ N` for every `N`.  For the unknot this is
`symmetricUnknotValue r`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.specialises_colouredSum`;
* `Homfly.SymColour.isSatelliteValue_eq_colouredSum`;
* `Homfly.SymColour.colouredSum_nil`, `Homfly.SymColour.colourDim_eq_symmetricUnknotValue`.
-/

noncomputable section

open MvPolynomial QuantumGroup QuantumInvariant Finset
open scoped Manifold

namespace Homfly.SymColour

section Specialisation

variable {L : Type*} [Field L] [Algebra ℚ L] {φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] L}

/-- The coefficients of a finitely supported function have the coefficients of another as
values. -/
def SpecialisesAll {α : Type*} (φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] L) (S : α →₀ AQField)
    (S' : α →₀ L) : Prop :=
  ∀ p, Specialises φ (S p) (S' p)

namespace SpecialisesAll

variable {α β : Type*} {S T : α →₀ AQField} {S' T' : α →₀ L}

/-- A multiple. -/
theorem smul {c : AQField} {c' : L} (hc : Specialises φ c c') (h : SpecialisesAll φ S S') :
    SpecialisesAll φ (c • S) (c' • S') :=
  fun p => hc.mul (h p)

/-- A difference. -/
theorem sub (h : SpecialisesAll φ S S') (h' : SpecialisesAll φ T T') :
    SpecialisesAll φ (S - T) (S' - T') :=
  fun p => (h p).sub (h' p)

/-- A sum. -/
theorem add (h : SpecialisesAll φ S S') (h' : SpecialisesAll φ T T') :
    SpecialisesAll φ (S + T) (S' + T') :=
  fun p => (h p).add (h' p)

/-- A single coefficient. -/
theorem single (a : α) {c : AQField} {c' : L} (hc : Specialises φ c c') :
    SpecialisesAll φ (Finsupp.single a c) (Finsupp.single a c') := fun p => by
  classical
  rw [Finsupp.single_apply, Finsupp.single_apply]
  split_ifs
  exacts [hc, Specialises.zero]

/-- A linear combination. -/
theorem linearCombination {f : α → β →₀ AQField} {f' : α → β →₀ L}
    (hf : ∀ i, SpecialisesAll φ (f i) (f' i)) (h : SpecialisesAll φ S S') :
    SpecialisesAll φ (Finsupp.linearCombination AQField f S)
      (Finsupp.linearCombination L f' S') := by
  classical
  intro p
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset S (subset_union_left (s₂ := S'.support)) _ fun _ _ => by simp,
    Finsupp.sum_of_support_subset S' (subset_union_right (s₁ := S.support)) _ fun _ _ => by simp,
    Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  exact Specialises.sum _ fun i _ => (h i).mul (hf i p)

/-- A function of the places. -/
theorem mapDomain (g : α → β) (h : SpecialisesAll φ S S') :
    SpecialisesAll φ (Finsupp.mapDomain g S) (Finsupp.mapDomain g S') := by
  classical
  intro p
  rw [Finsupp.mapDomain, Finsupp.mapDomain,
    Finsupp.sum_of_support_subset S (subset_union_left (s₂ := S'.support)) _ fun _ _ => by simp,
    Finsupp.sum_of_support_subset S' (subset_union_right (s₁ := S.support)) _ fun _ _ => by simp,
    Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  refine Specialises.sum _ fun i _ => ?_
  rw [Finsupp.single_apply, Finsupp.single_apply]
  split_ifs
  exacts [h i, Specialises.zero]

end SpecialisesAll

variable {v a : AQFieldˣ} {v' a' : Lˣ}

/-- The value of an integer power of a unit. -/
theorem specialises_val_zpow (h : Specialises φ (v : AQField) (v' : L)) (m : ℤ) :
    Specialises φ ((v ^ m : AQFieldˣ) : AQField) ((v' ^ m : Lˣ) : L) := by
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
  exact h.zpow v'.ne_zero m

/-- The value of a quantum integer. -/
theorem specialises_qInt (h : Specialises φ (v : AQField) (v' : L)) (hv : ¬ IsOfFinOrder v')
    (m : ℤ) : Specialises φ (qInt v m) (qInt v' m) := by
  refine ((specialises_val_zpow h m).sub (specialises_val_zpow h (-m))).div (h.sub ?_)
    (sub_inv_ne_zero hv)
  simpa using specialises_val_zpow h (-1)

/-- The value of a shifted quantum integer. -/
theorem specialises_shiftedQInt (h : Specialises φ (v : AQField) (v' : L))
    (ha : Specialises φ (a : AQField) (a' : L)) (hv : ¬ IsOfFinOrder v') (c : ℤ) :
    Specialises φ (shiftedQInt v a c) (shiftedQInt v' a' c) := by
  refine Specialises.div (Specialises.sub ?_ ?_) (h.sub ?_) (sub_inv_ne_zero hv)
  · simpa using ha.mul (specialises_val_zpow h c)
  · simpa using (specialises_val_zpow ha (-1)).mul (specialises_val_zpow h (-c))
  · simpa using specialises_val_zpow h (-1)

/-- The value of the lowering of a pair. -/
theorem specialisesAll_lowerPair (h : Specialises φ (v : AQField) (v' : L))
    (hv : ¬ IsOfFinOrder v') (i : ℕ) {S : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ AQField}
    {S' : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ L} (hS : SpecialisesAll φ S S') :
    SpecialisesAll φ (lowerPair v i S) (lowerPair v' i S') :=
  SpecialisesAll.linearCombination (fun _ => (SpecialisesAll.single _
    ((specialises_qInt h hv _).mul (specialises_val_zpow h _))).add
      (SpecialisesAll.single _ (specialises_qInt h hv _))) hS

/-- The value of the braiding of monomials. -/
theorem specialisesAll_symBraid (h : Specialises φ (v : AQField) (v' : L))
    (hv : ¬ IsOfFinOrder v') (x y : ℕ →₀ ℕ) :
    SpecialisesAll φ (symBraid v x y) (symBraid v' x y) := by
  induction hw : pathWeight y using Nat.strong_induction_on generalizing x y with
  | _ d ih =>
    rw [symBraid, symBraid]
    split_ifs with hy
    · exact .single _ (specialises_val_zpow h _)
    · have hne := apply_lastStep_succ_ne_zero hy
      have hlt : pathWeight (raiseMono (lastStep y) y) < d := hw ▸ pathWeight_raiseMono_lt hne
      refine .smul ((specialises_qInt h hv _).inv (qInt_ne_zero hv ?_))
        ((specialisesAll_lowerPair h hv _ (ih _ hlt x _ rfl)).sub
          (.smul ((specialises_val_zpow h _).mul (specialises_qInt h hv _)) (ih _ hlt _ _ rfl)))
      simp only [raiseMono, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Nat.cast_add]
      omega

/-- The value of the inverse braiding of monomials. -/
theorem specialisesAll_symBraidInv (h : Specialises φ (v : AQField) (v' : L))
    (hv : ¬ IsOfFinOrder v') (y x : ℕ →₀ ℕ) :
    SpecialisesAll φ (symBraidInv v y x) (symBraidInv v' y x) := by
  induction hw : pathWeight y using Nat.strong_induction_on generalizing x y with
  | _ d ih =>
    rw [symBraidInv, symBraidInv]
    split_ifs with hy
    · exact .single _ (specialises_val_zpow h _)
    · have hne := apply_lastStep_succ_ne_zero hy
      have hlt : pathWeight (raiseMono (lastStep y) y) < d := hw ▸ pathWeight_raiseMono_lt hne
      refine .smul (((specialises_qInt h hv _).inv (qInt_ne_zero hv ?_)).mul
        (specialises_val_zpow h _))
        ((specialisesAll_lowerPair h hv _ (ih _ hlt _ x rfl)).sub
          (.smul (specialises_qInt h hv _) (ih _ hlt _ _ rfl)))
      simp only [raiseMono, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Nat.cast_add]
      omega

/-- The value of the action of a word. -/
theorem specialisesAll_symWord (h : Specialises φ (v : AQField) (v' : L))
    (hv : ¬ IsOfFinOrder v') {k : ℕ} :
    ∀ (w : List (Fin (k - 1) × Bool)) {S : (Fin k → ℕ →₀ ℕ) →₀ AQField}
      {S' : (Fin k → ℕ →₀ ℕ) →₀ L}, SpecialisesAll φ S S' →
      SpecialisesAll φ (symWord v w S) (symWord v' w S')
  | [], _, _, hS => hS
  | l :: w, _, _, hS => by
    refine specialisesAll_symWord h hv w (SpecialisesAll.linearCombination (fun f => ?_) hS)
    obtain ⟨i, b⟩ := l
    cases b
    · exact (specialisesAll_symBraidInv h hv _ _).mapDomain _
    · exact (specialisesAll_symBraid h hv _ _).mapDomain _

/-- The value of a weight trace with integer content. -/
theorem specialises_weightTraceInt (h : Specialises φ (v : AQField) (v' : L))
    (hv : ¬ IsOfFinOrder v') {k : ℕ} (n : ℕ) (w : List (Fin (k - 1) × Bool)) {r : ℕ}
    (c : Fin r → ℤ) :
    Specialises φ (weightTraceInt v n w c) (weightTraceInt v' n w c) := by
  simp only [weightTraceInt]
  split_ifs
  · exact Specialises.sum _ fun f _ =>
      specialisesAll_symWord h hv w (SpecialisesAll.single f Specialises.one) f
  · exact Specialises.zero

/-- The value of `colourDim`. -/
theorem specialises_colourDim (h : Specialises φ (v : AQField) (v' : L))
    (ha : Specialises φ (a : AQField) (a' : L)) (hv : ¬ IsOfFinOrder v') (k : ℕ) (l : ℕ → ℕ) :
    Specialises φ (colourDim v a k l) (colourDim v' a' k l) := by
  refine Specialises.prod _ fun i hi => Specialises.mul
    (Specialises.prod _ fun j hj => (specialises_qInt h hv _).div (specialises_qInt h hv _)
      (qInt_ne_zero hv ?_))
    (Specialises.prod _ fun t _ => (specialises_shiftedQInt h ha hv _).div
      (specialises_qInt h hv _) (qInt_ne_zero hv ?_))
  · have := (mem_Ico.1 hj).1
    omega
  · have := mem_range.1 hi
    omega

/-- **Specialisation of the coloured sum.** -/
theorem specialises_colouredSum (h : Specialises φ (v : AQField) (v' : L))
    (ha : Specialises φ (a : AQField) (a' : L)) (hv : ¬ IsOfFinOrder v') {k : ℕ} (n : ℕ)
    (w : List (Fin (k - 1) × Bool)) :
    Specialises φ (colouredSum v a n w) (colouredSum v' a' n w) := by
  refine Specialises.sum _ fun l _ => Specialises.mul ?_ (specialises_colourDim h ha hv k _)
  refine Specialises.sum _ fun σ _ => Specialises.mul ?_ (specialises_weightTraceInt h hv n w _)
  have e := Specialises.algebraMap (φ := φ) (((Equiv.Perm.sign σ : ℤˣ) : ℤ) :
    MvPolynomial (Fin 2) ℚ)
  rwa [map_intCast, map_intCast] at e

end Specialisation

/-- The first row of `S^r`. -/
theorem rowLen_symmetricColour (r i : ℕ) :
    (symmetricColour r).rowLen i = if i = 0 then r else 0 := by
  rcases i with - | i
  · simpa [symmetricColour] using YoungDiagram.rowLen_ofRowLens (w := [r])
      (hw := List.sortedGE_iff_pairwise.2 (List.pairwise_singleton _ _)) ⟨0, by simp⟩
  · rw [if_neg (Nat.succ_ne_zero i)]
    by_contra h
    have hmem : (i + 1, 0) ∈ symmetricColour r := by
      rw [YoungDiagram.mem_iff_lt_rowLen]
      omega
    obtain ⟨h1, -⟩ := YoungDiagram.mem_ofRowLens.1 hmem
    simp at h1

/-- `S^r` has at most one row. -/
theorem colLen_symmetricColour (r : ℕ) : (symmetricColour r).colLen 0 ≤ 1 := by
  by_contra h
  have hmem : (1, 0) ∈ symmetricColour r := by
    rw [YoungDiagram.mem_iff_lt_colLen]
    omega
  obtain ⟨h1, -⟩ := YoungDiagram.mem_ofRowLens.1 hmem
  simp at h1

/-- The weight of `S^r` of `sl_(m + 1)`. -/
theorem weight_symmetricColour (r : ℕ) {m : ℕ} :
    (fun i : Fin m =>
      ((symmetricColour r).rowLen i : ℤ) - (symmetricColour r).rowLen ((i : ℕ) + 1)) =
      fun i : Fin m => if (i : ℕ) = 0 then (r : ℤ) else 0 := by
  funext i
  simp only [rowLen_symmetricColour, Nat.succ_ne_zero, if_false, Nat.cast_zero, sub_zero]
  split_ifs <;> simp

/-- The link value of a knot coloured by `S^r` is `colouredSum`. -/
theorem isLinkValue_eq_colouredSum
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {k : ℕ}
    {w : List (Fin (k - 1) × Bool)} {e : Fin 1 → ReshetikhinTuraev.Component w}
    (hfc : Braid.IsFramedClosure w L e)
    (hcyc : ∀ i j : Fin k, (Braid.strandPerm w).SameCycle i j) (hw : wordWrithe w = 0)
    {m : ℕ} {r : ℕ} {K : Type*} [Field K] [CharZero K] {s : Kˣ} {y : K}
    (hy : IsLinkValue (CartanDatum.typeA m) s L (fun _ i => if (i : ℕ) = 0 then (r : ℤ) else 0) y) :
    y = colouredSum (s ^ (CartanDatum.typeA m).index)
      ((s ^ (CartanDatum.typeA m).index) ^ ((m + 1 : ℕ) : ℤ)) r w := by
  obtain ⟨hs, -, -, -, -, -, -, -, -, -, w₀, hw₀, -⟩ := id hy
  have : Nonempty (Mono m r) := ⟨Mono.top m r⟩
  have hρ := isHighestWeightSum_symRep (m := m) (n := r) s (not_isOfFinOrder_index s hs)
  rw [isLinkValue_eq_wordTrace hfc hcyc hy (symRep m r s) hρ hw₀]
  refine wordTrace_eq_colouredSum two_ne_zero hs (symRep m r s) hρ hw₀ w (fun c hc => ?_)
    (fun μ hμ => exists_content_of_singularVectors_ne_bot hs μ hμ)
  rw [trace_weightProj_mul_wordOp_symRep hs hw₀ w hc, hw, mul_zero, zpow_zero, Units.val_one,
    one_mul]

/-- **The satellite value of `S^r` is `colouredSum`.** -/
theorem isSatelliteValue_eq_colouredSum {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hL : L'.toLink = K)
    (hsl : L'.IsSelfLinkingNumber 0) {k : ℕ} {w : List (Fin (k - 1) × Bool)}
    {e : Fin 1 → ReshetikhinTuraev.Component w}
    (hfc : Braid.IsFramedClosure w ⟨K.toSphere, fun _ => 0⟩ e)
    (hcyc : ∀ i j : Fin k, (Braid.strandPerm w).SameCycle i j) (hw : wordWrithe w = 0)
    {r : ℕ} {y : AQField}
    (hy : IsSatelliteValue 1 AQField.a⁻¹ AQField.q L' (symmetricColour r) y) :
    y = colouredSum AQField.q AQField.a r w := by
  refine eq_of_forall_exists_specialises (L := RatFunc ℚ) fun B => ?_
  set t : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero with ht
  have ht0 := QuantumInvariant.not_isOfFinOrder_of_transcendental t transcendental_t.1
  obtain ⟨y₀, hy₀⟩ := QuantumInvariant.exists_isLinkValue (CartanDatum.typeA B) t
    (CartanDatum.isFiniteType_typeA B) ht0 ⟨K.toSphere, fun _ => 0⟩ _
    (fun _ => isDominant_rows (symmetricColour r) B)
  have hspec := specialises_linkValue hL hsl hy
    ((colLen_symmetricColour r).trans (by omega)) rfl hy₀
  refine ⟨_, _, y₀, ?_, ?_, hspec, ?_⟩
  · rw [Units.val_pow_eq_pow_val]
    exact transcendental_t.2.pow B.succ_pos
  · simp only [Int.natAbs_natCast]
    omega
  · rw [weight_symmetricColour] at hy₀
    have hy' := isLinkValue_eq_colouredSum hfc hcyc hw hy₀
    have hidx : t ^ (CartanDatum.typeA B).index = t ^ (B + 1) := by
      rw [show (CartanDatum.typeA B).index = ((B + 1 : ℕ) : ℤ) by
        rw [CartanDatum.index_typeA]; push_cast; ring, zpow_natCast]
    rw [hidx] at hy'
    rw [hy']
    refine specialises_colouredSum (specialises_q _ _) (specialises_a _ _) ?_ r w
    exact fun h => ht0 (h.of_pow B.succ_ne_zero)

/-- The coloured sum of the word without letters on one strand. -/
theorem colouredSum_nil {K : Type*} [Field K] (v a : Kˣ) (r : ℕ) :
    colouredSum v a r ([] : List (Fin (1 - 1) × Bool)) = colourDim v a 1 fun _ => r := by
  classical
  have hrows : rowVectors 1 (1 * r) = {fun _ => r} := by
    ext l
    simp only [rowVectors, mem_filter, mem_piAntidiag, Fin.sum_univ_one, mem_univ, implies_true,
      and_true, mem_singleton, one_mul]
    exact ⟨fun h => funext fun i => by rw [Subsingleton.elim i 0]; exact h.1,
      fun h => ⟨by rw [h], fun i j _ => by rw [Subsingleton.elim i j]⟩⟩
  rw [colouredSum, hrows, Finset.sum_singleton]
  have hc : colourDim v a 1 (extendRows fun _ : Fin 1 => r) = colourDim v a 1 fun _ => r := by
    simp [colourDim, extendRows]
  rw [hc]
  suffices h : alternatingTrace v r ([] : List (Fin (1 - 1) × Bool)) 1
      (extendRows fun _ : Fin 1 => r) = 1 by rw [h, one_mul]
  rw [alternatingTrace, Fintype.sum_unique]
  have hd : (default : Equiv.Perm (Fin 1)) = 1 := Subsingleton.elim _ _
  rw [hd, Equiv.Perm.sign_one]
  simp only [Units.val_one, Int.cast_one, one_mul]
  have hcont : content (fun i : Fin 1 => (extendRows (fun _ : Fin 1 => r) i : ℤ) +
      ((1 : Equiv.Perm (Fin 1)) i : ℕ) - (i : ℕ)) = Finsupp.single 0 r := by
    ext i
    rcases i with - | i
    · simp [content, extendRows]
    · simp [content]
  rw [weightTraceInt, if_pos (fun i => by simp [Subsingleton.elim i 0, extendRows]), hcont]
  have hstates : contentStates 1 r (Finsupp.single 0 r) = {fun _ => Finsupp.single 0 r} := by
    ext f
    simp only [contentStates, mem_filter, mem_piAntidiag, Fin.sum_univ_one, mem_univ, implies_true,
      and_true, mem_singleton]
    refine ⟨fun h => funext fun i => by rw [Subsingleton.elim i 0]; exact h.1, fun h => ?_⟩
    subst h
    exact ⟨rfl, fun _ => by simp⟩
  rw [weightTrace, hstates, Finset.sum_singleton]
  simp [symWord]

/-- The value of the unknot. -/
theorem colourDim_eq_symmetricUnknotValue (r : ℕ) :
    colourDim AQField.q AQField.a 1 (fun _ => r) = symmetricUnknotValue r := by
  have hz : (AQField.q : AQField) - ((AQField.q⁻¹ : AQFieldˣ) : AQField) ≠ 0 :=
    sub_inv_ne_zero_of_transcendental transcendental_q
  rw [colourDim, symmetricUnknotValue, Finset.prod_range_one, Ico_self, prod_empty, one_mul]
  refine prod_congr rfl fun t _ => ?_
  rw [shiftedQInt, qInt, div_div_div_cancel_right₀ hz]
  simp only [Nat.cast_zero, sub_zero, Nat.cast_one]
  rw [show (1 : ℤ) + t = ((t + 1 : ℕ) : ℤ) by push_cast; ring, mul_inv]
  simp only [zpow_neg, zpow_natCast]

/-- A framed knot is its own component. -/
theorem isSelfLinkingNumber_of_eq {L' M : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (h0 : M.toFun 0 = L'.toFun 0) (h1 : M.framing 0 = L'.framing 0)
    (h : L'.IsSelfLinkingNumber 0) : M.IsSelfLinkingNumber 0 := by
  rwa [show M = L' from Knot.FramedLink.ext'
    (fun i t => by rw [Subsingleton.elim i 0, h0]) fun i t => by rw [Subsingleton.elim i 0, h1]]

/-- A knot has symmetrically coloured invariants. -/
theorem exists_isSymmetricColouredHomfly (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ P, IsSymmetricColouredHomfly K P := by
  obtain ⟨L', hL, hsl⟩ := exists_framing_selfLinking_zero K
  choose P hP using fun r => exists_isSatelliteValue L' (symmetricColour r)
  exact ⟨P, fun r => ⟨L', hL, fun i M h0 h1 => isSelfLinkingNumber_of_eq
    (by rw [h0, Subsingleton.elim i 0]) (by rw [h1, Subsingleton.elim i 0]) hsl, hP r⟩⟩

/-- The values of the unknot. -/
theorem isSymmetricColouredHomfly_unknot :
    IsSymmetricColouredHomfly Knot.unknot symmetricUnknotValue := by
  obtain ⟨P, hP⟩ := exists_isSymmetricColouredHomfly Knot.unknot
  convert hP using 1
  funext r
  obtain ⟨L', hL, hsl, hy⟩ := hP r
  have hcyc : ∀ i j : Fin 1, (Braid.strandPerm ([] : List (Fin (1 - 1) × Bool))).SameCycle i j :=
    fun i j => by rw [Subsingleton.elim i j]
  rw [isSatelliteValue_eq_colouredSum hL (hsl 0 L' rfl rfl) Braid.isFramedClosure_nil_unknot hcyc
    (by simp [wordWrithe, ← FreeGroup.one_eq_mk]) hy, colouredSum_nil, colourDim_eq_symmetricUnknotValue]

end Homfly.SymColour
