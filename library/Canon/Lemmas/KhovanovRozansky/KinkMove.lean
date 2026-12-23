import Canon.Lemmas.KhovanovRozansky.KinkMaps
import Canon.Lemmas.KhovanovRozansky.ShiftZero

/-!
# The map of a first Reidemeister move

On the matching of a circle with the diagram of the unknot with one kink, the inclusion of the arc
inside in the oriented resolution of the crossing, tensored with the identity of the arc outside,
is a homotopy equivalence inside the disc, with inverse the projection along the image of `χ₁`.

## Main results

* `KhovanovRozansky.KinkMove.isLocalEquivalence_moveMap`: this map is a homotopy equivalence
  inside the disc, of parity `1`.
-/

noncomputable section

namespace KhovanovRozansky.KinkMove

open MatrixFactorization

variable (n : ℕ)

/-! ### The compositions -/

/-- The inverse after the map of the move is the identity. -/
theorem moveInverse_comp_moveMap (v : circleMarks.Chain n) : moveInverse n (moveMap n v) = v := by
  refine circle_ext n fun e => funext fun x => ?_
  rw [circleCoord_moveInverse, kinkCoord_moveMap, cond_false, Curl.LoopData.negProj_negIncl,
    smul_smul, swapSign_mul_self, one_smul]

/-- The map of the move after the inverse differs from the identity by the homotopy. -/
theorem moveMap_comp_moveInverse (v : kinkMarks.Chain n) :
    moveMap n (moveInverse n v) - v =
      kinkMarks.edgeDifferential n (moveHomotopy n v) +
        moveHomotopy n (kinkMarks.edgeDifferential n v) := by
  refine kink_ext n fun c e => ?_
  simp only [map_add, map_sub, kinkCoord_moveMap, kinkCoord_moveHomotopy,
    kinkCoord_edgeDifferential]
  cases c
  · simp only [cond_false, cond_true, add_zero]
    funext y
    have h := congrFun ((loop n).negIncl_negProj_add rfl (kinkCoord n false e v)) y
    have hs : (fun x : Fin 2 => swapSign e ((x : ℕ) : ZMod 2) •
        circleCoord n e (moveInverse n v) x) = (loop n).negProj (kinkCoord n false e v) := by
      funext x
      rw [circleCoord_moveInverse, smul_smul, swapSign_mul_self, one_smul]
    have hneg : ∀ u, (loop n).chiOne (-u) y = -(loop n).chiOne u y := fun u => by
      rcases y with y | y <;> fin_cases y <;> simp [Curl.LoopData.chiOne] <;> ring
    rw [hs, Pi.sub_apply, hneg]
    rw [Pi.add_apply] at h
    exact sub_eq_of_eq_add' (by rw [← sub_eq_add_neg]; exact eq_sub_of_add_eq h)
  · simp only [cond_true, cond_false, zero_sub, zero_add]
    rw [(loop n).negRetr_chiOne rfl]

/-! ### Degrees -/

/-- A sign keeps the degree. -/
theorem hasDegree_zsmul {ι : Type} {p : MvPolynomial ι ℚ} {k : ℤ} (h : HasDegree p k) (z : ℤ) :
    HasDegree (z • p) k := by
  rw [zsmul_eq_mul]
  exact ((HasDegree.intCast z).mul h).congr (zero_add k)

/-- The map of the move keeps the degrees, and changes the parity. -/
theorem hasTridegree_moveMap {ε : ZMod 2} {i j : ℤ} {v : circleMarks.Chain n}
    (hv : circleMarks.HasTridegree n ε i j v) :
    kinkMarks.HasTridegree n (ε + 1) i j (moveMap n v) := by
  replace hv := (circle_hasTridegree_iff n ε i j v).1 hv
  refine (kink_hasTridegree_iff n (ε + 1) i j _).2 fun c e y => ?_
  rw [kinkCoord_moveMap]
  cases c
  · rcases y with y | y <;> fin_cases y
    · simp [Curl.LoopData.negIncl, HasDegree.zero]
    · refine ⟨fun hy => ?_, ?_⟩
      · have hc : circleCoord n e v 1 ≠ 0 := fun h => hy (by simp [Curl.LoopData.negIncl, h])
        obtain ⟨h₁, h₂⟩ := (hv e 1).1 hc
        refine ⟨?_, h₂⟩
        rw [← h₁]
        fin_cases e <;> decide
      · refine ((Curl.hasDegree_incl n boundary_injective notMem_range_boundary
          (hasDegree_zsmul (hv e 1).2 _)).neg).congr ?_
        simp [Curl.degZero]; ring
    · refine ⟨fun hy => ?_, ?_⟩
      · have hc : circleCoord n e v 0 ≠ 0 := fun h => hy (by simp [Curl.LoopData.negIncl, h])
        obtain ⟨h₁, h₂⟩ := (hv e 0).1 hc
        refine ⟨?_, h₂⟩
        rw [← h₁]
        fin_cases e <;> decide
      · refine (Curl.hasDegree_incl n boundary_injective notMem_range_boundary
          (hasDegree_zsmul (hv e 0).2 _)).congr ?_
        simp [Curl.degZero]
    · simp [Curl.LoopData.negIncl, HasDegree.zero]
  · simp [HasDegree.zero]

/-- The inverse keeps the degrees, and changes the parity. -/
theorem hasTridegree_moveInverse {ε : ZMod 2} {i j : ℤ} {v : kinkMarks.Chain n}
    (hv : kinkMarks.HasTridegree n ε i j v) :
    circleMarks.HasTridegree n (ε + 1) i j (moveInverse n v) := by
  replace hv := (kink_hasTridegree_iff n ε i j v).1 hv
  refine (circle_hasTridegree_iff n (ε + 1) i j _).2 fun e x => ?_
  rw [circleCoord_moveInverse]
  have hc : HasDegree (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) 2 := HasDegree.X 0
  have ev := fun {p : MvPolynomial kinkMarks.MarkVar ℚ} {k : ℤ} (h : HasDegree p k) =>
    Curl.hasDegree_eval n boundary_injective notMem_range_boundary hc h
  have hcq := Curl.hasDegree_cq (c := MvPolynomial.X 0) n boundary_injective notMem_range_boundary
  refine ⟨fun hx => ?_, hasDegree_zsmul ?_ _⟩
  · obtain ⟨y, hy, hg⟩ : ∃ y, kinkCoord n false e v y ≠ 0 ∧ gradeY y = ((x : ℕ) : ZMod 2) + 1 := by
      by_contra hne
      simp only [not_exists, not_and'] at hne
      refine hx ?_
      fin_cases x
      · simp [Curl.LoopData.negProj, not_not.1 (hne (.inr 0) rfl), not_not.1 (hne (.inr 1) rfl)]
      · simp [Curl.LoopData.negProj, not_not.1 (hne (.inl 0) rfl), not_not.1 (hne (.inl 1) rfl)]
    obtain ⟨h₁, h₂⟩ := (hv false e y).1 hy
    refine ⟨?_, h₂⟩
    rw [← h₁, hg]
    fin_cases e <;> fin_cases x <;> decide
  · fin_cases x
    · refine ((ev (hv false e (.inr 0)).2).congr ?_).sub ((ev (hv false e (.inr 1)).2).congr ?_) <;>
        simp [Curl.degZero]
    · refine (((ev ((hv false e (.inl 0)).2.mul hcq)).neg).congr ?_).sub
        ((ev (hv false e (.inl 1)).2).congr ?_) <;> simp [Curl.degZero] <;> ring

/-- The homotopy lowers the cohomological degree by one. -/
theorem hasTridegree_moveHomotopy {ε : ZMod 2} {i j : ℤ} {v : kinkMarks.Chain n}
    (hv : kinkMarks.HasTridegree n ε i j v) :
    kinkMarks.HasTridegree n ε (i + -1) j (moveHomotopy n v) := by
  replace hv := (kink_hasTridegree_iff n ε i j v).1 hv
  refine (kink_hasTridegree_iff n ε (i + -1) j _).2 fun c e y => ?_
  rw [kinkCoord_moveHomotopy]
  cases c
  · simp [HasDegree.zero]
  have hc : HasDegree (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) 2 := HasDegree.X 0
  have q := fun {p : MvPolynomial kinkMarks.MarkVar ℚ} {k : ℤ} (h : HasDegree p k) =>
    Curl.hasDegree_quot n boundary_injective notMem_range_boundary hc h
  have hcq := Curl.hasDegree_cq (c := MvPolynomial.X 0) n boundary_injective notMem_range_boundary
  have ht := Curl.hasDegree_t (c := MvPolynomial.X 0) n boundary_injective notMem_range_boundary
  have d0 := (hv false e (.inl 0)).2
  have d1 := (hv false e (.inl 1)).2
  have d2 := (hv false e (.inr 0)).2
  have d3 := (hv false e (.inr 1)).2
  refine ⟨fun hy => ?_, ?_⟩
  · obtain ⟨z, hz, hg⟩ : ∃ z, kinkCoord n false e v z ≠ 0 ∧ gradeY z = gradeY y := by
      by_contra hne
      simp only [not_exists, not_and'] at hne
      refine hy ?_
      rcases y with y | y
      · fin_cases y <;>
          simp [Curl.LoopData.negRetr, not_not.1 (hne (.inl 0) rfl), not_not.1 (hne (.inl 1) rfl)]
      · fin_cases y <;>
          simp [Curl.LoopData.negRetr, not_not.1 (hne (.inr 0) rfl), not_not.1 (hne (.inr 1) rfl)]
    obtain ⟨h₁, h₂⟩ := (hv false e z).1 hz
    exact ⟨by rw [← h₁, hg], by rw [← h₂]; rfl⟩
  · rcases y with y | y <;> fin_cases y
    · refine d0.neg.congr ?_
      simp [Curl.degZero, Curl.degOne]; ring
    · refine HasDegree.neg (((q (d0.mul hcq)).congr ?_).add ((q d1).congr ?_)) <;>
        simp [Curl.degZero, Curl.degOne] <;> ring
    · refine HasDegree.neg ((d3.congr ?_).add
        ((ht.mul ((q d2).sub ((q d3).congr ?_))).congr ?_)) <;>
        simp [Curl.degZero, Curl.degOne] <;> ring
    · refine HasDegree.neg ((((q d3).congr ?_)).sub ((q d2).congr ?_)) <;>
        simp [Curl.degZero, Curl.degOne] <;> ring

/-! ### The homotopy equivalence -/

section

variable {X Y : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) (m' : LinkMarking Y)
  (P : m.Position ≃. m'.Position) (M : m.MarkVar ≃. m'.MarkVar) {p : ZMod 2} {q : ℤ}
  {f η : m.Chain n →ₗ[ℚ] m'.Chain n}

/-- A map that commutes with both differentials, linear over the outside, is a morphism of
complexes inside the disc. -/
theorem isInsideMap_of_commute
    (h₁ : DiscMatching.IsOutsideLinear (X := X) (Y := Y) ⟨m, m', P, M⟩ n p 0 f)
    (h₂ : DiscMatching.IsHomogeneous (X := X) (Y := Y) ⟨m, m', P, M⟩ n p 0 q f)
    (h₃ : ∀ v, m'.factorDifferential n (f v) = paritySign p • f (m.factorDifferential n v))
    (h₄ : ∀ v, m'.edgeDifferential n (f v) = f (m.edgeDifferential n v)) :
    DiscMatching.IsInsideMap (X := X) (Y := Y) ⟨m, m', P, M⟩ n p 0 q f :=
  DiscMatching.isInsideMap_zero_iff.2 ⟨h₁, h₂, h₃, 0,
    ⟨fun _ _ _ _ => by simp, fun _ _ _ _ _ _ _ => by simp⟩,
    fun _ _ _ _ _ _ _ h => by simp at h, fun v => by simp [h₄]⟩

/-- A map that a homotopy of the complex alone makes zero is null homotopic inside the disc. -/
theorem isNullHomotopic_of_homotopy
    (h₁ : DiscMatching.IsOutsideLinear (X := X) (Y := Y) ⟨m, m', P, M⟩ n p 1 η)
    (h₂ : DiscMatching.IsHomogeneous (X := X) (Y := Y) ⟨m, m', P, M⟩ n p (-1) 0 η)
    (h₃ : ∀ v, m'.factorDifferential n (η v) = paritySign p • η (m.factorDifferential n v))
    (h₄ : ∀ v, f v = m'.edgeDifferential n (η v) + η (m.edgeDifferential n v)) :
    DiscMatching.IsNullHomotopic (X := X) (Y := Y) ⟨m, m', P, M⟩ n p f :=
  ⟨η, 0, h₁, h₂, h₃, ⟨fun _ _ _ _ => by simp, fun _ _ _ _ _ _ _ => by simp⟩,
    fun _ _ _ _ _ _ _ h => by simp at h, fun v => by simp [h₄]⟩

/-- A map that is zero is null homotopic inside the disc. -/
theorem isNullHomotopic_of_eq_zero (hf : ∀ v, f v = 0) :
    DiscMatching.IsNullHomotopic (X := X) (Y := Y) ⟨m, m', P, M⟩ n p f :=
  isNullHomotopic_of_homotopy n m m' P M (η := 0)
    ⟨fun _ _ _ _ => by simp, fun _ _ _ _ _ _ _ => by simp⟩
    (fun _ _ _ _ _ _ _ h => by simp at h) (fun v => by simp) (fun v => by simp [hf])

end

/-- The map of the move is a cycle for the differential of the complex. -/
theorem edgeDifferential_moveMap (v : circleMarks.Chain n) :
    kinkMarks.edgeDifferential n (moveMap n v) = 0 :=
  kink_ext n fun c e => by
    rw [kinkCoord_edgeDifferential, kinkCoord_moveMap, map_zero]
    cases c
    · funext y
      rcases y with y | y <;> fin_cases y <;> simp [Curl.LoopData.chiOne]
    · rfl

/-- The inverse vanishes on the image of the differential of the complex. -/
theorem moveInverse_edgeDifferential (v : kinkMarks.Chain n) :
    moveInverse n (kinkMarks.edgeDifferential n v) = 0 :=
  circle_ext n fun e => funext fun x => by
    rw [circleCoord_moveInverse, kinkCoord_edgeDifferential, cond_false,
      (loop n).negProj_chiOne rfl, map_zero]
    exact smul_zero _

/-- The map of the move keeps the degrees, and changes the parity. -/
theorem isHomogeneous_moveMap : matching.IsHomogeneous n 1 0 0 (moveMap n) := fun ε i j v hv => by
  rw [add_zero, add_zero]
  exact hasTridegree_moveMap n hv

/-- The inverse keeps the degrees, and changes the parity. -/
theorem isHomogeneous_moveInverse : matching.symm.IsHomogeneous n 1 0 0 (moveInverse n) :=
  fun ε i j v hv => by
    rw [add_zero, add_zero]
    exact hasTridegree_moveInverse n hv

/-- The homotopy lowers the cohomological degree by one. -/
theorem isHomogeneous_moveHomotopy :
    matching.symm.source.IsHomogeneous n 0 (-1) 0 (moveHomotopy n) := fun ε i j v hv => by
  rw [add_zero, add_zero]
  exact hasTridegree_moveHomotopy n hv

/-- The map of the move is a morphism of complexes inside the disc. -/
theorem isInsideMap_moveMap : matching.IsInsideMap n 1 0 0 (moveMap n) :=
  isInsideMap_of_commute n circleMarks kinkMarks positions marks (isOutsideLinear_moveMap n)
    (isHomogeneous_moveMap n) (factorDifferential_moveMap n)
    fun v => by rw [edgeDifferential_moveMap, circle_edgeDifferential, map_zero]

/-- The inverse is a morphism of complexes inside the disc. -/
theorem isInsideMap_moveInverse : matching.symm.IsInsideMap n 1 0 0 (moveInverse n) :=
  isInsideMap_of_commute n kinkMarks circleMarks positions.symm marks.symm
    (isOutsideLinear_moveInverse n) (isHomogeneous_moveInverse n)
    (factorDifferential_moveInverse n)
    fun v => by rw [moveInverse_edgeDifferential, circle_edgeDifferential]

/-- The inclusion of the arc inside in the crossing is a homotopy equivalence inside the disc:
an isomorphism assigned to the first Reidemeister move that makes the kink. -/
theorem isLocalEquivalence_moveMap : matching.IsLocalEquivalence n 1 (moveMap n) :=
  ⟨isInsideMap_moveMap n, moveInverse n, isInsideMap_moveInverse n,
    isNullHomotopic_of_eq_zero n circleMarks circleMarks (positions.trans positions.symm)
      (marks.trans marks.symm) fun v => by
        show moveInverse n (moveMap n v) - v = 0
        rw [moveInverse_comp_moveMap, sub_self],
    isNullHomotopic_of_homotopy n kinkMarks kinkMarks (positions.symm.trans positions.symm.symm)
      (marks.symm.trans marks.symm.symm) (η := moveHomotopy n)
      (isOutsideLinear_moveHomotopy n) (isHomogeneous_moveHomotopy n)
      (fun v => by rw [factorDifferential_moveHomotopy, show paritySign 0 = 1 from rfl, one_smul])
      fun v => by
        show moveMap n (moveInverse n v) - v = _
        exact moveMap_comp_moveInverse n v⟩

end KhovanovRozansky.KinkMove
