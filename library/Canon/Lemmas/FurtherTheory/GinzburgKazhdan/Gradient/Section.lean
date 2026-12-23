/-
The sections of the centralisers along a Kostant slice.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gradient.Invariant
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Slice.Points
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Stage

/-!
# Sections of the centralisers

Let `S` be the Kostant slice of a principal triple of a connected semisimple group `G`.  The
gradients of the invariant functions are sections of the centralisers of the points of `S`; these
centralisers are abelian, and their sections are free over the functions on `S`, on the gradients
of the invariants that are the coordinates on `S`.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.gradientSection S hP`: the gradient of an invariant function, for
  any set `S` of linear forms.
* `FurtherTheory.GinzburgKazhdan.centraliserBasis hehf`: the basis of the sections.

## Main results

* `FurtherTheory.GinzburgKazhdan.hasAbelianCentralisers_kostantSlice`: the centralisers are abelian.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra Module TensorProduct WithConv

namespace FurtherTheory.GinzburgKazhdan

open KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : ComplexAlgebraicGroup} [IsSemisimple ℂ G.LieAlg] {S : Set (Dual ℂ G.LieAlg)}

/-- The element of the Lie algebra that represents a linear form by the Killing form. -/
def killingVector : Dual ℂ G.LieAlg ≃ₗ[ℂ] G.LieAlg :=
  ((killingForm ℂ G.LieAlg).toDual (IsKilling.killingForm_nondegenerate ℂ G.LieAlg)).symm

/-- It represents the form. -/
theorem killingForm_killingVector (s : Dual ℂ G.LieAlg) (x : G.LieAlg) :
    killingForm ℂ G.LieAlg (killingVector s) x = s x :=
  LinearMap.BilinForm.apply_toDual_symm_apply _ _

/-- The centraliser of a linear form is that of the element that represents it. -/
theorem forall_lie_eq_zero_iff {s : Dual ℂ G.LieAlg} {x : G.LieAlg} :
    (∀ y, s ⁅x, y⁆ = 0) ↔ ⁅killingVector s, x⁆ = 0 := by
  simp only [← killingForm_killingVector s, ← LieModule.traceForm_apply_lie_apply]
  exact ⟨fun h ↦ (IsKilling.killingForm_nondegenerate ℂ _).1 _ h,
    fun h y ↦ by rw [h, map_zero, LinearMap.zero_apply]⟩

/-- A polynomial function on the Lie algebra is a regular function on a set of linear forms. -/
theorem comp_killingVector_mem {F : G.LieAlg → ℂ} (hF : F ∈ polynomialFunctions ℂ G.LieAlg) :
    (fun s : S ↦ F (killingVector s.1)) ∈ sliceFunctions S := by
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    obtain ⟨l, rfl⟩ := hF
    refine Algebra.subset_adjoin ⟨killingVector l, funext fun s ↦ ?_⟩
    show s.1 (killingVector l) = l (killingVector s.1)
    rw [← killingForm_killingVector s.1, LieModule.traceForm_comm, killingForm_killingVector]
  | algebraMap r => exact algebraMap_mem (sliceFunctions S) r
  | add F F' _ _ hF hF' => exact add_mem hF hF'
  | mul F F' _ _ hF hF' => exact mul_mem hF hF'

variable (S) in
/-- A polynomial function on the Lie algebra, restricted to a set of linear forms. -/
def sliceRestriction {F : G.LieAlg → ℂ} (hF : F ∈ polynomialFunctions ℂ G.LieAlg) : SliceRing S :=
  show sliceFunctions S from ⟨_, comp_killingVector_mem hF⟩

/-- Its values. -/
@[simp]
theorem sliceEval_sliceRestriction {F : G.LieAlg → ℂ} (hF : F ∈ polynomialFunctions ℂ G.LieAlg)
    (s : S) : sliceEval s (sliceRestriction S hF) = F (killingVector s.1) :=
  rfl

section PolynomialSection

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {τ : G.LieAlg → V}

variable (S) in
/-- A polynomial map on the Lie algebra as a regular function on a set of linear forms. -/
def polynomialSection (hτ : IsPolynomialMap ℂ τ) : SliceRing S ⊗[ℂ] V :=
  ∑ i, sliceRestriction S (hτ ((finBasis ℂ V).coord i)) ⊗ₜ finBasis ℂ V i

/-- Its values. -/
@[simp]
theorem valueAt_polynomialSection (hτ : IsPolynomialMap ℂ τ) (s : S) :
    valueAt s (polynomialSection S hτ) = τ (killingVector s.1) := by
  simp only [polynomialSection, map_sum, valueAt_tmul, sliceEval_sliceRestriction]
  exact (finBasis ℂ V).sum_repr _

end PolynomialSection

variable {P : G.LieAlg → ℂ}
  (hP : P ∈ (lieAdjointRepresentation ℂ G.functions).polynomialInvariantFunctions)

variable (S) in
/-- The gradient of an invariant function as a section of the centralisers. -/
def gradientSection : centraliserSections S :=
  ⟨polynomialSection S (isPolynomialMap_gradient hP.1), fun s ↦ forall_lie_eq_zero_iff.2 (by
    rw [valueAt_polynomialSection, ← lie_skew,
      lie_gradient_eq_zero hP (lie_self _), neg_zero])⟩

/-- Its values. -/
@[simp]
theorem valueAt_gradientSection (s : S) :
    valueAt s (gradientSection S hP).1 = gradient P (killingVector s.1) :=
  valueAt_polynomialSection (isPolynomialMap_gradient hP.1) s

variable {e h f : G.LieAlg} (hehf : IsPrincipalSl2Triple e h f)

/-- The elements that represent the points of a Kostant slice. -/
theorem exists_killingVector_eq {s : Dual ℂ G.LieAlg} (hs : s ∈ kostantSlice hehf) :
    ∃ v, ⁅f, v⁆ = 0 ∧ killingVector s = e + v := by
  obtain ⟨v, hv, rfl⟩ := (GarsideBaxter.MooreTachikawa.mem_kostantSlice_iff hehf).1 hs
  exact ⟨v, hv, LinearEquiv.symm_apply_apply _ _⟩

omit [IsSemisimple ℂ G.LieAlg] in
/-- A linear form on the functions with values in the Lie algebra is computed pointwise. -/
theorem sliceEval_baseChange (l : Dual ℂ G.LieAlg) (x : SliceRing S ⊗[ℂ] G.LieAlg) (s : S) :
    sliceEval s (l.baseChange (SliceRing S) x) = l (valueAt s x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r ξ => simp [mul_comm]

/-- A basis of the directions of the slice. -/
def sliceBasis : Basis (Fin (rank ℂ G.LieAlg)) ℂ (LinearMap.ker (ad ℂ G.LieAlg f)) :=
  finBasisOfFinrankEq ℂ _ ((finrank_ker_ad_eq hehf.1).trans hehf.2)

/-- The coordinates of the slice as linear forms on the Lie algebra. -/
def sliceCoord (j : Fin (rank ℂ G.LieAlg)) : Dual ℂ G.LieAlg :=
  ((sliceBasis hehf).coord j).exists_extend.choose

omit [IsSemisimple ℂ G.LieAlg] in
/-- Their values. -/
theorem sliceCoord_apply (j : Fin (rank ℂ G.LieAlg)) (n : LinearMap.ker (ad ℂ G.LieAlg f)) :
    sliceCoord hehf j n = (sliceBasis hehf).repr n j :=
  LinearMap.congr_fun ((sliceBasis hehf).coord j).exists_extend.choose_spec n

/-- The pairings of a section of the centralisers with the directions of the slice. -/
def centraliserPairing : centraliserSections (kostantSlice hehf) →ₗ[SliceRing (kostantSlice hehf)]
    (Fin (rank ℂ G.LieAlg) → SliceRing (kostantSlice hehf)) :=
  LinearMap.pi fun j ↦
    Dual.baseChange _ ((killingForm ℂ G.LieAlg).flip (sliceBasis hehf j)) ∘ₗ Submodule.subtype _

/-- They are computed pointwise. -/
theorem sliceEval_centraliserPairing (x : centraliserSections (kostantSlice hehf))
    (j : Fin (rank ℂ G.LieAlg)) (s : kostantSlice hehf) :
    sliceEval s (centraliserPairing hehf x j) =
      killingForm ℂ G.LieAlg (valueAt s x.1) (sliceBasis hehf j) :=
  sliceEval_baseChange _ _ s

/-- The pairings determine the section. -/
theorem centraliserPairing_injective : Function.Injective (centraliserPairing hehf) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ Subtype.ext (ext_valueAt fun s ↦ ?_)
  obtain ⟨v, hv, h⟩ := exists_killingVector_eq hehf s.2
  have hN : killingForm ℂ G.LieAlg (valueAt s x.1) ∘ₗ Submodule.subtype _ = 0 :=
    (sliceBasis hehf).ext fun j ↦ by
      rw [LinearMap.comp_apply, Submodule.subtype_apply, ← sliceEval_centraliserPairing, hx,
        Pi.zero_apply, map_zero, LinearMap.zero_apply]
  rw [eq_zero_of_lie_eq_zero hehf.1 hv (h ▸ forall_lie_eq_zero_iff.1 (x.2 s))
    fun n hn ↦ LinearMap.congr_fun hN ⟨n, hn⟩]
  simp

variable [ConnectedSpace (PrimeSpectrum G.functions)]

/-- **The centralisers of the points of a Kostant slice are abelian.** -/
theorem hasAbelianCentralisers_kostantSlice : HasAbelianCentralisers (kostantSlice hehf) := by
  intro s hs x y hx hy
  obtain ⟨v, hv, h⟩ := exists_killingVector_eq hehf hs
  rw [forall_lie_eq_zero_iff, h] at hx hy
  exact lie_eq_zero_of_lie_eq_zero hehf.1 hehf.2 hv hx hy

/-- The gradients of the invariant functions that are the coordinates on the slice. -/
def coordinateGradient (j : Fin (rank ℂ G.LieAlg)) : centraliserSections (kostantSlice hehf) :=
  gradientSection _ (sliceInvariant_mem hehf.1 hehf.2 (sliceCoord hehf j))

/-- The pairing of the gradients with the directions of the slice. -/
theorem killingForm_coordinateGradient (i j : Fin (rank ℂ G.LieAlg)) (s : kostantSlice hehf) :
    killingForm ℂ G.LieAlg (valueAt s (coordinateGradient hehf i).1) (sliceBasis hehf j) =
      if i = j then 1 else 0 := by
  obtain ⟨v, hv, h⟩ := exists_killingVector_eq hehf s.2
  rw [coordinateGradient, valueAt_gradientSection, h, killingForm_gradient_sliceInvariant _ _ hv _
    (sliceBasis hehf j).2, sliceCoord_apply, Basis.repr_self, Finsupp.single_apply]
  simp only [eq_comm]

/-- The pairings of the gradients. -/
theorem centraliserPairing_coordinateGradient (j : Fin (rank ℂ G.LieAlg)) :
    centraliserPairing hehf (coordinateGradient hehf j) = Pi.single j 1 :=
  funext fun i ↦ ext_sliceEval fun s ↦ by
    rw [sliceEval_centraliserPairing, killingForm_coordinateGradient, Pi.single_apply]
    split_ifs with h h' h'
    · exact (map_one _).symm
    · exact absurd h.symm h'
    · exact absurd h'.symm h
    · exact (map_zero _).symm

/-- **The sections of the centralisers are free on the gradients.** -/
def centraliserBasis : Basis (Fin (rank ℂ G.LieAlg)) (SliceRing (kostantSlice hehf))
    (centraliserSections (kostantSlice hehf)) :=
  .ofEquivFun (.ofBijective (centraliserPairing hehf) ⟨centraliserPairing_injective hehf, fun c ↦
    ⟨∑ j, c j • coordinateGradient hehf j, by
      simp only [map_sum, map_smul, centraliserPairing_coordinateGradient]
      exact (pi_eq_sum_univ' c).symm⟩⟩)

/-- The members of the basis. -/
@[simp]
theorem centraliserBasis_apply (j : Fin (rank ℂ G.LieAlg)) :
    centraliserBasis hehf j = coordinateGradient hehf j :=
  (congrFun (Basis.coe_ofEquivFun _) j).trans ((LinearEquiv.symm_apply_eq _).2
    (centraliserPairing_coordinateGradient hehf j).symm)

end FurtherTheory.GinzburgKazhdan
