/-
The state space of the torus and its operators: the notions of the proofs and the official ones.
-/
import Canon.Lemmas.Export.TQFT.CliffordTorusCore
import Canon.Lemmas.Links2.Proofs.BHMV.OneHandlebody
import Canon.Lemmas.Links2.Proofs.Skein.CoreSkein
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Faithful
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.GenusOneSpace
import Canon.QuantumRep.Colour

/-!
# The state space of the torus

The proofs let the skeins of the torus act on the state space of the standard handlebody of genus
one in `ℝ³`.  Officially they act on the space of the splitting of the 3-sphere along the Clifford
torus.  There is an isomorphism of the two spaces that preserves the vector of the empty link, the
operators of all skeins of the torus and the vectors of the coloured cores.

## Main definitions

* `Published2.Links.GenusOneSpace.stateSpaceEquiv`: the isomorphism.

## Main results

* `Published2.Links.GenusOneSpace.stateSpaceEquiv_vacuum`
* `Published2.Links.GenusOneSpace.stateSpaceEquiv_torusOperator`
* `Published2.Links.GenusOneSpace.stateSpaceEquiv_colour`
* `Published2.Links.GenusOneSpace.meridianEigenvalue_eq`
-/

noncomputable section

open Canon.GenusOneSpace Canon.Skein.Torus Export Polynomial Set WRT
open Published2.Links.GluingEpimorphism (torusSkeinEquiv)
open _root_.Skein (SkeinModule SkeinAlgebra curveClass torusCurve)
open scoped Manifold ContDiff

namespace Published2.Links.GenusOneSpace

variable {R : Type*} [CommRing R] {A : Rˣ}

/-! ### The space of the handlebody in `ℝ³` -/

/-- Every skein of the boundary of the handlebody comes from the standard torus. -/
private theorem exists_inducedMap_eq
    (z : Canon.SkeinAlgebra Canon.FlatTorus.orientedTorus.orientation R A) :
    ∃ x, Canon.SkeinAlgebra.inducedMap R A Canon.FlatTorus.torusDiffeomorph.symm.contMDiff
      Canon.FlatTorus.torusDiffeomorph.symm.injective
      Canon.FlatTorus.isOrientationPreserving_torusDiffeomorph_symm x = z :=
  let t := Canon.FlatTorus.torusDiffeomorph.symm
  have ht := Canon.FlatTorus.isOrientationPreserving_torusDiffeomorph_symm
  ⟨_, Canon.SkeinAlgebra.map_map_of_leftInverse R A t.symm.contMDiff t.symm.injective
    ht.symm_diffeomorph t.contMDiff t.injective ht t.apply_symm_apply z⟩

/-- The vacuum of the proofs is cyclic. -/
private theorem surjective_vacuum (v : Canon.bhmvStateSpace R A [1]) :
    ∃ x, torusOperator A x (vacuum A) = v := by
  obtain ⟨z, hz⟩ := Canon.exists_apply_vector_empty_eq
    (Canon.isTQFTOperator_bhmvRepresentation R A Canon.GenusOneCollar.isBoundaryCollar_collar) v
  obtain ⟨x, rfl⟩ := exists_inducedMap_eq z
  exact ⟨x, hz⟩

/-- A skein kills the vacuum of the proofs if its products with all skeins have the space form
zero. -/
private theorem torusOperator_vacuum_eq_zero {x : Canon.SkeinAlgebra orientation R A}
    (hx : ∀ y, torusFormOfSpace (Canon.Skein.SpaceBracket.spaceBracket A) (y * x) = 0) :
    torusOperator A x (vacuum A) = 0 := by
  refine OneHandlebody.eq_zero_of_forall_emptyPairing
    (Canon.isTQFTOperator_bhmvRepresentation R A Canon.GenusOneCollar.isBoundaryCollar_collar)
    fun z => ?_
  obtain ⟨y, rfl⟩ := exists_inducedMap_eq z
  exact Canon.Skein.SpaceBracket.eq_zero_of_spaceBracket_eq_zero
    ((pairing_apply_apply A y x).trans (hx y))

/-! ### The space of the Clifford torus -/

variable {s : HeegaardSplitting Surface.torusOrientation 1}

/-- The longitude bounds a disc in the second solid torus. -/
private theorem hopfPairing_longitude (hs : IsCliffordSplitting s) (A : Rˣ)
    (u : SkeinModule s.lowerOrientation R A) :
    BHMVSpace.hopfPairing s R A (BHMVSpace.collarAction s R A
        (curveClass Surface.torusOrientation R A (torusCurve 1 0)) u)
        (SkeinModule.mk s.upperOrientation R A ∅) =
      Vacuum.circleValue A •
        BHMVSpace.hopfPairing s R A u (SkeinModule.mk s.upperOrientation R A ∅) := by
  have := s.compactSpace
  obtain ⟨hl, hb⟩ := CliffordTorus.eq_of_isCliffordSplitting hs
  have hab : -Real.log (7 / 5) < Real.log 3 :=
    (neg_neg_of_pos (Real.log_pos (by norm_num))).trans (Real.log_pos (by norm_num))
  have hL := _root_.Skein.coe_ofSet_torusCurve_prod_Icc
    (isCoprime_one_left : IsCoprime 1 (0 : ℤ)) hab
  rw [_root_.Skein.curveClass_torusCurve_eq_mk R A
    (isCoprime_one_left : IsCoprime 1 (0 : ℤ)) hab hL]
  obtain ⟨U, hU⟩ := s.isSplittingCollar.exists_coe_eq_upperCollar_image s.preserves_upper
    (_root_.Skein.FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (torusCurve 1 0 ×ˢ Icc (-Real.log (7 / 5)) (Real.log 3)))
  refine (s.isSplittingCollar.isCollarAction_adjoint_empty s.preserves_lower s.preserves_upper
    s.coe_collar (s.isCollarAction_collarAction R A) (s.isUnionPairing_hopfPairing R A) hU
    u).trans ?_
  have hmk : SkeinModule.mk s.upperOrientation R A U =
      Vacuum.circleValue A • SkeinModule.mk s.upperOrientation R A ∅ := by
    rw [hL, hb] at hU
    generalize s.upperOrientation = o
    revert o U
    rw [Clifford.upper_eq s hl hb]
    exact fun U hU o => (Clifford.mk_upper_longitude o A hU).trans
      (by rw [Vacuum.circleValue, sq, sq, neg_smul])
  exact (congrArg _ hmk).trans (map_smul _ _ _)

/-- The pairing with the empty link of the second solid torus of the Clifford splitting. -/
private theorem exists_pairing (hs : IsCliffordSplitting s) (A : Rˣ) :
    ∃ ψ : BHMVSpace s R A →ₗ[R] R, ψ (BHMVSpace.ofLink s R A ∅) = 1 ∧
      (∀ v, ψ (skeinOperator s R A (curveClass Surface.torusOrientation R A (torusCurve 1 0)) v) =
        Vacuum.circleValue A * ψ v) ∧
      ∀ v, (∀ x, ψ (skeinOperator s R A x v) = 0) → v = 0 := by
  obtain ⟨hl, hb⟩ := CliffordTorus.eq_of_isCliffordSplitting hs
  obtain ⟨e, -, -, he, -⟩ := SkeinModule.exists_linearEquiv_sphere (R := R) s.orientation A
  let φ := (BHMVSpace.hopfPairing s R A).flip (SkeinModule.mk s.upperOrientation R A ∅)
  refine ⟨e.toLinearMap ∘ₗ (BHMVSpace.kernel s R A).liftQ φ fun u hu =>
    LinearMap.congr_fun (LinearMap.mem_ker.1 hu) _, ?_, fun v => ?_, fun v hv => ?_⟩
  · exact (congrArg e (s.hopfPairing_mk_empty_mk_empty R A)).trans he
  · obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (BHMVSpace.kernel s R A) v
    exact (congrArg e (hopfPairing_longitude hs A u)).trans (map_smul e _ _)
  · obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (BHMVSpace.kernel s R A) v
    exact Clifford.mk_eq_zero_of_forall_collarAction s hl hb A fun x =>
      e.map_eq_zero_iff.1 (hv x)

/-- The comparison of the skein algebras preserves the curves of a primitive slope. -/
private theorem torusSkeinEquiv_threaded {p q : ℤ} (h : IsCoprime p q) :
    torusSkeinEquiv R A (threaded A p q) =
      curveClass Surface.torusOrientation R A (torusCurve p q) :=
  (Skein.torusSkeinEquiv_threaded R A h).trans (_root_.Skein.torusThreaded_of_isCoprime R A h)

/-- The values of the pairing at the images of the vector of the empty link are the space form. -/
private theorem exists_pairing_eq (hs : IsCliffordSplitting s) (A : Rˣ) :
    ∃ ψ : BHMVSpace s R A →ₗ[R] R,
      (∀ x, ψ (skeinOperator s R A (torusSkeinEquiv R A x) (BHMVSpace.ofLink s R A ∅)) =
        torusFormOfSpace (Canon.Skein.SpaceBracket.spaceBracket A) x) ∧
      ∀ v, (∀ x, ψ (skeinOperator s R A x v) = 0) → v = 0 := by
  obtain ⟨hl, hb⟩ := CliffordTorus.eq_of_isCliffordSplitting hs
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator R A
  obtain ⟨ψ, h1, hlong, hψ⟩ := exists_pairing hs A
  refine ⟨ψ, fun x => ?_, hψ⟩
  let φ : Canon.SkeinAlgebra orientation R A →ₗ[R] R := ψ ∘ₗ
    LinearMap.applyₗ (BHMVSpace.ofLink s R A ∅) ∘ₗ
      (ρ.comp (torusSkeinEquiv R A).toAlgHom).toLinearMap
  have hφ (y) : φ y = ψ (ρ (torusSkeinEquiv R A y) (BHMVSpace.ofLink s R A ∅)) := rfl
  have hmer : ρ (torusSkeinEquiv R A (threaded A 0 1)) (BHMVSpace.ofLink s R A ∅) =
      Vacuum.circleValue A • BHMVSpace.ofLink s R A ∅ := by
    rw [torusSkeinEquiv_threaded isCoprime_one_right, hρ, Vacuum.circleValue, sq, sq, neg_smul]
    exact Clifford.skeinOperator_meridian_mk_empty s hl hb A
  have hform : IsSpaceForm φ := {
    map_one := by rw [hφ, map_one, map_one, Module.End.one_apply, h1]
    longitude_mul := fun y => by
      rw [hφ, hφ, map_mul, map_mul, Module.End.mul_apply,
        torusSkeinEquiv_threaded isCoprime_one_left, hρ (curveClass _ R A _), hlong]
    mul_meridian := fun y => by
      rw [hφ, hφ, map_mul, map_mul, Module.End.mul_apply, hmer, map_smul, map_smul, smul_eq_mul]
    diagonal := by
      have h := congrArg ψ (Clifford.skeinOperator_torusCurve_one_mk_empty s hl hb A 1)
      rw [hφ, torusSkeinEquiv_threaded isCoprime_one_left, hρ]
      refine h.trans ((map_smul _ _ _).trans ?_)
      refine (congrArg (_ • ·) ((hlong _).trans (congrArg _ h1))).trans ?_
      simp [inv_neg] }
  have hS := isSpaceForm_torusFormOfSpace _ (Canon.Skein.SpaceBracket.spaceBracket_empty A)
  rw [← hρ, ← hφ]
  exact LinearMap.congr_fun (LinearMap.ext_on_range
    (top_le_iff.1 (top_le_span_threadedFamily A)) fun
      | none => hform.map_one.trans hS.map_one.symm
      | some v => (hform.apply_threaded v.1).trans (hS.apply_threaded v.1).symm) x

/-- A skein of the torus kills the vacuum of the proofs exactly when it kills the official vector
of the empty link. -/
private theorem torusOperator_vacuum_eq_zero_iff (hs : IsCliffordSplitting s)
    (x : Canon.SkeinAlgebra orientation R A) :
    torusOperator A x (vacuum A) = 0 ↔
      skeinOperator s R A (torusSkeinEquiv R A x) (BHMVSpace.ofLink s R A ∅) = 0 := by
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator R A
  obtain ⟨ψ, h, hψ⟩ := exists_pairing_eq hs A
  have hmul (y) : torusFormOfSpace (Canon.Skein.SpaceBracket.spaceBracket A) (y * x) =
      ψ (skeinOperator s R A (torusSkeinEquiv R A y)
        (skeinOperator s R A (torusSkeinEquiv R A x) (BHMVSpace.ofLink s R A ∅))) := by
    rw [← h, map_mul, ← hρ, map_mul, hρ, hρ]
    rfl
  refine ⟨fun h0 => hψ _ fun y => ?_, fun h0 => torusOperator_vacuum_eq_zero fun y => ?_⟩
  · obtain ⟨y, rfl⟩ := (torusSkeinEquiv R A).surjective y
    rw [← hmul, ← pairing_apply_apply, h0, map_zero, map_zero]
  · rw [hmul, h0, map_zero, map_zero]

/-! ### The isomorphism -/

/-- The skeins of the torus applied to the vacuum of the proofs. -/
private def vacuumMap (A : Rˣ) :
    Canon.SkeinAlgebra orientation R A →ₗ[R] Canon.bhmvStateSpace R A [1] :=
  LinearMap.applyₗ (vacuum A) ∘ₗ (torusOperator A).toLinearMap

variable (s) in
/-- The skeins of the torus applied to the official vector of the empty link. -/
private def emptyMap (A : Rˣ) : Canon.SkeinAlgebra orientation R A →ₗ[R] BHMVSpace s R A :=
  BHMVSpace.mk s R A ∘ₗ
    (BHMVSpace.collarAction s R A).flip (SkeinModule.mk s.lowerOrientation R A ∅) ∘ₗ
      (torusSkeinEquiv R A).toLinearMap

private theorem surjective_emptyMap (hs : IsCliffordSplitting s) (A : Rˣ) :
    Function.Surjective (emptyMap s A) := fun v => by
  obtain ⟨hl, hb⟩ := CliffordTorus.eq_of_isCliffordSplitting hs
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (BHMVSpace.kernel s R A) v
  obtain ⟨x, rfl⟩ := Clifford.exists_collarAction_empty_eq s hl hb A u
  obtain ⟨y, rfl⟩ := (torusSkeinEquiv R A).surjective x
  exact ⟨y, rfl⟩

private theorem ker_vacuumMap (hs : IsCliffordSplitting s) (A : Rˣ) :
    LinearMap.ker (vacuumMap A) = LinearMap.ker (emptyMap s A) :=
  Submodule.ext fun x => torusOperator_vacuum_eq_zero_iff hs x

/-- **The state space of the torus.**  For the splitting of the 3-sphere along the Clifford torus,
every ring and every value of `A`, the state space of the standard handlebody of genus one in the
proofs is isomorphic to the official space of the torus. -/
def stateSpaceEquiv (hs : IsCliffordSplitting s) (A : Rˣ) :
    Canon.bhmvStateSpace R A [1] ≃ₗ[R] BHMVSpace s R A :=
  ((vacuumMap A).quotKerEquivOfSurjective surjective_vacuum).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (ker_vacuumMap hs A) ≪≫ₗ
      (emptyMap s A).quotKerEquivOfSurjective (surjective_emptyMap hs A)

private theorem stateSpaceEquiv_apply (hs : IsCliffordSplitting s)
    (x : Canon.SkeinAlgebra orientation R A) :
    stateSpaceEquiv hs A (torusOperator A x (vacuum A)) =
      skeinOperator s R A (torusSkeinEquiv R A x) (BHMVSpace.ofLink s R A ∅) := by
  have h : ((vacuumMap A).quotKerEquivOfSurjective surjective_vacuum).symm
      (torusOperator A x (vacuum A)) = Submodule.Quotient.mk x :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  exact congrArg (fun y => (emptyMap s A).quotKerEquivOfSurjective (surjective_emptyMap hs A)
    (Submodule.quotEquivOfEq _ _ (ker_vacuumMap hs A) y)) h

/-- **The operators of skeins of the torus.**  The isomorphism carries the operator of every skein
of the torus in the proofs to the official operator of the same skein, for every ring and every
value of `A`. -/
theorem stateSpaceEquiv_torusOperator (hs : IsCliffordSplitting s)
    (x : Canon.SkeinAlgebra orientation R A) (v : Canon.bhmvStateSpace R A [1]) :
    stateSpaceEquiv hs A (torusOperator A x v) =
      skeinOperator s R A (torusSkeinEquiv R A x) (stateSpaceEquiv hs A v) := by
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator R A
  obtain ⟨y, rfl⟩ := surjective_vacuum v
  rw [← Module.End.mul_apply, ← map_mul, stateSpaceEquiv_apply, stateSpaceEquiv_apply, map_mul,
    ← hρ, map_mul, hρ, hρ]
  rfl

/-- The isomorphism carries the vacuum of the proofs to the official vector of the empty link, for
every ring and every value of `A`. -/
theorem stateSpaceEquiv_vacuum (hs : IsCliffordSplitting s) (A : Rˣ) :
    stateSpaceEquiv hs A (vacuum A) = BHMVSpace.ofLink s R A ∅ := by
  have h := stateSpaceEquiv_apply hs (A := A) 1
  rwa [map_one, map_one, s.skeinOperator_one] at h

variable {K : Type*} [Field K] {A : Kˣ}

/-- The isomorphism carries the vector of the colour `i` of the longitude to the official vector of
the solid torus whose core has the colour `i`, for every natural number `i`. -/
theorem stateSpaceEquiv_colour (hs : IsCliffordSplitting s) (i : ℕ) :
    stateSpaceEquiv hs A (colour A i) = colouredCoreVector hs K A i := by
  rw [CliffordTorus.colouredCoreVector_eq_colour, CliffordTorus.colour, colour,
    stateSpaceEquiv_apply, ← aeval_algHom_apply, torusSkeinEquiv_threaded isCoprime_one_left]

/-- In the proofs the colours may also be negative: the colour `-j - 2` is the opposite of the
colour `j`. -/
theorem colour_neg_sub_two (j : ℤ) : colour A (-j - 2) = -colour A j := by
  rw [colour, colour, Chebyshev.S_neg_sub_two, map_neg, map_neg, LinearMap.neg_apply]

/-- In the proofs the colour `-1` is zero. -/
theorem colour_neg_one : colour A (-1) = 0 := by
  rw [colour, Chebyshev.S_neg_one, map_zero, map_zero, LinearMap.zero_apply]

/-- The eigenvalue of the meridian on the colour `i` in the proofs is the official scalar of the
colour `i`, in every field. -/
theorem meridianEigenvalue_eq (A : Kˣ) (i : ℕ) :
    meridianEigenvalue A i = QuantumRep.peripheralValue (A : K) i := by
  rw [meridianEigenvalue, QuantumRep.peripheralValue, zpow_neg, ← inv_zpow,
    show (2 * (i : ℤ) + 2) = ((2 * i + 2 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, zpow_natCast,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, neg_add']

end Published2.Links.GenusOneSpace
