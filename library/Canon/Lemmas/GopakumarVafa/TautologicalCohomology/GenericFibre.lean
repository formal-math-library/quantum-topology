import Canon.Lemmas.GopakumarVafa.TautologicalCohomology.Chart
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Topology.KrullDimension

/-!
# The generic fibre of a proper map from a curve to the projective line

The generic fibre of a closed map from a Noetherian space of dimension at most one is finite, so a
proper map from a curve to the line is finite over an open containing the generic point.

## Main results

* `GromovWitten.finite_preimage_singleton`, `GromovWitten.isIntegral_projectiveLine`.
* `GromovWitten.finite_app_of_le`: finiteness over smaller affine opens.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace GromovWitten

/-- In a space of dimension at most one a closed map has finite preimage of a point that is not
closed. -/
theorem finite_preimage_singleton {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NoetherianSpace X] [T0Space X] {φ : X → Y} (hcl : IsClosedMap φ)
    (hdim : topologicalKrullDim X ≤ 1) {η : Y} (hη : ¬IsClosed ({η} : Set Y)) :
    (φ ⁻¹' {η}).Finite := by
  refine Set.Finite.of_finite_image
    (NoetherianSpace.finite_irreducibleComponents (α := X) |>.subset ?_)
    (f := fun x : X => closure ({x} : Set X)) fun x _ y _ h => ?_
  swap
  · exact ((isGenericPoint_closure (x := x)).eq (show IsGenericPoint y (closure {x}) from
      h.symm))
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨isIrreducible_singleton.closure, fun Z hZ hle => ?_⟩
  by_contra hne
  obtain ⟨z, hz, hzcl⟩ := IsClosed.exists_closed_singleton (isClosed_closure (s := ({y} : Set X)))
    ⟨y, subset_closure rfl⟩
  have hzy : ({z} : Set X) ≠ closure {y} := fun h => by
    refine hη ?_
    have hy' : z = y := ((Set.ext_iff.1 h y).2 (subset_closure rfl) : y = z).symm
    subst hy'
    have := hcl {z} hzcl
    rwa [Set.image_singleton, show φ z = η from hy] at this
  let a : IrreducibleCloseds X := ⟨{z}, isIrreducible_singleton, hzcl⟩
  let b : IrreducibleCloseds X := ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩
  let c : IrreducibleCloseds X := ⟨closure Z, hZ.closure, isClosed_closure⟩
  have hab : a < b := by
    refine lt_of_le_of_ne (fun x hx => ?_) fun e => hzy (congrArg SetLike.coe e)
    rw [show x = z from hx]
    exact hz
  have hbc : b < c := by
    refine lt_of_le_of_ne (hle.trans subset_closure) fun e => hne ?_
    exact subset_closure.trans (congrArg SetLike.coe e).ge
  let s : LTSeries (IrreducibleCloseds X) :=
    { length := 2
      toFun := ![a, b, c]
      step := Fin.forall_fin_two.2 ⟨hab, hbc⟩ }
  have h2 : ((2 : ℕ) : WithBot ℕ∞) ≤ 1 :=
    (Order.LTSeries.length_le_krullDim s).trans hdim
  norm_cast at h2

variable (k : Type) [Field k]

/-- The functions on a standard chart have no zero divisors. -/
theorem isDomain_standardChart (i : Fin 2) :
    IsDomain Γ((projectiveLine k).left, standardChart k i) :=
  ((Proj.basicOpenIsoAway (grading 1 k) (X i)
    (coordinate_mem 1 k i) one_pos).commRingCatIsoToRingEquiv.symm.trans
      (projectiveLine.chartEquiv k i).symm).toMulEquiv.isDomain _

/-- A line with a generic point is integral. -/
theorem isIntegral_projectiveLine {η : (projectiveLine k).left}
    (hη : IsGenericPoint η Set.univ) : IsIntegral (projectiveLine k).left := by
  have : IrreducibleSpace (projectiveLine k).left :=
    { toNonempty := ⟨η⟩
      isPreirreducible_univ := hη.isIrreducible.2 }
  have (x : (projectiveLine k).left) :
      _root_.IsReduced ((projectiveLine k).left.presheaf.stalk x) := by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1
      ((iSup_standardChart_eq_top k).ge (show x ∈ (⊤ : (projectiveLine k).left.Opens) from trivial))
    have := isDomain_standardChart k i
    let : Algebra Γ((projectiveLine k).left, standardChart k i)
        ((projectiveLine k).left.presheaf.stalk x) :=
      ((projectiveLine k).left.presheaf.germ (standardChart k i) x hi).hom.toAlgebra
    have := (isAffineOpen_standardChart k i).isLocalization_stalk ⟨x, hi⟩
    have : IsDomain ((projectiveLine k).left.presheaf.stalk x) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors _
        (((isAffineOpen_standardChart k i).primeIdealOf ⟨x, hi⟩).asIdeal.primeCompl_le_nonZeroDivisors)
    infer_instance
  have := isReduced_of_isReduced_stalk (projectiveLine k).left
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- The generic point lies in every chart. -/
theorem mem_standardChart {η : (projectiveLine k).left} (hη : IsGenericPoint η Set.univ)
    (i : Fin 2) : η ∈ standardChart k i := by
  have := isDomain_standardChart k i
  refine (hη.mem_open_set_iff (standardChart k i).isOpen).2 ?_
  rw [Set.univ_inter]
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have h' : standardChart k i = ⊥ := Opens.ext h
  have : Subsingleton Γ((projectiveLine k).left, standardChart k i) := by
    rw [h']
    exact CommRingCat.subsingleton_of_isTerminal
      ((projectiveLine k).left.sheaf.isTerminalOfEmpty)
  exact false_of_nontrivial_of_subsingleton Γ((projectiveLine k).left, standardChart k i)

/-- The generic point is not closed. -/
theorem not_isClosed_genericPoint {η : (projectiveLine k).left}
    (hη : IsGenericPoint η Set.univ) : ¬IsClosed ({η} : Set (projectiveLine k).left) := fun h => by
  have huniv : ({η} : Set (projectiveLine k).left) = Set.univ := h.closure_eq.symm.trans hη
  have hall : ∀ x : (projectiveLine k).left, x = η := fun x => huniv.ge (Set.mem_univ x)
  have hb : (projectiveLine k).left.basicOpen (coordinateRatio k 0 1) = standardChart k 0 := by
    rw [basicOpen_coordinateRatio_eq]
    exact inf_eq_left.2 fun x _ => hall x ▸ mem_standardChart k hη 1
  have hu : IsUnit (coordinateRatio k 0 1) :=
    RingedSpace.isUnit_of_isUnit_germ _ _ _ fun x hx =>
      ((projectiveLine k).left.mem_basicOpen _ x hx).1 (hb.ge hx)
  have := hu.map (chartEval k 0)
  rw [chartEval_ratio] at this
  exact not_isUnit_zero this

variable {k}

/-- Over an affine open in an open over which a morphism is finite, the preimage is affine and
the functions on it are a finite module. -/
theorem finite_app_of_le {X Y : Scheme} (f : X ⟶ Y) {V V' : Y.Opens} [IsFinite (f ∣_ V)]
    (hle : V' ≤ V) (hV' : IsAffineOpen V') :
    IsAffineOpen (f ⁻¹ᵁ V') ∧ (f.app V').hom.Finite := by
  obtain ⟨U, rfl⟩ : ∃ U : V.toScheme.Opens, V.ι ''ᵁ U = V' :=
    ⟨V.ι ⁻¹ᵁ V', (V.ι.image_preimage_eq_opensRange_inf V').trans
      (by rw [Scheme.Opens.opensRange_ι, inf_eq_right.2 hle])⟩
  have hU : IsAffineOpen U := (V.ι.isAffineOpen_iff_of_isOpenImmersion).1 hV'
  refine ⟨image_morphismRestrict_preimage f V U ▸
    (hU.preimage (f ∣_ V)).image_of_isOpenImmersion (f ⁻¹ᵁ V).ι, ?_⟩
  have h := (f ∣_ V).finite_app U hU
  rw [morphismRestrict_app] at h
  let e := asIso (X.presheaf.map (eqToHom (image_morphismRestrict_preimage f V U)).op)
  have := (RingHom.Finite.of_surjective e.inv.hom
    (ConcreteCategory.bijective_of_isIso e.inv).2).comp h
  change ((f.app (V.ι ''ᵁ U) ≫ e.hom) ≫ e.inv).hom.Finite at this
  rwa [Category.assoc, e.hom_inv_id, Category.comp_id] at this

end GromovWitten

end
