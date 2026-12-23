import Canon.FurtherTheory.StolzTeichner.CSManifold
import Canon.Lemmas.ExteriorAlgebra.Supercommute
import Canon.Lemmas.Supergeometry.SuperDomain

/-!
# Superdomains with complex functions

An open subset `W` of `ℝ^p` with the sheaf `C^∞(·, ℂ) ⊗ Λ[θ₁, …, θ_q]` is a supermanifold of
dimension `p|q` with complex functions.

## Main definitions

* `FurtherTheory.CSManifold.superDomain p q W`: the supermanifold.
* `FurtherTheory.CSManifold.domainTrivialization p q W`: its trivialisation.
* `FurtherTheory.CSManifold.evenCoord i`, `FurtherTheory.CSManifold.oddCoord j`: its coordinates.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

namespace CSManifold

variable {p q : ℕ}

theorem involute_mem {W : Opens (EuclideanSpace ℝ (Fin p))} (f : grassmannFunctions p q W) :
    (fun x => CliffordAlgebra.involute (f.1 x)) ∈ grassmannFunctions p q W := fun s => by
  have h : ∀ x, (grassmannBasis q).repr (CliffordAlgebra.involute (f.1 x)) s =
      ∑ t, (grassmannBasis q).repr (f.1 x) t *
        (grassmannBasis q).repr (CliffordAlgebra.involute (grassmannBasis q t)) s := fun x => by
    conv_lhs => rw [← (grassmannBasis q).sum_repr (f.1 x)]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
  simp only [h]
  exact contMDiff_finsetSum fun t _ => contMDiff_mul_complex (f.2 t) contMDiff_const

/-- The superalgebra of functions of a superdomain. -/
def domainAlgebra (p q : ℕ) (W : Opens (EuclideanSpace ℝ (Fin p))) : ComplexSuperalgebra.{0} where
  carrier := grassmannFunctions p q W
  parity := AlgEquiv.ofBijective
    { toFun := fun f => ⟨fun x => CliffordAlgebra.involute (f.1 x), involute_mem f⟩
      map_one' := Subtype.ext (funext fun _ => map_one CliffordAlgebra.involute)
      map_mul' := fun _ _ => Subtype.ext (funext fun _ => map_mul CliffordAlgebra.involute _ _)
      map_zero' := Subtype.ext (funext fun _ => map_zero CliffordAlgebra.involute)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add CliffordAlgebra.involute _ _)
      commutes' := fun r => Subtype.ext (funext fun _ =>
        AlgHom.commutes CliffordAlgebra.involute (r : ℂ)) }
    (Function.Involutive.bijective fun _ =>
      Subtype.ext (funext fun _ => CliffordAlgebra.involute_involutive _))
  parity_parity _ := Subtype.ext (funext fun _ => CliffordAlgebra.involute_involutive _)
  even_comm a b h := Subtype.ext (funext fun x =>
    (ExteriorAlgebra.commute_of_involute_eq_self (b.1 x)
      (congrFun (congrArg Subtype.val h) x)).symm)
  odd_comm a b h := Subtype.ext (funext fun x => by
    have := ExteriorAlgebra.mul_eq_mul_involute_of_involute_eq_neg
      (CliffordAlgebra.involute (b.1 x)) (congrFun (congrArg Subtype.val h) x)
    exact (this.trans (congrArg _ (CliffordAlgebra.involute_involutive _))).symm)
  coe_smul r a := rfl
  parity_smul c a := Subtype.ext (funext fun _ => map_smul CliffordAlgebra.involute _ _)

/-- The restriction of functions to a smaller open set. -/
def domainRestrict {V V' : Opens (EuclideanSpace ℝ (Fin p))} (h : V ≤ V') :
    ComplexSuperalgebra.Hom (domainAlgebra p q V') (domainAlgebra p q V) where
  toAlgHom :=
    { toFun := fun f => ⟨fun x => f.1 (Opens.inclusion h x), fun s =>
        (f.2 s).comp (contMDiff_inclusion h)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  map_parity _ := rfl

open Supermanifold (openImage openImage_mono chartPreimage)

theorem superDomain_glue (p q : ℕ) (W : Opens (EuclideanSpace ℝ (Fin p))) {ι : Type}
    (U : ι → Opens W) (s : ∀ i, domainAlgebra p q (openImage (U i)))
    (hs : ∀ i j, domainRestrict (openImage_mono (inf_le_left : U i ⊓ U j ≤ U i)) (s i) =
      domainRestrict (openImage_mono (inf_le_right : U i ⊓ U j ≤ U j)) (s j)) :
    ∃! a : domainAlgebra p q (openImage (iSup U)),
      ∀ i, domainRestrict (openImage_mono (le_iSup U i)) a = s i := by
  have hcov : ∀ x : openImage (iSup U), ∃ i, x.1 ∈ openImage (U i) := fun x => by
    obtain ⟨w, hw, hwx⟩ := x.2
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hw
    exact ⟨i, w, hi, hwx⟩
  choose c hc using hcov
  have hag : ∀ (x : openImage (iSup U)) i (hi : x.1 ∈ openImage (U i)),
      (s (c x)).1 ⟨x.1, hc x⟩ = (s i).1 ⟨x.1, hi⟩ := fun x i hi => by
    have hm : x.1 ∈ openImage (U (c x) ⊓ U i) := by
      obtain ⟨w, hw, hwx⟩ := hc x
      obtain ⟨w', hw', hwx'⟩ := hi
      obtain rfl := Subtype.ext (hwx.trans hwx'.symm)
      exact ⟨w, ⟨hw, hw'⟩, hwx⟩
    exact congrFun (congrArg Subtype.val (hs (c x) i)) ⟨x.1, hm⟩
  let a : openImage (iSup U) → ExteriorAlgebra ℂ (Fin q → ℂ) := fun x => (s (c x)).1 ⟨x.1, hc x⟩
  have ha : a ∈ grassmannFunctions p q (openImage (iSup U)) := fun t x => by
    classical
    let r : EuclideanSpace ℝ (Fin p) → ℂ := fun y =>
      if hy : y ∈ openImage (iSup U) then (grassmannBasis q).repr (a ⟨y, hy⟩) t else 0
    have e₁ : (fun y : openImage (iSup U) => (grassmannBasis q).repr (a y) t) =
        fun y => r y.1 := funext fun y => by simp only [r, dif_pos y.2]
    have e₂ : (fun y : openImage (U (c x)) => r y.1) =
        fun y => (grassmannBasis q).repr ((s (c x)).1 y) t := funext fun y => by
      have hy : y.1 ∈ openImage (iSup U) := openImage_mono (le_iSup U (c x)) y.2
      simp only [r, dif_pos hy, a, hag ⟨y.1, hy⟩ (c x) y.2]
    rw [e₁]
    refine (contMDiffAt_subtype_iff (f := r)).mpr ?_
    have := (s (c x)).2 t ⟨x.1, hc x⟩
    rw [← e₂] at this
    exact (contMDiffAt_subtype_iff (f := r) (x := (⟨x.1, hc x⟩ : openImage (U (c x))))).mp this
  refine ⟨⟨a, ha⟩, fun i => Subtype.ext (funext fun x =>
      hag ⟨x.1, openImage_mono (le_iSup U i) x.2⟩ i x.2),
    fun b hb => Subtype.ext (funext fun x => ?_)⟩
  exact congrFun (congrArg Subtype.val (hb (c x))) ⟨x.1, hc x⟩

/-- The open set `W` as an open subset of itself. -/
def topChart (W : Opens (EuclideanSpace ℝ (Fin p))) : (⊤ : Opens W) ≃ₜ W where
  toFun := Subtype.val
  invFun w := ⟨w, trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem openImage_chartPreimage_topChart {V W : Opens (EuclideanSpace ℝ (Fin p))} (h : V ≤ W) :
    openImage (chartPreimage (topChart W) V) = V := by
  refine le_antisymm ?_ fun y hy => ⟨⟨y, h hy⟩, ⟨⟨⟨y, h hy⟩, trivial⟩, hy, rfl⟩, rfl⟩
  rintro _ ⟨w, ⟨u, hu, rfl⟩, rfl⟩
  exact hu

/-- The functions on an open subset of `W`. -/
def topTriv (q : ℕ) {V W : Opens (EuclideanSpace ℝ (Fin p))} (h : V ≤ W) :
    domainAlgebra p q (openImage (chartPreimage (topChart W) V)) ≃ₐ[ℂ] grassmannFunctions p q V :=
  AlgEquiv.ofAlgHom (domainRestrict (openImage_chartPreimage_topChart h).ge).toAlgHom
    (domainRestrict (openImage_chartPreimage_topChart h).le).toAlgHom rfl rfl

/-- The superdomain `W^{p|q}`. -/
def superDomain (p q : ℕ) (W : Opens (EuclideanSpace ℝ (Fin p))) : CSManifold.{0} where
  space := W
  evenDim := p
  oddDim := q
  functions U := domainAlgebra p q (openImage U)
  restrict h := domainRestrict (openImage_mono h)
  restrict_refl _ _ := rfl
  restrict_restrict _ _ _ := rfl
  glue U s hs := superDomain_glue p q W U s hs
  locallyTrivial _ := ⟨{
    domain := ⊤
    image := W
    chart := topChart W
    triv := fun _ => topTriv q
    triv_parity := fun _ _ _ _ => rfl
    triv_restrict := fun _ _ _ _ _ _ => rfl }, trivial⟩

/-- The identity as a trivialisation of a superdomain. -/
def domainTrivialization (p q : ℕ) (W : Opens (EuclideanSpace ℝ (Fin p))) :
    (superDomain p q W).Trivialization p q where
  domain := ⊤
  image := W
  chart := topChart W
  triv _ := topTriv q
  triv_parity _ _ _ _ := rfl
  triv_restrict _ _ _ _ _ _ := rfl

/-- The even coordinates of a superdomain. -/
def evenCoord {W : Opens (EuclideanSpace ℝ (Fin p))} (i : Fin p) :
    (superDomain p q W).functions ⊤ :=
  (⟨fun x => algebraMap ℂ _ ((x.1 i : ℝ) : ℂ), fun s => by
    have h : ∀ x : openImage (⊤ : Opens W),
        (grassmannBasis q).repr (algebraMap ℂ _ ((x.1 i : ℝ) : ℂ)) s =
          ((x.1 i : ℝ) : ℂ) * (grassmannBasis q).repr 1 s := fun x => by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    simp only [h]
    refine contMDiff_mul_complex (fun x => contMDiffAt_subtype_iff
      (f := fun y : EuclideanSpace ℝ (Fin p) => ((y i : ℝ) : ℂ)).2 ?_) contMDiff_const
    exact (Complex.ofRealCLM.contDiff.comp
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).contDiff).contMDiff x.1⟩ :
    grassmannFunctions p q (openImage ⊤))

/-- The odd coordinates of a superdomain. -/
def oddCoord {W : Opens (EuclideanSpace ℝ (Fin p))} (j : Fin q) :
    (superDomain p q W).functions ⊤ :=
  (⟨fun _ => ExteriorAlgebra.ι ℂ (Pi.single j 1), fun _ => contMDiff_const⟩ :
    grassmannFunctions p q (openImage ⊤))

end CSManifold

end FurtherTheory
