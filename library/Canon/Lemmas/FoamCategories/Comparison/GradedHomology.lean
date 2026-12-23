/-
The gradings of the homology of the factorizations of webs.
-/
import Canon.Lemmas.FoamCategories.Comparison.GradedBimodules
import Mathlib.Algebra.DirectSum.Module

/-!
# Graded homology of factorizations

Modulo an ideal of the ring of the boundary the homogeneous cycles of each parity and degree of
the factorization of a web give classes in its homology.  A map of modules that lifts to a morphism of degree `d` raises
the degree of every class by `d`, so the maps of foams of degree `d` do.

## Main definitions

* `FoamCat.MarkedWeb.homologyPiece`: the classes of the cycles of a parity and a degree.

## Main results

* `FoamCat.MarkedWeb.homologyMap_mem_homologyPiece`: homogeneous lifts move them by their degree.
* `FoamCat.homologyMap_foamQuotMap_mem_homologyPiece`: foams move them by their degree.
-/

noncomputable section

namespace FoamCat

open MvPolynomial

namespace MarkedWeb

variable {B : Type} {col : B → ℕ} {k : Type} [Field k] {W W' : MarkedWeb B col} {N : ℕ}
  {w : MvPolynomial W.BoundaryVar k} {hexact : Koszul.IsExact (W.rowRight k)}
  {hW : ∑ r, W.rowLeft k N r * W.rowRight k r = W.boundaryInclusion k w}
  {hexact' : Koszul.IsExact (W'.rowRight k)}
  {hW' : ∑ r, W'.rowLeft k N r * W'.rowRight k r = W'.boundaryInclusion k w}
  {J : Ideal (MvPolynomial W.BoundaryVar k)}

/-- The homology of the factorization of a web is a vector space over the field. -/
instance instModuleHomology : Module k ((W.stabilisation N w hexact hW).homology J) :=
  Module.compHom _ (C : k →+* MvPolynomial W.BoundaryVar k)

variable (hJ : ∀ r ∈ J, ∀ e, weightedHomogeneousComponent varDegree e r ∈ J)
include hJ

omit hJ

variable (W N w hexact hW J) in
/-- The classes of the cycles of parity `ε` and degree `j`. -/
def homologyPiece (ε : ZMod 2) (j : ℤ) :
    Submodule k ((W.stabilisation N w hexact hW).homology J) where
  carrier := {q | ∃ (x : (W.stabilisation N w hexact hW).Space)
    (hx : Submodule.Quotient.mk x ∈ (W.stabilisation N w hexact hW).cycles J),
    (show W.Space k from x) ∈ W.piece k N ε j ∧
      Submodule.Quotient.mk ⟨Submodule.Quotient.mk x, hx⟩ = q}
  add_mem' := by
    rintro _ _ ⟨x, hx, hxp, rfl⟩ ⟨y, hy, hyp, rfl⟩
    exact ⟨x + y, Submodule.add_mem _ hx hy,
      (W.piece k N ε j).add_mem hxp hyp, rfl⟩
  zero_mem' := ⟨0, Submodule.zero_mem _, (W.piece k N ε j).zero_mem, rfl⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, hxp, rfl⟩
    refine ⟨(C c : MvPolynomial W.BoundaryVar k) • x,
      Submodule.smul_mem _ (C c : MvPolynomial W.BoundaryVar k) hx, ?_, rfl⟩
    have hc := (W.piece k N ε j).smul_mem c hxp
    convert hc using 1
    exact Finsupp.ext fun S => (congrArg (· * (show W.Space k from x) S)
      (W.boundaryInclusion k |>.commutes c)).trans (smul_eq_C_mul _ _).symm

variable (hJ : ∀ r ∈ J, ∀ e, weightedHomogeneousComponent varDegree e r ∈ J)
include hJ

omit hJ in
/-- A class is zero exactly if its cycle is a boundary modulo the ideal. -/
theorem homologyClass_eq_zero_iff {y : (W.stabilisation N w hexact hW).Space}
    (hy : Submodule.Quotient.mk y ∈ (W.stabilisation N w hexact hW).cycles J) :
    (Submodule.Quotient.mk ⟨Submodule.Quotient.mk y, hy⟩ :
        (W.stabilisation N w hexact hW).homology J) = 0 ↔
      y ∈ LinearMap.range (W.stabilisation N w hexact hW).d ⊔ J •
        (⊤ : Submodule (MvPolynomial W.BoundaryVar k) (W.stabilisation N w hexact hW).Space) := by
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    refine Submodule.mem_sup.2 ⟨_, ⟨u, rfl⟩, _, neg_mem ((Submodule.Quotient.eq _).1
      (show Submodule.Quotient.mk ((W.stabilisation N w hexact hW).d u) = Submodule.Quotient.mk y
        from hu)), ?_⟩
    exact (congrArg (_ + ·) (neg_sub _ _)).trans (add_sub_cancel _ _)
  · intro h
    obtain ⟨_, ⟨u, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.1 h
    refine ⟨Submodule.Quotient.mk u, ((Submodule.Quotient.eq _).2 ?_ : _)⟩
    rw [sub_add_cancel_left]
    exact neg_mem hv

omit hJ

/-- **A map with a lift of degree `d` raises degrees by `d`.** -/
theorem homologyMap_mem_homologyPiece
    {φ : (W.stabilisation N w hexact hW).Quot →ₗ[MvPolynomial W.BoundaryVar k]
      (W'.stabilisation N w hexact' hW').Quot} {d : ℤ}
    {f : W.Space k →ₗ[k] W'.Space k}
    {F : (W.stabilisation N w hexact hW).Space →ₗ[MvPolynomial W.BoundaryVar k]
      (W'.stabilisation N w hexact' hW').Space}
    (hf : IsMorphism N f d) (hF : Koszul.Stabilisation.IsLift φ F) (hFf : ∀ x, F x = f x)
    {ε : ZMod 2} {j : ℤ} {q : (W.stabilisation N w hexact hW).homology J}
    (hq : q ∈ W.homologyPiece N w hexact hW J ε j) :
    Koszul.Stabilisation.homologyMap J φ q ∈ W'.homologyPiece N w hexact' hW' J ε (j + d) := by
  obtain ⟨x, hx, hxp, rfl⟩ := hq
  rw [Koszul.Stabilisation.homologyMap_eq J hF, Koszul.Stabilisation.classMap_mk]
  refine ⟨F x, Koszul.Stabilisation.fibreMap_mem_cycles J hF.comm hx, ?_, rfl⟩
  have h := hf.2.1 ε j _ hxp
  rw [add_zero] at h
  exact (hFf x).symm ▸ h

end MarkedWeb

open PresentedBicategory SymModel

variable {n : ℕ} {w w' : List WebStep} {l l' : List ℕ}
  (h : wordAct (webAct n) w (some l) = some l')
  (h' : wordAct (webAct n) w' (some l) = some l')
  {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {x : Fin n → K}

/-- **The maps of homology of foams of degree `d` raise degrees by `d`.** -/
theorem homologyMap_foamQuotMap_mem_homologyPiece {hx : AlgebraicIndependent k x}
    {hl : l.sum ≤ n} (N : ℕ) {m : FoamCell k} {d : ℤ}
    {hm : m ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l) w w'}
    (hdeg : m ∈ PreCell.homogeneousPart k FoamGen.degree d)
    {J : Ideal (MvPolynomial (Σ b, Fin (endColour l l' b)) k)} {ε : ZMod 2} {j : ℤ}
    {q : (wordStabilisation h k N).homology J}
    (hq : q ∈ (wordWeb h).homologyPiece N (endPotential k l l' N) (isExact_rowRight_wordWeb h)
      (sum_rowLeft_mul_rowRight_wordWeb h N) J ε j) :
    Koszul.Stabilisation.homologyMap J (foamQuotMap h h' hx hl N m hm) q ∈
      (wordWeb h').homologyPiece N (endPotential k l l' N) (isExact_rowRight_wordWeb h')
        (sum_rowLeft_mul_rowRight_wordWeb h' N) J ε (j + d) := by
  obtain ⟨f, F, hf, hF, hFf⟩ := exists_isLift_isMorphism_foamQuotMap h h' (hx := hx) (hl := hl) N
    (hm := hm) hdeg
  exact MarkedWeb.homologyMap_mem_homologyPiece hf hF hFf hq

end FoamCat

end
