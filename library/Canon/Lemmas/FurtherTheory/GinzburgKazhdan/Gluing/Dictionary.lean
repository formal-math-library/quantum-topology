/-
Balanced functions as linear forms on tensor products of lattices.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gluing.LegForms
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gluing.MultiBalanced

/-!
# Balanced functions and tensor products

For a balanced function on `G^α × S` the multilinear form on representations that gives it is
balanced over the symmetric algebra `O` of the centraliser sections, so it is a linear form on the
tensor product over `O` of the lattices of the representations.

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_form_of_mem_balancedFunctions`: the linear form.
-/

noncomputable section

open HopfAlgebra WithConv SatakeCategory TensorProduct

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} {S : Set (Module.Dual ℂ G.LieAlg)} {α : Type}
  [DecidableEq α] (hS : HasAbelianCentralisers S)

namespace CyclicFamily

variable (C : CyclicFamily G α)

/-- The translates after a translation of one factor. -/
theorem translate_mul_mulSingle (g : α → PointGroup G) (a : α) (h : PointGroup G) :
    C.translate hS (g * Pi.mulSingle a h) = Function.update (C.translate hS g) a
      (Lattice.const hS (C.rep a)
        (pointAct (C.rep a) h⁻¹ (pointAct (C.rep a) (g a)⁻¹ (C.vec a)))) := by
  funext b
  rcases eq_or_ne b a with rfl | hb
  · rw [Function.update_self, translate, Pi.mul_apply, Pi.mulSingle_eq_same, mul_inv_rev, map_mul,
      Module.End.mul_apply]
  · rw [Function.update_of_ne hb, translate, translate, Pi.mul_apply, Pi.mulSingle_eq_of_ne hb,
      mul_one]

variable [Algebra.Smooth ℂ G.functions]

/-- The derivative of a multilinear form of the translates. -/
theorem legDerivative_eq (z : MultilinearMap (SliceRing S) (fun a ↦ Lattice hS (C.rep a))
    (SliceRing S)) {F : (α → PointGroup G) → S → ℂ}
    (hF : ∀ g s, F g s = sliceEval s (z (C.translate hS g))) (x : centraliserSections S) (a : α)
    (g : α → PointGroup G) (s : S) :
    legDerivative (valueAt s x.1) a F g s = -sliceEval s (z (Function.update (C.translate hS g) a
      (SymmetricAlgebra.ι (SliceRing S) (centraliserSections S) x • C.translate hS g a))) := by
  let l : Lattice hS (C.rep a) →ₗ[SliceRing S] SliceRing S := z.toLinearMap (C.translate hS g) a
  let η : C.rep a →ₗ[ℂ] ℂ :=
    (sliceEval s).toLinearMap ∘ₗ l.restrictScalars ℂ ∘ₗ Lattice.const hS (C.rep a)
  have h : (fun h ↦ F (g * Pi.mulSingle a h) s) = fun h ↦
      η (pointAct (C.rep a) h⁻¹ (pointAct (C.rep a) (g a)⁻¹ (C.vec a))) := funext fun h ↦ by
    rw [hF, C.translate_mul_mulSingle]
    rfl
  rw [legDerivative, h, unitDerivative_apply_pointAct_inv]
  refine congrArg Neg.neg ?_
  have := Lattice.sliceEval_apply l s
    (SymmetricAlgebra.ι (SliceRing S) (centraliserSections S) x • C.translate hS g a)
  rw [Lattice.value_ι_smul, translate, Lattice.value_const] at this
  exact this.symm

variable {N : Type*} [AddCommGroup N] [Module (SliceRing S) N]

omit [DecidableEq α] [Algebra.Smooth ℂ G.functions] in
/-- Multilinear maps are determined by the translates. -/
theorem multilinearMap_ext [Finite α]
    {z z' : MultilinearMap (SliceRing S) (fun a ↦ Lattice hS (C.rep a)) N}
    (h : ∀ g, z (C.translate hS g) = z' (C.translate hS g)) : z = z' :=
  MultilinearMap.ext_of_span_eq_top (g := fun a (g : PointGroup G) ↦
    Lattice.const hS (C.rep a) (pointAct (C.rep a) g⁻¹ (C.vec a)))
    (fun a ↦ Lattice.span_range_const (C.span_eq_top a)) h

end CyclicFamily

variable [Algebra.Smooth ℂ G.functions] [Fintype α]

/-- A balanced function is a linear form on a tensor product of lattices. -/
theorem exists_form_of_mem_balancedFunctions [Nonempty α] {F : (α → PointGroup G) → S → ℂ}
    (hF : F ∈ balancedFunctions S α) :
    ∃ (C : CyclicFamily G α) (y : (⨂[CentraliserAlgebra S] a, Lattice hS (C.rep a))
        →ₗ[SliceRing S] SliceRing S),
      ∀ g s, F g s = sliceEval s (y (PiTensorProduct.tprod _ (C.translate hS g))) := by
  obtain ⟨C, z, hz⟩ := exists_multilinearForm hS (κ := Unit) (F := fun _ ↦ F) fun _ ↦ hF.1
  obtain ⟨y, hy⟩ := exists_linearMap_tprod (O := CentraliserAlgebra S) (z ())
    (apply_update_smul_eq fun x a b w ↦ by
      rw [← smulVar_apply, ← smulVar_apply]
      refine congrArg (fun z' : MultilinearMap _ _ _ ↦ z' w)
        (C.multilinearMap_ext hS fun g ↦ ext_sliceEval fun s ↦ ?_)
      rw [smulVar_apply, smulVar_apply, ← neg_inj, ← C.legDerivative_eq hS (z ()) (hz ()),
        ← C.legDerivative_eq hS (z ()) (hz ())]
      exact hF.2 s _ (x.2 s) g a b)
  exact ⟨C, y, fun g s ↦ by rw [hy, hz]⟩

/-- A regular function with values in a representation whose derivatives along the centralisers are
given by the representation is an equivariant map of a tensor product of lattices. -/
theorem exists_linearMap_of_legDerivative {V : FDComod ℂ G.functions}
    {Φ : (α → PointGroup G) → S → V}
    (hreg : ∀ η : V →ₗ[ℂ] ℂ, (fun g s ↦ η (Φ g s)) ∈ regularFunctions S α)
    (hder : ∀ (s : S) (x : G.LieAlg), (∀ y, s.1 ⁅x, y⁆ = 0) → ∀ (a : α) (η : V →ₗ[ℂ] ℂ) g,
      legDerivative x a (fun g s ↦ η (Φ g s)) g s = -η (V.lieAction x (Φ g s))) :
    ∃ (C : CyclicFamily G α) (Y : (⨂[CentraliserAlgebra S] a, Lattice hS (C.rep a))
        →ₗ[CentraliserAlgebra S] Lattice hS V),
      ∀ g s, Lattice.value hS V s (Y (PiTensorProduct.tprod _ (C.translate hS g))) = Φ g s := by
  let b := Module.finBasis ℂ V
  obtain ⟨C, z, hz⟩ := exists_multilinearForm hS fun k ↦ hreg (b.coord k)
  let Z : MultilinearMap (SliceRing S) (fun a ↦ Lattice hS (C.rep a)) (Lattice hS V) :=
    ∑ k, (LinearMap.toSpanSingleton (SliceRing S) _
      (Lattice.const hS V (b k))).compMultilinearMap (z k)
  have hZ (s : S) (w : ∀ a, Lattice hS (C.rep a)) :
      Lattice.value hS V s (Z w) = ∑ k, sliceEval s (z k w) • b k := by
    simp [Z]
  have hZΦ (g : α → PointGroup G) (s : S) :
      Lattice.value hS V s (Z (C.translate hS g)) = Φ g s := by
    rw [hZ]
    simp only [← hz]
    exact b.sum_repr (Φ g s)
  refine ⟨C, PiTensorProduct.lift (ofEquivariant Z (apply_update_smul fun a x w ↦ ?_)),
    fun g s ↦ ?_⟩
  · rw [← smulVar_apply]
    refine congrArg (fun z' : MultilinearMap _ _ _ ↦ z' w) (C.multilinearMap_ext hS
      (z' := (Algebra.lsmul (SliceRing S) (SliceRing S) (Lattice hS V)
        (SymmetricAlgebra.ι (SliceRing S) (centraliserSections S) x)).compMultilinearMap Z)
      fun g ↦ Lattice.ext_value fun s ↦ ?_)
    have h (k) := C.legDerivative_eq hS (z k) (hz k) x a g s
    simp only [hder s _ (x.2 s), neg_inj] at h
    rw [smulVar_apply, hZ]
    simp only [← h]
    refine (b.sum_repr _).trans ?_
    rw [← hZΦ]
    exact (Lattice.value_ι_smul hS V s x _).symm
  · rw [PiTensorProduct.lift.tprod, ofEquivariant_apply, hZΦ]

/-- A linear family of regular functions whose derivatives along the centralisers are given by the
action on the parameter is a form on the lattice of the parameters and a tensor product. -/
theorem exists_form_of_legDerivative {V : FDComod ℂ G.functions}
    {Ψ : V →ₗ[ℂ] (α → PointGroup G) → S → ℂ} (hreg : ∀ v, Ψ v ∈ regularFunctions S α)
    (hder : ∀ (s : S) (x : G.LieAlg), (∀ y, s.1 ⁅x, y⁆ = 0) → ∀ (a : α) (v : V) g,
      legDerivative x a (Ψ v) g s = -Ψ (V.lieAction x v) g s) :
    ∃ (C : CyclicFamily G α) (y : Lattice hS V ⊗[CentraliserAlgebra S]
        (⨂[CentraliserAlgebra S] a, Lattice hS (C.rep a)) →ₗ[SliceRing S] SliceRing S),
      ∀ v g s, Ψ v g s = sliceEval s
        (y (Lattice.const hS V v ⊗ₜ PiTensorProduct.tprod _ (C.translate hS g))) := by
  let b := Module.finBasis ℂ V
  obtain ⟨C, z, hz⟩ := exists_multilinearForm hS fun k ↦ hreg (b k)
  let c (k) : FormModule (SliceRing S) (CentraliserAlgebra S) (Lattice hS V) (SliceRing S) :=
    Lattice.lift hS (Algebra.linearMap ℂ (SliceRing S) ∘ₗ b.coord k)
  let Z : MultilinearMap (SliceRing S) (fun a ↦ Lattice hS (C.rep a))
      (FormModule (SliceRing S) (CentraliserAlgebra S) (Lattice hS V) (SliceRing S)) :=
    ∑ k, (LinearMap.toSpanSingleton (SliceRing S) _ (c k)).compMultilinearMap (z k)
  have hZ (s : S) (w : ∀ a, Lattice hS (C.rep a)) (v : V) :
      sliceEval s (Z w (Lattice.const hS V v)) = ∑ k, sliceEval s (z k w) * b.coord k v := by
    have h : Z w = ∑ k, z k w • c k := by simp [Z]
    rw [h]
    refine (congrArg (sliceEval s) (LinearMap.sum_apply Finset.univ
      (fun k ↦ z k w • (show Lattice hS V →ₗ[SliceRing S] SliceRing S from c k)) _)).trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ (map_mul (sliceEval s) (z k w) _).trans ?_
    refine congrArg (sliceEval s (z k w) * ·) ((congrArg (sliceEval s)
      (Lattice.lift_const _ v)).trans ?_)
    exact (sliceEval s).commutes _
  have hZΨ (g : α → PointGroup G) (s : S) (v : V) :
      sliceEval s (Z (C.translate hS g) (Lattice.const hS V v)) = Ψ v g s := by
    rw [hZ]
    simp only [← hz]
    conv_rhs => rw [← b.sum_repr v, map_sum]
    simp [mul_comm]
  refine ⟨C, uncurryForm (PiTensorProduct.lift (ofEquivariant Z
    (apply_update_smul fun a x w ↦ ?_))), fun v g s ↦ ?_⟩
  · rw [← smulVar_apply]
    refine congrArg (fun z' : MultilinearMap _ _ _ ↦ z' w) (C.multilinearMap_ext hS
      (z' := (Algebra.lsmul (SliceRing S) (SliceRing S) (FormModule (SliceRing S)
        (CentraliserAlgebra S) (Lattice hS V) (SliceRing S))
        (SymmetricAlgebra.ι (SliceRing S) (centraliserSections S) x)).compMultilinearMap Z)
      fun g ↦ Lattice.hom_ext fun v ↦ ext_sliceEval fun s ↦ ?_)
    have h (k) := C.legDerivative_eq hS (z k) (hz k) x a g s
    simp only [hder s _ (x.2 s), neg_inj] at h
    have h' : sliceEval s (Z (C.translate hS g) (SymmetricAlgebra.ι (SliceRing S)
        (centraliserSections S) x • Lattice.const hS V v)) =
          Ψ (V.lieAction (valueAt s x.1) v) g s := by
      refine (Lattice.sliceEval_apply (Z (C.translate hS g)) s _).trans ?_
      rw [Lattice.value_ι_smul, Lattice.value_const]
      exact hZΨ g s _
    refine ((congrArg (fun n ↦ sliceEval s (n (Lattice.const hS V v)))
      (smulVar_apply (SymmetricAlgebra.ι (SliceRing S) (centraliserSections S) x) a Z
        (C.translate hS g))).trans (hZ s _ v)).trans (Eq.trans ?_ h'.symm)
    simp only [← h]
    conv_rhs => rw [← b.sum_repr v, map_sum, map_sum]
    simp [mul_comm]
  · rw [uncurryForm_tmul, PiTensorProduct.lift.tprod, ofEquivariant_apply, hZΨ]

end FurtherTheory.GinzburgKazhdan
