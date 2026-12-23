/-
The weighted colours of the comparison as linear forms on the algebras.
-/
import Canon.Lemmas.HandleCalculus.TripletDichromatic.RepDimensions
import Canon.Lemmas.TensorCat.HomTrace

/-!
# Weighted sums of characters

A colour is a weighted sum of simple representations and acts on a bead through the weighted sum
of their characters.  For the Kirby colour of a semisimple algebra this form is the trace of left
multiplication; for the image colour of a restriction along `φ : A → B` it is that trace on `B`
after `φ`.

## Main results

* `HandleCalculus.trace_rho_eq_sum_finrank_hom`: a character through the simple classes.
* `HandleCalculus.sum_ribbonScalarDim_mul_trace`, `HandleCalculus.sum_imageKirbyColour_mul_trace`.
-/

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory TensorCat TensorProduct

noncomputable section

namespace HandleCalculus

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {A : Type u} [Ring A]
  [HopfAlgebra k A] [FiniteDimensional k A] [IsSemisimpleRing A]

omit [CharZero k] in
/-- A character is the sum of the simple characters weighted by the dimensions of the spaces of
morphisms from the simple representations. -/
theorem trace_rho_eq_sum_finrank_hom [Fintype (SimpleClass (Hopf.FDRep k A))]
    (M : Hopf.FDRep k A) (x : A) :
    LinearMap.trace k M.V (M.ρ x) = ∑ a : SimpleClass (Hopf.FDRep k A),
      (Module.finrank k (a.out ⟶ M) : k) * LinearMap.trace k a.out.V (a.out.ρ x) := by
  classical
  have : IsFusion k (Hopf.FDRep k A) := isFusion_fdRep
  let := IsLocallyFinite.hasKernels k (Hopf.FDRep k A)
  obtain ⟨D⟩ := nonempty_decomposition_out k M
  let tr : ∀ N : Hopf.FDRep k A, (N ⟶ N) →ₗ[k] k := fun N =>
    { toFun := fun f => LinearMap.trace k N.V (N.ρ x ∘ₗ f.1)
      map_add' := fun f g => by
        rw [Hopf.FDRep.add_val, LinearMap.comp_add, map_add]
      map_smul' := fun c f => by
        rw [Hopf.FDRep.smul_val, LinearMap.comp_smul, map_smul, RingHom.id_apply] }
  have hcyc : ∀ (N N' : Hopf.FDRep k A) (f : N ⟶ N') (g : N' ⟶ N),
      tr N (f ≫ g) = tr N' (g ≫ f) := fun N N' f g => by
    change LinearMap.trace k N.V (N.ρ x ∘ₗ (g.1 ∘ₗ f.1)) =
      LinearMap.trace k N'.V (N'.ρ x ∘ₗ (f.1 ∘ₗ g.1))
    rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc]
    congr 1
    refine LinearMap.ext fun v => ?_
    exact f.2.apply x (g.1 v)
  have h := D.trace_eq_sum_trace_rightComp SimpleClass.homOrthogonal_out
    (fun a => exists_eq_smul_id_of_surjective_algebraMap
      (IsLocallyFinite.bijective_algebraMap_end k a.out).2)
    SimpleClass.id_out_ne_zero tr hcyc (𝟙 M)
  have hid : ∀ N : Hopf.FDRep k A, tr N (𝟙 N) = LinearMap.trace k N.V (N.ρ x) := fun N =>
    congrArg (LinearMap.trace k N.V) (LinearMap.comp_id _)
  rw [← hid, h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hid, mul_comm]
  have hc : Linear.rightComp k a.out (𝟙 M) = LinearMap.id :=
    LinearMap.ext fun f => Category.comp_id f
  rw [hc, LinearMap.trace_id]

omit [CharZero k] in
/-- The Kirby colour of the representations acts as the trace of left multiplication. -/
theorem sum_ribbonScalarDim_mul_trace [Fintype (SimpleClass (Hopf.FDRep k A))] {R : A ⊗[k] A}
    (hu : Hopf.IsRibbonElement k R (Hopf.drinfeldElement k R)) (x : A) :
    letI : BraidedCategory (Hopf.FDRep k A) := (Hopf.FDRep.ribbonCategory hu).1.1
    ∑ a : SimpleClass (Hopf.FDRep k A),
        ribbonScalarDim k (Hopf.FDRep.ribbonCategory hu).1.2 a.out *
          LinearMap.trace k a.out.V (a.out.ρ x) =
      LinearMap.trace k A (LinearMap.mulLeft k x) := by
  let : BraidedCategory (Hopf.FDRep k A) := (Hopf.FDRep.ribbonCategory hu).1.1
  rw [trace_mulLeft_eq_sum_simpleClass]
  exact Finset.sum_congr rfl fun a _ =>
    congrArg (· * _) (Hopf.FDRep.ribbonScalarDim_eq_finrank hu a.out)

variable {B : Type u} [Ring B] [HopfAlgebra k B] [FiniteDimensional k B] [IsSemisimpleRing B]

/-- The image of the Kirby colour of `B` along `φ` acts as the trace of left multiplication on `B`
after `φ`. -/
theorem sum_imageKirbyColour_mul_trace [Fintype (SimpleClass (Hopf.FDRep k A))]
    (φ : A →ₐ[k] B) (hg : Hopf.IsPivotalElem k (1 : B)) (x : A) :
    letI : PivotalCategoryB (Hopf.FDRep k B) := Hopf.FDRep.pivotalCategory hg
    ∑ a : SimpleClass (Hopf.FDRep k A),
        Dichromatic.imageKirbyColour k (Hopf.FDRep.restrict φ) a *
          LinearMap.trace k a.out.V (a.out.ρ x) =
      LinearMap.trace k B (LinearMap.mulLeft k (φ x)) := by
  let : PivotalCategoryB (Hopf.FDRep k B) := Hopf.FDRep.pivotalCategory hg
  have : IsFusion k (Hopf.FDRep k B) := isFusion_fdRep
  have : Finite (SimpleClass (Hopf.FDRep k B)) :=
    SimpleClass.finite_of_isFiniteAbelian k (Hopf.FDRep k B)
  have := Fintype.ofFinite (SimpleClass (Hopf.FDRep k B))
  rw [trace_mulLeft_eq_sum_simpleClass]
  simp only [Dichromatic.imageKirbyColour, finsum_eq_sum_of_fintype, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Hopf.FDRep.scalarDim_one (Hopf.isInvolutory_of_isSemisimpleRing k B), ← Finset.mul_sum]
  exact congrArg _ (trace_rho_eq_sum_finrank_hom ((Hopf.FDRep.restrict φ).obj b.out) x).symm

end HandleCalculus
