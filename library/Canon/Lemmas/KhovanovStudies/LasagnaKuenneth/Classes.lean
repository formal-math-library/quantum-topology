/-
The product of classes of complexes whose product is the tensor product.
-/
import Canon.Lemmas.KhovanovStudies.KunnethPID.Total
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# Products of classes

A bilinear map of free complexes over a principal ideal domain that makes the third the tensor
product of the first two gives a product of their classes.  It is injective on the tensor product,
and bijective when one of the factors has flat classes, in particular over a field.

## Main results

* `KhovanovStudies.LasagnaKuenneth.exists_classMul`: **the product of classes and its bijectivity.**
-/

open scoped TensorProduct
open KhovanovStudies.KunnethPID
open LinearMap (ker range)

namespace KhovanovStudies.LasagnaKuenneth

variable {R C D E : Type*} [CommRing R] [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  [AddCommGroup E] [Module R E] {d : C →ₗ[R] C} {d' : D →ₗ[R] D} {d'' : E →ₗ[R] E}
  {ε : C →ₗ[R] C}

/-- **The product of classes.**  For a bilinear chain map that makes the target the tensor
product, the classes of products of cycles give an injective map out of the tensor product of the
classes, onto when one of the two is flat. -/
theorem exists_classMul [IsDomain R] [IsPrincipalIdealRing R] [Module.Free R C] [Module.Free R D]
    (hd : d ∘ₗ d = 0) (hd' : d' ∘ₗ d' = 0) (hε : ε ∘ₗ ε = LinearMap.id)
    (hanti : d ∘ₗ ε = -(ε ∘ₗ d)) (μ : C →ₗ[R] D →ₗ[R] E)
    (hμ : Function.Bijective (TensorProduct.lift μ))
    (hchain : d'' ∘ₗ TensorProduct.lift μ = TensorProduct.lift μ ∘ₗ total d d' ε) :
    ∃ m : classes d →ₗ[R] classes d' →ₗ[R] classes d'',
      (∀ (z : ker d) (z' : ker d'), ∃ h : μ z.1 z'.1 ∈ ker d'',
        m (Submodule.Quotient.mk z) (Submodule.Quotient.mk z') = Submodule.Quotient.mk ⟨_, h⟩) ∧
      Function.Injective (TensorProduct.lift m) ∧
      (Module.Flat R (classes d) ∨ Module.Flat R (classes d') →
        Function.Bijective (TensorProduct.lift m)) := by
  have hat : ∀ c e, d'' (μ c e) = μ (d c) e + μ (ε c) (d' e) := fun c e => by
    have h := LinearMap.congr_fun hchain (c ⊗ₜ e)
    simpa [total] using h
  have hcyc : ∀ (z : ker d) (z' : ker d'), μ z.1 z'.1 ∈ ker d'' := fun z z' => by
    rw [LinearMap.mem_ker, hat, LinearMap.mem_ker.1 z.2, LinearMap.mem_ker.1 z'.2, map_zero,
      map_zero, LinearMap.zero_apply, add_zero]
  let cycleMul : ker d →ₗ[R] ker d' →ₗ[R] ker d'' := LinearMap.mk₂ R
    (fun z z' => ⟨_, hcyc z z'⟩) (fun _ _ _ => Subtype.ext (LinearMap.map_add₂ _ _ _ _))
    (fun _ _ _ => Subtype.ext (LinearMap.map_smul₂ _ _ _ _))
    (fun _ _ _ => Subtype.ext (map_add _ _ _)) (fun _ _ _ => Subtype.ext (map_smul _ _ _))
  have hanti' : ∀ c, d c = 0 → d (ε c) = 0 := fun c hc => by
    rw [show d (ε c) = -ε (d c) from LinearMap.congr_fun hanti c, hc, map_zero, neg_zero]
  let m : classes d →ₗ[R] classes d' →ₗ[R] classes d'' :=
    LinearMap.liftQ₂ _ _ (cycleMul.compr₂ (Submodule.mkQ _))
      (fun z hz => LinearMap.mem_ker.2 (LinearMap.ext fun z' => by
        obtain ⟨w, hw⟩ : z.1 ∈ range d := hz
        refine (Submodule.Quotient.mk_eq_zero _).2 ⟨μ w z'.1, ?_⟩
        show d'' (μ w z'.1) = μ z.1 z'.1
        rw [hat, LinearMap.mem_ker.1 z'.2, map_zero, add_zero, hw]))
      (fun z' hz' => LinearMap.mem_ker.2 (LinearMap.ext fun z => by
        obtain ⟨w, hw⟩ : z'.1 ∈ range d' := hz'
        refine (Submodule.Quotient.mk_eq_zero _).2 ⟨μ (ε z.1) w, ?_⟩
        show d'' (μ (ε z.1) w) = μ z.1 z'.1
        rw [hat, hanti' _ (LinearMap.mem_ker.1 z.2), map_zero, LinearMap.zero_apply, zero_add,
          show ε (ε z.1) = z.1 from LinearMap.congr_fun hε z.1, hw]))
  let q : ker (total d d' ε) →ₗ[R] classes d'' :=
    (Submodule.mkQ _).comp (((TensorProduct.lift μ).comp (ker (total d d' ε)).subtype).codRestrict
      (ker d'') fun x => by
        rw [LinearMap.mem_ker]
        show (d'' ∘ₗ TensorProduct.lift μ) x.1 = 0
        rw [hchain, LinearMap.comp_apply, LinearMap.mem_ker.1 x.2, map_zero])
  have hq : ∀ x, q x = 0 ↔ (x : C ⊗[R] D) ∈ range (total d d' ε) := fun x => by
    refine (Submodule.Quotient.mk_eq_zero _).trans ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨w, hw⟩ := h
      obtain ⟨η, rfl⟩ := hμ.2 w
      exact ⟨η, hμ.1 (((LinearMap.congr_fun hchain η).symm.trans hw))⟩
    · obtain ⟨η, hη⟩ := h
      exact ⟨TensorProduct.lift μ η,
        (LinearMap.congr_fun hchain η).trans (congrArg (TensorProduct.lift μ) hη)⟩
  have hm : ∀ (z : ker d) (z' : ker d') (x : ker (total d d' ε)),
      (x : C ⊗[R] D) = z.1 ⊗ₜ z'.1 →
      TensorProduct.lift m (Submodule.Quotient.mk z ⊗ₜ Submodule.Quotient.mk z') = q x :=
    fun z z' x hx => congrArg (Submodule.mkQ _) (Subtype.ext
      (show μ z.1 z'.1 = TensorProduct.lift μ x.1 by rw [hx, TensorProduct.lift.tmul]))
  refine ⟨m, fun z z' => ⟨hcyc z z', rfl⟩,
    injective_of_compatible hd hd' hε hanti _ q (fun x hx => (hq x).1 hx) hm, fun hflat =>
    ⟨injective_of_compatible hd hd' hε hanti _ q (fun x hx => (hq x).1 hx) hm,
      surjective_of_compatible hd hd' hε hanti hflat _ q (fun y => ?_) (fun x hx => (hq x).2 hx)
        hm⟩⟩
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨η, rfl⟩ := hμ.2 z
  refine ⟨⟨η, LinearMap.mem_ker.2 (hμ.1 ?_)⟩, rfl⟩
  rw [map_zero, ← LinearMap.comp_apply, ← hchain]
  exact hz

end KhovanovStudies.LasagnaKuenneth
