/-
The Künneth theorem for products of homology.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaKuenneth.Classes

/-!
# The Künneth theorem for products of homology

Suppose that three modules are the classes of three complexes and that a product of the first two
complexes makes the third their tensor product.  A product of the modules that takes generators,
given by cycles, to the classes of the products of the cycles is then injective on the tensor
product over a principal ideal domain, and bijective when one factor is flat.

## Main results

* `KhovanovStudies.LasagnaKuenneth.kuenneth`: **the theorem.**
-/

open scoped TensorProduct
open LinearMap (ker range)

namespace KhovanovStudies.LasagnaKuenneth

variable {R C D E H H' H'' : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [AddCommGroup C] [Module R C] [Module.Free R C] [AddCommGroup D] [Module R D] [Module.Free R D]
  [AddCommGroup E] [Module R E] [AddCommGroup H] [Module R H] [AddCommGroup H'] [Module R H']
  [AddCommGroup H''] [Module R H''] {d : C →ₗ[R] C} {d' : D →ₗ[R] D} {d'' : E →ₗ[R] E}
  {ε : C →ₗ[R] C}

/-- **The Künneth theorem.** -/
theorem kuenneth (hd : d ∘ₗ d = 0) (hd' : d' ∘ₗ d' = 0) (hε : ε ∘ₗ ε = LinearMap.id)
    (hanti : d ∘ₗ ε = -(ε ∘ₗ d)) (μ : C →ₗ[R] D →ₗ[R] E)
    (hμ : Function.Bijective (TensorProduct.lift μ))
    (hchain : d'' ∘ₗ TensorProduct.lift μ = TensorProduct.lift μ ∘ₗ KunnethPID.total d d' ε)
    {Θ : H →ₗ[R] KunnethPID.classes d} {Θ' : H' →ₗ[R] KunnethPID.classes d'}
    {Θ'' : H'' →ₗ[R] KunnethPID.classes d''} (hΘ : Function.Bijective Θ)
    (hΘ' : Function.Bijective Θ') (hΘ'' : Function.Bijective Θ'') (M : H →ₗ[R] H' →ₗ[R] H'')
    {G : Set H} {G' : Set H'} (hG : Submodule.span R G = ⊤) (hG' : Submodule.span R G' = ⊤)
    (hM : ∀ x ∈ G, ∀ y ∈ G', ∃ (z : ker d) (z' : ker d') (w : ker d''),
      Θ x = Submodule.Quotient.mk z ∧ Θ' y = Submodule.Quotient.mk z' ∧
        Θ'' (M x y) = Submodule.Quotient.mk w ∧ (w : E) = μ z.1 z'.1) :
    Function.Injective (TensorProduct.lift M) ∧
      (Module.Flat R (KunnethPID.classes d) ∨ Module.Flat R (KunnethPID.classes d') →
        Function.Bijective (TensorProduct.lift M)) := by
  obtain ⟨m, hm, hinj, hbij⟩ := exists_classMul hd hd' hε hanti μ hμ hchain
  have e : Θ'' ∘ₗ TensorProduct.lift M = TensorProduct.lift m ∘ₗ TensorProduct.map Θ Θ' := by
    refine TensorProduct.ext (LinearMap.ext_on hG fun x hx => LinearMap.ext_on hG' fun y hy => ?_)
    obtain ⟨z, z', w, ez, ez', ew, hw⟩ := hM x hx y hy
    show Θ'' (M x y) = m (Θ x) (Θ' y)
    obtain ⟨h, e⟩ := hm z z'
    rw [ew, ez, ez', e]
    exact congrArg _ (Subtype.ext hw)
  have hmap := TensorProduct.map_bijective hΘ hΘ'
  refine ⟨Function.Injective.of_comp (f := Θ'') ?_, fun hflat => ?_⟩
  · rw [← LinearMap.coe_comp, e]
    exact hinj.comp hmap.1
  · have h := (hbij hflat).comp hmap
    rw [← LinearMap.coe_comp, ← e, LinearMap.coe_comp] at h
    exact (Function.Bijective.of_comp_iff' hΘ'' _).1 h

end KhovanovStudies.LasagnaKuenneth
