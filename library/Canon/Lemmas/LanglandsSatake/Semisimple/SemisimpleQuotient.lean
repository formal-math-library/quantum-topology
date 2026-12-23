/-
Comodules of a Hopf subalgebra inside those of the whole Hopf algebra.
-/
import Canon.ClassicalLanglands.Representation.Weight
import Canon.Lemmas.LanglandsSatake.Semisimple.ReductiveQuotient

/-!
# The representations of the linearly reductive quotient

Corestriction along an injective map of coalgebras is fully faithful, as every functional on the
source extends to the target, and it creates simple objects and act-semisimplicity. So the simple
comodules of a connected Hopf algebra are those of its linearly reductive quotient, and weights
for a torus are unchanged.

## Main results

* `LanglandsSatake.full_corestrict`, `LanglandsSatake.faithful_corestrict`: full faithfulness.
* `LanglandsSatake.simple_of_simple_corestrictObj`: simples come from simples.
* `LanglandsSatake.weightSpace_corestrictObj_comp`: weights of a restricted comodule.
* `LanglandsSatake.exists_semisimple_quotientGroup`: the quotient with its simple comodules.
-/

noncomputable section

open scoped TensorProduct

open CategoryTheory

universe u v w

namespace LanglandsSatake

section Coalgebra

variable {k : Type u} [Field k] {A : Type v} {B : Type w} [AddCommGroup A] [Module k A]
  [Coalgebra k A] [AddCommGroup B] [Module k B] [Coalgebra k B] (f : A →ₗc[k] B)

/-- A functional on the source of an injective map of coalgebras acts on a comodule as some
functional on the target acts on its corestriction. -/
theorem exists_act_corestrictObj_eq (hf : Function.Injective f) (φ : A →ₗ[k] k) :
    ∃ ψ : B →ₗ[k] k, ∀ M : FDComod k A,
      FDComod.act ψ (FDComod.corestrictObj f M) = FDComod.act φ M := by
  obtain ⟨r, hr⟩ := f.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
  refine ⟨φ ∘ₗ r, fun M => ?_⟩
  rw [FDComod.act_corestrictObj, LinearMap.comp_assoc, hr, LinearMap.comp_id]

/-- Corestriction along any map of coalgebras is faithful. -/
theorem faithful_corestrict : (FDComod.corestrict f).Faithful where
  map_injective {M N} _ _ hgh := FDComod.hom_ext
    (congrArg (FDComod.Hom.toLinearMap (M := FDComod.corestrictObj f M)
      (N := FDComod.corestrictObj f N)) hgh)

/-- Corestriction along an injective map of coalgebras is full. -/
theorem full_corestrict (hf : Function.Injective f) : (FDComod.corestrict f).Full where
  map_surjective {M N} g := by
    let l : M →ₗ[k] N := FDComod.Hom.toLinearMap
      (M := FDComod.corestrictObj f M) (N := FDComod.corestrictObj f N) g
    refine ⟨FDComod.ofHom (M := M) (N := N) l
      (FDComod.mem_homSubmodule_of_forall_act_comm l fun φ => ?_), ?_⟩
    · obtain ⟨ψ, hψ⟩ := exists_act_corestrictObj_eq f hf φ
      rw [← hψ M, ← hψ N]
      exact FDComod.act_comm (M := FDComod.corestrictObj f M) (N := FDComod.corestrictObj f N) ψ g
    · exact FDComod.hom_ext rfl

/-- A comodule whose corestriction along a map of coalgebras is simple is simple. -/
theorem simple_of_simple_corestrictObj (M : FDComod k A)
    [Simple (FDComod.corestrictObj f M)] : Simple M := by
  have : Nontrivial M := Module.finrank_pos_iff.1
    (Nat.pos_of_ne_zero (FDComod.finrank_ne_zero_of_simple (FDComod.corestrictObj f M)))
  refine FDComod.simple_of_forall_act_stable M fun W hW => ?_
  refine FDComod.eq_bot_or_eq_top_of_simple (FDComod.corestrictObj f M) W fun ψ w hw => ?_
  rw [FDComod.act_corestrictObj]
  exact hW _ w hw

/-- The corestriction of a simple comodule along an injective map of coalgebras is simple. -/
theorem simple_corestrictObj_of_injective (hf : Function.Injective f) (M : FDComod k A)
    [Simple M] : Simple (FDComod.corestrictObj f M) := by
  have : Nontrivial (FDComod.corestrictObj f M) := Module.finrank_pos_iff.1
    (Nat.pos_of_ne_zero (FDComod.finrank_ne_zero_of_simple M))
  refine FDComod.simple_of_forall_act_stable _ fun W hW => ?_
  refine FDComod.eq_bot_or_eq_top_of_simple M W fun φ w hw => ?_
  obtain ⟨ψ, hψ⟩ := exists_act_corestrictObj_eq f hf φ
  rw [← hψ M]
  exact hW ψ w hw

/-- An act-semisimple comodule stays so after corestriction along an injective map. -/
theorem isActSemisimple_corestrictObj_of_injective (hf : Function.Injective f) {M : FDComod k A}
    (hM : FDComod.IsActSemisimple M) :
    FDComod.IsActSemisimple (FDComod.corestrictObj f M) := by
  intro W hW
  obtain ⟨W', hW', hst⟩ := hM W fun φ w hw => by
    obtain ⟨ψ, hψ⟩ := exists_act_corestrictObj_eq f hf φ
    rw [← hψ M]
    exact hW ψ w hw
  exact ⟨W', hW', fun ψ w hw => by
    rw [FDComod.act_corestrictObj]
    exact hst _ w hw⟩

end Coalgebra

section Weights

variable {k : Type u} [Field k] {A B : Type v} [CommRing A] [Bialgebra k A] [CommRing B]
  [Bialgebra k B] {X : Type w} [AddCommMonoid X]

/-- The weights of a corestricted comodule for a torus are those of the composite torus. -/
theorem weightSpace_corestrictObj_comp (f : A →ₐc[k] B) (φ : B →ₐc[k] AddMonoidAlgebra k X)
    (M : FDComod k A) (χ : X) :
    FDComod.weightSpace φ (FDComod.corestrictObj f.toCoalgHom M) χ =
      FDComod.weightSpace (φ.comp f) M χ := by
  ext v
  rw [FDComod.mem_weightSpace, FDComod.mem_weightSpace]
  have h : (φ.comp f).toCoalgHom.toLinearMap =
      φ.toCoalgHom.toLinearMap ∘ₗ f.toCoalgHom.toLinearMap := rfl
  rw [h, LinearMap.lTensor_comp]
  rfl

end Weights

section Hopf

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type v} [CommRing H]
  [HopfAlgebra k H]

/-- **The linearly reductive quotient with its simple comodules.** A connected Hopf algebra has a
Hopf subalgebra whose comodules are semisimple and to which every simple comodule descends, as a
simple one. -/
theorem exists_semisimple_quotientGroup (hH : ∀ e : H, IsIdempotentElem e → e = 0 ∨ e = 1) :
    ∃ (A : Type v) (_ : CommRing A) (_ : HopfAlgebra k A) (f : A →ₐc[k] H),
      Function.Injective f ∧ (∀ M : FDComod k A, FDComod.IsActSemisimple M) ∧
      ∀ Z : FDComod k H, Simple Z → ∃ Z' : FDComod k A, Simple Z' ∧
        Nonempty ((FDComod.corestrict f.toCoalgHom).obj Z' ≅ Z) := by
  obtain ⟨K, _, _, f, hf, -, hss, hZ⟩ := exists_semisimple_quotient (k := k) hH
  refine ⟨K, inferInstance, inferInstance, f, hf, hss, fun Z _ => ?_⟩
  obtain ⟨N, ⟨e⟩⟩ := exists_lift_of_coeffSpan_le f hf Z (hZ Z inferInstance)
  have : Simple (FDComod.corestrictObj (f : K →ₗc[k] H) N) := Simple.of_iso e
  exact ⟨N, simple_of_simple_corestrictObj (f : K →ₗc[k] H) N, ⟨e⟩⟩

end Hopf

end LanglandsSatake

end
