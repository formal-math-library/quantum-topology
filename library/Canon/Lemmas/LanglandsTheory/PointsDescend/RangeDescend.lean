import Canon.Lemmas.AffineGroup.Torsor.Hom
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic

/-!
# Maps of torsors over a subalgebra that a larger base sees

Let `B → K` and `B' → K'` be injective maps of bases with compatible maps `B → B'` and `K → K'`,
and let an element of `K` lie in `B` as soon as its image lies in `B'`.  Then the same holds for
torsors, as they are flat, and a map of torsors with values in the smaller one factors through
it.

## Main results

* `HopfAlgebra.AffineTorsor.Hom.exists_tensor_bijective`
* `HopfAlgebra.AffineTorsor.Hom.mem_range_of_changes`
* `HopfAlgebra.AffineTorsor.Hom.exists_hom_of_mem_range`
-/

noncomputable section

open TensorProduct RightComodule

universe u

namespace HopfAlgebra.AffineTorsor.Hom

variable {k H B K B' K' : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing B] [Algebra k B] [CommRing K] [Algebra k K] [CommRing B'] [Algebra k B']
  [CommRing K'] [Algebra k K']

/-- The target of a map of torsors is the source with the scalars extended. -/
theorem exists_tensor_bijective {ψ : B →ₐ[k] K} {T : AffineTorsor k H B}
    {U : AffineTorsor k H K} (u : Hom ψ T U) :
    letI := ψ.toRingHom.toAlgebra
    ∃ L : K ⊗[B] T.A →+* U.A,
      Function.Bijective L ∧ ∀ c a, L (c ⊗ₜ a) = algebraMap K U.A c * u.toAlgHom a := by
  let _ := ψ.toRingHom.toAlgebra
  have : IsScalarTower k B K := .of_algebraMap_eq fun x ↦ (ψ.commutes x).symm
  obtain ⟨e, he, -⟩ := (T.baseChangeHom ψ).existsUnique_extend (χ := AlgHom.id k K)
    (fun _ ↦ rfl) u
  refine ⟨e.toAlgHom.toRingHom, e.bijective fun _ ↦ rfl, fun c a ↦ ?_⟩
  have hca : (c ⊗ₜ[B] a : K ⊗[B] T.A) = algebraMap K (K ⊗[B] T.A) c * (1 ⊗ₜ[B] a) := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  show e.toAlgHom (c ⊗ₜ a) = _
  rw [← DFunLike.congr_fun he a]
  exact (congrArg e.toAlgHom hca).trans ((map_mul e.toAlgHom _ _).trans
    (congrArg (· * _) (e.map_algebraMap c)))

variable {w : B →ₐ[k] K} {w' : B' →ₐ[k] K'} {φ : B →ₐ[k] B'} {φK : K →ₐ[k] K'}
  {T : AffineTorsor k H B} {TK : AffineTorsor k H K} {T' : AffineTorsor k H B'}
  {TK' : AffineTorsor k H K'}

/-- A map of torsors over an injective map of bases is injective. -/
theorem injective_of_injective (hw : Function.Injective w) (f : Hom w T TK) :
    Function.Injective f.toAlgHom := by
  let _ := w.toRingHom.toAlgebra
  obtain ⟨L, hL, hLe⟩ := f.exists_tensor_bijective
  have : Module.FaithfullyFlat B T.A := T.isTorsor.faithfullyFlat
  intro a a' h
  refine Algebra.TensorProduct.includeRight_injective (A := K) (B := T.A) hw (hL.1 ?_)
  show L (1 ⊗ₜ a) = L (1 ⊗ₜ a')
  rw [hLe, hLe, h]

/-- **An element of a torsor lies in the smaller one as soon as its image does.** -/
theorem mem_range_of_changes (hsq : ∀ b, φK (w b) = w' (φ b))
    (hpull : ∀ κ, φK κ ∈ w'.range → κ ∈ w.range)
    (f : Hom w T TK) (f' : Hom w' T' TK') (g : Hom φ T T') (gK : Hom φK TK TK')
    (hfg : ∀ a, gK.toAlgHom (f.toAlgHom a) = f'.toAlgHom (g.toAlgHom a))
    {z : TK.A} (hz : gK.toAlgHom z ∈ f'.toAlgHom.range) : z ∈ f.toAlgHom.range := by
  let _ : Algebra B K := w.toRingHom.toAlgebra
  let _ : Algebra B B' := φ.toRingHom.toAlgebra
  let _ : Algebra B K' := (w'.comp φ).toRingHom.toAlgebra
  let φl : K →ₗ[B] K' :=
    { toFun := φK
      map_add' := map_add φK
      map_smul' := fun b c ↦ by
        show φK (w b * c) = w' (φ b) * φK c
        rw [map_mul, hsq] }
  let wl : B' →ₗ[B] K' :=
    { toFun := w'
      map_add' := map_add w'
      map_smul' := fun b c ↦ map_mul w' (φ b) c }
  obtain ⟨L, hL, hLe⟩ := f.exists_tensor_bijective
  obtain ⟨L₁, hL₁, hL₁e⟩ := g.exists_tensor_bijective
  obtain ⟨L', hL', hL'e⟩ :=
    (f'.comp g (χ := w'.comp φ) fun _ ↦ rfl).exists_tensor_bijective
  obtain ⟨t', ht'⟩ := hz
  obtain ⟨s, rfl⟩ := hL.2 z
  obtain ⟨t, rfl⟩ := hL₁.2 t'
  have h₁ : ∀ s, L' (φl.rTensor T.A s) = gK.toAlgHom (L s) := fun s ↦ by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul c a =>
      rw [LinearMap.rTensor_tmul, hLe, hL'e, map_mul, gK.map_algebraMap, hfg]
      rfl
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  have h₂ : ∀ t, L' (wl.rTensor T.A t) = f'.toAlgHom (L₁ t) := fun t ↦ by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul c a =>
      rw [LinearMap.rTensor_tmul, hL₁e, hL'e, map_mul, f'.map_algebraMap]
      rfl
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  have hst : φl.rTensor T.A s = wl.rTensor T.A t := hL'.1 ((h₁ s).trans (ht'.symm.trans (h₂ t).symm))
  -- the quotient of the larger bases contains that of the smaller ones
  let N : Submodule B K := LinearMap.range (Algebra.linearMap B K)
  let N' : Submodule B K' := LinearMap.range wl
  have hN : N ≤ N'.comap φl := by
    rintro _ ⟨b, rfl⟩
    exact ⟨φ b, (hsq b).symm⟩
  let j : K ⧸ N →ₗ[B] K' ⧸ N' := N.mapQ N' φl hN
  have hj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨κ, rfl⟩ := N.mkQ_surjective q
    exact (Submodule.Quotient.mk_eq_zero N).2
      (hpull κ ((Submodule.Quotient.mk_eq_zero N').1 hq))
  have : Module.FaithfullyFlat B T.A := T.isTorsor.faithfullyFlat
  have h0 : N.mkQ.rTensor T.A s = 0 := by
    refine Module.Flat.rTensor_preserves_injective_linearMap (M := T.A) j hj ?_
    rw [map_zero, ← LinearMap.rTensor_comp_apply, show j ∘ₗ N.mkQ = N'.mkQ ∘ₗ φl from
      LinearMap.ext fun _ ↦ rfl, LinearMap.rTensor_comp_apply, hst, ← LinearMap.rTensor_comp_apply,
      show N'.mkQ ∘ₗ wl = 0 from LinearMap.range_le_ker_iff.1 (Submodule.ker_mkQ N').ge,
      LinearMap.rTensor_zero, LinearMap.zero_apply]
  have hex : Function.Exact (Algebra.linearMap B K) N.mkQ :=
    LinearMap.exact_iff.2 (Submodule.ker_mkQ N)
  obtain ⟨v, rfl⟩ := (rTensor_exact T.A hex N.mkQ_surjective s).1 h0
  obtain ⟨a, rfl⟩ := (TensorProduct.lid B T.A).symm.surjective v
  refine ⟨a, ?_⟩
  show f.toAlgHom a = L ((Algebra.linearMap B K).rTensor T.A ((TensorProduct.lid B T.A).symm a))
  rw [TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul, hLe, Algebra.linearMap_apply, map_one,
    map_one, one_mul]

/-- **A map of torsors whose image lies in a smaller one factors through it.** -/
theorem exists_hom_of_mem_range {C : Type u} [CommRing C] [Algebra k C] {U : AffineTorsor k H C}
    {χ : C →ₐ[k] K} {ψ : C →ₐ[k] B} (hw : Function.Injective w) (f : Hom w T TK)
    (fU : Hom χ U TK) (hχ : ∀ b, χ b = w (ψ b))
    (h : ∀ a, fU.toAlgHom a ∈ f.toAlgHom.range) :
    ∃ u : Hom ψ U T, ∀ a, f.toAlgHom (u.toAlgHom a) = fU.toAlgHom a := by
  choose m hm using h
  replace hm : ∀ a, f.toAlgHom (m a) = fU.toAlgHom a := hm
  have hinj := f.injective_of_injective hw
  let m' : U.A →ₐ[k] T.A :=
    { toFun := m
      map_one' := hinj (by rw [hm, map_one, map_one])
      map_mul' := fun a b ↦ hinj (by rw [hm, map_mul, map_mul, hm, hm])
      map_zero' := hinj (by rw [hm, map_zero, map_zero])
      map_add' := fun a b ↦ hinj (by rw [hm, map_add, map_add, hm, hm])
      commutes' := fun r ↦ hinj (by rw [hm, AlgHom.commutes, AlgHom.commutes]) }
  have hcomp : f.toAlgHom.comp m' = fU.toAlgHom := AlgHom.ext hm
  refine ⟨⟨m', LinearMap.ext fun a ↦ ?_, fun b ↦ hinj ?_⟩, hm⟩
  · refine Module.Flat.rTensor_preserves_injective_linearMap (M := H) f.toAlgHom.toLinearMap
      hinj ?_
    simp only [LinearMap.comp_apply, ← LinearMap.rTensor_comp_apply, ← AlgHom.comp_toLinearMap,
      hcomp, AlgHom.toLinearMap_apply]
    rw [fU.isEquivariant.apply, f.isEquivariant.apply]
    exact congrArg _ (hm a).symm
  · refine (hm _).trans ?_
    rw [fU.map_algebraMap, hχ]
    exact (f.map_algebraMap _).symm

end HopfAlgebra.AffineTorsor.Hom
