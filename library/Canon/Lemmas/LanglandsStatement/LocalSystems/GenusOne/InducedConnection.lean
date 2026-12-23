import Canon.Lemmas.AffineGroup.Torsor.HomFamilyLift
import Canon.Lemmas.AffineGroup.Torsor.HomFamilyTwist
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.PushMapBaseChange
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.Connection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Reduction

/-!
# Connections on torsors induced along families of homomorphisms

A torsor over `Spec B` and a family of homomorphisms of groups over `Spec B` induce a torsor of the
other group. Equivariant maps to it are determined by their values in the given torsor. A connection
on the given torsor extends to it if the family is constant along the derivation of `B`.

## Main results

* `HopfAlgebra.AffineTorsor.HomOver.eq_of_isEquivariant`
* `HopfAlgebra.AffineTorsor.HomOver.exists_isConnectionOver`: **induced connections**.
-/

noncomputable section

open TensorProduct TrivSqZeroExt RightComodule RightComodule.IsAlgebraCoaction WithConv
open SatakeTheory.CoarseFunctor (IsDualBase IsTorsorDerivation)

universe u

namespace HopfAlgebra.AffineTorsor.HomOver

variable {k H' H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {B : Type u} [CommRing B] [Algebra k B] {U : AffineTorsor k H B}
  {Q : AffineTorsor k H' B}

section Equivariant

variable {χ : HomFamily k H' H B} {ψ : B →ₐ[k] B} (hψ : ∀ b, ψ b = b) (r : HomOver χ ψ U Q)

include hψ

/-- Equivariant maps to an induced torsor agree if they do so in the given torsor. -/
theorem eq_of_isEquivariant {N : Type u} [AddCommGroup N] [Module k N] {P : RightComodule k H N}
    {f f' : N →ₗ[k] U.A} (h : P.IsEquivariant U.coaction f) (h' : P.IsEquivariant U.coaction f')
    (hr : ∀ a, r.toAlgHom (f a) = r.toAlgHom (f' a)) : f = f' := by
  obtain ⟨W, _, _, j, i, hb, hj, -, -⟩ := exists_pairs U Q
  obtain ⟨c, hc, -⟩ := r.existsUnique_act_eq hψ i j hb
  have key {f : N →ₗ[k] U.A} (h : P.IsEquivariant U.coaction f) (a : N) : j (f a) =
      TensorProduct.lift ((LinearMap.mul k W).compl₁₂
        (i.toLinearMap ∘ₗ r.toAlgHom.toLinearMap ∘ₗ f) c.val.ofConv.toLinearMap) (P.coact a) := by
    rw [← hc, act_apply, ← h.apply]
    induction P.coact a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp
  have hf : r.toAlgHom.toLinearMap ∘ₗ f = r.toAlgHom.toLinearMap ∘ₗ f' := LinearMap.ext hr
  exact LinearMap.ext fun a ↦ hj (by rw [key h, key h', hf])

/-- Equivariant maps of algebras to an induced torsor agree if they do so in the given torsor. -/
theorem algHom_ext {N : Type u} [CommRing N] [Algebra k N] {P : RightComodule k H N}
    {f f' : N →ₐ[k] U.A} (h : P.IsEquivariant U.coaction f.toLinearMap)
    (h' : P.IsEquivariant U.coaction f'.toLinearMap)
    (hr : r.toAlgHom.comp f = r.toAlgHom.comp f') : f = f' :=
  AlgHom.toLinearMap_injective (r.eq_of_isEquivariant hψ h h' (DFunLike.congr_fun hr))

end Equivariant

/-- **Connections along which the homomorphism is constant extend to induced torsors.** -/
theorem exists_isConnectionOver {S : Type u} [CommRing S] [Algebra k S] {χ : HomFamily k H' H S}
    {ι : S →ₐ[k] B} (r : HomOver (χ.restrict ι) (AlgHom.id k B) U Q) {d : Derivation k B B}
    (hd : ∀ s, d (ι s) = 0) {δ : Derivation k Q.A Q.A} (hδ : Q.IsConnectionOver d δ) :
    ∃ δ' : Derivation k U.A U.A, U.IsConnectionOver d δ' ∧
      ∀ a, r.toAlgHom (δ' a) = δ (r.toAlgHom a) := by
  have h : IsDualBase (inlAlgHom k B B) (fstHom k B B) ((sndHom B B).restrictScalars k) (inr 1) :=
    { retract := fun x ↦ rfl
      part_mul := fun x y ↦ by simp
      part_one := by simp
      part_epsilon := by simp
      mul_self := by simp
      decomp := fun x ↦ by ext <;> simp }
  let v : B →ₐ[k] TrivSqZeroExt B B := AlgHom.ofLinearMap
    ((inlAlgHom k B B).toLinearMap + (inrHom B B).restrictScalars k ∘ₗ (d : B →ₗ[k] B))
    (by ext <;> simp) fun a b ↦ by ext <;> simp [mul_comm]
  have hv : v.comp ι = (inlAlgHom k B B).comp ι := AlgHom.ext fun s ↦ by ext <;> simp [v, hd]
  let s := U.baseChangeHom (inlAlgHom k B B)
  let s' := Q.baseChangeHom (inlAlgHom k B B)
  obtain ⟨t, ht, -⟩ := s.existsUnique_extend (χ := fstHom k B B) (χ' := AlgHom.id k B)
    (fun b ↦ rfl) (AffineTorsor.Hom.id U)
  obtain ⟨t', ht', -⟩ := s'.existsUnique_extend (χ := fstHom k B B) (χ' := AlgHom.id k B)
    (fun b ↦ rfl) (AffineTorsor.Hom.id Q)
  obtain ⟨q, hq, hq', hq2⟩ := h.exists_part s t (DFunLike.congr_fun ht)
  let χ' := (χ.restrict ι).restrict (inlAlgHom k B B)
  let r₁ : HomOver χ' (inlAlgHom k B B) U (Q.baseChange _) := r.homComp s' (fun _ _ ↦ rfl)
    fun _ ↦ rfl
  obtain ⟨r', hr'⟩ := r₁.exists_extend s (φ' := AlgHom.id k _) fun _ ↦ rfl
  obtain ⟨F', hF'⟩ := h.exists_hom s' (g := AffineTorsor.Hom.id Q) (d := d) (v := v) (δ := δ)
    ⟨fun a b ↦ δ.leibniz a b, hδ.isEquivariant, hδ.apply_algebraMap⟩ fun b ↦ by ext <;> simp [v]
  let r₂ : HomOver χ' v U (Q.baseChange _) := r.homComp F' (fun δ g ↦ by
    change χ.hom ((δ.comp _).comp ι) g = χ.hom ((δ.comp v).comp ι) g
    rw [AlgHom.comp_assoc, AlgHom.comp_assoc, hv]) fun _ ↦ rfl
  obtain ⟨F, hF, -⟩ := r'.existsUnique_lift (fun _ ↦ rfl) r₂
  replace ht a : t.toAlgHom (s.toAlgHom a) = a := DFunLike.congr_fun ht a
  replace ht' a : t'.toAlgHom (s'.toAlgHom a) = a := DFunLike.congr_fun ht' a
  replace hr' a : r'.toAlgHom (s.toAlgHom a) = s'.toAlgHom (r.toAlgHom a) :=
    DFunLike.congr_fun hr' a
  replace hF a : r'.toAlgHom (F.toAlgHom a) = F'.toAlgHom (r.toAlgHom a) := DFunLike.congr_fun hF a
  have hrt : r.toAlgHom.comp t.toAlgHom = t'.toAlgHom.comp r'.toAlgHom :=
    LanglandsSpectral.algHom_ext_of_hom s (fun b ↦ by
      simp only [AlgHom.comp_apply, t.map_algebraMap, r.map_algebraMap, r'.map_algebraMap,
        t'.map_algebraMap, AlgHom.id_apply]) (AlgHom.ext fun a ↦ by
      simp only [AlgHom.comp_apply, ht, hr', ht'])
  have hF1 a : t.toAlgHom (F.toAlgHom a) = a := by
    refine DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom ((r.existsUnique_lift
      (fun _ ↦ rfl) r).unique (y₁ := t.comp F (χ := AlgHom.id k B) fun b ↦ by simp [v])
        (y₂ := .id U) (AlgHom.ext fun a ↦ ?_) rfl)) a
    refine (DFunLike.congr_fun hrt _).trans
      ((congrArg t'.toAlgHom ((hF a).trans (hF' _))).trans ?_)
    simp [ht', t'.map_algebraMap]
  have hd' : (((sndHom B B).restrictScalars k) : TrivSqZeroExt B B →ₗ[k] B) ∘ₗ v.toLinearMap =
      (d : B →ₗ[k] B) := LinearMap.ext fun b ↦ by simp [v]
  have hδ' := hd' ▸ h.isTorsorDerivation (g := .id U) s hq hq' hq2 F hF1
  refine ⟨Derivation.mk' (q ∘ₗ F.toAlgHom.toLinearMap) hδ'.leibniz,
    ⟨hδ'.isEquivariant, hδ'.apply_algebraMap⟩, fun a ↦ ?_⟩
  have h1 := (congrArg r'.toAlgHom (hq2 (F.toAlgHom a))).symm
  rw [hF, hF', map_add, map_mul, hr', hr', r'.map_algebraMap, hF1] at h1
  exact h.eq_of_epsilon_mul_eq s' (add_left_cancel h1)

end HopfAlgebra.AffineTorsor.HomOver
