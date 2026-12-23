/-
Quotients of invariant subalgebras and reduction in stages.
-/
import Canon.Lemmas.InvariantTheory.Comodule.Construction
import Canon.Lemmas.InvariantTheory.Comodule.Reduction
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Invariant quotients

A map `π` out of a subalgebra `S` of `A` is the quotient of `S` by an ideal `I` of `A` when it
is onto and its kernel is `I ∩ S`.  Such a quotient is unique, it is preserved by tensoring with
an algebra, and for commuting coactions the quotient by two ideals can be taken in stages.

## Main results

* `RightComodule.IsInvariantQuotient.exists_algEquiv`: uniqueness.
* `RightComodule.IsInvariantQuotient.exists_tensor`: tensoring with an algebra.
* `RightComodule.IsInvariantQuotient.exists_stages`: reduction in stages.
* `RightComodule.IsAlgebraCoaction.exists_isInvariantQuotient`: invariants of a quotient.
-/

noncomputable section

open Coalgebra TensorProduct

namespace RightComodule

variable {k A W W' : Type*} [Field k] [CommRing A] [Algebra k A] [CommRing W] [Algebra k W]
  [CommRing W'] [Algebra k W']

/-- `π` is the quotient of the subalgebra `S` by the trace of the ideal `I`. -/
def IsInvariantQuotient (S : Subalgebra k A) (I : Ideal A) (π : S →ₐ[k] W) : Prop :=
  Function.Surjective π ∧ ∀ x : S, π x = 0 ↔ (x : A) ∈ I

namespace IsInvariantQuotient

variable {S : Subalgebra k A} {I : Ideal A} {π : S →ₐ[k] W} {π' : S →ₐ[k] W'}

/-- A quotient of a subalgebra embeds in the quotient of the algebra. -/
theorem exists_lift (h : IsInvariantQuotient S I π) :
    ∃ j : W →ₐ[k] A ⧸ I, Function.Injective j ∧ ∀ x, j (π x) = Ideal.Quotient.mk I (x : A) := by
  let e := Ideal.quotientKerAlgEquivOfSurjective h.1
  let g : S ⧸ RingHom.ker π →ₐ[k] A ⧸ I :=
    Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ k I).comp S.val) fun x hx ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr ((h.2 x).mp hx)
  have hg : ∀ x, g.comp e.symm.toAlgHom (π x) = Ideal.Quotient.mk I (x : A) := fun x ↦ by
    rw [AlgHom.comp_apply]
    have : e.symm.toAlgHom (π x) = Ideal.Quotient.mk _ x := by
      refine e.injective ((e.apply_symm_apply _).trans ?_)
      rfl
    rw [this]
    rfl
  refine ⟨g.comp e.symm.toAlgHom, (injective_iff_map_eq_zero _).mpr fun w hw ↦ ?_, hg⟩
  obtain ⟨x, rfl⟩ := h.1 w
  rw [hg, Ideal.Quotient.eq_zero_iff_mem] at hw
  exact (h.2 x).mpr hw

/-- A quotient of a subalgebra is unique. -/
theorem exists_algEquiv (h : IsInvariantQuotient S I π) (h' : IsInvariantQuotient S I π') :
    ∃ e : W ≃ₐ[k] W', ∀ x, e (π x) = π' x := by
  have hker : RingHom.ker π = RingHom.ker π' := Ideal.ext fun x ↦ (h.2 x).trans (h'.2 x).symm
  refine ⟨((Ideal.quotientKerAlgEquivOfSurjective h.1).symm.trans
    (Ideal.quotientEquivAlgOfEq k hker)).trans (Ideal.quotientKerAlgEquivOfSurjective h'.1),
    fun x ↦ ?_⟩
  have : (Ideal.quotientKerAlgEquivOfSurjective h.1).symm (π x) = Ideal.Quotient.mk _ x :=
    (Ideal.quotientKerAlgEquivOfSurjective h.1).injective
      (((Ideal.quotientKerAlgEquivOfSurjective h.1).apply_symm_apply _).trans rfl)
  simp only [AlgEquiv.trans_apply, this]
  rfl

/-- A quotient composed with an isomorphism of subalgebras that matches the ideals. -/
theorem comp {A' : Type*} [CommRing A'] [Algebra k A'] {S' : Subalgebra k A'} {I' : Ideal A'}
    (h : IsInvariantQuotient S I π) (φ : S' ≃ₐ[k] S)
    (hφ : ∀ x : S', (φ x : A) ∈ I ↔ (x : A') ∈ I') :
    IsInvariantQuotient S' I' (π.comp φ.toAlgHom) :=
  ⟨h.1.comp φ.surjective, fun x ↦ (h.2 (φ x)).trans (hφ x)⟩

/-- Tensoring a quotient of a subalgebra with an algebra. -/
theorem exists_tensor (h : IsInvariantQuotient S I π) (C : Type*) [CommRing C] [Algebra k C] :
    ∃ π' : (Algebra.TensorProduct.map S.val (AlgHom.id k C)).range →ₐ[k] W ⊗[k] C,
      IsInvariantQuotient _
        (I.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] C)) π' ∧
        ∀ y, π' ((Algebra.TensorProduct.map S.val (AlgHom.id k C)).rangeRestrict y) =
          Algebra.TensorProduct.map π (AlgHom.id k C) y := by
  obtain ⟨j, hj, hjπ⟩ := h.exists_lift
  set Φ := Algebra.TensorProduct.map S.val (AlgHom.id k C)
  have hΦ : Function.Injective Φ :=
    Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hjC : Function.Injective (Algebra.TensorProduct.map j (AlgHom.id k C)) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ hj
  let e := AlgEquiv.ofInjective Φ hΦ
  have he : ∀ y, e.symm (Φ.rangeRestrict y) = y := fun y ↦ e.symm_apply_apply y
  refine ⟨(Algebra.TensorProduct.map π (AlgHom.id k C)).comp e.symm.toAlgHom, ⟨?_, ?_⟩, ?_⟩
  · exact (Algebra.TensorProduct.map_surjective π (AlgHom.id k C) h.1
      Function.surjective_id).comp e.symm.surjective
  · intro x
    obtain ⟨y, rfl⟩ := Φ.rangeRestrict_surjective x
    have key : Algebra.TensorProduct.map j (AlgHom.id k C)
        (Algebra.TensorProduct.map π (AlgHom.id k C) y) =
        Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k I) (AlgHom.id k C) (Φ y) := by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a c => simp [Φ, hjπ]
    have hk := Algebra.TensorProduct.rTensor_ker (R := k) (C := C) (Ideal.Quotient.mkₐ k I)
      Ideal.Quotient.mk_surjective
    have hI : RingHom.ker (Ideal.Quotient.mkₐ k I) = I := Ideal.Quotient.mkₐ_ker k I
    rw [hI] at hk
    show Algebra.TensorProduct.map π (AlgHom.id k C) (e.symm (Φ.rangeRestrict y)) = 0 ↔ Φ y ∈ _
    rw [he, ← hjC.eq_iff, map_zero, key, ← RingHom.mem_ker, hk]
  · intro y
    show Algebra.TensorProduct.map π (AlgHom.id k C) (e.symm (Φ.rangeRestrict y)) = _
    rw [he]

section Stages

variable {H H' : Type*} [CommRing H] [Bialgebra k H] [CommRing H'] [Bialgebra k H']

/-- Reduction in stages: a quotient of the invariants of `P`, followed by a quotient of the
invariants of a commuting coaction, is a quotient of the common invariants. -/
theorem exists_stages {P : RightComodule k H A} {Q : RightComodule k H' A}
    (hP : P.IsAlgebraCoaction) (hQ : Q.IsAlgebraCoaction) (hPQ : P.Commutes Q)
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) {ν : H' →ₗ[k] k}
    (hν : IsNormalizedIntegral ν) (hI : P.IsStable (I.restrictScalars k))
    {π : hP.invariantSubalgebra →ₐ[k] W} (h : IsInvariantQuotient hP.invariantSubalgebra I π)
    {T : RightComodule k H' W} (hT : T.IsAlgebraCoaction)
    {R : RightComodule k H' hP.invariantSubalgebra}
    (hR : R.IsEquivariant Q hP.invariantSubalgebra.val.toLinearMap)
    (hπT : R.IsEquivariant T π.toLinearMap) (s : Set hP.invariantSubalgebra)
    {ρ : hT.invariantSubalgebra →ₐ[k] W'}
    (hρ : IsInvariantQuotient hT.invariantSubalgebra (Ideal.span (π '' s)) ρ) :
    ∃ σ : (hP.invariantSubalgebra ⊓ hQ.invariantSubalgebra : Subalgebra k A) →ₐ[k] W',
      IsInvariantQuotient _ (I ⊔ Ideal.span (Subtype.val '' s)) σ ∧
        ∀ (x : (hP.invariantSubalgebra ⊓ hQ.invariantSubalgebra : Subalgebra k A))
          (hx : π ⟨x, x.2.1⟩ ∈ hT.invariantSubalgebra), σ x = ρ ⟨π ⟨x, x.2.1⟩, hx⟩ := by
  have hinj : Function.Injective (hP.invariantSubalgebra.val.toLinearMap.rTensor H') :=
    Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hRinv : ∀ x : hP.invariantSubalgebra, (x : A) ∈ Q.invariants → x ∈ R.invariants :=
    fun x hx ↦ hinj <| by
      rw [hR.apply]
      exact (mem_invariants.mp hx).trans
        (hP.invariantSubalgebra.val.toLinearMap.rTensor_tmul H' 1 x).symm
  have hmem : ∀ x : (hP.invariantSubalgebra ⊓ hQ.invariantSubalgebra : Subalgebra k A),
      π ⟨x, x.2.1⟩ ∈ hT.invariantSubalgebra := fun x ↦
    hπT.map_mem_invariants (hRinv _ x.2.2)
  let g : (hP.invariantSubalgebra ⊓ hQ.invariantSubalgebra : Subalgebra k A) →ₐ[k]
      hT.invariantSubalgebra :=
    (π.comp (Subalgebra.inclusion inf_le_left)).codRestrict _ hmem
  refine ⟨ρ.comp g, ⟨?_, ?_⟩, fun x _ ↦ rfl⟩
  · intro z
    obtain ⟨w, rfl⟩ := hρ.1 z
    obtain ⟨a, ha⟩ := h.1 w
    obtain ⟨b, hb, hbw⟩ := exists_mem_invariants_inf_of_isEquivariant (f := LinearMap.id) hPQ
      (T := Q) (LinearMap.ext fun m ↦ by simp) hν
      (n := Q.reynolds ν (a : A)) (Q.reynolds_mem_invariants hν _)
      ⟨Q.reynolds ν (a : A), (isStable_invariants_of_commute hPQ).reynolds_mem ν a.2, rfl⟩
    refine ⟨⟨b, hb.1, hb.2⟩, congrArg ρ (Subtype.ext ?_)⟩
    show π ⟨b, hb.1⟩ = _
    rw [← T.reynolds_of_mem hν w.2, ← ha]
    refine Eq.trans ?_ (hπT.reynolds_apply ν a)
    refine congrArg π (Subtype.ext ?_)
    show b = hP.invariantSubalgebra.val.toLinearMap (R.reynolds ν a)
    rw [hR.reynolds_apply]
    exact hbw
  · intro x
    refine (hρ.2 (g x)).trans ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have : ∀ y : hP.invariantSubalgebra, π y ∈ Ideal.span (π '' s) →
          (y : A) ∈ I ⊔ Ideal.span (Subtype.val '' s) := fun y hy ↦ by
        rw [← Ideal.map_span, Ideal.mem_map_iff_of_surjective π h.1] at hy
        obtain ⟨z, hz, hzy⟩ := hy
        have hz' : (z : A) ∈ Ideal.span (Subtype.val '' s) := by
          have := Ideal.mem_map_of_mem hP.invariantSubalgebra.val hz
          rwa [Ideal.map_span] at this
        have hd : ((y - z : hP.invariantSubalgebra) : A) ∈ I := by
          rw [← h.2, map_sub, hzy, sub_self]
        rw [← sub_add_cancel (y : A) z]
        exact Submodule.add_mem_sup hd hz'
      exact this _ hx
    · exact hP.map_mem_span_of_mem_sup hμ hI π (fun y hy ↦ (h.2 y).mpr hy) hx

end Stages

end IsInvariantQuotient

section Canonical

variable {H : Type*} [CommRing H] [Bialgebra k H]

/-- An equivariant surjection exhibits the invariants of its target, and any algebra isomorphic
to them, as the quotient of the invariants of its source by its kernel. -/
theorem IsEquivariant.exists_isInvariantQuotient {B : Type*} [CommRing B] [Algebra k B]
    {P : RightComodule k H A} {Q : RightComodule k H B} (hP : P.IsAlgebraCoaction)
    (hQ : Q.IsAlgebraCoaction) {f : A →ₐ[k] B} (hf : P.IsEquivariant Q f.toLinearMap)
    (hsurj : Function.Surjective f) {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (g : W ≃ₐ[k] hQ.invariantSubalgebra) :
    ∃ π : hP.invariantSubalgebra →ₐ[k] W,
      IsInvariantQuotient hP.invariantSubalgebra (RingHom.ker f) π ∧
        ∀ x, (g (π x) : B) = f (x : A) := by
  let f' : hP.invariantSubalgebra →ₐ[k] hQ.invariantSubalgebra :=
    (f.comp hP.invariantSubalgebra.val).codRestrict _ fun a ↦ hf.map_mem_invariants a.2
  refine ⟨g.symm.toAlgHom.comp f', ⟨g.symm.surjective.comp fun x ↦ ?_, fun x ↦ ?_⟩, fun x ↦
    congrArg Subtype.val (g.apply_symm_apply (f' x))⟩
  · obtain ⟨a, ha, hax⟩ := hf.exists_invariant_preimage hμ hsurj (n := (x : B)) x.2
    exact ⟨⟨a, ha⟩, Subtype.ext hax⟩
  · exact ((map_eq_zero_iff _ g.symm.injective).trans Subtype.ext_iff).trans RingHom.mem_ker.symm

/-- The invariants of a quotient are the quotient of the invariants. -/
theorem IsAlgebraCoaction.exists_isInvariantQuotient {P : RightComodule k H A}
    (hP : P.IsAlgebraCoaction) (I : Ideal A) (hI : P.IsStable (I.restrictScalars k))
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) :
    ∃ π : hP.invariantSubalgebra →ₐ[k]
        (hP.isAlgebraCoaction_quotient I hI).invariantSubalgebra,
      IsInvariantQuotient hP.invariantSubalgebra I π ∧
        ∀ x, (π x : A ⧸ I) = Ideal.Quotient.mk I (x : A) := by
  obtain ⟨π, hπ, h⟩ := (hP.isEquivariant_mk I hI).exists_isInvariantQuotient hP
    (hP.isAlgebraCoaction_quotient I hI) Ideal.Quotient.mk_surjective hμ AlgEquiv.refl
  exact ⟨π, ⟨hπ.1, fun x ↦ (hπ.2 x).trans Ideal.Quotient.eq_zero_iff_mem⟩, h⟩

/-- A map under which an equivariant surjection stays equivariant is equivariant. -/
theorem IsEquivariant.of_comp_surjective {M N N' : Type*} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] [AddCommGroup N'] [Module k N'] {P : RightComodule k H M}
    {Q : RightComodule k H N} {Q' : RightComodule k H N'} {f : M →ₗ[k] N} {g : N →ₗ[k] N'}
    (hf : P.IsEquivariant Q f) (hgf : P.IsEquivariant Q' (g ∘ₗ f))
    (hsurj : Function.Surjective f) : Q.IsEquivariant Q' g :=
  LinearMap.ext fun n ↦ by
    obtain ⟨m, rfl⟩ := hsurj n
    simp only [LinearMap.comp_apply]
    rw [← hf.apply, ← LinearMap.rTensor_comp_apply]
    exact hgf.apply m

end Canonical

end RightComodule
