import Canon.Lemmas.AffineGroup.TorsorLifting.Frame
import Canon.Lemmas.ClassicalLanglands.BunG.Isom.Chart
import Mathlib.RingTheory.Smooth.AdicCompletion

/-!
# Affine torsors over complete bases

Let `G` be smooth and linearly reductive.  A torsor over `Spec B` is the inverse image of that of
frames along a map from a smooth algebra `C`.  When `B` is complete for an ideal `J`, two torsors
with one reduction modulo `J` are isomorphic, as the scheme of isomorphisms is smooth.  So a
torsor over `B` comes from a complete algebra `B₀` as soon as the map of `C` modulo `J` does.

## Main results

* `LanglandsSpectral.exists_hom_of_isAdicComplete`: torsors with one reduction.
* `LanglandsSpectral.exists_hom_of_frames`: every torsor comes from a smooth algebra.
* `LanglandsSpectral.exists_hom_of_complete_model`: descent to a complete algebra.
-/

noncomputable section

universe u

open TensorProduct RightComodule HopfAlgebra AffineTorsor

namespace LanglandsSpectral

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  [CommRing B] [Algebra k B]

/-- The algebra of isomorphisms of two torsors under a smooth group is smooth. -/
theorem smooth_isom (P Q : AffineTorsor k H B) : Algebra.Smooth B (isom P Q) :=
  have := P.isTorsor.faithfullyFlat
  have := Q.isTorsor.smooth
  have : Algebra.Smooth P.A (P.A ⊗[B] isom P Q) :=
    .of_equiv (P.isTorsor.isomTrivialization Q.isTorsor).symm
  .of_smooth_tensorProduct_of_faithfullyFlat P.A

/-- **Torsors over a complete base with one reduction are isomorphic.** -/
theorem exists_hom_of_isAdicComplete {J : Ideal B} [IsAdicComplete J B] {P Q : AffineTorsor k H B}
    {U : AffineTorsor k H (B ⧸ J)} (h : Hom (Ideal.Quotient.mkₐ k J) P U)
    (h' : Hom (Ideal.Quotient.mkₐ k J) Q U) : Nonempty (Hom (AlgHom.id k B) Q P) := by
  have := smooth_isom P Q
  obtain ⟨φ, hφ, -⟩ := existsUnique_point h h'
  let φ' : isom P Q →ₐ[B] B ⧸ J := { φ.toRingHom with commutes' := point_algebraMap h h' hφ }
  obtain ⟨ψ, -⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete φ'
  obtain ⟨g, -⟩ := exists_hom_of_point (Hom.id P) (ψ.restrictScalars k) ψ.commutes
  exact ⟨g⟩

/-- **Every torsor is an inverse image of one over a smooth algebra.** -/
theorem exists_hom_of_frames {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (T : AffineTorsor k H B) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra k C) (_ : Algebra.Smooth k C)
      (U : AffineTorsor k H C) (φ : C →ₐ[k] B), Nonempty (Hom φ U T) := by
  obtain ⟨n, c, hc, htop⟩ := exists_comatrix_adjoin_eq_top k H
  obtain ⟨N, θ, hθ⟩ := T.isTorsor.exists_frame hμ hc
  let hF := FrameRing.isAlgebraCoaction (N := N) hc
  have := FrameRing.smooth_invariants (N := N) hc hμ htop
  let ι := IsScalarTower.toAlgHom k B T.A
  let φ : hF.invariantSubalgebra →ₐ[k] B :=
    (AlgEquiv.ofInjective ι (injective_algebraMap T)).symm.toAlgHom.comp
      ((θ.comp hF.invariantSubalgebra.val).codRestrict _
        fun b => T.isTorsor.mem_range_algebraMap (hθ.map_mem_invariants b.2))
  refine ⟨hF.invariantSubalgebra, inferInstance, inferInstance, inferInstance,
    ⟨FrameRing k N n, FrameRing.coaction hc, hF, FrameRing.isTorsor hc hμ htop⟩, φ,
    ⟨θ, hθ, fun b => Eq.symm ?_⟩⟩
  exact congrArg Subtype.val ((AlgEquiv.ofInjective ι (injective_algebraMap T)).apply_symm_apply
    ((θ.comp hF.invariantSubalgebra.val).codRestrict ι.range
      (fun b => T.isTorsor.mem_range_algebraMap (hθ.map_mem_invariants b.2)) b))

/-- **A torsor over a complete algebra comes from a complete algebra** to whose reduction the
reduction of the map of frames descends. -/
theorem exists_hom_of_complete_model {C B₀ : Type u} [CommRing C] [Algebra k C]
    [Algebra.Smooth k C] [CommRing B₀] [Algebra k B₀] {J₀ : Ideal B₀} [IsAdicComplete J₀ B₀]
    {J : Ideal B} [IsAdicComplete J B] {T : AffineTorsor k H B} {U : AffineTorsor k H C}
    {φ : C →ₐ[k] B} (e : Hom φ U T) (f : B₀ →ₐ[k] B) (hf : J₀ ≤ J.comap f)
    (φ₀ : C →ₐ[k] B₀ ⧸ J₀)
    (hφ₀ : (Ideal.quotientMapₐ J f hf).comp φ₀ = (Ideal.Quotient.mkₐ k J).comp φ) :
    ∃ T₀ : AffineTorsor k H B₀, Nonempty (Hom f T₀ T) := by
  obtain ⟨ψ, hψ⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete φ₀
  let T₀ := U.baseChange ψ
  let P := T₀.baseChange f
  let m := Ideal.Quotient.mkₐ k J
  let χ := f.comp ψ
  let a : Hom χ U P := (T₀.baseChangeHom f).comp (U.baseChangeHom ψ) fun _ => rfl
  have hχ : m.comp χ = m.comp φ := by
    rw [← hφ₀, ← hψ]
    rfl
  let d : Hom (m.comp φ) U (P.baseChange m) :=
    (P.baseChangeHom m).comp a fun b => (AlgHom.congr_fun hχ b).symm
  obtain ⟨u, -⟩ := e.existsUnique_extend (χ := m) (fun _ => rfl) d
  obtain ⟨g⟩ := exists_hom_of_isAdicComplete u (P.baseChangeHom m)
  exact ⟨T₀, ⟨g.comp (T₀.baseChangeHom f) fun _ => rfl⟩⟩

end LanglandsSpectral
