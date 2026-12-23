import Canon.Lemmas.LanglandsTheory.ChartDetect.FiniteCover
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Spectrum.Prime.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# A smooth covering with points over a finite projective algebra

Let `T` be a smooth algebra with non-empty fibres over an algebra `Γ` that is finite projective
over `B`.  The `B`-algebras over which `T` has a point in `Γ` are those under the Weil restriction
of `T`, and adding coordinates along a complement of `Γ` in a free module gives a smooth
`B`-algebra with surjective spectrum over which `T` has such a point.

## Main results

* `LanglandsTheory.exists_smooth_point_cover`
-/

universe u

open scoped TensorProduct

namespace LanglandsTheory

namespace PointCover

variable {B Γ : Type u} [CommRing B] [CommRing Γ] [Algebra B Γ] {N m : ℕ}
  (π : (Fin N → B) →ₗ[B] Γ) (s : Γ →ₗ[B] Fin N → B)

/-- A coordinate of an element of the extension of scalars along a summand of a free module. -/
noncomputable def coord (C : Type u) [CommRing C] [Algebra B C] (l : Fin N) :
    Γ ⊗[B] C →ₗ[B] C :=
  (TensorProduct.lid B C).toLinearMap ∘ₗ LinearMap.rTensor C (LinearMap.proj l ∘ₗ s)

/-- The element with given coordinates. -/
noncomputable def element {C : Type u} [CommRing C] [Algebra B C] (v : Fin m × Fin N → C)
    (i : Fin m) : Γ ⊗[B] C :=
  ∑ l, π (Pi.single l 1) ⊗ₜ v (i, l)

variable {C C' : Type u} [CommRing C] [Algebra B C] [CommRing C'] [Algebra B C']

theorem coord_map (φ : C →ₐ[B] C') (l : Fin N) (z : Γ ⊗[B] C) :
    coord s C' l (Algebra.TensorProduct.map (AlgHom.id Γ Γ) φ z) = φ (coord s C l z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c d => simp [coord]
  | add x y hx hy => simp [map_add, hx, hy]

theorem element_map (φ : C →ₐ[B] C') (v : Fin m × Fin N → C) (i : Fin m) :
    Algebra.TensorProduct.map (AlgHom.id Γ Γ) φ (element π v i) = element π (φ ∘ v) i := by
  simp [element]

theorem sum_coord (hs : π ∘ₗ s = .id) (z : Γ ⊗[B] C) :
    ∑ l, π (Pi.single l 1) ⊗ₜ coord s C l z = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c d =>
    have hc : ∑ l, s c l • π (Pi.single l 1) = c := by
      conv_rhs => rw [← LinearMap.id_apply (R := B) c, ← hs, LinearMap.comp_apply,
        pi_eq_sum_univ' (s c), map_sum]
      simp only [map_smul]
    conv_rhs => rw [← hc, TensorProduct.sum_tmul]
    simp [coord, TensorProduct.smul_tmul']
  | add x y hx hy => simp [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]

end PointCover

/-- A smooth algebra with non-empty fibres over a finite algebra has points over the extensions of
scalars of that algebra to algebraically closed fields. -/
theorem nonempty_algHom_closedFibre {B Γ T : Type u} [CommRing B] [CommRing Γ] [Algebra B Γ]
    [Module.Finite B Γ] [CommRing T] [Algebra Γ T] [Algebra.Smooth Γ T]
    [Module.FaithfullyFlat Γ T] (K : Type u) [Field K] [IsAlgClosed K] [Algebra B K] :
    Nonempty (T →ₐ[Γ] Γ ⊗[B] K) := by
  let ΓK := K ⊗[B] Γ
  let _ : Algebra Γ ΓK := Algebra.TensorProduct.rightAlgebra
  obtain ⟨z⟩ := exists_algHom_of_finite K (R := ΓK) (T := ΓK ⊗[Γ] T)
  let x₀ := (z.restrictScalars Γ).comp
    (Algebra.TensorProduct.includeRight : T →ₐ[Γ] ΓK ⊗[Γ] T)
  exact ⟨{ (Algebra.TensorProduct.comm B K Γ).toAlgHom.toRingHom.comp x₀.toRingHom with
    commutes' := fun t =>
      (congrArg (Algebra.TensorProduct.comm B K Γ) (x₀.commutes t)).trans rfl }⟩

open PointCover in
/-- **A smooth algebra with non-empty fibres over a finite projective algebra has a point over a
smooth covering.** -/
theorem exists_smooth_point_cover {B Γ T : Type u} [CommRing B] [CommRing Γ] [Algebra B Γ]
    [Module.Finite B Γ] [Module.Projective B Γ] [CommRing T] [Algebra Γ T] [Algebra.Smooth Γ T]
    [Module.FaithfullyFlat Γ T] :
    ∃ (W : Type u) (_ : CommRing W) (_ : Algebra B W), Algebra.Smooth B W ∧
      Function.Surjective (PrimeSpectrum.comap (algebraMap B W)) ∧
        Nonempty (T →ₐ[Γ] Γ ⊗[B] W) := by
  classical
  obtain ⟨N, π, s, -, -, hs⟩ := Module.Finite.exists_comp_eq_id_of_projective B Γ
  obtain ⟨m, θ, hθ, hfg⟩ := (inferInstance : Algebra.FinitePresentation Γ T).out
  obtain ⟨F, hF'⟩ := hfg
  have hF : Ideal.span (F : Set (MvPolynomial (Fin m) Γ)) = RingHom.ker θ := hF'
  let V := MvPolynomial (Fin m × Fin N) B
  let E : Finset V := (F ×ˢ (Finset.univ : Finset (Fin N))).image fun p =>
    coord s V p.2 (MvPolynomial.aeval (element π MvPolynomial.X) p.1)
  let I : Ideal V := Ideal.span E
  -- points with given coordinates
  have hev : ∀ {C : Type u} [CommRing C] [Algebra B C] (φ : V →ₐ[B] C) (f : MvPolynomial (Fin m) Γ),
      Algebra.TensorProduct.map (AlgHom.id Γ Γ) φ
          (MvPolynomial.aeval (element π MvPolynomial.X) f) =
        MvPolynomial.aeval (element π (φ ∘ MvPolynomial.X)) f := fun φ f => by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp only [element_map]
  have hpoint : ∀ {C : Type u} [CommRing C] [Algebra B C] (φ : V →ₐ[B] C), I ≤ RingHom.ker φ →
      ∃ x : T →ₐ[Γ] Γ ⊗[B] C, ∀ i, x (θ (MvPolynomial.X i)) =
        element π (φ ∘ MvPolynomial.X) i := by
    intro C _ _ φ hφ
    have hker : RingHom.ker θ ≤
        RingHom.ker (MvPolynomial.aeval (R := Γ) (element π (φ ∘ MvPolynomial.X))) := by
      rw [← hF, Submodule.span_le]
      intro f hf
      rw [SetLike.mem_coe, RingHom.mem_ker, ← hev φ,
        ← sum_coord π s hs (MvPolynomial.aeval (element π MvPolynomial.X) f), map_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      have : φ (coord s V l (MvPolynomial.aeval (element π MvPolynomial.X) f)) = 0 :=
        hφ (Ideal.subset_span (Finset.mem_image.2 ⟨(f, l), Finset.mem_product.2
          ⟨hf, Finset.mem_univ _⟩, rfl⟩))
      rw [Algebra.TensorProduct.map_tmul]
      exact (congrArg (_ ⊗ₜ[B] ·) this).trans (TensorProduct.tmul_zero _ _)
    exact ⟨AlgHom.liftOfSurjective θ hθ _ hker, fun i =>
      (AlgHom.liftOfSurjective_apply θ hθ _ hker _).trans (MvPolynomial.aeval_X _ _)⟩
  -- and conversely
  have hcoord : ∀ {C : Type u} [CommRing C] [Algebra B C] (x : T →ₐ[Γ] Γ ⊗[B] C)
      (v : Fin m × Fin N → C), (∀ i, element π v i = x (θ (MvPolynomial.X i))) →
        I ≤ RingHom.ker (MvPolynomial.aeval (R := B) v) := by
    intro C _ _ x v hv
    refine Ideal.span_le.2 fun e he => ?_
    obtain ⟨⟨f, l⟩, hfl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he)
    have hx : MvPolynomial.aeval (R := Γ) (element π v) = x.comp θ :=
      MvPolynomial.algHom_ext fun i => by simp [hv i]
    have hX : (MvPolynomial.aeval (R := B) v) ∘ MvPolynomial.X = v := funext fun j => by simp
    have h0 : θ f = 0 := RingHom.mem_ker.1 (hF ▸ Ideal.subset_span (Finset.mem_product.1 hfl).1)
    rw [SetLike.mem_coe, RingHom.mem_ker, ← coord_map, hev, hX, hx, AlgHom.comp_apply, h0,
      map_zero, map_zero]
  obtain ⟨x, hx⟩ := hpoint (Ideal.Quotient.mkₐ B I) (fun e he => Ideal.Quotient.eq_zero_iff_mem.2 he)
  refine ⟨V ⧸ I, inferInstance, inferInstance, ?_, fun p => ?_, ⟨x⟩⟩
  · have : Algebra.FinitePresentation B (V ⧸ I) :=
      Algebra.FinitePresentation.quotient ⟨E, rfl⟩
    have : Algebra.FormallySmooth B (V ⧸ I) := by
      refine Algebra.FormallySmooth.of_comp_surjective fun C _ _ J hJ g => ?_
      let v' : Fin m × Fin N → C ⧸ J := fun j => g (Ideal.Quotient.mk I (MvPolynomial.X j))
      have hv' : g.comp (Ideal.Quotient.mkₐ B I) ∘ MvPolynomial.X = v' := rfl
      obtain ⟨xJ, hxJ⟩ := hpoint (g.comp (Ideal.Quotient.mkₐ B I))
        (fun e he => by simp [Ideal.Quotient.eq_zero_iff_mem.2 he])
      let q : Γ ⊗[B] C →ₐ[Γ] Γ ⊗[B] (C ⧸ J) :=
        Algebra.TensorProduct.map (AlgHom.id Γ Γ) (Ideal.Quotient.mkₐ B J)
      have hq : Function.Surjective q :=
        Algebra.TensorProduct.map_surjective _ _ Function.surjective_id Ideal.Quotient.mk_surjective
      have hq2 : IsNilpotent (RingHom.ker (q : Γ ⊗[B] C →+* Γ ⊗[B] (C ⧸ J))) := by
        refine ⟨2, le_bot_iff.1 (le_trans (Ideal.pow_right_mono (le_of_eq ?_) 2) (le_of_eq
          (by rw [← Ideal.map_pow, hJ, Ideal.map_bot] :
            (J.map (Algebra.TensorProduct.includeRight : C →ₐ[B] Γ ⊗[B] C)) ^ 2 = ⊥)))⟩
        have h := Algebra.TensorProduct.lTensor_ker (A := Γ) (Ideal.Quotient.mkₐ B J)
          Ideal.Quotient.mk_surjective
        rw [show RingHom.ker (Ideal.Quotient.mkₐ B J) = J from Ideal.mk_ker] at h
        exact h
      let xC := Algebra.FormallySmooth.liftOfSurjective xJ q hq hq2
      choose a ha using fun j => Ideal.Quotient.mk_surjective (v' j)
      let v : Fin m × Fin N → C := fun j =>
        a j + coord s C j.2 (xC (θ (MvPolynomial.X j.1)) - element π a j.1)
      have hv : ∀ i, element π v i = xC (θ (MvPolynomial.X i)) := fun i => by
        simp only [element, v, TensorProduct.tmul_add, Finset.sum_add_distrib, sum_coord π s hs]
        abel
      have hva : ∀ j, Ideal.Quotient.mk J (v j) = v' j := fun j => by
        have hz : q (xC (θ (MvPolynomial.X j.1)) - element π a j.1) = 0 := by
          rw [map_sub, sub_eq_zero]
          exact ((Algebra.FormallySmooth.liftOfSurjective_apply xJ q hq hq2 _).trans
            (hxJ j.1)).trans ((element_map π _ a j.1).trans
              (congrArg (element π · j.1) (funext ha : (Ideal.Quotient.mkₐ B J) ∘ a = v'))).symm
        have hc := coord_map s (Ideal.Quotient.mkₐ B J) j.2
          (xC (θ (MvPolynomial.X j.1)) - element π a j.1)
        rw [show Algebra.TensorProduct.map _ _ _ = _ from hz, map_zero] at hc
        simp only [v, map_add, ha]
        exact (congrArg (v' j + ·) hc.symm).trans (add_zero _)
      refine ⟨Ideal.Quotient.liftₐ I (MvPolynomial.aeval v) fun e he => hcoord xC v hv he, ?_⟩
      refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun j => ?_)
      exact (congrArg (Ideal.Quotient.mk J) (MvPolynomial.aeval_X v j)).trans (hva j)
    exact {}
  · suffices h : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra B K],
        RingHom.ker (algebraMap B K) = p.asIdeal →
          p ∈ Set.range (PrimeSpectrum.comap (algebraMap B (V ⧸ I))) by
      let _ : Algebra B (AlgebraicClosure p.asIdeal.ResidueField) :=
        ((algebraMap p.asIdeal.ResidueField _).comp
          (algebraMap B p.asIdeal.ResidueField)).toAlgebra
      refine h (AlgebraicClosure p.asIdeal.ResidueField) ?_
      rw [RingHom.algebraMap_toAlgebra, RingHom.ker_comp_of_injective _ (RingHom.injective _)]
      exact Ideal.ker_algebraMap_residueField p.asIdeal
    intro K _ _ _ hK
    obtain ⟨xK⟩ := nonempty_algHom_closedFibre (B := B) (Γ := Γ) (T := T) K
    let v : Fin m × Fin N → K := fun j => coord s K j.2 (xK (θ (MvPolynomial.X j.1)))
    have hv : ∀ i, element π v i = xK (θ (MvPolynomial.X i)) := fun i =>
      sum_coord π s hs (xK (θ (MvPolynomial.X i)))
    have hI : ∀ e ∈ I, MvPolynomial.aeval (R := B) v e = 0 := hcoord xK v hv
    let f : V ⧸ I →ₐ[B] K := Ideal.Quotient.liftₐ I (MvPolynomial.aeval v) hI
    refine ⟨PrimeSpectrum.comap f.toRingHom ⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    rw [← PrimeSpectrum.comap_comp_apply]
    refine PrimeSpectrum.ext ?_
    show (⊥ : Ideal K).comap (f.toRingHom.comp (algebraMap B (V ⧸ I))) = _
    rw [show f.toRingHom.comp (algebraMap B (V ⧸ I)) = algebraMap B K from f.comp_algebraMap]
    exact hK

end LanglandsTheory
