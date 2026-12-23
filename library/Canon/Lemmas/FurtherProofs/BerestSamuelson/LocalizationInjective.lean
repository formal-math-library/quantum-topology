/-
Nonsymmetric modules without torsion over the Laurent polynomials in `X`.
-/
import Canon.Lemmas.DAHA.NonsymmetricLift.Induced
import Canon.Lemmas.DAHA.RankOne.FreeExtension
import Canon.Lemmas.DAHA.RankOneDeformation.NoTorsion
import Canon.Lemmas.Tame.Laurent
import Mathlib.Analysis.Complex.Basic

/-!
# Nonsymmetric modules inside their localisations

Let `N` be a module over the symmetric part of the quantum torus at a parameter which is no root
of unity, and suppose it is finite over the polynomials in the threaded element `(1, 0)_T`. Its
nonsymmetric module is then finite over the polynomials in `X + X⁻¹`, so a vector killed by a
polynomial in `X` lies in a finite-dimensional subspace stable under `X` and `Y` and vanishes.

## Main results

* `DAHA.RankOne.TorusRep.finite_aeval_symm`
* `DAHA.RankOne.isFreeOverX_of_finite`
* `DAHA.RankOne.injective_localizationMap_of_finite`
-/

open Skein LaurentPolynomial

noncomputable section

namespace DAHA.RankOne

section Finite

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- A space is finite over the polynomials in an operator exactly when finitely many of its vectors
lie in no proper subspace stable under the operator. -/
theorem finite_aeval_iff (x : Module.End k V) :
    Module.Finite (Polynomial k) (Module.AEval' x) ↔ ∃ S : Set V, S.Finite ∧
      ∀ W : Submodule k V, (∀ w ∈ W, x w ∈ W) → S ⊆ W → W = ⊤ := by
  refine ⟨fun ⟨s, hs⟩ => ⟨(Module.AEval'.of x).symm '' s, s.finite_toSet.image _,
    fun W hW hS => ?_⟩, fun ⟨S, hS, h⟩ => ⟨?_⟩⟩
  · have hle : ⊤ ≤ Module.AEval.mapSubmodule k V x ⟨W, hW⟩ := by
      rw [← hs, Submodule.span_le]
      exact fun n hn => (Module.AEval.mem_mapSubmodule_apply k V x).2 (hS ⟨n, hn, rfl⟩)
    exact eq_top_iff.2 fun v _ => (Module.AEval.mem_mapSubmodule_apply k V x
      (m := Module.AEval'.of x v)).1 (hle trivial)
  · let P := Submodule.span (Polynomial k) (Module.AEval'.of x '' S)
    have h1 := h ((Module.AEval.mapSubmodule k V x).symm P : Submodule k V)
      ((Module.AEval.mapSubmodule k V x).symm P).2
      fun v hv => (Submodule.subset_span ⟨v, hv, rfl⟩ : Module.AEval'.of x v ∈ P)
    have hP : P = ⊤ := eq_top_iff.2 fun v _ =>
      (h1.ge trivial : (Module.AEval'.of x).symm v ∈
        ((Module.AEval.mapSubmodule k V x).symm P : Submodule k V))
    exact hP ▸ Submodule.fg_span (hS.image _)

/-- If the vectors fixed by `s` are finite over the polynomials in `X + X⁻¹`, so is the whole
space. -/
theorem TorusRep.finite_aeval_symm {q : kˣ} (τ : TorusRep k q V) (hq : (q : k) ^ 4 ≠ 1)
    {N : Type*} [AddCommGroup N] [Module k N] (η : N →ₗ[k] V)
    (he : ∀ v, τ.e v ∈ LinearMap.range η) (x : Module.End k N)
    (hx : ∀ n, η (x n) = τ.symm 1 0 (η n))
    (hfin : Module.Finite (Polynomial k) (Module.AEval' x)) :
    Module.Finite (Polynomial k)
      (Module.AEval' ((τ.X : Module.End k V) + (↑τ.X⁻¹ : Module.End k V))) := by
  obtain ⟨S, hS, hgen⟩ := (finite_aeval_iff _).1 hfin
  refine (finite_aeval_iff _).2 ⟨(fun p : (ℤ × ℤ) × N => τ.mono p.1.1 p.1.2 (η p.2)) ''
    (({0, 1} ×ˢ {0, 1}) ×ˢ S), (((Set.toFinite _).prod (Set.toFinite _)).prod hS).image _,
    fun W hW hSW => ?_⟩
  have hSW' : ∀ i ∈ ({0, 1} : Set ℤ), ∀ l ∈ ({0, 1} : Set ℤ), ∀ n ∈ S, τ.mono i l (η n) ∈ W :=
    fun i hi l hl n hn => hSW ⟨((i, l), n), ⟨⟨hi, hl⟩, hn⟩, rfl⟩
  have hadd : ∀ i j l w, τ.mono i 0 (τ.mono j l w) = τ.mono (i + j) l w := fun i j l w => by
    simp [τ.mono_mono_apply]
  have hsymm : ∀ w, ((τ.X : Module.End k V) + (↑τ.X⁻¹ : Module.End k V)) w =
      τ.mono 1 0 w + τ.mono (-1) 0 w := fun w => by simp [TorusRep.mono]
  -- the vectors of `W` that `X` moves into `W` are stable under `X` and its inverse
  let U : Submodule k V := W ⊓ W.comap (τ.mono 1 0)
  have hU : ∀ w, w ∈ U ↔ w ∈ W ∧ τ.mono 1 0 w ∈ W := fun w => Iff.rfl
  have hU1 : ∀ w ∈ U, τ.mono 1 0 w ∈ U := fun w hw => by
    rw [hU] at hw ⊢
    have h := W.sub_mem (hW _ hw.2) hw.1
    rw [hsymm, hadd (-1), neg_add_cancel, τ.mono_zero_zero_apply, add_sub_cancel_right] at h
    exact ⟨hw.2, h⟩
  have hU2 : ∀ w ∈ U, τ.mono (-1) 0 w ∈ U := fun w hw => by
    rw [hU] at hw ⊢
    have h := W.sub_mem (hW _ hw.1) hw.2
    rw [hsymm, add_sub_cancel_left] at h
    exact ⟨h, by rw [hadd, add_neg_cancel, τ.mono_zero_zero_apply]; exact hw.1⟩
  have hUη : ∀ n, η n ∈ U ∧ τ.mono 0 1 (η n) ∈ U := fun n => by
    have h := hgen (U.comap η ⊓ U.comap (τ.mono 0 1 ∘ₗ η)) (fun n hn => ?_) fun n hn => ?_
    · exact (h.ge trivial : n ∈ _)
    · obtain ⟨h0, h1⟩ : η n ∈ U ∧ τ.mono 0 1 (η n) ∈ U := hn
      show η (x n) ∈ U ∧ τ.mono 0 1 (η (x n)) ∈ U
      have h2 := hU1 _ h1
      have h3 := hU2 _ h1
      rw [hadd] at h2 h3
      rw [hx, TorusRep.symm, LinearMap.add_apply, map_add, τ.mono_mono_apply, τ.mono_mono_apply]
      exact ⟨U.add_mem (hU1 _ h0) (hU2 _ h0), U.add_mem (U.smul_mem _ (by simpa using h2))
        (U.smul_mem _ (by simpa using h3))⟩
    · show η n ∈ U ∧ τ.mono 0 1 (η n) ∈ U
      have h := hSW' 0 (by simp) 0 (by simp) n hn
      rw [τ.mono_zero_zero_apply] at h
      rw [hU, hU, hadd]
      exact ⟨⟨h, hSW' 1 (by simp) 0 (by simp) n hn⟩, hSW' 0 (by simp) 1 (by simp) n hn,
        hSW' 1 (by simp) 1 (by simp) n hn⟩
  have hUe : ∀ v, τ.mono 1 0 (τ.e v) ∈ U ∧ τ.mono 2 0 (τ.e v) ∈ U ∧ τ.mono 1 1 (τ.e v) ∈ U ∧
      τ.mono 2 1 (τ.e v) ∈ U := fun v => by
    obtain ⟨n, hn⟩ := he v
    obtain ⟨h0, h1⟩ := hUη n
    rw [← hn]
    have h2 := hU1 _ (hU1 _ h0)
    have h3 := hU1 _ h1
    have h4 := hU1 _ h3
    rw [hadd] at h2 h3 h4
    rw [hadd] at h4
    exact ⟨hU1 _ h0, h2, h3, h4⟩
  refine eq_top_iff.2 fun v _ => (?_ : v ∈ U).1
  rw [← U.smul_mem_iff (sub_ne_zero.2 hq), τ.pow_four_sub_one_smul v]
  exact U.add_mem (U.sub_mem (U.sub_mem (hUe _).2.1 (hUe _).1) (hUe _).2.2.2)
    (U.smul_mem _ (hUe _).2.2.1)

/-- Over a space finite over the polynomials in `X + X⁻¹`, with `q` no root of unity, only the zero
vector is killed by a non-zero polynomial in `X`. -/
theorem TorusRep.eq_zero_of_aeval_X_eq_zero {q : kˣ} (τ : TorusRep k q V)
    (hq : ∀ n : ℕ, 0 < n → (q : k) ^ n ≠ 1)
    [Module.Finite (Polynomial k)
      (Module.AEval' ((τ.X : Module.End k V) + (↑τ.X⁻¹ : Module.End k V)))]
    {p : Polynomial k} (hp : p ≠ 0) {m : V}
    (hm : Polynomial.aeval (τ.X : Module.End k V) p m = 0) : m = 0 := by
  have hq0 : ((q : k) ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 q.ne_zero)
  have hYX : (τ.Y : Module.End k V) * τ.X = ((q : k) ^ 2)⁻¹ • ((τ.X : Module.End k V) * τ.Y) := by
    rw [τ.X_mul_Y, inv_smul_smul₀ (pow_ne_zero 2 q.ne_zero)]
  refine eq_zero_of_mem_locallyFinitePart τ.X τ.Y (fun n hn h => ?_) hq0 hYX ?_
  · rw [inv_pow, inv_eq_one, ← pow_mul] at h
    exact hq _ (by omega) h
  -- the orbit of `m` is a quotient of the polynomials modulo `p`
  let φ : Polynomial k →ₗ[k] V :=
    (LinearMap.applyₗ (R := k) m).comp (Polynomial.aeval (τ.X : Module.End k V)).toLinearMap
  have : Module.Finite k (AdjoinRoot p) := (AdjoinRoot.powerBasis hp).finite
  let χ : AdjoinRoot p →ₗ[k] V :=
    (Submodule.restrictScalars k (Ideal.span {p})).liftQ φ fun f hf => by
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hf
      simp [φ, hm]
  refine ⟨LinearMap.range χ, inferInstance, ?_, AdjoinRoot.mk p 1, ?_⟩
  · rintro _ ⟨a, rfl⟩
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective a
    refine ⟨AdjoinRoot.mk p (Polynomial.X * f), ?_⟩
    show φ _ = (τ.X : Module.End k V) (φ f)
    simp [φ]
  · show φ 1 = m
    simp [φ]

end Finite

variable {A : ℂˣ} {N : Type*} [AddCommGroup N] [Module ℂ N]
  (ρ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[ℂ] Module.End ℂ N)

/-- The nonsymmetric module of a module finite over the polynomials in `(1, 0)_T` is finite over
the polynomials in `X + X⁻¹`. -/
theorem finite_aeval_inducedModule (hA : (A : ℂ) ^ 4 ≠ 1)
    (hfin : Module.Finite (Polynomial ℂ)
      (Module.AEval' (ρ (QuantumTorus.threaded A detForm (1, 0))))) :
    Module.Finite (Polynomial ℂ) (Module.AEval'
      (((TorusRep.ofModule A (InducedModule ρ)).X : Module.End ℂ (InducedModule ρ)) +
        (↑(TorusRep.ofModule A (InducedModule ρ)).X⁻¹ : Module.End ℂ (InducedModule ρ)))) := by
  obtain ⟨-, hfix, heq⟩ := isNonsymmetricModule_inducedModule ρ
  let τ := TorusRep.ofModule A (InducedModule ρ)
  exact τ.finite_aeval_symm hA (toInducedModule ρ)
    (fun v => (hfix _).2 ((symmetrizer_smul_eq_self_iff _).2 (τ.s_e_apply v))) _
    (fun n => by
      rw [heq, TorusRep.ofModule_symm_apply, mul_zero, zpow_zero, Units.val_one, one_smul]) hfin

/-- When `A` is no root of unity, the nonsymmetric module of a module finite over the polynomials in
`(1, 0)_T` has no torsion over the Laurent polynomials in `X`. -/
theorem eq_zero_of_evalX_smul_of_finite (hA : ∀ n : ℕ, 0 < n → (A : ℂ) ^ n ≠ 1)
    (hfin : Module.Finite (Polynomial ℂ)
      (Module.AEval' (ρ (QuantumTorus.threaded A detForm (1, 0)))))
    {f : ℂ[T;T⁻¹]} (hf : f ≠ 0) {m : InducedModule ρ} (hfm : evalX A f • m = 0) : m = 0 := by
  have := finite_aeval_inducedModule ρ (hA 4 (by norm_num)) hfin
  set τ := TorusRep.ofModule A (InducedModule ρ)
  obtain ⟨n, p, hp⟩ := exists_T_pow f
  have haeval : Polynomial.aeval (τ.X : Module.End ℂ (InducedModule ρ)) =
      (TorusRep.actionHom A (InducedModule ρ)).comp ((evalX A).comp Polynomial.toLaurentAlg) := by
    refine Polynomial.algHom_ext ?_
    rw [Polynomial.aeval_X, AlgHom.comp_apply, AlgHom.comp_apply, Polynomial.toLaurentAlg_apply,
      Polynomial.toLaurent_X, evalX_T]
    rfl
  refine τ.eq_zero_of_aeval_X_eq_zero hA (p := p) (fun h => hf ?_) ?_
  · rw [h, map_zero] at hp
    exact (isUnit_T n).mul_left_eq_zero.1 hp.symm
  · rw [haeval, AlgHom.comp_apply, AlgHom.comp_apply, Polynomial.toLaurentAlg_apply, hp, mul_comm,
      map_mul, map_mul, Module.End.mul_apply]
    exact (congrArg _ hfm).trans (map_zero _)

/-- The nonsymmetric module of a module finite over the polynomials in `(1, 0)_T` is free over the
Laurent polynomials in `X`, when `A` is no root of unity. -/
theorem isFreeOverX_of_finite (hA : ∀ n : ℕ, 0 < n → (A : ℂ) ^ n ≠ 1)
    (hfin : Module.Finite (Polynomial ℂ)
      (Module.AEval' (ρ (QuantumTorus.threaded A detForm (1, 0))))) :
    IsFreeOverX A (InducedModule ρ) := by
  let _ : Module ℂ[T;T⁻¹] (InducedModule ρ) := Module.compHom _ (evalX A).toRingHom
  have := isPrincipalIdealRing_laurentPolynomial ℂ
  have : IsScalarTower ℂ ℂ[T;T⁻¹] (InducedModule ρ) := ⟨fun a f m => by
    show evalX A (a • f) • m = a • evalX A f • m
    rw [map_smul, smul_assoc]⟩
  obtain ⟨S, hS, h⟩ := (finite_aeval_iff _).1
    (finite_aeval_inducedModule ρ (hA 4 (by norm_num)) hfin)
  set τ := TorusRep.ofModule A (InducedModule ρ)
  have hspan : Submodule.span ℂ[T;T⁻¹] S = ⊤ := by
    rw [← Submodule.restrictScalars_eq_top_iff ℂ]
    refine h _ (fun w hw => ?_) Submodule.subset_span
    have h1 : ((τ.X : Module.End ℂ (InducedModule ρ)) + ↑τ.X⁻¹) w =
        ofTorus A (QuantumTorus.e A detForm (1, 0)) • w +
          ofTorus A (QuantumTorus.e A detForm (-1, 0)) • w := by
      simpa [TorusRep.symm, TorusRep.mono, QuantumTorus.coe_threaded, add_smul] using
        TorusRep.ofModule_symm_apply A (InducedModule ρ) 1 0 w
    have h2 : evalX A (T 1 + T (-1)) • w ∈ Submodule.span ℂ[T;T⁻¹] S :=
      Submodule.smul_mem _ (T 1 + T (-1) : ℂ[T;T⁻¹]) hw
    rw [map_add, evalX_T, evalX_T, add_smul, ← h1] at h2
    exact h2
  have : Module.Finite ℂ[T;T⁻¹] (InducedModule ρ) := ⟨hspan ▸ Submodule.fg_span hS⟩
  have : Module.IsTorsionFree ℂ[T;T⁻¹] (InducedModule ρ) :=
    .of_smul_eq_zero fun f m hm => or_iff_not_imp_left.2 fun hf =>
      eq_zero_of_evalX_smul_of_finite ρ hA hfin hf hm
  exact Module.free_of_finite_type_torsion_free'

/-- The nonsymmetric module of a module finite over the polynomials in `(1, 0)_T` embeds into its
localisation at the non-zero polynomials in `X`, when `A` is no root of unity. -/
theorem injective_localizationMap_of_finite (hA : ∀ n : ℕ, 0 < n → (A : ℂ) ^ n ≠ 1)
    (hfin : Module.Finite (Polynomial ℂ)
      (Module.AEval' (ρ (QuantumTorus.threaded A detForm (1, 0))))) :
    Function.Injective (β := LocalizedInducedModule ρ) (localizationMap A (InducedModule ρ)) := by
  refine (injective_iff_map_eq_zero _).2 fun m hm => ?_
  obtain ⟨u, v, h1, h2⟩ := OreLocalization.oreDiv_eq_iff.1 (hm.trans OreLocalization.zero_def)
  obtain ⟨f, hf, hu⟩ := (mem_polynomialsInX_iff A).1 u.2
  refine eq_zero_of_evalX_smul_of_finite ρ hA hfin hf ?_
  rw [hu, ← mul_one (u : CrossedProduct ℂ A)]
  exact (congrArg (· • m) h2).trans (by simpa using h1.symm)

end DAHA.RankOne

end
