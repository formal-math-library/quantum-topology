/-
The kernel of the twisted odd signature operator of an exact complex in degree one.
-/
import Canon.Lemmas.Gauge.CovariantSquare
import Canon.Lemmas.Gauge.TwistedSignature.Basic
import Canon.Lemmas.Manifold.HodgeStarInverse
import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# The kernel of the twisted odd signature operator

Let the twisted derivative square to zero on functions and let its closed one-forms be exact. Then
the kernel of the twisted operator on a closed oriented three-manifold consists of the pairs
`(0, ⋆f)` with `f` parallel, whatever the metric. So the dimension of the kernel does not depend
on the metric.

The symmetric operator enters through an inner product space of pairs in which one-forms and
three-forms are orthogonal.

## Main results

* `Gauge.eigenspace_twistedSignature_zero`, `Gauge.eigenCount_twistedSignature_zero`.
* `Gauge.twistedExtDeriv_twice_of_isFlat`, `Gauge.exists_eq_twistedExtDeriv_of_subsingleton`:
  the two hypotheses for a flat connection without first cohomology.
-/

open Module
open scoped Manifold ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
  {o : Manifold.Orientation I M}
  {Φ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}

omit [FiniteDimensional ℝ E] in
/-- The twisted derivative of zero is zero. -/
theorem twistedExtDeriv_zero (Φ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W))
    {k : ℕ} : twistedExtDeriv Φ (0 : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] W) = 0 :=
  map_zero (twistedExtDerivLinear Φ k)

omit [FiniteDimensional ℝ E] in
/-- The twisted derivative of the opposite of a form. -/
theorem twistedExtDeriv_neg {k : ℕ} (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] W) :
    twistedExtDeriv Φ (-η) = -twistedExtDeriv Φ η := by
  rw [← neg_one_smul ℝ η, ← neg_one_smul ℝ (twistedExtDeriv Φ η), twistedExtDeriv, twistedExtDeriv,
    Manifold.extDeriv_smul, Manifold.wedgeOne_smul_right, smul_add]

/-- Membership in the domain of the twisted operator. -/
theorem mk_mem_twistedPairs {a : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] W}
    {b : (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] W} (ha : Manifold.IsSmoothForm I a)
    (hb : Manifold.IsSmoothForm I b) (ha' : Manifold.IsSmoothForm I (Manifold.hodgeStar g o 2 a))
    (hb' : Manifold.IsSmoothForm I (Manifold.hodgeStar g o 0 b)) :
    (a, b) ∈ twistedPairs g o W :=
  ⟨⟨ha, hb⟩, ha', hb'⟩

/-- The values of the twisted operator. -/
theorem twistedSignature_apply (p : twistedPairs g o W) :
    twistedSignature Φ g o p =
      (Manifold.hodgeStar g o 1 (twistedExtDeriv Φ p.1.1) -
          twistedExtDeriv Φ (Manifold.hodgeStar g o 0 p.1.2),
        twistedExtDeriv Φ (Manifold.hodgeStar g o 2 p.1.1)) :=
  rfl

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  {e : S →ₗ[ℝ] ((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] W) ×
    ((x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] W)}
  {T : End ℝ S}

/-- The image of a pair under the operator, through the realisation. -/
theorem embed_apply_eq (hrange : LinearMap.range e = twistedPairs g o W)
    (hT : ∀ v (h : e v ∈ twistedPairs g o W), twistedSignature Φ g o ⟨e v, h⟩ = e (T v)) (v : S) :
    e (T v) = (Manifold.hodgeStar g o 1 (twistedExtDeriv Φ (e v).1) -
        twistedExtDeriv Φ (Manifold.hodgeStar g o 0 (e v).2),
      twistedExtDeriv Φ (Manifold.hodgeStar g o 2 (e v).1)) :=
  (hT v (hrange.le ⟨v, rfl⟩)).symm.trans (twistedSignature_apply _)

/-- In the kernel of the operator the three-form is parallel and the one-form closed. -/
theorem extDeriv_eq_zero_of_apply_eq_zero (h3 : finrank ℝ E = 3)
    (hrange : LinearMap.range e = twistedPairs g o W)
    (hT : ∀ v (h : e v ∈ twistedPairs g o W), twistedSignature Φ g o ⟨e v, h⟩ = e (T v))
    (hsymm : T.IsSymmetric)
    (horth : ∀ v w, (e v).2 = 0 → (e w).1 = 0 → ⟪v, w⟫ = 0)
    (hdd : ∀ f : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] W, Manifold.IsSmoothForm I f →
      Manifold.IsSmoothForm I (twistedExtDeriv Φ f) →
        twistedExtDeriv Φ (twistedExtDeriv Φ f) = 0)
    {v : S} (hv : T v = 0) :
    twistedExtDeriv Φ (e v).1 = 0 ∧ twistedExtDeriv Φ (Manifold.hodgeStar g o 0 (e v).2) = 0 ∧
      twistedExtDeriv Φ (Manifold.hodgeStar g o 2 (e v).1) = 0 := by
  have hmem : e v ∈ twistedPairs g o W := hrange.le ⟨v, rfl⟩
  have h3' : Manifold.IsSmoothForm I (e v).2 := hmem.1.2
  have h0 : Manifold.IsSmoothForm I (Manifold.hodgeStar g o 0 (e v).2) := hmem.2.2
  have hm2 : ((0 : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] W), (e v).2) ∈ twistedPairs g o W :=
    mk_mem_twistedPairs Manifold.isSmoothForm_zero h3'
      (by rw [map_zero]; exact Manifold.isSmoothForm_zero) h0
  obtain ⟨v₂, hv₂⟩ := hrange.ge hm2
  have hv1 : e (v - v₂) = ((e v).1, 0) := by
    rw [map_sub, hv₂]
    exact Prod.ext (sub_zero _) (sub_self _)
  have hT2 : e (T v₂) = (-twistedExtDeriv Φ (Manifold.hodgeStar g o 0 (e v).2), 0) := by
    rw [embed_apply_eq hrange hT, hv₂]
    simp only [twistedExtDeriv_zero, map_zero, zero_sub]
  have hTT : (e (T (T v₂))).1 = 0 := by
    have hd : Manifold.IsSmoothForm I
        (-(-twistedExtDeriv Φ (Manifold.hodgeStar g o 0 (e v).2))) := by
      have h : e (T v₂) ∈ twistedPairs g o W := hrange.le ⟨_, rfl⟩
      rw [hT2] at h
      exact (neg_mem h.1.1 : _ ∈ valuedForms I M W 1)
    rw [neg_neg] at hd
    rw [embed_apply_eq hrange hT, hT2]
    simp only [map_zero, twistedExtDeriv_zero, sub_zero]
    rw [twistedExtDeriv_neg, hdd _ h0 hd, neg_zero, map_zero]
  have hneg : T (v - v₂) = -T v₂ := by rw [map_sub, hv, zero_sub]
  have hz : T v₂ = 0 := inner_self_eq_zero (𝕜 := ℝ).mp <| by
    have h : ⟪T (v - v₂), T v₂⟫ = 0 := by
      rw [hsymm]
      exact horth _ _ (by rw [hv1]) hTT
    rw [hneg, inner_neg_left, neg_eq_zero] at h
    exact h
  have hb : twistedExtDeriv Φ (Manifold.hodgeStar g o 0 (e v).2) = 0 := by
    rw [hz, map_zero] at hT2
    exact neg_eq_zero.mp (congrArg Prod.fst hT2).symm
  have h := embed_apply_eq hrange hT v
  rw [hv, map_zero, hb, sub_zero] at h
  exact ⟨Manifold.eq_zero_of_hodgeStar_two_form_eq_zero g o h3 (congrArg Prod.fst h).symm, hb,
    (congrArg Prod.snd h).symm⟩

/-- **The kernel.** It consists of the pairs `(0, ⋆f)` with `f` parallel. -/
theorem eigenspace_twistedSignature_zero (h3 : finrank ℝ E = 3) (he : Function.Injective e)
    (hrange : LinearMap.range e = twistedPairs g o W)
    (hT : ∀ v (h : e v ∈ twistedPairs g o W), twistedSignature Φ g o ⟨e v, h⟩ = e (T v))
    (hsymm : T.IsSymmetric)
    (horth : ∀ v w, (e v).2 = 0 → (e w).1 = 0 → ⟪v, w⟫ = 0)
    (hdd : ∀ f : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] W, Manifold.IsSmoothForm I f →
      Manifold.IsSmoothForm I (twistedExtDeriv Φ f) →
        twistedExtDeriv Φ (twistedExtDeriv Φ f) = 0)
    (hexact : ∀ a : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] W, Manifold.IsSmoothForm I a →
      twistedExtDeriv Φ a = 0 → ∃ f, Manifold.IsSmoothForm I f ∧ a = twistedExtDeriv Φ f)
    (hstar : ∀ f : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] W, Manifold.IsSmoothForm I f →
      Manifold.IsSmoothForm I (Manifold.hodgeStar g o 3 f)) :
    SpectralFlow.eigenspace (twistedSignature Φ g o) 0 =
      (LinearMap.ker (twistedExtDerivLinear Φ 0)).map
        (LinearMap.inr ℝ _ _ ∘ₗ Manifold.hodgeStar g o 3 ∘ₗ (valuedForms I M W 0).subtype) := by
  ext q
  constructor
  · intro hq
    obtain ⟨hq, h⟩ := SpectralFlow.mem_eigenspace.mp hq
    obtain ⟨v, rfl⟩ := hrange.ge hq
    have hv : T v = 0 := he (by rw [← hT v hq, h, zero_smul, map_zero])
    obtain ⟨ha, hb, ha'⟩ := extDeriv_eq_zero_of_apply_eq_zero h3 hrange hT hsymm horth hdd hv
    have h1 : Manifold.IsSmoothForm I (e v).1 := hq.1.1
    have h2 : Manifold.IsSmoothForm I (Manifold.hodgeStar g o 2 (e v).1) := hq.2.1
    have h0 : Manifold.IsSmoothForm I (Manifold.hodgeStar g o 0 (e v).2) := hq.2.2
    obtain ⟨f, hf, haf⟩ := hexact _ h1 ha
    have hm1 : ((e v).1, (0 : (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] W)) ∈
        twistedPairs g o W :=
      mk_mem_twistedPairs h1 Manifold.isSmoothForm_zero h2
        (by rw [map_zero]; exact Manifold.isSmoothForm_zero)
    have hmw : ((0 : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] W),
        Manifold.hodgeStar g o 3 f) ∈ twistedPairs g o W := by
      refine mk_mem_twistedPairs Manifold.isSmoothForm_zero (hstar f hf)
        (by rw [map_zero]; exact Manifold.isSmoothForm_zero) ?_
      rw [Manifold.hodgeStar_hodgeStar_function g o h3]
      exact hf
    obtain ⟨v₁, hv₁⟩ := hrange.ge hm1
    obtain ⟨w, hw⟩ := hrange.ge hmw
    have hT1 : T v₁ = 0 := he <| by
      rw [embed_apply_eq hrange hT, hv₁]
      simp [ha, ha', twistedExtDeriv_zero]
    have hTw : e (T w) = -e v₁ := by
      rw [embed_apply_eq hrange hT, hw, hv₁, Manifold.hodgeStar_hodgeStar_function g o h3, haf]
      simp [twistedExtDeriv_zero]
    have hv₁0 : v₁ = 0 := inner_self_eq_zero (𝕜 := ℝ).mp <| by
      have h' : ⟪v₁, T w⟫ = 0 := by rw [← hsymm, hT1, inner_zero_left]
      rwa [he (hTw.trans (map_neg e v₁).symm), inner_neg_right, neg_eq_zero] at h'
    rw [hv₁0, map_zero] at hv₁
    refine ⟨⟨Manifold.hodgeStar g o 0 (e v).2, h0⟩, hb, Prod.ext ?_ ?_⟩
    · exact (congrArg Prod.fst hv₁ :)
    · exact Manifold.hodgeStar_hodgeStar_volume g o h3 _
  · rintro ⟨⟨f, hf⟩, hdf, rfl⟩
    have hmem : ((0 : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] W),
        Manifold.hodgeStar g o 3 f) ∈ twistedPairs g o W := by
      refine mk_mem_twistedPairs Manifold.isSmoothForm_zero (hstar f hf)
        (by rw [map_zero]; exact Manifold.isSmoothForm_zero) ?_
      rw [Manifold.hodgeStar_hodgeStar_function g o h3]
      exact hf
    refine SpectralFlow.mem_eigenspace.mpr ⟨hmem, ?_⟩
    change twistedExtDeriv Φ f = 0 at hdf
    change twistedSignature Φ g o ⟨(0, Manifold.hodgeStar g o 3 f), hmem⟩ =
      (0 : ℝ) • ((0 : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] W), Manifold.hodgeStar g o 3 f)
    refine (twistedSignature_apply _).trans ?_
    simp [twistedExtDeriv_zero, Manifold.hodgeStar_hodgeStar_function g o h3, hdf]

/-- **The dimension of the kernel** is that of the parallel functions, whatever the metric. -/
theorem eigenCount_twistedSignature_zero (h3 : finrank ℝ E = 3) (he : Function.Injective e)
    (hrange : LinearMap.range e = twistedPairs g o W)
    (hT : ∀ v (h : e v ∈ twistedPairs g o W), twistedSignature Φ g o ⟨e v, h⟩ = e (T v))
    (hsymm : T.IsSymmetric)
    (horth : ∀ v w, (e v).2 = 0 → (e w).1 = 0 → ⟪v, w⟫ = 0)
    (hdd : ∀ f : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] W, Manifold.IsSmoothForm I f →
      Manifold.IsSmoothForm I (twistedExtDeriv Φ f) →
        twistedExtDeriv Φ (twistedExtDeriv Φ f) = 0)
    (hexact : ∀ a : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] W, Manifold.IsSmoothForm I a →
      twistedExtDeriv Φ a = 0 → ∃ f, Manifold.IsSmoothForm I f ∧ a = twistedExtDeriv Φ f)
    (hstar : ∀ f : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] W, Manifold.IsSmoothForm I f →
      Manifold.IsSmoothForm I (Manifold.hodgeStar g o 3 f)) :
    SpectralFlow.eigenCount (twistedSignature Φ g o) {0} =
      finrank ℝ (LinearMap.ker (twistedExtDerivLinear Φ 0)) := by
  rw [SpectralFlow.eigenCount, SpectralFlow.spectralSubspace, iSup_singleton,
    eigenspace_twistedSignature_zero h3 he hrange hT hsymm horth hdd hexact hstar]
  refine (Submodule.equivMapOfInjective _ ?_ _).finrank_eq.symm
  rw [LinearMap.coe_comp, LinearMap.coe_comp, Submodule.coe_subtype]
  refine LinearMap.inr_injective.comp
    (Function.Injective.comp (g := Manifold.hodgeStar g o 3) ?_ Subtype.val_injective)
  exact fun f f' h => by
    rw [← Manifold.hodgeStar_hodgeStar_function g o h3 f,
      ← Manifold.hodgeStar_hodgeStar_function g o h3 f']
    exact congrArg _ h

section Flat

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {A : Connection I M G} {j : W →L[ℝ] 𝔸} {P : 𝔸 →L[ℝ] W}

omit [FiniteDimensional ℝ E] in
/-- The derivative twisted by the bracket with `A`, read through `j`. -/
theorem covariantExtDeriv_compForm
    (hΦ : ∀ (x : M) (v : TangentSpace I x) (w : W),
      j (Φ x ![v] w) = A x ![v] * j w - j w * A x ![v])
    {k : ℕ} {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] W}
    (hη : Manifold.IsSmoothForm I η) :
    A.covariantExtDeriv (compForm (fun _ : M => j) k η) =
      compForm (fun _ : M => j) (k + 1) (twistedExtDeriv Φ η) := by
  rw [← twistedExtDeriv_commutator]
  refine twistedExtDeriv_compForm contMDiff_const (fun x v w => ?_) hη
  rw [hΦ, mfderiv_const]
  exact (add_zero _).trans (commutator_apply_apply _ _)

omit [FiniteDimensional ℝ E] in
/-- **The twisted derivative squares to zero** for the bracket with a flat connection. -/
theorem twistedExtDeriv_twice_of_isFlat (hA : A.IsFlat) (hPj : ∀ w, P (j w) = w)
    (hΦ : ∀ (x : M) (v : TangentSpace I x) (w : W),
      j (Φ x ![v] w) = A x ![v] * j w - j w * A x ![v])
    {k : ℕ} {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] W}
    (hη : Manifold.IsSmoothForm I η) (hdη : Manifold.IsSmoothForm I (twistedExtDeriv Φ η)) :
    twistedExtDeriv Φ (twistedExtDeriv Φ η) = 0 := by
  have h : A.covariantExtDeriv (A.covariantExtDeriv (compForm (fun _ : M => j) k η)) = 0 :=
    hA.extDeriv_add_wedgeOne_commutator_twice (Manifold.IsSmoothForm.clm_comp contMDiff_const hη)
  rw [covariantExtDeriv_compForm hΦ hη, covariantExtDeriv_compForm hΦ hdη] at h
  rw [← compForm_compForm (P := fun _ : M => P) (fun _ => hPj)
    (twistedExtDeriv Φ (twistedExtDeriv Φ η)), h, map_zero]

omit [FiniteDimensional ℝ E] in
/-- **Exactness** for the bracket with a connection without first cohomology. -/
theorem exists_eq_twistedExtDeriv_of_subsingleton (hH : Subsingleton (A.twistedCohomology 1))
    (hPj : ∀ w, P (j w) = w)
    (hj : LinearMap.range (j : W →ₗ[ℝ] 𝔸) = Submodule.span ℝ (lieAlgebra G))
    (hΦ : ∀ (x : M) (v : TangentSpace I x) (w : W),
      j (Φ x ![v] w) = A x ![v] * j w - j w * A x ![v])
    {a : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] W} (ha : Manifold.IsSmoothForm I a)
    (hda : twistedExtDeriv Φ a = 0) :
    ∃ f, Manifold.IsSmoothForm I f ∧ a = twistedExtDeriv Φ f := by
  have hmem : compForm (fun _ : M => j) 1 a ∈ lieAlgebraForms I M G 1 :=
    ⟨Manifold.IsSmoothForm.clm_comp contMDiff_const ha, fun x v => hj.le ⟨a x v, rfl⟩⟩
  have hker : (⟨_, hmem⟩ : lieAlgebraForms I M G 1) ∈
      LinearMap.ker (A.covariantExtDerivLinear 1) := by
    change A.covariantExtDeriv (compForm (fun _ : M => j) 1 a) = 0
    rw [covariantExtDeriv_compForm hΦ ha, hda, map_zero]
  obtain ⟨ζ, hζ⟩ := (Submodule.Quotient.mk_eq_zero _).mp
    (Subsingleton.elim (α := A.twistedCohomology 1) (Submodule.Quotient.mk ⟨⟨_, hmem⟩, hker⟩) 0)
  have hjζ : compForm (fun _ : M => j) 0 (compForm (fun _ : M => P) 0 ζ.1) = ζ.1 := by
    funext x
    ext v
    obtain ⟨w, hw⟩ := hj.symm.le (ζ.2.2 x v)
    change j (P (ζ.1 x v)) = ζ.1 x v
    rw [← hw]
    exact congrArg j (hPj w)
  refine ⟨compForm (fun _ : M => P) 0 ζ.1,
    Manifold.IsSmoothForm.clm_comp contMDiff_const ζ.2.1, ?_⟩
  have h : A.covariantExtDeriv ζ.1 = compForm (fun _ : M => j) 1 a := hζ
  have hs : Manifold.IsSmoothForm I (compForm (fun _ : M => P) 0 ζ.1) :=
    Manifold.IsSmoothForm.clm_comp contMDiff_const ζ.2.1
  rw [← hjζ, covariantExtDeriv_compForm hΦ hs] at h
  rw [← compForm_compForm (P := fun _ : M => P) (fun _ => hPj) a, ← h,
    compForm_compForm (P := fun _ : M => P) (fun _ => hPj)]

end Flat

end Gauge

end
