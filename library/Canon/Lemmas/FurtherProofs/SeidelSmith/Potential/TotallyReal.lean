/-
Submanifolds that are exact for a potential are totally real.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.MovedPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.Flattening

/-!
# Submanifolds that are exact for a potential are totally real

The two-form of a potential vanishes on the tangent spaces of a submanifold on which the one-form of
the potential is a differential.  If the potential is strictly plurisubharmonic, then these spaces
contain no complex line, and the volume forms do not vanish on their bases.

## Main results

* `SeidelSmith.fderiv_fderiv_symm_of_exact`
* `FurtherTheory.SymplecticKhovanov.IsVolumeFamily.ne_zero_of_symm`
-/

open EmbeddedKahler Function HigherBord Set Topology SeidelSmith.Transport
open FurtherTheory.SymplecticKhovanov
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith

/-- If the pullback of a one-form is the differential of a function, then the derivative of the form
is symmetric on the image. -/
theorem fderiv_symm_of_exact {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : V → E} {α : E → E →L[ℝ] ℝ} {k : V → ℝ} {u : V}
    (hp : ContDiffAt ℝ 2 p u) (hα : DifferentiableAt ℝ α (p u)) (hk : ContDiffAt ℝ 2 k u)
    (h : ∀ᶠ x in 𝓝 u, ∀ e, α (p x) (fderiv ℝ p x e) = fderiv ℝ k x e) (a b : V) :
    fderiv ℝ α (p u) (fderiv ℝ p u a) (fderiv ℝ p u b) =
      fderiv ℝ α (p u) (fderiv ℝ p u b) (fderiv ℝ p u a) := by
  have hp1 := hp.differentiableAt (by simp)
  have hp2 : DifferentiableAt ℝ (fderiv ℝ p) u :=
    (hp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hk2 : DifferentiableAt ℝ (fderiv ℝ k) u :=
    (hk.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h1 : ∀ a b, fderiv ℝ α (p u) (fderiv ℝ p u a) (fderiv ℝ p u b) +
      α (p u) (fderiv ℝ (fderiv ℝ p) u a b) = fderiv ℝ (fderiv ℝ k) u a b := fun a b => by
    have h2 : HasFDerivAt (fun x => α (p x) (fderiv ℝ p x b)) _ u :=
      (hα.hasFDerivAt.comp u hp1.hasFDerivAt).clm_apply
        (hp2.hasFDerivAt.clm_apply (hasFDerivAt_const b u))
    have h3 : HasFDerivAt (fun x => fderiv ℝ k x b) _ u :=
      hk2.hasFDerivAt.clm_apply (hasFDerivAt_const b u)
    have h4 := congrArg (fun L => L a)
      (h2.unique (h3.congr_of_eventuallyEq (h.mono fun x hx => hx b)))
    simpa [add_comm] using h4
  have h2 := h1 a b
  have h3 := h1 b a
  have h4 : fderiv ℝ (fderiv ℝ p) u a b = fderiv ℝ (fderiv ℝ p) u b a :=
    hp.isSymmSndFDerivAt (by simp) a b
  have h5 : fderiv ℝ (fderiv ℝ k) u a b = fderiv ℝ (fderiv ℝ k) u b a :=
    hk.isSymmSndFDerivAt (by simp) a b
  rw [h4] at h2
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d : ℕ}
  {L : Set E} {f : E → E} {k Φ : E → ℝ}

/-- The same for maps of a submanifold. -/
theorem fderiv_symm_of_isSubmanifold (hL : IsSubmanifold d L) (hf : ContDiff ℝ ∞ f)
    {α : E → E →L[ℝ] ℝ} (hα : Differentiable ℝ α) (hk : ContDiff ℝ ∞ k)
    (he : ∀ y ∈ L, ∀ v ∈ tangent L y, α (f y) (fderiv ℝ f y v) = fderiv ℝ k y v) {y : E}
    (hy : y ∈ L) {v w : E} (hv : v ∈ tangent L y) (hw : w ∈ tangent L y) :
    fderiv ℝ α (f y) (fderiv ℝ f y v) (fderiv ℝ f y w) =
      fderiv ℝ α (f y) (fderiv ℝ f y w) (fderiv ℝ f y v) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨C⟩ := hL.exists_graphChart hy
  have ht : ∀ u ∈ Metric.ball 0 C.radius, tangent L (C.param u) =
      LinearMap.range (fderiv ℝ C.param u : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] E) := fun u hu => by
    obtain ⟨c, F, -, hF⟩ := hL _ (C.param_mem hu).1
    rw [tangent_eq_ker (C.param_mem hu).1 hF, ← tangentSpace_eq_ker hF (C.param_mem hu).1,
      C.tangentSpace_eq_range hu]
  have hd : ∀ u e, fderiv ℝ (f ∘ C.param) u e = fderiv ℝ f (C.param u) (fderiv ℝ C.param u e) :=
    fun u e => by
      rw [fderiv_comp u (hf.differentiable (by simp) _)
        (C.contDiff_param.differentiable (by simp) _)]
      rfl
  have h0 := C.param_zero
  have hy0 := ht 0 (Metric.mem_ball_self C.radius_pos)
  rw [h0] at hy0
  obtain ⟨a, rfl⟩ := hy0 ▸ hv
  obtain ⟨b, rfl⟩ := hy0 ▸ hw
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have h1 := fderiv_symm_of_exact (p := f ∘ C.param) (α := α) (k := k ∘ C.param)
    ((hf.comp C.contDiff_param).of_le h2).contDiffAt (hα _)
    ((hk.comp C.contDiff_param).of_le h2).contDiffAt (u := 0) (by
      filter_upwards [Metric.ball_mem_nhds 0 C.radius_pos] with u hu e
      rw [hd, fderiv_comp u (hk.differentiable (by simp) _)
        (C.contDiff_param.differentiable (by simp) _)]
      exact he _ (C.param_mem hu).1 (fderiv ℝ C.param u e) (ht u hu ▸ ⟨e, rfl⟩)) a b
  rwa [hd, hd, comp_apply, h0] at h1

/-- **The two-form of a potential vanishes** on the image of a submanifold, if the pullback of its
one-form is the differential of a function. -/
theorem fderiv_fderiv_symm_of_exact (hL : IsSubmanifold d L) (hf : ContDiff ℝ ∞ f)
    (hΦ : ContDiff ℝ ∞ Φ) (hk : ContDiff ℝ ∞ k)
    (he : ∀ y ∈ L, ∀ v ∈ tangent L y, potentialForm Φ (f y) (fderiv ℝ f y v) = fderiv ℝ k y v)
    {y : E} (hy : y ∈ L) {v w : E} (hv : v ∈ tangent L y) (hw : w ∈ tangent L y) :
    fderiv ℝ (fderiv ℝ Φ) (f y) (fderiv ℝ f y v) (Complex.I • fderiv ℝ f y w) =
      fderiv ℝ (fderiv ℝ Φ) (f y) (fderiv ℝ f y w) (Complex.I • fderiv ℝ f y v) := by
  let J : E →L[ℝ] E := (Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  let A : (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ := -(ContinuousLinearMap.compL ℝ E E ℝ).flip J
  have hd : Differentiable ℝ (fderiv ℝ Φ) :=
    (hΦ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have h1 := fderiv_symm_of_isSubmanifold hL hf (α := fun y => A (fderiv ℝ Φ y))
    (A.differentiable.comp hd) hk he hy hv hw
  have h2 : ∀ y a b, fderiv ℝ (fun y => A (fderiv ℝ Φ y)) y a b =
      -fderiv ℝ (fderiv ℝ Φ) y a (Complex.I • b) := fun y a b => by
    have h3 : fderiv ℝ (fun y => A (fderiv ℝ Φ y)) y = _ :=
      (A.hasFDerivAt.comp y (hd y).hasFDerivAt).fderiv
    rw [h3]
    rfl
  rw [h2, h2] at h1
  exact neg_injective h1

/-- Bases of totally real planes are linearly independent over the complex numbers. -/
theorem linearIndependent_of_totallyReal {V ι : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι]
    {v : ι → V} (hv : LinearIndependent ℝ v) (h : ∀ x ∈ Submodule.span ℝ (range v),
      Complex.I • x ∈ Submodule.span ℝ (range v) → x = 0) : LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro c hc
  have hm : ∀ a : ι → ℝ, ∑ i, a i • v i ∈ Submodule.span ℝ (range v) := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  have h1 : ∑ i, (c i).re • v i + Complex.I • ∑ i, (c i).im • v i = 0 := by
    rw [← hc, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, mul_comm, Complex.re_add_im]
  have h2 : ∑ i, (c i).im • v i = 0 := h _ (hm _) (by
    rw [eq_neg_of_add_eq_zero_right h1]
    exact neg_mem (hm _))
  rw [h2, smul_zero, add_zero] at h1
  exact fun i => Complex.ext (hv _ h1 i) (hv _ h2 i)

end SeidelSmith

namespace FurtherTheory.SymplecticKhovanov.IsVolumeFamily

open SeidelSmith

variable {B E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {G : B × E → W} {O : Set B} {d : ℕ}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} (hη : IsVolumeFamily G O η) {β : B} (hβ : β ∈ O) {y : E}
  (hy : y ∈ level G β) {v : Fin d → E} (hv0 : ∀ i, slope G (β, y) (v i) = 0)
include hη hβ hy hv0

/-- The volume forms do not vanish on complex bases of tangent planes. -/
theorem ne_zero_of_linearIndependent (hv : LinearIndependent ℂ v) : η y v ≠ 0 := by
  let V := Submodule.span ℂ (range v)
  have hd : Module.finrank ℂ V = d := by
    rw [finrank_span_eq_card hv, Fintype.card_fin]
  let e : OrthonormalBasis (Fin d) ℂ V := (stdOrthonormalBasis ℂ V).reindex (finCongr hd)
  have hV : V ≤ LinearMap.ker (slope G (β, y)).toLinearMap :=
    Submodule.span_le.2 (range_subset_iff.2 hv0)
  have he : LinearIndependent ℂ fun i => (e i : E) :=
    (e.orthonormal.comp_linearIsometry V.subtypeₗᵢ).linearIndependent
  have h1 := hη.ne_zero β hβ y hy (fun i => (e i : E)) (he.restrict_scalars' ℝ)
    (fun i => hV (e i).2) fun i j => by
      have h2 : ⟪(e i : E), (e j : E)⟫_ℂ = _ := orthonormal_iff_ite.1 e.orthonormal i j
      rw [symplecticForm, h2]
      split_ifs <;> simp
  have h2 : (η y).compLinearMap V.subtype e.toBasis ≠ 0 := by
    rw [e.coe_toBasis]
    exact h1
  have h3 := (AlternatingMap.map_basis_ne_zero_iff (Module.Basis.span hv) _).2
    ((AlternatingMap.map_basis_ne_zero_iff e.toBasis _).1 h2)
  have h4 : (η y).compLinearMap V.subtype (Module.Basis.span hv) = η y v := congrArg (η y)
    (funext fun i => congrArg Subtype.val (Module.Basis.span_apply hv i))
  rwa [h4] at h3

/-- **The volume forms do not vanish** on the bases of planes that are isotropic for the two-form of
a strictly plurisubharmonic potential. -/
theorem ne_zero_of_symm {Φ : E → ℝ} (hΦ : ∀ v, slope G (β, y) v = 0 → v ≠ 0 → 0 < levi Φ y v)
    (hv : LinearIndependent ℝ v) (hs : ∀ i j, fderiv ℝ (fderiv ℝ Φ) y (v i) (Complex.I • v j) =
      fderiv ℝ (fderiv ℝ Φ) y (v j) (Complex.I • v i)) : η y v ≠ 0 := by
  refine hη.ne_zero_of_linearIndependent hβ hy hv0
    (linearIndependent_of_totallyReal hv fun x hx hx' => ?_)
  have h1 : ∀ a ∈ Submodule.span ℝ (range v), ∀ b ∈ Submodule.span ℝ (range v),
      fderiv ℝ (fderiv ℝ Φ) y a (Complex.I • b) = fderiv ℝ (fderiv ℝ Φ) y b (Complex.I • a) := by
    intro a ha b hb
    induction ha, hb using Submodule.span_induction₂ with
    | mem_mem a b ha hb =>
      obtain ⟨i, rfl⟩ := ha
      obtain ⟨j, rfl⟩ := hb
      exact hs i j
    | zero_left => simp
    | zero_right => simp
    | add_left a a' b _ _ _ h h' => simp [h, h']
    | add_right a b b' _ _ _ h h' => simp [h, h']
    | smul_left r a b _ _ h => simp [smul_comm Complex.I r, h]
    | smul_right r a b _ _ h => simp [smul_comm Complex.I r, h]
  have hT : Submodule.span ℝ (range v) ≤
      (LinearMap.ker (slope G (β, y)).toLinearMap).restrictScalars ℝ :=
    Submodule.span_le.2 (range_subset_iff.2 hv0)
  by_contra h0
  have h2 := hΦ x (hT hx) h0
  have h3 := h1 x hx _ hx'
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at h3
  rw [levi, ← h3, add_neg_cancel] at h2
  exact lt_irrefl _ h2

end FurtherTheory.SymplecticKhovanov.IsVolumeFamily
