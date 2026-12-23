/-
The matrices of a curve bundle over a chart of curves.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Atlas
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The cocycle of a curve bundle

Over a chart of curves an element of the group gives, at every point, an isomorphism from the curve
there to the curve at the image.  In the frames of a curve bundle it has a matrix, continuous in
the point and multiplicative.

## Main definitions

* `GromovWitten.CurveBundle.transition`: the matrix of an isomorphism between curves of a chart.
* `GromovWitten.CurveBundle.cocycle`: the matrix of a group element at a point.

## Main results

* `GromovWitten.CurveBundle.cocycle_mul`, `GromovWitten.CurveBundle.continuousOn_cocycle`.
-/

open Set Filter Topology StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

variable {g n d : ℕ} {c : OrbifoldChart d (StableNodalCurve.Moduli g n)}

namespace CurveChart

variable (X : CurveChart c)

/-- The curve at a point of the chart. -/
abbrev curve (v : Fin d → ℂ) : StableNodalCurve g n :=
  X.discs.curveFamily X.normalises (X.param v)

/-- Curves at converging points converge. -/
theorem exists_isModelLimit {v : Fin d → ℂ} (hv : v ∈ c.source) {p : ℕ → Fin d → ℂ}
    (hp : Tendsto p atTop (𝓝 v)) :
    ∃ h, IsModelLimit X.discs X.normalises (X.param v) (fun k => X.param (p k)) h :=
  GromovWitten.exists_isModelLimit _ (X.norm_param_lt v hv)
    ((X.continuousOn_param.continuousAt (c.isOpen_source.mem_nhds hv)).tendsto.comp hp)

/-- Isomorphisms of one class between converging curves tend to that of the limits, along a
subsequence. -/
theorem exists_subseq {v v' : Fin d → ℂ} (hv : v ∈ c.source) (hv' : v' ∈ c.source)
    {p p' : ℕ → Fin d → ℂ} (hp : ∀ k, p k ∈ c.source) (hp' : ∀ k, p' k ∈ c.source)
    {h : ∀ k, (X.curve v).carrier → (X.curve (p k)).carrier}
    {h' : ∀ k, (X.curve v').carrier → (X.curve (p' k)).carrier}
    (H : IsModelLimit X.discs X.normalises (X.param v) (fun k => X.param (p k)) h)
    (H' : IsModelLimit X.discs X.normalises (X.param v') (fun k => X.param (p' k)) h')
    (e : ∀ k, RiemannSurface.Biholomorph (X.curve (p k)).carrier (X.curve (p' k)).carrier)
    (he : ∀ k, IsNodalIso _ _ (e k)) {γ : RiemannSurface.Biholomorph (X.curve v).carrier
      (X.curve v').carrier} (hγ : IsNodalIso _ _ γ)
    (hcls : ∀ k, X.cls (p k) (p' k) (e k) = X.cls v v' γ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendsToIsoBy (fun k => h (φ k)) (fun k => h' (φ k))
      (fun k => ⇑(e (φ k)).toEquiv) ⇑γ.toEquiv := by
  obtain ⟨φ, hφ, γ', hγ', hl⟩ := H.exists_subseq H' e he
  refine ⟨φ, hφ, ?_⟩
  obtain ⟨k, hk⟩ := (X.eventually_cls_eq v hv v' hv' _ _ (fun k => hp (φ k)) (fun k => hp' (φ k))
    _ _ (H.comp hφ) (H'.comp hφ) (fun k => e (φ k)) γ' (fun k => he _) hγ' hl).exists
  rwa [X.eq_of_cls_eq v hv v' hv' γ γ' hγ hγ' ((hcls _).symm.trans hk)]

end CurveChart

namespace CurveBundle

variable {ι : Type} [Fintype ι] {w : ι → ℕ} (V : CurveBundle g n w) (X : CurveChart c)

/-- The matrix of an isomorphism between two curves of a chart. -/
def transition {v v' : Fin d → ℂ}
    {e : RiemannSurface.Biholomorph (X.curve v).carrier (X.curve v').carrier}
    (he : IsNodalIso _ _ e) : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
  LinearMap.toContinuousLinearMap <| ((V.frame X.discs X.normalises (X.param v)).symm.trans
    ((V.map e he).trans (V.frame X.discs X.normalises (X.param v')))).toLinearMap

theorem transition_apply {v v' : Fin d → ℂ}
    {e : RiemannSurface.Biholomorph (X.curve v).carrier (X.curve v').carrier}
    (he : IsNodalIso _ _ e) (y : ι → ℂ) : V.transition X he y =
      V.frame X.discs X.normalises (X.param v')
        (V.map e he ((V.frame X.discs X.normalises (X.param v)).symm y)) :=
  rfl

open scoped Classical in
/-- The matrix of an element of the group at a point. -/
def cocycle (γ : c.G) (v : Fin d → ℂ) : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
  if hv : v ∈ c.source then V.transition X (X.exists_iso γ v hv).choose_spec.1 else 1

/-- The matrix of an isomorphism is that of its class. -/
theorem transition_eq_cocycle {v v' : Fin d → ℂ} (hv : v ∈ c.source) (hv' : v' ∈ c.source)
    {e : RiemannSurface.Biholomorph (X.curve v).carrier (X.curve v').carrier}
    (he : IsNodalIso _ _ e) : V.transition X he = V.cocycle X (X.cls v v' e) v := by
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = X.cls v v' e := ⟨_, rfl⟩
  obtain rfl : c.act γ v = v' := by rw [hγ]; exact X.act_cls v hv v' hv' e he
  rw [← hγ, cocycle, dif_pos hv]
  obtain ⟨h₁, h₂⟩ := (X.exists_iso γ v hv).choose_spec
  have := X.eq_of_cls_eq v hv _ hv' e _ he h₁ (hγ.symm.trans h₂.symm)
  subst this
  rfl

/-- **The matrices are multiplicative.** -/
theorem cocycle_mul (γ δ : c.G) {v : Fin d → ℂ} (hv : v ∈ c.source) :
    V.cocycle X (γ * δ) v = (V.cocycle X γ (c.act δ v)).comp (V.cocycle X δ v) := by
  have hδ := c.act_mem δ v hv
  have hγ := c.act_mem γ _ hδ
  obtain ⟨e, he, hce⟩ := X.exists_iso δ v hv
  obtain ⟨e', he', hce'⟩ := X.exists_iso γ _ hδ
  have h := V.transition_eq_cocycle X hv hγ (he.trans he')
  rw [X.cls_trans v hv _ hδ _ hγ e e' he he', hce, hce'] at h
  have h₁ := V.transition_eq_cocycle X hv hδ he
  have h₂ := V.transition_eq_cocycle X hδ hγ he'
  rw [hce] at h₁
  rw [hce'] at h₂
  rw [← h, ← h₁, ← h₂]
  ext1 y
  simp only [ContinuousLinearMap.comp_apply, transition_apply, LinearEquiv.symm_apply_apply]
  exact congrArg _ (V.map_trans e e' he he' _)

/-- The matrix of the unit is one. -/
@[simp]
theorem cocycle_one {v : Fin d → ℂ} (hv : v ∈ c.source) : V.cocycle X 1 v = 1 := by
  have h := V.transition_eq_cocycle X hv hv (isNodalIso_refl (X.curve v))
  have h₁ := X.cls_trans v hv v hv v hv _ _ (isNodalIso_refl _) (isNodalIso_refl _)
  rw [show biholTrans (biholRefl (X.curve v).carrier) (biholRefl (X.curve v).carrier) =
    biholRefl _ from biholomorph_toEquiv_injective rfl, left_eq_mul] at h₁
  rw [← h₁, ← h]
  ext1 y
  rw [transition_apply, map_refl, LinearEquiv.apply_symm_apply, one_apply_eq_self]

/-- The matrices commute with the action of the scalars. -/
theorem cocycle_dilate (γ : c.G) (v : Fin d → ℂ) (t : ℂ) (y : ι → ℂ) (i : ι) :
    V.cocycle X γ v (fun i => t ^ w i * y i) i = t ^ w i * V.cocycle X γ v y i := by
  rw [cocycle]
  split_ifs with hv
  · have h : ∀ v' : Fin d → ℂ, (V.frame X.discs X.normalises (X.param v')).symm
        (fun i => t ^ w i * y i) =
          V.dilate _ t ((V.frame X.discs X.normalises (X.param v')).symm y) := fun v' => by
      rw [LinearEquiv.symm_apply_eq]
      ext1 i
      rw [V.frame_dilate, LinearEquiv.apply_symm_apply]
    rw [transition_apply, transition_apply, h, V.map_dilate, V.frame_dilate]
  · rfl

/-- **The matrices are continuous** where the frames are. -/
theorem continuousOn_cocycle (γ : c.G) : ContinuousOn (V.cocycle X γ)
    {v ∈ c.source | X.param v ∈ V.domain X.discs X.normalises ∧
      X.param (c.act γ v) ∈ V.domain X.discs X.normalises} := by
  refine continuousOn_clm_apply.2 fun y v hv => tendsto_of_seq_tendsto fun x hx =>
    tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨hxv, hxS⟩ := tendsto_nhdsWithin_iff.1 (hx.comp hns)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hxS
  have hp : Tendsto (fun k => x (ns (k + k₀))) atTop (𝓝 v) :=
    hxv.comp (tendsto_add_atTop_nat k₀)
  have hpS := fun k => hk₀ (k + k₀) (Nat.le_add_left _ _)
  have hpc := fun k => (hpS k).1
  obtain ⟨h, H⟩ := X.exists_isModelLimit hv.1 hp
  obtain ⟨h', H'⟩ := X.exists_isModelLimit (c.act_mem γ v hv.1)
    (((c.act γ).continuous.tendsto v).comp hp)
  choose e he hce using fun k => X.exists_iso γ _ (hpc k)
  obtain ⟨e₀, he₀, hce₀⟩ := X.exists_iso γ v hv.1
  obtain ⟨φ, hφ, hl⟩ := X.exists_subseq hv.1 (c.act_mem γ v hv.1) hpc
    (fun k => c.act_mem γ _ (hpc k)) H H' e he he₀ fun k => (hce k).trans hce₀.symm
  refine ⟨fun k => φ k + k₀, ?_⟩
  have key := V.tendsto_frame _ _ _ _ _ hv.2.1 _ hv.2.2 _ _ _ _ (H.comp hφ) (H'.comp hφ)
    (fun k => e (φ k)) (fun k => he _) e₀ he₀ hl y
  have h₀ := V.transition_eq_cocycle X hv.1 (c.act_mem γ v hv.1) he₀
  rw [hce₀] at h₀
  change Tendsto (fun k => V.cocycle X γ (x (ns (φ k + k₀))) y) atTop (𝓝 (V.cocycle X γ v y))
  rw [← h₀]
  refine key.congr fun k => ?_
  have hk := V.transition_eq_cocycle X (hpc (φ k)) (c.act_mem γ _ (hpc (φ k))) (he (φ k))
  rw [hce] at hk
  exact DFunLike.congr_fun hk y

end CurveBundle

end GromovWitten
