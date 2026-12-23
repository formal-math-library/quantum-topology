/-
Vertical isotopies of dotted surfaces.
-/
import Canon.Lemmas.BarNatan.Reparam
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedFamilyFibre
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Placement

/-!
# Vertical isotopies

A diffeomorphism of the line that is the identity near and below `0` and near and above `1` moves
the levels of a dotted surface; the new surface has the same class.

## Main results

* `FurtherNotions.AnnularCobordism.exists_isSupportedFamily_line`: such a diffeomorphism is the stage
  at time `1` of a supported family.
* `FurtherNotions.AnnularCobordism.cls_eq_of_vertical`: the classes agree.
-/

open Set TopologicalSpace Function Manifold
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

variable {M : Opens ℂ} {C D : Curve M} {k : Type*} [CommRing k]

/-- A diffeomorphism of the line that is the identity outside an interval is the stage at time `1`
of a supported family. -/
theorem exists_isSupportedFamily_line {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hpos : ∀ t, 0 < deriv θ t) {δ : ℝ} (hδ : 0 < δ) (hid : ∀ t, t < δ ∨ 1 - δ < t → θ t = t) :
    ∃ Θ : ℝ → ℝ → ℝ, IsSupportedFamily (Ioo 0 1) Θ ∧ Θ 1 = θ := by
  let σ := Real.smoothTransition
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  let g : ℝ × ℝ → ℝ := fun p => p.2 + σ p.1 * (θ p.2 - p.2)
  have hg : ContDiff ℝ ∞ g := contDiff_snd.add
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hθ.comp contDiff_snd).sub contDiff_snd))
  have hd : ∀ s t, 0 < deriv (fun t => g (s, t)) t := fun s t =>
    BarNatan.Reparam.deriv_lerp_pos hθ hpos (hσ s) t
  have hgid : ∀ s t, t < δ ∨ 1 - δ < t → g (s, t) = t := fun s t ht => by
    simp only [g, hid t ht, sub_self, mul_zero, add_zero]
  let F : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, g p)
  have hF : ContDiff ℝ ∞ F := contDiff_fst.prodMk hg
  have hFb : Bijective F := by
    constructor
    · rintro ⟨s, t⟩ ⟨s', t'⟩ h
      simp only [F, Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      exact Prod.ext rfl ((strictMono_of_deriv_pos (hd s)).injective h)
    · rintro ⟨s, u⟩
      obtain ⟨ψ, -, -, h⟩ := BarNatan.Reparam.exists_inverse (φ := fun t => g (s, t))
        (hg.comp (contDiff_const.prodMk contDiff_id)) (hd s) (hgid s) hδ
      exact ⟨(s, ψ u), Prod.ext rfl (h u)⟩
  have hFd : ∀ p, Bijective (fderiv ℝ F p) := by
    rintro ⟨s, t⟩
    have e : fderiv ℝ F (s, t) =
        (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ g (s, t)) :=
      (hasFDerivAt_fst.prodMk (hg.differentiable (by simp) (s, t)).hasFDerivAt).fderiv
    have e2 : ∀ v, fderiv ℝ g (s, t) (0, v) = v * deriv (fun t => g (s, t)) t := fun v => by
      have h1 : HasFDerivAt (fun t : ℝ => (s, t)) (ContinuousLinearMap.inr ℝ ℝ ℝ) t :=
        (hasFDerivAt_const s t).prodMk (hasFDerivAt_id t)
      have h2 := ((hg.differentiable (by simp) (s, t)).hasFDerivAt.comp t h1).hasDerivAt.deriv
      have h3 : fderiv ℝ g (s, t) (0, v) = v • fderiv ℝ g (s, t) (0, 1) := by
        rw [← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
      rw [h3, smul_eq_mul]
      congr 1
      exact h2.symm
    have hinj : Injective (fderiv ℝ F (s, t)) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨u, v⟩ h
      rw [e] at h
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', Prod.mk_eq_zero] at h
      obtain ⟨rfl, h⟩ := h
      rw [e2, mul_eq_zero] at h
      exact Prod.ext rfl (h.resolve_right (hd s t).ne')
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ F (s, t)).toLinearMap)).1 hinj⟩
  obtain ⟨-, hG⟩ := contDiffOn_invFunOn_of_bijective_fderiv isOpen_univ hF.contDiffOn hFb.1.injOn
    fun p _ => hFd p
  rw [image_univ, hFb.2.range_eq, contDiffOn_univ] at hG
  have hGF : ∀ p, invFunOn F univ (F p) = p := fun p =>
    hFb.1 (invFunOn_eq ⟨p, mem_univ _, rfl⟩)
  have hFG : ∀ p, F (invFunOn F univ p) = p := fun p => by
    obtain ⟨q, rfl⟩ := hFb.2 p
    rw [hGF]
  refine ⟨fun s t => g (s, t), ⟨hg, fun t => ?_, ⟨fun s t => (invFunOn F univ (s, t)).2,
    contDiff_snd.comp hG, fun s t => ⟨?_, ?_⟩⟩, Icc δ (1 - δ), isCompact_Icc,
    fun t ht => ⟨hδ.trans_le ht.1, ht.2.trans_lt (by linarith)⟩, fun s t ht => hgid s t ?_⟩,
    funext fun t => ?_⟩
  · simp only [g, σ, Real.smoothTransition.zero, zero_mul, add_zero]
  · exact congrArg Prod.snd (hGF (s, t))
  · have h1 : (invFunOn F univ (s, t)).1 = s := congrArg Prod.fst (hFG (s, t))
    have h2 : g (invFunOn F univ (s, t)) = t := congrArg Prod.snd (hFG (s, t))
    have h3 : (s, (invFunOn F univ (s, t)).2) = invFunOn F univ (s, t) := Prod.ext h1.symm rfl
    show g (s, (invFunOn F univ (s, t)).2) = t
    rw [h3, h2]
  · rw [mem_Icc, not_and_or, not_le, not_le] at ht
    exact ht
  · simp only [g, σ, Real.smoothTransition.one, one_mul, add_sub_cancel]

/-- **Vertical isotopies.**  Two surfaces which differ by a diffeomorphism of the levels have the
same class. -/
theorem cls_eq_of_vertical {W W' : DottedSurface C D} {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hpos : ∀ t, 0 < deriv θ t) {δ : ℝ} (hδ : 0 < δ) (hid : ∀ t, t < δ ∨ 1 - δ < t → θ t = t)
    (hW : ∀ z t, (z, θ t) ∈ W'.carrier ↔ (z, t) ∈ W.carrier)
    (hP : ∀ z t, (z, θ t) ∈ W'.dots ↔ (z, t) ∈ W.dots) : cls k W = cls k W' := by
  obtain ⟨Θ, hΘ, hΘ1⟩ := exists_isSupportedFamily_line hθ hpos hδ hid
  obtain ⟨K, hK, hKM, hWK⟩ := W.exists_isCompact
  obtain ⟨ρ, hρ, -, hρ1, L, hL, hLM, hρ0⟩ := exists_contDiff_eq_one_near hK M.isOpen hKM
  have hΞ := hΘ.fibre_snd hρ hL hLM hρ0
  have hθs : Surjective θ := hΘ1 ▸ (hΘ.bijective 1).2
  have hin : ∀ {z : ℂ} {t : ℝ}, z ∈ K → (z, Θ (1 * ρ z) t) = (z, θ t) := fun {z t} hz => by
    rw [hρ1.self_of_nhdsSet z hz, one_mul, hΘ1]
  have him : ∀ {A A' : Set (ℂ × ℝ)}, A ⊆ K ×ˢ univ → (∀ z t, (z, θ t) ∈ A' ↔ (z, t) ∈ A) →
      (fun p : ℂ × ℝ => (p.1, Θ (1 * ρ p.1) p.2)) '' A = A' := by
    intro A A' hA h
    ext ⟨z, u⟩
    obtain ⟨t, rfl⟩ := hθs u
    rw [h]
    constructor
    · rintro ⟨⟨w, s⟩, hp, hpe⟩
      obtain ⟨rfl, he⟩ := Prod.mk.inj (hpe.symm.trans (hin (hA hp).1))
      rw [← h, he]
      exact (h _ s).2 hp
    · intro hz
      exact ⟨(z, t), hz, hin (hA hz).1⟩
  have := linearCombination_cls_eq_zero (k := k) (.isotopy W W' _ hΞ (him hWK hW)
    (him (fun p hp => hWK (W.dots_subset hp).1) hP))
  rwa [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
    one_smul, sub_eq_zero] at this

end FurtherNotions.AnnularCobordism
