/-
Moves on the boundary of the model extended to four-space.
-/
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Equivariant
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.PushForward
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Moves on the boundary of the model extended to four-space

An isotopy of the boundary of `Trisection.model k`, run for a time which decreases to nought across
the collar, is an isotopy of four-space with compact support which keeps the model. So a
parametrisation of a piece can absorb any move of its boundary.

## Main results

* `HandleCalculus.PieceSplitting.exists_isIsotopicToIdIn_of_isotopy`.
* `HandleCalculus.PieceSplitting.exists_isIsotopicToIdIn_of_isFlowMovable`.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.PieceSplitting

open Canon

variable {k : ℕ}

/-- The end of an isotopy of the boundary is the end on it of an isotopy of four-space keeping
the model. -/
theorem exists_isIsotopicToIdIn_of_isotopy
    {F : ℝ → ((boundary k).carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (boundary k).carrier)}
    (hF : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × (boundary k).carrier => F p.1 p.2)
    (hF' : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun p : ℝ × (boundary k).carrier => (F p.1).symm p.2)
    (hF0 : ∀ x, F 0 x = x) :
    ∃ h : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
      IsIsotopicToIdIn (𝓡 4) univ h ∧ h '' Trisection.model k = Trisection.model k ∧
        ∀ y, h (incl y) = incl (F 1 y) := by
  obtain ⟨c, hc, hinj, hc0, hcm⟩ := exists_collar k
  let ρ : ℝ → ℝ := fun r => Real.smoothTransition (2 - r ^ 2)
  have hρ : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hρ0 : ρ 0 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hρout : ∀ r ∉ Icc (-2 : ℝ) 2, ρ r = 0 := fun r hr =>
    Real.smoothTransition.zero_of_nonpos (by
      rw [mem_Icc, not_and_or, not_le, not_le] at hr
      rcases hr with hr | hr <;> nlinarith)
  let θ : ℝ → (boundary k).carrier × ℝ → (boundary k).carrier × ℝ :=
    fun t z => (F (t * ρ z.2) z.1, z.2)
  let θ' : ℝ → (boundary k).carrier × ℝ → (boundary k).carrier × ℝ :=
    fun t z => ((F (t * ρ z.2)).symm z.1, z.2)
  let C : Set ((boundary k).carrier × ℝ) := univ ×ˢ Icc (-2) 2
  have hC : IsCompact (c '' C) := (isCompact_univ.prod isCompact_Icc).image hc.contMDiff.continuous
  have hcθ : ∀ t a b, c a = c b → c (θ t a) = c (θ t b) := fun t a b h => by rw [hinj h]
  have hcθ' : ∀ t a b, c a = c b → c (θ' t a) = c (θ' t b) := fun t a b h => by rw [hinj h]
  have hθC : ∀ t, ∀ z ∉ C, θ t z = z := fun t z hz => by
    have hz' : z.2 ∉ Icc (-2 : ℝ) 2 := fun h => hz ⟨mem_univ _, h⟩
    simp only [θ, hρout _ hz', mul_zero, hF0, Prod.mk.eta]
  have hθ'C : ∀ t, ∀ z ∉ C, θ' t z = z := fun t z hz => by
    have hz' : z.2 ∉ Icc (-2 : ℝ) 2 := fun h => hz ⟨mem_univ _, h⟩
    simp only [θ', hρout _ hz', mul_zero]
    rw [show (F 0).symm z.1 = z.1 from (F 0).injective
      (((F 0).apply_symm_apply z.1).trans (hF0 z.1).symm)]
  have hθinv : ∀ t z, θ' t (θ t z) = z ∧ θ t (θ' t z) = z := fun t z => by
    simp [θ, θ']
  have hθs : ∀ {G : ℝ × (boundary k).carrier → (boundary k).carrier},
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ G →
      ContMDiff (𝓘(ℝ).prod ((𝓡 3).prod 𝓘(ℝ))) ((𝓡 3).prod 𝓘(ℝ)) ∞
        fun p : ℝ × (boundary k).carrier × ℝ => (G (p.1 * ρ p.2.2, p.2.1), p.2.2) := fun hG =>
    (hG.comp ((contMDiff_fst.mul (hρ.contMDiff.comp
      (contMDiff_snd.comp contMDiff_snd))).prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  have happ : ∀ t z, extendById c (θ t) (c z) = c (θ t z) :=
    fun t z => extendById_apply_of_compatible (φ := θ) hcθ t z
  have happ' : ∀ t z, extendById c (θ' t) (c z) = c (θ' t z) :=
    fun t z => extendById_apply_of_compatible (φ := θ') hcθ' t z
  have hout : ∀ t, ∀ x ∉ c '' C, extendById c (θ t) x = x :=
    fun t x hx => extendById_of_notMem_image (φ := θ) hcθ hθC hx t
  have hsm : ∀ {G : ℝ → (boundary k).carrier × ℝ → (boundary k).carrier × ℝ},
      ContMDiff (𝓘(ℝ).prod ((𝓡 3).prod 𝓘(ℝ))) ((𝓡 3).prod 𝓘(ℝ)) ∞
        (fun p : ℝ × (boundary k).carrier × ℝ => G p.1 p.2) →
      (∀ t z, extendById c (G t) (c z) = c (G t z)) →
      (∀ t, ∀ x ∉ c '' C, extendById c (G t) x = x) →
      ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞
        fun p : ℝ × EuclideanSpace ℝ (Fin 4) => extendById c (G p.1) p.2 := by
    rintro G hG happG houtG ⟨t, x⟩
    by_cases hx : x ∈ range c
    · obtain ⟨z, rfl⟩ := hx
      have hs := (contMDiffAt_fst (I := 𝓘(ℝ)) (J := 𝓡 4) (n := ∞) (p := (t, c z))).prodMk
        ((hc z).localInverse_contMDiffAt.comp (t, c z) contMDiffAt_snd)
      refine ((hc.contMDiff.contMDiffAt.comp _ (hG.contMDiffAt.comp _ hs)).congr_of_eventuallyEq ?_)
      filter_upwards [(continuous_snd.tendsto (t, c z)).eventually
        ((hc z).localInverse.open_source.mem_nhds (hc z).localInverse_mem_source)] with p hp
      simp only [comp_apply]
      conv_lhs => rw [← (hc z).localInverse_right_inv hp]
      exact happG _ _
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.tendsto (t, x)).eventually
        (hC.isClosed.isOpen_compl.mem_nhds (x := x) fun h => hx (image_subset_range c C h))]
        with p hp
      exact houtG _ _ hp
  have hinv : ∀ t x, extendById c (θ' t) (extendById c (θ t) x) = x ∧
      extendById c (θ t) (extendById c (θ' t) x) = x := fun t x => by
    by_cases hx : x ∈ range c
    · obtain ⟨z, rfl⟩ := hx
      rw [happ, happ', happ', happ, (hθinv t z).1, (hθinv t z).2]
      exact ⟨rfl, rfl⟩
    · simp [extendById_of_notMem_range hx]
  have hs₁ := hsm (G := θ) (hθs hF) happ hout
  have hs₂ := hsm (G := θ') (hθs hF') happ'
    fun t x hx => extendById_of_notMem_image (φ := θ') hcθ' hθ'C hx t
  let Φ : ℝ → (EuclideanSpace ℝ (Fin 4) ≃ₘ⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4)) := fun t =>
    { toFun := extendById c (θ t)
      invFun := extendById c (θ' t)
      left_inv := fun x => (hinv t x).1
      right_inv := fun x => (hinv t x).2
      contMDiff_toFun := hs₁.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hs₂.comp (contMDiff_const.prodMk contMDiff_id) }
  have h0 : ∀ x, Φ 0 x = x := fun x => by
    show extendById c (θ 0) x = x
    by_cases hx : x ∈ range c
    · obtain ⟨z, rfl⟩ := hx
      rw [happ]
      simp only [θ, zero_mul, hF0, Prod.mk.eta]
    · exact extendById_of_notMem_range hx 0
  have hkeep : ∀ t x, extendById c (θ t) x ∈ Trisection.model k ↔ x ∈ Trisection.model k :=
    fun t x => by
      by_cases hx : x ∈ range c
      · obtain ⟨z, rfl⟩ := hx
        rw [happ, hcm, show z = (z.1, z.2) from rfl, hcm]
      · rw [extendById_of_notMem_range hx]
  refine ⟨Φ 1, ⟨Φ, hs₁, hs₂, h0, rfl, c '' C, hC,
    subset_univ _, hout⟩, ?_, fun y => ?_⟩
  · ext x
    refine ⟨fun ⟨x', hx', e⟩ => e ▸ (hkeep 1 x').2 hx', fun hx => ⟨(Φ 1).symm x, ?_,
      (Φ 1).apply_symm_apply x⟩⟩
    exact (hkeep 1 _).1 (((Φ 1).apply_symm_apply x).symm ▸ hx :)
  · show extendById c (θ 1) (incl y) = _
    rw [← hc0, happ]
    simp only [θ, hρ0, mul_one, hc0]

/-- A flow of the boundary is the end on it of an isotopy of four-space keeping the model. -/
theorem exists_isIsotopicToIdIn_of_isFlowOf {φ : ℝ → (boundary k).carrier → (boundary k).carrier}
    {Y : (boundary k).carrier → EuclideanSpace ℝ (Fin 3)} (hφ : IsFlowOf φ Y) :
    ∃ h : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
      IsIsotopicToIdIn (𝓡 4) univ h ∧ h '' Trisection.model k = Trisection.model k ∧
        ∀ y, h (incl y) = incl (φ 1 y) :=
  exists_isIsotopicToIdIn_of_isotopy (F := hφ.timeDiffeo) hφ.contMDiff
    (hφ.contMDiff.comp (contMDiff_fst.neg.prodMk contMDiff_snd)) fun x => hφ.map_zero x

/-- A move of the boundary of the model by flows is the end on it of an isotopy of four-space
keeping the model. -/
theorem exists_isIsotopicToIdIn_of_isFlowMovable {U V : Set (boundary k).carrier}
    (h : IsFlowMovable 3 U V) :
    ∃ (h : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (D : (boundary k).carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (boundary k).carrier),
      IsIsotopicToIdIn (𝓡 4) univ h ∧ h '' Trisection.model k = Trisection.model k ∧
        (∀ y, h (incl y) = incl (D y)) ∧ D '' U = V := by
  induction h with
  | refl =>
    exact ⟨id, Diffeomorph.refl (𝓡 3) _ ∞, .id, image_id _, fun _ => rfl, image_id _⟩
  | tail _ hs ih =>
    obtain ⟨φ, Y, -, hφ, rfl⟩ := hs
    obtain ⟨h, D, hiso, hm, hD, rfl⟩ := ih
    obtain ⟨g, hg, hgm, hgD⟩ := exists_isIsotopicToIdIn_of_isFlowOf hφ
    refine ⟨g ∘ h, D.trans (hφ.timeDiffeo 1), hg.comp hiso, by rw [image_comp, hm, hgm],
      fun y => ?_, ?_⟩
    · simp only [comp_apply, hD, hgD]
      rfl
    · rw [← image_comp]
      rfl

end HandleCalculus.PieceSplitting

end
