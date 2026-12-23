/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Clasper.TreeSurgery.SupportedIsotopy
import Canon.Lemmas.Manifold.GermExtension

/-!
# Isotopies of a surface that match tiles

Two families of disjoint tiles in a surface, with the same middles, are matched by an isotopy of the
surface.  It keeps the middles and the directions of the framing there.

## Main definitions

* `FurtherTheorems.GraphHQFT.Thickening.IsPatch`: parametrisations of open parts of a manifold.
* `FurtherTheorems.GraphHQFT.Thickening.KeepsRay`: maps that keep a ray of tangent vectors.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.exists_isotopy_match`: the isotopy.
-/

open Set Function Filter Topology Clasper Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

section Pieces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Finite ι]

/-- **Isotopies with disjoint supports** are put together to one isotopy. -/
theorem exists_isotopy_pieces (ψ : ι → SupportedIsotopy I M)
    (hψ : Pairwise fun i j => Disjoint (ψ i).support (ψ j).support) :
    ∃ Ψ : SupportedIsotopy I M, (∀ t x, (∀ j, x ∉ (ψ j).support) → Ψ.toFun t x = x) ∧
      ∀ i t x, (∀ j, j ≠ i → x ∉ (ψ j).support) → Ψ.toFun t x = (ψ i).toFun t x := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ Ψ : SupportedIsotopy I M,
      (∀ t x, (∀ j ∈ s, x ∉ (ψ j).support) → Ψ.toFun t x = x) ∧
      ∀ i ∈ s, ∀ t x, (∀ j, j ≠ i → x ∉ (ψ j).support) → Ψ.toFun t x = (ψ i).toFun t x by
    obtain ⟨Ψ, h₀, h⟩ := h Finset.univ
    exact ⟨Ψ, fun t x hx => h₀ t x fun j _ => hx j, fun i => h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨SupportedIsotopy.refl, fun _ _ _ => rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨Ψ, h₀, h⟩ := ih
    refine ⟨Ψ.trans (ψ a), fun t x hx => ?_, fun i hi t x hx => ?_⟩
    · rw [SupportedIsotopy.trans_toFun, h₀ t x fun j hj => hx j (Finset.mem_insert_of_mem hj),
        (ψ a).fixed t x (hx a (Finset.mem_insert_self a s))]
    · rw [SupportedIsotopy.trans_toFun]
      obtain rfl | hi := Finset.mem_insert.1 hi
      · rw [h₀ t x fun j hj => hx j fun e => ha (e ▸ hj)]
      · have hai : a ≠ i := fun e => ha (e ▸ hi)
        rw [h i hi t x hx, (ψ a).fixed t _ fun hxa => ?_]
        by_cases hxi : x ∈ (ψ i).support
        · exact disjoint_left.1 (hψ hai) hxa ((ψ i).mapsTo_support t hxi)
        · rw [(ψ i).fixed t x hxi] at hxa
          exact hx a hai hxa

variable [CompleteSpace E] [IsManifold I ∞ M] [T2Space M] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [CompleteSpace E']

/-- Isotopies of open sets of a vector space are carried to a manifold by charts with disjoint
images. -/
theorem exists_isotopy_charts {Q : ι → E' → M} {U : ι → Set E'} (hU : ∀ j, IsOpen (U j))
    (hQ : ∀ j, ContMDiffOn 𝓘(ℝ, E') I ∞ (Q j) (U j)) (hi : ∀ j, InjOn (Q j) (U j))
    (hb : ∀ j, ∀ y ∈ U j, Bijective (mfderiv 𝓘(ℝ, E') I (Q j) y))
    (hd : Pairwise fun i j => Disjoint (Q i '' U i) (Q j '' U j))
    (χ : ι → SupportedIsotopy 𝓘(ℝ, E') E') (hχ : ∀ j, (χ j).support ⊆ U j) :
    ∃ Ψ : SupportedIsotopy I M, (∀ t x, (∀ j, x ∉ Q j '' U j) → Ψ.toFun t x = x) ∧
      ∀ j t, ∀ y ∈ U j, Ψ.toFun t (Q j y) = Q j ((χ j).toFun t y) := by
  choose ψ hψ hψQ _ using fun j => (χ j).exists_push (hU j)
    (fun y _ => BoundarylessManifold.isInteriorPoint) (hQ j) (hi j) (hb j) (hχ j)
  have hs : ∀ j, (ψ j).support ⊆ Q j '' U j := fun j => (hψ j).trans_subset (image_mono (hχ j))
  obtain ⟨Ψ, hΨ₀, hΨ⟩ := exists_isotopy_pieces ψ fun i j hij => (hd hij).mono (hs i) (hs j)
  refine ⟨Ψ, fun t x hx => hΨ₀ t x fun j h => hx j (hs j h),
    fun j t y hy => (hΨ j t _ fun i hij hyi => ?_).trans (hψQ j t y hy)⟩
  exact disjoint_left.1 (hd hij) (hs i hyi) (mem_image_of_mem _ hy)

end Pieces

section Ray

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- The map `h` fixes the point `m` and the ray of the tangent vector `v` there. -/
def KeepsRay (h : M → M) (m : M) (v : E) : Prop :=
  h m = m ∧ ∃ D : E →L[ℝ] E, HasMFDerivAt I I h m D ∧ ∃ l > (0 : ℝ), D v = l • v

theorem KeepsRay.comp {h h' : M → M} {m : M} {v : E} (H' : KeepsRay I h' m v)
    (H : KeepsRay I h m v) : KeepsRay I (h' ∘ h) m v := by
  obtain ⟨hm, D, hD, l, hl, hv⟩ := H
  obtain ⟨hm', D', hD', l', hl', hv'⟩ := H'
  refine ⟨(congrArg h' hm).trans hm', D'.comp D, HasMFDerivAt.comp m (by rw [hm]; exact hD') hD,
    l * l', mul_pos hl hl', ?_⟩
  rw [ContinuousLinearMap.comp_apply, hv, map_smul, hv', smul_smul]

theorem KeepsRay.of_smul {h : M → M} {m : M} {v : E} {a : ℝ} (ha : a ≠ 0)
    (H : KeepsRay I h m (a • v)) : KeepsRay I h m v := by
  obtain ⟨hm, D, hD, l, hl, hv⟩ := H
  refine ⟨hm, D, hD, l, hl, smul_right_injective E ha ?_⟩
  simp only
  rw [← map_smul, hv, smul_comm]

theorem KeepsRay.symm {ψ : SupportedIsotopy I M} {t : ℝ} {m : M} {v : E}
    (H : KeepsRay I (ψ.toFun t) m v) : KeepsRay I (ψ.symm.toFun t) m v := by
  obtain ⟨hm, D, hD, l, hl, hv⟩ := H
  have hm' : ψ.invFun t m = m := by
    conv_lhs => rw [← hm]
    exact ψ.left_inv t m
  let D' : E →L[ℝ] E := mfderiv I I (ψ.invFun t) m
  have hD' : HasMFDerivAt I I (ψ.invFun t) m D' :=
    ((ψ.contMDiff_inv t).mdifferentiableAt (by simp)).hasMFDerivAt
  have h : HasMFDerivAt I I (ψ.invFun t ∘ ψ.toFun t) m (D'.comp D) :=
    HasMFDerivAt.comp m (by rw [hm]; exact hD') hD
  rw [show ψ.invFun t ∘ ψ.toFun t = id from funext (ψ.left_inv t)] at h
  have h := DFunLike.congr_fun (hasMFDerivAt_unique h (hasMFDerivAt_id m)) v
  have h : l • D' v = v := (map_smul D' l v).symm.trans ((congrArg D' hv).symm.trans h)
  exact ⟨hm', D', hD', l⁻¹, inv_pos.2 hl, by rw [eq_inv_smul_iff₀ hl.ne', h]⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- A map keeps a ray if it does so in a chart. -/
theorem KeepsRay.of_chart {Q : E' → M} {σ : E' → E'} {h : M → M} {c v : E'}
    (hh : MDifferentiableAt I I h (Q c)) {A : E' →L[ℝ] E} (hA : HasMFDerivAt 𝓘(ℝ, E') I Q c A)
    (e : ∀ᶠ y in 𝓝 c, h (Q y) = Q (σ y)) (H : KeepsRay 𝓘(ℝ, E') σ c v) :
    KeepsRay I h (Q c) (A v) := by
  obtain ⟨hσ, L, hL, l, hl, hv⟩ := H
  let D : E →L[ℝ] E := mfderiv I I h (Q c)
  have hD : HasMFDerivAt I I h (Q c) D := hh.hasMFDerivAt
  have h₁ : HasMFDerivAt 𝓘(ℝ, E') I (h ∘ Q) c (D.comp A) := hD.comp c hA
  have h₂ : HasMFDerivAt 𝓘(ℝ, E') I (Q ∘ σ) c (A.comp L) :=
    HasMFDerivAt.comp c (by rw [hσ]; exact hA) hL
  have h₃ : D.comp A = A.comp L := hasMFDerivAt_unique h₁ (h₂.congr_of_eventuallyEq e)
  refine ⟨e.self_of_nhds.trans (congrArg Q hσ), D, hD, l, hl, ?_⟩
  exact (DFunLike.congr_fun h₃ v).trans ((congrArg A hv).trans (map_smul A l v))

end Ray

section Plane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A supported family of diffeomorphisms of a vector space is a supported isotopy. -/
theorem exists_isotopy_of_family {O : Set E} {Θ : ℝ → E → E} (h : IsSupportedFamily O Θ) :
    ∃ χ : SupportedIsotopy 𝓘(ℝ, E) E, χ.support ⊆ O ∧ χ.toFun = Θ := by
  obtain ⟨Θ', hΘ', hinv⟩ := h.exists_inverse
  obtain ⟨h₁, h₂, -, C, hC, hCO, hid⟩ := h
  refine ⟨{
    toFun := Θ
    invFun := Θ'
    support := C
    left_inv := fun t x => (hinv t x).1
    right_inv := fun t x => (hinv t x).2
    contMDiff_toFun := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact h₁.contMDiff
    contMDiff_invFun := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hΘ'.1.contMDiff
    map_zero := h₂
    isCompact_support := hC
    support_subset_interior := fun x _ => BoundarylessManifold.isInteriorPoint
    fixed := hid }, hCO, rfl⟩

variable [FiniteDimensional ℝ E]

/-- **Shrinking** a compact set that is star-shaped about its point `c`, within a neighbourhood. -/
theorem exists_shrink {K U : Set E} {c : E} (hK : IsCompact K) (hKc : StarConvex ℝ c K)
    (hc : c ∈ K) (hU : IsOpen U) (hKU : K ⊆ U) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    ∃ χ : SupportedIsotopy 𝓘(ℝ, E) E, χ.support ⊆ U ∧
      (∀ y ∈ K, χ.toFun 1 y = c + r • (y - c)) ∧ ∀ t v, KeepsRay 𝓘(ℝ, E) (χ.toFun t) c v := by
  set g : ℝ → ℝ := fun s => 1 - s * (1 - r) with hg
  have hg₀ : ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ Ioc (0 : ℝ) 1 := fun s hs => by
    obtain ⟨h₁, h₂⟩ := hr
    constructor <;> simp only [hg] <;> nlinarith [hs.1, hs.2]
  have hD : ∀ s y, HasFDerivAt (fun y => c + g s • (y - c)) (g s • ContinuousLinearMap.id ℝ E) y :=
    fun s y => (((hasFDerivAt_id y).sub_const c).const_smul (g s)).const_add c
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, Bijective (fderiv ℝ (fun y => c + g s • (y - c)) y) :=
    fun s hs y _ => by
      rw [(hD s y).fderiv]
      have hs := (hg₀ s hs).1.ne'
      exact ⟨fun v w h => smul_right_injective E hs h, fun v => ⟨(g s)⁻¹ • v, by simp [hs]⟩⟩
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, c + g s • (y - c) ∈ K := fun s hs y hy => by
    have h₁ := hKc hy (a := 1 - g s) (b := g s) (by linarith [(hg₀ s hs).2]) (hg₀ s hs).1.le
      (by ring)
    convert h₁ using 1
    module
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ₁, hτ, h⟩ := exists_supportedFamily_extending hK isOpen_univ
    (subset_univ K) (f := fun s y => c + g s • (y - c)) (O := U) (V := ∅)
    (by simp only [hg]; fun_prop) (fun y _ => by simp [hg]) hU isOpen_empty (by simp)
    (fun s hs y _ z _ h => by simpa [(hg₀ s hs).1.ne'] using h) hd
    fun s hs y hy => Or.inl (hKU (hm s hs y hy))
  obtain ⟨χ, hχ, rfl⟩ := exists_isotopy_of_family hΘ
  refine ⟨χ, hχ, fun y hy => ?_, fun t v => ?_⟩
  · rw [h.self_of_nhdsSet y hy 1, hτ₁]
    simp [hg]
  · have h := (h.filter_mono (nhds_le_nhdsSet hc)).mono fun y hy => hy t
    exact ⟨by simpa using h.self_of_nhds, _, ((hD (τ t) c).congr_of_eventuallyEq h).hasMFDerivAt,
      g (τ t), (hg₀ _ (hτ t)).1, rfl⟩

/-- **The end of an isotopy with a given germ**: the germ of `κ` at its fixed point `c` is the end
of an isotopy near `c` if no vector is turned back by the derivative. -/
theorem exists_germIsotopy {κ : E → E} {c : E} {W O : Set E} (hW : IsOpen W) (hcW : c ∈ W)
    (hκ : ContDiffOn ℝ ∞ κ W) (hκc : κ c = c) (hO : IsOpen O) (hcO : c ∈ O)
    (hL : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, v + s • (fderiv ℝ κ c v - v) = 0 → v = 0) :
    ∃ χ : SupportedIsotopy 𝓘(ℝ, E) E, χ.support ⊆ O ∧ (∀ᶠ y in 𝓝 c, χ.toFun 1 y = κ y) ∧
      ∀ t v, (∃ l > (0 : ℝ), fderiv ℝ κ c v = l • v) → KeepsRay 𝓘(ℝ, E) (χ.toFun t) c v := by
  have hf : ContDiffOn ℝ ∞ (uncurry fun (s : ℝ) y => y + s • (κ y - y)) (univ ×ˢ W) :=
    contDiffOn_snd.add (contDiffOn_fst.smul
      ((hκ.comp contDiffOn_snd fun p hp => hp.2).sub contDiffOn_snd))
  have hD : ∀ s : ℝ, HasFDerivAt (fun y => y + s • (κ y - y)) (ContinuousLinearMap.id ℝ E +
      s • (fderiv ℝ κ c - ContinuousLinearMap.id ℝ E)) c := fun s =>
    (hasFDerivAt_id c).add ((((hκ.contDiffAt (hW.mem_nhds hcW)).differentiableAt
      (by simp)).hasFDerivAt.sub (hasFDerivAt_id c)).const_smul s)
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, Bijective (fderiv ℝ (fun y => y + s • (κ y - y)) c) :=
    fun s hs => by
      rw [(hD s).fderiv]
      have hi : Injective (ContinuousLinearMap.id ℝ E +
          s • (fderiv ℝ κ c - ContinuousLinearMap.id ℝ E)) :=
        (injective_iff_map_eq_zero _).2 fun v hv => hL s hs v (by simpa using hv)
      exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ₁, hτ, h⟩ := exists_supportedFamily_extending
    (isCompact_singleton (x := c)) hW (singleton_subset_iff.2 hcW) hf (O := O) (V := ∅)
    (fun y _ => by simp) hO isOpen_empty (by simp) (fun s _ => by simp)
    (fun s hs y hy => by rw [mem_singleton_iff.1 hy]; exact hd s hs)
    fun s _ y hy => Or.inl (by rw [mem_singleton_iff.1 hy]; simpa [hκc] using hcO)
  rw [nhdsSet_singleton] at h
  obtain ⟨χ, hχ, rfl⟩ := exists_isotopy_of_family hΘ
  refine ⟨χ, hχ, h.mono fun y hy => by rw [hy 1, hτ₁]; simp, fun t v ⟨l, hl, hv⟩ => ?_⟩
  have h := h.mono fun y hy => hy t
  refine ⟨by simpa [hκc] using h.self_of_nhds, _,
    ((hD (τ t)).congr_of_eventuallyEq h).hasMFDerivAt, 1 + τ t * (l - 1), ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := hτ t
    rcases h₁.eq_or_lt with h₁ | h₁
    · rw [← h₁]
      norm_num
    · nlinarith [mul_pos h₁ hl]
  · have h₁ : (ContinuousLinearMap.id ℝ E + τ t • (fderiv ℝ κ c - ContinuousLinearMap.id ℝ E)) v =
        v + τ t • (fderiv ℝ κ c v - v) := rfl
    rw [h₁, hv]
    module

end Plane

section Match

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

variable (I) in
/-- The map `Q` is a **smooth parametrisation** of an open part of the manifold by the open set `U`
of a vector space. -/
structure IsPatch (Q : E' → M) (U : Set E') : Prop where
  isOpen : IsOpen U
  contMDiffOn : ContMDiffOn 𝓘(ℝ, E') I ∞ Q U
  injOn : InjOn Q U
  bijective : ∀ y ∈ U, Bijective (mfderiv 𝓘(ℝ, E') I Q y)

theorem IsPatch.mono {Q : E' → M} {U V : Set E'} (h : IsPatch I Q U) (hV : IsOpen V)
    (hVU : V ⊆ U) : IsPatch I Q V :=
  ⟨hV, h.contMDiffOn.mono hVU, h.injOn.mono hVU, fun y hy => h.bijective y (hVU hy)⟩

variable [CompleteSpace E] [IsManifold I ∞ M] [FiniteDimensional ℝ E']

/-- Two parametrisations with the same value at a point differ by a smooth map near it. -/
theorem IsPatch.exists_transition {Q R : E' → M} {U V : Set E'} (hQ : IsPatch I Q U)
    (hR : IsPatch I R V) {c : E'} (hcU : c ∈ U) (hcV : c ∈ V) (h : Q c = R c) :
    ∃ (κ : E' → E') (O : Set E'), IsOpen O ∧ c ∈ O ∧ O ⊆ V ∧ ContDiffOn ℝ ∞ κ O ∧ κ c = c ∧
      ∀ y ∈ O, Q (κ y) = R y := by
  have := FiniteDimensional.complete ℝ E'
  have hint : U ⊆ 𝓘(ℝ, E').interior E' := fun y _ => BoundarylessManifold.isInteriorPoint
  have hUo := (SupportedIsotopy.isOpen_image_of_bijective_mfderiv hQ.isOpen hint hQ.contMDiffOn
    hQ.bijective).1
  refine ⟨invFunOn Q U ∘ R, V ∩ R ⁻¹' (Q '' U),
    hR.contMDiffOn.continuousOn.isOpen_inter_preimage hR.isOpen hUo, ⟨hcV, c, hcU, h⟩,
    inter_subset_left, fun y hy => ?_, ?_, fun y hy => invFunOn_eq hy.2⟩
  · obtain ⟨x, hx, hxy⟩ := hy.2
    have h₁ := SupportedIsotopy.contMDiffAt_invFunOn hQ.isOpen hint hQ.contMDiffOn hQ.injOn
      hQ.bijective hx
    rw [hxy] at h₁
    exact (h₁.comp y (hR.contMDiffOn.contMDiffAt
      (hR.isOpen.mem_nhds hy.1))).contDiffAt.contDiffWithinAt
  · rw [comp_apply, ← h, hQ.injOn.leftInvOn_invFunOn hcU]

/-- Isotopies in two parametrisations, with supports there, that together match them on a set. -/
theorem IsPatch.exists_isotopies {Q R : E' → M} {U V K : Set E'} (hQ : IsPatch I Q U)
    (hR : IsPatch I R V) (hKU : K ⊆ U) (hKV : K ⊆ V) (hK : IsCompact K) {c : E'}
    (hKc : StarConvex ℝ c K) (hc : c ∈ K) (h : Q c = R c) {A B : E' →L[ℝ] E}
    (hA : HasMFDerivAt 𝓘(ℝ, E') I Q c A) (hB : HasMFDerivAt 𝓘(ℝ, E') I R c B)
    (hL : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w, A w + s • (B w - A w) = 0 → w = 0) {v : E'} {l : ℝ}
    (hl : 0 < l) (hv : B v = l • A v) :
    ∃ χ χ' : SupportedIsotopy 𝓘(ℝ, E') E', χ.support ⊆ U ∧ χ'.support ⊆ V ∧
      (∀ y ∈ K, ∃ y' ∈ V, Q (χ.toFun 1 y) = R y' ∧ χ'.toFun 1 y' = y) ∧
      ∀ t, KeepsRay 𝓘(ℝ, E') (χ.toFun t) c v ∧ KeepsRay 𝓘(ℝ, E') (χ'.toFun t) c v := by
  obtain ⟨κ, O, hO, hcO, hOV, hκ, hκc, hκQ⟩ := hQ.exists_transition hR (hKU hc) (hKV hc) h
  have hκd : HasFDerivAt κ (fderiv ℝ κ c) c :=
    ((hκ.contDiffAt (hO.mem_nhds hcO)).differentiableAt (by simp)).hasFDerivAt
  have hAB : ∀ w, A (fderiv ℝ κ c w) = B w := fun w => by
    have h₁ : HasMFDerivAt 𝓘(ℝ, E') I (Q ∘ κ) c (A.comp (fderiv ℝ κ c)) :=
      HasMFDerivAt.comp c (by rw [hκc]; exact hA) hκd.hasMFDerivAt
    exact DFunLike.congr_fun (hasMFDerivAt_unique h₁ (hB.congr_of_eventuallyEq
      (mem_of_superset (hO.mem_nhds hcO) hκQ))) w
  have hAi : Injective A := by
    have h₁ := (hQ.bijective c (hKU hc)).1
    rw [hA.mfderiv] at h₁
    exact h₁
  obtain ⟨χ₁, hχ₁, hχ₁κ, hχ₁v⟩ := exists_germIsotopy hO hcO hκ hκc hQ.isOpen (hKU hc)
    fun s hs w hw => hL s hs w (by
      have hw := congrArg A hw
      rwa [map_add, map_smul, map_sub, hAB, map_zero] at hw)
  have hκv : fderiv ℝ κ c v = l • v := hAi (by rw [hAB, map_smul, hv])
  -- the size of the small copy of the set
  obtain ⟨r, hr, hr'⟩ : ∃ r ∈ Ioc (0 : ℝ) 1, ∀ y ∈ K, c + r • (y - c) ∈ O ∧
      χ₁.toFun 1 (c + r • (y - c)) = κ (c + r • (y - c)) := by
    obtain ⟨ε, hε, hN⟩ := Metric.eventually_nhds_iff.1
      ((show ∀ᶠ y in 𝓝 c, y ∈ O from hO.mem_nhds hcO).and hχ₁κ)
    obtain ⟨C, hC⟩ := hK.isBounded.subset_closedBall c
    have hC₀ : 0 ≤ C := by simpa using hC hc
    refine ⟨min 1 (ε / (C + 1) / 2), ⟨by positivity, min_le_left _ _⟩, fun y hy => hN ?_⟩
    have hy' : dist y c ≤ C := hC hy
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      ← dist_eq_norm]
    calc min 1 (ε / (C + 1) / 2) * dist y c ≤ ε / (C + 1) / 2 * (C + 1) := by
          gcongr
          · exact min_le_right _ _
          · linarith
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  obtain ⟨χ₀, hχ₀, hχ₀K, hχ₀v⟩ := exists_shrink hK hKc hc hQ.isOpen hKU hr
  obtain ⟨χ', hχ', hχ'K, hχ'v⟩ := exists_shrink hK hKc hc hR.isOpen hKV hr
  refine ⟨χ₀.trans χ₁, χ'.symm, ?_, hχ', fun y hy => ⟨c + r • (y - c), hOV (hr' y hy).1, ?_, ?_⟩,
    fun t => ⟨(hχ₁v t v ⟨l, hl, hκv⟩).comp (hχ₀v t v), (hχ'v t v).symm⟩⟩
  · exact union_subset hχ₀ hχ₁
  · rw [SupportedIsotopy.trans_toFun, hχ₀K y hy, (hr' y hy).2, hκQ _ (hr' y hy).1]
  · rw [← hχ'K y hy]
    exact χ'.left_inv 1 y

/-- **Families of tiles with the same middles are matched by an isotopy** of the manifold.  If the
parametrisations `Q j` have disjoint images, and likewise `R j`, and their derivatives at the middle
are joined by a segment of injective maps, then some isotopy moves the tiles of the first family to
those of the second.  It keeps the rays in the middles on which the derivatives agree, and it moves
only points of the images. -/
theorem exists_isotopy_match [T2Space M] {ι : Type*} [Finite ι] {Q R : ι → E' → M}
    {U V : ι → Set E'} {K : Set E'} (hQ : ∀ j, IsPatch I (Q j) (U j))
    (hR : ∀ j, IsPatch I (R j) (V j)) (hKU : ∀ j, K ⊆ U j) (hKV : ∀ j, K ⊆ V j)
    (hQd : Pairwise fun i j => Disjoint (Q i '' U i) (Q j '' U j))
    (hRd : Pairwise fun i j => Disjoint (R i '' V i) (R j '' V j)) (hK : IsCompact K) {c : E'}
    (hKc : StarConvex ℝ c K) (hc : c ∈ K) (h : ∀ j, Q j c = R j c) {A B : ι → E' →L[ℝ] E}
    (hA : ∀ j, HasMFDerivAt 𝓘(ℝ, E') I (Q j) c (A j))
    (hB : ∀ j, HasMFDerivAt 𝓘(ℝ, E') I (R j) c (B j))
    (hL : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ w, A j w + s • (B j w - A j w) = 0 → w = 0) {v : E'}
    (hv : ∀ j, ∃ l > (0 : ℝ), B j v = l • A j v) :
    ∃ ψ : SupportedIsotopy I M, (∀ j, ∀ y ∈ K, ψ.toFun 1 (Q j y) = R j y) ∧
      (∀ j t, KeepsRay I (ψ.toFun t) (Q j c) (A j v)) ∧
      ∀ t x, (∀ j, x ∉ Q j '' U j) → (∀ j, x ∉ R j '' V j) → ψ.toFun t x = x := by
  have := FiniteDimensional.complete ℝ E'
  choose l hl hv using hv
  choose χ χ' hχ hχ' hK' hχv using fun j => (hQ j).exists_isotopies (hR j) (hKU j) (hKV j) hK hKc hc
    (h j) (hA j) (hB j) (hL j) (hl j) (hv j)
  obtain ⟨Ψ, hΨ₀, hΨ⟩ := exists_isotopy_charts (fun j => (hQ j).isOpen)
    (fun j => (hQ j).contMDiffOn) (fun j => (hQ j).injOn) (fun j => (hQ j).bijective) hQd χ hχ
  obtain ⟨Ψ', hΨ'₀, hΨ'⟩ := exists_isotopy_charts (fun j => (hR j).isOpen)
    (fun j => (hR j).contMDiffOn) (fun j => (hR j).injOn) (fun j => (hR j).bijective) hRd χ' hχ'
  refine ⟨Ψ.trans Ψ', fun j y hy => ?_, fun j t => ?_, fun t x hx hx' => by
    rw [SupportedIsotopy.trans_toFun, hΨ₀ t x hx, hΨ'₀ t x hx']⟩
  · obtain ⟨y', hy', h₁, h₂⟩ := hK' j y hy
    rw [SupportedIsotopy.trans_toFun, hΨ j 1 y (hKU j hy), h₁, hΨ' j 1 y' hy', h₂]
  · have h₁ : KeepsRay I (Ψ.toFun t) (Q j c) (A j v) :=
      KeepsRay.of_chart ((Ψ.contMDiff t).mdifferentiableAt (by simp)) (hA j)
        (eventually_of_mem ((hQ j).isOpen.mem_nhds (hKU j hc)) (hΨ j t)) (hχv j t).1
    have h₂ : KeepsRay I (Ψ'.toFun t) (R j c) (B j v) :=
      KeepsRay.of_chart ((Ψ'.contMDiff t).mdifferentiableAt (by simp)) (hB j)
        (eventually_of_mem ((hR j).isOpen.mem_nhds (hKV j hc)) (hΨ' j t)) (hχv j t).2
    rw [hv j, ← h j] at h₂
    exact (h₂.of_smul (hl j).ne').comp h₁

end Match

end FurtherTheorems.GraphHQFT.Thickening

end
