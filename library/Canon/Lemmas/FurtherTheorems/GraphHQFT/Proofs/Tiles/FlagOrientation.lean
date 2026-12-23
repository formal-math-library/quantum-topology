/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.ColouredRelExists.Positive
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.SignDet
import Canon.Lemmas.Manifold.SelfIntersectionSign
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Tiles.Pieces
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.FlagSigns
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.FlagTriangulation

/-!
# The orientation of smooth flags

The triangles of a smooth flag complex on an oriented surface keep or reverse the orientation, in
the coordinates given by the weights at the colours `1` and `2`, and neighbours differ.

## Main results

* `FurtherTheorems.GraphHQFT.exists_flagSign`: the signs.
-/

open Set Function Filter Topology
open FurtherTheory.ColouredRelExists (area det_eq_area)
open FieldTheoryResults.Orbifold (FlagComplex)
open Manifold.WhitneyPlane (oPlane)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- The determinant of an endomorphism of the plane with a fixed vector. -/
theorem det_mul_of_fixed {A : ℝ × ℝ →L[ℝ] ℝ × ℝ} {ℓ : ℝ × ℝ →L[ℝ] ℝ} {t : ℝ × ℝ} (ht : t ≠ 0)
    (hA : A t = t) (hℓ : ℓ t = 0) (n : ℝ × ℝ) : A.det * ℓ n = ℓ (A n) := by
  obtain ⟨a, c, hac⟩ : ∃ a c, A (1, 0) = (a, c) := ⟨_, _, rfl⟩
  obtain ⟨b, d, hbd⟩ : ∃ b d, A (0, 1) = (b, d) := ⟨_, _, rfl⟩
  have hv : ∀ v : ℝ × ℝ, v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := fun v => by
    ext <;> simp
  have hAv : ∀ v : ℝ × ℝ, A v = (a * v.1 + b * v.2, c * v.1 + d * v.2) := fun v => by
    rw [hv v, map_add, map_smul, map_smul, hac, hbd]
    ext <;> simp <;> ring
  have hℓv : ∀ v : ℝ × ℝ, ℓ v = v.1 * ℓ (1, 0) + v.2 * ℓ (0, 1) := fun v => by
    conv_lhs => rw [hv v, map_add, map_smul, map_smul]
    rfl
  have hdet : A.det = a * d - c * b := by
    rw [ContinuousLinearMap.det, det_eq_area, area, hac, hbd]
  rw [hAv, Prod.ext_iff] at hA
  obtain ⟨h₁, h₂⟩ := hA
  rw [hℓv] at hℓ
  simp only at h₁ h₂
  obtain ⟨μ, hμ₁, hμ₂⟩ : ∃ μ, ℓ (1, 0) = -μ * t.2 ∧ ℓ (0, 1) = μ * t.1 := by
    by_cases h : t.1 = 0
    · have h' : t.2 ≠ 0 := fun h' => ht (Prod.ext h h')
      refine ⟨-ℓ (1, 0) / t.2, by field_simp, ?_⟩
      rw [h, zero_mul, zero_add, mul_eq_zero] at hℓ
      rw [h, mul_zero, hℓ.resolve_left h']
    · refine ⟨ℓ (0, 1) / t.1, ?_, by field_simp⟩
      field_simp
      linarith
  rw [hℓv n, hℓv (A n), hAv, hdet, hμ₁, hμ₂]
  linear_combination (μ * c * n.1 + μ * d * n.2) * h₁ - (μ * a * n.1 + μ * b * n.2) * h₂

/-- A map of the plane that fixes a line and takes one side of it to the other reverses
orientation. -/
theorem det_fderiv_nonpos {ψ : ℝ × ℝ → ℝ × ℝ} {p t n : ℝ × ℝ} {ℓ : ℝ × ℝ →L[ℝ] ℝ}
    (hψ : DifferentiableAt ℝ ψ p) (ht0 : t ≠ 0) (hℓ : ℓ t = 0) (hn : 0 < ℓ n)
    (ht : ∀ᶠ s in 𝓝 (0 : ℝ), ψ (p + s • t) = p + s • t)
    (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), ℓ (ψ (p + s • n)) ≤ ℓ p) : (fderiv ℝ ψ p).det ≤ 0 := by
  set A := fderiv ℝ ψ p
  have hline : ∀ v : ℝ × ℝ, HasDerivAt (fun s : ℝ => ψ (p + s • v)) (A v) 0 := fun v => by
    have h₁ : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    have h₂ : HasFDerivAt ψ A (p + (0 : ℝ) • v) := by simpa using hψ.hasFDerivAt
    exact h₂.comp_hasDerivAt 0 h₁
  have hp : ψ p = p := by simpa using ht.self_of_nhds
  have hAt : A t = t := by
    have h₁ : HasDerivAt (fun s : ℝ => p + s • t) t 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const t).const_add p
    exact (hline t).unique (h₁.congr_of_eventuallyEq ht)
  have hAn : ℓ (A n) ≤ 0 := by
    have h₁ : HasDerivAt (fun s : ℝ => ℓ (ψ (p + s • n))) (ℓ (A n)) 0 :=
      ℓ.hasFDerivAt.comp_hasDerivAt 0 (hline n)
    have h₂ := (hasDerivAt_iff_tendsto_slope.1 h₁).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun s hs => (mem_Ioi.1 hs).ne')
    refine le_of_tendsto h₂ ?_
    filter_upwards [h, self_mem_nhdsWithin] with s hs (hs0 : 0 < s)
    rw [slope_def_field]
    simp only [zero_smul, add_zero, sub_zero, hp]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hs) hs0.le
  have := det_mul_of_fixed ht0 hAt hℓ n
  by_contra hd
  rw [not_le] at hd
  nlinarith [mul_pos hd hn]

/-- The weights of a point of a triangle at the corners `1` and `2`. -/
def planePart (y : stdSimplex ℝ (Fin 3)) : ℝ × ℝ :=
  (y 1, y 2)

theorem isClosedEmbedding_planePart : IsClosedEmbedding planePart := by
  refine Continuous.isClosedEmbedding (((continuous_apply 1).comp continuous_subtype_val).prodMk
    ((continuous_apply 2).comp continuous_subtype_val)) fun y y' h => ?_
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  exact ext_farCorner true h₁ h₂

/-- The weights at the corners, up to constants, as functionals on the plane. -/
def weightAt (i : Fin 3) : ℝ × ℝ →L[ℝ] ℝ :=
  ![-(ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ),
    ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ] i

theorem weightAt_planePart_sub (i : Fin 3) (z y : stdSimplex ℝ (Fin 3)) :
    weightAt i (planePart z) - weightAt i (planePart y) = z i - y i := by
  have hz := sum_three z
  have hy := sum_three y
  fin_cases i <;> simp [weightAt, planePart]
  linarith

/-- Near a point of the triangle a point of the plane is in the triangle when it is on the right
sides of the edges through the first point. -/
theorem eventually_exists_planePart (y : stdSimplex ℝ (Fin 3)) :
    ∀ᶠ q in 𝓝 (planePart y), (∀ i, y i = 0 → weightAt i (planePart y) ≤ weightAt i q) →
      ∃ z, planePart z = q ∧ ∀ i, y i ≠ 0 → z i ≠ 0 := by
  have h : ∀ᶠ q in 𝓝 (planePart y), ∀ i, y i ≠ 0 →
      0 < y i + (weightAt i q - weightAt i (planePart y)) := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : y i = 0
    · exact Eventually.of_forall fun q h => absurd hi h
    · have hc : Continuous fun q => y i + (weightAt i q - weightAt i (planePart y)) := by fun_prop
      refine Eventually.mono ((isOpen_lt continuous_const hc).mem_nhds ?_) fun q hq _ => hq
      simpa using (stdSimplex.zero_le y i).lt_of_ne' hi
  filter_upwards [h] with q hq hq'
  have hy := sum_three y
  refine ⟨⟨fun i => y i + (weightAt i q - weightAt i (planePart y)), fun i => ?_, ?_⟩, ?_,
    fun i hi => (hq i hi).ne'⟩
  · by_cases hi : y i = 0
    · simpa [hi] using hq' i hi
    · exact (hq i hi).le
  · rw [Fin.sum_univ_three]
    simp [weightAt]
    linarith
  · refine Prod.ext ?_ ?_
    · show y 1 + (q.1 - y 1) = q.1
      ring
    · show y 2 + (q.2 - y 2) = q.2
      ring

variable {S : BordismB.ClosedOrientedManifold 2} {F : Type} {K : FlagComplex S.carrier F}

/-- The map `g` extends the triangle `f` near a point of it, as a local diffeomorphism. -/
def IsGermAt (K : FlagComplex S.carrier F) (f : F) (y : stdSimplex ℝ (Fin 3))
    (g : ℝ × ℝ → S.carrier) : Prop :=
  IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g (planePart y) ∧
    ∀ᶠ q in 𝓝 (planePart y), ∀ z, planePart z = q → g q = K.tri f z

theorem exists_isGermAt (hK : K.HasSmoothTriangles) (f : F) (y : stdSimplex ℝ (Fin 3)) :
    ∃ g, IsGermAt K f y g := by
  obtain ⟨g, hg, h⟩ := hK f y
  rw [isClosedEmbedding_planePart.isInducing.nhds_eq_comap, eventually_comap] at h
  exact ⟨g, hg, h.mono fun q hq z hz => hz ▸ hq z hz⟩

theorem IsGermAt.eventually {f : F} {y : stdSimplex ℝ (Fin 3)} {g : ℝ × ℝ → S.carrier}
    (h : IsGermAt K f y g) : ∀ᶠ q in 𝓝 (planePart y), ∀ z, planePart z = q → IsGermAt K f z g := by
  obtain ⟨⟨Φ, hy, hΦ⟩, h⟩ := h
  filter_upwards [Φ.open_source.mem_nhds hy, eventually_eventually_nhds.2 h] with q hq hq' z hz
  exact ⟨⟨Φ, hz ▸ hq, hΦ⟩, hz ▸ hq'⟩

/-- Points inside the triangle are next to every point of it. -/
theorem exists_pos_of_isOpen {V : Set (stdSimplex ℝ (Fin 3))} (hV : IsOpen V)
    {y : stdSimplex ℝ (Fin 3)} (hy : y ∈ V) : ∃ b ∈ V, ∀ j, 0 < b j := by
  let γ : unitInterval → stdSimplex ℝ (Fin 3) := fun s =>
    ⟨fun j => (1 - s) * y j + s * (1 / 3), fun j => by
      have := stdSimplex.zero_le y j
      have h₁ := s.2.1
      have h₂ := s.2.2
      nlinarith, by
      have := (Fin.sum_univ_three _).symm.trans y.2.2
      change y 0 + y 1 + y 2 = 1 at this
      rw [Fin.sum_univ_three]
      linear_combination (1 - (s : ℝ)) * this⟩
  have hγ : Continuous γ := Continuous.subtype_mk (by fun_prop) _
  have hγ0 : γ 0 = y := stdSimplex.ext (funext fun j => by
    show (1 - ((0 : unitInterval) : ℝ)) * y j + ((0 : unitInterval) : ℝ) * (1 / 3) = y j
    simp)
  have h : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ (projIcc 0 1 zero_le_one s) ∈ V :=
    ((hγ.comp continuous_projIcc).continuousAt (x := (0 : ℝ)) |>.eventually
      (hV.mem_nhds (by
        show γ (projIcc 0 1 zero_le_one 0) ∈ V
        rw [projIcc_left]
        exact hγ0 ▸ hy))).filter_mono nhdsWithin_le_nhds
  obtain ⟨s, hs, hs0, hs1⟩ := (h.and (Ioo_mem_nhdsGT one_pos)).exists
  refine ⟨_, hs, fun j => ?_⟩
  rw [projIcc_of_mem zero_le_one ⟨hs0.le, hs1.le⟩]
  show 0 < (1 - s) * y j + s * (1 / 3)
  have := stdSimplex.zero_le y j
  nlinarith

variable {o : Manifold.Orientation (𝓡 2) S.carrier}

/-- The germs of a triangle have one orientation. -/
theorem IsGermAt.preservesAt {f : F} {y y' : stdSimplex ℝ (Fin 3)} {g g' : ℝ × ℝ → S.carrier}
    (hK : K.HasSmoothTriangles) (hg : IsGermAt K f y g) (hg' : IsGermAt K f y' g')
    (h : oPlane.PreservesAt o g (planePart y)) : oPlane.PreservesAt o g' (planePart y') := by
  let U : Manifold.Orientation (𝓡 2) S.carrier → Set (stdSimplex ℝ (Fin 3)) := fun o =>
    {y | ∃ g, IsGermAt K f y g ∧ oPlane.PreservesAt o g (planePart y)}
  have hU : ∀ o, IsOpen (U o) := fun o => isOpen_iff_mem_nhds.2 fun z ⟨g, hg, hz⟩ => by
    rw [isClosedEmbedding_planePart.isInducing.nhds_eq_comap]
    refine mem_comap'.2 ?_
    filter_upwards [hg.eventually, hz.eventually (hg.1.contMDiffAt.of_le (by simp))]
      with q hq hq' z' hz'
    exact ⟨g, hq z' hz', hz' ▸ hq'⟩
  have hcover : univ ⊆ U o ∪ U (-o) := fun z _ => by
    obtain ⟨g, hg⟩ := exists_isGermAt hK f z
    exact (Manifold.Orientation.preservesAt_or_neg _ o
      (hg.1.mfderivToContinuousLinearEquiv (by simp)).bijective).imp (fun h => ⟨g, hg, h⟩)
        fun h => ⟨g, hg, h⟩
  by_contra hn
  have hy' : y' ∈ U (-o) := ⟨g', hg', (Manifold.Orientation.preservesAt_or_neg _ o
    (hg'.1.mfderivToContinuousLinearEquiv (by simp)).bijective).resolve_left hn⟩
  obtain ⟨z, -, hz⟩ := isPreconnected_univ _ _ (hU o) (hU (-o)) hcover ⟨y, mem_univ _, g, hg, h⟩
    ⟨y', mem_univ _, hy'⟩
  obtain ⟨b, ⟨⟨g₁, hg₁, h₁⟩, g₂, hg₂, h₂⟩, hb⟩ :=
    exists_pos_of_isOpen ((hU o).inter (hU (-o))) hz
  refine h₁.not_neg (h₂.congr_of_eventuallyEq ?_)
  filter_upwards [hg₁.2, hg₂.2, eventually_exists_planePart b] with q h₁ h₂ h
  obtain ⟨z, hz, -⟩ := h fun i hi => absurd hi (hb i).ne'
  rw [h₁ z hz, h₂ z hz]

/-- Neighbours have different orientations. -/
theorem not_preservesAt_adj {j : Fin 3} {f : F} {y : stdSimplex ℝ (Fin 3)}
    (hy : ∀ i, y i = 0 ↔ i = j) {g g' : ℝ × ℝ → S.carrier} (hg : IsGermAt K f y g)
    (hg' : IsGermAt K (K.adj j f) y g') (h : oPlane.PreservesAt o g (planePart y)) :
    ¬oPlane.PreservesAt o g' (planePart y) := by
  intro h'
  set p := planePart y
  have hff : f ≠ K.adj j f := fun e => by
    have := K.positive_adj j f
    rw [← e] at this
    exact absurd this (by simp)
  have hside : ∀ᶠ q in 𝓝 p, weightAt j p ≤ weightAt j q →
      ∃ z, planePart z = q ∧ ∀ i, i ≠ j → z i ≠ 0 := by
    filter_upwards [eventually_exists_planePart y] with q hq hj
    obtain ⟨z, hz, h⟩ := hq fun i hi => (hy i).1 hi ▸ hj
    exact ⟨z, hz, fun i hi => h i fun hi' => hi ((hy i).1 hi')⟩
  have hedge : ∀ z, weightAt j (planePart z) = weightAt j p → K.tri f z = K.tri (K.adj j f) z :=
    fun z hz => K.tri_eq_tri_iff.2 ⟨rfl, .rel _ _ ⟨j, by
      have := weightAt_planePart_sub j z y
      rw [hz, sub_self, (hy j).2 rfl, sub_zero] at this
      exact this.symm, rfl⟩⟩
  have hgg : g' p = g p := by
    rw [hg.2.self_of_nhds _ rfl, hg'.2.self_of_nhds _ rfl, hedge y rfl]
  have hl := hg'.1
  set ψ : ℝ × ℝ → ℝ × ℝ := hl.localInverse ∘ g
  have hψp : ψ p = p := by
    show hl.localInverse (g p) = p
    rw [← hgg]
    exact hl.localInverse_left_inv hl.localInverse_mem_target
  have hψs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ ψ p :=
    ContMDiffAt.comp p (hgg ▸ hl.localInverse_contMDiffAt) hg.1.contMDiffAt
  have hsource : ∀ᶠ q in 𝓝 p, g q ∈ hl.localInverse.source :=
    hg.1.contMDiffAt.continuousAt.preimage_mem_nhds
      (hl.localInverse.open_source.mem_nhds (hgg ▸ hl.localInverse_mem_source))
  have hcomp : ∀ᶠ q in 𝓝 p, g q = g' (ψ q) := hsource.mono fun q hq =>
    (hl.localInverse_right_inv hq).symm
  have hdet : 0 < (fderiv ℝ ψ p).det := by
    have h₁ : oPlane.PreservesAt oPlane ψ p :=
      Manifold.Orientation.PreservesAt.of_comp_left (f := ψ) (g := g') (hψp.symm ▸ h')
        (h.congr_of_eventuallyEq hcomp) (hψp.symm ▸ hl.contMDiffAt.mdifferentiableAt (by simp))
        (hψs.mdifferentiableAt (by simp))
    have h₂ := (Manifold.carriesOrientation_iff_sign_det Manifold.WhitneyPlane.planeOrientation
      Manifold.WhitneyPlane.planeOrientation Manifold.WhitneyPlane.planeOrientation
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ψ p)).1 h₁
    simp only [if_true, one_mul, mfderiv_eq_fderiv] at h₂
    exact sign_eq_one_iff.1 h₂.symm
  have hline : ∀ v : ℝ × ℝ, Tendsto (fun s : ℝ => p + s • v) (𝓝 0) (𝓝 p) := fun v => by
    have : Continuous fun s : ℝ => p + s • v := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨t, n, ht0, ht, hn⟩ : ∃ t n : ℝ × ℝ, t ≠ 0 ∧ weightAt j t = 0 ∧ 0 < weightAt j n := by
    fin_cases j
    · exact ⟨(1, -1), (-1, 0), by simp, by simp [weightAt], by simp [weightAt]⟩
    · exact ⟨(0, 1), (1, 0), by simp, by simp [weightAt], by simp [weightAt]⟩
    · exact ⟨(1, 0), (0, 1), by simp, by simp [weightAt], by simp [weightAt]⟩
  refine hdet.not_ge (det_fderiv_nonpos ((contMDiffAt_iff_contDiffAt.1 hψs).differentiableAt
    (by simp)) ht0 ht hn ?_ ?_)
  · filter_upwards [(hline t).eventually hside, (hline t).eventually hg.2,
      (hline t).eventually hg'.2,
      (hline t).eventually (hl.localInverse.open_target.mem_nhds hl.localInverse_mem_target)]
      with s hs h₁ h₂ h₃
    have hjs : weightAt j (p + s • t) = weightAt j p := by simp [ht]
    obtain ⟨z, hz, -⟩ := hs hjs.ge
    show hl.localInverse (g _) = _
    rw [h₁ z hz, hedge z (hz ▸ hjs), ← h₂ z hz]
    exact hl.localInverse_left_inv h₃
  · have hψc : Tendsto ψ (𝓝 p) (𝓝 p) := by simpa [hψp] using hψs.continuousAt.tendsto
    have hn' := (hline n).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [self_mem_nhdsWithin, hn'.eventually hside, hn'.eventually hg.2,
      hn'.eventually hcomp, (hψc.comp hn').eventually hg'.2, (hψc.comp hn').eventually hside]
      with s (hs0 : 0 < s) hs h₁ h₂ h₃ h₄
    by_contra hlt
    obtain ⟨z', hz', -⟩ := h₄ (not_le.1 hlt).le
    have hjs : weightAt j p < weightAt j (p + s • n) := by
      simpa using mul_pos hs0 hn
    obtain ⟨z, hz, hz0⟩ := hs hjs.le
    refine hff (K.eq_of_tri_eq_interior (fun i => ?_) (y := z) (y' := z') ?_)
    · by_cases hi : i = j
      · subst hi
        have := weightAt_planePart_sub i z y
        rw [hz, (hy i).2 rfl, sub_zero] at this
        exact (this ▸ sub_pos.2 hjs).ne'
      · exact hz0 i hi
    · rw [← h₁ z hz, h₂]
      exact h₃ z' hz'

/-- **The signs of the triangles.** -/
theorem exists_flagSign (hK : K.HasSmoothTriangles) (o : Manifold.Orientation (𝓡 2) S.carrier) :
    ∃ s : F → Bool, (∀ j f, s (K.adj j f) = !s f) ∧ ∀ f y g, IsGermAt K f y g →
      oPlane.PreservesAt (if s f then o else -o) g (planePart y) := by
  classical
  have hor : ∀ {f y g}, IsGermAt K f y g → oPlane.PreservesAt o g (planePart y) ∨
      oPlane.PreservesAt (-o) g (planePart y) := fun h =>
    Manifold.Orientation.preservesAt_or_neg _ o
      (h.1.mfderivToContinuousLinearEquiv (by simp)).bijective
  let s : F → Bool := fun f => decide (∃ y g, IsGermAt K f y g ∧
    oPlane.PreservesAt o g (planePart y))
  have hs : ∀ f y g, IsGermAt K f y g → oPlane.PreservesAt (if s f then o else -o) g
      (planePart y) := fun f y g h => by
    split_ifs with hf
    · obtain ⟨y', g', h', ho⟩ := of_decide_eq_true hf
      exact h'.preservesAt hK h ho
    · exact (hor h).resolve_left fun ho => hf (decide_eq_true ⟨y, g, h, ho⟩)
  refine ⟨s, fun j f => ?_, hs⟩
  obtain ⟨y, hy⟩ : ∃ y : stdSimplex ℝ (Fin 3), ∀ i, y i = 0 ↔ i = j :=
    ⟨⟨fun i => if i = j then 0 else 1 / 2, fun i => by dsimp only; split_ifs <;> norm_num, by
      fin_cases j <;> simp [Fin.sum_univ_three] <;> norm_num⟩, fun i => by
        show (if i = j then (0 : ℝ) else 1 / 2) = 0 ↔ i = j
        simp⟩
  obtain ⟨g, hg⟩ := exists_isGermAt hK f y
  obtain ⟨g', hg'⟩ := exists_isGermAt hK (K.adj j f) y
  have h := hs _ _ _ hg
  have h' := hs _ _ _ hg'
  cases e : s f <;> cases e' : s (K.adj j f) <;> simp only [e, e', if_true, if_false,
    Bool.false_eq_true] at h h'
  · exact absurd h' (not_preservesAt_adj hy hg hg' h)
  · rfl
  · rfl
  · exact absurd h' (not_preservesAt_adj hy hg hg' h)

end FurtherTheorems.GraphHQFT

end
