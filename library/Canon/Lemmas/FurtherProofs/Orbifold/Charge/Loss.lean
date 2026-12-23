/-
Connections over orbifolds which are changed on a compact set lose an integral charge.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Loss
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Pull
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Density
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CurvatureTransform
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Local

/-!
# The loss of charge over orbifolds

Two connections over an orbifold which differ by a gauge transformation off a compact set have
charges which differ by a multiple of `2 / q`, if the components of this set are so small that
near each of them the orbifold is a quotient with a number of sheets which divides `q`.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_int_setIntegral_chargeDensity_sub`: the
  difference of the charges on an open set of a manifold.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_int_integral_chargeDensity_sub`: the difference
  of the charges over an orbifold.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Module MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {A B : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {u : M → ℍ[ℝ]} {W Z : Set M}

/-- **Connections which differ by a gauge transformation** on an open set, off a compact set, have
charges on the open set which differ by an integer. -/
theorem exists_int_setIntegral_chargeDensity_sub (hA : F.IsConnection A) (hB : F.IsConnection B)
    (hW : IsOpen W) (hZ : IsCompact Z) (hZW : Z ⊆ W)
    (hu : ∀ x ∈ W \ Z, (F.IsSmoothAt u x ∧ ‖u x‖ = 1) ∧ B x = F.gaugeTransform u A x) :
    ∃ k : ℤ, ∫ x in W, (F.chargeDensity A x - F.chargeDensity B x) ∂T.volume =
      2 * Real.pi ^ 2 * k := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact ⟨0, by simp⟩
  have hE : finrank ℝ E = 4 := by
    let b : Basis (Fin 4) ℝ E := (T.isLocalFrameOn _).toBasisAt (T.mem_source_index p)
    simpa using finrank_eq_card_basis b
  -- the open set as a manifold
  let O : TopologicalSpace.Opens M := ⟨W, hW⟩
  have : Nonempty O := ⟨⟨p, hp⟩⟩
  have := Manifold.locallyCompact_of_finiteDimensional (M := O) I
  let j : OpenPartialHomeomorph O M := O.isOpenEmbedding'.toOpenPartialHomeomorph Subtype.val
  have hj : IsLocalDiffeomorph I I ∞ (Subtype.val : O → M) :=
    Manifold.isLocalDiffeomorph_subtype_val O
  have h : (F.pull hj).IsIdentification F.toMetricBundle j :=
    F.toMetricBundle.isIdentification_pull hj fun _ _ => rfl
  have hc {C : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (hC : F.IsConnection C) :
      (F.pull hj).IsConnection (C ∘ j) := ⟨MetricBundle.isSmooth_iff.2 fun x =>
    (h.forms.isSmoothAt_comp_iff (mem_univ x)).2 (hC.1.isSmoothAt _), fun x => hC.2 x⟩
  obtain ⟨-, k, hk⟩ := exists_int_integral_chargeDensity_sub (F := F.pull hj) (u := u ∘ j) hE
    (hc hA) (hc hB) (O.isOpenEmbedding'.isInducing.isCompact_preimage' hZ (by simpa [O] using hZW))
    fun x hx => by
      obtain ⟨⟨h1, h2⟩, h3⟩ := hu x ⟨x.2, hx⟩
      refine ⟨⟨(h.isSmoothAt_comp_iff (mem_univ x)).2 h1, h2⟩, h3.trans (PiLp.ext fun i => ?_)⟩
      exact congrArg (fun p => (u x)⁻¹ * A x i * u x + (u x)⁻¹ * p)
        (h.deriv_comp (mem_univ x) h1.isDiffAt i).symm
  have h1 := h.toIsIdentification.integral_comp ((continuous_chargeDensity hA).sub
    (continuous_chargeDensity hB)).aestronglyMeasurable
  have h2 : j.target = W := image_univ.trans Subtype.range_val
  rw [h2, show j.source = univ from rfl, Measure.restrict_univ] at h1
  refine ⟨k, h1.symm.trans (Eq.trans ?_ hk)⟩
  exact integral_congr_ae (ae_of_all _ fun x => congrArg₂ (· - ·)
    (chargeDensity_comp h (mem_univ x) (hA.1.isDiffAt _)).symm
    (chargeDensity_comp h (mem_univ x) (hB.1.isDiffAt _)).symm)

end FurtherProofs.InstantonKnot.QuaternionBundle

/-- The part of a compact set in one of disjoint open sets which cover it is compact. -/
theorem _root_.IsCompact.inter_of_subset_iUnion {X ι : Type*} [TopologicalSpace X] {Z : Set X}
    (hZ : IsCompact Z) {V : ι → Set X} (hV : ∀ i, IsOpen (V i))
    (hVV : Pairwise fun i j => Disjoint (V i) (V j)) (hZV : Z ⊆ ⋃ i, V i) (i : ι) :
    IsCompact (Z ∩ V i) := by
  have h : Z ∩ V i = Z \ ⋃ j : {j // j ≠ i}, V j := by
    ext x
    refine and_congr_right fun hx => ⟨fun h h' => ?_, fun h => ?_⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h'
      exact disjoint_left.1 (hVV j.2) hj h
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (hZV hx)
      by_contra h'
      exact h (mem_iUnion.2 ⟨⟨j, fun hji => h' (hji ▸ hj)⟩, hj⟩)
  rw [h]
  exact hZ.diff (isOpen_iUnion fun j => hV j)

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [T2Space X] [OrbifoldSpace I X]
  [MeasurableSpace X] [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T}
  {A B : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {u : X → ℍ[ℝ]} {Z : Set X}

/-- **Connections which differ by a gauge transformation** on a uniformised set, off a compact set,
have charges there which differ by a multiple of two over the number of sheets. -/
theorem QuaternionBundle.exists_int_card_mul_setIntegral_chargeDensity_sub {W : Set (Cover I X)}
    {s : Finset (Move I X)} (hW : IsUniformized W s) (hA : F.IsConnection A)
    (hB : F.IsConnection B) (hZ : IsCompact Z) (hZW : Z ⊆ proj '' W)
    (hu : ∀ x ∈ proj '' W \ Z, (F.IsSmoothAt u x ∧ ‖u x‖ = 1) ∧ B x = F.gaugeTransform u A x) :
    ∃ k : ℤ, s.card * ∫ x in proj '' W, (F.chargeDensity A x - F.chargeDensity B x) ∂T.volume =
      2 * Real.pi ^ 2 * k := by
  obtain ⟨k, hk⟩ := InstantonKnot.QuaternionBundle.exists_int_setIntegral_chargeDensity_sub
    (u := u ∘ proj) (isConnection_comp_proj_iff.2 hA) (isConnection_comp_proj_iff.2 hB)
    hW.isOpen (hW.isCompact_inter_preimage hZ hZW) inter_subset_left fun y hy => by
      obtain ⟨⟨h1, h2⟩, h3⟩ := hu (proj y) ⟨⟨y, hy.1, rfl⟩, fun h => hy.2 ⟨hy.1, h⟩⟩
      exact ⟨⟨MetricBundle.isSmoothAt_proj.1 h1, h2⟩,
        h3.trans (gaugeTransform_proj h1.isDiffAt A)⟩
  have h1 := T.setIntegral_comp_proj hW (g := fun x => F.chargeDensity A x - F.chargeDensity B x)
    ((continuous_chargeDensity hA).sub (continuous_chargeDensity hB)).aestronglyMeasurable
  rw [smul_eq_mul] at h1
  exact ⟨k, h1.symm.trans (Eq.trans (integral_congr_ae (ae_of_all _ fun y => congrArg₂ (· - ·)
    (chargeDensity_proj (hA.1.isDiffAt _)).symm (chargeDensity_proj (hB.1.isDiffAt _)).symm)) hk)⟩

/-- **Connections which differ by a gauge transformation** off a compact set with small components
have charges which differ by a multiple of `2 / q`, if all numbers of sheets divide `q`. -/
theorem QuaternionBundle.exists_int_integral_chargeDensity_sub {ι : Type*} [Finite ι] {q : ℕ}
    (hq : q ≠ 0) {W : ι → Set (Cover I X)} {s : ι → Finset (Move I X)}
    (hW : ∀ i, IsUniformized (W i) (s i)) (hs : ∀ i, (s i).card ∣ q)
    (hWW : Pairwise fun i j => Disjoint (proj '' W i) (proj '' W j))
    (hA : F.IsConnection A) (hB : F.IsConnection B) (hZ : IsCompact Z)
    (hZW : Z ⊆ ⋃ i, proj '' W i)
    (hu : ∀ x ∉ Z, (F.IsSmoothAt u x ∧ ‖u x‖ = 1) ∧ B x = F.gaugeTransform u A x) :
    Integrable (fun x => F.chargeDensity A x - F.chargeDensity B x) T.volume ∧
      ∃ k : ℤ, ∫ x, (F.chargeDensity A x - F.chargeDensity B x) ∂T.volume =
        2 * Real.pi ^ 2 / q * k := by
  have := Fintype.ofFinite ι
  set g : X → ℝ := fun x => F.chargeDensity A x - F.chargeDensity B x
  have hgc : Continuous g := (continuous_chargeDensity hA).sub (continuous_chargeDensity hB)
  -- the densities agree off the compact set
  have hg0 {x : X} (hx : x ∉ Z) : g x = 0 := by
    have h1 : B =ᶠ[𝓝 x] F.gaugeTransform u A := by
      filter_upwards [hZ.isClosed.isOpen_compl.mem_nhds hx] with y hy using (hu y hy).2
    have h0 : u x ≠ 0 := norm_ne_zero_iff.1 ((hu x hx).1.2.trans_ne one_ne_zero)
    exact sub_eq_zero.2 ((chargeDensity_congr h1).trans
      (chargeDensity_gaugeTransform (hA.1.isDiffAt x) (hu x hx).1.1 h0)).symm
  have hgi : Integrable g T.volume :=
    hgc.integrable_of_hasCompactSupport (HasCompactSupport.intro hZ fun x hx => hg0 hx)
  have hWo (i : ι) : IsOpen (proj '' W i) := isOpenMap_proj _ (hW i).isOpen
  have h1 (i : ι) : ∃ k : ℤ, ∫ x in proj '' W i, g x ∂T.volume = 2 * Real.pi ^ 2 / q * k := by
    obtain ⟨k, hk⟩ := exists_int_card_mul_setIntegral_chargeDensity_sub (hW i) hA hB
      (hZ.inter_of_subset_iUnion hWo hWW hZW i) inter_subset_right fun x hx =>
        hu x fun h => hx.2 ⟨h, hx.1⟩
    obtain ⟨l, rfl⟩ := hs i
    have h2 : ((s i).card : ℝ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul hq
    have h3 : (l : ℝ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul hq
    refine ⟨l * k, mul_left_cancel₀ h2 (hk.trans ?_)⟩
    push_cast
    field_simp
  choose k hk using h1
  refine ⟨hgi, ∑ i, k i, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hg0 fun h => hx (hZW h),
    integral_iUnion_fintype (fun i => (hWo i).measurableSet) hWW fun i => hgi.integrableOn]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hk i

end FurtherProofs.Orbifold
