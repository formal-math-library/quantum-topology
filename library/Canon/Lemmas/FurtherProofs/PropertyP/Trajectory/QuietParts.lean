/-
Quiet systems on three-manifolds with several components.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CoverVolume
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.LayerMap
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FrameMap
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.QuietSlices
import Mathlib.Algebra.Order.Field.Pi

/-!
# Quiet systems on a disjoint union

Let a closed framed three-manifold be the disjoint union of finitely many open parts, and let a term
on it restrict to terms on the parts.  If each part has a quiet system of flat connections, then the
flat connections which belong to these systems on all parts are a quiet system.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.exists_isQuietSystem_union`: the quiet system of the union.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Function
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- Functions on the parts are one function. -/
theorem exists_eq_of_parts {ι N V : Type*} {K : ι → Type*} {φ : ∀ l, K l → N}
    (hb : Bijective fun p : Σ l, K l => φ p.1 p.2) (u : ∀ l, K l → V) :
    ∃ v : N → V, ∀ l y, v (φ l y) = u l y := by
  set b := Equiv.ofBijective _ hb
  exact ⟨fun z => u (b.symm z).1 (b.symm z).2, fun l y =>
    congrArg (fun p : Σ l, K l => u p.1 p.2) (b.symm_apply_apply ⟨l, y⟩)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [IsManifold J ∞ L]
  {G : Type*} [Group G] [MulAction G N] [MulAction G L] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {f' : Fin 3 → (y : L) → TangentSpace J y}
  {hf : IsLocalFrameOn J E ∞ f univ} {hf' : IsLocalFrameOn J E ∞ f' univ} {φ : L → N}
  {B : Fin 4 → ℝ × N → ℍ[ℝ]} {O : Set ℝ}

/-- The energy in the direction of time is integrable. -/
theorem IsConnectionOver.intervalIntegrable_mixed [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold J N] [T2Space N] [CompactSpace N]
    (hB : IsConnectionOver J q O B) (hf : IsLocalFrameOn J E ∞ f univ) (hO : IsOpen O) {a b : ℝ}
    (hab : a ≤ b) (habO : Icc a b ⊆ O) :
    IntervalIntegrable (fun t => ∫ y, ∑ i : Fin 3,
      ‖curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ (t, y)‖ ^ 2 ∂frameVolume f)
        volume a b := by
  have := isLocallyFiniteMeasure_frameVolume hf
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    (integrable_restrict_prod hf (F := fun p => ∑ i : Fin 3,
      ‖curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ p‖ ^ 2) fun p hp =>
        tendsto_finsetSum _ fun i _ => Filter.Tendsto.pow
          (hB.continuousAt_curvature hf hO (habO hp) 0 i.succ).norm 2).integral_prod_left

section Part

variable (h : IsFrameEmbedding J J G f' f φ)
include h

/-- **The curvature on the cylinder** over a part. -/
theorem IsFrameEmbedding.curvature_cylinder (hB : IsConnectionOver J q O B) {t : ℝ} (ht : t ∈ O)
    (i k : Fin 4) (y : L) :
    curvature (isLocalFrameOn_cylinderFrame hf') (fun i p => B i (Prod.map id φ p)) i k (t, y) =
      curvature (isLocalFrameOn_cylinderFrame hf) B i k (t, φ y) := by
  have := FiniteDimensional.complete ℝ E
  refine curvature_eq_of_mfderiv (Φ := Prod.map id φ) _ _
    (contMDiff_id.prodMap h.isLocalDiffeomorph.contMDiff) (fun p i => ?_)
      (fun i => (hB.contMDiffAt i (t, φ y) ht).mdifferentiableAt (by simp)) i k
  have hφ : MDifferentiableAt J J φ p.2 := (h.isLocalDiffeomorph p.2).mdifferentiableAt (by simp)
  have h1 : mfderiv (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) (Prod.map id φ) p = _ :=
    mfderiv_prodMap (p := p) mdifferentiableAt_id hφ
  have h2 (v : ℝ) : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) p.1 : ℝ →L[ℝ] ℝ) v = v := by
    rw [mfderiv_id]
    rfl
  refine (DFunLike.congr_fun h1 _).trans ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · exact Prod.ext (h2 1) (map_zero (mfderiv J J φ p.2))
  · exact Prod.ext (h2 0) (h.mfderiv_eq i p.2)

omit [FiniteDimensional ℝ E] [IsManifold J ∞ N] [IsManifold J ∞ L] in
/-- Connections on the cylinder over a part. -/
theorem IsFrameEmbedding.isConnectionOver (hB : IsConnectionOver J q O B) :
    IsConnectionOver J q O fun i (p : ℝ × L) => B i (Prod.map id φ p) where
  contMDiffAt i p hp := (hB.contMDiffAt i (p.1, φ p.2) hp).comp p
    (contMDiff_id.prodMap h.isLocalDiffeomorph.contMDiff).contMDiffAt
  re_eq_zero i p hp := hB.re_eq_zero i (p.1, φ p.2) hp
  smul i g t y ht := by
    show B i (t, φ (g • y)) = _
    rw [h.map_smul, hB.smul i g t _ ht]
    rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [MeasurableSpace L]
  [BorelSpace L] [BoundarylessManifold J L]

/-- The volume of a part. -/
theorem IsFrameEmbedding.map_frameVolume [SigmaCompactSpace L] :
    (frameVolume f').map φ = (frameVolume f).restrict (range φ) := by
  rcases isEmpty_or_nonempty L with hL | hL
  · rw [Measure.eq_zero_of_isEmpty (frameVolume f'), Measure.map_zero, range_eq_empty,
      Measure.restrict_empty]
  have h1 := h.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective h.injective
  have h2 : IsFrameIdentification f' f (h1.toOpenPartialHomeomorph φ) := by
    refine ⟨h.isLocalDiffeomorph.contMDiff.contMDiffOn, ?_, fun x _ i => h.mfderiv_eq i x⟩
    rintro _ ⟨x, -, rfl⟩
    refine (contMDiffAt_of_comp_isLocalDiffeomorphAt (h.isLocalDiffeomorph x)
      ?_).contMDiffWithinAt
    exact contMDiffAt_id.congr_of_eventuallyEq (.of_forall fun x =>
      (h1.toOpenPartialHomeomorph φ).left_inv (mem_univ x))
  simpa using h2.map_restrict

variable {S : SliceTerm hf q} {S' : SliceTerm hf' q} [BoundarylessManifold J N] [T2Space N]
  [CompactSpace N] [CompactSpace L]

/-- **Solutions over a part.** -/
theorem SliceTerm.IsSlowSolution.comp {T : Set ℝ} {ε : ℝ} (hB : S.IsSlowSolution T B ε)
    (hS : ∀ A i y, S.toFun A i (φ y) = S'.toFun (fun i y => A i (φ y)) i y) :
    S'.IsSlowSolution T (fun i p => B i (Prod.map id φ p)) ε where
  exists_isConnectionOver := by
    obtain ⟨O, hO, hTO, hBO⟩ := hB.exists_isConnectionOver
    exact ⟨O, hO, hTO, h.isConnectionOver hBO⟩
  eq_zero t i y ht := by
    obtain ⟨O, hO, hTO, hBO⟩ := hB.exists_isConnectionOver
    have h1 := hB.eq_zero t i (φ y) ht
    have h2 := fun i k => h.curvature_cylinder (hf := hf) (hf' := hf') hBO (hTO ht) i k y
    rw [hS] at h1
    simp only [selfDualCurvature, selfDual, h2]
    exact h1
  integral_le a b hab habT := by
    obtain ⟨O, hO, hTO, hBO⟩ := hB.exists_isConnectionOver
    have hBO' := h.isConnectionOver hBO
    have hφ := h.isLocalDiffeomorph.contMDiff.continuous
    have : T2Space L := .of_injective_continuous h.injective hφ
    have := isLocallyFiniteMeasure_frameVolume hf
    refine (intervalIntegral.integral_mono_on hab
      (hBO'.intervalIntegrable_mixed hf' hO hab (habT.trans hTO))
      (hBO.intervalIntegrable_mixed hf hO hab (habT.trans hTO)) fun t ht => ?_).trans
        (hB.integral_le a b hab habT)
    have h1 : Continuous fun z => ∑ i : Fin 3,
        ‖curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ (t, z)‖ ^ 2 :=
      continuous_finsetSum _ fun i _ =>
        (hBO.continuous_curvature_zero_succ hf hO (hTO (habT ht)) i).norm.pow 2
    have h2 := fun i k y => h.curvature_cylinder (hf := hf) (hf' := hf') hBO (hTO (habT ht)) i k y
    simp only [h2]
    refine (integral_map hφ.aemeasurable h1.aestronglyMeasurable).symm.trans_le ?_
    rw [h.map_frameVolume]
    exact setIntegral_le_integral (h1.integrable_of_hasCompactSupport (.of_compactSpace _))
      (.of_forall fun z => Finset.sum_nonneg fun _ _ => by positivity)

end Part

section Union

variable {ι : Type*} {K : ι → Type*} [∀ l, TopologicalSpace (K l)] [∀ l, ChartedSpace H (K l)]
  [∀ l, IsManifold J ∞ (K l)] [∀ l, MulAction G (K l)]
  {e : ∀ l, Fin 3 → (y : K l) → TangentSpace J y} {he : ∀ l, IsLocalFrameOn J E ∞ (e l) univ}
  {φ : ∀ l, K l → N}

/-- Gauge transformations over the parts which move a connection close to constant paths are one
over the union. -/
private theorem exists_isQuietSlice (h : ∀ l, IsFrameEmbedding J J G (e l) f (φ l))
    (hb : Bijective fun p : Σ l, K l => φ p.1 p.2) (hB : IsConnectionOver J q O B) {T : Set ℝ}
    (hTO : T ⊆ O) {X : Fin 3 → N → ℍ[ℝ]} {r : ℝ → ℝ}
    (hw : ∀ l, ∃ w : ℝ → K l → ℍ[ℝ],
      ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × K l => w p.1 p.2) ∧
      (∀ t, w t ∈ gaugeGroup J q) ∧ ∀ t ∈ T, IsQuietSlice (he l)
        (fun i p => B i (Prod.map id (φ l) p)) w (fun i y => X i (φ l y)) t (r t)) :
    ∃ w : ℝ → N → ℍ[ℝ], ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × N => w p.1 p.2) ∧
      (∀ t, w t ∈ gaugeGroup J q) ∧ ∀ t ∈ T, IsQuietSlice hf B w X t (r t) := by
  choose w hws hwg hwq using hw
  obtain ⟨v, hv⟩ := exists_eq_of_parts hb fun l y t => w l t y
  have hsurj : ∀ z, ∃ l y, φ l y = z := fun z => by
    obtain ⟨⟨l, y⟩, hz⟩ := hb.2 z
    exact ⟨l, y, hz⟩
  have hvs : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × N => v p.2 p.1 := by
    rintro ⟨t, z⟩
    obtain ⟨l, y, rfl⟩ := hsurj z
    refine contMDiffAt_of_comp_isLocalDiffeomorphAt (Φ := Prod.map id (φ l)) (x := (t, y))
      (((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph t).prodMap ((h l).isLocalDiffeomorph y)) ?_
    exact (hws l (t, y)).congr_of_eventuallyEq (.of_forall fun p => congrFun (hv l p.2) p.1)
  have hvt : ∀ t, ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ fun z => v z t := fun t =>
    hvs.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨fun t z => v z t, hvs, fun t => ⟨hvt t, fun z => ?_, fun g z => ?_⟩, fun t ht =>
    ⟨fun z => ?_, fun i z => ?_, fun z => ?_⟩⟩ <;> obtain ⟨l, y, rfl⟩ := hsurj z
  · exact (congrArg norm (congrFun (hv l y) t)).trans ((hwg l t).2.1 y)
  · simp only [← (h l).map_smul, hv]
    exact (hwg l t).2.2 g y
  · simp only [hv]
    exact (hwq l t ht).hasDerivAt y
  · have h1 := frameDeriv_eq_of_mfderiv ((h l).isLocalDiffeomorph.mdifferentiable (by simp) y)
      ((h l).mfderiv_eq i y) ((hvt t).mdifferentiableAt (by simp))
    simp only [hv] at h1
    refine Eq.trans_le ?_ ((hwq l t ht).norm_sub_le i y)
    simp only [gaugeTransform, ← h1, hv]
    rfl
  · have h1 := fun i k => (h l).curvature_cylinder (hf := hf) (hf' := he l) hB (hTO ht) i k y
    have h2 := (hwq l t ht).sqrt_energyDensity_le y
    simpa only [energyDensity, h1] using h2

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold J N] [T2Space N] [CompactSpace N] [Finite ι] [∀ l, MeasurableSpace (K l)]
  [∀ l, BorelSpace (K l)] [∀ l, BoundarylessManifold J (K l)] [∀ l, CompactSpace (K l)]

/-- If solutions with little energy over the parts at the times in `T a` are close to constant paths
at the times in `T' a`, then the same holds over the union. -/
private theorem exists_near_of_parts {S : SliceTerm hf q} {P : ∀ l, SliceTerm (he l) q}
    (h : ∀ l, IsFrameEmbedding J J G (e l) f (φ l))
    (hb : Bijective fun p : Σ l, K l => φ p.1 p.2)
    (hS : ∀ l A i y, S.toFun A i (φ l y) = (P l).toFun (fun i y => A i (φ l y)) i y)
    {κ : ι → Type*} {x : ∀ l, κ l → Fin 3 → K l → ℍ[ℝ]} {X : (∀ l, κ l) → Fin 3 → N → ℍ[ℝ]}
    (hX : ∀ c l, (fun i y => X c i (φ l y)) = x l (c l)) {α : Type*} {T T' : α → Set ℝ}
    {d : α → ℝ → ℝ} (hT : ∀ a, T' a ⊆ T a) (hd : ∀ a, ∀ t ∈ T' a, 0 ≤ d a t)
    (hl : ∀ l, ∃ ε > 0, ∃ δ > 0, ∃ C : ℝ, ∀ B a, (P l).IsSlowSolution (T a) B ε →
      ∃ k, ∃ w : ℝ → K l → ℍ[ℝ],
        ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × K l => w p.1 p.2) ∧
        (∀ t, w t ∈ gaugeGroup J q) ∧
        ∀ t ∈ T' a, IsQuietSlice (he l) B w (x l k) t (C * Real.exp (-δ * d a t))) :
    ∃ ε > 0, ∃ δ > 0, ∃ C : ℝ, ∀ B a, S.IsSlowSolution (T a) B ε → ∃ c, ∃ w : ℝ → N → ℍ[ℝ],
      ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × N => w p.1 p.2) ∧
      (∀ t, w t ∈ gaugeGroup J q) ∧
      ∀ t ∈ T' a, IsQuietSlice hf B w (X c) t (C * Real.exp (-δ * d a t)) := by
  have hmin : ∀ {r : ι → ℝ}, (∀ l, 0 < r l) → ∃ s > 0, ∀ l, s ≤ r l := fun hr => by
    obtain ⟨s, hs, hsr⟩ := Pi.exists_forall_pos_add_lt hr
    exact ⟨s, hs, fun l => by simpa using (hsr l).le⟩
  choose ε hε δ hδ C hC using hl
  obtain ⟨ε₀, hε₀, hεl⟩ := hmin hε
  obtain ⟨δ₀, hδ₀, hδl⟩ := hmin hδ
  obtain ⟨C₀, hC₀⟩ := Finite.exists_le C
  refine ⟨ε₀, hε₀, δ₀, hδ₀, max C₀ 0, fun B a hB => ?_⟩
  obtain ⟨O, -, hTO, hBO⟩ := hB.exists_isConnectionOver
  have hBl := fun l => hB.comp (h l) (hS l)
  choose c hc using fun l => hC l _ a
    { hBl l with
      integral_le := fun s t hst hT => ((hBl l).integral_le s t hst hT).trans (hεl l) }
  refine ⟨c, exists_isQuietSlice (he := he) h hb hBO ((hT a).trans hTO) fun l => ?_⟩
  obtain ⟨w, hw, hwg, hwq⟩ := hc l
  refine ⟨w, hw, hwg, fun t ht => ?_⟩
  have h1 : C l * Real.exp (-δ l * d a t) ≤ max C₀ 0 * Real.exp (-δ₀ * d a t) := by
    have h2 : -δ l * d a t ≤ -δ₀ * d a t := by nlinarith [hd a t ht, hδl l]
    exact mul_le_mul ((hC₀ l).trans (le_max_left _ _)) (Real.exp_le_exp.2 h2) (Real.exp_pos _).le
      (le_max_right _ _)
  rw [hX]
  exact ⟨(hwq t ht).hasDerivAt, fun i y => ((hwq t ht).norm_sub_le i y).trans h1, fun y =>
    ((hwq t ht).sqrt_energyDensity_le y).trans h1⟩

/-- **The quiet system of a disjoint union** consists of the flat connections which belong to the
quiet systems of all parts. -/
theorem SliceTerm.exists_isQuietSystem_union {S : SliceTerm hf q} {P : ∀ l, SliceTerm (he l) q}
    (h : ∀ l, IsFrameEmbedding J J G (e l) f (φ l))
    (hb : Bijective fun p : Σ l, K l => φ p.1 p.2)
    (hS : ∀ l A i y, S.toFun A i (φ l y) = (P l).toFun (fun i y => A i (φ l y)) i y)
    {κ : ι → Type*} {x : ∀ l, κ l → Fin 3 → K l → ℍ[ℝ]} (hx : ∀ l, (P l).IsQuietSystem (x l)) :
    ∃ X : (∀ l, κ l) → Fin 3 → N → ℍ[ℝ], S.IsQuietSystem X ∧
      ∀ c l i y, X c i (φ l y) = x l (c l) i y := by
  have hsurj : ∀ z, ∃ l y, φ l y = z := fun z => by
    obtain ⟨⟨l, y⟩, hz⟩ := hb.2 z
    exact ⟨l, y, hz⟩
  have hE := FiniteDimensional.complete ℝ E
  choose X hX using fun (c : ∀ l, κ l) (i : Fin 3) => exists_eq_of_parts hb fun l => x l (c l) i
  have hXi : ∀ c l i, (fun y => X c i (φ l y)) = x l (c l) i := fun c l i => funext (hX c i l)
  have hXl : ∀ c l, (fun i y => X c i (φ l y)) = x l (c l) := fun c l => funext (hXi c l)
  have hXc : ∀ c, IsConnection J q (X c) := fun c i => by
    have h1 := fun l => ((hx l).isCritical (c l)).1 i
    refine ⟨fun z => ?_, fun z => ?_, fun g z => ?_⟩ <;> obtain ⟨l, y, rfl⟩ := hsurj z
    · refine contMDiffAt_of_comp_isLocalDiffeomorphAt ((h l).isLocalDiffeomorph y) ?_
      rw [hXi]
      exact (h1 l).1 y
    · rw [hX]
      exact (h1 l).2.1 y
    · rw [← (h l).map_smul, hX, hX]
      exact (h1 l).2.2 g y
  have hSl : ∀ c l i y, S.toFun (X c) i (φ l y) = (P l).toFun (x l (c l)) i y :=
    fun c l i y => by rw [hS, hXl]
  refine ⟨X, ⟨fun c => ⟨hXc c, fun i z => ?_⟩, fun c => ?_, fun c ψ hψ h0 => ?_, ?_, ?_,
    ?_⟩, fun c l i y => hX c i l y⟩
  · obtain ⟨l, y, rfl⟩ := hsurj z
    have h1 := curvature_eq_of_mfderiv hf (he l) (x := y)
      (h l).isLocalDiffeomorph.contMDiff (fun y i => (h l).mfderiv_eq i y)
        (fun i => (hXc c i).1.mdifferentiableAt (by simp)) (i + 1) (i + 2)
    rw [hSl, ← h1, hXl]
    exact ((hx l).isCritical (c l)).2 i y
  · funext i z
    obtain ⟨l, y, rfl⟩ := hsurj z
    rw [hSl, (hx l).toFun_eq_zero]
    rfl
  · funext z
    obtain ⟨l, y, rfl⟩ := hsurj z
    refine congrFun ((hx l).eq_zero (c l) (fun y => ψ (φ l y)) ⟨hψ.contMDiff.comp
      (h l).isLocalDiffeomorph.contMDiff, .of_compactSpace _, fun y => hψ.re_eq_zero _,
        fun g y => ?_⟩ fun i y => ?_) y
    · show ψ (φ l (g • y)) = _
      rw [(h l).map_smul, hψ.isTwisted]
    · have h1 := frameDeriv_eq_of_mfderiv ((h l).isLocalDiffeomorph.mdifferentiable (by simp) y)
        ((h l).mfderiv_eq i y) (hψ.contMDiff.mdifferentiableAt (by simp))
      have h2 := h0 i (φ l y)
      rwa [covDeriv, ← h1, hX] at h2
  · obtain ⟨ε, hε, δ, hδ, C, hC⟩ := exists_near_of_parts h hb hS hXl
      (α := {p : ℝ × ℝ // p.1 + 2 ≤ p.2}) (T := fun p => Icc p.1.1 p.1.2)
      (T' := fun p => Icc (p.1.1 + 1) (p.1.2 - 1)) (d := fun p t => min (t - p.1.1) (p.1.2 - t))
      (fun p => Icc_subset_Icc (by linarith) (by linarith))
      (fun p t ht => le_min (by linarith [ht.1]) (by linarith [ht.2])) fun l => by
        obtain ⟨ε, hε, δ, hδ, C, hC⟩ := (hx l).exists_near_Icc
        exact ⟨ε, hε, δ, hδ, C, fun B p => hC B _ _ p.2⟩
    exact ⟨ε, hε, δ, hδ, C, fun B a b hab => hC B ⟨(a, b), hab⟩⟩
  · obtain ⟨ε, hε, δ, hδ, C, hC⟩ := exists_near_of_parts h hb hS hXl (T := Ici)
      (T' := fun a => Ici (a + 1)) (d := fun a t => t - a)
      (fun a => Ici_subset_Ici.2 (by linarith))
      (fun a t ht => by linarith [show a + 1 ≤ t from ht]) fun l => (hx l).exists_near_Ici
    exact ⟨ε, hε, δ, hδ, C, hC⟩
  · obtain ⟨ε, hε, δ, hδ, C, hC⟩ := exists_near_of_parts h hb hS hXl (T := Iic)
      (T' := fun b => Iic (b - 1)) (d := fun b t => b - t)
      (fun b => Iic_subset_Iic.2 (by linarith))
      (fun b t ht => by linarith [show t ≤ b - 1 from ht]) fun l => (hx l).exists_near_Iic
    exact ⟨ε, hε, δ, hδ, C, hC⟩

end Union

end FurtherProofs.PropertyP
