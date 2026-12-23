/-
Flat connections on the product of a torus and the plane without finitely many points.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.HalfSigns
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionNumber

/-!
# Flat connections on the product of a torus and a punctured plane

A flat connection on the product of a torus and the plane without finitely many points is determined
by signs around the points.  If it is trivial on the ends, then it is equivalent to the trivial
connection.

## Main results

* `FurtherProofs.PropertyP.isGaugeEquivalent_zero_of_continuous`: flat connections without signs.
* `FurtherProofs.PropertyP.isGaugeEquivalent_zero_of_isEndFrame`: trivial connections on the ends.
* `FurtherProofs.PropertyP.exists_filter_hasTrivialEnds_eq`: only one solution without insertions
  is trivial on the ends at the points.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- A continuous function which is equal to a smooth function up to sign is smooth. -/
theorem contMDiffAt_of_eq_or_eq_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : WithTop ℕ∞}
    {g u : M → V} {x : M} (hg : ContinuousAt g x) (h0 : g x ≠ 0) (hu : ContMDiffAt I 𝓘(ℝ, V) n u x)
    (h : ∀ᶠ y in 𝓝 x, g y = u y ∨ g y = -u y) : ContMDiffAt I 𝓘(ℝ, V) n g x := by
  have key {v : M → V} (hv : ContMDiffAt I 𝓘(ℝ, V) n v x) (hx : g x = v x)
      (h : ∀ᶠ y in 𝓝 x, g y = v y ∨ g y = -v y) : ContMDiffAt I 𝓘(ℝ, V) n g x := by
    refine hv.congr_of_eventuallyEq ?_
    have h1 : g x + v x ≠ 0 := by
      rw [← hx, ← two_smul ℝ]
      exact smul_ne_zero two_ne_zero h0
    filter_upwards [h, (hg.add hv.continuousAt).eventually_ne h1] with y h2 h3
    exact h2.resolve_right fun h4 => h3 (by rw [Pi.add_apply, h4, neg_add_cancel])
  rcases h.self_of_nhds with h1 | h1
  · exact key hu h1 h
  · exact key hu.neg h1 (h.mono fun y hy => by simpa [or_comm] using hy)

section Product

variable {P : Type} [TopologicalSpace P] [ChartedSpace ℂ P]
  {v : Fin 2 → (p : P) → TangentSpace 𝓘(ℝ, ℂ) p} [IsManifold 𝓘(ℝ, ℂ) ∞ P] [T2Space P]
  [SigmaCompactSpace P] {n : Fin 2 → ℤ} {hv : IsLocalFrameOn 𝓘(ℝ, ℂ) ℂ ∞ v univ}
  {A : Fin 4 → torusPiece n hv → ℍ[ℝ]} {w : torusPiece n hv → ℍ[ℝ]} {σ : P → ℤˣ}

/-- **A flat connection without signs** on the product of a torus and a surface is equivalent to the
trivial connection. -/
theorem isGaugeEquivalent_zero_of_continuous
    (hw : IsDoubleGauge (torusPiece n hv).frame pairTwist w A 0) (hwt : IsTwisted pairTwist w)
    (hwf : ∀ p, Continuous fun s => w (productPoint n hv (p, s)))
    (hσ : Continuous fun p => (σ p : ℤ) • w (productPoint n hv (p, 0))) :
    IsGaugeEquivalent (torusPiece n hv).frame pairTwist A 0 := by
  let g (x : torusPiece n hv) : ℍ[ℝ] := (σ (torusBase n hv x).1 : ℤ) • w x
  have hgw (x) : g x = w x ∨ g x = -w x := by
    rcases Int.units_eq_one_or (σ (torusBase n hv x).1) with h | h <;> simp [g, h]
  have hg0 (x) : g x ≠ 0 := fun h => by
    have h1 := hgw x
    rw [h, eq_comm, eq_comm (b := -w x), neg_eq_zero, or_self] at h1
    exact hw.ne_zero x h1
  have hgp (z : P × EuclideanSpace ℝ (Fin 2)) : g (productPoint n hv z) =
      (σ z.1 : ℤ) • w (productPoint n hv z) := by
    simp only [g, torusBase_productPoint]
    rfl
  have hp := isLocalDiffeomorph_productPoint n hv
  have hpc := hp.contMDiff.continuous
  have hgu (x) : ∃ u : torusPiece n hv → ℍ[ℝ], ContMDiffAt (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ u x ∧
      ∀ᶠ y in 𝓝 x, g y = u y ∨ g y = -u y := by
    obtain ⟨u, hu, hwu, -⟩ := hw.exists_contMDiffAt x
    refine ⟨u, hu, hwu.mono fun y hy => ?_⟩
    rcases hgw y with h1 | h1 <;> rcases hy with h2 | h2 <;> simp [h1, h2]
  have h1 : Continuous (g ∘ productPoint n hv) := by
    refine continuous_of_isSignChoice (fun z => hg0 _) (fun z => ?_) (fun p => ?_) (y₀ := 0) ?_
    · obtain ⟨u, hu, hgu⟩ := hgu (productPoint n hv z)
      refine isSignChoice_of_eventually (u := u ∘ productPoint n hv) ?_
        (hpc.continuousAt.eventually hgu)
      filter_upwards [hpc.continuousAt.eventually
        ((contMDiffAt_iff_contMDiffAt_nhds (n := 0) (by simp)).1 (hu.of_le bot_le))] with q hq
      exact hq.continuousAt.comp hpc.continuousAt
    · exact ((hwf p).const_smul (σ p : ℤ)).congr fun s => (hgp (p, s)).symm
    · exact hσ.congr fun p => (hgp (p, 0)).symm
  have h2 : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ g := fun x => by
    obtain ⟨u, hu, hgu⟩ := hgu x
    refine contMDiffAt_of_eq_or_eq_neg ?_ (hg0 x) hu hgu
    obtain ⟨z, rfl⟩ := surjective_productPoint n hv x
    rw [ContinuousAt, ← hp.isLocalHomeomorph.map_nhds_eq z, tendsto_map'_iff]
    exact h1.continuousAt
  have hg1 (x) : ‖g x‖ = 1 := by rcases hgw x with h | h <;> simp [h, hw.norm_eq_one]
  have hgt : IsTwisted pairTwist g := fun a x => by
    have h3 : torusBase n hv (a • x) = torusBase n hv x := RootData.base_smul a x
    simp only [g, h3, hwt a x, mul_smul_comm, smul_mul_assoc]
  refine ⟨g, ⟨h2, hg1, fun a x => ?_⟩, funext₂ fun i x => ?_⟩
  · rw [hgt, inv_mul_cancel_right₀ ((torusPiece n hv).isTwist.ne_zero a)]
  · refine (hw.eq_gaugeTransform (O := univ) ⟨isOpen_univ, hg1, h2.contMDiffOn, fun a _ _ _ =>
      hgt a _⟩ (fun y _ => (hgw y).imp Eq.symm fun h => ?_) i (mem_univ x)).symm
    rw [h, neg_neg]

end Product

variable {Z : PuncturedPlane 1} {n : Fin 2 → ℤ}

/-- **Flat connections which are trivial around the points** are equivalent to the trivial
connection. -/
theorem isGaugeEquivalent_zero_of_isEndFrame
    {A : Fin 4 → torusPiece n Z.isLocalFrameOn_frame → ℍ[ℝ]} (hA : IsConnection (𝓡 4) pairTwist A)
    (hF : ∀ i j x, curvature (torusPiece n Z.isLocalFrameOn_frame).isLocalFrameOn A i j x = 0)
    {b : Fin Z.card → ℝ × (Fin 3 → ℝ) → ℍ[ℝ]} (hb : ∀ l, (Z.innerEnd l).IsEndFrame A 1 (b l)) :
    IsGaugeEquivalent (torusPiece n Z.isLocalFrameOn_frame).frame pairTwist A 0 := by
  obtain ⟨w, hw, hwt, hwf⟩ := exists_isTwisted_isDoubleGauge_zero hA hF
  have : Subsingleton (rootsOfUnity 1 ℂ) := by
    rw [rootsOfUnity_one]
    infer_instance
  let _ := Fintype.ofFinite (rootsOfUnity 1 ℂ)
  obtain ⟨t, ht⟩ := RootSpace.exists_prod_sign (fun p => hw.ne_zero _)
    (PuncturedPlane.exists_isSignChoice_productPoint hw)
    fun _ => PuncturedPlane.exists_eventually_isSignChoice hA hwt hwf hb
  refine isGaugeEquivalent_zero_of_continuous (σ := fun p => t p.proj) hw hwt
    (fun p => (contDiffOn_univ.1 (hwf p).contDiffOn).continuous)
    (continuous_iff_continuousAt.2 fun p => ?_)
  obtain ⟨τ, g, hτ, hg⟩ := ht p
  have h1 := hτ 1
  rw [one_smul] at h1
  refine (h1.self_of_nhds.const_smul (g : ℤ)).congr (hg.mono fun q hq => ?_)
  have h2 : ∏ ζ : rootsOfUnity 1 ℂ, τ (ζ • q) = τ q := by
    rw [Fintype.prod_subsingleton _ 1, one_smul]
  show (g : ℤ) • (τ q : ℤ) • w (productPoint n Z.isLocalFrameOn_frame (q, 0)) =
    (t q.proj : ℤ) • w (productPoint n Z.isLocalFrameOn_frame (q, 0))
  rw [hq, h2, Units.val_mul, mul_smul]

section Solutions

variable [MeasurableSpace (torusHalf Z n).toPiece] [BorelSpace (torusHalf Z n).toPiece]
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i y => -slicesFrame 1 i y) univ}
  {ι ϑ Φ : Type*} [Fintype ϑ] [NormedAddCommGroup Φ]
  {C : Insertions (torusHalf Z n).toPiece.frame (Fin 2 → ℤˣ) ι ϑ Φ}

/-- **A solution without charge** which is trivial on the ends at the points is equivalent to the
trivial connection. -/
theorem isGaugeEquivalent_zero_of_mem_insertionsToward {x : Fin 3 → HalfTori 1 → ℍ[ℝ]}
    {z : (Fin 4 → (torusHalf Z n).toPiece → ℍ[ℝ]) × (ι → (torusHalf Z n).toPiece)}
    (hz : z ∈ insertionsToward (torusHalf Z n).toPiece.isLocalFrameOn
      (0 : Perturbation (I := 𝓡 4) _ pairTwist) hf (fun y => -slicesTurn n y) (torusHalf Z n).neck C
        x 0)
    (ht : HasTrivialEnds (torusHalf Z n).toPiece.frame pairTwist (torusHalf Z n).time z.1) :
    IsGaugeEquivalent (torusHalf Z n).toPiece.frame pairTwist z.1 0 := by
  have hA := hz.1.isConnection
  have hF := hz.1.curvature_eq_zero_of_charge hz.2.2.2.1
  obtain ⟨b, hb⟩ := exists_isEndFrame_one hA hF ht
  exact isGaugeEquivalent_zero_of_isEndFrame hA hF hb

variable [IsEmpty ι]

/-- **The trivial connection** is a solution. -/
theorem zero_mem_insertionsToward :
    (0, isEmptyElim) ∈ insertionsToward (torusHalf Z n).toPiece.isLocalFrameOn
      (0 : Perturbation (I := 𝓡 4) _ pairTwist) hf (fun y => -slicesTurn n y) (torusHalf Z n).neck C
        0 0 := by
  have h0 (R : HalfTori 1 → Matrix (Fin 4) (Fin 4) ℝ) (j) :
      productForm R j (0 : Fin 4 → (torusHalf Z n).toPiece → ℍ[ℝ]) = 0 := by
    ext1 i
    ext1 p
    simp [productForm]
  refine ⟨⟨isConnection_zero _, fun i x => ?_, ?_⟩, ⟨0, by simp⟩, fun ε hε => ⟨1, one_pos,
    fun t _ => ⟨⟨1, one_mem _, fun i y => ?_⟩, fun y => ?_⟩⟩, ?_, isEmptyElim, ?_⟩
  · have h2 : (0 : Perturbation (I := 𝓡 4) (torusHalf Z n).toPiece.frame pairTwist).toFun 0 i x =
      0 := rfl
    simp [selfDualCurvature, selfDual, curvature_zero, h2]
  · have h2 : energyDensity (torusHalf Z n).toPiece.isLocalFrameOn 0 = 0 :=
      funext fun x => by simp [energyDensity, curvature_zero]
    exact h2 ▸ MeasureTheory.integrable_zero _ _ _
  · rw [h0, gaugeTransform_one]
    simpa using hε.le
  · rw [h0]
    simpa [energyDensity, curvature_zero] using hε.le
  · simp [charge, chargeDensity, curvature_zero]
  · exact Subsingleton.elim _ _

open scoped Classical in
/-- **Only one solution is trivial on the ends at the points**, and its limit on the neck is the
trivial connection. -/
theorem exists_filter_hasTrivialEnds_eq [Fintype ι] {ϑ : Type} [Fintype ϑ]
    {C : Insertions (torusHalf Z n).toPiece.frame (Fin 2 → ℤˣ) ι ϑ ℂ} {m : ℝ}
    {x : (rootsOfUnity 1 ℂ → ℤˣ) → Fin 3 → HalfTori 1 → ℍ[ℝ]}
    {F : (rootsOfUnity 1 ℂ → ℤˣ) →
      Finset ((Fin 4 → (torusHalf Z n).toPiece → ℍ[ℝ]) × (ι → (torusHalf Z n).toPiece))}
    (hx : x 1 = 0)
    (hu : ∀ ε, ∃ u : rootsOfUnity 1 ℂ → (Fin 3 → ℝ) → ℍ[ℝ], ∀ ζ, IsSignedTurn (ε ζ) (u ζ) ∧
      ∀ i y, x ε i (Sheets.mk ζ (HalfTorus.mk y)) = (u ζ y)⁻¹ * fderiv ℝ (u ζ) y (Pi.single i 1))
    (hF : (torusHalf Z n).IsSolutionSystem hf (fun ε => -x ε) (fun _ => m) m 0 C F) :
    ∃ z, ∀ ε, {w ∈ F ε | HasTrivialEnds (torusHalf Z n).toPiece.frame pairTwist
      (torusHalf Z n).time w.1} = if ε = 1 then {z} else ∅ := by
  have : Subsingleton (rootsOfUnity 1 ℂ) := by
    rw [rootsOfUnity_one]
    infer_instance
  have hF' := fun ε => hF ε 0 (by simp)
  have h0 : (0, isEmptyElim) ∈ insertionsToward (torusHalf Z n).toPiece.isLocalFrameOn
      (0 : Perturbation (I := 𝓡 4) _ pairTwist) hf (fun y => -slicesTurn n y) (torusHalf Z n).neck C
        (-x 1) 0 := by
    rw [hx, neg_zero]
    exact zero_mem_insertionsToward
  obtain ⟨z, ⟨hz, ⟨g, hg, hgz⟩, -⟩, hz'⟩ := (hF' 1).2 _ h0
  refine ⟨z, fun ε => ?_⟩
  split_ifs with hε
  · subst hε
    ext w
    rw [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨h1, h2⟩ => hz' w ⟨h1, (isGaugeEquivalent_zero_of_mem_insertionsToward
      ((hF' 1).1 w h1) h2).symm, Subsingleton.elim _ _⟩, fun h => h ▸ ⟨hz, hgz ▸
        HasTrivialEnds.gaugeTransform ⟨1, 0, fun x _ => ⟨contMDiffAt_const, by simp, fun g => by
          simp⟩, ?_, 0, fun x _ => ?_⟩ (torusHalf Z n).contMDiff_time.continuous hg⟩⟩
    · rw [gaugeTransform_one]
      exact MeasureTheory.MemLp.zero
    · rw [gaugeTransform_one]
      exact (norm_zero (E := FormSpace)).le
  · refine Finset.filter_eq_empty_iff.2 fun w hw ht => hε ?_
    obtain ⟨u, hu⟩ := hu ε
    have := Fintype.ofFinite (rootsOfUnity 1 ℂ)
    have h1 := prod_sign_eq_one_of_mem_insertionsToward hu ((hF' ε).1 w hw) ht
    ext1 ζ
    rwa [Fintype.prod_subsingleton _ ζ] at h1

end Solutions

end FurtherProofs.PropertyP
