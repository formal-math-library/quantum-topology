/-
Finitely many null transports for all solutions between held ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.InstantonSlices
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.NullTransport
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SliceInsertion
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.TransportLimits
import Canon.Lemmas.FurtherProofs.PropertyP.Held.NearLimit
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.HeldGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.HeldSequence

/-!
# Common null transports

On the product of the line with a closed three-manifold the solutions between held ends at which a
section has a zero are compact modulo gauge transformations.  So finitely many transport functions
which are bounded by the curvature take all values at the zeros of the section on all solutions.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.convergesOn_sliceForm`: limits on the slices.
* `FurtherProofs.PropertyP.IsHeldEnd.exists_finset_isNullTransport`: the null transports.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Filter Manifold MeasureTheory FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- Gauge transforms on the slices of a product. -/
theorem IsProductPart.gaugeTransform_sliceForm (h : IsProductPart G f e univ τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) {w : M → ℍ[ℝ]} {t : ℝ} {y : N}
    (hw : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) w (j (t, y))) (A : Fin 4 → M → ℍ[ℝ]) (i : Fin 3) :
    gaugeTransform f (fun y => w (j (t, y))) (sliceForm R j A t) i y =
      sliceForm R j (gaugeTransform e w A) t i y := by
  have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) (fun p => w (j p)) (t, y) :=
    hw.comp (t, y) ((h.contMDiffAt (mem_univ _)).mdifferentiableAt (by simp))
  have h2 := h.gaugeTransform_productForm hf (p := (t, y)) (mem_univ _) hw A i.succ
  rw [gaugeTransform, frameDeriv_cylinderFrame_succ h1] at h2
  exact h2

/-- Limits modulo gauge transformations on the slices of a product. -/
theorem IsProductPart.convergesOn_sliceForm (h : IsProductPart G f e univ τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) {ν : Type*} {l : Filter ν} {A : ν → Fin 4 → M → ℍ[ℝ]}
    {B : Fin 4 → M → ℍ[ℝ]} (hAB : ConvergesOn e q l A B univ) (t : ℝ) :
    ConvergesOn f q l (fun n => sliceForm R j (A n) t) (sliceForm R j B t) univ := by
  intro L _ hLc ε hε
  have hj : ∀ y, ContMDiffAt J I ∞ (fun y => j (t, y)) y := fun y =>
    (h.contMDiffAt (p := (t, y)) (mem_univ _)).comp y (contMDiffAt_const.prodMk contMDiffAt_id)
  have hjc : Continuous fun y => j (t, y) := continuous_iff_continuousAt.2 fun y =>
    (hj y).continuousAt
  filter_upwards [hAB _ (subset_univ _) (hLc.image hjc) (ε / 2) (half_pos hε)] with n ⟨g, hg, hgL⟩
  refine ⟨fun y => g (j (t, y)), fun a y => ?_, fun y hy => ?_⟩
  · exact (congrArg g (h.smul a t y (mem_univ t))).trans (hg a _)
  · obtain ⟨h1, h2, h3⟩ := hgL _ (mem_image_of_mem _ hy)
    refine ⟨h1.comp y (hj y), h2, fun i => ?_⟩
    rw [h.gaugeTransform_sliceForm hf (h1.mdifferentiableAt (by simp))]
    have h4 : sliceForm R j (gaugeTransform e g (A n)) t i y - sliceForm R j B t i y =
        productForm R j (gaugeTransform e g (A n) - B) i.succ (t, y) := by
      simp [sliceForm, productForm, smul_sub, Finset.sum_sub_distrib]
    rw [h4]
    refine (PiLp.norm_apply_le (toForm (productForm R j (gaugeTransform e g (A n) - B)) (t, y))
      i.succ).trans ?_
    rw [h.norm_toForm_productForm, PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_iff.2 ⟨hε.le, ?_⟩
    refine (Finset.sum_le_card_nsmul _ _ ((ε / 2) ^ 2) fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h3 i) 2).trans_eq ?_
    simp
    ring

end Slice

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o o' : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {f' : OrientedFrame o'} [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N]
  [ConnectedSpace N]
  {G : Type*} [Group G] [Fintype G] [MulAction G N] {q : G → ℍ[ℝ]}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₄ ∞ e univ} {τ : M → ℝ}
  {R R' : N → Matrix (Fin 4) (Fin 4) ℝ} {j j' : OpenPartialHomeomorph (ℝ × N) M}
  {P : Perturbation (I := I) e q} {S : SliceTerm f.isFrame q} {S' : SliceTerm f'.isFrame q}
  {ρ ρ' : ℝ → ℝ} {A₀ : Fin 4 → M → ℍ[ℝ]} {γ γ' : Form N} {c d : ℝ}
  {ν : Type*} [Fintype ν] {y₀ : N} {Γ : ν → PathSystem f.toFun G y₀} {w : ν → N → ℝ} {χ : ℝ → ℝ}
  {O : Set M} {p : M → ℂ}

/-- **Common null transports**: at the zeros of a section on solutions between held ends, finitely
many functions which are bounded by the curvature take all values. -/
theorem IsHeldEnd.exists_finset_isNullTransport (h : IsProductPart G f.toFun e univ τ R j)
    (hE : IsHeldEnd P R j S ρ A₀ γ c) (h' : IsProductPart G f'.toFun e univ (fun x => -τ x) R' j')
    (hE' : IsHeldEnd P R' j' S' ρ' A₀ γ' c) (ht : IsTwist e q) (ht' : IsTwist f.toFun q)
    (ht'' : IsTwist f'.toFun q) (hd : 0 < d) (hl : HasFlatLevels f q d) (hl' : HasFlatLevels f' q d)
    (hc : HasCommutingHarmonicForms f q) (hc' : HasCommutingHarmonicForms f' q)
    (hγ : ∀ g, IsTwistedTest (𝓡 3) q g → (∀ i y, covDeriv f.toFun γ g i y = 0) → g = 0)
    (hγ' : ∀ g, IsTwistedTest (𝓡 3) q g → (∀ i y, covDeriv f'.toFun γ' g i y = 0) → g = 0)
    (hA₀ : IsConnection I q A₀) (hA₀b : ∃ b : ℝ, ∀ i x, ‖A₀ i x‖ ≤ b)
    (hi : Integrable (energyDensity he A₀) (frameVolume e)) (hcd : charge he A₀ ≤ d)
    (hcG : charge he A₀ < Nat.card G) (hch : charge he A₀ ≠ 0) (hw : IsTransportWeight Γ w)
    (hχ : χ 0 = 1)
    (hC : (h.sliceInsertion Unit Γ w χ O p).IsAdmissible (0 : Perturbation (I := I) e q))
    (hL : IsCompact {x | x ∈ O ∧ p x = 0}) (hp : ∀ x ∈ O, p x = 0 → τ x = 0) (h3 : 7 / 2 ≤ c)
    (hno : ∀ X, IsConnection I q X → ((∀ t, IsConstantAt R j X γ t) ∨
      ∀ t, IsConstantAt R' j' X γ' t) → ∀ y, j (0, y) ∈ O → p (j (0, y)) = 0 →
        transportSum q Γ w (sliceForm R j X 0) y ≠ 0) :
    ∃ F : Finset ((Fin 3 → N → ℍ[ℝ]) → N → ℍ[ℝ]), (∀ s ∈ F, IsNullTransport f.isFrame q y₀ s) ∧
      ∃ η > 0, ∀ A ∈ solutionsNear he (0 : Perturbation (I := I) e q) A₀, ∀ y, j (0, y) ∈ O →
        p (j (0, y)) = 0 → ‖transportSum q Γ w (sliceForm R j A 0) y‖ ≤ η →
          Submodule.span ℝ ((fun s : (Fin 3 → N → ℍ[ℝ]) → N → ℍ[ℝ] => s (sliceForm R j A 0) y) ''
            (F : Set _)) = ⊤ := by
  classical
  by_contra! hno'
  let S₀ := {s : (Fin 3 → N → ℍ[ℝ]) → N → ℍ[ℝ] // IsNullTransport f.isFrame q y₀ s}
  choose A hA y hyO hyp hy hspan using fun z : Finset S₀ × ℕ =>
    hno' (z.1.map (.subtype _)) (by simp +contextual) (1 / (z.2 + 1)) (by positivity)
  let l₀ : Filter (Finset S₀ × ℕ) := (atTop : Filter (Finset S₀)) ×ˢ (atTop : Filter ℕ)
  let l : Ultrafilter (Finset S₀ × ℕ) := Ultrafilter.of l₀
  have hl0 : (l : Filter (Finset S₀ × ℕ)) ≤ l₀ := Ultrafilter.of_le l₀
  have hl1 : Tendsto Prod.fst (l : Filter (Finset S₀ × ℕ)) atTop := tendsto_fst.mono_left hl0
  have hl2 : Tendsto Prod.snd (l : Filter (Finset S₀ × ℕ)) atTop := tendsto_snd.mono_left hl0
  have hA' : ∀ n, A n ∈ solutionsNear he ((0 : ℝ) • P) A₀ := fun n =>
    ⟨(hA n).1.congr (zero_smul ℝ (P.toFun (A n))), (hA n).2⟩
  have hval : ∀ {X : Fin 4 → M → ℍ[ℝ]} (y : N), IsConnection I q X →
      (h.sliceInsertion Unit Γ w χ O p).value q X (fun _ => j (0, y)) =
        fun _ => (transportSum q Γ w (sliceForm R j X 0) y, p (j (0, y))) := fun y hX =>
    funext fun _ => h.value_sliceInsertion O p hw hχ hX rfl
  obtain ⟨z, hz, hlim, hconv, -⟩ := hE.exists_limit (C := h.sliceInsertion Unit Γ w χ O p)
    (κ := fun _ => 0) (l := l) (A := A) (x := fun n _ => j (0, y n))
    h h' hE' ht ht' ht'' hd hl hl' hc hc' hγ hγ' hA₀ hA₀b hi hcd hcG hC (fun _ => hL)
    (fun _ x hx => by
      have h1 : |τ x| < 1 / 2 := hx
      linarith) (fun X hX hXc x hx h0 => by
      have h1 : p (x ()) = 0 := congrArg Prod.snd (congrFun h0 ())
      obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ (x ())))
      rw [hp _ (hx ()) h1] at hy
      have h2 : x = fun _ => j (0, y) := funext fun _ => hy.symm
      rw [h2, hval y hX] at h0
      exact hno X hX hXc y (hy ▸ hx ()) (hy ▸ h1) (congrArg Prod.fst (congrFun h0 ())))
    (fun _ => le_rfl) tendsto_const_nhds hA' (fun n _ => ⟨hyO n, hyp n⟩) (by
      simp only [hval _ (hA _).1.isConnection, hyp]
      refine tendsto_pi_nhds.2 fun _ => Tendsto.prodMk_nhds ?_ tendsto_const_nhds
      exact squeeze_zero_norm hy (tendsto_one_div_add_atTop_nhds_zero_nat.comp hl2))
  -- the limit
  obtain ⟨m, hm, hexp⟩ := exists_norm_sub_le_exp (he := he) h h' ht ht' ht'' hd hl hc hl' hc' hA₀
    hE.isConnection hE'.isConnection hE.eventually_isConstantAt hE'.eventually_isConstantAt hγ hγ'
  obtain ⟨g, hg, K, hK⟩ := hexp z.1 hz.1
  set B := gaugeTransform e g z.1
  have hB : IsSolution he (0 : Perturbation (I := I) e q) B := hz.1.1.gaugeTransform hg ht
  have hconv' : ConvergesOn e q l A B univ := hconv.gaugeTransform ht hg
  have hF : ∀ i x, selfDualCurvature he B i x = 0 := fun i x =>
    (add_zero _).symm.trans (hB.selfDualCurvature_add i x)
  have hlimB := h.tendsto_sub_of_norm_le_exp hm hK
  have hne : ∃ x i k, curvature he B i k x ≠ 0 := by
    by_contra! h1
    have h2 : ∀ x i k, curvature he z.1 i k x = 0 := fun x i k => by
      have h3 := h1 x i k
      rw [curvature_gaugeTransform he hg.1 (ne_zero_of_mem_gaugeGroup hg)
        fun i => (hz.1.1.isConnection i).1] at h3
      simpa [ne_zero_of_mem_gaugeGroup hg] using h3
    refine hch ?_
    rw [← hz.1.2.charge_eq h.isExhaustion hz.1.1.isConnection hA₀ hz.1.1.integrable hi]
    simp [charge, chargeDensity, h2]
  have hsl : ∀ {X : Fin 4 → M → ℍ[ℝ]}, IsConnection I q X →
      IsConnection (𝓡 3) q (sliceForm R j X 0) := fun hX =>
    ((h.isConnectionOver he ht ht' hX).isConnectionPath contDiff_id
      fun _ => mem_univ _).isConnection 0
  obtain ⟨y', hy'⟩ : ∃ y', Tendsto y l (𝓝 y') := by
    have h1 : z.2 () ∈ j.target := by
      rw [h.target_eq]
      exact mem_univ _
    have h2 := ((continuous_snd.continuousAt.comp (j.symm.continuousAt h1)).tendsto.comp (hlim ()))
    refine ⟨_, h2.congr fun n => ?_⟩
    simp [j.left_inv (h.mem_source (p := (0, y n)) (mem_univ _))]
  obtain ⟨i, k, y₁, hFs⟩ := h.exists_curvature_sliceForm_ne_zero ht ht' hB.isConnection hF hne 0
  obtain ⟨s, hs, hli⟩ := exists_isNullTransport ht' (hsl hB.isConnection)
    (h.isIrreducibleOn_sliceForm ht ht' hB.isConnection hF hA₀ hE.eventually_isConstantAt
      hlimB hγ 0) ⟨i, k, y₁, hFs⟩ y₀ y'
  have h1 := (h.convergesOn_sliceForm f.isFrame hconv' 0).eventually_linearIndependent f.isFrame ht'
    (fun n => hsl (hA n).1.isConnection) (hsl hB.isConnection)
    (fun k => (hs k).isTransportFunction) hy' hli
  obtain ⟨n, hn, hn'⟩ := (h1.and (hl1.eventually_ge_atTop
    (Finset.univ.image fun k => (⟨s k, hs k⟩ : S₀)))).exists
  refine hspan n (top_unique ?_)
  rw [← hn.span_eq_top_of_card_eq_finrank' (by simp [Quaternion.finrank_eq_four])]
  refine Submodule.span_mono (range_subset_iff.2 fun k => ⟨s k, ?_, rfl⟩)
  exact Finset.mem_coe.2 (Finset.mem_map.2 ⟨⟨s k, hs k⟩, hn' (Finset.mem_image_of_mem _
    (Finset.mem_univ k)), rfl⟩)

end FurtherProofs.PropertyP
