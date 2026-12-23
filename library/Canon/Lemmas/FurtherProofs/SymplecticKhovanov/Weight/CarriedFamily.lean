/-
Tamed structures carried by a flow, and inserted in one another.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Deformation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ComplexStructure
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Motions

/-!
# Structures carried by a flow

A flow that preserves the Kähler form carries tamed structures to tamed ones.  The time may depend
on the point: the structure at a point is then the one that the flow carries there in the time that
belongs to this point.  If at each point one of two tamed families is the complex structure, then
the other ones form a tamed family.

## Main definitions

* `SeidelSmith.IsSymplecticFlow ι F`: a smooth flow that preserves the Kähler form.
* `SeidelSmith.carriedFamily F c K`: the family `K`, carried by the flow for the times `c`.
* `SeidelSmith.insertFamily J K`: the family `K`, inserted in the family `J`.

## Main results

* `SeidelSmith.IsSymplecticFlow.isTamedFamily_carriedFamily`: the carried family is tamed.
* `SeidelSmith.IsTamedFamily.reparam`: other parameters.
* `SeidelSmith.IsTamedFamily.insert`: the inserted family is tamed.
-/

open Set EmbeddedKahler HeegaardFloer HeegaardFloer.PathCoefficients Function FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]

/-- The derivative of the member `t` of the flow `F` at `x`, between the model spaces. -/
def flowDeriv (F : ℝ → M → M) (t : ℝ) (x : M) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (F t) x

/-- The maps `F t` are a smooth flow that preserves the Kähler form. -/
structure IsSymplecticFlow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (ι : M → E)
    (F : ℝ → M → M) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ (uncurry F)
  zero : ∀ x, F 0 x = x
  add : ∀ s t x, F (s + t) x = F s (F t x)
  inducedForm_eq : ∀ t x (v w : Fin d → ℂ),
    inducedForm ι (F t x) (flowDeriv F t x v) (flowDeriv F t x w) = inducedForm ι x v w

/-- The family `K`, carried by the flow `F`, to each point for the time that `c` assigns to it. -/
def carriedFamily (F : ℝ → M → M) (c : (ℝ × ℝ) × M → ℝ)
    (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M :=
  fun r s x => ((flowDeriv F (c ((r, s), x)) (F (-c ((r, s), x)) x)).comp
    ((K r s (F (-c ((r, s), x)) x) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp
      (flowDeriv F (-c ((r, s), x)) x)) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {f : M → M} {a b x₀ : M} {y : Fin d → ℂ}

/-- The derivative of a map in charts. -/
theorem fderiv_inCharts (hf : MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f)
    (hy : y ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) a).target)
    (hb : f ((extChartAt 𝓘(ℝ, Fin d → ℂ) a).symm y) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) b).source) :
    fderiv ℝ (fun y => extChartAt 𝓘(ℝ, Fin d → ℂ) b (f ((extChartAt 𝓘(ℝ, Fin d → ℂ) a).symm y))) y =
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) b)
        (f ((extChartAt 𝓘(ℝ, Fin d → ℂ) a).symm y)) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp
      ((mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f ((extChartAt 𝓘(ℝ, Fin d → ℂ) a).symm y) :
        (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) a).symm y :
          (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) a).symm y :=
    ((contMDiffOn_extChartAt_symm (n := ∞) a).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hy)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) b)
      (f ((extChartAt 𝓘(ℝ, Fin d → ℂ) a).symm y)) :=
    (contMDiffAt_extChartAt' (n := ∞)
      (by rwa [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)])).mdifferentiableAt (by simp)
  exact HasFDerivAt.fderiv (𝕜 := ℝ) (E := Fin d → ℂ) (F := Fin d → ℂ)
    (hasMFDerivAt_iff_hasFDerivAt.1 ((h2.hasMFDerivAt.comp
      ((extChartAt 𝓘(ℝ, Fin d → ℂ) a).symm y) (hf _).hasMFDerivAt).comp y h1.hasMFDerivAt))

namespace IsSymplecticFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : M → E} {F : ℝ → M → M}
  {c : (ℝ × ℝ) × M → ℝ} {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
  (hF : IsSymplecticFlow (d := d) ι F)

include hF

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]

theorem apply_neg (t : ℝ) (x : M) : F t (F (-t) x) = x := by
  rw [← hF.add, add_neg_cancel, hF.zero]

theorem contMDiff_apply (t : ℝ) : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (F t) :=
  hF.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

/-- The derivatives of the members are inverse to each other. -/
theorem flowDeriv_mul (t : ℝ) (x : M) :
    flowDeriv (d := d) F t (F (-t) x) * flowDeriv F (-t) x = 1 := by
  have h1 := mfderiv_comp x ((hF.contMDiff_apply t (F (-t) x)).mdifferentiableAt (by simp))
    ((hF.contMDiff_apply (-t) x).mdifferentiableAt (by simp))
  rw [show F t ∘ F (-t) = id from funext (hF.apply_neg t), mfderiv_id] at h1
  exact h1.symm

/-- Where the time is zero nothing changes. -/
theorem carriedFamily_of_eq_zero {r s : ℝ} {x : M} (h : c ((r, s), x) = 0) :
    carriedFamily F c K r s x = K r s x := by
  have h1 (x : M) : flowDeriv (d := d) F 0 x = 1 := by
    rw [flowDeriv, show F 0 = id from funext hF.zero]
    exact mfderiv_id
  have h2 (x' : M) (hx : x' = x) : (K r s x' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = K r s x := by
    subst hx
    rfl
  rw [carriedFamily, h, neg_zero, h1, h1]
  exact h2 _ (hF.zero x)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]

/-- The carried family is smooth. -/
theorem contDiffOn_coefficients_carriedFamily
    (hc : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, ℝ) ∞ c
      ((univ ×ˢ Icc (0 : ℝ) 1) ×ˢ univ))
    (hK : ∀ x₀, ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × (Fin d → ℂ)) => coefficients (K q.1) x₀ q.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target))) (x₀ : M) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × (ℝ × (Fin d → ℂ)) => coefficients (carriedFamily F c K q.1) x₀ q.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) := by
  intro q₀ hq₀
  set φ := extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ with hφ
  set S := (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ φ.target) with hS
  have hsym : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ φ.symm φ.target :=
    contMDiffOn_extChartAt_symm x₀
  let τ : ℝ × (ℝ × (Fin d → ℂ)) → ℝ := fun q => c ((q.1, q.2.1), φ.symm q.2.2)
  have hτ : ContDiffOn ℝ ∞ τ S := contMDiffOn_iff_contDiffOn.1 (hc.comp
    (ContMDiffOn.prodMk (ContDiff.contMDiff (by fun_prop)).contMDiffOn
      (hsym.comp (ContDiff.contMDiff (by fun_prop)).contMDiffOn fun q hq => hq.2.2))
        fun q hq => ⟨⟨mem_univ _, hq.2.1⟩, mem_univ _⟩)
  -- the coordinates at the point that is carried
  set x₁ := F (-τ q₀) (φ.symm q₀.2.2) with hx₁
  set φ₁ := extChartAt 𝓘(ℝ, Fin d → ℂ) x₁ with hφ₁
  have hx₁s : x₁ ∈ φ₁.source := mem_extChartAt_source x₁
  let G : ℝ × (Fin d → ℂ) → Fin d → ℂ := fun p => φ₁ (F (-p.1) (φ.symm p.2))
  let H : ℝ × (Fin d → ℂ) → Fin d → ℂ := fun p => φ (F p.1 (φ₁.symm p.2))
  have hp : ContDiffWithinAt ℝ ∞ (fun q => (τ q, q.2.2)) S q₀ :=
    (hτ q₀ hq₀).prodMk (by fun_prop)
  have hG : ContDiffAt ℝ ∞ G (τ q₀, q₀.2.2) := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ (fun p => φ.symm p.2)
        (τ q₀, q₀.2.2) := ContMDiffAt.comp (τ q₀, q₀.2.2)
      (hsym.contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hq₀.2.2))
      contDiff_snd.contMDiff.contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
        (fun p => F (-p.1) (φ.symm p.2)) (τ q₀, q₀.2.2) := ContMDiffAt.comp (τ q₀, q₀.2.2)
      (hF.contMDiff (-τ q₀, φ.symm q₀.2.2)) (contDiff_fst.neg.contMDiff.contMDiffAt.prodMk h1)
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (τ q₀, q₀.2.2)
      (contMDiffAt_extChartAt (x := x₁)) h2)
  have hGs : φ₁.symm (G (τ q₀, q₀.2.2)) = x₁ := φ₁.left_inv hx₁s
  have hH : ContDiffAt ℝ ∞ H (τ q₀, G (τ q₀, q₀.2.2)) := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ (fun p => φ₁.symm p.2)
        (τ q₀, G (τ q₀, q₀.2.2)) := ContMDiffAt.comp (τ q₀, G (τ q₀, q₀.2.2))
      ((contMDiffOn_extChartAt_symm x₁).contMDiffAt ((isOpen_extChartAt_target x₁).mem_nhds
        (φ₁.map_source hx₁s))) contDiff_snd.contMDiff.contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
        (fun p => F p.1 (φ₁.symm p.2)) (τ q₀, G (τ q₀, q₀.2.2)) :=
      ContMDiffAt.comp (τ q₀, G (τ q₀, q₀.2.2))
        (hF.contMDiff (τ q₀, φ₁.symm (G (τ q₀, q₀.2.2))))
        (contDiff_fst.contMDiff.contMDiffAt.prodMk h1)
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (τ q₀, G (τ q₀, q₀.2.2))
      (contMDiffAt_extChartAt' ?_) h2)
    change F (τ q₀) (φ₁.symm (G (τ q₀, q₀.2.2))) ∈ _
    rw [hGs, hx₁, hF.apply_neg, ← extChartAt_source 𝓘(ℝ, Fin d → ℂ)]
    exact φ.map_target hq₀.2.2
  have hG' : ContDiffWithinAt ℝ ∞ (fun q => fderiv ℝ (fun y => G (τ q, y)) q.2.2) S q₀ := by
    have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × (Fin d → ℂ) => fderiv ℝ (fun y => G (p.1, y)) p.2)
        (τ q₀, q₀.2.2) :=
      ContDiffAt.fderiv (n := ∞) (f := fun (p : ℝ × (Fin d → ℂ)) y => G (p.1, y)) (g := Prod.snd)
        (hG.comp ((τ q₀, q₀.2.2), q₀.2.2) (f := fun p => (p.1.1, p.2)) (by fun_prop)) (by fun_prop)
        le_rfl
    exact h1.comp_contDiffWithinAt q₀ hp
  have hH' : ContDiffWithinAt ℝ ∞ (fun q => fderiv ℝ (fun z => H (τ q, z)) (G (τ q, q.2.2)))
      S q₀ := by
    have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × (Fin d → ℂ) => fderiv ℝ (fun y => H (p.1, y)) (G p))
        (τ q₀, q₀.2.2) :=
      ContDiffAt.fderiv (n := ∞) (f := fun (p : ℝ × (Fin d → ℂ)) y => H (p.1, y)) (g := G)
        (hH.comp ((τ q₀, q₀.2.2), G (τ q₀, q₀.2.2)) (f := fun p => (p.1.1, p.2)) (by fun_prop)) hG
        le_rfl
    exact h1.comp_contDiffWithinAt q₀ hp
  have hnear : ∀ᶠ q in 𝓝[S] q₀, F (-τ q) (φ.symm q.2.2) ∈ φ₁.source := by
    have h1 : ContinuousWithinAt (fun q => φ.symm q.2.2) S q₀ :=
      (continuousOn_extChartAt_symm x₀).comp (f := fun q : ℝ × (ℝ × (Fin d → ℂ)) => q.2.2)
        (by fun_prop) (fun q hq => hq.2.2) q₀ hq₀
    have h2 : ContinuousWithinAt (fun q => F (-τ q) (φ.symm q.2.2)) S q₀ :=
      ContinuousAt.comp_continuousWithinAt (g := uncurry F) (f := fun q => (-τ q, φ.symm q.2.2))
        hF.contMDiff.continuous.continuousAt ((hτ q₀ hq₀).continuousWithinAt.neg.prodMk h1)
    exact h2 ((isOpen_extChartAt_source x₁).mem_nhds hx₁s)
  have hm : ContDiffWithinAt ℝ ∞
      (fun q => coefficients (K q.1) x₁ (q.2.1, G (τ q, q.2.2))) S q₀ := by
    refine ContDiffWithinAt.comp_of_preimage_mem_nhdsWithin (f := fun q =>
      ((q.1, (q.2.1, G (τ q, q.2.2))) : ℝ × (ℝ × (Fin d → ℂ)))) q₀
      (hK x₁ _ ⟨mem_univ _, hq₀.2.1, φ₁.map_source hx₁s⟩)
      (contDiffWithinAt_fst.prodMk ((by fun_prop : ContDiffWithinAt ℝ ∞ (fun q :
        ℝ × (ℝ × (Fin d → ℂ)) => q.2.1) S q₀).prodMk (hG.comp_contDiffWithinAt q₀ hp))) ?_
    filter_upwards [hnear, self_mem_nhdsWithin] with q hq hqS
    exact ⟨mem_univ _, hqS.2.1, φ₁.map_source hq⟩
  refine (hH'.clm_comp (hm.clm_comp hG')).congr_of_eventuallyEq_of_mem ?_ hq₀
  filter_upwards [hnear, self_mem_nhdsWithin] with q hq hqS
  have h1 : φ₁.symm (G (τ q, q.2.2)) = F (-τ q) (φ.symm q.2.2) := φ₁.left_inv hq
  have h2 := fderiv_inCharts ((hF.contMDiff_apply (-τ q)).mdifferentiable (by simp)) (a := x₀)
    (b := x₁) hqS.2.2 hq
  have h3 := fderiv_inCharts ((hF.contMDiff_apply (τ q)).mdifferentiable (by simp)) (a := x₁)
    (b := x₀) (y := G (τ q, q.2.2)) (φ₁.map_source hq) (by
      rw [← hφ₁, h1, hF.apply_neg]
      exact φ.map_target hqS.2.2)
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have h4 := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓘(ℝ, Fin d → ℂ))
    (φ₁.map_source hq)
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h4
  let D₀ : M → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ
  let D₁ : M → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ₁
  let C : M → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := K q.1 q.2.1
  let e₀ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ.symm q.2.2
  let e₁ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ₁.symm (G (τ q, q.2.2))
  have h5 : ∀ v, e₁ (D₁ (F (-τ q) (φ.symm q.2.2)) v) = v := fun v =>
    ((congrArg (fun m => e₁ (D₁ m v)) h1).symm).trans (ContinuousLinearMap.ext_iff.1 h4 v)
  refine ContinuousLinearMap.ext fun v => ?_
  have h6 : (fderiv ℝ (fun z => H (τ q, z)) (G (τ q, q.2.2))).comp ((coefficients (K q.1) x₁
      (q.2.1, G (τ q, q.2.2))).comp (fderiv ℝ (fun y => G (τ q, y)) q.2.2)) v =
      D₀ (F (τ q) (φ₁.symm (G (τ q, q.2.2)))) (flowDeriv F (τ q) (φ₁.symm (G (τ q, q.2.2))) (e₁ (D₁
        (φ₁.symm (G (τ q, q.2.2))) (C (φ₁.symm (G (τ q, q.2.2))) (e₁ (D₁
          (F (-τ q) (φ.symm q.2.2)) (flowDeriv F (-τ q) (φ.symm q.2.2) (e₀ v)))))))) :=
    congrArg₂ (fun (L L' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => L (coefficients (K q.1) x₁
      (q.2.1, G (τ q, q.2.2)) (L' v))) h3 h2
  rw [h6, h1, h5, h5, hF.apply_neg]
  rfl

/-- **Tamed families are carried to tamed families.** -/
theorem isTamedFamily_carriedFamily {C : Set M} (hK : IsTamedFamily ι C K)
    (hc : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, ℝ) ∞ c
      ((univ ×ˢ Icc (0 : ℝ) 1) ×ˢ univ))
    (hcC : ∀ q, ∀ x ∉ C, c (q, x) = 0) : IsTamedFamily ι C (carriedFamily F c K) := by
  have hco := hF.contDiffOn_coefficients_carriedFamily hc hK.contDiffOn
  have h1 (t : ℝ) (x : M) (v : Fin d → ℂ) :
      flowDeriv (d := d) F t (F (-t) x) (flowDeriv F (-t) x v) = v :=
    ContinuousLinearMap.ext_iff.1 (hF.flowDeriv_mul t x) v
  have h2 (t : ℝ) (x : M) (v : Fin d → ℂ) :
      flowDeriv (d := d) F (-t) x (flowDeriv F t (F (-t) x) v) = v := by
    have h := h1 (-t) (F (-t) x) v
    rwa [neg_neg, hF.apply_neg] at h
  refine ⟨hco, fun r => ⟨FloerAnalysis.isAlmostComplexPath_of_contDiffOn_coefficients
    (fun s hs x v => ?_) fun x₀ => (hco x₀).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun q hq => ⟨mem_univ r, hq⟩, fun s hs x v hv => ?_, fun s hs x hx => ?_⟩⟩
  · let A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := flowDeriv F (c ((r, s), x)) (F (-c ((r, s), x)) x)
    let J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := K r s (F (-c ((r, s), x)) x)
    have h3 : J (J (flowDeriv F (-c ((r, s), x)) x v)) = -flowDeriv F (-c ((r, s), x)) x v :=
      (hK.isTamedStructure r).isAlmostComplexPath.1 s hs _ _
    exact (congrArg (fun w => A (J w)) (h2 _ _ (J (flowDeriv F (-c ((r, s), x)) x v)))).trans
      ((congrArg A h3).trans ((map_neg A _).trans (congrArg Neg.neg (h1 _ _ v))))
  · have h3 := hF.inducedForm_eq (c ((r, s), x)) (F (-c ((r, s), x)) x)
      (flowDeriv F (-c ((r, s), x)) x v)
      (K r s (F (-c ((r, s), x)) x) (flowDeriv F (-c ((r, s), x)) x v))
    rw [hF.apply_neg, h1] at h3
    refine ((hK.isTamedStructure r).pos s hs _ _ fun h0 => hv ?_).trans_eq h3.symm
    rw [← h1 (c ((r, s), x)) x v, h0, map_zero]
  · exact (hF.carriedFamily_of_eq_zero (hcC _ x hx)).trans
      ((hK.isTamedStructure r).eq_complexStructure s hs x hx)

end IsSymplecticFlow

section Insert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
  {ι : M → E} {C : Set M} {J K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}

/-- Other parameters of a family. -/
theorem IsTamedFamily.reparam (hK : IsTamedFamily ι C K) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ Icc 0 1)) (hg : ContDiffOn ℝ ∞ g (univ ×ˢ Icc 0 1))
    (hgI : MapsTo g (univ ×ˢ Icc 0 1) (Icc 0 1)) :
    IsTamedFamily ι C fun r s => K (f (r, s)) (g (r, s)) := by
  have hco : ∀ x₀ : M, ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × (Fin d → ℂ)) =>
      coefficients (fun s => K (f (q.1, s)) (g (q.1, s))) x₀ q.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) := fun x₀ => by
    have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × (Fin d → ℂ)) => (q.1, q.2.1))
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) := by fun_prop
    have h2 : MapsTo (fun q : ℝ × (ℝ × (Fin d → ℂ)) => (q.1, q.2.1))
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target))
        (univ ×ˢ Icc (0 : ℝ) 1) := fun q hq => ⟨mem_univ _, hq.2.1⟩
    exact (hK.contDiffOn x₀).comp (f := fun q : ℝ × (ℝ × (Fin d → ℂ)) =>
      (f (q.1, q.2.1), (g (q.1, q.2.1), q.2.2))) ((hf.comp h1 h2).prodMk ((hg.comp h1 h2).prodMk
        (by fun_prop))) fun q hq => ⟨mem_univ _, hgI (h2 hq), hq.2.2⟩
  refine ⟨hco, fun r => ⟨isAlmostComplexPath_of_contDiffOn_coefficients (fun s hs x v => ?_)
    fun x₀ => (hco x₀).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun q hq => ⟨mem_univ r, hq⟩, fun s hs x v hv => ?_, fun s hs x hx => ?_⟩⟩
  · exact (hK.isTamedStructure _).isAlmostComplexPath.1 _ (hgI ⟨mem_univ r, hs⟩) x v
  · exact (hK.isTamedStructure _).pos _ (hgI ⟨mem_univ r, hs⟩) x v hv
  · exact (hK.isTamedStructure _).eq_complexStructure _ (hgI ⟨mem_univ r, hs⟩) x hx

/-- The family `K`, inserted in the family `J`. -/
def insertFamily (J K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) :
    ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M := fun r s x =>
  (endAt (J r) s x + endAt (K r) s x - endAt (complexStructurePath (d := d) M) s x :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
theorem insertFamily_of_right {r s : ℝ} {x : M}
    (h : K r s x = complexStructurePath (d := d) M s x) : insertFamily J K r s x = J r s x := by
  change endAt (J r) s x + endAt (K r) s x - endAt (complexStructurePath (d := d) M) s x = _
  rw [show endAt (K r) s x = endAt (complexStructurePath (d := d) M) s x from h]
  exact add_sub_cancel_right _ _

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
theorem insertFamily_of_left {r s : ℝ} {x : M}
    (h : J r s x = complexStructurePath (d := d) M s x) : insertFamily J K r s x = K r s x := by
  change endAt (J r) s x + endAt (K r) s x - endAt (complexStructurePath (d := d) M) s x = _
  rw [show endAt (J r) s x = endAt (complexStructurePath (d := d) M) s x from h]
  exact add_sub_cancel_left _ _

/-- **Insertion.** If at each point one of two tamed families is the complex structure, then the
other ones form a tamed family. -/
theorem IsTamedFamily.insert (hι : IsKahlerEmbedding (d := d) ι) (hJ : IsTamedFamily ι C J)
    (hK : IsTamedFamily ι C K)
    (h : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, J r s x = complexStructurePath (d := d) M s x ∨
      K r s x = complexStructurePath (d := d) M s x) :
    IsTamedFamily ι C (insertFamily J K) := by
  have hco : ∀ x₀ : M, ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × (Fin d → ℂ)) =>
      coefficients (insertFamily J K q.1) x₀ q.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) := fun x₀ => by
    have hI := ((isAlmostComplexPath_iff_contDiffOn_coefficients.1
      (isAlmostComplexPath_complexStructurePath hι)).2 x₀).comp (contDiff_snd (E := ℝ)).contDiffOn
        fun q (hq : q ∈ univ ×ˢ _) => hq.2
    refine (((hJ.contDiffOn x₀).add (hK.contDiffOn x₀)).sub hI).congr fun ⟨r, s, y⟩ hq => ?_
    obtain ⟨u, hu⟩ := exists_units_coefficients_eq (X := M) x₀ (y := y) hq.2.2
    have h1 (a b c : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : ↑u * (a + b - c) * ↑u⁻¹ =
        ↑u * a * ↑u⁻¹ + ↑u * b * ↑u⁻¹ - ↑u * c * ↑u⁻¹ := by
      simp only [mul_add, add_mul, mul_sub, sub_mul]
    exact (hu (insertFamily J K r) s).trans ((h1 _ _ _).trans (congrArg₂ (· - ·)
      (congrArg₂ (· + ·) (hu (J r) s).symm (hu (K r) s).symm) (hu (complexStructurePath M) s).symm))
  have h' : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, insertFamily J K r s x = J r s x ∨
      insertFamily J K r s x = K r s x := fun r s hs x =>
    (h r s hs x).symm.imp insertFamily_of_right insertFamily_of_left
  refine ⟨hco, fun r => ⟨isAlmostComplexPath_of_contDiffOn_coefficients (fun s hs x v => ?_)
    fun x₀ => (hco x₀).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun q hq => ⟨mem_univ r, hq⟩, fun s hs x v hv => ?_, fun s hs x hx => ?_⟩⟩
  · rcases h' r s hs x with h1 | h1 <;> rw [h1]
    exacts [(hJ.isTamedStructure r).isAlmostComplexPath.1 s hs x v,
      (hK.isTamedStructure r).isAlmostComplexPath.1 s hs x v]
  · rcases h' r s hs x with h1 | h1 <;> rw [h1]
    exacts [(hJ.isTamedStructure r).pos s hs x v hv, (hK.isTamedStructure r).pos s hs x v hv]
  · rcases h' r s hs x with h1 | h1 <;> rw [h1]
    exacts [(hJ.isTamedStructure r).eq_complexStructure s hs x hx,
      (hK.isTamedStructure r).eq_complexStructure s hs x hx]

end Insert

end SeidelSmith
