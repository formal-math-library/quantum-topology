/-
Families of almost complex structures from a path of a surface to a path of a nearby one.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Blend
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Pushed

/-!
# Transition paths

In a trivialised family of surfaces let `J₀` be a nearly symmetric path of the base `a₀`, and `B`
one of a nearby parameter `a`, pulled back to the base.  The blended paths for the parameters
between `a₀` and `a` lead from `J₀` to `B`.  If `a` tends to `a₀` and `B` to `J₀`, all of them tend
to `J₀`, uniformly along the way, and they are nearby paths.

## Main definitions

* `FurtherTheory.FloerNaturality.transitionPoint`: the parameters on the way.
* `FurtherTheory.FloerNaturality.transitionPath`: the paths on the way.

## Main results

* `FurtherTheory.FloerNaturality.transitionPath_zero`, `eventually_transitionPath_one`: the ends.
* `FurtherTheory.FloerNaturality.IsNearbyPaths.transition`: the transition paths are nearby paths.
* `FurtherTheory.FloerNaturality.eventually_contDiffOn_transitionPath`: they are smooth in time.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis SymmetricProductSpace

noncomputable section

namespace FurtherTheory.FloerNaturality

section Point

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι}

/-- The parameter between `a₀` and `a` at the time `t`. -/
def transitionPoint (a₀ a : E) (t : ℝ) : E :=
  a₀ + Real.smoothTransition t • (a - a₀)

theorem transitionPoint_zero (a₀ a : E) : transitionPoint a₀ a 0 = a₀ := by
  rw [transitionPoint, Real.smoothTransition.zero, zero_smul, add_zero]

theorem transitionPoint_one (a₀ a : E) : transitionPoint a₀ a 1 = a := by
  rw [transitionPoint, Real.smoothTransition.one, one_smul, add_sub_cancel]

theorem contDiff_transitionPoint (a₀ a : E) : ContDiff ℝ ∞ (transitionPoint a₀ a) :=
  contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)

/-- The parameters on the way tend to the base with the end. -/
theorem tendsto_transitionPoint {a₀ : E} {τ : ι → E} (hτ : Tendsto τ l (𝓝 a₀)) :
    Tendsto (fun q : ι × ℝ => transitionPoint a₀ (τ q.1) q.2) (l ×ˢ ⊤) (𝓝 a₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hτ ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) (hτ.comp tendsto_fst)
  rw [transitionPoint, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
    (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)

end Point

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : E → Type*}
  [∀ a, TopologicalSpace (R a)] [∀ a, ChartedSpace ℂ (R a)] [∀ a, RiemannSurface (R a)]
  [∀ a, Nonempty (R a)]
  (Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (R a) d)

/-- The complex structure of the surface `R a`, pulled back to the base. -/
def referencePath (a : E) : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) :=
  pullbackPath (Φ a) (complexStructurePath (SymmetricProductSpace (R a) d))

/-- The path at the time `t` on the way from `J₀` at the base `a₀` to `B` at the parameter `a`. -/
def transitionPath (a₀ : E)
    (J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (a : E)
    (B : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (t : ℝ) :
    EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) :=
  blendPath (Real.smoothTransition t) J₀ (referencePath Φ a₀) B (referencePath Φ a)
    (referencePath Φ (transitionPoint a₀ a t))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The pulled back complex structures are almost complex. -/
theorem isAlmostComplexPath_referencePath (a : E) :
    IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (referencePath Φ a) :=
  isAlmostComplexPath_of_intertwines (intertwines_pullbackPath (Φ a) _).symm
    ComplexStructurePath.isAlmostComplexPath_smul_I

variable {Φ} {a₀ a : E} {J₀ B : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- The way starts at `J₀`. -/
theorem transitionPath_zero (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J₀) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {x : SymmetricProductSpace S d}
    (hN : IsUnit (endAt J₀ s x + endAt (referencePath Φ a₀) s x)) :
    transitionPath Φ a₀ J₀ a B 0 s x = J₀ s x := by
  rw [transitionPath, Real.smoothTransition.zero, transitionPoint_zero]
  exact blendStructure_zero (R := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (ContinuousLinearMap.ext (hJ₀.1 s hs x))
    (ContinuousLinearMap.ext ((isAlmostComplexPath_referencePath Φ a₀).1 s hs x)) hN

/-- The way ends at `B`. -/
theorem transitionPath_one (hB : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) B) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {x : SymmetricProductSpace S d}
    (hN : IsUnit (endAt B s x + endAt (referencePath Φ a) s x)) :
    transitionPath Φ a₀ J₀ a B 1 s x = B s x := by
  rw [transitionPath, Real.smoothTransition.one, transitionPoint_one]
  exact blendStructure_one (R := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (ContinuousLinearMap.ext (hB.1 s hs x))
    (ContinuousLinearMap.ext ((isAlmostComplexPath_referencePath Φ a).1 s hs x)) hN

section Limit

variable [CompactSpace S] {h : ∀ a, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R a}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : R a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {W : Set (SymmetricProductSpace S d)} {ι : Type*} {l : Filter ι} {τ : ι → E}
  {B : ι → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  (hF : IsTrivialisedFamily h Φ g g' U a₀ W)
  (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J₀)
  (hN : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsUnit (endAt J₀ s x + endAt (referencePath Φ a₀) s x))
  (hτ : Tendsto τ l (𝓝 a₀)) (hB : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (B i))
  (hBlim : Tendsto B l (𝓝 J₀))

include hF

omit [CompactSpace S] in
/-- The pulled back complex structures are continuous in the parameter. -/
theorem tendsto_referencePath {κ : Type*} {k : Filter κ} {σ : κ → E} (hσ : Tendsto σ k (𝓝 a₀)) :
    Tendsto (fun i => referencePath Φ (σ i)) k (𝓝 (referencePath Φ a₀)) := by
  have h : ContinuousOn (referencePath Φ) U :=
    continuousOn_smoothFamily hF.isOpen_params hF.contDiffOn_pullback
  exact (h.continuousAt (hF.isOpen_params.mem_nhds hF.base_mem)).tendsto.comp hσ

include hJ₀ hN hτ hB hBlim

/-- The endomorphisms that define the transition paths are eventually invertible. -/
theorem eventually_isUnit_transition : ∀ᶠ i in l, ∀ t : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
    IsUnit (endAt (blendSum (Real.smoothTransition t) J₀ (referencePath Φ a₀) (B i)
      (referencePath Φ (τ i)) (referencePath Φ (transitionPoint a₀ (τ i) t))) s x) := by
  have : CompactSpace (SymmetricProductSpace S d) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have h := eventually_isUnit_blendSum (l := l ×ˢ (⊤ : Filter ℝ))
    (b := fun q => Real.smoothTransition q.2)
    (B := fun q => B q.1) (I₁ := fun q => referencePath Φ (τ q.1))
    (I := fun q => referencePath Φ (transitionPoint a₀ (τ q.1) q.2))
    (fun q => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    (contDiffOn_coefficients hJ₀.2)
    (contDiffOn_coefficients (isAlmostComplexPath_referencePath Φ a₀).2)
    (fun q => contDiffOn_coefficients (hB q.1).2)
    (fun q => contDiffOn_coefficients (isAlmostComplexPath_referencePath Φ _).2)
    (fun q => contDiffOn_coefficients (isAlmostComplexPath_referencePath Φ _).2)
    (hBlim.comp tendsto_fst) (tendsto_referencePath hF (hτ.comp tendsto_fst))
    (tendsto_referencePath hF (tendsto_transitionPoint hτ)) hN
  rw [← principal_univ] at h
  exact (eventually_prod_principal_iff.1 h).mono fun i hi t => hi t (mem_univ t)

/-- **The transition paths are smooth in time**, the time on the way included. -/
theorem eventually_contDiffOn_transitionPath : ∀ᶠ i in l,
    ∀ x₀ : SymmetricProductSpace S d, ContDiffOn ℝ ∞ (fun b : ℝ × (ℝ × (Fin d → ℂ)) =>
      coefficients (transitionPath Φ a₀ J₀ (τ i) (B i) b.1) x₀ b.2)
    (univ ×ˢ PathSpace.chartDomain (Fin d → ℂ) x₀) := by
  have hU := (tendsto_transitionPoint hτ).eventually (hF.isOpen_params.mem_nhds hF.base_mem)
  rw [← principal_univ] at hU
  filter_upwards [eventually_isUnit_transition hF hJ₀ hN hτ hB hBlim,
    eventually_prod_principal_iff.1 hU] with i hi hiU x₀
  have hR : ContDiffOn ℝ ∞
      (fun b : E × (ℝ × (Fin d → ℂ)) => coefficients (referencePath Φ b.1) x₀ b.2)
      (U ×ˢ PathSpace.chartDomain (Fin d → ℂ) x₀) := hF.contDiffOn_pullback x₀
  have hI : ContDiffOn ℝ ∞ (fun b : ℝ × (ℝ × (Fin d → ℂ)) =>
      coefficients (referencePath Φ (transitionPoint a₀ (τ i) b.1)) x₀ b.2)
      (univ ×ˢ PathSpace.chartDomain (Fin d → ℂ) x₀) :=
    hR.comp (f := fun b : ℝ × (ℝ × (Fin d → ℂ)) => (transitionPoint a₀ (τ i) b.1, b.2))
      (((contDiff_transitionPoint a₀ (τ i)).comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun b hb => ⟨hiU b.1 (mem_univ _), hb.2⟩
  have key := contDiffOn_coefficients_blendPath (c := Real.smoothTransition) (J₀ := J₀)
    (I₀ := referencePath Φ a₀) (B := B i) (I₁ := referencePath Φ (τ i)) (Λ := univ)
    (I := fun t => referencePath Φ (transitionPoint a₀ (τ i) t))
    Real.smoothTransition.contDiff.contDiffOn (contDiffOn_coefficients hJ₀.2 x₀)
    (contDiffOn_coefficients (isAlmostComplexPath_referencePath Φ _).2 x₀)
    (contDiffOn_coefficients (hB i).2 x₀)
    (contDiffOn_coefficients (isAlmostComplexPath_referencePath Φ _).2 x₀) hI fun t _ => hi t
  exact key

/-- The transition paths consist of almost complex structures. -/
theorem eventually_isAlmostComplexPath_transitionPath : ∀ᶠ i in l, ∀ t : ℝ,
    IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (transitionPath Φ a₀ J₀ (τ i) (B i) t) := by
  filter_upwards [eventually_isUnit_transition hF hJ₀ hN hτ hB hBlim,
    eventually_contDiffOn_transitionPath hF hJ₀ hN hτ hB hBlim] with i hi hs t
  refine isAlmostComplexPath_of_contDiffOn_coefficients (fun s hsI x v => ?_) fun x₀ => ?_
  swap
  · have h1 := (hs x₀).comp (s := PathSpace.chartDomain (Fin d → ℂ) x₀)
      (f := fun b : ℝ × (Fin d → ℂ) => (t, b)) (contDiff_prodMk_right t).contDiffOn
      fun b hb => ⟨mem_univ _, hb⟩
    exact h1
  exact ContinuousLinearMap.ext_iff.1 (endAt_blendPath_mul_self (ContinuousLinearMap.ext
    ((isAlmostComplexPath_referencePath Φ _).1 s hsI x)) (hi t s hsI x)) v

/-- Eventually the way ends at the given path. -/
theorem eventually_transitionPath_one : ∀ᶠ i in l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
    transitionPath Φ a₀ J₀ (τ i) (B i) 1 s x = B i s x := by
  filter_upwards [eventually_isUnit_transition hF hJ₀ hN hτ hB hBlim] with i hi s hs x
  refine transitionPath_one (hB i) hs ?_
  have h1 : IsUnit (blendDiff _ (endAt J₀ s x) (endAt (referencePath Φ a₀) s x) (endAt (B i) s x)
    (endAt (referencePath Φ (τ i)) s x) + _) := hi 1 s hs x
  rwa [Real.smoothTransition.one, transitionPoint_one, blendDiff, sub_self, zero_smul, one_smul,
    zero_add, sub_add_add_cancel] at h1

end Limit

variable {D : PointedDiagram} {A : AnalyticData D} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {R : E → Type} [∀ a, TopologicalSpace (R a)] [∀ a, ChartedSpace ℂ (R a)]
  [∀ a, RiemannSurface (R a)] [∀ a, Nonempty (R a)]
  {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ),
    𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace (R a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : R a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {a₀ : E} {W : Set (SymmetricProductSpace D.Surface D.d)} {ι : Type*} {l : Filter ι}
  {τ : ι → E} {B : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **The transition paths are nearby paths**, uniformly along the way. -/
theorem IsNearbyPaths.transition (hF : IsTrivialisedFamily h Φ A.metric g' U a₀ W)
    (hWV : W ⊆ A.nearDiagonal)
    (h₀ : referencePath Φ a₀ = complexStructurePath (SymmetricProductSpace D.Surface D.d))
    (hJ₀ : A.IsPath J₀) (hτ : Tendsto τ l (𝓝 a₀))
    (hB : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (B i))
    (hBV : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ A.nearDiagonal, B i s x = referencePath Φ (τ i) s x)
    (hBlim : Tendsto B l (𝓝 J₀)) :
    IsNearbyPaths A Φ (fun q : ι × ℝ => transitionPoint a₀ (τ q.1) q.2)
      (fun q => transitionPath Φ a₀ J₀ (τ q.1) (B q.1) q.2) a₀ J₀ (l ×ˢ ⊤) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨-, ⟨-, -, hV, hdiag, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  have hN : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsUnit (endAt J₀ s x + endAt (referencePath Φ a₀) s x) :=
    fun s hs x => h₀ ▸ isUnit_add_complexStructure hdiag hg hJ₀ hs x
  have hac := eventually_isAlmostComplexPath_transitionPath hF hJ₀.1 hN hτ hB hBlim
  refine .of_eq_pullback hF hWV hJ₀ (tendsto_transitionPoint hτ) ?_ ?_ ?_
  · exact tendsto_blendPath (b := fun q : ι × ℝ => Real.smoothTransition q.2)
      (B := fun q => B q.1) (I₁ := fun q => referencePath Φ (τ q.1))
      (I := fun q => referencePath Φ (transitionPoint a₀ (τ q.1) q.2))
      (fun q => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
      (contDiffOn_coefficients hJ₀.1.2)
      (contDiffOn_coefficients (isAlmostComplexPath_referencePath Φ a₀).2)
      (fun q => contDiffOn_coefficients (hB q.1).2)
      (fun q => contDiffOn_coefficients (isAlmostComplexPath_referencePath Φ _).2)
      (fun q => contDiffOn_coefficients (isAlmostComplexPath_referencePath Φ _).2)
      (hBlim.comp tendsto_fst) (tendsto_referencePath hF (hτ.comp tendsto_fst))
      (tendsto_referencePath hF (tendsto_transitionPoint hτ)) hN
      (fun s hs x => ContinuousLinearMap.ext (hJ₀.1.1 s hs x))
      fun s hs x => ContinuousLinearMap.ext ((isAlmostComplexPath_referencePath Φ a₀).1 s hs x)
  · rw [← principal_univ]
    exact eventually_prod_principal_iff.2 (hac.mono fun i hi t _ => hi t)
  · have hu := eventually_isUnit_transition hF hJ₀.1 hN hτ hB hBlim
    rw [← principal_univ]
    refine eventually_prod_principal_iff.2 (hu.mono fun i hi t _ s hs x hx => ?_)
    have h1 : endAt J₀ s x = endAt (referencePath Φ a₀) s x := by
      rw [h₀]
      exact ContinuousLinearMap.ext (hJ₀.2.1 s hs x hx)
    have h2 : endAt (B i) s x = endAt (referencePath Φ (τ i)) s x := hBV i s hs x hx
    refine blendStructure_of_eq (R := (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)) h1 h2 ?_
    have h3 : IsUnit (blendDiff _ (endAt J₀ s x) (endAt (referencePath Φ a₀) s x) (endAt (B i) s x)
      (endAt (referencePath Φ (τ i)) s x) + _) := hi t s hs x
    rwa [h1, h2, blendDiff, sub_self, sub_self, smul_zero, smul_zero, add_zero, zero_add] at h3

end FurtherTheory.FloerNaturality
