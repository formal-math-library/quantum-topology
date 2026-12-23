/-
Chains of the outer parts of discs of long necks over moving surfaces.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.InducedDiffeo
import Canon.Lemmas.FloerAnalysis.CONT.Family.Matching
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.PullbackBubbles
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckDiscFacts
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.MovingEnergy
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ConvergingChains
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MovingCount

/-!
# Chains over moving surfaces

Solutions over moving surfaces on the strip without boundedly many squares whose sides tend to zero,
with bounded area there and ends at the images of two generators, tend in windows of time to a chain
of discs over the limit surface when their paths tend to a path of the data.  Maps to the circle
turn as along that chain, and the chain meets a point near which the surfaces do not move at most as
often as the solutions.

## Main definitions

* `FurtherProofs.FloerNaturality.IsOuterStrip`: the solutions.

## Main results

* `FurtherProofs.FloerNaturality.exists_outer_chain`: the chain.
-/

open Filter Set Metric MeasureTheory Function HeegaardFloer HeegaardFloer.PathCoefficients
open HeegaardFloer.ModuliTransport SymmetricProductSpace FloerAnalysis FloerAnalysis.SymFamily
open FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The map `v` solves the equation of the path `F` on the strip without the open squares of half
side `δ` about the points `Z i`, with edges in `T₀` and `T₁`; outside the closed squares it has
repeated points at countably many places only and its area is at most `C`; its ends are `a` and
`b`. -/
structure IsOuterStrip {R : Type*} [TopologicalSpace R] [ChartedSpace ℂ R] [RiemannSurface R]
    [Nonempty R] {d : ℕ} (T₀ T₁ : Set (SymmetricProductSpace R d))
    (F : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace R d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : R => TangentSpace 𝓘(ℝ, ℂ) p)
    {ι : Type*} (Z : ι → ℝ × ℝ) (δ C : ℝ) (a b : SymmetricProductSpace R d)
    (v : ℝ × ℝ → SymmetricProductSpace R d) : Prop where
  exists_solution : ∃ O, Icc (0 : ℝ) 1 ×ˢ univ \ (⋃ i, ball (Z i) δ) ⊆ O ∧
    IsStripSolution T₀ T₁ (fun z => F z.1) O v
  countable : {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
    z ∉ ⋃ i, closedBall (Z i) δ ∧ ¬ (points (v z)).Nodup}.Countable
  area_le : ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ \ ⋃ i, closedBall (Z i) δ, ENNReal.ofReal
    (areaDensity g (v ∘ Complex.equivRealProdCLM) (Complex.equivRealProdCLM.symm z)) ≤
      ENNReal.ofReal C
  tendsto_bot : Tendsto v GLUB.stripBot (𝓝 a)
  tendsto_top : Tendsto v GLUB.stripTop (𝓝 b)

section Carried

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}

/-- Solutions are carried back by a diffeomorphism of symmetric products. -/
theorem isStripSolution_symm_comp
    (Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d)
    {F : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
    {T₀ T₁ : Set (SymmetricProductSpace S d)} {T₀' T₁' : Set (SymmetricProductSpace S' d)}
    (h₀ : MapsTo Φ.symm T₀' T₀) (h₁ : MapsTo Φ.symm T₁' T₁) {O : Set (ℝ × ℝ)}
    {v : ℝ × ℝ → SymmetricProductSpace S' d}
    (hv : IsStripSolution T₀' T₁' (fun z => F z.1) O v) :
    IsStripSolution T₀ T₁ (fun z => pullbackPath Φ F z.1) O (Φ.symm ∘ v) := by
  refine ⟨hv.isOpen, Φ.symm.contMDiff.comp_contMDiffOn hv.contMDiffOn, fun z hz => ?_,
    fun t ht => h₀ (hv.edge_zero t ht), fun t ht => h₁ (hv.edge_one t ht)⟩
  have hd := hv.mdifferentiableAt hz
  have hd' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) (Φ.symm ∘ v) z :=
    (Φ.symm.mdifferentiable (by simp) _).comp z hd
  have hder : ∀ ξ : ℝ × ℝ, mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ (Φ.symm (v z))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) (Φ.symm ∘ v) z ξ) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v z ξ := fun ξ => by
    have h := DFunLike.congr_fun (mfderiv_comp z (Φ.mdifferentiable (by simp) _) hd') ξ
    rw [show Φ ∘ Φ.symm ∘ v = v from funext fun z => Φ.apply_symm_apply (v z)] at h
    exact h.symm
  have hI := intertwines_pullbackPath Φ F z.1 (Φ.symm (v z))
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) (Φ.symm ∘ v) z (0, 1))
  have heq := hv.equation z hz
  rw [hder] at hI
  refine mfderiv_injective Φ (Φ.symm (v z)) ?_
  refine (map_add _ _ _).trans (Eq.trans ?_ (map_zero _).symm)
  refine (congrArg₂ (fun a b : Fin d → ℂ => a + b) (hder (1, 0)) (hI.trans ?_)).trans heq
  rw [Φ.apply_symm_apply]

end Carried

section Family

variable {D : PointedDiagram} {A : AnalyticData D} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {S : E → Type} [∀ a, TopologicalSpace (S a)] [∀ a, ChartedSpace ℂ (S a)]
  [∀ a, RiemannSurface (S a)] [∀ a, Nonempty (S a)]
  {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ),
    𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace (S a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : S a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {a₀ : E} {W : Set (SymmetricProductSpace D.Surface D.d)}
  (hF : IsTrivialisedFamily h Φ A.metric g' U a₀ W) (hWV : W ⊆ A.nearDiagonal)

include hF hWV

/-- On the images of the tori the identification is that of the surfaces. -/
theorem symm_apply_of_mem_torus {a : E} (ha : a ∈ U) {c : Fin D.d → Circle → D.Surface}
    (hc : torus (range ∘ c) ⊆ torus (range ∘ D.lower) ∪ torus (range ∘ D.upper))
    {z : SymmetricProductSpace (S a) D.d} (hz : z ∈ torus (range ∘ fun i => h a ∘ c i)) :
    (Φ a).symm z = (symmetricHomeomorph (h a)).symm z ∧
      (symmetricHomeomorph (h a)).symm z ∈ torus (range ∘ c) := by
  have h1 := D.mapsTo_push_symm (h a) c hz
  have h2 : (symmetricHomeomorph (h a)).symm z ∉ W := fun hW =>
    disjoint_left.1 A.disjoint_closure (subset_closure (hWV hW)) (hc h1)
  refine ⟨(Φ a).toEquiv.symm_apply_eq.2 ?_, h1⟩
  obtain ⟨p, hp⟩ := mk_surjective ((symmetricHomeomorph (h a)).symm z)
  rw [← hp] at h2 ⊢
  refine Eq.trans ?_ (hF.apply_of_notMem a ha p h2).symm
  rw [← (symmetricHomeomorph (h a)).apply_symm_apply z, ← hp]
  exact symmetricMap_mk _ _

variable {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {τ : ℕ → E}
  {F : ∀ n, EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (S (τ n)) D.d)}

/-- **Chains over moving surfaces.** -/
theorem exists_outer_chain (hJ₀ : A.IsPath J₀) (hτ : Tendsto τ atTop (𝓝 a₀)) (hτU : ∀ n, τ n ∈ U)
    (hac : ∀ n, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (F n))
    (hI : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ symmetricHomeomorph (h (τ n)) '' A.nearDiagonal,
      ∀ v : Fin D.d → ℂ, F n s x v = Complex.I • v)
    (hK : Tendsto (fun n => pullbackPath (Φ (τ n)) (F n)) atTop (𝓝 J₀)) {ι : Type*} [Finite ι]
    {Z : ℕ → ι → ℝ × ℝ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) {C : ℝ} {x y : D.Generator}
    {v : ∀ n, ℝ × ℝ → SymmetricProductSpace (S (τ n)) D.d}
    (hv : ∀ n, IsOuterStrip (torus (range ∘ fun i => h (τ n) ∘ D.upper i))
      (torus (range ∘ fun i => h (τ n) ∘ D.lower i)) (F n) (g' (τ n)) (Z n) (δ n) C
      (symmetricHomeomorph (h (τ n)) x.1) (symmetricHomeomorph (h (τ n)) y.1) (v n))
    {I : Type*} [Finite I] (w : I → C(SymmetricProductSpace D.Surface D.d, Circle))
    {G : ℕ → I → C(closedBall (0 : ℂ) 1, Circle)}
    (hG : ∀ n i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ j, δ n < dist z (Z n j)) →
      stripForm (G n i) z = w i ((symmetricHomeomorph (h (τ n))).symm (v n z)))
    (hGe : ∀ n i, G n i StripPath.bottomPoint = w i x.1 ∧ G n i StripPath.topPoint = w i y.1)
    {p₀ : D.Surface} {W₀ : Set D.Surface} (hW₀ : IsOpen W₀) (hW₀ne : W₀.Nonempty)
    (hW₀w : W₀ ⊆ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p₀)
    (hW₀V : ∀ q ∈ W₀, ∀ t : Fin D.d → D.Surface, (∃ i, t i = q) →
      SymmetricProductSpace.mk t ∈ A.nearDiagonal)
    (hhol : ∀ n, ∀ a ∈ W₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (h (τ n)).symm (h (τ n) a)) {k : ℕ}
    (hk : ∀ q ∈ W₀, ∀ᶠ n in atTop, {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
        z ∉ ⋃ i, closedBall (Z n i) (δ n) ∧ h (τ n) q ∈ points (v n z)}.Finite ∧
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
        z ∉ ⋃ i, closedBall (Z n i) (δ n) ∧ h (τ n) q ∈ points (v n z)}.ncard ≤ k) :
    ∃ (ψ : ℕ → ℕ) (m : ℕ) (p : Fin (m + 1) → D.Generator)
      (u : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (hu : ∀ j, IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (p j.castSucc).1 (p j.succ).1 (u j)),
      StrictMono ψ ∧ p 0 = x ∧ p (Fin.last m) = y ∧
      (∀ j, u j ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (p j.castSucc).1 (p j.succ).1 (Quot.mk _ ⟨u j, hu j⟩) ∧
        ∃ z z', u j z ≠ u j z') ∧
      (∀ N : Fin m → ℤ, (∀ j, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) p₀
        (Quot.mk _ ⟨u j, hu j⟩) (N j)) → ∑ j, N j ≤ (k : ℤ)) ∧
      ∀ᶠ n in atTop, ∀ i (Θ : C(closedBall (0 : ℂ) 1, ℝ))
        (Θ' : Fin m → C(closedBall (0 : ℂ) 1, ℝ)),
        (∀ z, Circle.exp (Θ z) = G (ψ n) i z) → (∀ j z, Circle.exp (Θ' j z) = w i (u j z)) →
        Θ StripPath.topPoint - Θ StripPath.bottomPoint =
          ∑ j, (Θ' j StripPath.topPoint - Θ' j StripPath.bottomPoint) := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  obtain ⟨-, ⟨-, -, hV, hdiag, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨N₀, e, T⟩ := A.exists_isStripTarget
  set K := fun n => pullbackPath (Φ (τ n)) (F n) with hKdef
  have hKac : ∀ n, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (K n) := fun n =>
    (isAlmostComplexPath_iff (intertwines_pullbackPath (Φ (τ n)) _)).1 (hac n)
  have himg : ∀ n, ∀ z ∈ A.nearDiagonal,
      Φ (τ n) z ∈ symmetricHomeomorph (h (τ n)) '' A.nearDiagonal := fun n z hz =>
    (hF.isInducedOff hWV (hτU n)).image_eq ▸ mem_image_of_mem _ hz
  have hKV : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ A.nearDiagonal, K n s x =
      pullbackPath (Φ (τ n)) (complexStructurePath (SymmetricProductSpace (S (τ n)) D.d)) s x := by
    refine fun n s hs x hx => ContinuousLinearMap.ext fun v => mfderiv_injective (Φ (τ n)) x ?_
    rw [hKdef, intertwines_pullbackPath, intertwines_pullbackPath]
    exact hI n s hs _ (himg n x hx) _
  obtain ⟨C', hC', hden⟩ := exists_eventually_sq_norm_fderiv_le hF hV hdiag hWV hJ₀ hτ hK
    (Eventually.of_forall hKac) (Eventually.of_forall hKV) T.contMDiff
  obtain ⟨L, hL⟩ := eventually_atTop.1 hden
  have hLt := tendsto_add_atTop_nat L
  -- the solutions, read over the limit surface
  set u' : ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d := fun n => (Φ (τ n)).symm ∘ v n with hu'
  have hΦu : ∀ n, Φ (τ n) ∘ u' n = v n := fun n => funext fun z => (Φ (τ n)).apply_symm_apply _
  choose O hO hsol using fun n => (hv n).exists_solution
  have hsol' : ∀ n, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (fun z => K n z.1) (O n) (u' n) := fun n =>
    isStripSolution_symm_comp (Φ (τ n))
      (fun z hz => by
        obtain ⟨h1, h2⟩ := symm_apply_of_mem_torus hF hWV (hτU n) subset_union_right hz
        exact h1 ▸ h2)
      (fun z hz => by
        obtain ⟨h1, h2⟩ := symm_apply_of_mem_torus hF hWV (hτU n) subset_union_left hz
        exact h1 ▸ h2) (hsol n)
  have hgen : ∀ n (a : D.Generator), (Φ (τ n)).symm (symmetricHomeomorph (h (τ n)) a.1) = a.1 :=
    fun n a => ((symm_apply_of_mem_torus hF hWV (hτU n) subset_union_left
      (D.mapsTo_push (h (τ n)) D.lower a.2.1)).1).trans (Homeomorph.symm_apply_apply _ _)
  have harea : ∀ n, ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ \ ⋃ i, closedBall (Z (n + L) i) (δ (n + L)),
      ENNReal.ofReal (‖fderiv ℝ (e ∘ u' (n + L)) z‖ ^ 2) ≤ ENNReal.ofReal (C' * C) := fun n => by
    have hmeas : MeasurableSet
        (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) \ ⋃ i, closedBall (Z (n + L) i) (δ (n + L))) :=
      (measurableSet_Ioo.prod MeasurableSet.univ).diff
        (isClosed_iUnion_of_finite fun i => isClosed_closedBall).measurableSet
    refine (setLIntegral_mono_ae' (g := fun z => ENNReal.ofReal C' * ENNReal.ofReal (areaDensity
      (g' (τ (n + L))) (v (n + L) ∘ Complex.equivRealProdCLM) (Complex.equivRealProdCLM.symm z)))
      hmeas ?_).trans ?_
    · filter_upwards [(hv (n + L)).countable.ae_notMem volume] with z hz hzΩ
      have hzO : z ∈ O (n + L) ∩ Ioo (0 : ℝ) 1 ×ˢ univ := ⟨hO _ ⟨⟨Ioo_subset_Icc_self hzΩ.1.1,
        mem_univ _⟩, fun h => hzΩ.2 (iUnion_mono (fun i => ball_subset_closedBall) h)⟩, hzΩ.1⟩
      have hzs : Complex.equivRealProdCLM (Complex.equivRealProdCLM.symm z) = z :=
        Complex.equivRealProdCLM.apply_symm_apply z
      have hre : (Complex.equivRealProdCLM.symm z).re = z.1 := congrArg Prod.fst hzs
      have key := hL (n + L) le_add_self (u' (n + L)) (Complex.equivRealProdCLM.symm z)
      rw [hzs, hΦu, hre] at key
      obtain ⟨h1, h2⟩ := key (Ioo_subset_Icc_self hzΩ.1.1) ((hsol' _).mdifferentiableAt hzO)
        (by
          by_contra hn
          refine hz ⟨hzΩ.1, hzΩ.2, ?_⟩
          rwa [← hΦu])
        ((hsol' _).equation z hzO)
      rw [← ENNReal.ofReal_mul hC']
      exact ENNReal.ofReal_le_ofReal h2
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hC']
      exact mul_le_mul_right (hv (n + L)).area_le _
  have hends : ∀ n, (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
      dist (e (u' n z)) (e x.1) < ε) ∧ ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R,
      dist (e (u' n z)) (e y.1) < ε := fun n =>
    Stab.exists_forall_dist_lt T.isClosedEmbedding.continuous
      (hgen n x ▸ ((Φ (τ n)).symm.continuous.tendsto _).comp (hv n).tendsto_bot)
      (hgen n y ▸ ((Φ (τ n)).symm.continuous.tendsto _).comp (hv n).tendsto_top)
  have hnear : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z,
      dist (e ((symmetricHomeomorph (h (τ n))).symm (v n z))) (e (u' n z)) < ε := fun ε hε => by
    filter_upwards [Metric.tendstoUniformly_iff.1
      (hF.tendstoUniformly_comparisonMap T.isClosedEmbedding.continuous hτ) ε hε] with n hn z
    have h1 := hn (u' n z)
    rw [dist_comm, comparisonMap] at h1
    rwa [← congrFun (hΦu n) z]
  obtain ⟨ψ, m, c, B, p, u, hu, hψ, hgap, hp0, hp1, hwin, hturn⟩ :=
    exists_turning_chain_of_tendsto hJ₀ (fun n => hKac (n + L)) (hK.comp hLt) T (hδ.comp hLt)
      (fun n => hO (n + L)) (fun n => hsol' (n + L)) harea (fun n => (hends (n + L)).1)
      (fun n => (hends (n + L)).2)
      (f := fun n z => (symmetricHomeomorph (h (τ (n + L)))).symm (v (n + L) z))
      (fun ε hε => hLt.eventually (hnear ε hε)) w (G := fun n => G (n + L)) (fun n => hG (n + L))
      fun n => hGe (n + L)
  refine ⟨fun n => ψ n + L, m, p, u, hu, fun a b hab => Nat.add_lt_add_right (hψ hab) L, hp0, hp1,
    fun j => ⟨(hwin j).1, (hwin j).2.1⟩, fun N hN => ?_, hturn⟩
  -- the crossings near a point that does not move
  have hψL : Tendsto (fun n => ψ n + L) atTop atTop := hLt.comp hψ.tendsto_atTop
  refine sum_multiplicity_le_of_markings hJ₀ T.isClosedEmbedding.isEmbedding.isInducing hW₀ hW₀ne
    hW₀w hW₀V (fun n => (h (τ (ψ n + L))).toHomeomorph) (Eventually.of_forall fun n => hhol _)
    (Z := fun n => Z (ψ n + L)) (δ := fun n => δ (ψ n + L)) (v := fun n => v (ψ n + L))
    (Eventually.of_forall fun n z hz hoff => ?_)
    (fun q hq => hψL.eventually (hk q hq)) hgap (fun j => (hwin j).2.2.1.finite)
    (fun j => (hwin j).1) (fun j => ?_) (fun j => (hwin j).2.2.2) hN
  · have hzO : z ∈ O (ψ n + L) ∩ Ioo (0 : ℝ) 1 ×ˢ univ := ⟨hO _ ⟨⟨Ioo_subset_Icc_self hz.1,
      mem_univ _⟩, fun h => hoff (iUnion_mono (fun i => ball_subset_closedBall) h)⟩, hz⟩
    refine ⟨(hsol _).mdifferentiableAt hzO, fun ⟨a, ha, q, hq, hqa⟩ => ?_⟩
    have heq := (hsol _).equation z hzO
    refine Eq.trans (congrArg₂ (fun a b : Fin D.d → ℂ => a + b) rfl ?_) heq
    refine (hI _ z.1 (Ioo_subset_Icc_self hz.1) _ ?_ _).symm
    obtain ⟨t, ht⟩ := mk_surjective ((symmetricHomeomorph (h (τ (ψ n + L)))).symm (v (ψ n + L) z))
    have hvt : v (ψ n + L) z = SymmetricProductSpace.mk fun i => h (τ (ψ n + L)) (t i) :=
      ((symmetricHomeomorph (h (τ (ψ n + L)))).apply_symm_apply _).symm.trans
        ((congrArg _ ht.symm).trans (symmetricMap_mk _ t))
    refine ⟨SymmetricProductSpace.mk t, hW₀V q hq t ?_, (symmetricMap_mk _ t).trans hvt.symm⟩
    obtain ⟨i, hi⟩ := mem_points_mk.1 (hvt ▸ ha)
    exact ⟨i, (h (τ (ψ n + L))).injective (hi.trans hqa.symm)⟩
  · have h1 := (hwin j).2.2.1.tendsto
    rw [Metric.tendstoLocallyUniformlyOn_iff] at h1 ⊢
    intro ε hε z hz
    obtain ⟨t, ht, hev⟩ := h1 (ε / 2) (half_pos hε) z hz
    refine ⟨t, ht, ?_⟩
    filter_upwards [hev, hψL.eventually (hnear (ε / 2) (half_pos hε))] with n hn hn' y hy
    have h2 := hn' (y.1, y.2 + c n j)
    rw [dist_comm] at h2
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hn y hy) h2).trans_eq (add_halves ε))

end Family

end FurtherProofs.FloerNaturality

end
