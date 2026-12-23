/-
The connected sum of a diagram with a torus, placed as a given stabilisation.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.Proofs.PlumbingSum
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.Proofs.SumSpheres
import Canon.Lemmas.Surface.TypeGenus

/-!
# Placing a connected sum in the manifold

Let a diagram of a based manifold be a stabilisation of another one, inside a ball which meets the
old surface in a holomorphic disc. Then the connected sum with a torus at the centre of the disc,
with a long neck, has analytic data and lies in the manifold as a diagram with the same bodies,
circles and basepoint: a stretched stabilisation.

## Main results

* `FurtherTheory.FloerNaturality.Placement.exists_moving_diffeomorph`: points of a disc.
* `FurtherTheory.FloerNaturality.Placement.eventually_exists_stretched`: the stabilisation.
-/

open Set Topology Function Metric Filter HeegaardFloer FloerAnalysis
  FloerAnalysis.StabilisationExample FloerTheory.StageEdges SymmetricProductSpace
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherTheory.FloerNaturality.Placement

/-- The centre of a disc goes to any of its points by a diffeomorphism supported in the disc. -/
theorem exists_moving_diffeomorph {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {z : OpenPartialHomeomorph S ℂ} (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
    {p : S} (hp : p ∈ z.symm '' ball 0 1) :
    ∃ m : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, m (z.symm 0) = p ∧ IsOrientationPreservingOn m univ ∧
      ∀ x ∉ z.symm '' ball 0 1, m x = x := by
  have := SmoothEmbedding.isManifold_real S
  obtain ⟨o, ho⟩ := Diag.exists_complexPositive_orientation S
  have hb : ball (0 : ℂ) 1 ⊆ z.target := ball_subset_closedBall.trans hz
  obtain ⟨m, hm, hmf, hmo, -⟩ := Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected
    (I := 𝓘(ℝ, ℂ)) (M := S) (by simp [Complex.finrank_real_complex])
    (z.symm.isOpen_image_of_subset_source isOpen_ball hb)
    (((convex_ball (0 : ℂ) 1).isPreconnected).image _ (z.continuousOn_symm.mono hb))
    (fun x _ => BoundarylessManifold.isInteriorPoint) (x := fun _ : Unit => z.symm 0)
    (y := fun _ => p) (injective_of_subsingleton _) (injective_of_subsingleton _)
    (fun _ => mem_image_of_mem _ (mem_ball_self one_pos)) fun _ => hp
  exact ⟨m, hm (), fun x _ => Surgery.det_mfderiv_pos_of_preserves ho ho (hmo o x), hmf⟩

variable {X : BasedThreeManifold} {D E : AnalyticDiagram X.orientation}
  {z : OpenPartialHomeomorph D.Surface ℂ}

attribute [local instance] TorusNeckSum.topology TorusNeckSum.chartedSpace
  TorusNeckSum.riemannSurface TorusNeckSum.nonempty

/-- **Stretched stabilisations.** A stabilisation of a diagram inside a ball which meets the surface
in a holomorphic disc is carried by the connected sum at the centre of the disc, for long necks. -/
theorem eventually_exists_stretched (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface)
    (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
    (hdisj : Disjoint (z.symm '' closedBall 0 1)
      ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint}))
    (hnear : ∀ p : Fin (D.genus + 1 - 1) → D.Surface,
      (∃ k, p k ∈ z.symm '' closedBall 0 1) → SymmetricProductSpace.mk p ∈ D.nearDiagonal)
    {J : D.StructurePath}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    (hrig : ∀ q ∈ crossingTuples D, IsRigid q) {p : D.Surface} (hp : p ∈ z.symm '' ball 0 1)
    {α β : Circle → E.Surface} {f : OpenPartialHomeomorph D.Surface E.Surface}
    (hf : IsTorusSum p α β f)
    (hl : range (range ∘ E.lower) = insert (range α) (range fun i => f '' range (D.lower i)))
    (hu : range (range ∘ E.upper) = insert (range β) (range fun i => f '' range (D.upper i)))
    (hw : f D.basepoint = E.basepoint)
    {c : OpenPartialHomeomorph X.carrier (EuclideanSpace ℝ (Fin 3))}
    (hcm : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X.carrier) (hc : closedBall 0 1 ⊆ c.target)
    (hcD : (c.symm '' closedBall 0 1) ∩ range D.inclusion =
      D.inclusion '' (z.symm '' closedBall 0 1))
    (hfc : ∀ x ∉ z.symm '' closedBall 0 1, E.inclusion (f x) = D.inclusion x)
    (hcE : ∀ q ∉ f '' (z.symm '' closedBall 0 1)ᶜ, E.inclusion q ∈ c.symm '' closedBall 0 1)
    (hL : E.lowerBody \ (c.symm '' closedBall 0 1) = D.lowerBody \ (c.symm '' closedBall 0 1))
    (hU : E.upperBody \ (c.symm '' closedBall 0 1) = D.upperBody \ (c.symm '' closedBall 0 1)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (D' : AnalyticDiagram X.orientation) (J' : D'.StructurePath),
      IsStretchedStabilisation (steepDatum hzm hz hdisj hnear hJ) ε D' J' ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk D'.nearDiagonal D'.metric J' ∧
      D'.lowerBody = E.lowerBody ∧ D'.upperBody = E.upperBody ∧
      (range fun i => range (D'.inclusion ∘ D'.lower i)) =
        (range fun i => range (E.inclusion ∘ E.lower i)) ∧
      (range fun i => range (D'.inclusion ∘ D'.upper i)) =
        (range fun i => range (E.inclusion ∘ E.upper i)) ∧
      D'.inclusion D'.basepoint = E.inclusion E.basepoint := by
  have hD := FloerTheory.GradingDefect.isOfType_surface D
  have := hD.compactSpace
  have hE := FloerTheory.GradingDefect.isOfType_surface E
  have := hE.compactSpace
  obtain ⟨m, hmp, hmo, hmf⟩ := exists_moving_diffeomorph hz hp
  have hfm := hf.diffeomorph_trans m hmo hmp
  filter_upwards [eventually_sphere_eq hrig hzm hz hdisj,
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16)] with ε hsph hε
  have hε' : ε ∈ Ioo (0 : ℝ) (1 / 4) := ⟨hε.1, hε.2.trans (by norm_num)⟩
  set N := torusNeckSum hzm hz ⟨ε, hε'⟩
  have h := N.isPlumbing
  have hS := isOfType_sum hD hzm hz ⟨hε.1, hε.2.le⟩ h
  have := hS.compactSpace
  obtain ⟨α₁, β₁, f₁, hf₁, hα₁, hβ₁, hf₁e⟩ := exists_isTorusSum hzm hz ⟨hε.1, hε.2.le⟩ h
  have hO : z.symm '' ball 0 1 ∈ 𝓝 (z.symm 0) :=
    (z.symm.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hz)).mem_nhds
      (mem_image_of_mem _ (mem_ball_self one_pos))
  obtain ⟨Φ, hΦo, hΦα, hΦβ, hΦ⟩ := hf₁.exists_diffeomorph hfm hO
  have hΦe : ∀ x ∉ z.symm '' ball 0 1, Φ (N.oldPart x) = f x := fun x hx => by
    have h1 : f₁ x = N.oldPart x := hf₁e fun hm => hx (image_mono (fun y hy =>
      mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hy).trans_lt (by
        have := hε.2
        linarith))) hm)
    rw [← h1, hΦ x hx]
    exact congrArg f (hmf x hx)
  obtain ⟨B, V, g, hns, hreg, hwB, hcl, hpath⟩ := exists_sumData hzm hz hdisj hnear hJ hε' hε.2.le h
  -- the circles
  have hd1 : ∀ x ∈ (⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint},
      x ∉ z.symm '' closedBall 0 1 := fun x hx hm => disjoint_left.1 hdisj hm hx
  have hd0 : ∀ x ∈ (⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint},
      x ∉ z.symm '' ball 0 1 := fun x hx hm => hd1 x hx (image_mono ball_subset_closedBall hm)
  have hrl : ∀ i, range (D.lower i) ⊆
      (⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint} := fun i x hx =>
    Or.inl (Or.inl (mem_iUnion.2 ⟨i, hx⟩))
  have hru : ∀ i, range (D.upper i) ⊆
      (⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint} := fun i x hx =>
    Or.inl (Or.inr (mem_iUnion.2 ⟨i, hx⟩))
  have hcirc : ∀ (a : Fin (D.genus + 1 - 1) → Circle → D.Surface) (δ : Circle → AngleTorus)
      (A : Set E.Surface), (∀ i, range (a i) ⊆
        (⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint}) →
      Φ '' (N.newPart '' range δ) = A →
      (range fun i => range (Φ ∘ sumCircles N.oldPart N.newPart a δ i)) =
        insert A (range fun i => f '' range (a i)) := fun a δ A ha hδ => by
    have h1 : (fun i => range (Φ ∘ sumCircles N.oldPart N.newPart a δ i)) =
        image Φ ∘ (range ∘ sumCircles N.oldPart N.newPart a δ) := funext fun i => range_comp _ _
    rw [h1, range_comp, range_comp_sumCircles, Fin.range_snoc, image_insert_eq, hδ, ← range_comp]
    congr 2
    funext i
    refine (image_image _ _ _).trans (image_congr fun x hx => hΦe x (hd0 x (ha i hx)))
  have hsrc₁ : ∀ x ∉ z.symm '' closedBall 0 1, x ∈ N.oldPart.source := fun x hx => by
    rw [h.1]
    exact fun hm => hx (image_mono (closedBall_subset_closedBall (by
      have := hε.2
      linarith)) hm)
  have hsrc₂ : ∀ y ∈ range newLower ∪ range newUpper, y ∈ N.newPart.source := fun y hy => by
    rw [h.2.1]
    exact fun hm => disjoint_left.1 disjoint_disc_circles (image_mono
      (closedBall_subset_closedBall (by
        have := hε.2
        linarith)) hm) hy
  obtain ⟨ho, ho'⟩ := contMDiffOn_omega_and_symm h.2.2.1
  obtain ⟨hn, hn'⟩ := contMDiffOn_omega_and_symm h.2.2.2.1
  have := SmoothEmbedding.isManifold_real D.Surface
  have := SmoothEmbedding.isManifold_real N.Sum
  have := SmoothEmbedding.isManifold_real AngleTorus
  have hemb : ∀ (a : Fin (D.genus + 1 - 1) → Circle → D.Surface) (δ : Circle → AngleTorus),
      (∀ i, range (a i) ⊆
        (⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint}) →
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i)) →
      range δ ⊆ range newLower ∪ range newUpper →
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ → ∀ i,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (sumCircles N.oldPart N.newPart a δ i) :=
    fun a δ ha ha' hδ hδ' i => by
    refine i.lastCases ?_ fun k => ?_
    · rw [sumCircles, Fin.snoc_last]
      exact MOV.isSmoothEmbedding_comp_of_source (Stab.contMDiffOn_real hn)
        (fun x hx => Stab.det_mfderiv_pos _ hn hn' hx) hδ' fun u => hsrc₂ _ (hδ (mem_range_self u))
    · rw [sumCircles, Fin.snoc_castSucc]
      exact MOV.isSmoothEmbedding_comp_of_source (Stab.contMDiffOn_real ho)
        (fun x hx => Stab.det_mfderiv_pos _ ho ho' hx) (ha' k) fun u =>
          hsrc₁ _ (hd1 _ (ha k (mem_range_self u)))
  have hlow := hcirc D.lower newLower _ hrl (by rw [← hα₁, hΦα])
  have hupp := hcirc D.upper newUpper _ hru (by rw [← hβ₁, hΦβ])
  have hbase : Φ (N.oldPart D.basepoint) = E.basepoint := (hΦe _ (hd0 _ (Or.inr rfl))).trans hw
  set a' := sumCircles N.oldPart N.newPart D.lower newLower with ha'
  set b' := sumCircles N.oldPart N.newPart D.upper newUpper with hb'
  have hdia := FloerTheory.GradingDefect.isComplexHeegaardDiagram_of_range_eq (D := E) (e := Φ)
    (g := D.genus + 1) (a := a') (b := b') (z := N.oldPart D.basepoint)
    (hE.genus_unique (hS.of_homeomorph Φ.toHomeomorph))
    (fun x => hΦo x (mem_univ x))
    (hemb _ _ hrl (fun i => (AnalyticBridge.pointed D i.pos).lower_isSmoothEmbedding i)
      subset_union_left (TorusCircles.isSmoothEmbedding_meridianCurve _ _))
    (hemb _ _ hru (fun i => (AnalyticBridge.pointed D i.pos).upper_isSmoothEmbedding i)
      subset_union_right (TorusCircles.isSmoothEmbedding_longitudeCurve _ _))
    (hlow.trans hl.symm) (hupp.trans hu.symm) hbase
  have himg : ∀ (a : Fin (D.genus + 1 - 1 + 1) → Circle → N.Sum)
      (a₁ : Fin (E.genus + 1 - 1) → Circle → E.Surface),
      (range fun i => range (Φ ∘ a i)) = range (range ∘ a₁) →
      (range fun i => range ((E.inclusion ∘ Φ) ∘ a i)) =
        range fun i => range (E.inclusion ∘ a₁ i) := fun a a₁ haa => by
    have h1 : (fun i => range ((E.inclusion ∘ Φ) ∘ a i)) =
        image E.inclusion ∘ fun i => range (Φ ∘ a i) := funext fun i => range_comp E.inclusion _
    have h2 : (fun i => range (E.inclusion ∘ a₁ i)) = image E.inclusion ∘ (range ∘ a₁) :=
      funext fun i => range_comp _ _
    rw [h1, h2, range_comp, range_comp, haa]
  let D' : AnalyticDiagram X.orientation :=
    { genus := D.genus + 1
      lowerBody := E.lowerBody
      upperBody := E.upperBody
      Surface := N.Sum
      inclusion := E.inclusion ∘ Φ
      lower := a'
      upper := b'
      basepoint := N.oldPart D.basepoint
      isDiagram := hdia
      sphere_eq_const := hsph h
      marked := B
      nearDiagonal := V
      metric := g
      exists_isNearlySymmetric := hns
      meetsEveryRegion := hreg
      basepoint_mem_marked := hwB
      disjoint_closure := hcl }
  refine ⟨D', steepPath hz closedBall_subset_target hε' h J, ⟨rfl, hε', Homeomorph.refl _, ?_⟩,
    hpath, rfl, rfl, ?_, ?_, congrArg E.inclusion hbase⟩
  · refine ⟨mdifferentiable_id, mdifferentiable_id, ⟨id, fun x => ?_, fun r _ x v => ?_⟩, ?_, ?_,
      rfl, c, hcm, hc, hcD, fun x hx => ?_, fun q hq => ?_, hL, hU⟩
    · obtain ⟨q, rfl⟩ := mk_surjective x
      exact ⟨q, Equiv.refl _, rfl, rfl⟩
    · have hid : ∀ (y : SymmetricProductSpace N.Sum (D.genus + 1)) (w : Fin (D.genus + 1) → ℂ),
          mfderiv 𝓘(ℝ, Fin (D.genus + 1) → ℂ) 𝓘(ℝ, Fin (D.genus + 1) → ℂ) id y w = w :=
        fun y w => DFunLike.congr_fun mfderiv_id w
      exact (hid x _).trans (congrArg (steepPath hz closedBall_subset_target hε' h J r x)
        (hid x v).symm)
    · exact (congrArg range (range_comp_sumCircles _ _ _ _)).trans (Fin.range_snoc _ _)
    · exact (congrArg range (range_comp_sumCircles _ _ _ _)).trans (Fin.range_snoc _ _)
    · refine (congrArg E.inclusion (hΦe x fun hm => hx ?_)).trans (hfc x hx)
      exact image_mono ball_subset_closedBall hm
    · refine hcE _ fun ⟨x, hx, hxq⟩ => hq ⟨x, hx, Φ.injective ?_⟩
      exact (hΦe x fun hm => hx (image_mono ball_subset_closedBall hm)).trans hxq
  · exact himg a' E.lower (hlow.trans hl.symm)
  · exact himg b' E.upper (hupp.trans hu.symm)

end FurtherTheory.FloerNaturality.Placement

end
