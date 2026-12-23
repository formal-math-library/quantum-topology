/-
Surfaces whose circles bound disjoint discs in two handlebodies are pointed Heegaard diagrams.
-/
import Canon.Lemmas.Checks.Heegaard.Transverse
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.MOV.AdmissibleIsotopy
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Lemmas.Manifold3.DiagramTransport
import Canon.Lemmas.Manifold3.PointedDiagramCongr
import Canon.Published2.EmbeddedDiagram
import Canon.Published2.HeegaardDiagram.Embedded

/-!
# Embedded Heegaard diagrams of links are embedded Heegaard diagrams

An embedded Heegaard diagram of a link is given by an embedded surface with circles that bound
disjoint smooth discs in the two handlebodies. Without the link it is a pointed Heegaard diagram of
the three-manifold, in general position on an embedded Riemann surface.

## Main results

* `Published2.EmbeddedDiagram.isComplexHeegaardDiagram_of_boundDisjointDiscsIn`
* `Published2.EmbeddedDiagram.IsEmbeddedDiagram.exists_embeddedDiagram`
-/

open Function HeegaardFloer Manifold3 Metric Set Topology
open FloerAnalysis
open scoped ContDiff Manifold

namespace Published2.EmbeddedDiagram

open BoundingDiscs

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

section Velocity

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : S → M}

/-- The velocity of a circle carried from a surface into a manifold. -/
theorem deriv_comp_circle (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) {c : Circle → S}
    (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (s : Circle) :
    deriv (fun θ => chartAt (EuclideanSpace ℝ (Fin 3)) (ι (c s)) (ι (c (s * Circle.exp θ)))) 0 =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι (c s) (velocity c s) := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun θ : ℝ => s * Circle.exp θ) :=
    contMDiff_const.mul contMDiff_circleExp
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => c (s * Circle.exp θ)) 0 :=
    (hc.comp h1).mdifferentiable (by simp) 0
  have h3 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun θ => ι (c (s * Circle.exp θ))) 0 :=
    (hι.comp (hc.comp h1)).mdifferentiable (by simp) 0
  have h4 : velocity c s =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => c (s * Circle.exp θ)) 0 (1 : ℝ) := by
    rw [h2.mfderiv]
    simp [velocity, writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
    rfl
  have h5 : deriv (fun θ => chartAt (EuclideanSpace ℝ (Fin 3)) (ι (c s))
      (ι (c (s * Circle.exp θ)))) 0 =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun θ => ι (c (s * Circle.exp θ))) 0 (1 : ℝ) := by
    rw [h3.mfderiv]
    simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
    rfl
  have h6 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓡 3) (g := ι)
    (f := fun θ : ℝ => c (s * Circle.exp θ)) 0 (hι.mdifferentiable (by simp) _) h2
  rw [Circle.exp_zero, mul_one] at h6
  rw [h5, h4]
  exact congrArg (fun L => L (1 : ℝ)) h6

/-- An injective linear map carries two complex numbers that are independent over the reals to
independent vectors. -/
theorem linearIndependent_apply_of_im_ne_zero {T : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hT : Injective T) {u v : ℂ} (h : ((starRingEnd ℂ) u * v).im ≠ 0) :
    LinearIndependent ℝ ![T u, T v] := by
  refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
  have h0 : x • u + y • v = 0 := hT (by rwa [map_add, map_smul, map_smul, map_zero])
  have h1 : x * u.re + y * v.re = 0 := by simpa using congrArg Complex.re h0
  have h2 : x * u.im + y * v.im = 0 := by simpa using congrArg Complex.im h0
  have h3 : ((starRingEnd ℂ) u * v).im = u.re * v.im - u.im * v.re := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [h3] at h
  constructor
  · refine (mul_eq_zero.1 (?_ : x * (u.re * v.im - u.im * v.re) = 0)).resolve_right h
    linear_combination v.im * h1 - v.re * h2
  · refine (mul_eq_zero.1 (?_ : y * (u.re * v.im - u.im * v.re) = 0)).resolve_right h
    linear_combination u.re * h2 - u.im * h1

/-- Circles of a surface that meet transversally still do so in the manifold. -/
theorem linearIndependent_comp_circle (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x)) {a b : Circle → S}
    (ha : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ a) (hb : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ b) {s t : Circle}
    (hab : a s = b t) (hv : ((starRingEnd ℂ) (velocity a s) * velocity b t).im ≠ 0) :
    LinearIndependent ℝ
      ![deriv (fun θ => chartAt (EuclideanSpace ℝ (Fin 3)) (ι (a s)) (ι (a (s * Circle.exp θ)))) 0,
        deriv (fun θ => chartAt (EuclideanSpace ℝ (Fin 3)) (ι (a s))
          (ι (b (t * Circle.exp θ)))) 0] := by
  have h1 := deriv_comp_circle hι ha s
  have h2 := deriv_comp_circle hι hb t
  rw [← hab] at h2
  rw [h1, h2]
  exact linearIndependent_apply_of_im_ne_zero (hinj (a s)) hv

end Velocity

/-- A circle that bounds a smooth disc on one side of a surface bounds an embedded disc there,
whose rim is parametrised by the circle. -/
theorem exists_disc_of_isSmoothDisc [T2Space M] {A B Δ : Set M} {c : Circle → M}
    (hc : IsEmbedding c) (hcB : range c ⊆ A ∩ B) (h : IsSmoothDisc Δ (range c))
    (hΔ : Δ \ range c ⊆ A \ B) :
    ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ A ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ B ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = c u := by
  obtain ⟨f, ⟨U, -, hU, hf⟩, hinj, -, rfl, hr⟩ := h
  have hF : IsEmbedding fun z : closedBall (0 : ℂ) 1 => f z :=
    ((hf.continuousOn.mono hU).domRestrict.isClosedEmbedding hinj.injective).isEmbedding
  have hu (u : Circle) : (u : ℂ) ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall u.2
  have he : IsEmbedding fun u : Circle => f u := by
    have h1 : Continuous fun u : Circle => (u : ℂ) := continuous_subtype_val
    exact ((hf.continuousOn.comp_continuous h1 fun u => hU (hu u)).isClosedEmbedding
      fun u v huv => Circle.coe_injective (hinj (hu u) (hu v) huv)).isEmbedding
  have hre : range c = range fun u : Circle => f u := by
    rw [← hr]
    ext y
    exact ⟨fun ⟨z, hz, hy⟩ => ⟨⟨z, hz⟩, hy⟩, fun ⟨u, hy⟩ => ⟨u, u.2, hy⟩⟩
  have hmem (z : closedBall (0 : ℂ) 1) : f z ∈ range c ↔ ‖(z : ℂ)‖ = 1 := by
    rw [← hr, hinj.mem_image_iff sphere_subset_closedBall z.2, mem_sphere_zero_iff_norm]
  obtain ⟨F, hF', hrF, hFz, hFu⟩ := exists_disc_of_range_eq he hc hre hF
    fun z u hz => congrArg f hz
  refine ⟨F, hF', ?_, fun z => ?_, hFu⟩
  · rw [hrF]
    rintro _ ⟨z, rfl⟩
    by_cases hz : f z ∈ range c
    exacts [(hcB hz).1, (hΔ ⟨mem_image_of_mem f z.2, hz⟩).1]
  · obtain ⟨z', hz', hn⟩ := hFz z
    rw [hz', ← hn, ← hmem]
    exact ⟨fun hB => by_contra fun hz => (hΔ ⟨mem_image_of_mem f z'.2, hz⟩).2 hB,
      fun hz => (hcB hz).2⟩

/-- Curves that bound disjoint discs in a set bound disjoint discs in every larger set. -/
theorem _root_.Published2.BoundingDiscs.BoundDisjointDiscsIn.mono {κ : Type*} {U V : Set M}
    {C : κ → Set M} (h : BoundDisjointDiscsIn U C) (hUV : U ⊆ V) : BoundDisjointDiscsIn V C :=
  let ⟨Δ, hΔ, hd⟩ := h
  ⟨Δ, fun i => ⟨(hΔ i).1, (hΔ i).2.trans hUV⟩, hd⟩

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {D : PointedDiagram}
  {H₁ H₂ : Set M} {ι : D.Surface → M}

/-- A pointed diagram on an embedded Riemann surface whose circles bound disjoint smooth discs in
the two handlebodies is a pointed Heegaard diagram of the manifold in general position. -/
theorem isComplexHeegaardDiagram_of_boundDisjointDiscsIn
    (hs : IsSurfaceComplexStructure o D.genus H₁ H₂ ι)
    (hl : BoundDisjointDiscsIn (H₁ \ H₂) fun i => range (ι ∘ D.lower i))
    (hu : BoundDisjointDiscsIn (H₂ \ H₁) fun i => range (ι ∘ D.upper i)) :
    IsComplexHeegaardDiagram o D.genus D.k H₁ H₂
      (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι := by
  have hei := hs.isEmbedding
  have hsmooth {c : Circle → D.Surface} (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) :
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (ι ∘ c) := by
    obtain ⟨h1, h2, h3⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hc
    refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
      ⟨hs.contMDiff.comp h1, hei.injective.comp h2, fun u => ?_⟩
    rw [mfderiv_comp u (hs.contMDiff.mdifferentiable (by simp) _)
      (h1.mdifferentiable (by simp) _)]
    exact (hs.injective_mfderiv (c u)).comp (h3 u)
  have hsub (c : Circle → D.Surface) : range (ι ∘ c) ⊆ H₁ ∩ H₂ :=
    hs.range_eq ▸ range_comp_subset_range c ι
  have hset (c : Fin D.d → Circle → D.Surface) :
      circleSet (fun i => ι ∘ c (Fin.cast D.genus_add_k_sub_one i)) = ι '' circleSet c := by
    rw [circleSet, circleSet, image_iUnion]
    simp only [← range_comp]
    exact (finCongr D.genus_add_k_sub_one).surjective.iUnion_comp fun i => range (ι ∘ c i)
  have hdiff (A : Set D.Surface) : (H₁ ∩ H₂) \ ι '' A = ι '' Aᶜ := by
    rw [← hs.range_eq, image_compl_eq_range_sdiff_image hei.injective]
  have hdis {c : Fin D.d → Circle → D.Surface}
      (hc : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) :
      Pairwise fun i j => Disjoint (range (ι ∘ c (Fin.cast D.genus_add_k_sub_one i)))
        (range (ι ∘ c (Fin.cast D.genus_add_k_sub_one j))) := fun i j hij => by
    simpa only [range_comp, finCongr_apply] using disjoint_image_of_injective hei.injective
      (hc ((finCongr D.genus_add_k_sub_one).injective.ne hij))
  have hcomp (c : Fin D.d → Circle → D.Surface)
      (hc : ∀ p ∉ circleSet c, ∃! m, D.w m ∈ connectedComponentIn (circleSet c)ᶜ p) :
      ∀ y ∈ (H₁ ∩ H₂) \ circleSet (fun i => ι ∘ c (Fin.cast D.genus_add_k_sub_one i)),
        ∃! m, (ι ∘ D.w) m ∈ connectedComponentIn ((H₁ ∩ H₂) \
          circleSet fun i => ι ∘ c (Fin.cast D.genus_add_k_sub_one i)) y := by
    intro y hy
    rw [hset, hdiff] at hy ⊢
    obtain ⟨p, hp, rfl⟩ := hy
    rw [← image_connectedComponentIn_of_isEmbedding hei hp]
    simpa only [comp_apply, hei.injective.mem_set_image] using hc p hp
  have hdisc {A B : Set M} {c : Fin D.d → Circle → D.Surface} (hAB : A ∩ B = H₁ ∩ H₂)
      (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
      (hd : BoundDisjointDiscsIn (A \ B) fun i => range (ι ∘ c i)) (i : Fin D.d) :
      ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ A ∧
        (∀ z : closedBall (0 : ℂ) 1, F z ∈ B ↔ ‖(z : ℂ)‖ = 1) ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = (ι ∘ c i) u := by
    obtain ⟨Δ, hΔ, -⟩ := hd
    exact exists_disc_of_isSmoothDisc (hsmooth (hc i)).isEmbedding (hAB ▸ hsub _) (hΔ i).1 (hΔ i).2
  refine Checks.Heegaard.isComplexHeegaardDiagram_iff.2 ⟨?_, hs,
    fun i => hsmooth (D.lower_isSmoothEmbedding _), fun i => hsmooth (D.upper_isSmoothEmbedding _),
    fun i j s t hst => ?_⟩
  · refine
    { isHeegaardSplitting := hs.isHeegaardSplitting
      lower_isEmbedding := fun i => (hsmooth (D.lower_isSmoothEmbedding _)).isEmbedding
      upper_isEmbedding := fun i => (hsmooth (D.upper_isSmoothEmbedding _)).isEmbedding
      lower_subset := fun _ => hsub _
      upper_subset := fun _ => hsub _
      lower_disjoint := hdis D.lower_disjoint
      upper_disjoint := hdis D.upper_disjoint
      lower_bounds := fun i => hdisc rfl D.lower_isSmoothEmbedding hl _
      upper_bounds := fun i => hdisc (inter_comm _ _) D.upper_isSmoothEmbedding hu _
      transverse := fun y hy => ?_
      basepoint_pos := ?_
      basepoint_injective := hei.injective.comp D.w_injective
      basepoint_mem := fun m => ?_
      lower_component := hcomp _ D.lower_component
      upper_component := hcomp _ D.upper_component }
    · rw [hset, hset, ← image_inter hei.injective] at hy
      obtain ⟨p, hp, rfl⟩ := hy
      obtain ⟨c, hc⟩ := MOV.exists_isCrossingChart_of_crosses D.isCurveFamily_lower
        D.isCurveFamily_upper D.crosses hp
      rw [hset, hset, ← hs.range_eq, ← image_univ]
      exact ⟨_, hc.imageChart hei⟩
    · obtain ⟨p, hp⟩ := (dense_compl_iUnion_range D.isCurveFamily_lower).nonempty
      exact (D.lower_component p hp).choose.pos
    · rw [hset, hset, ← image_union, hdiff]
      exact mem_image_of_mem ι (D.w_notMem m)
  · have heq := hei.injective hst
    have hv := D.transverse _ _ _ _ heq
    exact linearIndependent_comp_circle hs.contMDiff hs.injective_mfderiv
      (D.lower_isSmoothEmbedding _).contMDiff (D.upper_isSmoothEmbedding _).contMDiff heq hv

/-- **Embedded diagrams of links are embedded diagrams of the manifold.** Without the link and its
second basepoints, an embedded Heegaard diagram of a link is a pointed Heegaard diagram embedded in
the three-manifold. -/
theorem IsEmbeddedDiagram.exists_embeddedDiagram {z : Fin D.k → D.Surface} {l : ℕ}
    {L : Knot.Link (𝓡 3) M l} (h : IsEmbeddedDiagram o D z H₁ H₂ L ι) :
    ∃ E : HeegaardDiagram.EmbeddedDiagram o, E.lowerBody = H₁ ∧ E.upperBody = H₂ ∧
      (⟨E.toPointedDiagram, E.inclusion⟩ : Σ D : PointedDiagram, D.Surface → M) = ⟨D, ι⟩ :=
  ⟨⟨D, H₁, H₂, ι, isComplexHeegaardDiagram_of_boundDisjointDiscsIn h.isSurface
    (h.lower.mono (sdiff_subset_sdiff_right subset_union_left))
    (h.upper.mono (sdiff_subset_sdiff_right subset_union_left))⟩, rfl, rfl, rfl⟩

end Published2.EmbeddedDiagram
