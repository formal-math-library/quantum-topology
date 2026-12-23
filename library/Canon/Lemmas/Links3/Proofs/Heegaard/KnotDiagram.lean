import Canon.Bridge.Proofs.Heegaard.Diagram
import Canon.Lemmas.Knot.Circle
import Canon.Lemmas.Links3.Proofs.Heegaard.AttachingLevel
import Canon.Lemmas.Links3.Proofs.Heegaard.MorseSplitting
import Canon.Manifold3.LinkDiagram
import Canon.Other.Proofs.Floer.Heegaard.KnotDiagram
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Knot.Height
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Existence

/-!
# Diagrams read off from a Morse function and diagrams of links

A pointed Heegaard diagram with a second set of base points is compatible with a knot if it is read
off from a self-indexing Morse function and a gradient-like field for which the knot is a union of
flow lines. A diagram of a link is given on a Heegaard splitting, with circles that bound discs, and
the link is cut by the Heegaard surface into arcs that can be pushed into the surface off the
circles. The first notion is the second one for the splitting by the level `3 / 2`, together with
the function and the field.

## Main definitions

* `Published3.Links.KnotDiagram.IsUnionOfFlowLines`: a set is a union of flow lines.

## Main results

* `Published3.Links.KnotDiagram.isPointedHeegaardDiagram`: the diagram is one of the splitting.
* `Published3.Links.KnotDiagram.isLinkDiagram_iff`: for a given function and field, the conditions
  on the base points say that the diagram is a diagram of the link.
* `Published3.Links.KnotDiagram.isCompatibleWithKnot_iff`: the two notions agree on the diagrams
  read off from a function and a field.
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.KnotDiagram

open Canon Canon.Floer.Heegaard FlowCircle

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

variable {M : ClosedOrientedManifold 3} {f : M.carrier → ℝ}
  {X : M.carrier → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → M.carrier → M.carrier}

/-- If a smoothly embedded circle contains the orbit of one of its points, and the height changes
along the orbit, then it changes along the circle. -/
theorem deriv_height_ne_zero {K : Circle → M.carrier}
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hφ : IsFlowOf φ X) {θ : ℝ} (hmem : ∀ t, φ t (K (Circle.exp θ)) ∈ range K)
    (hX : differential (𝓡 3) 𝓘(ℝ, ℝ) f (K (Circle.exp θ)) (X (K (Circle.exp θ))) ≠ 0) :
    deriv (fun s => f (K (Circle.exp s))) θ ≠ 0 := fun h0 => hX <| by
  set c := fun s => K (Circle.exp s)
  have hc : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ c := hK.isImmersion.contMDiff.comp contMDiff_circleExp
  obtain ⟨ψ, hψ, hleft⟩ := exists_contMDiffAt_leftInverse hc
    (LinearZeroFlow.CarriesKnot.curveVelocity_ne_zero hK θ)
  have hmap : map c (𝓝 θ) = 𝓝[range K] c θ := by
    show map (K ∘ Circle.exp) (𝓝 θ) = _
    rw [← map_map, isLocalHomeomorph_circleExp.map_nhds_eq, hK.isEmbedding.map_nhds_eq]
  have hev : ∀ᶠ y in 𝓝[range K] c θ, c (ψ y) = y := by
    rw [← hmap, eventually_map]
    exact hleft.mono fun u hu => congrArg c hu
  have hsm : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ fun t => φ t (c θ) :=
    hφ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hfl : Tendsto (fun t => φ t (c θ)) (𝓝 0) (𝓝[range K] c θ) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa [hφ.map_zero] using hsm.continuous.tendsto 0,
      Eventually.of_forall hmem⟩
  have hu : HasDerivAt (fun t => ψ (φ t (c θ))) (deriv (fun t => ψ (φ t (c θ))) 0) 0 :=
    ((contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp_of_eq (f := fun t => φ t (c θ)) hψ
      hsm.contMDiffAt (hφ.map_zero _))).differentiableAt (by simp)).hasDerivAt
  have hd : HasDerivAt (fun t => f (c (ψ (φ t (c θ))))) 0 0 := by
    have h1 : HasDerivAt (fun s => f (c s)) 0 (ψ (φ 0 (c θ))) := by
      rw [hφ.map_zero, hleft.self_of_nhds, ← h0]
      exact (LinearZeroFlow.CarriesKnot.differentiable_height hK hf θ).hasDerivAt
    have := h1.comp 0 hu
    rwa [zero_mul] at this
  have hd' := hφ.hasDerivAt_comp (hf.mdifferentiable (by simp)) (c θ) 0
  rw [hφ.map_zero] at hd'
  exact hd'.unique
    (hd.congr_of_eventuallyEq ((hfl.eventually hev).mono fun t ht => (congrArg f ht).symm))

/-- The set `T` is a union of flow lines of `X` and of critical points of `f`, namely of all those
of index `0` and `3`. -/
def IsUnionOfFlowLines (f : M.carrier → ℝ) (X : M.carrier → EuclideanSpace ℝ (Fin 3))
    (T : Set M.carrier) : Prop :=
  (∀ p, IsCriticalPoint (𝓡 3) f p → (p ∈ T ↔ f p = 0 ∨ f p = 3)) ∧
    ∀ x ∈ T, ∀ γ : ℝ → M.carrier, IsMIntegralCurve (I := 𝓡 3) γ X → γ 0 = x → range γ ⊆ T

/-- A point at which a gradient-like field vanishes is a critical point of the function. -/
theorem eq_zero_iff (hf : IsSelfIndexing 3 f) (hX : IsGradientLike f X) {x : M.carrier} :
    X x = 0 ↔ IsCriticalPoint (𝓡 3) f x :=
  (MorseDiagram.isSplitting hf hX).pseudoGradient.eq_zero_iff

/-- A smoothly embedded circle that is a union of flow lines is carried by the flow. -/
theorem isCarried {K : Circle → M.carrier} (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K)
    (hf : IsSelfIndexing 3 f) (hX : IsGradientLike f X) (hφ : IsFlowOf φ X)
    (h : IsUnionOfFlowLines f X (range K)) (hmin : ∃ p, IsCriticalPoint (𝓡 3) f p ∧ f p = 0) :
    IsCarried φ f {x | X x = 0} K 0 3 := by
  have hmem : ∀ t z, φ t (K z) ∈ range K := fun t z =>
    h.2 _ (mem_range_self z) _ (hφ.isIntegralCurve _) (hφ.map_zero _) (mem_range_self t)
  refine ⟨hK.isEmbedding.continuous, hK.isEmbedding.injective, hmem,
    fun z hz => (h.1 _ ((eq_zero_iff hf hX).1 hz)).1 (mem_range_self z), ?_,
    LinearZeroFlow.CarriesKnot.differentiable_height hK hf.1.1, fun θ hθ =>
      deriv_height_ne_zero hK hf.1.1 hφ (fun t => hmem t _)
        (hX.2.1 _ fun hc => hθ ((eq_zero_iff hf hX).2 hc)).ne'⟩
  obtain ⟨p, hp, hp0⟩ := hmin
  obtain ⟨z, rfl⟩ := (h.1 p hp).2 (Or.inl hp0)
  exact ⟨z, (eq_zero_iff hf hX).2 hp⟩

variable {H : PointedHeegaardDiagram} {ι : H.surface → M.carrier}

/-- The orbits of the flow are the integral curves of the field. -/
theorem exists_isMIntegralCurve_iff (hX : IsGradientLike f X) (hφ : IsFlowOf φ X) {x : M.carrier}
    {P : (ℝ → M.carrier) → Prop} :
    (∃ γ : ℝ → M.carrier, IsMIntegralCurve (I := 𝓡 3) γ X ∧ γ 0 = x ∧ P γ) ↔
      P fun t => φ t x := by
  refine ⟨fun ⟨γ, hγ, h0, hP⟩ => ?_, fun hP => ⟨_, hφ.isIntegralCurve x, hφ.map_zero x, hP⟩⟩
  rwa [← isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) (hX.1.of_le (by simp)) hγ
    (hφ.isIntegralCurve x) (h0.trans (hφ.map_zero x).symm)]

/-- The alpha circles of a diagram read off from a Morse function are attaching circles below the
surface. -/
theorem isAttaching_alpha (hM : H.IsMorseDiagram M f X ι) (hφ : IsFlowOf φ X) :
    ∃ p, IsAttaching φ f {x | X x = 0} 0 (3 / 2) ι H.curves.alpha p := by
  obtain ⟨hf, hX, hι, hr, -, -, -, ⟨p, hp⟩, -⟩ := hM
  refine ⟨fun i => p i, by norm_num, hι.isEmbedding, hr, fun i => (H.isCompact_alpha i).isClosed,
    fun i => ?_, fun q hq hq' => ?_, fun i y => ?_⟩
  · obtain ⟨hc, h1⟩ := (p i).2
    rw [h1]
    exact ⟨(eq_zero_iff hf hX).2 hc, by norm_num, by norm_num⟩
  · obtain ⟨j, -, hj⟩ := hf.2 q ((eq_zero_iff hf hX).1 hq)
    have : j < 2 := by
      by_contra h'
      have : (2 : ℝ) ≤ j := by exact_mod_cast not_lt.1 h'
      linarith
    interval_cases j
    · exact Or.inl (by simpa using hj)
    · exact Or.inr ⟨p.symm ⟨q, (eq_zero_iff hf hX).1 hq, by simpa using hj⟩, by simp⟩
  · rw [← hι.isEmbedding.injective.mem_set_image, hp]
    simp only [mem_ofPred, mem_range_self, true_and]
    exact exists_isMIntegralCurve_iff hX hφ

/-- The beta circles of a diagram read off from a Morse function are attaching circles of the
reversed flow. -/
theorem isAttaching_beta (hM : H.IsMorseDiagram M f X ι) (hφ : IsFlowOf φ X) :
    ∃ q, IsAttaching (fun t => φ (-t)) (fun x => -f x) {x | X x = 0} (-3) (-(3 / 2)) ι
      H.curves.beta q := by
  obtain ⟨hf, hX, hι, hr, -, -, -, -, q, hq⟩ := hM
  refine ⟨fun i => q i, by norm_num, hι.isEmbedding, hr.trans (by ext; simp),
    fun i => (H.isCompact_beta i).isClosed, fun i => ?_, fun p hp hp' => ?_, fun i y => ?_⟩
  · obtain ⟨hc, h2⟩ := (q i).2
    rw [h2]
    exact ⟨(eq_zero_iff hf hX).2 hc, by norm_num, by norm_num⟩
  · obtain ⟨j, ⟨hj3, -⟩, hj⟩ := hf.2 p ((eq_zero_iff hf hX).1 hp)
    have : 2 ≤ j := by
      by_contra h'
      have : (j : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 (not_le.1 h')
      linarith
    interval_cases j
    · exact Or.inr ⟨q.symm ⟨p, (eq_zero_iff hf hX).1 hp, by simpa using hj⟩, by simp⟩
    · exact Or.inl (by simpa using hj)
  · rw [← hι.isEmbedding.injective.mem_set_image, hq]
    simp only [mem_ofPred, mem_range_self, true_and]
    refine (exists_isMIntegralCurve_iff hX hφ).trans ⟨fun h => h.comp tendsto_neg_atBot_atTop,
      fun h => ?_⟩
    simpa [comp_def] using h.comp tendsto_neg_atTop_atBot

/-- Where the derivative of a function is positive, the function rises through its value. -/
theorem exists_forall_lt_of_deriv_pos {G : ℝ → ℝ} {s : ℝ} (h : 0 < deriv G s) :
    ∃ ε > 0, ∀ u ∈ Ioo 0 ε, G (s - u) < G s ∧ G s < G (s + u) := by
  have hs := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun x => G x - G s) (x₀ := s)
    (by simpa using h) (sub_self _)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hs
  refine ⟨ε, hε, fun u hu => ⟨?_, ?_⟩⟩
  · have := hball (s - u) (by simpa [Real.dist_eq, abs_of_pos hu.1] using hu.2)
    rw [sub_sub_cancel_left, Left.sign_neg, sign_pos hu.1, sign_eq_neg_one_iff] at this
    exact sub_neg.1 this
  · have := hball (s + u) (by simpa [Real.dist_eq, abs_of_pos hu.1] using hu.2)
    rw [add_sub_cancel_left, sign_pos hu.1, sign_eq_one_iff] at this
    exact sub_pos.1 this

/-- Where a function with nonzero derivative rises, the derivative is positive. -/
theorem deriv_pos_of_forall_lt {G : ℝ → ℝ} {s ε : ℝ} (h : deriv G s ≠ 0) (hε : 0 < ε)
    (hG : ∀ u ∈ Ioo 0 ε, G s < G (s + u)) : 0 < deriv G s := by
  refine h.lt_or_gt.resolve_left fun hneg => ?_
  obtain ⟨δ, hδ, hu⟩ := exists_forall_lt_of_deriv_pos (G := fun s => -G s) (s := s)
    (by rw [deriv.fun_neg]; exact neg_pos.2 hneg)
  have hmin : 0 < min δ ε := lt_min hδ hε
  exact (hG (min δ ε / 2) ⟨by linarith, by linarith [min_le_right δ ε]⟩).asymm
    (neg_lt_neg_iff.1 (hu (min δ ε / 2) ⟨by linarith, by linarith [min_le_left δ ε]⟩).2)

/-- Angles at which a component of a link has the same point have the same derivative of the
height. -/
theorem deriv_eq_of_eq {L : Knot.Link (𝓡 3) M.carrier 1} {s t : ℝ} (h : L 0 s = L 0 t) :
    deriv (fun u => f (L 0 u)) s = deriv (fun u => f (L 0 u)) t := by
  obtain ⟨-, k, hk⟩ := L.injective h
  have hper : (fun u => f (L 0 u)) = fun u => f (L 0 (u + k * (2 * Real.pi))) :=
    funext fun u => congrArg f ((L.periodic 0).int_mul k u).symm
  conv_rhs => rw [hper, deriv_comp_add_const (fun u => f (L 0 u)), ← hk, add_sub_cancel]

variable {z : Fin H.numBasepoints → H.surface}
  {α β : Fin (H.genus + H.numBasepoints - 1) → Circle → M.carrier}

/-- The diagrams read off from a Morse function are pointed Heegaard diagrams on the splitting by
the level `3 / 2`, also with other base points that meet every piece of the surface once. -/
theorem isPointedHeegaardDiagram (hM : H.IsMorseDiagram M f X ι) (hα : ∀ i, IsEmbedding (α i))
    (hα' : ∀ i, range (α i) = ι '' H.curves.alpha i) (hβ : ∀ i, IsEmbedding (β i))
    (hβ' : ∀ i, range (β i) = ι '' H.curves.beta i) {b : Fin H.numBasepoints → H.surface}
    (hb : ∀ i, b i ∈ H.curves.complement)
    (hbA : ∀ y ∈ H.curves.alphaUnionᶜ, ∃! i, b i ∈ connectedComponentIn H.curves.alphaUnionᶜ y)
    (hbB : ∀ y ∈ H.curves.betaUnionᶜ, ∃! i, b i ∈ connectedComponentIn H.curves.betaUnionᶜ y) :
    Manifold3.IsPointedHeegaardDiagram H.genus H.numBasepoints {x | f x ≤ 3 / 2} {x | 3 / 2 ≤ f x}
      α β (ι ∘ b) := by
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hM.2.1.1
  have hψ := (MorseDiagram.isSplitting hM.1 hM.2.1).pseudoGradient.isLyapunovFlow hM.1.1 hφ
  obtain ⟨p, hp⟩ := isAttaching_alpha hM hφ
  obtain ⟨q, hq⟩ := isAttaching_beta hM hφ
  obtain ⟨hf, hX, hι, hr, -, h0, -, ⟨e1, -⟩, -⟩ := hM
  have hlev : range ι = {x | f x = 3 / 2} := hr
  have := H.isSurfaceOfGenus.connectedSpace
  have hconn := MorseDiagram.connectedSpace hf hX
    (hlev ▸ isConnected_range hι.isEmbedding.continuous)
  have hH := MorseDiagram.isHeegaardSplitting hf hX (g := H.genus) (by
    have := H.numBasepoints_pos
    rw [h0, ← Nat.card_congr e1, Nat.card_fin]
    omega)
  exact CurveSystem.isPointedHeegaardDiagram_image hH hι.isEmbedding
    (hlev.trans (by ext x; simp [le_antisymm_iff])) (c := (H.curves.alpha, H.curves.beta, b))
    (o := H.orientation) H.isTransverse H.alpha_disjoint H.beta_disjoint H.numBasepoints_pos hb hbA
    hbB hα' hβ' hα hβ (fun i => hp.exists_disc hψ (hα i) (hα' i))
    fun i => by simpa using hq.exists_disc hψ.reverse (hβ i) (hβ' i)

/-- **Diagrams of a union of flow lines.**  Let a diagram be read off from a Morse function and a
gradient-like field, and let a knot be a union of flow lines. With a second set of base points the
diagram is a diagram of the knot, on the splitting by the level `3 / 2`, exactly when the knot
meets the surface in the base points of both kinds, crossing upwards in the first ones and downwards
in the second ones. -/
theorem isLinkDiagram_iff (hM : H.IsMorseDiagram M f X ι) {L : Knot.Link (𝓡 3) M.carrier 1}
    (hL : IsUnionOfFlowLines f X L.carrier) (hα : ∀ i, IsEmbedding (α i))
    (hα' : ∀ i, range (α i) = ι '' H.curves.alpha i) (hβ : ∀ i, IsEmbedding (β i))
    (hβ' : ∀ i, range (β i) = ι '' H.curves.beta i) :
    Manifold3.IsLinkDiagram H.genus H.numBasepoints {x | f x ≤ 3 / 2} {x | 3 / 2 ≤ f x} α β
        (ι ∘ H.curves.base) (ι ∘ z) L ↔
      ι ⁻¹' L.carrier = range H.curves.base ∪ range z ∧ Injective z ∧
        (∀ i θ, L 0 θ = ι (H.curves.base i) → 0 < deriv (fun s => f (L 0 s)) θ) ∧
        ∀ i θ, L 0 θ = ι (z i) → deriv (fun s => f (L 0 s)) θ < 0 := by
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hM.2.1.1
  have hψ := (MorseDiagram.isSplitting hM.1 hM.2.1).pseudoGradient.isLyapunovFlow hM.1.1 hφ
  obtain ⟨p, hp⟩ := isAttaching_alpha hM hφ
  obtain ⟨q, hq⟩ := isAttaching_beta hM hφ
  have ⟨hf, hX, hι, hr, _, h0, h3, _, _⟩ := hM
  have hKr : L.carrier = range (L.toCircle 0) := by
    ext x
    simp [L.carrier_eq_iUnion_range_toCircle]
  have hmin : ∃ p, IsCriticalPoint (𝓡 3) f p ∧ f p = 0 :=
    nonempty_subtype.1 (Nat.card_pos_iff.1 (h0 ▸ H.numBasepoints_pos)).1
  have hK : IsCarried φ f {x | X x = 0} (L.toCircle 0) 0 3 :=
    isCarried (L.isSmoothEmbedding_toCircle 0) hf hX hφ (hKr ▸ hL) hmin
  have hlev : ∀ y, f (ι y) = 3 / 2 := fun y => hr.le (mem_range_self y)
  have hsurf : range ι = {x | f x ≤ 3 / 2} ∩ {x | 3 / 2 ≤ f x} := by
    rw [hr]
    ext x
    simp [le_antisymm_iff]
  have hcar : L.carrier ∩ ({x | f x ≤ 3 / 2} ∩ {x | 3 / 2 ≤ f x}) =
      range (ι ∘ H.curves.base) ∪ range (ι ∘ z) ↔
        ι ⁻¹' L.carrier = range H.curves.base ∪ range z := by
    rw [← hsurf, ← image_preimage_eq_inter_range, range_comp, range_comp, ← image_union,
      hι.isEmbedding.injective.image_injective.eq_iff]
  have hne : ∀ y θ, L 0 θ = ι y → deriv (fun s => f (L 0 s)) θ ≠ 0 := fun y θ hθ => by
    simpa using hK.deriv_ne_zero θ fun hc => by
      rw [L.toCircle_exp, hθ] at hc
      exact MorseDiagram.ne_of_isCriticalPoint hf ((eq_zero_iff hf hX).1 hc) (hlev y)
  constructor
  · intro h
    refine ⟨hcar.1 h.carrier_inter, h.isPointed.2.basepoint_injective.of_comp, fun i θ hθ => ?_,
      fun i θ hθ => ?_⟩
    · obtain ⟨c, d, s, t, ε, hε, hs, ht, hu⟩ := h.crosses i
      obtain rfl : c = 0 := Subsingleton.elim _ _
      rw [deriv_eq_of_eq (hθ.trans hs.symm)]
      refine deriv_pos_of_forall_lt (hne _ s hs) hε fun u hu' => ?_
      rw [hs]
      exact (hlev _).trans_lt (not_le.1 (hu u hu').2.1)
    · obtain ⟨c, d, s, t, ε, hε, hs, ht, hu⟩ := h.crosses i
      obtain rfl : d = 0 := Subsingleton.elim _ _
      rw [deriv_eq_of_eq (hθ.trans ht.symm), ← neg_pos, ← deriv.fun_neg]
      refine deriv_pos_of_forall_lt (by simpa [deriv.fun_neg] using hne _ t ht) hε fun u hu' => ?_
      rw [ht]
      exact neg_lt_neg ((not_le.1 (hu u hu').2.2.2).trans_eq (hlev _).symm)
  · rintro ⟨hpre, hz, hw, hz'⟩
    have hA : IsSide φ f {x | X x = 0} (L.toCircle 0) 0 3 (3 / 2) ι H.curves.alphaUnion
        H.curves.base z := by
      refine hp.isSide hψ hK (by norm_num) ?_ H.existsUnique_base_alpha hz (hKr ▸ hpre) (e := 1)
        (fun i s hs => ?_) fun i s hs => ?_
      · simpa [eq_zero_iff hf hX] using h0
      · simpa using hw i s (by simpa using hs)
      · simpa using hz' i s (by simpa using hs)
    have hB : IsSide (fun t => φ (-t)) (fun x => -f x) {x | X x = 0} (L.toCircle 0) (-3) (-0)
        (-(3 / 2)) ι H.curves.betaUnion H.curves.base z := by
      refine hq.isSide hψ.reverse hK.reverse (by norm_num) ?_ H.existsUnique_base_beta hz
        (hKr ▸ hpre) (e := -1) (fun i s hs => ?_) fun i s hs => ?_
      · simpa [eq_zero_iff hf hX] using h3
      · simpa [deriv.fun_neg] using hw i s (by simpa using hs)
      · simpa [deriv.fun_neg] using hz' i s (by simpa using hs)
    have hcA : Manifold3.circleSet α = ι '' H.curves.alphaUnion := by
      rw [CurveSystem.alphaUnion, image_iUnion]
      exact iUnion_congr hα'
    have hcB : Manifold3.circleSet β = ι '' H.curves.betaUnion := by
      rw [CurveSystem.betaUnion, image_iUnion]
      exact iUnion_congr hβ'
    refine ⟨⟨isPointedHeegaardDiagram hM hα hα' hβ hβ' H.base_mem_complement
      H.existsUnique_base_alpha H.existsUnique_base_beta,
      isPointedHeegaardDiagram hM hα hα' hβ hβ'
        (fun i hi => hi.elim (hA.snd_notMem i) (hB.snd_notMem i))
        (fun y hy => hA.component_snd hψ y hy) fun y hy => hB.component_snd hψ.reverse y hy⟩,
      fun i => ?_, ?_, hcar.2 hpre, ?_, ?_⟩
    · obtain ⟨s, hs⟩ := hA.exists_angle (Or.inl ⟨i, rfl⟩)
      obtain ⟨t, ht⟩ := hA.exists_angle (Or.inr ⟨i, rfl⟩)
      rw [L.toCircle_exp] at hs ht
      obtain ⟨ε, hε, hu⟩ := exists_forall_lt_of_deriv_pos (hw i s hs)
      obtain ⟨δ, hδ, hv⟩ := exists_forall_lt_of_deriv_pos (G := fun u => -f (L 0 u)) (s := t)
        (by rw [deriv.fun_neg]; exact neg_pos.2 (hz' i t ht))
      simp only [hs, ht, hlev, neg_lt_neg_iff] at hu hv
      refine ⟨0, 0, s, t, min ε δ, lt_min hε hδ, hs, ht, fun u hu' => ?_⟩
      obtain ⟨h1, h2⟩ := hu u ⟨hu'.1, hu'.2.trans_le (min_le_left _ _)⟩
      obtain ⟨h3, h4⟩ := hv u ⟨hu'.1, hu'.2.trans_le (min_le_right _ _)⟩
      exact ⟨not_le.2 h1, not_le.2 h2, not_le.2 h3, not_le.2 h4⟩
    · refine disjoint_left.2 ?_
      rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      exact hA.ne i j (hι.isEmbedding.injective hj).symm
    · rw [hcA, hKr]
      exact hA.exists_discs hψ
    · rw [hcB, hKr]
      simpa only [neg_le_neg_iff] using hB.exists_discs hψ.reverse

/-- **Compatible diagrams are link diagrams read off from the flow.**  A diagram with a second
set of base points is compatible with a circle exactly when the circle is a knot that is a union
of flow lines of a gradient-like field from which the diagram is read off, and the diagram, with
its circles parametrised in any way, is a diagram of the knot on the splitting by the level. -/
theorem isCompatibleWithKnot_iff {K : Circle → M.carrier} :
    H.IsCompatibleWithKnot z M K ↔ ∃ L : Knot.Link (𝓡 3) M.carrier 1, L.toCircle 0 = K ∧
      ∃ (f : M.carrier → ℝ) (X : M.carrier → EuclideanSpace ℝ (Fin 3)) (ι : H.surface → M.carrier)
        (α β : Fin (H.genus + H.numBasepoints - 1) → Circle → M.carrier),
        H.IsMorseDiagram M f X ι ∧ IsUnionOfFlowLines f X L.carrier ∧
          (∀ i, range (α i) = ι '' H.curves.alpha i) ∧
          (∀ i, range (β i) = ι '' H.curves.beta i) ∧
          Manifold3.IsLinkDiagram H.genus H.numBasepoints {x | f x ≤ 3 / 2} {x | 3 / 2 ≤ f x} α β
            (ι ∘ H.curves.base) (ι ∘ z) L := by
  have hcar : ∀ L : Knot.Link (𝓡 3) M.carrier 1, L.carrier = range (L.toCircle 0) := fun L => by
    ext x
    simp [L.carrier_eq_iUnion_range_toCircle]
  constructor
  · rintro ⟨hK, f, X, ι, hM, hcrit, hflow, hpre, hz, hw, hz'⟩
    obtain ⟨L, rfl⟩ : ∃ L : Knot.Link (𝓡 3) M.carrier 1, L.toCircle 0 = K :=
      ⟨.ofCircle (fun _ => K) (fun _ => hK) fun i j h => (h (Subsingleton.elim i j)).elim,
        congrFun (Knot.Link.toCircle_ofCircle _ _ _) 0⟩
    choose a ha har using H.alpha_circle
    choose b hb hbr using H.beta_circle
    have hι := hM.2.2.1.isEmbedding
    have hα : ∀ i, range (ι ∘ a i) = ι '' H.curves.alpha i := fun i => by rw [range_comp, har]
    have hβ : ∀ i, range (ι ∘ b i) = ι '' H.curves.beta i := fun i => by rw [range_comp, hbr]
    have hL : IsUnionOfFlowLines f X L.carrier := hcar L ▸ ⟨hcrit, hflow⟩
    exact ⟨L, rfl, f, X, ι, fun i => ι ∘ a i, fun i => ι ∘ b i, hM, hL, hα, hβ,
      (isLinkDiagram_iff hM hL (fun i => hι.comp (ha i).isEmbedding) hα
        (fun i => hι.comp (hb i).isEmbedding) hβ).2
        ⟨hcar L ▸ hpre, hz, by simpa using hw, by simpa using hz'⟩⟩
  · rintro ⟨L, rfl, f, X, ι, α, β, hM, hL, hα, hβ, h⟩
    obtain ⟨hpre, hz, hw, hz'⟩ := (isLinkDiagram_iff hM hL h.isPointed.1.lower_isEmbedding hα
      h.isPointed.1.upper_isEmbedding hβ).1 h
    rw [hcar] at hL hpre
    exact ⟨L.isSmoothEmbedding_toCircle 0, f, X, ι, hM, hL.1, hL.2, hpre, hz, by simpa using hw,
      by simpa using hz'⟩

end Published3.Links.KnotDiagram
