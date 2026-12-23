/-
The homology class of a periodic domain exists.
-/
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Collars
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Proofs.Duality
import Canon.Lemmas.HeegaardFloer.DomainClass
import Canon.Lemmas.HeegaardFloer.DomainClass.LiftCochain
import Canon.Lemmas.HeegaardFloer.DomainClass.SplitCycle
import Canon.Lemmas.HeegaardFloer.DomainClass.SurfaceChain

/-!
# The homology class of a periodic domain exists

Every periodic domain `φ` of a pointed Heegaard diagram with one basepoint has a class `H(φ)` in
`H₂(M; ℤ)`.  Let the map `θ` to the circle be dual to `φ`.  Lifts of `θ` off the two systems of
circles give two integral functions on the Heegaard surface whose difference is `φ`, and the cap
product of their difference with the fundamental cycle of the surface, pushed into the circles along
collars, is a chain with the multiplicities `φ` and with boundary on the circles.  The discs close
it.

## Main results

* `HeegaardFloer.exists_isDomainClass`: the class exists.
-/

open AlgebraicTopology Set Topology SingularSimplex Manifold3 HeegaardFloer.HasChernPairing
open scoped Manifold ContDiff Real

noncomputable section

namespace HeegaardFloer

/-- Collars with disjoint images form one collar. -/
theorem exists_joint_collar {S Z : Type} [TopologicalSpace S] [TopologicalSpace Z] {ι : Type}
    [TopologicalSpace ι] [DiscreteTopology ι] {κ : ι → Z × ℝ → S} (h : ∀ i, IsOpenEmbedding (κ i))
    (hd : Pairwise fun i j => Disjoint (range (κ i)) (range (κ j))) :
    ∃ K : C((ι × Z) × ℝ, S), IsOpenEmbedding K ∧ ∀ i z r, K ((i, z), r) = κ i (z, r) := by
  let K : ι × (Z × ℝ) → S := fun p => κ p.1 p.2
  have hK : IsOpenEmbedding K := by
    refine .of_continuous_injective_isOpenMap
      (continuous_prod_of_discrete_left.2 fun i => (h i).continuous) ?_
      (isOpenMap_prod_of_discrete_left.2 fun i => (h i).isOpenMap)
    rintro ⟨i, p⟩ ⟨j, q⟩ hij
    obtain rfl : i = j := by
      by_contra hne
      exact disjoint_left.1 (hd hne) ⟨p, rfl⟩ ⟨q, hij.symm⟩
    exact Prod.ext rfl ((h i).injective hij)
  have h' := hK.comp (Homeomorph.prodAssoc ι Z ℝ).isOpenEmbedding
  exact ⟨⟨_, h'.continuous⟩, h', fun _ _ _ => rfl⟩

/-- Disjoint simple closed curves of a closed oriented surface are the core of one collar. -/
theorem exists_core_eq {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    [IsManifold (𝓡 2) ∞ X] [T2Space X] (oX : Manifold.Orientation (𝓡 2) X) {n : ℕ}
    {c : Fin n → Circle → X} (hc : ∀ i, IsEmbedding (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) :
    ∃ K : C((Fin n × Circle) × ℝ, X), IsOpenEmbedding K ∧
      ⋃ i, range (c i) = K '' (univ ×ˢ {0}) := by
  obtain ⟨κ, hκ, hκd, hκ0⟩ := BordismPresentation.Markings.exists_collars oX
    finrank_euclideanSpace_fin (fun y => ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) y).trans
      Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.toOpenPartialHomeomorph, by simp⟩)
    (fun i => (hc i).continuous) (fun i => (hc i).injective) hd
  obtain ⟨K, hK, hKκ⟩ := exists_joint_collar hκ hκd
  refine ⟨K, hK, ?_⟩
  ext x
  simp only [mem_iUnion, mem_range, mem_image, mem_prod, mem_univ, true_and, mem_singleton_iff]
  constructor
  · rintro ⟨i, z, rfl⟩
    exact ⟨((i, z), 0), rfl, (hKκ i z 0).trans (hκ0 i z)⟩
  · rintro ⟨⟨⟨i, z⟩, r⟩, rfl, rfl⟩
    exact ⟨i, z, ((hKκ i z 0).trans (hκ0 i z)).symm⟩

/-- A lift of a map to the circle off a set differs there from a lift at all points by an integral
function, whose coboundary is off the set the cocycle of the latter. -/
theorem exists_functionCochain_of_lift {X : Type} [TopologicalSpace X] {θ : X → ℂ}
    (hθ : Continuous θ) {f f' : X → ℝ} (hf : ∀ x, θ x = Circle.exp (2 * π * f x))
    {b : singularCochain X ℤ 1} (hb : IsLiftCochain θ f b) {D : Set X} (hf' : ContinuousOn f' D)
    (he : ∀ x ∈ D, θ x = Circle.exp (2 * π * f' x)) :
    ∃ l : X → ℤ, (∀ x ∈ D, (l x : ℝ) = f' x - f x) ∧ ∀ τ, (∀ t, toMap τ t ∈ D) →
      singularCoboundary ℤ X ℤ 0 (functionCochain ℤ l) τ = b τ := by
  classical
  have hn : ∀ x, ‖θ x‖ = 1 := fun x => by rw [hf]; exact Circle.norm_coe _
  let g : X → ℝ := D.piecewise f' f
  have hgD : ∀ x ∈ D, g x = f' x := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have hg : ∀ x, θ x = Circle.exp (2 * π * g x) := fun x => by
    by_cases hx : x ∈ D
    · rw [hgD x hx, he x hx]
    · rw [show g x = f x from piecewise_eq_of_notMem _ _ _ hx, hf]
  choose l hl using fun x => exists_int_sub_of_exp_eq ((hg x).symm.trans (hf x))
  obtain ⟨a, ha⟩ := exists_isLiftCochain hθ hg
  refine ⟨l, fun x hx => by rw [← hl, hgD x hx], fun τ hτ => ?_⟩
  rw [ha.singularCoboundary_functionCochain hb hθ hn fun x => (hl x).symm, Pi.sub_apply,
    ha.eq_zero_of_continuousOn hg (hf'.congr hgD) τ hτ, sub_zero]

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ} {H₁ H₂ : Set M}
  {α β : Fin (g + 1 - 1) → Circle → M} {w : Fin 1 → M}

/-- **The class of a periodic domain exists.** -/
theorem exists_isDomainClass (o : Manifold.Orientation (𝓡 3) M)
    (h : IsPointedHeegaardDiagram g 1 H₁ H₂ α β w) {b : Set M} {φ : M → ℤ}
    (hφ : IsPeriodicDomain (H₁ ∩ H₂) (circleSet α) (circleSet β) b φ) :
    ∃ x, IsDomainClass o H₁ H₂ α β φ x := by
  obtain ⟨θ, hθ⟩ := FloerAnalysis.Orientation.exists_isDual_of_isPeriodicDomain o h hφ
  obtain ⟨f₁, f₂, hf₁, hf₂, he₁, he₂, hf⟩ :=
    FloerAnalysis.SpinAdmissible.exists_surface_lifts hθ
  obtain ⟨F₁, F₂, -, -, hF₁, hF₂, -⟩ := hθ
  have hsp := h.isHeegaardSplitting
  have : ConnectedSpace M := hsp.connectedSpace
  obtain ⟨X, _, _, _, _, _, _, oX, C, K₁, K₂, a', b', w', ι, hs, hι, hr, ha, hb, -⟩ :=
    FloerAnalysis.Surgery.exists_isSmoothDiagram_of_isHeegaardDiagram o h.isHeegaardDiagram
      h.transverse (h.basepoint_mem 0)
  let j : C(X, M) := ⟨ι, hι.continuous⟩
  have hmem : ∀ x, ι x ∈ H₁ ∩ H₂ := fun x => hr ▸ mem_range_self x
  have hset : ∀ {c : Fin (g + 1 - 1) → Circle → M} {c' : Fin (g + 1 - 1) → Circle → X},
      (∀ i, range (ι ∘ c' i) = range (c i)) → ∀ x, x ∈ ⋃ i, range (c' i) ↔ ι x ∈ circleSet c := by
    intro c c' hc x
    simp only [circleSet, mem_iUnion, ← hc, range_comp, hι.injective.mem_set_image]
  have hdis : ∀ {c : Fin (g + 1 - 1) → Circle → M} {c' : Fin (g + 1 - 1) → Circle → X},
      (∀ i, range (ι ∘ c' i) = range (c i)) → (Pairwise fun i i' => Disjoint (range (c i))
        (range (c i'))) → Pairwise fun i i' => Disjoint (range (c' i)) (range (c' i')) :=
    fun hc hd i i' hi => (disjoint_image_iff hι.injective).1 (by
      rw [← range_comp, ← range_comp, hc, hc]
      exact hd hi)
  have hA := hset ha
  have hB := hset hb
  have hae : ∀ i, IsEmbedding (a' i) := fun i => (hs.lower_isSmoothEmbedding i).isEmbedding
  have hbe : ∀ i, IsEmbedding (b' i) := fun i => (hs.upper_isSmoothEmbedding i).isEmbedding
  obtain ⟨k₁, hk₁, hAk⟩ := exists_core_eq oX hae (hdis ha h.lower_disjoint)
  obtain ⟨k₂, hk₂, hBk⟩ := exists_core_eq oX hbe (hdis hb h.upper_disjoint)
  set A : Set X := ⋃ i, range (a' i)
  set B : Set X := ⋃ i, range (b' i)
  have hcA : IsClosed A :=
    isClosed_iUnion_of_finite fun i => (isCompact_range (hae i).continuous).isClosed
  have hcB : IsClosed B :=
    isClosed_iUnion_of_finite fun i => (isCompact_range (hbe i).continuous).isClosed
  -- the integral functions of the two lifts
  have hA' : MapsTo ι Aᶜ ((H₁ ∩ H₂) \ circleSet α) := fun x hx =>
    ⟨hmem x, fun h' => hx ((hA x).2 h')⟩
  have hB' : MapsTo ι Bᶜ ((H₁ ∩ H₂) \ circleSet β) := fun x hx =>
    ⟨hmem x, fun h' => hx ((hB x).2 h')⟩
  have hfA : ContinuousOn (f₁ ∘ ι) Aᶜ := hf₁.comp hι.continuous.continuousOn hA'
  have hfB : ContinuousOn (f₂ ∘ ι) Bᶜ := hf₂.comp hι.continuous.continuousOn hB'
  let η : X → ℂ := fun x => θ (ι x)
  have hη : Continuous η := continuous_subtype_val.comp (θ.continuous.comp hι.continuous)
  obtain ⟨f, hfη⟩ : ∃ f : X → ℝ, ∀ x, η x = Circle.exp (2 * π * f x) := by
    choose f hf using fun x => Circle.exp_surjective (θ (ι x))
    refine ⟨fun x => f x / (2 * π), fun x => ?_⟩
    rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) * π ≠ 0), hf]
  obtain ⟨T, hT⟩ := exists_isLiftCochain hη hfη
  obtain ⟨l₁, hl₁, hn₁⟩ := exists_functionCochain_of_lift hη hfη hT hfA fun x hx => he₁ _ (hA' hx)
  obtain ⟨l₂, hl₂, hn₂⟩ := exists_functionCochain_of_lift hη hfη hT hfB fun x hx => he₂ _ (hB' hx)
  -- the surface, oriented as the boundary of the first piece
  obtain ⟨m₁, m₂, hm₁, hm₂, hm⟩ := exists_isFundamentalCycle_split o hsp
  obtain ⟨ζ, hζ⟩ : ∃ ζ : singularChain X 2,
      singularChainPush 2 j ζ = singularChainBoundary M 3 m₁ := by
    refine exists_singularChainPush_eq_of_isEmbedding hι ?_
    rw [show range ⇑j = H₁ ∩ H₂ from hr]
    refine mem_singularChainsIn_inter (singularChainBoundary_mem_singularChainsIn (n := 3) hm₁) ?_
    have h1 := hm.boundary_eq_zero
    rw [map_add, add_eq_zero_iff_eq_neg] at h1
    rw [h1]
    exact neg_mem (singularChainBoundary_mem_singularChainsIn (n := 3) hm₂)
  have hζ0 : singularChainBoundary X 2 ζ = 0 := by
    refine singularChainPush_injective 1 (f := j) hι.injective ?_
    have h1 := singularChainBoundary_singularChainPush 2 j ζ
    rw [hζ] at h1
    rw [map_zero]
    exact h1.symm.trans (singularChainBoundary_singularChainBoundary 1 m₁)
  obtain ⟨c, a₁, a₂, ha₁, ha₂, ha₁0, ha₂0, hc, hmult⟩ := exists_surfaceChain hk₁ hk₂ hAk hBk
    hcA hcB (hT.singularCoboundary_eq_zero hη fun x => Circle.norm_coe _) hn₁ hn₂ hζ0
  -- the discs
  have hdisc : ∀ {H H' : Set M} {e : Fin (g + 1 - 1) → Circle → M}
      {e' : Fin (g + 1 - 1) → Circle → X} {F : Fin (g + 1 - 1) → Metric.closedBall (0 : ℂ) 1 → M},
      IsDiscSystem H H' e F →
      (∀ i, range (ι ∘ e' i) = range (e i)) → ∀ {a : singularChain X 1},
      a ∈ singularChainsIn X (⋃ i, range (e' i)) 1 → singularChainBoundary X 1 a = 0 →
      ∃ d ∈ singularChainsIn M (⋃ i, range (F i)) 2,
        singularChainBoundary M 2 d = singularChainPush 1 j a := by
    intro H H' e e' F hF he a ha ha0
    have hsub : MapsTo ι (⋃ i, range (e' i))
        (⋃ i ∈ (Finset.univ : Finset (Fin (g + 1 - 1))), range (F i)) := by
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 ((hset he x).1 hx)
      obtain ⟨u, hu⟩ := hi
      exact mem_iUnion₂.2 ⟨i, Finset.mem_univ i,
        ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩, ((hF.1 i).2.2.2 _ u rfl).trans hu⟩
    have hcl : ∀ i, IsClosed (range (F i)) := fun i =>
      (isCompact_range (hF.1 i).1.continuous).isClosed
    have hcon : ∀ i, ContractibleSpace (range (F i)) := fun i => by
      have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
        (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
      exact (hF.1 i).1.toHomeomorph.symm.contractibleSpace
    obtain ⟨d, hd, hda⟩ := exists_boundary_eq_of_discs hcl hcon hF.2 Finset.univ
      (singularChainPush_mem_singularChainsIn 1 j hsub ha) (by
        have h1 := singularChainBoundary_singularChainPush 1 j a
        rw [ha0, map_zero] at h1
        exact h1)
    exact ⟨d, by simpa using hd, hda⟩
  obtain ⟨d₁, hd₁, hda₁⟩ := hdisc hF₁ ha (neg_mem ha₁) (by rw [map_neg, ha₁0, neg_zero])
  obtain ⟨d₂, hd₂, hda₂⟩ := hdisc hF₂ hb ha₂ ha₂0
  refine ⟨_, F₁, F₂, m₁, m₂, singularChainPush 2 j c, d₁, d₂, hF₁, hF₂, hm₁, hm₂, hm,
    singularChainPush_mem_singularChainsIn_of_forall 2 j hmem c, ?_, hd₁, hd₂, ?_, rfl⟩
  · intro q hq
    obtain ⟨x, rfl⟩ := hr.symm.subset hq.1
    have hxA : x ∉ A := fun h' => hq.2 (Or.inl ((hA x).1 h'))
    have hxB : x ∉ B := fun h' => hq.2 (Or.inr ((hB x).1 h'))
    -- the difference of the lifts is the multiplicity of the domain near the point
    let R : Set X := (A ∪ B)ᶜ ∩ (fun y => f₁ (ι y) - f₂ (ι y)) ⁻¹' Metric.ball (φ (ι x) : ℝ) 1
    have hdiff : ∀ y ∈ (A ∪ B)ᶜ, f₁ (ι y) - f₂ (ι y) = φ (ι y) := fun y hy =>
      hf _ ⟨hmem y, fun h' => hy (h'.imp (hA y).2 (hB y).2)⟩
    have hR : IsOpen R := ContinuousOn.isOpen_inter_preimage
      ((hfA.mono (compl_subset_compl.2 subset_union_left)).sub
        (hfB.mono (compl_subset_compl.2 subset_union_right)))
      (hcA.union hcB).isOpen_compl Metric.isOpen_ball
    have hxR : x ∈ R := ⟨fun h' => h'.elim hxA hxB, by
      rw [mem_preimage, hdiff x fun h' => h'.elim hxA hxB]
      exact Metric.mem_ball_self one_pos⟩
    obtain ⟨W, u, hu, hW⟩ := hmult x (fun h' => h'.elim hxA hxB) (φ (ι x)) R hR hxR fun v hv => by
      obtain ⟨hy, hyx⟩ := hv default
      set y := toMap v default
      have h1 := hl₁ y fun h' => hy (Or.inl h')
      have h2 := hl₂ y fun h' => hy (Or.inr h')
      have h3 : l₁ y - l₂ y = φ (ι y) := by
        have h4 := hdiff y hy
        simp only [Function.comp_apply] at h1 h2
        exact_mod_cast (show (l₁ y : ℝ) - l₂ y = φ (ι y) by rw [h1, h2, ← h4]; ring)
      refine h3.trans (sub_eq_zero.1 (Int.abs_lt_one_iff.1 ?_))
      have h5 : |(f₁ (ι y) - f₂ (ι y)) - φ (ι x)| < 1 := hyx
      rw [hdiff y hy] at h5
      exact_mod_cast h5
    have hjp : MapsTo j {x}ᶜ ((H₁ ∩ H₂) \ {ι x}) := fun y hy =>
      ⟨hmem y, fun h' => hy (hι.injective h')⟩
    refine ⟨singularChainPush 3 j W, singularChainPush_mem_singularChainsIn_of_forall 3 j hmem W,
      singularChainPush 2 j u, singularChainPush_mem_singularChainsIn 2 j hjp hu, ?_⟩
    rw [singularChainBoundary_singularChainPush, hW, map_sub, map_sub, map_zsmul, hζ]
  · rw [map_add, map_add, hda₁, hda₂, singularChainBoundary_singularChainPush, hc, map_sub, map_neg]
    abel

end HeegaardFloer
