import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.MOV.Proofs.StronglyAdmissibleInvariant

/-!
# Dual maps at a bend

The two surfaces of a bend agree off the core of the chart, on which a map to the circle has a
real lift, so the lifts of a map off the circles at the bend give lifts on the surface at the side
and these extend over the centre.  So a map dual to a function at the bend is dual at the side to
one with the same values off the centre (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, Proposition 2.15 and Theorem 10.2).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.HFInvariance.exists_isDual_pullback`: the pulled back
  duality. -/

open Set Function Filter Metric Topology

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.HFInvariance

open FurtherProofs.DInvariant

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV FurtherProofs.DInvariant.FloerAnalysis.MOV
  _root_.FloerAnalysis.MOV.Stage FurtherProofs.DInvariant.FloerAnalysis.MOV.Stage
  FloerAnalysis.SpinAdmissible

open Canon Canon.BirthModel Manifold3 _root_.HeegaardFloer.HasChernPairing

variable {M : Canon.ClosedOrientedManifold 3} {A B : Stage M}

/-- A map of stabilisations at the centre of a chart away from a family carries its circles into
those of the stabilised family, and no other point off the centre. -/
theorem mem_circleSet_iff_of_stabilisation {ψ : OpenPartialHomeomorph M.carrier Space}
    {q : A.diagram.Surface} {f : OpenPartialHomeomorph A.diagram.Surface B.diagram.Surface}
    (hsrc : f.source = {q}ᶜ) (hq : A.map q ∈ ψ.source)
    {γ : Fin A.diagram.d → Circle → A.diagram.Surface}
    {δ : Fin B.diagram.d → Circle → B.diagram.Surface} {j : Fin B.diagram.d}
    (hd : ∀ i, Disjoint ψ.source (range (A.map ∘ γ i))) (hj : range (δ j) ⊆ f.targetᶜ)
    (heq : range (range ∘ δ) = insert (range (δ j)) (range fun i => range (f ∘ γ i))) :
    q ∉ circleSet γ ∧ ∀ x ∈ f.source, x ∈ circleSet γ ↔ f x ∈ circleSet δ := by
  have hqγ : q ∉ circleSet γ := fun hm => by
    obtain ⟨i, v, hv⟩ := mem_iUnion.1 hm
    exact disjoint_left.1 (hd i) hq ⟨v, congrArg A.map hv⟩
  have hset : circleSet δ = range (δ j) ∪ f '' circleSet γ := by
    rw [circleSet, circleSet, ← sUnion_range,
      show (fun i => range (δ i)) = range ∘ δ from rfl, heq, sUnion_insert, sUnion_range,
      image_iUnion]
    simp only [range_comp]
  refine ⟨hqγ, fun x hx => ⟨fun hm => hset ▸ .inr (mem_image_of_mem f hm), fun hm => ?_⟩⟩
  rcases hset.le hm with hm | ⟨y, hy, hye⟩
  · exact absurd (f.map_source hx) (hj hm)
  · exact f.injOn (hsrc ▸ fun h' => hqγ (h' ▸ hy)) hx hye ▸ hy

/-- **Duality follows bends**: a map dual to a function at the bend is dual at the side to one
with the same values off the centre. -/
theorem exists_isDual_pullback (o : Manifold.Orientation (𝓡 3) M.carrier) (hA : IsSide A.side)
    {ψ : OpenPartialHomeomorph M.carrier Space} (hψ : IsBendChart ∅ A.side B.side ψ)
    {q : A.diagram.Surface} {f : OpenPartialHomeomorph A.diagram.Surface B.diagram.Surface}
    (hq : A.map q = ψ.symm 0)
    (hl : ∀ i, Disjoint ψ.source (range (A.map ∘ A.diagram.lower i)))
    (hu : ∀ j, Disjoint ψ.source (range (A.map ∘ A.diagram.upper j)))
    (hmap : A.diagram.IsStabilisationMap B.diagram q f)
    (hfix : ∀ x, (A.map x ∈ ψ.source → 71 ≤ ‖ψ (A.map x)‖) →
      x ∈ f.source ∧ B.map (f x) = A.map x)
    (θ : C(M.carrier, Circle)) {T' : M.carrier → ℤ}
    (hdual : IsDual (closure B.side) B.sideᶜ (fun i => B.map ∘ B.diagram.lower i)
      (fun i => B.map ∘ B.diagram.upper i) T' fun y => (θ y : ℂ)) :
    ∃ T : A.diagram.Surface → ℤ,
      IsDual (closure A.side) A.sideᶜ (fun i => A.map ∘ A.diagram.lower i)
        (fun i => A.map ∘ A.diagram.upper i) (extend A.map T 0) (fun y => (θ y : ℂ)) ∧
      (∀ x ∉ circleSet A.diagram.lower ∪ circleSet A.diagram.upper, x ≠ q →
        f x ∉ circleSet B.diagram.lower ∪ circleSet B.diagram.upper ∧ T x = T' (B.map (f x))) ∧
      ∀ y ∈ f.target, y ∉ circleSet B.diagram.lower ∪ circleSet B.diagram.upper →
        f.symm y ∉ circleSet A.diagram.lower ∪ circleSet A.diagram.upper := by
  obtain ⟨a, b, -, -, -, hsrc, htgt, -, -, -, hlo, hup⟩ := hmap
  obtain ⟨g₁, g₂, hg₁, hg₂, hgθ₁, hgθ₂, hgφ⟩ := exists_surface_lifts hdual
  rw [B.surface_sdiff_circleSet] at hg₁ hg₂ hgθ₁ hgθ₂
  rw [B.surface_sdiff_circles] at hgφ
  have hq0 : A.map q ∈ ψ.source :=
    hq ▸ ψ.map_target (hψ.2.1 (mem_closedBall_self (by norm_num)))
  obtain ⟨hqa, hiA⟩ := mem_circleSet_iff_of_stabilisation hsrc hq0 hl (j := a)
    (by rw [htgt, compl_compl]; exact subset_union_left) hlo
  obtain ⟨hqb, hiB⟩ := mem_circleSet_iff_of_stabilisation hsrc hq0 hu (j := b)
    (by rw [htgt, compl_compl]; exact subset_union_right) hup
  have hclA : IsClosed (circleSet A.diagram.lower) :=
    isClosed_iUnion_of_finite fun i => (A.diagram.isClosed_circles i).1
  have hclB : IsClosed (circleSet A.diagram.upper) :=
    isClosed_iUnion_of_finite fun i => (A.diagram.isClosed_circles i).2
  -- the lifts on the surface at the side
  obtain ⟨c, hc, hcθ⟩ := exists_bend_correction hψ hsrc hfix θ
  have key : ∀ {C : Set A.diagram.Surface} {C' : Set B.diagram.Surface} {g : M.carrier → ℝ},
      IsClosed C → q ∉ C → (∀ x ∈ f.source, x ∈ C ↔ f x ∈ C') →
      ContinuousOn g (B.map '' C'ᶜ) →
      (∀ y ∈ B.map '' C'ᶜ, (θ y : ℂ) = Circle.exp (2 * π * g y)) →
      ∃ F : A.diagram.Surface → ℝ, ContinuousOn F Cᶜ ∧
        (∀ x ∈ Cᶜ \ {q}, F x = g (B.map (f x)) + c x) ∧
        ∀ x ∉ C, θ (A.map x) = Circle.exp (2 * π * F x) := by
    intro C C' g hC hqC hCC' hg hgθ
    have hmem : ∀ x ∈ Cᶜ \ {q}, x ∈ f.source ∧ B.map (f x) ∈ B.map '' C'ᶜ := fun x hx =>
      ⟨hsrc ▸ hx.2, mem_image_of_mem _ fun h' => hx.1 ((hCC' x (hsrc ▸ hx.2)).2 h')⟩
    obtain ⟨F, hF, hFe, hFθ⟩ := exists_lift_extend (θ := fun x => (θ (A.map x) : ℂ))
      (continuous_subtype_val.comp (θ.continuous.comp A.placed.isEmbedding.continuous))
      (fun x => Circle.norm_coe _) hC.isOpen_compl hqC
      (F := fun x => g (B.map (f x)) + c x)
      ((hg.comp (B.placed.isEmbedding.continuous.comp_continuousOn
        (f.continuousOn.mono fun x hx => (hmem x hx).1)) fun x hx => (hmem x hx).2).add
          (hc.mono fun x hx => hx.2))
      fun x hx => by
        rw [hcθ x hx.2, mul_add, Circle.exp_add, Circle.coe_mul, Circle.coe_mul,
          ← hgθ _ (hmem x hx).2]
    exact ⟨F, hF, hFe, fun x hx => Circle.ext (hFθ x hx)⟩
  obtain ⟨F₁, hF₁, hFg₁, hFθ₁⟩ := key hclA hqa hiA hg₁ hgθ₁
  obtain ⟨F₂, hF₂, hFg₂, hFθ₂⟩ := key hclB hqb hiB hg₂ hgθ₂
  set Z : Set A.diagram.Surface := circleSet A.diagram.lower ∪ circleSet A.diagram.upper with hZ
  set T : A.diagram.Surface → ℤ := fun x => ⌊F₁ x - F₂ x⌋
  have hint : ∀ x ∉ Z, F₁ x - F₂ x = T x := fun x hx => by
    obtain ⟨k, hk⟩ := exists_int_of_exp_eq (congrArg Subtype.val
      ((hFθ₁ x fun h' => hx (.inl h')).symm.trans (hFθ₂ x fun h' => hx (.inr h'))))
    simp only [T, hk, Int.floor_intCast]
  refine ⟨T, isDual_of_lifts o A hA θ hF₁ hF₂ hFθ₁ hFθ₂ hint, fun x hx hxq => ?_,
    fun y hy hyZ h' => hyZ ?_⟩
  · have hxs : x ∈ f.source := hsrc ▸ hxq
    have hfx : f x ∉ circleSet B.diagram.lower ∪ circleSet B.diagram.upper := fun h' =>
      hx (h'.imp (hiA x hxs).2 (hiB x hxs).2)
    refine ⟨hfx, ?_⟩
    have := hgφ _ (mem_image_of_mem _ hfx)
    have h' := hint x hx
    rw [hFg₁ x ⟨fun h' => hx (.inl h'), hxq⟩, hFg₂ x ⟨fun h' => hx (.inr h'), hxq⟩] at h'
    exact_mod_cast show ((T x : ℤ) : ℝ) = T' (B.map (f x)) by linarith
  · have := h'.imp (hiA _ (f.map_target hy)).1 (hiB _ (f.map_target hy)).1
    rwa [f.right_inv hy] at this

end FurtherProofs.DInvariant.FloerTheory.HFInvariance

end
