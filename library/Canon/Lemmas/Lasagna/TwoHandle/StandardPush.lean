/-
Isotopies onto standard fillings for insertions and reparametrised balls.
-/
import Canon.Lemmas.Lasagna.TwoHandle.InnerBall
import Canon.Lemmas.Lasagna.TwoHandle.Moves
import Canon.Lemmas.Lasagna.UnitBall.BallCongr

/-!
# Moving insertions and reparametrised fillings to standard position

An isotopy which carries a filling to a standard one carries the fillings obtained from it by
insertion into a ball, or by reparametrising and renumbering the balls, to standard fillings, and
their diagrams are obtained from its diagram in the same way.

## Main results

* `Lasagna.HandleChart.IsStandard.exists_insertion`: insertions.
* `Lasagna.HandleChart.IsStandard.exists_of_isCarriedTo`: reparametrised balls.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter

noncomputable section

namespace Lasagna.HandleChart

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W} {T : Knot.Tube L} {H : HandleChart o g η T}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {r : ℝ}

/-- The balls of a standard filling lie in the open ball. -/
theorem IsStandard.image_ball_subset {ι : Type} [Finite ι] {Ls : ι → SphereLink}
    {D : Diagram Ls (cable T k)} {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}
    (hF : H.IsStandard r D F) {b : Ball o} (hb : b.toFun = fun p => g (r • p)) (j : ι) :
    (F.ball j).image ⊆ b.toFun '' Metric.ball 0 1 := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨(D.ball j).toFun p, D.image_subset' j (mem_image_of_mem _ hp),
    by rw [hb]; exact (hF.2.1 j p hp).symm⟩

omit [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] in
/-- The stage at time `1` of an isotopy followed by a second one. -/
theorem thenIsotopy_one (ψ χ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W) :
    ⇑(Filling.thenIsotopy ψ χ 1) = χ 1 ∘ ψ 1 := by
  show χ (Real.smoothTransition (2 * 1 - 1)) ∘ ψ (Real.smoothTransition (2 * 1)) = _
  rw [Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2 * 1 - 1),
    Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2 * 1)]

omit [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] in
/-- Composed isotopies are isotopies rel boundary. -/
theorem thenIsotopy_spec {ψ χ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ fun q : ℝ × W => ψ q.1 q.2)
    (hψ0 : ∀ x, ψ 0 x = x) (hψb : ∀ u, ∀ x ∈ (𝓡∂ 4).boundary W, ψ u x = x)
    (hχ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ fun q : ℝ × W => χ q.1 q.2)
    (hχ0 : ∀ x, χ 0 x = x) (hχb : ∀ u, ∀ x ∈ (𝓡∂ 4).boundary W, χ u x = x) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞
        (fun q : ℝ × W => Filling.thenIsotopy ψ χ q.1 q.2) ∧
      (∀ x, Filling.thenIsotopy ψ χ 0 x = x) ∧
      ∀ u, ∀ x ∈ (𝓡∂ 4).boundary W, Filling.thenIsotopy ψ χ u x = x := by
  refine ⟨?_, fun x => ?_, fun u x hx => ?_⟩
  · have ha : ContDiff ℝ ∞ fun u : ℝ => Real.smoothTransition (2 * u) :=
      Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
    have hb : ContDiff ℝ ∞ fun u : ℝ => Real.smoothTransition (2 * u - 1) :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    exact hχ.comp ((hb.contMDiff.comp contMDiff_fst).prodMk
      (hψ.comp ((ha.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)))
  · simp [Filling.thenIsotopy, Real.smoothTransition.zero_of_nonpos, hψ0, hχ0]
  · simp [Filling.thenIsotopy, hψb _ x hx, hχb _ x hx]

section Insertion

variable {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂] {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink}
  {K : SphereLink} {D₁ : Diagram L₁ K}
  {F₂ G₂ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun i : Option ι₂ => i.elim K L₂}
  {F G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (Sum.elim L₁ L₂)}
  {D₂ : Diagram (fun i : Option ι₂ => i.elim K L₂) (cable T k)}
  {ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W}

/-- **Insertions move along.**  If an isotopy carries a filling to a standard one, it carries
every insertion into it to the standard filling of the inserted diagram. -/
theorem IsStandard.exists_insertion (hG₂ : H.IsStandard r D₂ G₂) (h : IsHandleMaps o T g η)
    (hins : IsInsertion D₁ F₂.ball F₂.surface F.ball F.surface) (hψ : F₂.IsIsotopyTo ψ G₂)
    (hψF : F.IsIsotopyTo ψ G) :
    ∃ D : Diagram (Sum.elim L₁ L₂) (cable T k), H.IsStandard r D G ∧
      IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface := by
  obtain ⟨b, hb⟩ := h.exists_innerBall hG₂.1
  obtain ⟨-, -, -, hball₂, hc₂, hf₂, hn₂⟩ := hψ
  obtain ⟨-, -, -, hball, hc, hf, hn⟩ := hψF
  obtain ⟨hl, hr', hu, huf, hun⟩ := hins
  set c := G₂.ball none
  set c' := F₂.ball none
  have hD₁ : ∀ j, (D₁.ball j).image ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun j => (D₁.image_subset' j).trans ball_subset_closedBall
  have hcc : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, ψ 1 (c'.toFun p) = c.toFun p :=
    hball₂ none
  have hct : ∀ v : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)),
      v.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1) (tangentMap (𝓡 4) (𝓡∂ 4) c'.toFun v) =
          tangentMap (𝓡 4) (𝓡∂ 4) c.toFun v := fun v hv => by
    rw [← tangentMap_comp_at v ((ψ 1).mdifferentiable (by simp) _) (c'.mdifferentiableAt_toFun hv)]
    exact tangentMap_eq_of_eqOn_closedBall (fun p hp => hcc p hp) hv
      (((ψ 1).mdifferentiable (by simp) _).comp _ (c'.mdifferentiableAt_toFun hv))
      (c.mdifferentiableAt_toFun hv)
  have hGc : G.surface.carrier = G₂.surface.carrier ∪ c.toFun '' D₁.surface.carrier := by
    rw [← hc, hu, image_union, hc₂, image_image]
    exact congrArg _ (image_congr fun p hp => hcc p (D₁.carrier_subset' hp))
  have hGf : G.surface.frames = G₂.surface.frames ∪
      Prod.map (tangentMap (𝓡 4) (𝓡∂ 4) c.toFun) (tangentMap (𝓡 4) (𝓡∂ 4) c.toFun) ''
        D₁.surface.frames := by
    rw [← hf, huf, image_union, hf₂, image_image]
    exact congrArg _ (image_congr fun q hq => Prod.ext
      (hct _ (D₁.carrier_subset' (D₁.surface.proj_mem_carrier_of_mem_frames hq).1))
      (hct _ (D₁.carrier_subset' (D₁.surface.proj_mem_carrier_of_mem_frames hq).2)))
  have hGn : G.surface.normal =
      G₂.surface.normal ∪ tangentMap (𝓡 4) (𝓡∂ 4) c.toFun '' D₁.surface.normal := by
    rw [← hn, hun, image_union, hn₂, image_image]
    exact congrArg _ (image_congr fun v hv =>
      hct _ (D₁.carrier_subset' (D₁.surface.proj_mem_carrier_of_mem_normal hv)))
  have hGb₁ : ∀ j, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (G.ball (.inl j)).toFun p = c.toFun ((D₁.ball j).toFun p) := fun j p hp => by
    rw [← hball (.inl j) p hp, hl j p hp, hcc _ (hD₁ j (mem_image_of_mem _ hp))]
  have hGb₂ : ∀ j, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (G.ball (.inr j)).toFun p = (G₂.ball (some j)).toFun p := fun j p hp => by
    rw [← hball (.inr j) p hp, hr' j p hp, hball₂ (some j) p hp]
  have hsub : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      c.toFun p ∈ b.toFun '' Metric.ball 0 1 := fun p hp =>
    hG₂.image_ball_subset hb none (mem_image_of_mem _ hp)
  obtain ⟨D, hD⟩ := hG₂.exists_of_agree (F' := G) h hb
    (by
      rintro (j | j) _ ⟨p, hp, rfl⟩
      · rw [hGb₁ j p hp]; exact hsub _ (hD₁ j (mem_image_of_mem _ hp))
      · rw [hGb₂ j p hp]; exact hG₂.image_ball_subset hb (some j) (mem_image_of_mem _ hp))
    (by
      rw [hGc, union_sdiff_distrib, union_eq_left]
      rintro x ⟨⟨p, hp, rfl⟩, hx⟩
      exact absurd (hsub p (D₁.carrier_subset' hp)) hx)
    (fun q hq => by
      rw [hGf]
      refine ⟨fun h' => h'.resolve_right ?_, Or.inl⟩
      rintro ⟨p, hp, rfl⟩
      exact hq (hsub _ (D₁.carrier_subset' (D₁.surface.proj_mem_carrier_of_mem_frames hp).1)))
    (fun v hv => by
      rw [hGn]
      refine ⟨fun h' => h'.resolve_right ?_, Or.inl⟩
      rintro ⟨p, hp, rfl⟩
      exact hv (hsub _ (D₁.carrier_subset' (D₁.surface.proj_mem_carrier_of_mem_normal hp))))
  obtain ⟨hDc, hDf, hDn⟩ := hD.inter_image h hb
  obtain ⟨hD₂c, hD₂f, hD₂n⟩ := hG₂.inter_image h hb
  have hcd : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      c.toFun p = b.toFun ((D₂.ball none).toFun p) := fun p hp => by
    rw [hb]; exact hG₂.2.1 none p hp
  have hnone : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (D₂.ball none).toFun p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun p hp =>
    ball_subset_closedBall (D₂.image_subset' none (mem_image_of_mem _ hp))
  have htd : ∀ v : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)),
      v.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        tangentMap (𝓡 4) (𝓡∂ 4) c.toFun v = tangentMap (𝓡 4) (𝓡∂ 4) b.toFun
          (tangentMap (𝓡 4) (𝓡 4) (D₂.ball none).toFun v) := fun v hv => by
    rw [← tangentMap_comp_at v (b.mdifferentiableAt_toFun (hnone _ hv))
      ((D₂.ball none).mdifferentiableAt_toFun hv)]
    exact tangentMap_eq_of_eqOn_closedBall (fun p hp => hcd p hp) hv
      (c.mdifferentiableAt_toFun hv)
      ((b.mdifferentiableAt_toFun (hnone _ hv)).comp _
        ((D₂.ball none).mdifferentiableAt_toFun hv))
  refine ⟨D, hD, fun j p hp => ?_, fun j p hp => ?_, ?_, ?_, ?_⟩
  · refine b.injOn_closedBall (ball_subset_closedBall (D.image_subset' _ (mem_image_of_mem _ hp)))
      (hnone _ (hD₁ j (mem_image_of_mem _ hp))) ?_
    rw [← hcd _ (hD₁ j (mem_image_of_mem _ hp)), ← hGb₁ j p hp, hb]
    exact (hD.2.1 (.inl j) p hp).symm
  · refine b.injOn_closedBall (ball_subset_closedBall (D.image_subset' _ (mem_image_of_mem _ hp)))
      (ball_subset_closedBall (D₂.image_subset' (some j) (mem_image_of_mem _ hp))) ?_
    rw [hb]
    exact (hD.2.1 (.inr j) p hp).symm.trans ((hGb₂ j p hp).trans (hG₂.2.1 (some j) p hp))
  · refine (b.injOn_closedBall.image_eq_image_iff D.carrier_subset' (union_subset
      D₂.carrier_subset' ?_)).1 ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact hnone p (D₁.carrier_subset' hp)
    · rw [← hDc, hGc, union_inter_distrib_right, hD₂c, image_union, image_image]
      congr 1
      rw [inter_eq_left.2 (by
        rintro _ ⟨p, hp, rfl⟩
        exact image_mono ball_subset_closedBall (hsub p (D₁.carrier_subset' hp)))]
      exact image_congr fun p hp => hcd p (D₁.carrier_subset' hp)
  · have hinj : InjOn (Prod.map (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun)
        (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun))
        {q | q.1.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∧
          q.2.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1} := fun q hq q' hq' e =>
      Prod.ext (b.injOn_tangentMap hq.1 hq'.1 (congrArg Prod.fst e))
        (b.injOn_tangentMap hq.2 hq'.2 (congrArg Prod.snd e))
    refine (hinj.image_eq_image_iff (fun q hq =>
      ⟨D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_frames hq).1,
        D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_frames hq).2⟩)
      (union_subset (fun q hq =>
        ⟨D₂.carrier_subset' (D₂.surface.proj_mem_carrier_of_mem_frames hq).1,
          D₂.carrier_subset' (D₂.surface.proj_mem_carrier_of_mem_frames hq).2⟩) ?_)).1 ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨hnone _ (D₁.carrier_subset' (D₁.surface.proj_mem_carrier_of_mem_frames hq).1),
        hnone _ (D₁.carrier_subset' (D₁.surface.proj_mem_carrier_of_mem_frames hq).2)⟩
    · rw [← hDf, hGf, image_union, ← hD₂f, image_image]
      ext q
      constructor
      · rintro ⟨hq | ⟨p, hp, rfl⟩, hq'⟩
        · exact Or.inl ⟨hq, hq'⟩
        · exact Or.inr ⟨p, hp, Prod.ext
            (htd _ (D₁.carrier_subset' (D₁.surface.proj_mem_carrier_of_mem_frames hp).1)).symm
            (htd _ (D₁.carrier_subset' (D₁.surface.proj_mem_carrier_of_mem_frames hp).2)).symm⟩
      · rintro (⟨hq, hq'⟩ | ⟨p, hp, rfl⟩)
        · exact ⟨Or.inl hq, hq'⟩
        · have h1 := D₁.carrier_subset' (D₁.surface.proj_mem_carrier_of_mem_frames hp).1
          refine ⟨Or.inr ⟨p, hp, Prod.ext (htd _ h1)
            (htd _ (D₁.carrier_subset' (D₁.surface.proj_mem_carrier_of_mem_frames hp).2))⟩, ?_⟩
          exact mem_image_of_mem _ (hnone _ h1)
  · refine (b.injOn_tangentMap.image_eq_image_iff
      (fun v hv => D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_normal hv))
      (union_subset (fun v hv =>
        D₂.carrier_subset' (D₂.surface.proj_mem_carrier_of_mem_normal hv)) ?_)).1 ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact hnone _ (D₁.carrier_subset' (D₁.surface.proj_mem_carrier_of_mem_normal hv))
    · rw [← hDn, hGn, image_union, ← hD₂n, image_image]
      ext q
      constructor
      · rintro ⟨hq | ⟨p, hp, rfl⟩, hq'⟩
        · exact Or.inl ⟨hq, hq'⟩
        · exact Or.inr ⟨p, hp,
            (htd _ (D₁.carrier_subset' (D₁.surface.proj_mem_carrier_of_mem_normal hp))).symm⟩
      · rintro (⟨hq, hq'⟩ | ⟨p, hp, rfl⟩)
        · exact ⟨Or.inl hq, hq'⟩
        · have h1 := D₁.carrier_subset' (D₁.surface.proj_mem_carrier_of_mem_normal hp)
          exact ⟨Or.inr ⟨p, hp, htd _ h1⟩, mem_image_of_mem _ (hnone _ h1)⟩

end Insertion

section Carried

variable {ι ι' : Type} [Finite ι] [Finite ι'] {Ls : ι → SphereLink} {Ls' : ι' → SphereLink}
  {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}
  {F' G' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls'}
  {D' : Diagram Ls' (cable T k)} {e : ι ≃ ι'}
  {c : ι → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {ψ χ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W}

/-- **Reparametrised balls move along.**  A filling carried by an isotopy to another up to
renumbering and reparametrising the balls follows the isotopies of the latter onto standard
fillings, the one after the other, and the diagrams differ in the same way. -/
theorem IsStandard.exists_of_isCarriedTo (hG' : H.IsStandard r D' G') (h : IsHandleMaps o T g η)
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ fun q : ℝ × W => ψ q.1 q.2)
    (hψ0 : ∀ x, ψ 0 x = x) (hψb : ∀ u, ∀ x ∈ (𝓡∂ 4).boundary W, ψ u x = x)
    (hF : IsCarriedTo (ψ 1) e c F.ball Ls F.surface F'.ball Ls' F'.surface)
    (hχ : F'.IsIsotopyTo χ G') :
    ∃ (φ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W) (G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls)
      (D : Diagram Ls (cable T k)), F.IsIsotopyTo φ G ∧ H.IsStandard r D G ∧
      IsCarriedTo (Diffeomorph.refl (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞) e c D.ball Ls D.surface
        D'.ball Ls' D'.surface ∧ φ = Filling.thenIsotopy ψ χ := by
  obtain ⟨b, hb⟩ := h.exists_innerBall hG'.1
  obtain ⟨hχs, hχ0, hχb, hχball, hχc, hχf, hχn⟩ := hχ
  obtain ⟨hc, hf, hn, hball, hsph, hc', hL⟩ := hF
  obtain ⟨hφ, hφ0, hφb⟩ := thenIsotopy_spec hψ hψ0 hψb hχs hχ0 hχb
  obtain ⟨G, hG, hGball, -⟩ := F.exists_isIsotopyTo hφ hφ0 hφb
  have h1 : ⇑(Filling.thenIsotopy ψ χ 1) = χ 1 ∘ ψ 1 := thenIsotopy_one ψ χ
  have ht : tangentMap (𝓡∂ 4) (𝓡∂ 4) (Filling.thenIsotopy ψ χ 1) =
      tangentMap (𝓡∂ 4) (𝓡∂ 4) (χ 1) ∘ tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1) := by
    rw [h1]
    exact tangentMap_comp ((χ 1).mdifferentiable (by simp)) ((ψ 1).mdifferentiable (by simp))
  have hGc : G.surface.carrier = G'.surface.carrier := by
    rw [← hG.2.2.2.2.1, h1, image_comp, hc, hχc]
  have hGf : G.surface.frames = G'.surface.frames := by
    rw [← hG.2.2.2.2.2.1, ht, ← hχf, ← hf, image_image]
    rfl
  have hGn : G.surface.normal = G'.surface.normal := by
    rw [← hG.2.2.2.2.2.2, ht, image_comp, hn, hχn]
  have himg : ∀ i, (G.ball i).image = (G'.ball (e i)).image := fun i => by
    rw [← image_image_ball hG i, h1, image_comp, hball i]
    show χ 1 '' ((F'.ball (e i)).toFun '' closedBall 0 1) = _
    rw [image_image]
    exact image_congr fun p hp => hχball (e i) p hp
  obtain ⟨D, hD⟩ := hG'.exists_of_agree (F' := G) h hb
    (fun i => himg i ▸ hG'.image_ball_subset hb (e i)) (by rw [hGc])
    (fun q _ => by rw [hGf]) (fun v _ => by rw [hGn])
  obtain ⟨hDc, hDf, hDn⟩ := hD.inter_image h hb
  obtain ⟨hD'c, hD'f, hD'n⟩ := hG'.inter_image h hb
  refine ⟨_, G, D, hG, hD, ⟨?_, ?_, ?_, fun i => ?_, fun i p => ?_, hc', hL⟩, rfl⟩
  · rw [Diffeomorph.coe_refl, image_id]
    refine (b.injOn_closedBall.image_eq_image_iff D.carrier_subset' D'.carrier_subset').1 ?_
    rw [← hDc, ← hD'c, hGc]
  · simp only [Diffeomorph.coe_refl, tangentMap_id, Prod.map_id, image_id]
    have hinj : InjOn (Prod.map (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun)
        (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun))
        {q | q.1.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∧
          q.2.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1} := fun q hq q' hq' e' =>
      Prod.ext (b.injOn_tangentMap hq.1 hq'.1 (congrArg Prod.fst e'))
        (b.injOn_tangentMap hq.2 hq'.2 (congrArg Prod.snd e'))
    refine (hinj.image_eq_image_iff (fun q hq =>
      ⟨D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_frames hq).1,
        D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_frames hq).2⟩) fun q hq =>
      ⟨D'.carrier_subset' (D'.surface.proj_mem_carrier_of_mem_frames hq).1,
        D'.carrier_subset' (D'.surface.proj_mem_carrier_of_mem_frames hq).2⟩).1 ?_
    rw [← hDf, ← hD'f, hGf]
  · simp only [Diffeomorph.coe_refl, tangentMap_id, image_id]
    refine (b.injOn_tangentMap.image_eq_image_iff
      (fun v hv => D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_normal hv))
      fun v hv => D'.carrier_subset' (D'.surface.proj_mem_carrier_of_mem_normal hv)).1 ?_
    rw [← hDn, ← hD'n, hGn]
  · rw [Diffeomorph.coe_refl, image_id]
    refine (b.injOn_closedBall.image_eq_image_iff ((D.image_subset' i).trans ball_subset_closedBall)
      ((D'.image_subset' (e i)).trans ball_subset_closedBall)).1 ?_
    rw [Ball.image, Ball.image, image_image, image_image, hb]
    refine ((image_congr fun p hp => (hD.2.1 i p hp).symm).trans (himg i)).trans ?_
    exact image_congr fun p hp => hG'.2.1 (e i) p hp
  · refine b.injOn_closedBall
      (ball_subset_closedBall (D.image_subset' i (mem_image_of_mem _ (sphere_subset_closedBall p.2))))
      (ball_subset_closedBall (D'.image_subset' (e i)
        (mem_image_of_mem _ (sphere_subset_closedBall (c i p).2)))) ?_
    rw [hb]
    refine (hD.2.1 i p (sphere_subset_closedBall p.2)).symm.trans (Eq.trans ?_
      (hG'.2.1 (e i) (c i p) (sphere_subset_closedBall (c i p).2)))
    rw [hGball, h1, Function.comp_apply,
      show ψ 1 ((F.ball i).toFun p) = (F'.ball (e i)).toFun (c i p) from hsph i p]
    exact hχball (e i) _ (sphere_subset_closedBall (c i p).2)

end Carried

end Lasagna.HandleChart

end
