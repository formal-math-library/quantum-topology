/-
A diagram with empty output link, added to a filling inside a ball away from it.
-/
import Canon.Lasagna.SkeinModule
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Lasagna.SphereSquare.Dots.SurfaceUnion
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Canon.Lemmas.Lasagna.UnitBall.Image

/-!
# Adding a diagram to a filling

A ball which meets neither the surface nor the balls of a filling is an input ball with empty
link of a second filling.  A diagram with empty output link, put into it by the parametrisation,
makes a third one, the insertion of the diagram into the second.

## Main results

* `Lasagna.Diagram.carrier_subset_ball`: a diagram with empty output stays in the open ball.
* `Lasagna.Filling.exists_addDiagram`: the two fillings.
-/

open scoped Manifold ContDiff
open Set Metric Function

noncomputable section

namespace Lasagna

/-- A diagram with empty output link has its surface in the open unit ball. -/
theorem Diagram.carrier_subset_ball {ι : Type} [Finite ι] {L : ι → SphereLink}
    (D : Diagram L SphereLink.empty) :
    D.surface.carrier ⊆ Metric.ball 0 1 := fun x hx => by
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 (D.carrier_subset' hx)) with h | h
  · exact mem_ball_zero_iff.2 h
  · have hs : x ∈ D.surface.carrier ∩ range Ball.standard.sphereMap :=
      ⟨hx, ⟨x, mem_sphere_zero_iff_norm.2 h⟩, rfl⟩
    rw [D.crosses_standard'.1, OrientedFramedLink.carrier_empty, image_empty] at hs
    exact hs.elim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W} {bd : OrientedFramedLink I W}

/-- A ball away from a filling, with a diagram of empty output link inserted into it. -/
theorem Filling.exists_addDiagram {ι ι₁ : Type} [Finite ι] [Finite ι₁] {L : ι → SphereLink}
    {L₁ : ι₁ → SphereLink} (F₀ : Filling o bd L) (D : Diagram L₁ SphereLink.empty) (b : Ball o)
    (hb : ∀ i, Disjoint b.image (F₀.ball i).image) (hbS : Disjoint b.image F₀.surface.carrier) :
    ∃ (F₂ : Filling o bd fun i : Option ι => i.elim SphereLink.empty L)
      (F : Filling o bd (Sum.elim L₁ L)),
      IsInsertion D F₂.ball F₂.surface F.ball F.surface ∧ F₂.ball none = b ∧
        (∀ i, F₂.ball (some i) = F₀.ball i) ∧ F₂.surface = F₀.surface ∧
        (∀ i, F.ball (.inr i) = F₀.ball i) ∧
        ∀ j, (F.ball (.inl j)).toFun = b.toFun ∘ (D.ball j).toFun := by
  obtain ⟨U, hU, hcU, hsm, hinj, hp, hint⟩ := b.exists_open'
  have hDU : D.surface.carrier ⊆ U := D.carrier_subset'.trans hcU
  have hmd : ∀ x ∈ U, MDifferentiableAt (𝓡 4) I b.toFun x := fun x hx =>
    (hsm.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  obtain ⟨S₁, hc₁, hb₁, hf₁, hn₁⟩ := D.surface.exists_image hU.uniqueMDiffOn hDU hsm
    (hinj.mono hDU) fun x hx => by
      rw [mfderivWithin_of_isOpen hU (hDU hx)]
      obtain ⟨A, hA, -⟩ := hp x (hDU hx)
      exact fun v w h => A.injective ((hA v).trans (h.trans (hA w).symm))
  have htm : ∀ v : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)),
      v.proj ∈ D.surface.carrier →
        tangentMapWithin (𝓡 4) I b.toFun U v = tangentMap (𝓡 4) I b.toFun v := fun v hv =>
    tangentMapWithin_eq_tangentMap (hU.uniqueMDiffWithinAt (hDU hv)) (hmd _ (hDU hv))
  have hf₁' : S₁.frames =
      Prod.map (tangentMap (𝓡 4) I b.toFun) (tangentMap (𝓡 4) I b.toFun) '' D.surface.frames :=
    hf₁.trans (image_congr fun p hp' => Prod.ext (htm _ (D.surface.proj_mem_carrier_of_mem_frames hp').1)
      (htm _ (D.surface.proj_mem_carrier_of_mem_frames hp').2))
  have hn₁' : S₁.normal = tangentMap (𝓡 4) I b.toFun '' D.surface.normal :=
    hn₁.trans (image_congr fun v hv => htm _ (D.surface.proj_mem_carrier_of_mem_normal hv))
  have hS₁ : S₁.carrier ⊆ b.image := hc₁ ▸ image_mono D.carrier_subset'
  obtain ⟨S, hc, hbd, hf, hn⟩ :=
    F₀.surface.exists_union S₁ (hbS.symm.mono_right hS₁)
  choose β hβ using fun j => (D.ball j).exists_image (o' := o) hU
    ((D.image_subset' j).trans (ball_subset_closedBall.trans hcU)) hsm hinj
    (fun x hx _ => hp x hx) fun x hx _ => hint x hx
  have hDc : ∀ j, (D.ball j).image ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun j =>
    (D.image_subset' j).trans ball_subset_closedBall
  have himg : ∀ j, (β j).image = b.toFun '' (D.ball j).image := fun j => by
    rw [Ball.image, hβ, image_comp]
    rfl
  have hβb : ∀ j, (β j).image ⊆ b.image := fun j => himg j ▸ image_mono (hDc j)
  have hsph : ∀ j, (β j).sphereMap = b.toFun ∘ (D.ball j).sphereMap := fun j =>
    funext fun p => congrFun (hβ j) p
  have hrange : ∀ j, range (β j).sphereMap ⊆ b.image := fun j => range_subset_iff.2 fun p =>
    hβb j (mem_image_of_mem _ (sphere_subset_closedBall p.2))
  have hrange₀ : ∀ i, range (F₀.ball i).sphereMap ⊆ (F₀.ball i).image := fun i =>
    range_subset_iff.2 fun p => mem_image_of_mem _ (sphere_subset_closedBall p.2)
  let F₂ : Filling o bd fun i : Option ι => i.elim SphereLink.empty L :=
    { ball := fun i => i.elim b F₀.ball
      surface := F₀.surface
      disjoint' := fun i k hik => match i, k with
        | none, none => (hik rfl).elim
        | none, some k => hb k
        | some i, none => (hb i).symm
        | some i, some k => F₀.disjoint' fun h => hik (congrArg some h)
      inter_image' := fun i => match i with
        | none => by simpa using disjoint_iff_inter_eq_empty.1 hbS.symm
        | some i => F₀.inter_image' i
      crosses' := fun i => match i with
        | none => ⟨by
            have hr : range b.sphereMap ⊆ b.image := range_subset_iff.2 fun p =>
              mem_image_of_mem _ (sphere_subset_closedBall p.2)
            simpa using disjoint_iff_inter_eq_empty.1 (hbS.symm.mono_right hr),
          fun v hv => hv.elim, by simp [OrientedFramedLink.empty]⟩
        | some i => F₀.crosses' i
      inter_boundary' := F₀.inter_boundary'
      crosses_boundary' := F₀.crosses_boundary'
      framing_boundary' := F₀.framing_boundary'
      boundary_eq' := F₀.boundary_eq'.trans (by
        congr 1
        ext x
        simp [Option.exists]) }
  let F : Filling o bd (Sum.elim L₁ L) :=
    { ball := Sum.elim β F₀.ball
      surface := S
      disjoint' := fun i k hik => match i, k with
        | .inl j, .inl l => by
          have hjl : j ≠ l := fun h => hik (congrArg Sum.inl h)
          show Disjoint (β j).image (β l).image
          rw [himg, himg, disjoint_iff_inter_eq_empty,
            ← (hinj.mono hcU).image_inter (hDc j) (hDc l), (D.disjoint' hjl).inter_eq, image_empty]
        | .inl j, .inr k => (hb k).mono_left (hβb j)
        | .inr i, .inl l => (hb i).symm.mono_right (hβb l)
        | .inr i, .inr k => F₀.disjoint' fun h => hik (congrArg Sum.inr h)
      inter_image' := fun i => match i with
        | .inl j => by
          show S.carrier ∩ (β j).image = (β j).sphereMap '' (L₁ j).carrier
          rw [hc, union_inter_distrib_right,
            (hbS.symm.mono_right (hβb j)).inter_eq, empty_union, hc₁, himg,
            ← (hinj.mono hcU).image_inter D.carrier_subset' (hDc j), D.inter_image' j, hsph,
            image_comp]
        | .inr i => by
          show S.carrier ∩ (F₀.ball i).image = _
          rw [hc, union_inter_distrib_right,
            ((hb i).mono_left hS₁).inter_eq, union_empty]
          exact F₀.inter_image' i
      crosses' := fun i => match i with
        | .inl j => by
          show S.Crosses (β j) (L₁ j)
          refine ⟨?_, fun v hv => ?_, ?_⟩
          · have hr : range (D.ball j).sphereMap ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
              range_subset_iff.2 fun p =>
                hDc j (mem_image_of_mem (D.ball j).toFun (sphere_subset_closedBall p.2))
            rw [hc, union_inter_distrib_right,
              (hbS.symm.mono_right (hrange j)).inter_eq, empty_union, hc₁, hsph, range_comp,
              ← (hinj.mono hcU).image_inter D.carrier_subset' hr, (D.crosses' j).1, image_comp]
          · obtain ⟨a, ha, hfr⟩ := (D.crosses' j).2.1 v hv
            refine ⟨a, ha, hf.symm ▸ Or.inr (hf₁'.symm ▸ ⟨_, hfr, Prod.ext ?_ ?_⟩)⟩
            · rw [hβ]
              exact (tangentMap_comp_at (I := 𝓡 4)
                (⟨(v.proj : EuclideanSpace ℝ (Fin 4)), a⟩ :
                  TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
                (hmd _ (hcU (hDc j (mem_image_of_mem (D.ball j).toFun
                  (sphere_subset_closedBall v.proj.2)))))
                ((D.ball j).mdifferentiableAt_toFun (sphere_subset_closedBall v.proj.2))).symm
            · rw [hsph]
              exact (tangentMap_comp_at v (hmd _ (hcU (hDc j (mem_image_of_mem (D.ball j).toFun
                  (sphere_subset_closedBall v.proj.2)))))
                ((D.ball j).mdifferentiableAt_sphereMap v.proj)).symm
          · rintro _ ⟨v, hv, rfl⟩
            rw [hn, hn₁']
            refine Or.inr ⟨_, (D.crosses' j).2.2 (mem_image_of_mem _ hv), ?_⟩
            rw [hsph]
            exact (tangentMap_comp_at v (hmd _ (hcU (hDc j (mem_image_of_mem (D.ball j).toFun
                (sphere_subset_closedBall v.proj.2)))))
              ((D.ball j).mdifferentiableAt_sphereMap v.proj)).symm
        | .inr i => by
          show S.Crosses (F₀.ball i) (L i)
          obtain ⟨h1, h2, h3⟩ := F₀.crosses' i
          refine ⟨?_, fun v hv => ?_, ?_⟩
          · rw [hc, union_inter_distrib_right,
              (((hb i).mono_left hS₁).mono_right (hrange₀ i)).inter_eq, union_empty]
            exact h1
          · obtain ⟨a, ha, hfr⟩ := h2 v hv
            exact ⟨a, ha, hf.symm ▸ Or.inl hfr⟩
          · exact h3.trans (hn.symm ▸ subset_union_left)
      inter_boundary' := by
        rw [hc, union_inter_distrib_right, F₀.inter_boundary']
        refine union_eq_left.2 fun x hx => ?_
        obtain ⟨p, hpD, rfl⟩ := hS₁ hx.1
        exact absurd hx.2 ((I.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint p (hcU hpD)))
      crosses_boundary' := fun v hv => by
        obtain ⟨a, ha, hfr⟩ := F₀.crosses_boundary' v hv
        exact ⟨a, ha, hf.symm ▸ Or.inl hfr⟩
      framing_boundary' := fun v hv =>
        (F₀.framing_boundary' hv).imp_left fun h => hn.symm ▸ Or.inl h
      boundary_eq' := by
        rw [hbd, hb₁, D.boundary_eq', F₀.boundary_eq', OrientedFramedLink.carrier_empty,
          image_empty, empty_union, image_iUnion, iUnion_sum]
        simp only [Sum.elim_inl, Sum.elim_inr, hsph, image_comp]
        rw [union_assoc, union_comm (⋃ i, (F₀.ball i).sphereMap '' _)] }
  exact ⟨F₂, F, ⟨fun j p _ => congrFun (hβ j) p, fun i p _ => rfl,
    hc.trans (congrArg (_ ∪ ·) hc₁), hf.trans (congrArg (_ ∪ ·) hf₁'),
    hn.trans (congrArg (_ ∪ ·) hn₁')⟩, rfl, fun _ => rfl, rfl, fun _ => rfl, hβ⟩

end Lasagna

end
