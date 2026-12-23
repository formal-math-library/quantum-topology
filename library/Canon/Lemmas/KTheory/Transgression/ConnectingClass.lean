/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.CechCohomology.Exponential
import Canon.Lemmas.AlgebraicTopology.CechCohomology.Singular
import Canon.Lemmas.KTheory.Transgression.ClassExists
import Canon.Lemmas.KTheory.Transgression.FrameCocycle
import Canon.Lemmas.KTheory.Transgression.FrameVertices

/-!
# The class of a twisting is its image under the connecting maps

Unitary operators between local frames of a twisting multiply up to scalars, which form a Čech
cocycle with values in `ℂˣ`: the image of the bundle under the connecting map
`H¹(PGL(H)) → H²(GL(1))`.  The exponential sequence takes its class to an integral class of degree
three, and this is the class of the twisting.

## Main results

* `Supplements.FrameAtlas.toSingular_numbers`: the lifting class of a bundle of frames.
* `Supplements.hasTwistingClass_iff_expConnecting`: the class of a twisting.
-/

open AlgebraicTopology CechCohomology KTheory Set TopGSpace TopologicalSpace

noncomputable section

namespace Supplements

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

/-- **The lifting class is that of the integers of an atlas.** -/
theorem FrameAtlas.toSingular_numbers {Q Y : Type} [TopologicalSpace Q] [TopologicalSpace Y]
    [T2Space Y] [ParacompactSpace Y] {q : C(Q, Y)} {a : C(Q × StrongUnitary H, Q)}
    (h : IsFrameBundle q a) {U : (y : Y) → OpenNhdsOf y}
    (F : FrameAtlas q a fun y => (U y : Set Y)) {c : singularCohomologyB ℤ Y ℤ 3}
    (hc : IsLiftingClass q a c) : toSingular Y 3 F.numbers = c := by
  obtain ⟨U₁, hU₁⟩ := eventually_overlaps.1 F.numbers.2.1
  obtain ⟨U₂, hU₂⟩ := eventually_overlaps.1 F.numbers.2.2
  let W (y : Y) : OpenNhdsOf y := U y ⊓ (U₁ y ⊓ U₂ y)
  obtain ⟨t, V, hV, hQ⟩ := exists_refinement W (k := 2) (fun s N => N ⊆ W (s 0))
    (fun _ _ _ h h' => h.trans h') fun s y hy => ⟨_, (W (s 0)).isOpen.mem_nhds (hy 0), subset_rfl⟩
  have hVW : ∀ x, ∀ y ∈ V x, (V x : Set Y) ⊆ W (t y) := fun x y hy =>
    hQ ![y, x] y (Fin.forall_fin_two.2 ⟨(V y).mem, hy⟩) 1
  obtain ⟨ω, hω, hωσ⟩ := IsLiftingClass.exists_cocycle_eq_number h hc F (r := t)
    (𝒲 := range fun y => (V y : Set Y)) (by
      rintro _ ⟨x, rfl⟩ y hy
      exact (hVW x y hy).trans fun _ h => h.1)
  obtain ⟨h₁, h₂, e⟩ := exists_mk_comp_eq (fun y => (W y).isOpen) (c := F.numbers.1)
    (fun s y hy => hU₁ s y fun i => (hy i).2.1) (fun s y hy => hU₂ s y fun i => (hy i).2.2)
    (r := id) (fun y => (W y).mem) fun y => hV y (V y).mem
  refine (congrArg (toSingular Y 3) e.symm).trans (Eq.trans ?_ hω)
  refine toSingular_mk h₂ (U := fun y => ⟨⟨W (t y), (W (t y)).isOpen⟩, hV y (V y).mem⟩)
    (fun s y hy => hU₁ _ y fun i => (hy i).2.1) (fun s y hy => hU₂ (t ∘ s) y fun i => (hy i).2.2)
    (W := range fun y => (V y : Set Y)) ?_ ?_ ?_ ω.2 fun σ hσ => ?_
  · rintro _ ⟨x, rfl⟩
    exact (V x).isOpen
  · exact eq_univ_of_forall fun y => ⟨_, ⟨y, rfl⟩, (V y).mem⟩
  · rintro _ ⟨x, rfl⟩ y hy
    exact hVW x y hy
  · have e := hωσ (SingularSimplex.toMap σ) hσ (stdSimplex.vertex 0)
    rwa [SingularSimplex.ofMap_toMap] at e

/-- **The lifting class of a bundle of frames with an atlas is its image under the connecting maps**
`H¹(PGL(H)) → H²(GL(1)) → H³(ℤ)`. -/
theorem IsFrameBundle.isLiftingClass_iff_expConnecting {Q Y : Type} [TopologicalSpace Q]
    [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {q : C(Q, Y)}
    {a : C(Q × StrongUnitary H, Q)} (h : IsFrameBundle q a)
    (hF : ∃ V : (y : Y) → OpenNhdsOf y, Nonempty (FrameAtlas q a fun y => (V y : Set Y)))
    {c : singularCohomologyB ℤ Y ℤ 3} : IsLiftingClass q a c ↔
      ∃ U s u z, IsFrameCocycle q a U s u z ∧ c = toSingular Y 3 (expConnecting Y 2 z) := by
  have key : ∀ {V : (y : Y) → OpenNhdsOf y} (F : FrameAtlas q a fun y => (V y : Set Y)) {c},
      IsLiftingClass q a c → toSingular Y 3 (expConnecting Y 2 F.scalars) = c := fun F c hc =>
    (congrArg (toSingular Y 3)
      ((exists_isExpConnected _).choose_spec.unique F.isExpConnected)).trans
        (F.toSingular_numbers h hc)
  refine ⟨fun hc => ?_, ?_⟩
  · obtain ⟨V, ⟨F⟩⟩ := hF
    exact ⟨V, _, _, _, F.isFrameCocycle, (key F hc).symm⟩
  · rintro ⟨U, s, u, z, hz, rfl⟩
    obtain ⟨V, F, e⟩ := hz.exists_frameAtlas h
    obtain ⟨c, hc⟩ := h.exists_isLiftingClass
    rw [← e, key F hc]
    exact hc

variable {G X P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G X H P} {EG : TopGSpace G}

/-- **The class of a twisting is its image under the connecting maps**
`H¹(PGL(H)) → H²(GL(1)) → H³(ℤ)`: for local frames `s i` of the bundle, the unitary operators
`u i j` between them and the scalars `z` by which the products of these operators differ, the
exponential sequence takes the class of `z` to the class of the twisting. -/
theorem hasTwistingClass_iff_expConnecting (hEG : IsUniversalFree G EG)
    [T2Space ((borelConstruction EG).obj (gSpace G X continuous_smul))]
    [ParacompactSpace ((borelConstruction EG).obj (gSpace G X continuous_smul))]
    {c : singularCohomologyB ℤ ((borelConstruction EG).obj (gSpace G X continuous_smul)) ℤ 3} :
    HasTwistingClass τ EG c ↔ ∃ (U : ∀ y, OpenNhdsOf y) (s : _ → _ → _)
      (u : _ → _ → _ → StrongUnitary H) (z : cocycles _ (Additive ℂˣ) 2),
      (∀ i, ContinuousOn (s i) (U i) ∧ ∀ y ∈ U i, borelProjection τ EG (s i y) = y) ∧
      (∀ i j, ContinuousOn (u i j) (U i ∩ U j) ∧
        ∀ y ∈ (U i ∩ U j : Set _), borelAct τ EG (s i y, u i j y) = s j y) ∧
      (∀ i j k, ∀ y ∈ (U i ∩ U j ∩ U k : Set _), ((u i j y * u j k y).out : H →L[ℂ] H) =
        ((z.1 ![i, j, k] y).toMul : ℂ) • ((u i k y).out : H →L[ℂ] H)) ∧
      c = toSingular _ 3 (expConnecting _ 2 z) := by
  have h := (isFrameBundle_borelProjection τ hEG).isLiftingClass_iff_expConnecting
    (exists_frameAtlas_borelProjection τ hEG) (c := c)
  refine ⟨fun hc => ?_, fun ⟨U, s, u, z, hs, hu, hz, hc⟩ => ⟨hEG, h.2 ⟨U, s, u, z, ?_, hc⟩⟩⟩
  · obtain ⟨U, s, u, z, hz, e⟩ := h.1 hc.isLiftingClass
    exact ⟨U, s, u, z, fun i => ⟨hz.continuousOn_frame i, fun _ => hz.proj_frame⟩,
      fun i j => ⟨hz.continuousOn_transition i j, fun _ hy => hz.act_transition hy.1 hy.2⟩,
      fun i j k _ hy => hz.transition_mul hy.1.1 hy.1.2 hy.2, e⟩
  · exact ⟨fun i => (hs i).1, fun hi => (hs _).2 _ hi, fun i j => (hu i j).1,
      fun hi hj => (hu _ _).2 _ ⟨hi, hj⟩, fun hi hj hk => hz _ _ _ _ ⟨⟨hi, hj⟩, hk⟩⟩

end Supplements
