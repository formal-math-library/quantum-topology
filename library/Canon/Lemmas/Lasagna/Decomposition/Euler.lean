/-
The Euler characteristic of an inserted surface.
-/
import Canon.Lemmas.Lasagna.Decomposition.LinkEuler
import Canon.Lemmas.Bordism.SurfaceBoundaryCollar
import Canon.Lemmas.Bordism.CollaredGluingEuler
import Canon.Lemmas.Manifold.CompactHomologyFinite

/-!
# The Euler characteristic of an inserted surface

The surface made by inserting a diagram into a ball of a filling is glued from the two surfaces
along the circles of the link on the sphere of this ball.  Both surfaces have collars there, so
its Euler characteristic is the sum of the two.

## Main results

* `Manifold.exists_collar_of_isClosed_image`: a collar of part of the boundary of a surface.
* `Lasagna.eulerCharacteristic_of_isUnionAlong`: the additivity.
-/

open scoped Manifold ContDiff
open Metric Set Function AlgebraicTopology

noncomputable section

namespace Manifold

/-- Let `i` map a compact oriented surface injectively and let `a` map a compact space injectively
onto a part of the image of the boundary whose complement in it is closed.  Then the surface has a
collar over this part. -/
theorem exists_collar_of_isClosed_image {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] (oS : Orientation (𝓡∂ 2) S)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] {i : S → Y} (hi : Continuous i)
    (hinj : Injective i) {F : Type} [TopologicalSpace F] [CompactSpace F] {a : F → Y}
    (ha : Continuous a) (hainj : Injective a) (hsub : range a ⊆ i '' (𝓡∂ 2).boundary S)
    (hcl : IsClosed (i '' (𝓡∂ 2).boundary S \ range a)) :
    ∃ c : EuclideanHalfSpace 1 × F → S,
      Topology.IsOpenEmbedding c ∧ ∀ y, i (c (halfLineMk 0, y)) = a y := by
  obtain ⟨M, c, hc, hci, -, hbd⟩ := BordismB.exists_collar_of_compact oS
  let e : M.carrier → Y := fun b => i (c (halfLineMk 0, b))
  have he : Continuous e :=
    hi.comp (hc.contMDiff.continuous.comp (continuous_const.prodMk continuous_id))
  have hei : Injective e := fun b b' h => congrArg Prod.snd (hci (hinj h))
  have hre : range e = i '' (𝓡∂ 2).boundary S := by
    rw [hbd, image_image]
    ext y
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨(halfLineMk 0, b), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
    · rintro ⟨⟨t, b⟩, ht, rfl⟩
      exact ⟨b, by rw [← halfLineMk_coord t, show halfLineCoord t = 0 from ht]⟩
  choose θ hθ using fun y => hre.symm.subset (hsub (mem_range_self y))
  have hθc : Continuous θ := by
    rw [(he.isClosedEmbedding hei).isEmbedding.continuous_iff, show e ∘ θ = a from funext hθ]
    exact ha
  have hθi : Injective θ := fun y y' h => hainj ((hθ y).symm.trans ((congrArg e h).trans (hθ y')))
  have hθr : range θ = e ⁻¹' (i '' (𝓡∂ 2).boundary S \ range a)ᶜ := by
    ext b
    constructor
    · rintro ⟨y, rfl⟩ h
      exact h.2 ⟨y, (hθ y).symm⟩
    · intro hb
      obtain ⟨y, hy⟩ : e b ∈ range a := by
        by_contra h
        exact hb ⟨hre.subset (mem_range_self b), h⟩
      exact ⟨y, hei ((hθ y).trans hy)⟩
  have hθo : Topology.IsOpenEmbedding θ :=
    ⟨(hθc.isClosedEmbedding hθi).isEmbedding, hθr ▸ hcl.isOpen_compl.preimage he⟩
  refine ⟨fun q => c (q.1, θ q.2),
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hc.contMDiff.continuous hci
      hc.isOpenMap).comp (Topology.IsOpenEmbedding.id.prodMap hθo), hθ⟩

end Manifold

namespace Lasagna

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}
  {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂] {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink}
  {K : SphereLink} {bd : OrientedFramedLink I W}

/-- **Additivity.**  Let a surface be glued from one with boundary on a closed set `C` and the
spheres of disjoint balls, meeting the ball `none` only in the link `K` of its sphere, and from
the image of a diagram with output link `K` in that ball.  Its Euler characteristic is the sum of
those of the two parts. -/
theorem eulerCharacteristic_of_isUnionAlong (D : Diagram L₁ K) {b₂ : Option ι₂ → Ball o}
    {T₂ T : Surface I W} {C : Set W} (hC : IsClosed C)
    (hdis : Disjoint C (b₂ none).image)
    (hpair : Pairwise fun i j => Disjoint (b₂ i).image (b₂ j).image)
    (hinter : T₂.carrier ∩ (b₂ none).image = (b₂ none).sphereMap '' K.carrier)
    (hbdy : T₂.boundary =
      C ∪ ⋃ j : Option ι₂, (b₂ j).sphereMap '' (j.elim K L₂).carrier)
    (h : Surface.IsUnionAlong (b₂ none) T₂ D.surface T) :
    eulerCharacteristic T.carrier =
      eulerCharacteristic T₂.carrier + eulerCharacteristic D.surface.carrier := by
  obtain ⟨hcar, -⟩ := h
  obtain ⟨S₂, _, _, _, _, _, o₂, i₂, ν₂, hi₂, hinj₂, -, -, -, -, hcar₂, hbdy₂, -, -⟩ :=
    T₂.exists_parametrization'
  obtain ⟨S₁, _, _, _, _, _, o₁, i₁, ν₁, hi₁, hinj₁, -, -, -, -, hcar₁, hbdy₁, -, -⟩ :=
    D.surface.exists_parametrization'
  obtain ⟨n, ⟨eK⟩⟩ := K.exists_homeomorph_carrier
  obtain ⟨N, hN, hK0⟩ := K.exists_isHomologyFinite_carrier
  have : CompactSpace K.carrier := eK.compactSpace
  set φ := b₂ none with hφ
  obtain ⟨U, -, hU, hs, hUi, -⟩ := φ.exists_open'
  -- the two collars along the circles
  have hKc : IsCompact K.carrier := isCompact_iff_compactSpace.2 this
  have hsm : Continuous φ.sphereMap :=
    (hs.continuousOn.mono hU).comp_continuous continuous_subtype_val fun p =>
      sphere_subset_closedBall p.2
  have hsmi : Injective φ.sphereMap := fun p q hpq => Subtype.ext
    (hUi (hU (sphere_subset_closedBall p.2)) (hU (sphere_subset_closedBall q.2)) hpq)
  obtain ⟨c₁, hc₁, hc₁K⟩ := Manifold.exists_collar_of_isClosed_image o₁ hi₁.continuous hinj₁
    (a := fun y : K.carrier => ((y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)))
    (continuous_subtype_val.comp continuous_subtype_val)
    (Subtype.val_injective.comp Subtype.val_injective)
    (by
      rw [← hbdy₁, D.boundary_eq']
      rintro _ ⟨y, rfl⟩
      exact Or.inl ⟨y, y.2, rfl⟩)
    (by
      have hr : range (fun y : K.carrier => ((y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4))) = Ball.standard.sphereMap '' K.carrier := by
        ext p
        constructor
        · rintro ⟨y, rfl⟩
          exact ⟨y, y.2, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨⟨y, hy⟩, rfl⟩
      rw [← hbdy₁, D.boundary_eq', hr, union_sdiff_left]
      rw [show (⋃ i, (D.ball i).sphereMap '' (L₁ i).carrier) \
          Ball.standard.sphereMap '' K.carrier = ⋃ i, (D.ball i).sphereMap '' (L₁ i).carrier from
        sdiff_eq_left.2 ?_]
      refine isClosed_iUnion_of_finite fun i => ?_
      swap
      · simp only [disjoint_iUnion_left]
        intro i
        refine disjoint_left.2 ?_
        rintro _ ⟨p, -, rfl⟩ ⟨q, -, hq⟩
        have := D.image_subset' i ⟨p, sphere_subset_closedBall p.2, rfl⟩
        rw [show (D.ball i).toFun p = (q : EuclideanSpace ℝ (Fin 4)) from hq.symm,
          mem_ball, mem_sphere.1 q.2] at this
        exact lt_irrefl _ this
      · obtain ⟨m, ⟨e⟩⟩ := (L₁ i).exists_homeomorph_carrier
        have : CompactSpace (L₁ i).carrier := e.compactSpace
        obtain ⟨V, -, hV, hsV, -⟩ := (D.ball i).exists_open'
        exact ((isCompact_iff_compactSpace.2 this).image
          ((hsV.continuousOn.mono hV).comp_continuous continuous_subtype_val
            fun p => sphere_subset_closedBall p.2)).isClosed)
  obtain ⟨c₂, hc₂, hc₂K⟩ := Manifold.exists_collar_of_isClosed_image o₂ hi₂.continuous hinj₂
    (a := fun y : K.carrier => φ.sphereMap y) (hsm.comp continuous_subtype_val)
    (hsmi.comp Subtype.val_injective)
    (by
      rw [← hbdy₂, hbdy]
      rintro _ ⟨y, rfl⟩
      exact Or.inr (mem_iUnion.2 ⟨none, y, y.2, rfl⟩))
    (by
      have hr : range (fun y : K.carrier => φ.sphereMap y) = φ.sphereMap '' K.carrier := by
        ext p
        simp
      have heq : (C ∪ ⋃ j : Option ι₂,
          (b₂ j).sphereMap '' (j.elim K L₂).carrier) \ φ.sphereMap '' K.carrier =
          C ∪ ⋃ j : ι₂, (b₂ (some j)).sphereMap '' (L₂ j).carrier := by
        ext p
        constructor
        · rintro ⟨hp | hp, hpK⟩
          · exact Or.inl hp
          · obtain ⟨_ | j, hj⟩ := mem_iUnion.1 hp
            · exact absurd hj hpK
            · exact Or.inr (mem_iUnion.2 ⟨j, hj⟩)
        · rintro (hp | hp)
          · refine ⟨Or.inl hp, ?_⟩
            rintro ⟨q, -, rfl⟩
            exact disjoint_left.1 hdis hp ⟨q, sphere_subset_closedBall q.2, rfl⟩
          · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
            refine ⟨Or.inr (mem_iUnion.2 ⟨some j, hj⟩), ?_⟩
            rintro ⟨q, -, hq⟩
            obtain ⟨q', -, hq'⟩ := hj
            exact disjoint_left.1 (hpair (Option.some_ne_none j))
              ⟨q', sphere_subset_closedBall q'.2, hq'⟩ ⟨q, sphere_subset_closedBall q.2, hq⟩
      rw [← hbdy₂, hbdy, hr, heq]
      refine hC.union (isClosed_iUnion_of_finite fun j => ?_)
      obtain ⟨m, ⟨e⟩⟩ := (L₂ j).exists_homeomorph_carrier
      have : CompactSpace (L₂ j).carrier := e.compactSpace
      obtain ⟨V, -, hV, hsV, -⟩ := (b₂ (some j)).exists_open'
      exact ((isCompact_iff_compactSpace.2 this).image
        ((hsV.continuousOn.mono hV).comp_continuous continuous_subtype_val
          fun p => sphere_subset_closedBall p.2)).isClosed)
  -- the two maps into the union
  let j₂ : S₂ → T.carrier := fun s =>
    ⟨i₂ s, hcar.symm.subset (Or.inl (hcar₂.symm.subset (mem_range_self s)))⟩
  let j₁ : S₁ → T.carrier := fun s =>
    ⟨φ.toFun (i₁ s), hcar.symm.subset (Or.inr ⟨_, hcar₁.symm.subset (mem_range_self s), rfl⟩)⟩
  have hmem : ∀ s, i₁ s ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun s =>
    D.carrier_subset' (hcar₁.symm.subset (mem_range_self s))
  have hj₁ : Continuous j₁ :=
    ((hs.continuousOn.mono hU).comp_continuous hi₁.continuous hmem).subtype_mk _
  have hcov : range j₂ ∪ range j₁ = univ := by
    refine eq_univ_of_forall fun x => ?_
    rcases hcar.subset x.2 with hx | ⟨p, hp, hpx⟩
    · obtain ⟨s, hs'⟩ := hcar₂.subset hx
      exact Or.inl ⟨s, Subtype.ext hs'⟩
    · obtain ⟨s, rfl⟩ := hcar₁.subset hp
      exact Or.inr ⟨s, Subtype.ext hpx⟩
  obtain ⟨n₁, f₁⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) S₁
  obtain ⟨n₂, f₂⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) S₂
  have key := eulerCharacteristic_add_of_collars (X := T.carrier) hc₂ hc₁
    (j₁ := j₂) (j₂ := j₁) (hi₂.continuous.subtype_mk _) hj₁
    (fun a b hab => hinj₂ (congrArg Subtype.val hab))
    (fun a b hab => hinj₁ (hUi (hU (hmem a)) (hU (hmem b)) (congrArg Subtype.val hab))) hcov
    (fun a b => ⟨fun hab => ?_, ?_⟩) f₂ f₁ hN
  · rw [hK0, add_zero] at key
    rw [key, eulerCharacteristic_eq_of_homeomorph
        ((hi₂.continuous.isClosedEmbedding hinj₂).isEmbedding.toHomeomorph.trans
          (Homeomorph.setCongr hcar₂.symm)),
      eulerCharacteristic_eq_of_homeomorph
        ((hi₁.continuous.isClosedEmbedding hinj₁).isEmbedding.toHomeomorph.trans
          (Homeomorph.setCongr hcar₁.symm))]
  · have hab' : i₂ a = φ.toFun (i₁ b) := congrArg Subtype.val hab
    obtain ⟨p, hp, hpa⟩ := hinter.subset
      ⟨hcar₂.symm.subset (mem_range_self a), ⟨i₁ b, hmem b, hab'.symm⟩⟩
    refine ⟨⟨p, hp⟩, hinj₂ (hpa.symm.trans (hc₂K ⟨p, hp⟩).symm), hinj₁ ?_⟩
    rw [hc₁K]
    exact hUi (hU (hmem b)) (hU (sphere_subset_closedBall p.2))
      (hab'.symm.trans hpa.symm)
  · rintro ⟨y, rfl, rfl⟩
    refine Subtype.ext ?_
    change i₂ _ = φ.toFun (i₁ _)
    rw [hc₁K, hc₂K]
    rfl

end Lasagna

end
