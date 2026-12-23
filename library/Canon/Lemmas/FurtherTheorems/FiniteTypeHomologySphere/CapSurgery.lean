/-
Surgery on a cube and on the closed manifold which caps it.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.LocalSign
import Canon.Lemmas.FiniteTypeFoundations.Capping.CubeGluing
import Canon.Lemmas.FiniteTypeFoundations.Topology.SeamOrientable
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgeryGlue
import Canon.Lemmas.FiniteTypeFoundations.Topology.YGraphSurgeries
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherTheorems.FiniteTypeHomologySphere.CapPiece
import Canon.Lemmas.FurtherTheorems.HomologySphereFiltration.SmoothRegluing

/-!
# Surgery on a capped cube

A framed link in the interior of a cobordism between discs is one in the closed manifold which caps
it, and the surgery on the closed manifold caps the surgery on the cobordism.

## Main results

* `FurtherTheorems.FiniteTypeHomologySphere.isCappedBy_of_isFramedSurgery`.
-/

open AlgebraicTopology Set Metric Topology TopManifold Clasper Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.FiniteTypeHomologySphere

open FiniteTypeFoundations FiniteTypeFoundations.LocalDegree
open HomologySphereFiltration (isTopologicalRegluing_of_isFramedSurgery)

variable {C C' : Cobordism 0 0}

/-- **The result of surgery on a space glued to the cube** is glued from the result of surgery on
the cobordism. -/
theorem exists_isSeamGluing_of_regluing {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']
    (hP' : IsTopologicalManifold 3 P') {i : C(C.carrier, P)} {J : C(standardCube, P)}
    (h : IsSeamGluing C.param cubeParam i J) {ι : Type} {κ : ι → ℝ × ℂ → C.carrier}
    (hκ : IsOpenSolidTori κ)
    (hint : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, κ x q ∈ manifoldInterior 3 C.carrier)
    {φ : C.carrier → C'.carrier} {ν : ι → ℝ × ℂ → C'.carrier} (hr : IsTopologicalRegluing κ φ ν)
    (hm : ∀ p, φ (C.param p) = C'.param p) {f : P → P'} {μ : ι → ℝ × ℂ → P'}
    (hf : IsTopologicalRegluing (fun x => i ∘ κ x) f μ) :
    ∃ (i' : C(C'.carrier, P')) (J' : C(standardCube, P')), IsSeamGluing C'.param cubeParam i' J' ∧
      ∀ p, (∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, κ x q ≠ p) → i' (φ p) = f (i p) := by
  obtain ⟨Q, _, i₁, J₁, h₁⟩ := exists_isSeamGluing C'.isSeamSide_param_zero h.right
  have : PathConnectedSpace (modelSurface 0 0) := pathConnectedSpace_modelSurface_zero
  have hQ : IsTopologicalManifold 3 Q := h₁.isTopologicalManifold.1
  let X := {p : C.carrier // ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, κ x q ≠ p}
  have h0 : ∀ t : ℝ, (t, (0 : ℂ)) ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 := fun t =>
    ⟨trivial, mem_ball_self one_pos⟩
  have hoff : ∀ p : X, (p : C.carrier) ∉ GraphClasper.tubeCores κ := fun p hp => by
    obtain ⟨x, t, ht⟩ : ∃ x t, κ x (t, 0) = p := by simpa [GraphClasper.tubeCores] using hp
    exact p.2 x _ (h0 t) ht
  have hA : IsSurgeryRelBoundary κ (Subtype.val : X → C.carrier) (fun p => φ p) :=
    ⟨hκ, hoff, φ, ν, hr, fun _ => rfl⟩
  have hpar : ∀ z, ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, κ x q ≠ C.param z :=
    fun z x q hq e => hint x q hq (e ▸ (C.range_param ▸ mem_range_self z :
      C.param z ∈ manifoldBoundary 3 C.carrier))
  have hB := isSurgeryRelBoundary_self_of_isEmpty (fun x : Empty => (x.elim : ℝ × ℂ → standardCube))
    (id : standardCube → standardCube)
  obtain ⟨-, -, ψ, μ₁, hψ, hψn⟩ := (hA.glue hB (n := fun z : X => i z)
    (n' := fun z : X => i₁ (φ z)) (fun x q hq ⟨p, hp⟩ => p.2 x q hq hp.symm)
    (fun x => isEmptyElim x) h.isClosedEmbedding_left h.isClosedEmbedding_right
    h₁.isClosedEmbedding_left h₁.isClosedEmbedding_right h.range_union h₁.range_union
    (fun x y e => by
      obtain ⟨z, rfl, rfl⟩ := h.meet x y e
      exact ⟨⟨_, hpar z⟩, _, rfl, rfl, (congrArg i₁ (hm z)).trans (h₁.glue z)⟩)
    (fun x y e => by
      obtain ⟨z, rfl, rfl⟩ := h₁.meet x y e
      exact ⟨⟨_, hpar z⟩, _, (hm z).symm, rfl, h.glue z⟩)
    fun z => Or.inl ⟨z, rfl, rfl⟩).reindex (Equiv.sumEmpty ι Empty).symm
  have hψ' : IsTopologicalRegluing (fun x => i ∘ κ x) ψ μ₁ := hψ
  have hcores : GraphClasper.tubeCores (fun x => i ∘ κ x) = i '' GraphClasper.tubeCores κ :=
    GraphClasper.tubeCores_comp κ i
  obtain ⟨F, hF⟩ := hψ'.exists_homeomorph hQ hP' (fun x t w hw hw1 hmem => by
    rw [hcores] at hmem
    obtain ⟨y, s, he⟩ : ∃ y s, κ y (s, 0) = κ x (t, w) := by
      simpa [GraphClasper.tubeCores] using h.injective_left.mem_set_image.1 hmem
    exact hw ((hκ.2 y x _ (h0 s) _ ⟨trivial, mem_ball_zero_iff.2 hw1⟩).1 he).2.1.symm) hf
  refine ⟨⟨F ∘ i₁, F.continuous.comp i₁.continuous⟩, ⟨F ∘ J₁, F.continuous.comp J₁.continuous⟩,
    ⟨h₁.left, h₁.right, hP'.t2Space, F.injective.comp h₁.injective_left,
      F.injective.comp h₁.injective_right, ?_, fun x => congrArg F (h₁.glue x),
      fun u v e => h₁.meet u v (F.injective e)⟩, fun p hp => ?_⟩
  · show range (F ∘ i₁) ∪ range (F ∘ J₁) = univ
    rw [range_comp, range_comp, ← image_union, h₁.range_union, image_univ, F.range_coe]
  · refine (congrArg F (hψn ⟨p, hp⟩).symm).trans (hF _ ?_)
    rw [hcores]
    exact fun hmem => hoff ⟨p, hp⟩ (h.injective_left.mem_set_image.1 hmem)

/-- Framed solid tori cover a compact set. -/
theorem isCompact_iUnion_tubes {W : Type} [TopologicalSpace W] [ChartedSpace Space W]
    [IsManifold (𝓡 3) 1 W] {o : Manifold.Orientation (𝓡 3) W} {ι : Type} {κ : ι → ℝ × ℂ → W}
    (h : IsFramedTubes o κ) :
    IsCompact (⋃ x, κ x '' ((univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1)) := by
  have := h.1
  refine isCompact_iUnion fun x => ?_
  have hI : κ x '' ((univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1) =
      κ x '' (Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : ℂ) 1) := by
    refine (image_mono (prod_mono (subset_univ _) Subset.rfl)).antisymm' ?_
    rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    refine ⟨(toIcoMod Real.two_pi_pos 0 t, w), ⟨?_, hw⟩, ?_⟩
    · exact Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 t)
    · refine (h.apply_eq_iff (mem_closedBall_zero_iff.1 hw) (mem_closedBall_zero_iff.1 hw)).2
        ⟨rfl, rfl, exp_mul_I_eq_of_sub_eq (k := -toIcoDiv Real.two_pi_pos 0 t) ?_⟩
      rw [← self_sub_toIcoDiv_zsmul]
      simp
  rw [hI]
  exact (isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn
    ((h.2.1 x).continuousOn.mono (prod_mono (subset_univ _) Subset.rfl))

/-- A compact part of the interior of a cobordism between discs is not the whole interior. -/
theorem exists_mem_interior_notMem (C : Cobordism 0 0)
    (hne : (manifoldInterior 3 C.carrier).Nonempty) {K : Set C.carrier} (hK : IsCompact K)
    (hKI : K ⊆ manifoldInterior 3 C.carrier) : ∃ z ∈ manifoldInterior 3 C.carrier, z ∉ K := by
  by_contra! h
  have := C.isTopologicalManifold.t2Space
  have := C.connectedSpace
  have hclopen : IsClopen (manifoldInterior 3 C.carrier) :=
    ⟨(hKI.antisymm h) ▸ hK.isClosed, isOpen_manifoldInterior C.isTopologicalManifold⟩
  have : PathConnectedSpace (modelSurface 0 0) := pathConnectedSpace_modelSurface_zero
  obtain ⟨x⟩ : Nonempty (modelSurface 0 0) := inferInstance
  have hx : C.param x ∈ manifoldInterior 3 C.carrier := by
    rw [hclopen.eq_univ hne]
    trivial
  have hb : C.param x ∈ manifoldBoundary 3 C.carrier := C.range_param ▸ mem_range_self x
  exact hx hb

/-- **Surgery on the cap is a cap of the surgery.**  If the closed manifold `N` caps the cobordism
`C`, then the surgery on `N` along solid tori in the interior of `C` caps the surgery on `C`. -/
theorem isCappedBy_of_isFramedSurgery {N N' : BordismB.ClosedOrientedManifold 3}
    {i : C(C.carrier, N.carrier)} {J : C(standardCube, N.carrier)}
    (h : IsSeamGluing C.param cubeParam i J) (hp : C.IsPositiveAlong N i) {P : C.InteriorPiece}
    {ι : Type} {κ : ι → ℝ × ℂ → P.space.carrier} (hκ : IsFramedTubes P.space.orientation κ)
    (hC : C.IsSurgeryAlong P κ C') {f : N.carrier → N'.carrier} {ν : ι → ℝ × ℂ → N'.carrier}
    (hf : IsFramedSurgery N.orientation (fun x => i ∘ P.map ∘ κ x) N'.orientation f ν) :
    C'.IsCappedBy N' := by
  have := C.isTopologicalManifold.t2Space
  have := C'.isTopologicalManifold.t2Space
  have hP := P.isOrientedPiece.1
  have hkeep := keepsPositive_of_isPositiveAlong h.injective_left hp
  have hPI : ∀ w, P.map w ∈ manifoldInterior 3 C.carrier := fun w => by
    obtain ⟨-, hi, -⟩ := P.isOrientedPiece.2 w
    exact hi
  obtain ⟨-, -, φ, μ, hφ, hm⟩ := hC
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N'.carrier
  have hN' : IsTopologicalManifold 3 N'.carrier := .of_chartedSpace_euclideanSpace
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨i', J', h', hval⟩ := exists_isSeamGluing_of_regluing hN' h
    (isOpenSolidTori_comp_of_isFramedTubes hκ hP) (fun x q _ => hPI _) hφ hm
    (isTopologicalRegluing_of_isFramedSurgery hf)
  obtain ⟨j, hi, hj, hu, hb, hs⟩ := exists_ball_of_isSeamGluing h'
  refine ⟨i', j, hi, hj, hu, hb, hs, (isPositiveAlong_iff h'.injective_left).2 ?_⟩
  -- a point off the closed solid tori
  have hK := (isCompact_iUnion_tubes hκ).image hP.continuous
  obtain ⟨z, hz, hzK⟩ := exists_mem_interior_notMem C (by
    obtain ⟨U, ψ, hψ, hU, ⟨q, hq⟩, -, -, -, hcl⟩ := hp
    exact ⟨ψ q, (hcl q hq).1⟩) hK (by rintro _ ⟨w, -, rfl⟩; exact hPI w)
  obtain ⟨B, k, hB, -, hkc, hki, hkI, ⟨q, hq, rfl⟩, hcar⟩ := C.exists_positive_chart hz
  obtain ⟨hco, -⟩ := Cobordism.isOpen_compl_tubeCores (M := C) hκ
  set K : Set C.carrier := P.map '' ⋃ x, κ x '' ((univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1) with hKdef
  have htube : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, (P.map ∘ κ x) q ∈ K := fun x q hq =>
    mem_image_of_mem _ (mem_iUnion.2 ⟨x, mem_image_of_mem _ ⟨trivial, ball_subset_closedBall hq.2⟩⟩)
  have hKc : Kᶜ ⊆ (GraphClasper.tubeCores fun x => P.map ∘ κ x)ᶜ := compl_subset_compl.2 (by
    rintro _ hw
    obtain ⟨x, t, rfl⟩ : ∃ x t, (P.map ∘ κ x) (t, 0) = _ := by
      simpa [GraphClasper.tubeCores] using hw
    exact htube x _ ⟨trivial, mem_ball_self one_pos⟩)
  let U : Set Space := B ∩ k ⁻¹' Kᶜ
  have hU : IsOpen U := hkc.isOpen_inter_preimage hB hK.isClosed.isOpen_compl
  have hqU : q ∈ U := ⟨hq, hzK⟩
  have hUc : MapsTo k U (GraphClasper.tubeCores fun x => P.map ∘ κ x)ᶜ := fun v hv => hKc hv.2
  have hφc : ContinuousOn φ (GraphClasper.tubeCores fun x => P.map ∘ κ x)ᶜ :=
    continuousOn_iff_continuous_domRestrict.2 hφ.1.continuous
  have hφi : InjOn φ (GraphClasper.tubeCores fun x => P.map ∘ κ x)ᶜ :=
    injOn_iff_injective.2 hφ.1.injective
  have hpres := (preservesOn_iff C.isTopologicalManifold C'.isTopologicalManifold hco hφ.1).1
    (Cobordism.preservesOn_regluing hκ hφ hm) (k q) (hUc hqU) hz
  refine keepsPositive_of_hasLocalSign h'.injective_left hU
    (hφc.comp (hkc.mono inter_subset_left) hUc) (hφi.comp (hki.mono inter_subset_left) hUc) hqU
    ((hcar q hq).comp hpres) ?_
  -- near the point the embedding is the smooth regluing map
  obtain ⟨hκN, hfs, -, hfo, -⟩ := hf
  have hcN : GraphClasper.tubeCores (fun x => i ∘ P.map ∘ κ x) =
      i '' GraphClasper.tubeCores fun x => P.map ∘ κ x := GraphClasper.tubeCores_comp _ i
  have hoN : IsOpen (GraphClasper.tubeCores fun x => i ∘ P.map ∘ κ x)ᶜ :=
    hκN.isCompact_tubeCores.isClosed.isOpen_compl
  have hiq : i (k q) ∈ (GraphClasper.tubeCores fun x => i ∘ P.map ∘ κ x)ᶜ := by
    rw [hcN, mem_compl_iff, h.injective_left.mem_set_image]
    exact hUc hqU
  refine ((hkeep hB hkc hki hq (hcar q hq)).comp_preservesAt hB
    (i.continuous.comp_continuousOn hkc) (h.injective_left.comp_injOn hki) hq
    (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (hoN.mem_nhds hiq) fun y hy => hfs.contMDiffAt (hoN.mem_nhds hy))
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hfo _ hiq))) (hfo _ hiq)).congr ?_
  exact eventually_of_mem (hU.mem_nhds hqU) fun v hv =>
    (hval (k v) fun x w hw e => hv.2 (e ▸ htube x w hw)).symm

end FurtherTheorems.FiniteTypeHomologySphere

end
