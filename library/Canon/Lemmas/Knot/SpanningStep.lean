/-
One compression of a spanning surface at a regular level of the window.
-/
import Canon.Lemmas.Jordan.CurveTheorem
import Canon.Lemmas.Jordan.InnermostCurve
import Canon.Lemmas.Knot.LevelCircle
import Canon.Lemmas.Knot.SpanningLevelCurve
import Canon.Lemmas.Knot.SpanningLevelSet
import Canon.Lemmas.Knot.SpanningStepInside
import Canon.Lemmas.Knot.SpanningStepOutside
import Canon.Lemmas.Knot.WindowLevel
import Canon.Lemmas.Topology.Bruschlinsky
import Canon.Lemmas.Topology.ComponentCount

/-!
# One compression of a spanning surface at a regular level

Let `F` be a spanning surface of a connected curve `C` in `ℝ³`, and let `c` be a regular level
of the first coordinate at which `C` meets the plane `x = c` as the unit circle of the plane
`z = 0` does: in two points.  The cut of `F` by the plane then consists of one component through
the two points of the curve, and finitely many Jordan curves.  If there is at least one Jordan
curve, one of them has a complementary domain in the plane that the cut does not meet, and the
surface can be compressed along the disc it bounds there: a neighbourhood of the curve in the
surface is replaced by two parallel copies of the disc.  The new surface still spans `C`, its
group of classes of maps to the circle has not grown, and its cut by the plane has lost the
curve.

## Main statements

* `Knot.preimage_levelPoint_connectedComponentIn`: the components of a subset of the plane
  `x = c` are those of its set of plane coordinates.
* `IsClosed.diff_connectedComponentIn`: in a closed set with finitely many components the
  complement of a component is closed.
* `Knot.IsSpanning.exists_surgery`: the compression step.
-/

open scoped Manifold ContDiff
open Set Module Bruschlinsky

namespace Knot

/-- A point of the plane `x = c` is the point of that plane with its plane coordinate. -/
theorem levelPoint_planeCoord_of_eq {p : EuclideanSpace ℝ (Fin 3)} {c : ℝ} (hp : p 0 = c) :
    levelPoint c (planeCoord p) = p := by
  rw [← hp]
  exact levelPoint_planeCoord p

/-- The connected components of a subset of the plane `x = c` are those of the set of its plane
coordinates. -/
theorem preimage_levelPoint_connectedComponentIn {S : Set (EuclideanSpace ℝ (Fin 3))} {c : ℝ}
    (hS : ∀ p ∈ S, p 0 = c) {z : ℂ} (hz : levelPoint c z ∈ S) :
    levelPoint c ⁻¹' connectedComponentIn S (levelPoint c z) =
      connectedComponentIn (levelPoint c ⁻¹' S) z := by
  apply Subset.antisymm
  · intro w hw
    have hpre : IsPreconnected (planeCoord '' connectedComponentIn S (levelPoint c z)) :=
      isPreconnected_connectedComponentIn.image _ continuous_planeCoord.continuousOn
    have hsub : planeCoord '' connectedComponentIn S (levelPoint c z) ⊆ levelPoint c ⁻¹' S := by
      rintro _ ⟨p, hp, rfl⟩
      have hpS := connectedComponentIn_subset S _ hp
      show levelPoint c (planeCoord p) ∈ S
      rw [levelPoint_planeCoord_of_eq (hS p hpS)]
      exact hpS
    have hzmem : z ∈ planeCoord '' connectedComponentIn S (levelPoint c z) :=
      ⟨levelPoint c z, mem_connectedComponentIn hz, planeCoord_levelPoint c z⟩
    exact hpre.subset_connectedComponentIn hzmem hsub
      ⟨levelPoint c w, hw, planeCoord_levelPoint c w⟩
  · intro w hw
    have hpre : IsPreconnected (levelPoint c '' connectedComponentIn (levelPoint c ⁻¹' S) z) :=
      isPreconnected_connectedComponentIn.image _ (continuous_levelPoint c).continuousOn
    have hsub : levelPoint c '' connectedComponentIn (levelPoint c ⁻¹' S) z ⊆ S := by
      rintro _ ⟨v, hv, rfl⟩
      exact connectedComponentIn_subset (levelPoint c ⁻¹' S) z hv
    exact hpre.subset_connectedComponentIn ⟨z, mem_connectedComponentIn hz, rfl⟩ hsub
      ⟨w, hw, rfl⟩

/-- In a closed set with finitely many connected components, the complement of a component is
closed. -/
theorem _root_.IsClosed.diff_connectedComponentIn {α : Type*} [TopologicalSpace α] {S : Set α}
    (hS : IsClosed S) [Finite (ConnectedComponents ↥S)] (x : α) :
    IsClosed (S \ connectedComponentIn S x) := by
  by_cases hx : x ∈ S
  · have hval : Topology.IsClosedEmbedding (Subtype.val : ↥S → α) :=
      hS.isClosedEmbedding_subtypeVal
    set T : Set ↥S := ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk ⟨x, hx⟩}ᶜ with hT
    have hTc : IsClosed T := by
      rw [hT, ← Set.biUnion_preimage_singleton]
      refine Set.Finite.isClosed_biUnion (Set.toFinite _) fun k _ => ?_
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe k
      rw [connectedComponents_preimage_singleton]
      exact isClosed_connectedComponent
    have key : S \ connectedComponentIn S x = Subtype.val '' T := by
      ext y
      constructor
      · rintro ⟨hyS, hy⟩
        refine ⟨⟨y, hyS⟩, fun h => hy ?_, rfl⟩
        rw [connectedComponentIn_eq_image hx]
        exact ⟨⟨y, hyS⟩, ConnectedComponents.coe_eq_coe'.1 h, rfl⟩
      · rintro ⟨⟨y, hyS⟩, hyT, rfl⟩
        refine ⟨hyS, fun hy => hyT ?_⟩
        rw [connectedComponentIn_eq_image hx] at hy
        obtain ⟨⟨y', hy'S⟩, hy', hyy⟩ := hy
        have hyy' : (⟨y', hy'S⟩ : ↥S) = ⟨y, hyS⟩ := Subtype.ext hyy
        rw [hyy'] at hy'
        exact ConnectedComponents.coe_eq_coe'.2 hy'
    rw [key]
    exact hval.isClosedMap _ hTc
  · rw [connectedComponentIn_eq_empty hx, sdiff_empty]
    exact hS

/-- **One compression of a spanning surface at a regular level of the window.**  Let `F` be a
spanning surface of a connected curve `C` that is the unit circle of the plane `z = 0` in the
slab `|x| < η`, and let `c` be a regular level in that slab.  If the cut of `F` by the plane
`x = c` is not connected, some spanning surface of `C` for which `c` is still a regular level
has a finitely generated group of classes of maps to the circle of rank at most that of `F`, and
fewer connected components in its cut by the plane. -/
theorem IsSpanning.exists_surgery {C F : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsSpanning C F)
    (hCc : IsConnected C) {η c : ℝ} (hη : η < 1)
    (hC : C ∩ {p | |p 0| < η} = planeCircle ∩ {p | |p 0| < η}) (hc : |c| < η)
    (hreg : IsRegularLevel C F c) [Module.Finite ℤ (H1 F)]
    (hn : ¬ IsConnected (F ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = c})) :
    ∃ F' : Set (EuclideanSpace ℝ (Fin 3)), IsSpanning C F' ∧ IsRegularLevel C F' c ∧
      Module.Finite ℤ (H1 F') ∧ finrank ℤ (H1 F') ≤ finrank ℤ (H1 F) ∧
      Nat.card (ConnectedComponents ↥(F' ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = c})) <
        Nat.card (ConnectedComponents ↥(F ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = c})) := by
  set X : Set (EuclideanSpace ℝ (Fin 3)) := F ∩ {p | p 0 = c} with hX
  set Γ : Set ℂ := levelPoint c ⁻¹' F with hΓ
  have hXlev : ∀ p ∈ X, p 0 = c := fun p hp => hp.2
  have hΓX : levelPoint c ⁻¹' X = Γ := by
    ext z
    simp [hX, hΓ]
  have hfinX : Finite (ConnectedComponents ↥X) := hF.finite_connectedComponents_level hreg
  -- the two points of the curve on the level lie in one component `A` of the cut
  obtain ⟨hpair, -⟩ := inter_level_eq_pair_of_window hη hC hc
  set z₁ : ℂ := -(Real.sqrt (1 - c ^ 2) : ℂ) with hz₁
  have hq₁ : levelPoint c z₁ ∈ C ∩ {p | p 0 = c} := by
    rw [hpair]
    exact mem_insert _ _
  have hq₁X : levelPoint c z₁ ∈ X := ⟨hF.subset hq₁.1, hq₁.2⟩
  obtain ⟨q', hq'C, hq'ne, hq'A⟩ :=
    hF.exists_ne_mem_connectedComponentIn_level hreg hq₁.1 hq₁.2
  have hq'X : q' ∈ X := connectedComponentIn_subset _ _ hq'A
  have hCA : ∀ p ∈ X, p ∈ C → p ∈ connectedComponentIn X (levelPoint c z₁) := by
    intro p hpX hpC
    have hp : p ∈ C ∩ {p | p 0 = c} := ⟨hpC, hpX.2⟩
    have hq' : q' ∈ C ∩ {p | p 0 = c} := ⟨hq'C, hq'X.2⟩
    rw [hpair] at hp hq'
    rcases hp with h | h
    · rw [h]
      exact mem_connectedComponentIn hq₁X
    · rcases hq' with h' | h'
      · exact absurd h' hq'ne
      · rw [mem_singleton_iff] at h h'
        rw [h, ← h']
        exact hq'A
  -- the cut in plane coordinates
  have hmaps : MapsTo planeCoord X Γ := fun p hp => by
    show levelPoint c (planeCoord p) ∈ F
    rw [levelPoint_planeCoord_of_eq hp.2]
    exact hp.1
  have hΓimg : Γ = planeCoord '' X := by
    apply Subset.antisymm
    · intro z hz
      exact ⟨levelPoint c z, ⟨hz, rfl⟩, planeCoord_levelPoint c z⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact hmaps hp
  have hXimg : X = levelPoint c '' Γ := by
    apply Subset.antisymm
    · intro p hp
      exact ⟨planeCoord p, hmaps hp, levelPoint_planeCoord_of_eq hp.2⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨hz, rfl⟩
  have hXc : IsCompact X :=
    hF.isCompact.inter_right
      (isClosed_eq (EuclideanSpace.proj (0 : Fin 3)).continuous continuous_const)
  have hΓc : IsCompact Γ := by
    rw [hΓimg]
    exact hXc.image continuous_planeCoord
  have hfinΓ : Finite (ConnectedComponents ↥Γ) := by
    have hf : Continuous (hmaps.restrict planeCoord X Γ) :=
      continuous_planeCoord.continuousOn.mapsToRestrict hmaps
    refine Finite.of_surjective hf.connectedComponentsMap fun y => ?_
    obtain ⟨⟨z, hz⟩, rfl⟩ := ConnectedComponents.surjective_coe y
    exact ⟨ConnectedComponents.mk ⟨levelPoint c z, hz, rfl⟩, congrArg ConnectedComponents.mk
      (Subtype.ext (planeCoord_levelPoint c z))⟩
  have hz₁Γ : z₁ ∈ Γ := hq₁X.1
  have hcomp : ∀ z ∈ Γ, levelPoint c ⁻¹' connectedComponentIn X (levelPoint c z) =
      connectedComponentIn Γ z := by
    intro z hz
    have h := preimage_levelPoint_connectedComponentIn hXlev (z := z) ⟨hz, rfl⟩
    rwa [hΓX] at h
  set A : Set ℂ := connectedComponentIn Γ z₁ with hA
  have hAsub : A ⊆ Γ := connectedComponentIn_subset Γ z₁
  have hAne : A ≠ Γ := by
    intro h
    apply hn
    have hΓconn : IsConnected Γ := h ▸ isConnected_connectedComponentIn_iff.2 hz₁Γ
    rw [hXimg]
    exact hΓconn.image _ (continuous_levelPoint c).continuousOn
  -- a point of the cut off `A` has a component that misses the curve
  have hoff : ∀ x ∈ Γ \ A, ∀ z ∈ connectedComponentIn Γ x, levelPoint c z ∉ C := by
    rintro x ⟨hxΓ, hxA⟩ z hz hzC
    have hzΓ : z ∈ Γ := connectedComponentIn_subset Γ x hz
    have hzA : z ∈ A := by
      rw [hA, ← hcomp z₁ hz₁Γ]
      exact hCA _ ⟨hzΓ, rfl⟩ hzC
    have h1 : connectedComponentIn Γ x = connectedComponentIn Γ z := connectedComponentIn_eq hz
    have h2 : connectedComponentIn Γ z₁ = connectedComponentIn Γ z := connectedComponentIn_eq hzA
    apply hxA
    rw [hA, h2, ← h1]
    exact mem_connectedComponentIn hxΓ
  have hJ : ∀ x ∈ Γ \ A, ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧
      range γ = connectedComponentIn Γ x := by
    intro x hx
    have hxΓ : x ∈ Γ := hx.1
    have hdisj : Disjoint (connectedComponentIn X (levelPoint c x)) C := by
      rw [Set.disjoint_left]
      intro p hp hpC
      have hpX : p ∈ X := connectedComponentIn_subset _ _ hp
      have hpz : levelPoint c (planeCoord p) = p := levelPoint_planeCoord_of_eq hpX.2
      refine hoff x hx (planeCoord p) ?_ (hpz.symm ▸ hpC)
      rw [← hcomp x hxΓ, mem_preimage, hpz]
      exact hp
    obtain ⟨γ, hγ, hinj, hγr⟩ := hF.exists_circle_of_isRegularLevel hreg hxΓ rfl hdisj
    refine ⟨γ, hγ, hinj, ?_⟩
    rw [← hcomp x hxΓ, ← hγr, preimage_image_eq _ (levelPoint_injective c)]
  obtain ⟨x, hx, hfree⟩ := PlaneCurve.exists_free_domain hAsub
    (isConnected_connectedComponentIn_iff.2 hz₁Γ)
    (fun y hy => (connectedComponentIn_eq hy).symm) hAne hJ
  obtain ⟨γ, hγ, hinj, hγr⟩ := hJ x hx
  have hxΓ : x ∈ Γ := hx.1
  have hJsub : range γ ⊆ Γ := hγr ▸ connectedComponentIn_subset Γ x
  have hcl : IsClosed (Γ \ range γ) := by
    rw [hγr]
    exact hΓc.isClosed.diff_connectedComponentIn x
  have hγC : ∀ z ∈ range γ, levelPoint c z ∉ C := fun z hz => hoff x hx z (hγr ▸ hz)
  have hsm : ∀ z ∈ range γ, PlaneCurve.IsCurveAt (range γ) z := by
    intro z hz
    have hzF : levelPoint c z ∈ F := hJsub hz
    obtain ⟨w, hw, hw0⟩ := hreg.1 _ hzF rfl
    have h1 : PlaneCurve.IsCurveAt Γ z :=
      isCurveAt_level (hF.interior _ ⟨hzF, hγC z hz⟩) hzF hw hw0
    refine h1.of_inter_eq hcl.isOpen_compl (fun h => h.2 hz) ?_
    ext v
    simp only [mem_inter_iff, mem_compl_iff, mem_sdiff, not_and, not_not]
    constructor
    · rintro ⟨hvΓ, hv⟩
      exact ⟨hv hvΓ, fun _ => hv hvΓ⟩
    · rintro ⟨hv, -⟩
      exact ⟨hJsub hv, fun _ => hv⟩
  have key : ∃ F' : Set (EuclideanSpace ℝ (Fin 3)), IsSpanning C F' ∧ IsRegularLevel C F' c ∧
      Module.Finite ℤ (H1 F') ∧ finrank ℤ (H1 F') ≤ finrank ℤ (H1 F) ∧
      (∀ p ∈ F', p 0 = c → p ∈ F ∧ planeCoord p ∉ range γ) ∧
      ∀ p ∈ F', p 0 = c → connectedComponentIn X p ⊆ F' := by
    rcases hfree with hin | hout
    · refine hF.exists_surgery_of_inside hCc hreg hγ hinj hsm (fun z hz => hJsub hz) hγC hcl
        fun z hz hzF => ?_
      have : z ∈ Jordan.inside (connectedComponentIn Γ x) ∩ Γ := ⟨hγr ▸ hz, hzF⟩
      rw [hin] at this
      exact this
    · -- a centre for the inversion: a point inside the curve off the surface
      have hj : γ 1 ∈ closure (Jordan.inside (range γ)) := by
        have h1 : γ 1 ∈ frontier (Jordan.inside (range γ)) := by
          rw [Jordan.frontier_inside_range hγ hinj]
          exact mem_range_self 1
        exact frontier_subset_closure h1
      obtain ⟨z₀, hz₀V, hz₀in⟩ := mem_closure_iff.1 hj _ hcl.isOpen_compl
        (fun h => h.2 (mem_range_self 1))
      have hz₀F : levelPoint c z₀ ∉ F := fun h =>
        hz₀V ⟨h, fun hmem => Jordan.inside_subset_compl hz₀in hmem⟩
      refine hF.exists_surgery_of_outside hCc hreg hγ hinj hsm (fun z hz => hJsub hz) hγC hcl
        (fun z hz hzF => ?_) hz₀in hz₀F
      have : z ∈ Jordan.outside (connectedComponentIn Γ x) ∩ Γ := ⟨hγr ▸ hz, hzF⟩
      rw [hout] at this
      exact this
  obtain ⟨F', hF', hreg', hfin', hle, hlev, hsat⟩ := key
  refine ⟨F', hF', hreg', hfin', hle, ?_⟩
  have hYX : F' ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = c} ⊆ X :=
    fun p hp => ⟨(hlev p hp.1 hp.2).1, hp.2⟩
  have hYne : F' ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = c} ≠ X := by
    intro h
    have hmem : levelPoint c (γ 1) ∈ X := ⟨hJsub (mem_range_self 1), rfl⟩
    rw [← h] at hmem
    exact (hlev _ hmem.1 hmem.2).2 (mem_range_self 1)
  exact (Set.card_connectedComponents_lt hYX hYne fun y hy =>
    subset_inter (hsat y hy.1 hy.2) fun p hp => (connectedComponentIn_subset X y hp).2).2

end Knot
