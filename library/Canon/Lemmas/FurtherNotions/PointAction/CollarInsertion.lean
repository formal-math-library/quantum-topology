/-
Framed links put into the collar of a 3-manifold with a tangle.
-/
import Canon.Lemmas.Bordism.CylinderUnitProduct
import Canon.Lemmas.CGP.RightUnit
import Canon.Lemmas.FurtherNotions.PointAction.MarkedIntervals
import Canon.Lemmas.FurtherNotions.QuantumAction.Squeeze
import Canon.Lemmas.QuantumRep.Thickened
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Box
import Canon.Lemmas.WRT.PointStateSpace.Empty
import Canon.Lemmas.WRT.PointStateSpace.Relabel

/-!
# Framed links in the collar beside the strands of banded points

Let `M` be a 3-manifold with a tangle that ends at the cables of banded points of its boundary `Σ`.
Near the boundary the tangle is straight, so `M` is also the gluing of `M` with the cylinder over
`Σ` with straight strands.  A framed link of the thickened surface that does not meet the intervals
of the banded points can be put into this cylinder: it gives a new tangle of `M`, and a turnback at
a cable remains one.

## Main definitions

* `FurtherNotions.PointAction.offSqueeze P`: the thickened surface without the intervals in the
  cylinder.

## Main results

* `FurtherNotions.PointAction.exists_isGluing_collar`: the cylinder in the collar of the 3-manifold.
* `FurtherNotions.PointAction.isTangle_image_union`, `FurtherNotions.PointAction.hasTurnback_union`: the
  tangle with the framed link.
-/

open scoped Manifold ContDiff
open BordismB Function Manifold Set WRT

noncomputable section

namespace FurtherNotions.PointAction

open QuantumAction (squeeze contMDiff_squeeze injective_squeeze preserves_squeeze)

variable {S : ExtendedSurface} (P : BandedPoints S)

/-- The cables lie in the intervals. -/
theorem cableSet_subset_intervalSet : P.cableSet ⊆ intervalSet P := by
  rintro _ ⟨j, t, ht, rfl⟩
  exact mem_iUnion.2 ⟨_, _, Skein.cableStrand_mem_Icc _ ht, rfl⟩

/-- The thickened surface without the intervals of the banded points, as a part of the cylinder
over the surface. -/
def offSqueeze (q : QuantumRep.punctured (intervalSet P) × ℝ) :
    (BordismB.cylinder S.surface).carrier :=
  squeeze S.surface (Prod.map Subtype.val id q)

/-- The map to the cylinder is smooth. -/
theorem contMDiff_offSqueeze :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ (offSqueeze P) :=
  (contMDiff_squeeze _).comp (contMDiff_subtype_val.prodMap contMDiff_id)

/-- The map to the cylinder is injective. -/
theorem injective_offSqueeze : Injective (offSqueeze P) :=
  (injective_squeeze _).comp (Subtype.val_injective.prodMap injective_id)

/-- The orientation of the thickened surface without the intervals of the banded points. -/
abbrev offOrientation : Manifold.Orientation ((𝓡 2).prod 𝓘(ℝ, ℝ))
    (QuantumRep.punctured (intervalSet P) × ℝ) :=
  Skein.thickenedOrientation
    (S.surface.orientation.restrictOpens (QuantumRep.punctured (intervalSet P)))

/-- The map to the cylinder preserves the orientation. -/
theorem preserves_offSqueeze :
    (offOrientation P).Preserves (BordismB.cylinder S.surface).orientation (offSqueeze P) :=
  fun q => (preserves_squeeze S.surface _).comp
    (Manifold.Orientation.Preserves.prodMap (S.surface.orientation.restrictOpens_preserves _)
      (Manifold.Orientation.Preserves.id _)
      (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp)) mdifferentiable_id q)
    ((contMDiff_squeeze _).mdifferentiable (by simp) _)
    ((contMDiff_subtype_val.prodMap contMDiff_id).mdifferentiable (n := ∞) (by simp) _)

/-- A point of the thickened surface without the intervals lies over a point off the intervals. -/
theorem offSqueeze_snd_notMem (q : QuantumRep.punctured (intervalSet P) × ℝ) :
    (cylinderDiffeomorph S.surface (offSqueeze P q)).2 ∉ intervalSet P := by
  have h : (cylinderDiffeomorph S.surface (offSqueeze P q)).2 = q.1 :=
    congrArg Prod.snd ((cylinderDiffeomorph S.surface).apply_symm_apply _)
  rw [h]
  exact fun hq => q.1.2 (subset_closure hq)

/-- The height in the cylinder of a point of the thickened surface. -/
theorem offSqueeze_fst (q : QuantumRep.punctured (intervalSet P) × ℝ) :
    ((cylinderDiffeomorph S.surface (offSqueeze P q)).1 : ℝ) = Real.sigmoid q.2 := by
  have h : (cylinderDiffeomorph S.surface (offSqueeze P q)).1 =
      projIcc 0 1 zero_le_one (Real.sigmoid q.2) :=
    congrArg Prod.fst ((cylinderDiffeomorph S.surface).apply_symm_apply _)
  rw [h, projIcc_of_mem _ (Ioo_subset_Icc_self (QuantumAction.sigmoid_mem_Ioo _))]

/-- The height in the cylinder of a point of the thickened surface is positive and below one. -/
theorem offSqueeze_fst_mem (q : QuantumRep.punctured (intervalSet P) × ℝ) :
    ((cylinderDiffeomorph S.surface (offSqueeze P q)).1 : ℝ) ∈ Ioo (0 : ℝ) 1 :=
  offSqueeze_fst P q ▸ QuantumAction.sigmoid_mem_Ioo _

/-- The thickened surface does not meet the incoming end of the cylinder. -/
theorem offSqueeze_ne_inCollar (q : QuantumRep.punctured (intervalSet P) × ℝ)
    (y : S.surface.carrier) :
    offSqueeze P q ≠ (BordismB.cylinder S.surface).inCollar (halfLineMk 0, y) := fun h => by
  refine (offSqueeze_fst_mem P q).1.ne' (h ▸ ?_)
  exact (cylinderInCollar_fst_eq_zero_iff _).2 (halfLineCoord_mk_of_nonneg le_rfl)

/-- The thickened surface does not meet the outgoing end of the cylinder. -/
theorem offSqueeze_ne_outCollar (q : QuantumRep.punctured (intervalSet P) × ℝ)
    (y : S.surface.carrier) :
    offSqueeze P q ≠ (BordismB.cylinder S.surface).outCollar (halfLineMk 0, y) := fun h => by
  refine (offSqueeze_fst_mem P q).2.ne (h ▸ ?_)
  exact (cylinderOutCollar_fst_eq_one_iff _).2 (halfLineCoord_mk_of_nonneg le_rfl)

variable {P}

/-- **The cylinder in the collar.**  A 3-manifold with a tangle is the gluing of itself with the
cylinder over its boundary with the straight strands: the cylinder fills a part of the collar in
which the tangle is straight. -/
theorem exists_isGluing_collar (F : PointFilling P) :
    ∃ (j₁ : F.2.1.toBordismB.carrier → F.2.1.toBordismB.carrier)
      (j₂ : (BordismB.cylinder S.surface).carrier → F.2.1.toBordismB.carrier),
      F.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) F.2.1
        j₁ j₂ ∧
      j₁ '' F.2.2.1 ∪ j₂ '' P.strands = F.2.2.1 ∧
      (∀ w, ∃ t, j₂ w = F.2.1.toBordismB.outCollar (t, (cylinderDiffeomorph S.surface w).2)) ∧
      ∀ w, j₂ w ∈ F.2.2.1 ↔ (cylinderDiffeomorph S.surface w).2 ∈ P.cableSet := by
  obtain ⟨ε, hε, hc⟩ := F.2.2.2.2
  set U := F.2.1.toBordismB
  set U' := U.shrinkOutCollar hε with hU'
  set e := cylinderDiffeomorph S.surface
  have hc' : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier,
      U'.outCollar q ∈ F.2.2.1 ↔ q.2 ∈ P.cableSet := fun q =>
    hc (halfLineMap (SmoothReparam.shrink ε) q.1, q.2)
      (halfLineCoord_halfLineMap_shrink_lt hε q.1)
  obtain ⟨σ, β, hσ, hβ, hg⟩ := exists_isGluing_cylinder_shrink U hε
  have h₁ : ∀ w : U'.carrier, collarTwist U'.outCollar σ w ∈ F.2.2.1 ↔ w ∈ F.2.2.1 := by
    intro w
    by_cases hw : w ∈ range U'.outCollar
    · obtain ⟨q, rfl⟩ := hw
      rw [collarTwist_apply U'.injective_outCollar, hc', hc']
    · rw [collarTwist_of_notMem_range hw]
  have h₂ : ∀ w : (cylinder S.surface).carrier,
      cylinderToOutCollar U' (cylinder S.surface) e β w ∈ F.2.2.1 ↔ (e w).2 ∈ P.cableSet :=
    fun w => hc' (halfLineMk (1 - β (e w).1), (e w).2)
  obtain ⟨B, hB, hT⟩ := S.isLagrangian
  refine ⟨_, _, ⟨hg, B, hB, ?_⟩, ?_, fun w => ⟨_, rfl⟩, h₂⟩
  · have hpull : (BordismB.cylinder S.surface).pullLagrangian S.lagrangian = S.lagrangian :=
      map_comap_map_outEnd_cylinder _ _
    show F.2.1.weight = F.2.1.weight + 0 - B.maslovIndexB _ _
      ((BordismB.cylinder S.surface).pullLagrangian S.lagrangian)
    rw [hpull, LinearMap.BilinForm.maslovIndexB_eq_zero_of_isotropic_right B _ hT.1]
    ring
  · refine Subset.antisymm ?_ fun x hx => ?_
    · rintro x (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · exact (h₁ w).2 hw
      · exact (h₂ w).2 hw
    · rcases (range_union_cylinder_right U' (cylinder S.surface) e hσ hβ).ge (mem_univ x) with
        ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact Or.inl ⟨w, (h₁ w).1 hx, rfl⟩
      · exact Or.inr ⟨w, (h₂ w).1 hx, rfl⟩

/-- **A tangle with a framed link.**  The image of a framed link under an orientation-preserving
embedding that misses a tangle makes a tangle with it, when it does not come near the boundary. -/
theorem isTangle_image_union {X M : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation (𝓡∂ (2 + 1)) X}
    {c : EuclideanHalfSpace 1 × S.surface.carrier → X} {T : Set X} (hT : P.IsTangle c T)
    {κ : M → X} (hκ : ContMDiff I (𝓡∂ (2 + 1)) ∞ κ) (hκi : Injective κ) (hκo : o.Preserves o' κ)
    (hd : Disjoint (range κ) T) (L : Skein.FramedLink I M)
    (hoff : (BandedPoints.empty S).IsTangle c (κ '' L)) : P.IsTangle c (κ '' L ∪ T) := by
  obtain ⟨⟨⟨_, _, _, _, ⟨⟨σ, hσ, h₁⟩, ht⟩, hT₁⟩, _, _, _, _, h₂, hT₂⟩, ε, hε, hc⟩ := hT
  obtain ⟨-, δ, hδ, hoff⟩ := hoff
  refine ⟨?_, min ε δ, lt_min hε hδ, fun q hq => ?_⟩
  · obtain ⟨_, _, h₁, hs₁⟩ := h₁.exists_image_union hκ hκi hκo (by simp) (hT₁ ▸ hd) L
    obtain ⟨_, _, h₂, hs₂⟩ := h₂.exists_image_union hκ hκi hκo (by simp) (hT₂ ▸ hd) L
    exact ⟨⟨_, _, _, _, ⟨⟨σ, hσ, h₁⟩, ht⟩, hT₁ ▸ hs₁⟩, _, _, _, _, h₂, hT₂ ▸ hs₂⟩
  rw [← hc q (hq.trans_le (min_le_left _ _))]
  refine ⟨fun h => h.resolve_left fun h => ?_, Or.inr⟩
  have := (hoff q (hq.trans_le (min_le_right _ _))).1 h
  rwa [BandedPoints.cableSet_empty] at this

/-- A turnback at a cable stays one when a closed set is added to the tangle which has no point in
the collar over the intervals of the banded points. -/
theorem hasTurnback_union {F : PointFilling P} (h : F.HasTurnback)
    {K : Set F.2.1.toBordismB.carrier} (hK : IsClosed K)
    (hKP : ∀ t, ∀ x ∈ intervalSet P, F.2.1.toBordismB.outCollar (t, x) ∉ K)
    (hT : P.IsTangle F.2.1.toBordismB.outCollar (K ∪ F.2.2.1)) :
    PointFilling.HasTurnback (⟨F.1, F.2.1, K ∪ F.2.2.1, hT⟩ : PointFilling P) := by
  obtain ⟨i, k, k', δ, hk, hδ, hconn, U, hU, hUR⟩ := h
  have hKR : ∀ x ∈ K,
      x ∉ F.flatRectangle i (Skein.cableStrand _ k (-1)) (Skein.cableStrand _ k' 1) δ := by
    rintro _ hx ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩
    exact hKP _ _ (mem_iUnion.2 ⟨i, s,
      ⟨(Skein.cableStrand_mem_Icc k ⟨le_rfl, by norm_num⟩).1.trans hs.1,
        hs.2.trans (Skein.cableStrand_mem_Icc k' ⟨by norm_num, le_rfl⟩).2⟩, rfl⟩) hx
  have hset : (K ∪ F.2.2.1) ∩
      F.flatRectangle i (Skein.cableStrand _ k (-1)) (Skein.cableStrand _ k' 1) δ =
        F.2.2.1 ∩ F.flatRectangle i (Skein.cableStrand _ k (-1)) (Skein.cableStrand _ k' 1) δ :=
    Set.ext fun x => ⟨fun hx => ⟨hx.1.resolve_left fun h => hKR x h hx.2, hx.2⟩,
      fun hx => ⟨Or.inr hx.1, hx.2⟩⟩
  refine ⟨i, k, k', δ, hk, hδ, (congrArg IsConnected hset).mpr hconn, U ∩ Kᶜ,
    hU.inter hK.isOpen_compl, Eq.trans (Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
      (hUR.trans hset.symm)⟩
  · exact ⟨hx.1.resolve_left hx.2.2, hx.2.1⟩
  · exact ⟨Or.inr hx.1, hx.2, fun hxK => hKR x hxK (hUR.subset hx).2⟩

end FurtherNotions.PointAction
