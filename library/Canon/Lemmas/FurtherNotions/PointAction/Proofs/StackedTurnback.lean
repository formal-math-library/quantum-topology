/-
A turnback in a cylinder with straight strands above it.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.TurnbackCylinder
import Canon.Lemmas.FurtherNotions.JointFaithful.PushedTurnback
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.CylinderCollars
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.ThroughTangle
import Canon.Lemmas.FurtherNotions.PointAction.WideTangle
import Canon.Lemmas.Skein.Relative.OffCocores

/-!
# A turnback with straight strands above it

Two cylinders over a surface are glued behind a 3-manifold.  In the first one two neighbouring
strands of a cable turn back at the outgoing end, and in the second one they run straight on.  Then
the vector of the 3-manifold is zero.

## Main results

* `FurtherNotions.PointAction.toState_comp_turnback_eq_zero`
-/

noncomputable section

open BordismB hiding cylinder
open Function Manifold Set WRT
open WRT.PointStateSpace (cylinderBox mk mk_cylinder_turnback_eq_zero)
open scoped Manifold ContDiff

namespace FurtherNotions.PointAction

open QuantumAction (cylinder)

variable {S : ExtendedSurface} {P Q W : BandedPoints S} {p : ℕ} {A : ℂˣ}

/-- The straight strands without two neighbours of a cable are closed. -/
theorem isClosed_strands_sdiff {i : Fin P.count} {k k' : Fin (P.colour i)}
    (hk : (k : ℕ) + 1 = k') : IsClosed (P.strands \ cylinderBox P i k k' 0) := by
  have hcable : ∀ (r : Fin (P.colour i)) t,
      P.cable (finSigmaFinEquiv ⟨i, r⟩) t = P.interval i (Skein.cableStrand _ r t) := fun r t =>
    congrArg (fun q : Σ i, Fin (P.colour i) => P.interval q.1 (Skein.cableStrand _ q.2 t))
      (finSigmaFinEquiv.symm_apply_apply ⟨i, r⟩)
  have h : P.strands \ cylinderBox P i k k' 0 = (fun w => (cylinderDiffeomorph S.surface w).2) ⁻¹'
      ⋃ l : {l : Fin P.strandCount // ¬(l = finSigmaFinEquiv ⟨i, k⟩ ∨
        l = finSigmaFinEquiv ⟨i, k'⟩)}, P.cable l '' Icc (-1) 1 := by
    ext w
    constructor
    · rintro ⟨⟨l, t, ht, hw⟩, hb⟩
      refine mem_iUnion.2 ⟨⟨l, fun hl => hb ⟨(cylinderDiffeomorph S.surface w).1.2.1, ?_⟩⟩, t, ht,
        hw⟩
      rcases hl with rfl | rfl
      · exact ⟨_, JointFaithful.cableStrand_mem_of_eq_or_eq hk ht (Or.inl rfl),
          (hcable k t).symm.trans hw⟩
      · exact ⟨_, JointFaithful.cableStrand_mem_of_eq_or_eq hk ht (Or.inr rfl),
          (hcable k' t).symm.trans hw⟩
    · intro hw
      obtain ⟨⟨l, hl⟩, t, ht, hw⟩ := mem_iUnion.1 hw
      exact ⟨⟨l, t, ht, hw⟩, fun ⟨_, u, hu, hb⟩ =>
        hl (JointFaithful.eq_or_eq_of_cable_eq hk ht hu (hw.trans hb.symm))⟩
  rw [h]
  exact (isClosed_iUnion_of_finite fun l => (isCompact_Icc.image_of_continuousOn
    (P.contMDiffOn_cable _).continuousOn).isClosed).preimage
      (continuous_snd.comp (cylinderDiffeomorph S.surface).continuous)

/-- **A turnback with straight strands above it has the vector zero.**  Behind a 3-manifold there
are two cylinders.  In the first one the part of the tangle `V` in the box over two neighbouring
strands at the outgoing end is connected and isolated, and in the second one there are the straight
strands, and a closed set `U` beside the points. -/
theorem mk_stacked_turnback_eq_zero (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {V U : Set (BordismB.cylinder S.surface).carrier} {i : Fin P.count} {k k' : Fin (P.colour i)}
    (hk : (k : ℕ) + 1 = k') {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hconn : IsConnected (V ∩ cylinderBox P i k k' a))
    (hsep : ∃ O, IsOpen O ∧ V ∩ O = V ∩ cylinderBox P i k k' a) (hV : IsClosed V)
    (hend : ∀ x ∈ P.cableSet, (BordismB.cylinder S.surface).outCollar (halfLineMk 0, x) ∈ V)
    (hU : IsClosed U) (hUP : ∀ w ∈ U, (cylinderDiffeomorph S.surface w).2 ∉ intervalSet P)
    {E : {E : ExtendedSurface // IsEmpty E.surface.carrier}} {M X₁ X₂ : ExtendedBordismB E.1 S}
    {L : Set M.toBordismB.carrier}
    {i₁ : M.toBordismB.carrier → X₁.toBordismB.carrier}
    {i₂ : (BordismB.cylinder S.surface).carrier → X₁.toBordismB.carrier}
    {l₁ : X₁.toBordismB.carrier → X₂.toBordismB.carrier}
    {l₂ : (BordismB.cylinder S.surface).carrier → X₂.toBordismB.carrier}
    (h₁ : M.IsGluing (cylinder S) X₁ i₁ i₂) (h₂ : X₁.IsGluing (cylinder S) X₂ l₁ l₂)
    (hX : P.IsTangle X₂.toBordismB.outCollar (l₁ '' (i₁ '' L ∪ i₂ '' V) ∪ l₂ '' (P.strands ∪ U))) :
    mk p A (⟨E, X₂, _, hX⟩ : PointFilling P) = 0 := by
  obtain ⟨w₀, hw₀⟩ := hconn.nonempty
  -- the two cylinders are one
  obtain ⟨α, κ, κ', hα, hα0, hg, hκ, hκ'⟩ : ∃ (α : ℝ → ℝ)
      (κ κ' : (BordismB.cylinder S.surface).carrier → (BordismB.cylinder S.surface).carrier),
      StrictMono α ∧ α 0 = 0 ∧ (cylinder S).IsGluing (cylinder S) (cylinder S) κ κ' ∧
      (∀ w, ((cylinderDiffeomorph S.surface (κ w)).1 : ℝ) = α (cylinderDiffeomorph S.surface w).1 ∧
        (cylinderDiffeomorph S.surface (κ w)).2 = (cylinderDiffeomorph S.surface w).2) ∧
      ∀ w, α 1 ≤ ((cylinderDiffeomorph S.surface (κ' w)).1 : ℝ) ∧
        (cylinderDiffeomorph S.surface (κ' w)).2 = (cylinderDiffeomorph S.surface w).2 := by
    obtain ⟨α, -, κ, κ', -, ν', hαc, hα, -, -, hg, -, hκ, -, -, -, -, -, h2, -⟩ :=
      exists_isGluing_cylinders S
    obtain ⟨ε, hε, hin⟩ := hg.1.exists_inCollar
    have h0 : ((cylinderDiffeomorph S.surface ((BordismB.cylinder S.surface).inCollar
        (halfLineMk 0, (cylinderDiffeomorph S.surface w₀).2))).1 : ℝ) = 0 :=
      (fst_cylinderDiffeomorph_inCollar _).trans (by simp [collarProfile_zero])
    have hα0 : α 0 = 0 := (congrArg α h0.symm).trans ((hκ _).1.symm.trans ((congrArg
      (fun w => ((cylinderDiffeomorph S.surface w).1 : ℝ))
        (hin _ (by simpa [halfLineMk] using hε))).trans h0))
    exact ⟨α, κ, κ', hα, hα0, hg, hκ, fun w => ⟨le_height_right hg.1 hαc hα0 hκ w, (h2 w).1⟩⟩
  obtain ⟨d, h, hd₁, hd₂⟩ : ∃ d : (BordismB.cylinder S.surface).carrier → X₂.toBordismB.carrier,
      M.IsGluing (cylinder S) X₂ (l₁ ∘ i₁) d ∧ d ∘ κ = l₁ ∘ i₂ ∧ d ∘ κ' = l₂ :=
    ⟨_, h₁.assoc hg h₂, funext fun w => hg.1.desc_left _ _ w,
      funext fun w => hg.1.desc_right (BordismB.IsGluing.assoc_compat h₁.1 h₂.1) w⟩
  set e := cylinderDiffeomorph S.surface
  -- the box in the two cylinders
  have hbox : ∀ w, κ w ∈ cylinderBox P i k k' (α a) ↔ w ∈ cylinderBox P i k k' a := fun w => by
    rw [cylinderBox, mem_ofPred_eq, (hκ w).1, (hκ w).2, hα.le_iff_le]
    rfl
  have hbox' : ∀ w, κ' w ∈ cylinderBox P i k k' (α a) ↔ w ∈ cylinderBox P i k k' 0 := fun w => by
    rw [cylinderBox, mem_ofPred_eq, (hκ' w).2]
    exact ⟨fun h => ⟨(e w).1.2.1, h.2⟩, fun h => ⟨(hα.monotone ha.2.le).trans (hκ' w).1, h.2⟩⟩
  have hUb : Disjoint U (cylinderBox P i k k' 0) := disjoint_left.2 fun w hw hb => hUP w hw <| by
    obtain ⟨u, hu, h⟩ := hb.2
    exact (mem_intervalSet P).2 ⟨i, u, ⟨(Skein.cableStrand_mem_Icc k (by norm_num)).1.trans hu.1,
      hu.2.trans (Skein.cableStrand_mem_Icc k' (by norm_num)).2⟩, h⟩
  have hclosed : IsClosed (κ '' (V \ cylinderBox P i k k' a) ∪
      κ' '' ((P.strands ∪ U) \ cylinderBox P i k k' 0)) := by
    refine (hg.1.continuous_left.isClosedMap _ ?_).union (hg.1.continuous_right.isClosedMap _ ?_)
    · obtain ⟨O, hO, hVO⟩ := hsep
      rw [← sdiff_self_inter, ← hVO, sdiff_self_inter]
      exact hV.sdiff hO
    · rw [union_sdiff_distrib, hUb.sdiff_eq_left]
      exact (isClosed_strands_sdiff hk).union hU
  have hset : (κ '' V ∪ κ' '' (P.strands ∪ U)) ∩ cylinderBox P i k k' (α a) =
      κ '' (V ∩ cylinderBox P i k k' a) ∪ κ' '' (P.strands ∩ cylinderBox P i k k' 0) := by
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩, hz⟩
      · exact Or.inl ⟨w, ⟨hw, (hbox w).1 hz⟩, rfl⟩
      · exact Or.inr ⟨w, ⟨hw.resolve_right fun h => disjoint_left.1 hUb h ((hbox' w).1 hz),
          (hbox' w).1 hz⟩, rfl⟩
    · rintro (⟨w, ⟨hw, hz⟩, rfl⟩ | ⟨w, ⟨hw, hz⟩, rfl⟩)
      · exact ⟨Or.inl ⟨w, hw, rfl⟩, (hbox w).2 hz⟩
      · exact ⟨Or.inr ⟨w, Or.inl hw, rfl⟩, (hbox' w).2 hz⟩
  refine mk_cylinder_turnback_eq_zero hp hA (W := κ '' V ∪ κ' '' (P.strands ∪ U)) hk
    ⟨hα0.symm.trans_lt (hα ha.1), (hα ha.2).trans_le ((hκ' w₀).1.trans (e (κ' w₀)).1.2.2)⟩ ?_
      hclosed.isOpen_compl ?_ h hX (L := L) ?_
  · rw [hset]
    refine ⟨⟨κ w₀, Or.inl ⟨w₀, hw₀, rfl⟩⟩, isPreconnected_of_forall (κ w₀) ?_⟩
    have hK : IsPreconnected (κ '' (V ∩ cylinderBox P i k k' a)) :=
      hconn.isPreconnected.image _ hg.1.continuous_left.continuousOn
    rintro _ (⟨w, hw, rfl⟩ | ⟨w, ⟨hw, hwb⟩, rfl⟩)
    · exact ⟨_, subset_union_left, ⟨w₀, hw₀, rfl⟩, ⟨w, hw, rfl⟩, hK⟩
    · -- the vertical segment over a point of the two strands
      let σ : Icc (0 : ℝ) 1 → (BordismB.cylinder S.surface).carrier := fun s => e.symm (s, (e w).2)
      have hσ : ∀ s, e (σ s) = (s, (e w).2) := fun s => e.apply_symm_apply _
      have h0 : collarProfile (halfLineCoord (halfLineMk 0)) = 0 := by
        rw [halfLineCoord_mk_of_nonneg le_rfl, collarProfile_zero]
      have hout : (BordismB.cylinder S.surface).outCollar (halfLineMk 0, (e w).2) = σ 1 :=
        e.eq_symm_apply.2 (Prod.ext (Subtype.ext ((fst_cylinderDiffeomorph_outCollar _).trans
          ((congrArg (1 - ·) h0).trans (sub_zero 1)))) rfl)
      have hin : (BordismB.cylinder S.surface).inCollar (halfLineMk 0, (e w).2) = σ 0 :=
        e.eq_symm_apply.2
          (Prod.ext (Subtype.ext ((fst_cylinderDiffeomorph_inCollar _).trans h0)) rfl)
      refine ⟨κ '' (V ∩ cylinderBox P i k k' a) ∪ κ' '' range σ, union_subset_union_right _
        (image_mono (range_subset_iff.2 fun s => ⟨?_, ?_, ?_⟩)), Or.inl ⟨w₀, hw₀, rfl⟩,
        Or.inr ⟨w, ⟨(e w).1, e.symm_apply_apply w⟩, rfl⟩, hK.union (κ (σ 1)) ⟨_, ⟨?_, ?_, ?_⟩, rfl⟩
          ⟨_, mem_range_self 0, ((hg.1.eq_iff _ _).2 ⟨_, hout.symm, hin.symm⟩).symm⟩ ?_⟩
      · exact (congrArg (fun z => z.2 ∈ P.cableSet) (hσ s)).mpr hw
      · exact (e (σ s)).1.2.1
      · exact (congrArg (fun z => z.2 ∈ _) (hσ s)).mpr hwb.2
      · exact hout ▸ hend _ hw
      · exact (congrArg (fun z => a ≤ (z.1 : ℝ)) (hσ 1)).mpr ha.2.le
      · exact (congrArg (fun z => z.2 ∈ _) (hσ 1)).mpr hwb.2
      · exact (isPreconnected_range (e.symm.continuous.comp
          (continuous_id.prodMk continuous_const))).image _ hg.1.continuous_right.continuousOn
  · ext z
    refine and_congr_right fun hz => ⟨fun h => ?_, ?_⟩
    · rcases hz with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · exact (hbox w).2 (not_not.1 fun h' => h (Or.inl ⟨w, ⟨hw, h'⟩, rfl⟩))
      · exact (hbox' w).2 (not_not.1 fun h' => h (Or.inr ⟨w, ⟨hw, h'⟩, rfl⟩))
    · rintro h (⟨w, ⟨-, hw⟩, rfl⟩ | ⟨w, ⟨-, hw⟩, rfl⟩)
      · exact hw ((hbox w).1 h)
      · exact hw ((hbox' w).1 h)
  · rw [image_union l₁, image_union d, ← image_comp, ← image_comp, ← image_comp, ← image_comp, hd₁,
      hd₂, union_assoc]

/-- A turnback between two strands of `P`, continued by the straight strands of `P` and by a tangle
beside them, has the vector zero. -/
theorem toState_comp_turnback_eq_zero (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (h : IsJoin P Q W) {V U : Set (cylinder S).toBordismB.carrier}
    (hV : IsThrough (BandedPoints.empty S) W (cylinder S).toBordismB V)
    (hU : IsThrough Q (BandedPoints.empty S) (cylinder S).toBordismB U)
    (hUP : ∀ w ∈ U, (cylinderDiffeomorph S.surface w).2 ∉ intervalSet P)
    (hPU : IsThrough W P (cylinder S).toBordismB (P.strands ∪ U))
    {i : Fin P.count} {k k' : Fin (P.colour i)} (hk : (k : ℕ) + 1 = k') {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hconn : IsConnected (V ∩ cylinderBox P i k k' a))
    (hsep : ∃ O, IsOpen O ∧ V ∩ O = V ∩ cylinderBox P i k k' a) :
    toState p A P ∘ₗ throughMap hp hA hPU ∘ₗ throughMap hp hA hV = 0 := by
  refine raw_hom_ext fun F => ?_
  obtain ⟨X₁, i₁, i₂, h₁⟩ := ExtendedBordismB.exists_extendedGluing F.2.1 (cylinder S)
  obtain ⟨X₂, l₁, l₂, h₂⟩ := ExtendedBordismB.exists_extendedGluing X₁ (cylinder S)
  have hT₁ := hV.isTangle h₁
  have hT₂ := hPU.isTangle (F := ⟨F.1, X₁, _, hT₁⟩) h₂
  refine (congrArg (toState p A P) ((congrArg (throughMap hp hA hPU)
    (throughMap_rawMk hp hA hV hT₁ h₁ rfl)).trans
      (throughMap_rawMk hp hA hPU hT₂ h₂ rfl))).trans ?_
  have hclosed : ∀ {R R' : BandedPoints S} {V : Set (BordismB.cylinder S.surface).carrier},
      IsThrough R R' (BordismB.cylinder S.surface) V → IsClosed V := fun h => by
    obtain ⟨n, m, b, a, hp, rfl⟩ := h.isRelLink
    exact (Skein.IsRelLinkParam.isCompact_union hp).isClosed
  obtain ⟨ε, hε, hε'⟩ := hV.exists_outCollar
  exact mk_stacked_turnback_eq_zero hp hA hk ha hconn hsep (hclosed hV)
    (fun x hx => (hε' _ (by simpa using hε)).2 (h.cableSet_eq.ge (Or.inl hx))) (hclosed hU) hUP
      h₁ h₂ hT₂

end FurtherNotions.PointAction

end
