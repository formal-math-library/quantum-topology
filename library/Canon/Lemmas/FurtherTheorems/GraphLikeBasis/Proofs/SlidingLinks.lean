/-
Framed links beside a tangle of the cylinder slide along it.
-/
import Canon.Lemmas.FurtherNotions.PointAction.CylinderSeam
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.ClosedMaps
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.PointAlgebra
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.ThroughStrands
import Canon.QuantumRep.OperatorSpace

/-!
# Framed links slide along a tangle

A tangle runs through the cylinder over a surface, and a framed link of the thickened surface has no
point above or below it.  The linear map of the two depends on the skein of the link only.  So the
link may be moved from above the tangle to below it.

## Main results

* `FurtherTheorems.GraphLikeBasis.throughMap_eq_of_mk_eq`: the skein of the link suffices.
* `FurtherTheorems.GraphLikeBasis.throughMap_strands`: straight strands act as the identity.
* `FurtherTheorems.GraphLikeBasis.throughMap_comp_link`: a link slides along a tangle.
-/

open BordismB hiding cylinder
open Function Manifold Set WRT
open FurtherNotions.PointAction
open FurtherNotions.QuantumAction (cylinder squeeze contMDiff_squeeze injective_squeeze
  preserves_squeeze collarChart collarHeight)
open QuantumRep (punctured shadow)
open Skein (FramedLink SkeinModule)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {S : ExtendedSurface} {P Q : BandedPoints S} {p : ℕ} {A : ℂˣ}

/-- The thickened part of a surface off a set lies in the cylinder over the surface. -/
theorem squeeze_off_embedding (M : Set S.surface.carrier) :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞
        (squeeze S.surface ∘ Prod.map (Subtype.val : punctured M → _) (id : ℝ → ℝ)) ∧
      Injective (squeeze S.surface ∘ Prod.map (Subtype.val : punctured M → _) (id : ℝ → ℝ)) ∧
      (Skein.thickenedOrientation (S.surface.orientation.restrictOpens (punctured M))).Preserves
        (BordismB.cylinder S.surface).orientation
        (squeeze S.surface ∘ Prod.map (Subtype.val : punctured M → _) (id : ℝ → ℝ)) :=
  ⟨(contMDiff_squeeze _).comp (contMDiff_subtype_val.prodMap contMDiff_id),
    (injective_squeeze _).comp (Subtype.val_injective.prodMap injective_id),
    fun q => (preserves_squeeze S.surface _).comp
      (Manifold.Orientation.Preserves.prodMap (S.surface.orientation.restrictOpens_preserves _)
        (Manifold.Orientation.Preserves.id _)
        (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp)) mdifferentiable_id q)
      ((contMDiff_squeeze _).mdifferentiable (by simp) _)
      ((contMDiff_subtype_val.prodMap contMDiff_id).mdifferentiable (n := ∞) (by simp) _)⟩

/-- The thickened surface does not meet the ends of the cylinder. -/
theorem squeeze_ne_collar (q : S.surface.carrier × ℝ) (y : S.surface.carrier) :
    squeeze S.surface q ≠ (BordismB.cylinder S.surface).inCollar (halfLineMk 0, y) ∧
      squeeze S.surface q ≠ (BordismB.cylinder S.surface).outCollar (halfLineMk 0, y) := by
  have h := FurtherNotions.QuantumAction.sigmoid_mem_Ioo q.2
  rw [← (cylinderDiffeomorph_squeeze q).1] at h
  exact ⟨fun e => h.1.ne' (e ▸ (cylinderInCollar_fst_eq_zero_iff _).2
      (halfLineCoord_mk_of_nonneg le_rfl)),
    fun e => h.2.ne (e ▸ (cylinderOutCollar_fst_eq_one_iff _).2
      (halfLineCoord_mk_of_nonneg le_rfl))⟩

/-- A set is added to the innermost of three sets. -/
theorem image_union_image_union {α β γ δ : Type*} (k : β → γ) (f : α → β) (c : δ → α) (a : Set β)
    (V : Set α) (b : Set γ) (L : Set δ) :
    ((k ∘ f) ∘ c) '' L ∪ (k '' (a ∪ f '' V) ∪ b) = k '' (a ∪ f '' (c '' L ∪ V)) ∪ b := by
  simp only [image_union, image_comp]
  ac_rfl

/-- **The skein of a framed link beside a tangle** determines their linear map. -/
theorem throughMap_eq_of_mk_eq (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {V : Set (cylinder S).toBordismB.carrier} (hV : IsThrough Q P (cylinder S).toBordismB V)
    {M : Set S.surface.carrier} (hVM : ∀ w ∈ V, (cylinderDiffeomorph S.surface w).2 ∈ M)
    {L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured M × ℝ)}
    (h : SkeinModule.mk (Skein.thickenedOrientation
        (S.surface.orientation.restrictOpens (punctured M))) ℂ A L =
      SkeinModule.mk (Skein.thickenedOrientation
        (S.surface.orientation.restrictOpens (punctured M))) ℂ A L')
    {W W' : Set (cylinder S).toBordismB.carrier} (hW : IsThrough Q P (cylinder S).toBordismB W)
    (hW' : IsThrough Q P (cylinder S).toBordismB W')
    (hL : W = squeeze S.surface '' shadow L ∪ V) (hL' : W' = squeeze S.surface '' shadow L' ∪ V) :
    throughMap hp hA hW = throughMap hp hA hW' := by
  refine raw_hom_ext fun F => ?_
  have := F.1.2
  obtain ⟨X, j₁, j₂, hj⟩ := ExtendedBordismB.exists_extendedGluing F.2.1 (cylinder S)
  rw [throughMap_rawMk hp hA hW (hW.isTangle hj) hj rfl,
    throughMap_rawMk hp hA hW' (hW'.isTangle hj) hj rfl]
  refine rawMk_eq hp hA fun t => ?_
  have := t.1.2
  obtain ⟨Z, k₁, k₂, hZ⟩ := ExtendedBordismB.exists_extendedGluing X t.2.1
  obtain ⟨J, hJ⟩ := (hV.isTangle hj).exists_framedLink_union hZ.1 t.2.2.2
  obtain ⟨Φ, hΦ⟩ := exists_skeinValue hp hA Z
  obtain ⟨hκ, hκi, hκo⟩ := squeeze_off_embedding M
  set κ := squeeze S.surface ∘ Prod.map (Subtype.val : punctured M → _) (id : ℝ → ℝ) with hκ'
  have hc := (hZ.1.contMDiff_left.comp hj.1.contMDiff_right).comp hκ
  have hci := (hZ.1.injective_left.comp hj.1.injective_right).comp hκi
  have hco : (Skein.thickenedOrientation
      (S.surface.orientation.restrictOpens (punctured M))).Preserves Z.toBordismB.orientation
        ((k₁ ∘ j₂) ∘ κ) := fun q =>
    ((hZ.1.preserves_left _).comp (hj.1.preserves_right (κ q))
      (hZ.1.contMDiff_left.mdifferentiable (by simp) _)
      (hj.1.contMDiff_right.mdifferentiable (by simp) _)).comp (hκo q)
      ((hZ.1.contMDiff_left.comp hj.1.contMDiff_right).mdifferentiable (by simp) _)
      (hκ.mdifferentiable (by simp) _)
  have hd : Disjoint (range ((k₁ ∘ j₂) ∘ κ)) (J : Set Z.toBordismB.carrier) := by
    rw [hJ, disjoint_left]
    rintro _ ⟨q, rfl⟩ (⟨_, ⟨w, -, rfl⟩ | ⟨w, hw, rfl⟩, he⟩ | ⟨w, -, he⟩)
    · obtain ⟨y, -, hy⟩ := (hj.1.eq_iff _ _).1 (hZ.1.injective_left he)
      exact (squeeze_ne_collar _ y).1 hy
    · obtain rfl := hj.1.injective_right (hZ.1.injective_left he)
      have h := hVM _ hw
      rw [hκ', comp_apply, (cylinderDiffeomorph_squeeze _).2] at h
      exact q.1.2 (subset_closure h)
    · obtain ⟨y, hy, -⟩ := (hZ.1.eq_iff _ _).1 he.symm
      exact (squeeze_ne_collar _ y).2 (hj.1.injective_right (hy.trans (hj.1.outCollar_zero y).symm))
  have key : ∀ (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured M × ℝ))
      {W : Set (cylinder S).toBordismB.carrier} (hW : IsThrough Q P (cylinder S).toBordismB W),
      W = squeeze S.surface '' shadow L ∪ V →
      PointFilling.testValue p A t (⟨F.1, X, _, hW.isTangle hj⟩ : PointFilling P) =
        Φ (SkeinModule.unionRight (Skein.thickenedOrientation
          (S.surface.orientation.restrictOpens (punctured M))) Z.toBordismB.orientation ℂ A
            ((k₁ ∘ j₂) ∘ κ) J (SkeinModule.mk (Skein.thickenedOrientation
              (S.surface.orientation.restrictOpens (punctured M))) ℂ A L)) := by
    intro L W hW hL
    rw [SkeinModule.unionRight_mk hc hci hco hd]
    refine PointFilling.testValue_eq hp hA
      ⟨Z, _, k₁, k₂, hZ, (FramedLink.coe_map_union hc hci hco L hd).trans ?_, hΦ _⟩
    show _ = k₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' W) ∪ k₂ '' t.2.2.1
    rw [hL, hJ, shadow, ← image_comp]
    exact image_union_image_union k₁ j₂ κ _ V _ _
  rw [key L hW hL, key L' hW' hL', h]

/-- A framed link beside a tangle that runs through makes such a tangle with it. -/
theorem isThrough_link_union {V : Set (cylinder S).toBordismB.carrier}
    (hV : IsThrough Q P (cylinder S).toBordismB V) {M : Set S.surface.carrier}
    (hVM : ∀ w ∈ V, (cylinderDiffeomorph S.surface w).2 ∈ M)
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured M × ℝ)) :
    IsThrough Q P (cylinder S).toBordismB (squeeze S.surface '' shadow L ∪ V) := by
  obtain ⟨hκ, hκi, hκo⟩ := squeeze_off_embedding M
  refine (isJoin_empty Q).symm.isThrough_union (isJoin_empty P).symm (isThrough_link (V := _)
    ((FramedLink.coe_map hκ hκi hκo L).trans (image_comp ..))) hV (disjoint_left.2 ?_)
  rintro _ ⟨_, ⟨q, -, rfl⟩, rfl⟩ hw
  have h := hVM _ hw
  rw [(cylinderDiffeomorph_squeeze _).2] at h
  exact q.1.2 (subset_closure h)

/-- **Straight strands act as the identity.** -/
theorem throughMap_strands (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (P : BandedPoints S) : throughMap hp hA (isThrough_strands P) = LinearMap.id :=
  raw_hom_ext fun F => by
    obtain ⟨j₁, j₂, hj, hjT, -, -⟩ := exists_isGluing_collar F
    exact throughMap_rawMk hp hA (isThrough_strands P) F.2.2.2 hj hjT.symm

/-- A framed link of the thickened surface, put into the collar of the cylinder, is a framed link of
the thickened surface with the same skein. -/
theorem exists_collarChart_link {M : Set S.surface.carrier} {ε : ℝ} (hε : 0 < ε) {β : ℝ → ℝ}
    (hβ : IsCylinderReparam β) (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured M × ℝ)) :
    ∃ L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured M × ℝ),
      collarChart (BordismB.cylinder S.surface) ε β '' (squeeze S.surface '' shadow L) =
        squeeze S.surface '' shadow L' ∧
      SkeinModule.mk (Skein.thickenedOrientation
          (S.surface.orientation.restrictOpens (punctured M))) ℂ A L' =
        SkeinModule.mk (Skein.thickenedOrientation
          (S.surface.orientation.restrictOpens (punctured M))) ℂ A L := by
  have h0 : ∀ t, 0 < collarHeight ε β t := fun t => (SmoothReparam.shrink_zero hε).symm.trans_lt
    (SmoothReparam.strictMono_shrink hε
      (hβ.pos (FurtherNotions.QuantumAction.sigmoid_mem_Ioo t).1))
  obtain ⟨hs, hd, hv⟩ := FurtherNotions.QuantumAction.collarProfile_comp
    (FurtherNotions.QuantumAction.contDiff_collarHeight hβ) h0
  obtain ⟨g, hg, hgd, hgh⟩ := FurtherNotions.QuantumAction.exists_sigmoid_eq hs (fun t => by
    obtain ⟨a, ha, h⟩ := hd t
    exact (mul_pos ha (FurtherNotions.QuantumAction.deriv_collarHeight_pos hε hβ t)).trans_eq
      h.deriv.symm) hv
  have hL' := FramedLink.coe_map (Skein.Height.contMDiff_prodMap_id (IF := 𝓡 2) hg)
    (injective_id.prodMap (Skein.Height.injective_of_deriv_pos hgd))
    (Skein.thickenedOrientation_preserves_prodMap_id (S.surface.orientation.restrictOpens
      (punctured M)) (hg.differentiable (by simp)) hgd) L
  refine ⟨L.map (Prod.map id g), ?_, SkeinModule.mk_eq_of_isotopic _ ℂ A
    (FramedLink.bandIsotopic_heightChange (L := L) hg hgd contDiff_id Skein.Height.deriv_id_pos hL'
      (by simp)).isotopic⟩
  rw [shadow, shadow, hL', image_image, image_image, image_image, image_image]
  refine image_congr fun q _ => ?_
  refine (FurtherNotions.QuantumAction.collarChart_squeeze _ hβ _).trans ?_
  change (cylinderDiffeomorph S.surface).symm (projIcc 0 1 zero_le_one (collarProfile
    (halfLineCoord (halfLineMk _))), _) = _
  rw [halfLineCoord_mk_of_nonneg (h0 _).le, ← hgh]
  rfl

/-- **A framed link slides along a tangle** that has no point above or below it. -/
theorem throughMap_comp_link (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {V : Set (cylinder S).toBordismB.carrier} (hV : IsThrough Q P (cylinder S).toBordismB V)
    {M : Set S.surface.carrier} (hVM : ∀ w ∈ V, (cylinderDiffeomorph S.surface w).2 ∈ M)
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured M × ℝ))
    {W W' : Set (cylinder S).toBordismB.carrier} (hW : IsThrough Q Q (cylinder S).toBordismB W)
    (hW' : IsThrough P P (cylinder S).toBordismB W')
    (hL : W = squeeze S.surface '' shadow L ∪ Q.strands)
    (hL' : W' = squeeze S.surface '' shadow L ∪ P.strands) :
    throughMap hp hA hV ∘ₗ throughMap hp hA hW = throughMap hp hA hW' ∘ₗ throughMap hp hA hV := by
  obtain ⟨T, hT⟩ := (L.isCompact_coe.image continuous_snd).bddBelow
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨i, hi, hiP, -, hi1⟩ := exists_isGluing_inCollar (P := P) (cylinder S) (K := P.strands)
    (Real.sigmoid_pos T) (fun q _ => by
      change (cylinderDiffeomorph S.surface ((cylinderDiffeomorph S.surface).symm
        (cylinderInCollar _ q))).2 ∈ P.cableSet ↔ _
      rw [Diffeomorph.apply_symm_apply]
      rfl) hβ
  have hiL : i '' (squeeze S.surface '' shadow L) = squeeze S.surface '' shadow L := by
    refine (image_congr fun w hw => hi1 w ?_).trans (image_id _)
    obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := hw
    intro q hq h
    have h2 : ((cylinderInCollar S.surface.carrier q).1 : ℝ) = Real.sigmoid r.2 := by
      refine Eq.trans ?_ (cylinderDiffeomorph_squeeze (Prod.map Subtype.val id r)).1
      rw [← h]
      exact congrArg (fun w => (w.1 : ℝ))
        ((cylinderDiffeomorph S.surface).apply_symm_apply _).symm
    rw [cylinderInCollar_fst] at h2
    have h3 := halfLineCoord_nonneg q.1
    have h4 : Real.sigmoid T ≤ Real.sigmoid r.2 :=
      Real.sigmoid_strictMono.monotone (hT ⟨r, hr, rfl⟩)
    exact absurd ((div_le_self h3 (by linarith)).trans_lt hq) (h2 ▸ h4.not_gt)
  -- the tangle below straight strands
  have hV₂ := hV.union hi.1 (isThrough_strands P)
  have e₂ := throughMap_comp hp hA hi hV (isThrough_strands P) hV₂ rfl
  rw [throughMap_strands, LinearMap.id_comp] at e₂
  have hVM₂ : ∀ w ∈ collarChart (cylinder S).toBordismB (Real.sigmoid T) β '' V ∪ i '' P.strands,
      (cylinderDiffeomorph S.surface w).2 ∈ M := by
    rintro _ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact hVM w hw
    · have h : i w ∈ P.strands := hiP.le (Or.inl ⟨w, hw, rfl⟩)
      obtain ⟨ε, hε, ho⟩ := hV.exists_outCollar
      have h' := hVM _ ((ho (halfLineMk 0, _) (by rwa [halfLineCoord_mk_of_nonneg le_rfl])).2 h)
      exact h'
  have hU := hV.union hi.1 hW'
  -- the link below the tangle
  obtain ⟨ε, hε, hin⟩ := hV₂.exists_inCollar
  obtain ⟨i', hi', hiV, -, -⟩ := exists_isGluing_inCollar (P := Q) (cylinder S) hε hin hβ
  obtain ⟨L', hL₁, hL₂⟩ := exists_collarChart_link (A := A) hε hβ L
  have hU' := hW.union hi'.1 hV₂
  rw [← throughMap_comp hp hA hi hV hW' hU rfl, ← e₂, ← throughMap_comp hp hA hi' hW hV₂ hU' rfl]
  refine throughMap_eq_of_mk_eq hp hA hV₂ hVM₂ hL₂ hU' hU ?_ ?_
  · subst hL
    exact (union_comm _ _).trans ((image_union_union _ _ hiV).symm.trans (congrArg (· ∪ _) hL₁))
  · subst hL'
    exact (congrArg (collarChart (cylinder S).toBordismB (Real.sigmoid T) β '' V ∪ ·)
      ((image_union i _ _).trans (congrArg (· ∪ i '' P.strands) hiL))).trans
        (union_left_comm _ _ _)

end FurtherTheorems.GraphLikeBasis
