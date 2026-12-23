import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.BaseChange
import Canon.Lemmas.LanglandsStatement.Hecke.GlueCharts

/-!
# Torsors glue from an open and a completion

Where an open and a map into `Y` have gluing charts and `Y` is quasi-compact, a torsor on the open
and one on the source of the map with a common restriction to their intersection come from one
torsor on `Y`.

## Main result

* `BeilinsonDrinfeldGrassmannian.HasGlueCharts.canGlue`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor

namespace BeilinsonDrinfeldGrassmannian

variable {k : Type u} [Field k] {Y U D : Over (Spec (CommRingCat.of k))}

/-- Torsors on `U` and `D` with a common restriction to `U ×_Y D` come from one on `Y`. -/
def CanGlue (G : Over (Spec (CommRingCat.of k))) [GrpObj G] (jU : U ⟶ Y) (i : D ⟶ Y) : Prop :=
  ∀ ⦃Dp : Over (Spec (CommRingCat.of k))⦄ ⦃u : Dp ⟶ U⦄ ⦃w : Dp ⟶ D⦄, IsPullback u w jU i →
    ∀ ⦃P : SchemeTorsor G U⦄ ⦃Q : SchemeTorsor G D⦄ ⦃M : SchemeTorsor G Dp⦄
      (eP : MapOver u M P) (eQ : MapOver w M Q),
    ∃ (N : SchemeTorsor G Y) (a : MapOver jU P N) (b : MapOver i Q N),
      eP.hom ≫ a.hom = eQ.hom ≫ b.hom

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {jU : U ⟶ Y} {i : D ⟶ Y}

/-- Gluing does not change under isomorphisms of the open and of the source. -/
theorem CanGlue.of_iso (h : CanGlue G jU i) {U' D' : Over (Spec (.of k))} (eU : U' ≅ U)
    (eD : D' ≅ D) {jU' : U' ⟶ Y} {i' : D' ⟶ Y} (hU : eU.hom ≫ jU = jU') (hD : eD.hom ≫ i = i') :
    CanGlue G jU' i' := by
  intro Dp u w hDp P Q M eP eQ
  have hDp' : IsPullback (u ≫ eU.hom) (w ≫ eD.hom) jU i :=
    hDp.of_iso (Iso.refl Dp) eU eD (Iso.refl Y) (by simp) (by simp) (by simp [hU]) (by simp [hD])
  let rP : MapOver eU.hom P (P.pullback eU.inv) :=
    (MapOver.ofPullback P eU.inv).lift (MapOver.idMap P rfl) eU.hom eU.hom_inv_id
  let rQ : MapOver eD.hom Q (Q.pullback eD.inv) :=
    (MapOver.ofPullback Q eD.inv).lift (MapOver.idMap Q rfl) eD.hom eD.hom_inv_id
  obtain ⟨N, a, b, hab⟩ := h hDp' (eP.comp rP) (eQ.comp rQ)
  exact ⟨N, rP.compOver a hU, rQ.compOver b hD,
    ((Category.assoc _ _ _).symm.trans hab).trans (Category.assoc _ _ _)⟩

section OpenPair

variable {X Y₁ Y₂ V : Over (Spec (CommRingCat.of k))} (jX : X ⟶ Y) {j₁ : Y₁ ⟶ Y} {j₂ : Y₂ ⟶ Y}
  (P : SchemeTorsor G X) {N₁ : SchemeTorsor G Y₁}

/-- The map of a piece restricted to a smaller open. -/
def pieceMap (a₁ : MapOver (pullback.snd jX j₁) (P.pullback (pullback.fst jX j₁)) N₁)
    (k₁ : V ⟶ Y₁) {j : V ⟶ Y} (hj : k₁ ≫ j₁ = j) :
    MapOver (pullback.snd jX j) (P.pullback (pullback.fst jX j)) (N₁.pullback k₁) :=
  (MapOver.ofPullback N₁ k₁).lift
    (((MapOver.ofPullback P (pullback.fst jX j₁)).lift (MapOver.ofPullback P (pullback.fst jX j))
      (pullback.lift (pullback.fst jX j) (pullback.snd jX j ≫ k₁)
        (by rw [Category.assoc, hj, pullback.condition]))
      (pullback.lift_fst _ _ _)).comp a₁)
    (pullback.snd jX j) (pullback.lift_snd _ _ _).symm

/-- The restricted map on points. -/
theorem comp_pieceMap (a₁ : MapOver (pullback.snd jX j₁) (P.pullback (pullback.fst jX j₁)) N₁)
    (k₁ : V ⟶ Y₁) {j : V ⟶ Y} (hj : k₁ ≫ j₁ = j) {T : Over (Spec (.of k))}
    (z : T ⟶ (P.pullback (pullback.fst jX j)).tot) (z₁ : T ⟶ (P.pullback (pullback.fst jX j₁)).tot)
    (h : z₁ ≫ P.pullbackFst _ = z ≫ P.pullbackFst _)
    (h' : z₁ ≫ (P.pullback (pullback.fst jX j₁)).proj ≫ pullback.snd jX j₁ =
      z ≫ (P.pullback (pullback.fst jX j)).proj ≫ pullback.snd jX j ≫ k₁) :
    z ≫ (pieceMap jX P a₁ k₁ hj).hom ≫ N₁.pullbackFst k₁ = z₁ ≫ a₁.hom := by
  refine (congrArg (z ≫ ·) (MapOver.lift_hom_fst _ _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ a₁.hom) ?_))
  refine (P.isPullback_pullbackFst _).hom_ext ?_ (pullback.hom_ext ?_ ?_)
  · rw [h, Category.assoc]
    exact congrArg (z ≫ ·) (MapOver.lift_hom_fst _ _ _ _)
  · simp only [Category.assoc]
    rw [← (P.isPullback_pullbackFst _).w, reassoc_of% h]
    exact congrArg (z ≫ ·) (MapOver.lift_hom_fst_assoc _ _ _ _ _)
  · simp only [Category.assoc, h']
    refine congrArg (z ≫ ·) ?_
    rw [((MapOver.ofPullback P (pullback.fst jX j₁)).lift _ _ _).isPullback.w_assoc,
      pullback.lift_snd]

include jX in
/-- A point of a piece restricted to a smaller open gives one of the piece. -/
theorem exists_piecePoint (k₁ : V ⟶ Y₁) {j : V ⟶ Y} (hj : k₁ ≫ j₁ = j)
    {T : Over (Spec (.of k))} (z : T ⟶ (P.pullback (pullback.fst jX j)).tot) :
    ∃ z₁ : T ⟶ (P.pullback (pullback.fst jX j₁)).tot,
      z₁ ≫ P.pullbackFst _ = z ≫ P.pullbackFst _ ∧
      z₁ ≫ (P.pullback (pullback.fst jX j₁)).proj ≫ pullback.snd jX j₁ =
        z ≫ (P.pullback (pullback.fst jX j)).proj ≫ pullback.snd jX j ≫ k₁ := by
  refine ⟨(P.isPullback_pullbackFst _).lift (z ≫ P.pullbackFst _)
    (z ≫ (P.pullback (pullback.fst jX j)).proj ≫ pullback.lift (pullback.fst jX j)
      (pullback.snd jX j ≫ k₁) (by rw [Category.assoc, hj, pullback.condition])) ?_,
    IsPullback.lift_fst _ _ _ _, ?_⟩
  · rw [Category.assoc, (P.isPullback_pullbackFst _).w, Category.assoc, Category.assoc,
      pullback.lift_fst]
  · rw [IsPullback.lift_snd_assoc, Category.assoc, Category.assoc, pullback.lift_snd]

variable {N₂ : SchemeTorsor G Y₂} {N : SchemeTorsor G Y} {k₁ : V ⟶ Y₁} {k₂ : V ⟶ Y₂}

/-- Maps on the two pieces which agree on their intersection give a map of torsors. -/
theorem exists_mapOver_of_pieces (hp : IsOpenPair j₁ j₂) (hV : IsPullback k₁ k₂ j₁ j₂)
    (q₁ : MapOver j₁ N₁ N) (q₂ : MapOver j₂ N₂ N) (m : N₁.pullback k₁ ⟶ N₂.pullback k₂)
    (hq : N₁.pullbackFst k₁ ≫ q₁.hom = m.hom ≫ N₂.pullbackFst k₂ ≫ q₂.hom)
    (a₁ : MapOver (pullback.snd jX j₁) (P.pullback (pullback.fst jX j₁)) N₁)
    (a₂ : MapOver (pullback.snd jX j₂) (P.pullback (pullback.fst jX j₂)) N₂)
    (hm : (pieceMap jX P a₁ k₁ rfl).hom ≫ m.hom = (pieceMap jX P a₂ k₂ hV.w.symm).hom) :
    ∃ a : MapOver jX P N, P.pullbackFst (pullback.fst jX j₁) ≫ a.hom = a₁.hom ≫ q₁.hom ∧
      P.pullbackFst (pullback.fst jX j₂) ≫ a.hom = a₂.hom ≫ q₂.hom := by
  have hX : IsOpenPair (pullback.fst jX j₁) (pullback.fst jX j₂) :=
    hp.of_isPullback (IsPullback.of_hasPullback jX j₁) (IsPullback.of_hasPullback jX j₂)
  have hP : IsOpenPair (P.pullbackFst (pullback.fst jX j₁))
      (P.pullbackFst (pullback.fst jX j₂)) :=
    hX.of_isPullback (P.isPullback_pullbackFst _) (P.isPullback_pullbackFst _)
  obtain ⟨F, hF₁, hF₂⟩ := hP.exists_desc (IsPullback.of_hasPullback _ _) (a₁.hom ≫ q₁.hom)
    (a₂.hom ≫ q₂.hom) (by
      set z₁ := pullback.fst (P.pullbackFst (pullback.fst jX j₁))
        (P.pullbackFst (pullback.fst jX j₂))
      set z₂ := pullback.snd (P.pullbackFst (pullback.fst jX j₁))
        (P.pullbackFst (pullback.fst jX j₂))
      have hz : z₁ ≫ P.pullbackFst _ = z₂ ≫ P.pullbackFst _ := pullback.condition
      let x₁ := z₁ ≫ (P.pullback (pullback.fst jX j₁)).proj
      let x₂ := z₂ ≫ (P.pullback (pullback.fst jX j₂)).proj
      have hx : x₁ ≫ pullback.fst jX j₁ = x₂ ≫ pullback.fst jX j₂ := by
        simp only [x₁, x₂, Category.assoc, ← (P.isPullback_pullbackFst _).w]
        rw [← Category.assoc, hz, Category.assoc]
      let s := hV.lift (x₁ ≫ pullback.snd jX j₁) (x₂ ≫ pullback.snd jX j₂) (by
        simp only [Category.assoc, ← pullback.condition]
        rw [reassoc_of% hx])
      let t : _ ⟶ Limits.pullback jX (k₁ ≫ j₁) := pullback.lift (x₁ ≫ pullback.fst jX j₁) s
        (by rw [← Category.assoc s, hV.lift_fst]
            simp only [x₁, Category.assoc, pullback.condition])
      let z := (P.isPullback_pullbackFst (pullback.fst jX (k₁ ≫ j₁))).lift
        (z₁ ≫ P.pullbackFst _) t (by
          rw [Category.assoc, (P.isPullback_pullbackFst _).w, pullback.lift_fst]
          exact (Category.assoc _ _ _).symm)
      have e₁ := comp_pieceMap jX P a₁ k₁ rfl z z₁ (IsPullback.lift_fst _ _ _ _).symm (by
        rw [IsPullback.lift_snd_assoc, pullback.lift_snd_assoc, hV.lift_fst]
        exact (Category.assoc _ _ _).symm)
      have e₂ := comp_pieceMap jX P a₂ k₂ hV.w.symm z z₂
        (hz.symm.trans (IsPullback.lift_fst _ _ _ _).symm) (by
        rw [IsPullback.lift_snd_assoc, pullback.lift_snd_assoc, hV.lift_snd]
        exact (Category.assoc _ _ _).symm)
      rw [← Category.assoc, ← e₁, ← Category.assoc z₂, ← e₂, ← hm]
      simp only [Category.assoc, hq])
  have hPG : IsOpenPair
      (lift (fst (P.pullback (pullback.fst jX j₁)).tot G ≫ P.pullbackFst _) (snd _ _))
      (lift (fst (P.pullback (pullback.fst jX j₂)).tot G ≫ P.pullbackFst _) (snd _ _)) :=
    hP.of_isPullback (isPullback_map_fst _ _) (isPullback_map_fst _ _)
  have hproj : F ≫ N.proj = P.proj ≫ jX := hP.hom_ext
    (by
      rw [reassoc_of% hF₁, q₁.isPullback.w, a₁.isPullback.w_assoc, ← pullback.condition,
        (P.isPullback_pullbackFst _).w_assoc])
    (by
      rw [reassoc_of% hF₂, q₂.isPullback.w, a₂.isPullback.w_assoc, ← pullback.condition,
        (P.isPullback_pullbackFst _).w_assoc])
  have hact : P.act ≫ F = lift (fst _ _ ≫ F) (snd _ _) ≫ N.act := hPG.hom_ext
    (by
      rw [← reassoc_of% P.act_pullbackFst, hF₁, reassoc_of% a₁.act_hom, q₁.act_hom]
      simp [comp_lift_assoc, hF₁])
    (by
      rw [← reassoc_of% P.act_pullbackFst, hF₂, reassoc_of% a₂.act_hom, q₂.act_hom]
      simp [comp_lift_assoc, hF₂])
  exact ⟨⟨F, isPullback_of_equivariant F hproj hact, hact⟩, hF₁, hF₂⟩

end OpenPair

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- Gluing may be done on the two pieces of an open pair. -/
theorem HasGlueCharts.canGlue_of_openPair (h : HasGlueCharts jU i) {Y₁ Y₂ : Over (Spec (.of k))}
    {j₁ : Y₁ ⟶ Y} {j₂ : Y₂ ⟶ Y} (hp : IsOpenPair j₁ j₂)
    (h₁ : CanGlue ((Spec (.of H)).asOver (Spec (.of k))) (pullback.snd jU j₁) (pullback.snd i j₁))
    (h₂ : CanGlue ((Spec (.of H)).asOver (Spec (.of k))) (pullback.snd jU j₂) (pullback.snd i j₂)) :
    CanGlue ((Spec (.of H)).asOver (Spec (.of k))) jU i := by
  intro Dp u w hDp P Q M eP eQ
  have glue : ∀ {V : Over (Spec (.of k))} (j : V ⟶ Y),
      CanGlue ((Spec (.of H)).asOver (Spec (.of k))) (pullback.snd jU j) (pullback.snd i j) →
      ∃ (N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) V)
        (a : MapOver (pullback.snd jU j) (P.pullback (pullback.fst jU j)) N)
        (b : MapOver (pullback.snd i j) (Q.pullback (pullback.fst i j)) N),
        ∀ {T : Over (Spec (.of k))} (zP : T ⟶ (P.pullback (pullback.fst jU j)).tot)
          (zQ : T ⟶ (Q.pullback (pullback.fst i j)).tot) (z : T ⟶ M.tot),
          zP ≫ P.pullbackFst _ = z ≫ eP.hom → zQ ≫ Q.pullbackFst _ = z ≫ eQ.hom →
          zP ≫ (P.pullback (pullback.fst jU j)).proj ≫ pullback.snd jU j =
            zQ ≫ (Q.pullback (pullback.fst i j)).proj ≫ pullback.snd i j →
          zP ≫ a.hom = zQ ≫ b.hom := by
    intro V j hg
    let e := hDp.lift (pullback.fst (pullback.snd jU j) (pullback.snd i j) ≫ pullback.fst jU j)
      (pullback.snd (pullback.snd jU j) (pullback.snd i j) ≫ pullback.fst i j)
      (by simp [pullback.condition, pullback.condition_assoc])
    obtain ⟨N, a, b, hab⟩ := hg (IsPullback.of_hasPullback _ _)
      (eP.restrict (pullback.fst _ _) (hDp.lift_fst _ _ _).symm)
      (eQ.restrict (pullback.snd _ _) (hDp.lift_snd _ _ _).symm)
    refine ⟨N, a, b, fun {T} zP zQ z hzP hzQ hz => ?_⟩
    let t := pullback.lift (zP ≫ (P.pullback (pullback.fst jU j)).proj)
      (zQ ≫ (Q.pullback (pullback.fst i j)).proj) (by simpa using hz)
    let z' := (M.isPullback_pullbackFst e).lift z t (hDp.hom_ext
      (by
        simp only [Category.assoc, e, hDp.lift_fst, t, pullback.lift_fst_assoc,
          ← eP.isPullback.w, ← (P.isPullback_pullbackFst _).w]
        rw [reassoc_of% hzP])
      (by
        simp only [Category.assoc, e, hDp.lift_snd, t, pullback.lift_snd_assoc,
          ← eQ.isPullback.w, ← (Q.isPullback_pullbackFst _).w]
        rw [reassoc_of% hzQ]))
    have eA : z' ≫ (eP.restrict (pullback.fst _ _) (hDp.lift_fst _ _ _).symm).hom = zP := by
      refine (P.isPullback_pullbackFst _).hom_ext ?_ ?_
      · rw [Category.assoc, MapOver.restrict_hom_fst, IsPullback.lift_fst_assoc, hzP]
      · rw [Category.assoc, MapOver.restrict_hom_proj, IsPullback.lift_snd_assoc,
          pullback.lift_fst]
    have eB : z' ≫ (eQ.restrict (pullback.snd _ _) (hDp.lift_snd _ _ _).symm).hom = zQ := by
      refine (Q.isPullback_pullbackFst _).hom_ext ?_ ?_
      · rw [Category.assoc, MapOver.restrict_hom_fst, IsPullback.lift_fst_assoc, hzQ]
      · rw [Category.assoc, MapOver.restrict_hom_proj, IsPullback.lift_snd_assoc,
          pullback.lift_snd]
    rw [← eA, ← eB]
    exact (Category.assoc _ _ _).trans ((congrArg (z' ≫ ·) hab).trans (Category.assoc _ _ _).symm)
  obtain ⟨N₁, a₁, b₁, c₁⟩ := glue j₁ h₁
  obtain ⟨N₂, a₂, b₂, c₂⟩ := glue j₂ h₂
  -- the two gluings over the intersection
  let k₁ := pullback.fst j₁ j₂
  let k₂ := pullback.snd j₁ j₂
  have hV : IsPullback k₁ k₂ j₁ j₂ := IsPullback.of_hasPullback j₁ j₂
  let j := k₁ ≫ j₁
  have hopen : IsOpenImmersion j.left := by
    have := hp.left
    have : IsOpenImmersion k₁.left :=
      MorphismProperty.of_isPullback (hV.map (Over.forget _)).flip hp.right
    simp only [j, Over.comp_left]
    infer_instance
  let e := hDp.lift (pullback.fst (pullback.snd jU j) (pullback.snd i j) ≫ pullback.fst jU j)
    (pullback.snd (pullback.snd jU j) (pullback.snd i j) ≫ pullback.fst i j)
    (by simp [pullback.condition, pullback.condition_assoc])
  let ePV := eP.restrict (j := pullback.fst jU j) (j' := e) (pullback.fst _ _)
    (hDp.lift_fst _ _ _).symm
  let eQV := eQ.restrict (j := pullback.fst i j) (j' := e) (pullback.snd _ _)
    (hDp.lift_snd _ _ _).symm
  have compat : ∀ {Y' : Over (Spec (.of k))} {j' : Y' ⟶ Y}
      {N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y'}
      (a : MapOver (pullback.snd jU j') (P.pullback (pullback.fst jU j')) N)
      (b : MapOver (pullback.snd i j') (Q.pullback (pullback.fst i j')) N)
      (_ : ∀ {T : Over (Spec (.of k))} (zP : T ⟶ (P.pullback (pullback.fst jU j')).tot)
        (zQ : T ⟶ (Q.pullback (pullback.fst i j')).tot) (z : T ⟶ M.tot),
        zP ≫ P.pullbackFst _ = z ≫ eP.hom → zQ ≫ Q.pullbackFst _ = z ≫ eQ.hom →
        zP ≫ (P.pullback (pullback.fst jU j')).proj ≫ pullback.snd jU j' =
          zQ ≫ (Q.pullback (pullback.fst i j')).proj ≫ pullback.snd i j' →
        zP ≫ a.hom = zQ ≫ b.hom)
      (k' : _ ⟶ Y') (hk : k' ≫ j' = j),
      ePV.hom ≫ (pieceMap jU P a k' hk).hom = eQV.hom ≫ (pieceMap i Q b k' hk).hom := by
    intro Y' j' N a b hc k' hk
    refine (N.isPullback_pullbackFst k').hom_ext ?_ ?_
    · obtain ⟨zP, hP₁, hP₂⟩ := exists_piecePoint jU P k' hk ePV.hom
      obtain ⟨zQ, hQ₁, hQ₂⟩ := exists_piecePoint i Q k' hk eQV.hom
      rw [Category.assoc, Category.assoc, comp_pieceMap jU P a k' hk _ zP hP₁ hP₂,
        comp_pieceMap i Q b k' hk _ zQ hQ₁ hQ₂]
      refine hc zP zQ (M.pullbackFst e) (hP₁.trans (MapOver.restrict_hom_fst _ _ _))
        (hQ₁.trans (MapOver.restrict_hom_fst _ _ _)) ?_
      rw [hP₂, hQ₂, MapOver.restrict_hom_proj_assoc, MapOver.restrict_hom_proj_assoc,
        pullback.condition_assoc]
    · rw [Category.assoc, Category.assoc, (pieceMap jU P a k' hk).isPullback.w,
        (pieceMap i Q b k' hk).isPullback.w, MapOver.restrict_hom_proj_assoc,
        MapOver.restrict_hom_proj_assoc, pullback.condition]
  obtain ⟨m, hma, hmb⟩ := (h.of_isPullback (IsPullback.of_hasPullback jU j)
      (IsPullback.of_hasPullback i j)).exists_hom (IsPullback.of_hasPullback _ _) ePV eQV
    (pieceMap jU P a₁ k₁ rfl) (pieceMap i Q b₁ k₁ rfl) (compat a₁ b₁ c₁ k₁ rfl)
    (pieceMap jU P a₂ k₂ hV.w.symm) (pieceMap i Q b₂ k₂ hV.w.symm)
    (compat a₂ b₂ c₂ k₂ hV.w.symm)
  have hb := (isBaseChange_hom m).comp (isBaseChange_pullbackFst N₂ k₂)
  rw [Category.id_comp] at hb
  obtain ⟨N, r₁, r₂, hr₁, hr₂, hr⟩ :=
    IsBaseChange.exists_glue (isBaseChange_pullbackFst N₁ k₁) hb hV hp
  let q₁ : MapOver j₁ N₁ N := ⟨r₁, hr₁.isPullback, hr₁.act⟩
  let q₂ : MapOver j₂ N₂ N := ⟨r₂, hr₂.isPullback, hr₂.act⟩
  have hq : N₁.pullbackFst k₁ ≫ q₁.hom = m.hom ≫ N₂.pullbackFst k₂ ≫ q₂.hom :=
    hr.trans (Category.assoc _ _ _)
  obtain ⟨a, ha₁, ha₂⟩ := exists_mapOver_of_pieces jU P hp hV q₁ q₂ m hq a₁ a₂ hma
  obtain ⟨b, hb₁, hb₂⟩ := exists_mapOver_of_pieces i Q hp hV q₁ q₂ m hq b₁ b₂ hmb
  have fin : ∀ {Y' : Over (Spec (.of k))} {j' : Y' ⟶ Y}
      {N' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y'}
      {a' : MapOver (pullback.snd jU j') (P.pullback (pullback.fst jU j')) N'}
      {b' : MapOver (pullback.snd i j') (Q.pullback (pullback.fst i j')) N'}
      (q : MapOver j' N' N) (_ : P.pullbackFst _ ≫ a.hom = a'.hom ≫ q.hom)
      (_ : Q.pullbackFst _ ≫ b.hom = b'.hom ≫ q.hom)
      (_ : ∀ {T : Over (Spec (.of k))} (zP : T ⟶ (P.pullback (pullback.fst jU j')).tot)
        (zQ : T ⟶ (Q.pullback (pullback.fst i j')).tot) (z : T ⟶ M.tot),
        zP ≫ P.pullbackFst _ = z ≫ eP.hom → zQ ≫ Q.pullbackFst _ = z ≫ eQ.hom →
        zP ≫ (P.pullback (pullback.fst jU j')).proj ≫ pullback.snd jU j' =
          zQ ≫ (Q.pullback (pullback.fst i j')).proj ≫ pullback.snd i j' →
        zP ≫ a'.hom = zQ ≫ b'.hom),
      pullback.fst (M.proj ≫ u ≫ jU) j' ≫ eP.hom ≫ a.hom =
        pullback.fst (M.proj ≫ u ≫ jU) j' ≫ eQ.hom ≫ b.hom := by
    intro Y' j' N' a' b' q ha' hb' hc
    set z := pullback.fst (M.proj ≫ u ≫ jU) j' with hz
    let zP := (P.isPullback_pullbackFst (pullback.fst jU j')).lift (z ≫ eP.hom)
      (pullback.lift (z ≫ M.proj ≫ u) (pullback.snd _ _)
        (by rw [hz]; simpa using pullback.condition))
      (by rw [pullback.lift_fst, Category.assoc, eP.isPullback.w])
    let zQ := (Q.isPullback_pullbackFst (pullback.fst i j')).lift (z ≫ eQ.hom)
      (pullback.lift (z ≫ M.proj ≫ w) (pullback.snd _ _)
        (by rw [hz, Category.assoc, Category.assoc, ← hDp.w]; exact pullback.condition))
      (by rw [pullback.lift_fst, Category.assoc, eQ.isPullback.w])
    have hP : zP ≫ P.pullbackFst _ = z ≫ eP.hom := IsPullback.lift_fst _ _ _ _
    have hQ : zQ ≫ Q.pullbackFst _ = z ≫ eQ.hom := IsPullback.lift_fst _ _ _ _
    rw [← reassoc_of% hP, ← reassoc_of% hQ, ha', hb', reassoc_of% (hc zP zQ z hP hQ (by
      rw [IsPullback.lift_snd_assoc, IsPullback.lift_snd_assoc, pullback.lift_snd,
        pullback.lift_snd]))]
  exact ⟨N, a, b, (hp.of_isPullback (IsPullback.of_hasPullback (M.proj ≫ u ≫ jU) j₁)
    (IsPullback.of_hasPullback (M.proj ≫ u ≫ jU) j₂)).hom_ext (fin q₁ ha₁ hb₁ c₁)
      (fin q₂ ha₂ hb₂ c₂)⟩

omit [CommRing H] [HopfAlgebra k H] in
/-- An open of an open is an open of the base. -/
theorem restrictIso_hom_snd {X V W : Over (Spec (CommRingCat.of k))} (jX : X ⟶ Y) (j : V ⟶ Y)
    (j₁ : W ⟶ V) {j' : W ⟶ Y} (e : j₁ ≫ j = j') :
    (pullbackLeftPullbackSndIso jX j j₁ ≪≫ pullback.congrHom rfl e).hom ≫ pullback.snd jX j' =
      pullback.snd (pullback.snd jX j) j₁ := by
  subst e
  simp

/-- Over an empty scheme torsors glue. -/
theorem canGlue_of_isEmpty [Flat G.hom] [LocallyOfFinitePresentation G.hom] [IsEmpty Y.left] :
    CanGlue G jU i := by
  intro Dp u w _ P Q M eP eQ
  have hom : ∀ {X : Over (Spec (.of k))} (jX : X ⟶ Y) (P : SchemeTorsor G X),
      Nonempty (MapOver jX P (SchemeTorsor.trivial G Y)) := fun {X} jX P => by
    have : IsEmpty P.tot.left := Function.isEmpty (P.proj ≫ jX).left
    have : IsEmpty (P.tot ⊗ G).left := Function.isEmpty (fst P.tot G).left
    let q : P.tot ⟶ (SchemeTorsor.trivial G Y).tot :=
      Over.homMk (isInitialOfIsEmpty.to _) (isInitialOfIsEmpty.hom_ext _ _)
    exact ⟨⟨q, isPullback_of_equivariant q (Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _))
      (Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)),
      Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)⟩⟩
  obtain ⟨a⟩ := hom jU P
  obtain ⟨b⟩ := hom i Q
  have : IsEmpty M.tot.left := Function.isEmpty ((eP.hom ≫ P.proj) ≫ jU).left
  exact ⟨_, a, b, Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)⟩

section

variable [Algebra.FinitePresentation k H]

/-- Torsors glue over a chart. -/
theorem canGlue_specInclusion {S T : Type u} [CommRing S] [CommRing T] [Algebra k S]
    [Algebra k T] [Algebra S T] [IsScalarTower k S T] {f : S} (hf : IsSMulRegular S f)
    (hT : IsPowerCompletion f T) :
    CanGlue ((Spec (.of H)).asOver (Spec (.of k))) (specInclusion k S (Localization.Away f))
      (specInclusion k S T) := by
  intro Dp u w hDp P Q M eP eQ
  let _ := awayAlgebra f T
  have := isScalarTower_awayAlgebra f T
  have : IsScalarTower k (Localization.Away f) (Localization.Away (algebraMap S T f)) :=
    .of_algebraMap_eq fun r => by
      rw [IsScalarTower.algebraMap_apply k S (Localization.Away f),
        ← IsScalarTower.algebraMap_apply S (Localization.Away f),
        ← IsScalarTower.algebraMap_apply k S]
  let e := (isPullback_specInclusion_away (k := k) (T := T) f).isoIsPullback _ _ hDp
  have hu : e.hom ≫ u =
      specInclusion k (Localization.Away f) (Localization.Away (algebraMap S T f)) :=
    IsPullback.isoIsPullback_hom_fst _ _ _ _
  have hw : e.hom ≫ w = specInclusion k T (Localization.Away (algebraMap S T f)) :=
    IsPullback.isoIsPullback_hom_snd _ _ _ _
  obtain ⟨N, a, b, hab⟩ := hT.exists_glued_torsor hf
    ((MapOver.ofPullback M e.hom).compOver eP hu) ((MapOver.ofPullback M e.hom).compOver eQ hw)
  have : IsIso (M.pullbackFst e.hom) :=
    IsPullback.isIso_fst_of_isIso (M.isPullback_pullbackFst e.hom) inferInstance
  exact ⟨N, a, b, (cancel_epi (M.pullbackFst e.hom)).1
    ((Category.assoc _ _ _).symm.trans (hab.trans (Category.assoc _ _ _)))⟩

/-- **Torsors on the open and on the completion with a common restriction glue** over a
quasi-compact base with gluing charts. -/
theorem HasGlueCharts.canGlue (h : HasGlueCharts jU i) [CompactSpace Y.left] :
    CanGlue ((Spec (.of H)).asOver (Spec (.of k))) jU i := by
  classical
  let Gr := (Spec (.of H)).asOver (Spec (.of k))
  have : Flat Gr.hom := by
    refine (HasRingHomProperty.Spec_iff (P := @Flat)).2 ?_
    exact RingHom.flat_algebraMap_iff.2 Module.Flat.of_free
  have : LocallyOfFinitePresentation Gr.hom := by
    refine (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2 ?_
    exact RingHom.finitePresentation_algebraMap.2 inferInstance
  choose S T iS iT iA iB iC iD f c v e hc hle hy hf hT hv he using fun y => h.2 ⊤ y trivial
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => Set.range (c y).left)
    (fun y => (hc y).base_open.isOpen_range) fun y _ => Set.mem_iUnion.2 ⟨y, hy y⟩
  have key : ∀ (s : Finset Y.left) {V : Over (Spec (.of k))} (j : V ⟶ Y),
      IsOpenImmersion j.left → Set.range j.left = ⋃ y ∈ s, Set.range (c y).left →
      CanGlue Gr (pullback.snd jU j) (pullback.snd i j) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro V j _ hj
      have : IsEmpty V.left := Set.range_eq_empty_iff.1 (hj.trans (by simp))
      exact canGlue_of_isEmpty
    | @insert y s _ ih =>
      intro V j _ hj
      let O : Y.left.Opens := ⟨⋃ z ∈ s, Set.range (c z).left,
        isOpen_biUnion fun z _ => (hc z).base_open.isOpen_range⟩
      have hO : Set.range O.ι ⊆ Set.range j.left := by
        rw [Scheme.Opens.range_ι, hj]
        exact Set.biUnion_subset_biUnion_left fun z hz => Finset.mem_insert_of_mem hz
      have hy' : Set.range (c y).left ⊆ Set.range j.left := by
        rw [hj]
        exact Set.subset_biUnion_of_mem (u := fun z => Set.range (c z).left)
          (Finset.mem_insert_self y s)
      let j₁ : Over.mk (O.ι ≫ Y.hom) ⟶ V := Over.homMk (IsOpenImmersion.lift j.left O.ι hO)
        (by rw [← Over.w j, IsOpenImmersion.lift_fac_assoc]; rfl)
      let j₂ : (Spec (.of (S y))).asOver (Spec (.of k)) ⟶ V :=
        Over.homMk (IsOpenImmersion.lift j.left (c y).left hy')
          (by rw [← Over.w j, IsOpenImmersion.lift_fac_assoc, Over.w])
      have e₁ : j₁ ≫ j = openInclusion O :=
        Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hO)
      have e₂ : j₂ ≫ j = c y := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hy')
      have hp : IsOpenPair j₁ j₂ := by
        refine ⟨?_, ?_, fun p => ?_⟩
        · have : IsOpenImmersion (j₁.left ≫ j.left) := by
            rw [← Over.comp_left, e₁]
            exact inferInstanceAs (IsOpenImmersion O.ι)
          exact IsOpenImmersion.of_comp _ j.left
        · have : IsOpenImmersion (j₂.left ≫ j.left) := by
            rw [← Over.comp_left, e₂]
            exact hc y
          exact IsOpenImmersion.of_comp _ j.left
        · obtain ⟨z, hz, q, hq⟩ := Set.mem_iUnion₂.1 (hj.subset ⟨p, rfl⟩)
          obtain rfl | hz := Finset.mem_insert.1 hz
          · exact .inr ⟨q, j.left.isOpenEmbedding.injective
              ((congrArg (fun t => t.left q) e₂).trans hq)⟩
          · exact .inl ⟨⟨j.left p, Set.mem_iUnion₂.2 ⟨z, hz, q, hq⟩⟩,
              j.left.isOpenEmbedding.injective
                (congrArg (fun t => t.left ⟨j.left p, Set.mem_iUnion₂.2 ⟨z, hz, q, hq⟩⟩) e₁)⟩
      have hV := h.of_isPullback (IsPullback.of_hasPullback jU j) (IsPullback.of_hasPullback i j)
      refine hV.canGlue_of_openPair hp ?_ ?_
      · refine (ih (openInclusion O) (inferInstanceAs (IsOpenImmersion O.ι)) ?_).of_iso
          (pullbackLeftPullbackSndIso jU j j₁ ≪≫ pullback.congrHom rfl e₁)
          (pullbackLeftPullbackSndIso i j j₁ ≪≫ pullback.congrHom rfl e₁)
          (restrictIso_hom_snd jU j j₁ e₁) (restrictIso_hom_snd i j j₁ e₁)
        exact Scheme.Opens.range_ι O
      · refine (canGlue_specInclusion (hf y) (hT y)).of_iso
          ((pullbackLeftPullbackSndIso jU j j₂ ≪≫ pullback.congrHom rfl e₂) ≪≫
            (hv y).isoPullback.symm)
          ((pullbackLeftPullbackSndIso i j j₂ ≪≫ pullback.congrHom rfl e₂) ≪≫
            (he y).isoPullback.symm) ?_ ?_
        · rw [Iso.trans_hom, Category.assoc, Iso.symm_hom, IsPullback.isoPullback_inv_snd]
          exact restrictIso_hom_snd jU j j₂ e₂
        · rw [Iso.trans_hom, Category.assoc, Iso.symm_hom, IsPullback.isoPullback_inv_snd]
          exact restrictIso_hom_snd i j j₂ e₂
  have huniv : Set.range (𝟙 Y : Y ⟶ Y).left = ⋃ y ∈ t, Set.range (c y).left :=
    (Set.range_id).trans (Set.eq_univ_of_univ_subset ht).symm
  refine (key t (𝟙 Y) (inferInstanceAs (IsOpenImmersion (𝟙 Y.left))) huniv).of_iso
    (asIso (pullback.fst jU (𝟙 Y))).symm (asIso (pullback.fst i (𝟙 Y))).symm ?_ ?_
  all_goals
    simp only [Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq]
    exact (pullback.condition.trans (Category.comp_id _)).symm

end

end BeilinsonDrinfeldGrassmannian
