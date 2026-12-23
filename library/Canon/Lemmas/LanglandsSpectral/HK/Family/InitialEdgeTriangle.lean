import Canon.Lemmas.LanglandsSpectral.HK.Family.CoCartesianEdgeCriterion
import Canon.Lemmas.LanglandsSpectral.HK.Family.EndLevelExtension
import Canon.Lemmas.LanglandsSpectral.HK.Family.InitialEdge
import Canon.Lemmas.LanglandsSpectral.HK.Family.LevelwiseExtension
import Canon.Lemmas.LanglandsSpectral.HK.Family.PrismHomotopy

/-!
# Initial edges extend over the triangle that is constant at its end

Over `X ⟶ Y ⟶ Y` every section with the part over `{0, 1}` given is joined to the degenerate one
by a homotopy constant in the base, found by reversing the move of the levels to `1`.  When the
edge is initial this homotopy extends to any given part over `{0, 2}`, and is lifted to the whole
chain; its end is the extension.  So initial edges fill the horns over their images.

## Main results

* `LanglandsSpectral.exists_homotopy_endSection`: the homotopy.
* `LanglandsSpectral.extendsFromEdge_of_isInitialEdge`
* `LanglandsSpectral.fillsHornsOverEdge_of_isInitialEdge`
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.MarkedPair

noncomputable section

namespace LanglandsSpectral

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}

variable (e : (correspondenceFamily ω β p) _⦋1⦌)

/-- The section of the degenerate triangle on an edge. -/
abbrev endSection : partPoints ω (endChain e.1) ⟶ E :=
  partPoints.restrict ω e.1 endLevel ≫ e.2.1

/-- The degenerate triangle is a section. -/
theorem isCorrespondenceSection_endSection :
    IsCorrespondenceSection ω β p (endChain e.1) (endSection e) :=
  e.2.2.restrict _ _ _ endLevel

/-- A face of the degenerate triangle that is the edge. -/
theorem endSection_face_eq (i : Fin 3) (hi : (correspondenceFamily ω β p).δ i
      ((correspondenceFamily ω β p).σ 1 e) = e) :
    (⟨(endChain e.1).whiskerLeft (SimplexCategory.δ i).toOrderHom.monotone.functor,
      partPoints.restrict ω (endChain e.1) (SimplexCategory.δ i).toOrderHom ≫ endSection e,
      (isCorrespondenceSection_endSection e).restrict _ _ _ _⟩ :
      (correspondenceFamily ω β p).obj (op ⦋1⦌)) = e :=
  hi

/-- A section over such a face that is the edge is the restriction of the degenerate triangle. -/
theorem eq_of_face_eq {i : Fin 3} (hi : (correspondenceFamily ω β p).δ i
      ((correspondenceFamily ω β p).σ 1 e) = e) (s)
    (hs : (⟨(endChain e.1).whiskerLeft (SimplexCategory.δ i).toOrderHom.monotone.functor, s⟩ :
      (correspondenceFamily ω β p).obj (op ⦋1⦌)) = e) :
    s.1 = partPoints.restrict ω (endChain e.1) (SimplexCategory.δ i).toOrderHom ≫ endSection e :=
  congrArg Subtype.val
    (eq_of_heq (Sigma.mk.inj_iff.1 (hs.trans (endSection_face_eq e i hi).symm)).2)

/-- The degenerate edges are of constant level. -/
theorem levelEdges_degenerate {n : ℕ} (σ : ComposableArrows O n) (y : (partPoints ω σ) _⦋0⦌) :
    (partPoints ω σ).σ 0 y ∈ levelEdges ω σ :=
  (congrArg SubOperation.level (partAt_map ω σ (SimplexCategory.σ 0).op y 0)).trans
    (congrArg SubOperation.level (partAt_map ω σ (SimplexCategory.σ 0).op y 1)).symm

/-- Among the points over the levels `0` and `2`, those over `0` are those over `{0, 1}`. -/
theorem preimage_restrict_partLevels (σ : ComposableArrows O 1) :
    ((partLevels ω (endChain σ)).part {0, 1}).preimage
        (partPoints.restrict ω (endChain σ) (SimplexCategory.δ 1).toOrderHom) =
      (partLevels ω ((endChain σ).whiskerLeft
        (SimplexCategory.δ 1).toOrderHom.monotone.functor)).part {0} := by
  refine Subfunctor.ext (funext fun Δ => Set.ext fun y => ?_)
  change levelsOf ω (endChain σ) _ ⊆ _ ↔ levelsOf ω _ y ⊆ _
  rw [levelsOf_restrict, Finset.image_subset_iff]
  exact forall₂_congr fun l _ => (by decide : ∀ l : Fin 2,
    (SimplexCategory.δ (n := 1) 1).toOrderHom l ∈ ({0, 1} : Finset (Fin 3)) ↔
      l ∈ ({0} : Finset (Fin 2))) l

/-- The marked edges of the prism over the levels `0` and `2`. -/
theorem mem_prismEdges_iff (σ : ComposableArrows O 1)
    {z : (partPoints ω ((endChain σ).whiskerLeft
      (SimplexCategory.δ 1).toOrderHom.monotone.functor) ⊗ (Δ[1] : SSet.{w})) _⦋1⦌} :
    z ∈ prismEdges ω _ ↔
      ((partPoints.restrict ω (endChain σ) (SimplexCategory.δ 1).toOrderHom).app _ z.1 ∈
          levelEdges ω (endChain σ) ∧ ∃ t, z.2 = (Δ[1] : SSet.{w}).σ 0 t) ∨
        ∃ y, z.1 = (partPoints ω _).σ 0 y ∧
          (partPoints.restrict ω (endChain σ) (SimplexCategory.δ 1).toOrderHom).app _ y ∈
            {y | (partAt ω (endChain σ) y 0).level ≤ 1} := by
  refine or_congr (and_congr_left' ?_) (exists_congr fun y => and_congr_right' ?_)
  · have h := fun k => congrArg SubOperation.level (partAt_restrict ω (endChain σ)
      (SimplexCategory.δ 1).toOrderHom z.1 k)
    exact (Eq.congr (h 0) (h 1)).trans Fin.succAbove_right_injective.eq_iff |>.symm
  · rw [Set.mem_ofPred_eq, partAt_restrict]
    exact (by decide : ∀ l : Fin 2, l = 0 ↔
      (SimplexCategory.δ (n := 1) 1).toOrderHom l ≤ 1) _

section

variable {σ : ComposableArrows O 1}

/-- A rule fixing the levels `0` and `1` fixes the points over them. -/
theorem LevelMove.homotopy_eq_of_mem (μ : LevelMove)
    (hμ : ∀ t a, a ∈ ({0, 1} : Finset (Fin 3)) →
      μ.first t a = a ∧ μ.level t a = a ∧ μ.last t a = a)
    {Δ : SimplexCategoryᵒᵖ} {z : ((Δ[1] : SSet.{w}) ⊗ partPoints ω (endChain σ)).obj Δ}
    (hz : z.2 ∈ ((partLevels ω (endChain σ)).part {0, 1}).obj Δ) :
    (μ.homotopy ω).app Δ z = z.2 :=
  μ.homotopy_app_eq fun k => μ.obj_eq_self
    (hμ _ _ (levels_mem_of_mem_partLevels hz k).1).1
    (hμ _ _ (levels_mem_of_mem_partLevels hz k).2.1).2.1
    (hμ _ _ (levels_mem_of_mem_partLevels hz k).2.2).2.2

/-- The two rules that clip at level `1` start alike. -/
theorem levelMove_start_eq :
    atTime 0 _ ≫ levelMoveToId.homotopy ω (σ := σ) =
      atTime 0 _ ≫ levelMoveToEdge.homotopy ω (σ := σ) := by
  refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_
  let y := (atTime 0 (partPoints ω (endChain σ))).app Δ z
  change (levelMoveToId.homotopy ω).app Δ y = (levelMoveToEdge.homotopy ω).app Δ y
  refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) (chain_ext fun k => ?_) ?_
  · refine (levelMoveToId.partAt_homotopy ω y k).trans
      (Eq.trans ?_ (levelMoveToEdge.partAt_homotopy ω y k).symm)
    rfl
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (levelMoveToId.homotopy_snd ω) Δ) y).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (levelMoveToEdge.homotopy_snd ω) Δ) y).symm

/-- The rule to the identity ends at the identity. -/
theorem levelMoveToId_end :
    atTime 1 _ ≫ levelMoveToId.homotopy ω (σ := σ) = 𝟙 _ := by
  refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_
  exact levelMoveToId.homotopy_app_eq (z := (atTime 1 _).app Δ z)
    fun k => levelMoveToId.obj_eq_self rfl rfl rfl

/-- The rule to the edge ends in the parts over the levels `0` and `1`. -/
theorem levelMoveToEdge_end_mem {Δ : SimplexCategoryᵒᵖ}
    (z : (partPoints ω (endChain σ)).obj Δ) :
    (levelMoveToEdge.homotopy ω).app Δ ((atTime 1 _).app Δ z) ∈
      ((partLevels ω (endChain σ)).part {0, 1}).obj Δ :=
  mem_partLevels_of_forall fun k => by
    rw [levelMoveToEdge.partAt_homotopy ω]
    exact ⟨(by decide : ∀ a, levelMoveToEdge.first 1 a ∈ ({0, 1} : Finset (Fin 3))) _,
      (by decide : ∀ a, levelMoveToEdge.level 1 a ∈ ({0, 1} : Finset (Fin 3))) _,
      (by decide : ∀ a, levelMoveToEdge.last 1 a ∈ ({0, 1} : Finset (Fin 3))) _⟩

/-- The homotopy of a rule with parameters at a time. -/
theorem LevelMove.atTime_moveOn (μ : LevelMove) (ε : Fin 2) (U : SSet.{w}) :
    atTime ε _ ≫ μ.moveOn ω U =
      lift (fst (partPoints ω (endChain σ)) U ≫ atTime ε _ ≫ μ.homotopy ω) (snd _ _) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, lift_fst, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ μ.homotopy ω) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  · simp

variable [Quasicategory (B ⊗ NFin.{w})] (hp : IsCoCartesianFibration p)

include hp in
/-- A marked family of sections that is pulled back from the edge on the part over `{0, 1}` is
joined to the pulled back one by a homotopy over a constant base, constant on that part, with
coCartesian components at the parts of level at most `1`. -/
theorem exists_homotopy_endSection {U : SSet.{w}} (s : partPoints ω σ ⟶ E)
    (F : partPoints ω (endChain σ) ⊗ U ⟶ E)
    (hF : F ≫ p = fst _ _ ≫ partPoints.base ω β (endChain σ))
    (hFM : ∀ z : (partPoints ω (endChain σ) ⊗ U) _⦋1⦌, z.1 ∈ levelEdges ω (endChain σ) →
      (∃ u, z.2 = U.σ 0 u) → IsCoCartesianEdge p (F.app _ z))
    (hF01 : ∀ (Δ : SimplexCategoryᵒᵖ) (z : (partPoints ω (endChain σ) ⊗ U).obj Δ),
      z.1 ∈ ((partLevels ω (endChain σ)).part {0, 1}).obj Δ →
        F.app Δ z = (partPoints.restrict ω σ endLevel ≫ s).app Δ z.1) :
    ∃ c : (Δ[1] : SSet.{w}) ⊗ (partPoints ω (endChain σ) ⊗ U) ⟶ E,
      c ≫ p = snd _ _ ≫ fst _ _ ≫ partPoints.base ω β (endChain σ) ∧
      atTime 0 _ ≫ c = fst _ _ ≫ partPoints.restrict ω σ endLevel ≫ s ∧ atTime 1 _ ≫ c = F ∧
      (∀ (Δ : SimplexCategoryᵒᵖ)
        (z : ((Δ[1] : SSet.{w}) ⊗ (partPoints ω (endChain σ) ⊗ U)).obj Δ),
        z.2.1 ∈ ((partLevels ω (endChain σ)).part {0, 1}).obj Δ →
          c.app Δ z = (partPoints.restrict ω σ endLevel ≫ s).app Δ z.2.1) ∧
      ∀ k : (partPoints ω (endChain σ) ⊗ U) _⦋0⦌, (partAt ω (endChain σ) k.1 0).level ≤ 1 →
        IsCoCartesianEdge p (c.app _ (stdSimplex.objEquiv.symm (𝟙 _),
          (partPoints ω (endChain σ) ⊗ U).σ 0 k)) := by
  let C := partPoints ω (endChain σ)
  let L₀₁ := (partLevels ω (endChain σ)).part {0, 1}
  have hbase : ∀ μ : LevelMove, (μ.moveOn ω U ≫ F) ≫ p =
      snd _ _ ≫ fst _ _ ≫ partPoints.base ω β (endChain σ) := fun μ => by
    rw [Category.assoc, hF, μ.moveOn_base ω β U]
  have hconst : ∀ μ : LevelMove, (∀ t a, a ∈ ({0, 1} : Finset (Fin 3)) →
      μ.first t a = a ∧ μ.level t a = a ∧ μ.last t a = a) →
      ∀ (Δ : SimplexCategoryᵒᵖ) (z : ((Δ[1] : SSet.{w}) ⊗ (C ⊗ U)).obj Δ),
        z.2.1 ∈ L₀₁.obj Δ → (μ.moveOn ω U ≫ F).app Δ z = F.app Δ z.2 := fun μ hμ Δ z hz =>
    congrArg (F.app Δ) (Prod.ext (μ.homotopy_eq_of_mem hμ (z := (z.1, z.2.1)) hz) rfl)
  obtain ⟨c, hcp, hc₀, hc₁, hcN, hcE⟩ := exists_reverse_homotopy hp (L₀₁.preimage (fst C U))
    (fst _ _ ≫ partPoints.base ω β (endChain σ)) (levelMoveToId.moveOn ω U ≫ F)
    (levelMoveToEdge.moveOn ω U ≫ F) (hbase _) (hbase _)
    (by rw [← Category.assoc, LevelMove.atTime_moveOn, levelMove_start_eq,
      ← LevelMove.atTime_moveOn, Category.assoc])
    (fun k => hFM _ (levelMoveToEdge.levelEdge_component rfl) ⟨k.2, rfl⟩)
    (fun Δ z hz => (hconst levelMoveToId (by decide) Δ z hz).trans
      (hconst levelMoveToId (by decide) Δ ((atTime 0 _).app Δ z.2) hz).symm)
    (fun Δ z hz => (hconst levelMoveToEdge (by decide) Δ z hz).trans
      (hconst levelMoveToEdge (by decide) Δ ((atTime 0 _).app Δ z.2) hz).symm)
  refine ⟨c, hcp, hc₀.trans ?_, hc₁.trans ?_, fun Δ z hz => ?_, fun k hk => hcE k ?_⟩
  · ext Δ z
    let y := (levelMoveToEdge.homotopy ω).app Δ ((atTime 1 C).app Δ z.1)
    refine (hF01 Δ (y, z.2) (levelMoveToEdge_end_mem z.1)).trans ?_
    exact congrArg (s.app Δ) (ConcreteCategory.congr_hom (NatTrans.congr_app
      (levelMoveToEdge.homotopy_restrict ω) Δ) ((atTime 1 C).app Δ z.1))
  · rw [← Category.assoc, LevelMove.atTime_moveOn, levelMoveToId_end, Category.comp_id,
      lift_fst_snd, Category.id_comp]
  · exact (hcN Δ z hz).trans ((hconst levelMoveToId (by decide) Δ ((atTime 0 _).app Δ z.2) hz).trans
      (hF01 Δ z.2 hz))
  · refine hFM _ (levelMoveToId.levelEdge_component ?_) ⟨k.2, rfl⟩
    exact (by decide : ∀ a : Fin 3, a ≤ 1 → levelMoveToId.level 0 a = levelMoveToId.level 1 a) _ hk

end

variable {e} [Quasicategory (B ⊗ NFin.{w})] (hp : IsCoCartesianFibration p)

include hp in
/-- **Initial edges extend over the triangle that is constant at its end.** -/
theorem extendsFromEdge_of_isInitialEdge (he : IsInitialEdge ω β p e) :
    ExtendsFromEdge ω β p e (endChain e.1) := by
  intro s hs d hd
  let θ : Fin 2 →o Fin 3 := (SimplexCategory.δ 1).toOrderHom
  let j := partPoints.restrict ω (endChain e.1) θ
  have hθ : Function.Injective θ := Fin.succAbove_right_injective
  have hrange : Subcomplex.range j = (partLevels ω (endChain e.1)).part {0, 2} := by
    have h := image_partPoints_restrict ω (endChain e.1) hθ Finset.univ
    rw [partLevels_univ, Subcomplex.image_top,
      show Finset.univ.image θ = {0, 2} by decide] at h
    exact h
  have : Mono j := by
    rw [NatTrans.mono_iff_mono_app]
    exact fun Δ => (mono_iff_injective _).2 (restrict_app_injective ω (endChain e.1) hθ Δ)
  have hv₀ := isCorrespondenceSection_endSection e
  let L₀₁ := (partLevels ω (endChain e.1)).part {0, 1}
  have hd₀ : ∀ (Δ : SimplexCategoryᵒᵖ) (z : _) (h : z ∈ L₀₁.obj Δ),
      d.app Δ ⟨z, h⟩ = (endSection e).app Δ z := fun Δ z h => by
    obtain ⟨a, rfl⟩ := exists_restrict_eq ω (endChain e.1)
      (τ := (SimplexCategory.δ 2).toOrderHom) Fin.succAbove_right_injective (z := z) fun l hl => by
        have hl' : l ∈ ({0, 1} : Finset (Fin 3)) := h hl
        exact (by decide : ∀ l ∈ ({0, 1} : Finset (Fin 3)),
          ∃ i, (SimplexCategory.δ (n := 1) 2).toOrderHom i = l) l hl'
    rw [hd Δ a h, eq_of_face_eq e (δ_comp_σ_succ_apply (i := (1 : Fin 2)) e) s hs]
    rfl
  rw [← hrange]
  refine ⟨le_sup_left, le_top, fun T T' f hf hfd => ?_⟩
  have hfP : ∀ (Δ : SimplexCategoryᵒᵖ) (z : (partPoints ω (endChain e.1) ⊗ T).obj Δ)
      (h : z ∈ (rim (L₀₁ ⊔ Subcomplex.range j) ⊤ T').obj Δ),
      z.1 ∈ L₀₁.obj Δ → f.app Δ ⟨z, h⟩ = (endSection e).app Δ z.1 := fun Δ z h h₀ =>
    (hfd Δ ⟨z, h⟩ h₀).trans (hd₀ Δ _ h₀)
  -- the homotopy over `T'`
  let F : partPoints ω (endChain e.1) ⊗ (T' : SSet.{w}) ⟶ E :=
    Subcomplex.lift (partPoints ω (endChain e.1) ◁ T'.ι) (fun Δ _ hz => by
      obtain ⟨z, rfl⟩ := hz
      exact mem_rim.2 ⟨trivial, Or.inl z.2.2⟩) ≫ f
  obtain ⟨c, hcp, hc₀, hc₁, hc01, hcE⟩ := exists_homotopy_endSection hp e.2.1 F
    (by rw [Category.assoc, hf.comp]; rfl)
    (fun z hM hz => hf.edge _ hM (hz.imp' Subtype.val fun u hu => congrArg Subtype.val hu))
    (fun Δ z hz => hfP Δ _ _ hz)
  -- the homotopy on the given parts
  have he' : IsInitialEdge ω β p (⟨(endChain e.1).whiskerLeft θ.monotone.functor,
      partPoints.restrict ω (endChain e.1) θ ≫ endSection e,
      hv₀.restrict _ _ _ _⟩ : (correspondenceFamily ω β p).obj (op ⦋1⦌)) := by
    rw [endSection_face_eq e 1 (δ_comp_σ_self_apply (i := (1 : Fin 2)) e)]
    exact he
  obtain ⟨g, hgp, hg, hgE⟩ := exists_homotopy_of_prism (j := j) (P := L₀₁)
    (V := {y | (partAt ω (endChain e.1) y 0).level ≤ 1}) hp hv₀.1 hv₀.2
    (levelEdges_degenerate (ω := ω) (endChain e.1)) hf hfP hcp hc₀
    (fun Δ x u => ConcreteCategory.congr_hom (NatTrans.congr_app hc₁ Δ)
      ((x, u) : (_ ⊗ (T' : SSet.{w})).obj Δ))
    hc01 hcE (partPoints.restrict_base ω β (endChain e.1) θ) rfl
    (preimage_restrict_partLevels e.1)
    (fun z => mem_prismEdges_iff e.1)
    he'
  -- the extension
  refine exists_extension_of_homotopy
    (L₁ := pointsWith ω (endChain e.1) {x | x.level ≤ 1})
    (L₂ := pointsWith ω (endChain e.1) {x | x.level = 2}) hv₀.1 hv₀.2 ?_ hf hgp hg hp
    (fun k hk => hgE k (hk 0)) (fun y => ?_) ?_ (fun n b hb => ?_) fun z hz => ?_
  · rw [LevelParts.sup_inf_eq, hrange, (eq_bot_iff.2 fun Δ z hz => ?_ :
      L₀₁ ⊓ pointsWith ω (endChain e.1) {x | x.level = 2} = ⊥), bot_sup_eq]
    · exact extendsFixing_lastLevel ω β hp
    · exact ((by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)))
        ((hz.2 0).symm ▸ (levels_mem_of_mem_partLevels hz.1 0).2.1 : _)).elim
  · exact ((by decide : ∀ a : Fin 3, a ≤ 1 ∨ a = 2) (partAt ω (endChain e.1) y 0).level).imp
      (fun h k => Subsingleton.elim (α := Fin 1) 0 k ▸ h)
      fun h k => Subsingleton.elim (α := Fin 1) 0 k ▸ h
  · refine eq_bot_iff.2 fun Δ z hz => ?_
    exact ((by decide : ∀ a : Fin 3, a ≤ 1 → a ≠ 2) _ (hz.1 0) (hz.2 0)).elim
  · intro k
    refine le_antisymm (Fin.le_last _) ?_
    have h := (congrArg SubOperation.level
      (partAt_map ω (endChain e.1) (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op b 0)).symm.trans (hb 0)
    change (2 : Fin 3) ≤ _
    rw [← h]
    exact ((((pullback.fst (nerveMap (SubOperation.toOperation (endChain e.1))) ω).app _ b)
      ).map (homOfLE (Fin.zero_le k))).level_le
  · have h : (partAt ω (endChain e.1) z 0).level = (partAt ω (endChain e.1) z 1).level := hz
    refine ((by decide : ∀ a : Fin 3, a ≤ 1 ∨ a = 2)
      (partAt ω (endChain e.1) z 0).level).imp (fun h₀ k => ?_) fun h₀ k => ?_
    · fin_cases k
      · exact h₀
      · exact show (partAt ω (endChain e.1) z 1).level ≤ 1 from h ▸ h₀
    · fin_cases k
      · exact h₀
      · exact h.symm.trans h₀

include hp in
/-- **Initial edges fill the horns over their images.** -/
theorem fillsHornsOverEdge_of_isInitialEdge (hspine : ExtendsFromSpines ω β p)
    (he : IsInitialEdge ω β p e) : FillsHornsOverEdge (correspondenceFamily.proj ω β p) e :=
  fillsHornsOverEdge_of_extends hp hspine (extendsFromEdge_of_isInitialEdge hp he)

end LanglandsSpectral
