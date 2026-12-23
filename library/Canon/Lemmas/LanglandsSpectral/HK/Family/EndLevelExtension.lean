import Canon.Lemmas.LanglandsSpectral.HK.Family.CollapsedMoves
import Canon.Lemmas.LanglandsSpectral.HK.Family.ConstantTransport

/-!
# Extension to the parts of the last level of a chain constant at its end

Over a chain `X ⟶ Y ⟶ Y` the parts of level `2` move, by a homotopy constant in the base and
along edges of constant level, to those with levels in `{0, 2}`.  So marked sections extend from
the latter to all parts of level `2`.

## Main definitions and results

* `LanglandsSpectral.pointsWith`: the points over a set of parts.
* `LanglandsSpectral.LevelMove.moveOn`: the homotopy of a rule, with parameters.
* `LanglandsSpectral.extendsFixing_lastLevel`
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.MarkedPair

noncomputable section

namespace LanglandsSpectral

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) {n : ℕ}

/-- The points whose parts all lie in a set. -/
abbrev pointsWith (σ : ComposableArrows O n) (K : Set (SubOperation π σ)) :
    (partPoints ω σ).Subcomplex :=
  (partsIn σ K).preimage (pullback.fst _ ω)

variable {ω} in
/-- A point in the part of a set of levels has all the levels of its parts there. -/
theorem levels_mem_of_mem_partLevels {σ : ComposableArrows O n} {A : Finset (Fin (n + 1))}
    {d : SimplexCategoryᵒᵖ} {z : (partPoints ω σ).obj d}
    (h : z ∈ ((partLevels ω σ).part A).obj d) (k : Fin (d.unop.len + 1)) :
    (partAt ω σ z k).first ∈ A ∧ (partAt ω σ z k).level ∈ A ∧ (partAt ω σ z k).last ∈ A :=
  (levelsOf_subset_iff ω σ z (A : Set (Fin (n + 1)))).1 (Finset.coe_subset.2 h) k

variable {ω} in
/-- A point all whose parts have levels in a set is in the part of the set. -/
theorem mem_partLevels_of_forall {σ : ComposableArrows O n} {A : Finset (Fin (n + 1))}
    {d : SimplexCategoryᵒᵖ} {z : (partPoints ω σ).obj d}
    (h : ∀ k, (partAt ω σ z k).first ∈ A ∧ (partAt ω σ z k).level ∈ A ∧
      (partAt ω σ z k).last ∈ A) :
    z ∈ ((partLevels ω σ).part A).obj d :=
  Finset.coe_subset.1 ((levelsOf_subset_iff ω σ z (A : Set (Fin (n + 1)))).2 h)

variable {σ : ComposableArrows O 1}

namespace LevelMove

variable (μ : LevelMove) (T : SSet.{w})

/-- The homotopy of a rule on the points with parameters. -/
abbrev moveOn : (Δ[1] : SSet.{w}) ⊗ (partPoints ω (endChain σ) ⊗ T) ⟶
    partPoints ω (endChain σ) ⊗ T :=
  lift ((Δ[1] : SSet.{w}) ◁ fst _ _ ≫ μ.homotopy ω) (snd _ _ ≫ snd _ _)

/-- The homotopy with parameters is constant in the base. -/
theorem moveOn_base : μ.moveOn ω T ≫ fst _ _ ≫ partPoints.base ω β (endChain σ) =
    snd _ _ ≫ fst _ _ ≫ partPoints.base ω β (endChain σ) := by
  rw [lift_fst_assoc, Category.assoc, μ.homotopy_base ω β, whiskerLeft_snd_assoc]

variable {ω} in
/-- The component of the homotopy at a point whose level the rule keeps is of constant level. -/
theorem levelEdge_component {y : (partPoints ω (endChain σ)) _⦋0⦌}
    (h : μ.level 0 (partAt ω (endChain σ) y 0).level =
      μ.level 1 (partAt ω (endChain σ) y 0).level) :
    (μ.homotopy ω).app _ (stdSimplex.objEquiv.symm (𝟙 _), (partPoints ω (endChain σ)).σ 0 y) ∈
      levelEdges ω (endChain σ) := by
  refine μ.isLevelEdge_homotopy ?_
  have e : ∀ k, partAt ω (endChain σ) ((partPoints ω (endChain σ)).σ 0 y) k =
      partAt ω (endChain σ) y 0 := fun k =>
    (partAt_map ω (endChain σ) (SimplexCategory.σ 0).op y k).trans
      (congrArg _ (Subsingleton.elim (α := Fin 1) _ _))
  rw [e, e]
  exact h

variable {ω} in
/-- At a time, the rule keeps the edges of constant level. -/
theorem levelEdge_atTime {e : (partPoints ω (endChain σ)) _⦋1⦌} (he : e ∈ levelEdges ω (endChain σ))
    (ε : Fin 2) :
    (μ.homotopy ω).app _ ((atTime ε (partPoints ω (endChain σ))).app _ e) ∈
      levelEdges ω (endChain σ) :=
  μ.isLevelEdge_homotopy (congrArg (μ.level ε) he)

end LevelMove

variable [Quasicategory (B ⊗ NFin.{w})] {p : E ⟶ B ⊗ NFin.{w}} (hp : IsCoCartesianFibration p)

include hp in
/-- **Marked sections extend to the parts of the last level.** -/
theorem extendsFixing_lastLevel :
    ExtendsFixing p (partPoints.base ω β (endChain σ)) (levelEdges ω (endChain σ))
      (SSet.Subcomplex.isInitialBot.to E)
      ((partLevels ω (endChain σ)).part {0, 2} ⊓
        pointsWith ω (endChain σ) {x | x.level = 2})
      (pointsWith ω (endChain σ) {x | x.level = 2}) := by
  refine ⟨bot_le, inf_le_right, fun T T' f hf _ => ?_⟩
  let C := partPoints ω (endChain σ)
  let L₂ := pointsWith ω (endChain σ) {x | x.level = 2}
  let L₀₂ := (partLevels ω (endChain σ)).part {0, 2}
  let μ := levelMoveToLast
  let v := partPoints.base ω β (endChain σ)
  let R := rim (L₀₂ ⊓ L₂) L₂ T'
  -- the rule keeps the last level and fixes the parts over the levels `0` and `2`
  have hkeep : ∀ {Δ : SimplexCategoryᵒᵖ} {z : ((Δ[1] : SSet.{w}) ⊗ C).obj Δ},
      z.2 ∈ L₂.obj Δ → (μ.homotopy ω).app Δ z ∈ L₂.obj Δ := fun {Δ z} hz k => by
    refine (congrArg (fun x => x.level = (2 : Fin 3)) (μ.partAt_homotopy ω z k)).mpr ?_
    change μ.level _ _ = _
    rw [show (partAt ω (endChain σ) z.2 k).level = 2 from hz k]
    exact (by decide : ∀ t, μ.level t 2 = 2) _
  have hlast : ∀ {Δ : SimplexCategoryᵒᵖ} {y : C.obj Δ}, y ∈ L₂.obj Δ →
      ∀ k, (partAt ω (endChain σ) y k).last = 2 := fun {Δ y} hy k =>
    le_antisymm (Fin.le_last _) ((show (2 : Fin 3) ≤ _ from (hy k).symm.le).trans
      (partAt ω (endChain σ) y k).le_last)
  have hfix : ∀ {Δ : SimplexCategoryᵒᵖ} {z : ((Δ[1] : SSet.{w}) ⊗ C).obj Δ},
      z.2 ∈ L₂.obj Δ → z.2 ∈ L₀₂.obj Δ → (μ.homotopy ω).app Δ z = z.2 := fun {Δ z} h₂ h₀₂ => by
    refine μ.homotopy_app_eq fun k => μ.obj_eq_self ?_ ?_ ?_
    · exact (by decide : ∀ t a, a ∈ ({0, 2} : Finset (Fin 3)) → μ.first t a = a) _ _
        (levels_mem_of_mem_partLevels h₀₂ k).1
    · rw [show (partAt ω (endChain σ) z.2 k).level = 2 from h₂ k]
      exact (by decide : ∀ t, μ.level t 2 = 2) _
    · rw [hlast h₂ k]
      exact (by decide : ∀ t, μ.last t 2 = 2) _
  have hmove : ∀ {Δ : SimplexCategoryᵒᵖ} {y : C.obj Δ}, y ∈ L₂.obj Δ →
      (μ.homotopy ω).app Δ ((atTime 1 C).app Δ y) ∈ (L₀₂ ⊓ L₂).obj Δ := fun {Δ y} hy => by
    refine ⟨mem_partLevels_of_forall fun k => ?_, hkeep (z := (atTime 1 C).app Δ y) hy⟩
    rw [μ.partAt_homotopy ω]
    exact ⟨(by decide : ∀ a, μ.first 1 a ∈ ({0, 2} : Finset (Fin 3))) _,
      (by decide : ∀ a, μ.level 1 a ∈ ({0, 2} : Finset (Fin 3))) _,
      (by decide : ∀ a, μ.last 1 a ∈ ({0, 2} : Finset (Fin 3))) _⟩
  -- the reversed homotopy on the parameters in `T'`
  let K₀ : (C ⊗ T).Subcomplex := over T L₂ ⊓ T'.preimage (snd _ _)
  let F' : (K₀ : SSet.{w}) ⟶ E :=
    Subcomplex.homOfLE (fun Δ z hz => mem_rim.2 ⟨hz.1, Or.inl hz.2⟩) ≫ f
  have hF' : ∀ {Δ} (z : (K₀ : SSet.{w}).obj Δ),
      F'.app Δ z = f.app Δ ⟨z.1, mem_rim.2 ⟨z.2.1, Or.inl z.2.2⟩⟩ := fun _ => rfl
  let mv : (Δ[1] : SSet.{w}) ⊗ (K₀ : SSet.{w}) ⟶ (K₀ : SSet.{w}) :=
    Subcomplex.lift ((Δ[1] : SSet.{w}) ◁ K₀.ι ≫ μ.moveOn ω T) (fun Δ _ hz => by
      obtain ⟨⟨t, z⟩, rfl⟩ := hz
      exact ⟨hkeep z.2.1, z.2.2⟩)
  obtain ⟨c, hcp, hc₀, hc₁, hcN, hcE⟩ := exists_reverse_homotopy hp
    ((L₀₂.preimage (fst C T)).preimage K₀.ι) (K₀.ι ≫ fst C T ≫ v) (snd _ _ ≫ F') (mv ≫ F')
    (by rw [Category.assoc, Category.assoc, hf.comp]; rfl)
    (by
      rw [Category.assoc, Category.assoc, hf.comp]
      exact congrArg ((Δ[1] : SSet.{w}) ◁ K₀.ι ≫ ·) (μ.moveOn_base ω β T))
    (by
      ext Δ z
      refine congrArg (F'.app Δ) (Subtype.ext (Prod.ext ?_ rfl))
      refine (μ.homotopy_app_eq (z := (atTime 0 C).app Δ z.1.1)
        fun k => μ.obj_eq_self rfl rfl ?_).symm
      exact (congrArg (μ.last 0) (hlast z.2.1 k)).trans (hlast z.2.1 k).symm)
    (fun k => hf.edge ⟨_, _⟩
      (μ.levelEdge_component ((congrArg (μ.level 0) (k.2.1 0)).trans
        (congrArg (μ.level 1) (k.2.1 0)).symm)) ⟨k.1.2, rfl⟩)
    (fun Δ z hz => rfl)
    (fun Δ z hz => by
      refine congrArg (F'.app Δ) (Subtype.ext (Prod.ext ?_ rfl))
      exact (hfix (z := (z.1, z.2.1.1)) z.2.2.1 hz).trans (hfix (z := ((atTime 0 C).app Δ z.2.1.1))
        z.2.2.1 hz).symm)
  -- the transport
  let a : (over T L₂ : SSet.{w}) ⟶ E :=
    Subcomplex.lift ((over T L₂).ι ≫ atTime 1 _ ≫ μ.moveOn ω T) (fun Δ _ hz => by
      obtain ⟨z, rfl⟩ := hz
      exact mem_rim.2 ⟨hkeep z.2, Or.inr (hmove z.2)⟩) ≫ f
  obtain ⟨g, hgT, hgP⟩ := exists_desc_sup
    (cylinder K₀) (cylinder (over T L₂ ⊓ L₀₂.preimage (fst C T)))
    (lift ((cylinder K₀).ι ≫ fst _ _) (Subcomplex.lift ((cylinder K₀).ι ≫ snd _ _)
      (fun Δ _ hz => by obtain ⟨z, rfl⟩ := hz; exact z.2)) ≫ c)
    (Subcomplex.lift ((cylinder _).ι ≫ snd _ _) (fun Δ _ hz => by
      obtain ⟨z, rfl⟩ := hz
      exact mem_rim.2 ⟨z.2.1, Or.inr ⟨z.2.2, z.2.1⟩⟩) ≫ f)
    fun Δ z h h' => (hcN Δ ((z.1, ⟨z.2, h⟩) : ((Δ[1] : SSet.{w}) ⊗ (K₀ : SSet.{w})).obj Δ)
      h'.2).trans rfl
  have hR : R ≤ K₀ ⊔ (over T L₂ ⊓ L₀₂.preimage (fst C T)) := fun Δ z hz => by
    rcases (mem_rim.1 hz).2 with h | h
    · exact Or.inl ⟨hz.1, h⟩
    · exact Or.inr ⟨hz.1, h.1⟩
  have hg₀ : ∀ (Δ : SimplexCategoryᵒᵖ) (z : (C ⊗ T).obj Δ) (h : z ∈ R.obj Δ),
      g.app Δ ⟨(atTime 0 _).app Δ z, hR _ h⟩ = a.app Δ ⟨z, h.1⟩ ∧
        g.app Δ ⟨(atTime 1 _).app Δ z, hR _ h⟩ = f.app Δ ⟨z, h⟩ := fun Δ z h => by
    rcases hR _ h with hT | hP
    · exact ⟨(hgT Δ ((atTime 0 _).app Δ z) hT).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hc₀ Δ) ⟨z, hT⟩),
        (hgT Δ ((atTime 1 _).app Δ z) hT).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hc₁ Δ) ⟨z, hT⟩)⟩
    · refine ⟨(hgP Δ ((atTime 0 _).app Δ z) hP).trans ?_,
        (hgP Δ ((atTime 1 _).app Δ z) hP).trans rfl⟩
      exact congrArg (f.app Δ) (Subtype.ext (Prod.ext
        (hfix (z := (atTime 1 C).app Δ z.1) hP.1 hP.2).symm rfl))
  have hgp : g ≫ p = (cylinder K₀ ⊔ cylinder (over T L₂ ⊓ L₀₂.preimage (fst C T))).ι ≫
      snd _ _ ≫ fst C T ≫ v := by
    refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨z, h | h⟩
    · refine (congrArg (p.app Δ) (hgT Δ z h)).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hcp Δ)
        ((z.1, ⟨z.2, h⟩) : ((Δ[1] : SSet.{w}) ⊗ (K₀ : SSet.{w})).obj Δ)
    · exact (congrArg (p.app Δ) (hgP Δ z h)).trans (hf.app_eq _)
  obtain ⟨l, hlp, hlA, hl₀, hlc, hlE⟩ := exists_transport_cylinder hp
    (A := K₀ ⊔ (over T L₂ ⊓ L₀₂.preimage (fst C T))) (Q := over T L₂)
    (sup_le inf_le_left inf_le_left) (fst C T ≫ v) a g
    (by
      rw [Category.assoc, hf.comp]
      exact congrArg ((over T L₂).ι ≫ atTime 1 _ ≫ ·) (μ.moveOn_base ω β T))
    hgp
    (fun Δ z h => by
      rcases h with h | h
      · exact (hg₀ Δ z (mem_rim.2 ⟨h.1, Or.inl h.2⟩)).1
      · exact (hg₀ Δ z (mem_rim.2 ⟨h.1, Or.inr ⟨h.2, h.1⟩⟩)).1)
    (fun k => by
      obtain ⟨k, h | h⟩ := k
      · refine (congrArg (IsCoCartesianEdge p) (hgT _ _ (Subfunctor.map _ _ h))).mpr ?_
        exact hcE ⟨k, h⟩ (isCoCartesianEdge_app_σ hp.1 F' ⟨k, h⟩)
      · refine (congrArg (IsCoCartesianEdge p) (hgP _ _ (Subfunctor.map _ _ h))).mpr ?_
        exact isCoCartesianEdge_app_σ hp.1 f ⟨k, mem_rim.2 ⟨h.1, Or.inr ⟨h.2, h.1⟩⟩⟩)
  let F : (over T L₂ : SSet.{w}) ⟶ E :=
    Subcomplex.lift ((over T L₂).ι ≫ atTime 1 _) (fun Δ _ hz => by
      obtain ⟨z, rfl⟩ := hz
      exact z.2) ≫ l
  refine ⟨F, ⟨by rw [Category.assoc, hlp]; rfl, fun e hM he => hlE e ?_⟩, fun Δ z h =>
    (hlA Δ ((atTime 1 _).app Δ z) (hR _ h)).trans (hg₀ Δ z h).2⟩
  exact hf.edge ⟨_, _⟩ (μ.levelEdge_atTime hM 1) he

end LanglandsSpectral
