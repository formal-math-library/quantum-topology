import Canon.Lemmas.InfinityCat.KanExtension.InitialSection
import Canon.Lemmas.InfinityCat.RightComplete.AdjacentChains
import Canon.Lemmas.InfinityCat.RightComplete.TopEvaluation

/-!
# Forgetting the last term of a tower of covers

Suppose every tower on the integers extends to a tower of covers with a last term, and every tower
of covers with a last term is a left Kan extension from the integers.  Then forgetting the last
term is a trivial fibration from the towers with a last term to the towers on the integers.

## Main definitions and results

* `InfinityCat.RightCompleteness.levelIncl`, `InfinityCat.RightCompleteness.IsLevelTower`.
* `InfinityCat.RightCompleteness.topCone`: the cone of the integers over the top.
* `InfinityCat.RightCompleteness.exists_filling`: families that start at a left Kan extension
  fill over a given family of diagrams.
* `InfinityCat.RightCompleteness.exists_restriction`: the trivial fibration.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SSet Simplicial
  Opposite

noncomputable section

namespace InfinityCat.RightCompleteness

variable {C : SSet.{w}}

/-- The integers among the integers with a top. -/
def levelIncl : Level.{w} ⥤ Index.{w} :=
  (show Monotone fun k : Level.{w} => idx.{w} k.down from fun _ _ h =>
    ULift.up_le.2 (WithTop.coe_le_coe.2 h)).functor

/-- The maps on the integers all whose edges are covers. -/
def IsLevelTower (Cover : ℤ → C _⦋1⦌ → Prop) (G : nerve Level.{w} ⟶ C) : Prop :=
  ∀ (k l : ℤ) (h : k ≤ l), Cover k (G.app _ (ComposableArrows.mk₁
    (homOfLE (show (⟨k⟩ : Level.{w}) ≤ ⟨l⟩ from ULift.up_le.2 h))))

/-- The indices other than the top. -/
abbrev isLevel : Index.{w} → Prop := fun a => a ≠ top

/-- The cone of the integers over the top. -/
def topCone : Join (KanExtension.Below.{w, w} isLevel top.{w}) (Fin 1) ⥤ Index.{w} :=
  KanExtension.cone.{w, w} isLevel (ComposableArrows.mk₀ top)

/-- The integer of an index other than the top. -/
def levelOfNeTop (a : Index.{w}) (h : a ≠ top) : Level.{w} :=
  ⟨a.down.untop fun e => h (ULift.ext _ _ e)⟩

/-- The index of the integer of an index. -/
theorem idx_levelOfNeTop (a : Index.{w}) (h : a ≠ top) : idx (levelOfNeTop a h).down = a :=
  ULift.ext _ _ (WithTop.coe_untop _ _)

/-- The chains avoiding the top are chains of integers. -/
def toLevels : (KanExtension.chainsIn.{w, w} (fun b : Index.{w}ᵒᵖ => isLevel b.unop) : SSet.{w}) ⟶
    nerve Level.{w} where
  app d := ↾fun x => (show Monotone fun i => levelOfNeTop
    ((x.1 : ComposableArrows Index.{w} d.unop.len).obj i) (x.2 i) from fun i j h => by
      refine ULift.up_le.2 (WithTop.coe_le_coe.1 ?_)
      rw [WithTop.coe_untop, WithTop.coe_untop]
      exact ULift.down_le.2 (leOfHom ((x.1 : ComposableArrows Index.{w} d.unop.len).map
        (homOfLE h)))).functor
  naturality _ _ _ := rfl

/-- The chains of integers avoid the top, and these are all the chains that do. -/
theorem toLevels_levelIncl :
    toLevels.{w} ≫ nerveMap levelIncl = (KanExtension.chainsIn.{w, w}
      (fun b : Index.{w}ᵒᵖ => isLevel b.unop)).ι := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  exact CategoryTheory.Functor.ext (fun i => idx_levelOfNeTop _ (x.2 i))
    fun _ _ _ => Subsingleton.elim _ _

/-- A chain of integers as a chain avoiding the top. -/
def ofLevels : nerve Level.{w} ⟶
    (KanExtension.chainsIn.{w, w} (fun b : Index.{w}ᵒᵖ => isLevel b.unop) : SSet.{w}) :=
  Subcomplex.lift (nerveMap levelIncl) (by
    rintro d _ ⟨y, rfl⟩ i h
    exact WithTop.coe_ne_top (congrArg ULift.down h))

/-- Chains of integers are unchanged. -/
theorem ofLevels_toLevels : ofLevels.{w} ≫ toLevels = 𝟙 _ := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine CategoryTheory.Functor.ext (fun i => ?_) fun _ _ _ => Subsingleton.elim _ _
  exact ULift.ext _ _ (WithTop.untop_coe _)

/-- **A family that starts at a left Kan extension fills** over a given family of diagrams. -/
theorem exists_filling [Quasicategory C] {k : ℕ}
    (P : nerve Index.{w} ⊗ (∂Δ[k + 1] : SSet.{w}) ⟶ C) (B : nerve Level.{w} ⊗ Δ[k + 1] ⟶ C)
    (hcompat : nerveMap levelIncl ▷ _ ≫ P = _ ◁ ∂Δ[k + 1].ι ≫ B)
    (hcolim : NerveCone.IsColimitOver (Limits.terminal.from C) (nerveMap topCone ≫
      lift (𝟙 (nerve Index.{w})) (SSet.const (boundaryVertex k 0)) ≫ P)) :
    ∃ G : nerve Index.{w} ⊗ Δ[k + 1] ⟶ C, nerve Index.{w} ◁ ∂Δ[k + 1].ι ≫ G = P ∧
      nerveMap levelIncl ▷ Δ[k + 1] ≫ G = B := by
  have : InnerFibration (Limits.terminal.from C) := inferInstance
  obtain ⟨G, hG₁, hG₂, -⟩ := KanExtension.exists_extension_of_isColimitOver.{w, w} isLevel
    (q := Limits.terminal.from C) (Limits.terminal.from _) P (toLevels ▷ Δ[k + 1] ≫ B)
    (Limits.terminal.hom_ext _ _) (Limits.terminal.hom_ext _ _)
    (by rw [← toLevels_levelIncl, comp_whiskerRight, Category.assoc, hcompat,
      whisker_exchange_assoc])
    fun b hb => by
      obtain rfl : b = top := not_not.1 hb
      exact hcolim
  refine ⟨G, hG₁, ?_⟩
  have e : ofLevels ≫ (KanExtension.chainsIn.{w, w} fun b : Index.{w}ᵒᵖ => isLevel b.unop).ι =
      nerveMap levelIncl := Subcomplex.lift_ι _ _
  rw [← e, comp_whiskerRight, Category.assoc, hG₂, ← comp_whiskerRight_assoc, ofLevels_toLevels,
    id_whiskerRight, Category.id_comp]

/-- The map of a vertex after restriction. -/
theorem homOfVertex_pre {J K : SSet.{w}} (i : J ⟶ K) (y : ((ihom K).obj C) _⦋0⦌) :
    homOfVertex (((pre i).app C).app (op ⦋0⦌) y) = i ≫ homOfVertex y := by
  have h : yonedaEquiv.symm (((pre i).app C).app (op ⦋0⦌) y) =
      yonedaEquiv.symm y ≫ (pre i).app C :=
    yonedaEquiv.injective (by
      rw [Equiv.apply_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply])
  rw [homOfVertex, homOfVertex, h, uncurry_pre_app]
  simp only [← Category.assoc]
  congr 1

variable {Cover : ℤ → C _⦋1⦌ → Prop}

/-- The towers with a last term restrict to towers on the integers. -/
theorem isLevelTower_restrict {G : nerve Index.{w} ⟶ C} (h : IsCoverTower Cover G) :
    IsLevelTower Cover (nerveMap levelIncl ≫ G) := fun k l hkl => by
  refine Eq.mpr (congrArg (Cover k) ?_) (h.1 k l hkl)
  exact congrArg (G.app _) (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))

/-- **Forgetting the last term is a trivial fibration**, if towers extend and towers with a last
term are left Kan extensions. -/
theorem exists_restriction [Quasicategory C]
    (hlim : ∀ G : nerve Index.{w} ⟶ C, IsCoverTower Cover G →
      NerveCone.IsColimitOver (Limits.terminal.from C) (nerveMap topCone ≫ G))
    (hex : ∀ G₀ : nerve Level.{w} ⟶ C, IsLevelTower Cover G₀ →
      ∃ G : nerve Index.{w} ⟶ C, nerveMap levelIncl ≫ G = G₀ ∧ IsCoverTower Cover G) :
    ∃ R : (fullSubcomplex ((ihom (nerve Index.{w})).obj C)
          {G | IsCoverTower Cover (homOfVertex G)} : SSet.{w}) ⟶
        (fullSubcomplex ((ihom (nerve Level.{w})).obj C)
          {G | IsLevelTower Cover (homOfVertex G)} : SSet.{w}),
      R ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (pre (nerveMap levelIncl)).app C ∧
        ∀ n, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{w}).Subcomplex).ι R := by
  let T := fullSubcomplex ((ihom (nerve Index.{w})).obj C) {G | IsCoverTower Cover (homOfVertex G)}
  let T₀ := fullSubcomplex ((ihom (nerve Level.{w})).obj C)
    {G | IsLevelTower Cover (homOfVertex G)}
  have hR : Subcomplex.range (T.ι ≫ (pre (nerveMap levelIncl)).app C) ≤ T₀ :=
    range_le_fullSubcomplex _ fun y => by
      change IsLevelTower Cover (homOfVertex (((pre (nerveMap levelIncl)).app C).app _ y.1))
      rw [homOfVertex_pre]
      exact isLevelTower_restrict ((vertex_mem_fullSubcomplex_iff _).1 y.2)
  refine ⟨Subcomplex.lift _ hR, Subcomplex.lift_ι _ _, fun n => ⟨fun {t b} sq => ?_⟩⟩
  have hw : t ≫ T.ι ≫ (pre (nerveMap levelIncl)).app C = ∂Δ[n].ι ≫ b ≫ T₀.ι := by
    rw [← Category.assoc ∂Δ[n].ι, ← sq.w, Category.assoc, Subcomplex.lift_ι]
  have hcompat : nerveMap levelIncl ▷ _ ≫ MonoidalClosed.uncurry (t ≫ T.ι) =
      _ ◁ ∂Δ[n].ι ≫ MonoidalClosed.uncurry (b ≫ T₀.ι) := by
    rw [← uncurry_pre_app, Category.assoc, hw, MonoidalClosed.uncurry_natural_left]
  obtain ⟨G, hG₁, hG₂, hG⟩ : ∃ G : nerve Index.{w} ⊗ Δ[n] ⟶ C,
      nerve Index.{w} ◁ ∂Δ[n].ι ≫ G = MonoidalClosed.uncurry (t ≫ T.ι) ∧
      nerveMap levelIncl ▷ Δ[n] ≫ G = MonoidalClosed.uncurry (b ≫ T₀.ι) ∧
      ∀ a, IsCoverTower Cover (lift (𝟙 _) (SSet.const a) ≫ G) := by
    rcases n with _ | k
    · let a₀ : (Δ[0] : SSet.{w}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
      obtain ⟨G₀, hG₀, hcov⟩ := hex (lift (𝟙 _) (SSet.const a₀) ≫
        MonoidalClosed.uncurry (b ≫ T₀.ι)) (by
          rw [← homOfVertex_app]
          exact (vertex_mem_fullSubcomplex_iff _).1 (b.app _ a₀).2)
      refine ⟨fst _ _ ≫ G₀, ?_, ?_, fun a => by
        rwa [lift_fst_assoc, Category.id_comp]⟩
      · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_
        exact (y.2.2 fun j => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩).elim
      · rw [whiskerRight_fst_assoc, hG₀, ← Category.assoc]
        conv_rhs => rw [← Category.id_comp (MonoidalClosed.uncurry _)]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    obtain ⟨G, hG₁, hG₂⟩ := exists_filling (MonoidalClosed.uncurry (t ≫ T.ι))
      (MonoidalClosed.uncurry (b ≫ T₀.ι)) hcompat (hlim _ (by
        rw [← homOfVertex_app]
        exact (vertex_mem_fullSubcomplex_iff _).1 (t.app _ _).2))
    refine ⟨G, hG₁, hG₂, fun a => ?_⟩
    have ha : a ∈ (∂Δ[k + 1] : (Δ[k + 1] : SSet.{w}).Subcomplex).obj (op ⦋0⦌) := fun h => by
      obtain ⟨j, hj⟩ := h 0
      obtain ⟨j', hj'⟩ := h (Fin.last (k + 1))
      rw [Subsingleton.elim (α := Fin 1) j' j, hj] at hj'
      exact Nat.succ_ne_zero k (congrArg Fin.val hj').symm
    let a' : (∂Δ[k + 1] : SSet.{w}) _⦋0⦌ := ⟨a, ha⟩
    rw [show lift (𝟙 (nerve Index.{w})) (SSet.const a) = lift (𝟙 _) (SSet.const a') ≫
        nerve Index.{w} ◁ ∂Δ[k + 1].ι by rw [lift_whiskerLeft, const_comp]; rfl,
      Category.assoc, hG₁, ← homOfVertex_app]
    exact (vertex_mem_fullSubcomplex_iff _).1 (t.app _ a').2
  have hl : Subcomplex.range (MonoidalClosed.curry G) ≤ T := range_le_fullSubcomplex _ fun a => by
    change IsCoverTower Cover _
    rw [homOfVertex_app, MonoidalClosed.uncurry_curry]
    exact hG a
  refine ⟨⟨⟨Subcomplex.lift _ hl, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono T.ι]
    apply MonoidalClosed.uncurry_injective
    rw [Category.assoc, Subcomplex.lift_ι, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, hG₁]
  · rw [← cancel_mono T₀.ι]
    apply MonoidalClosed.uncurry_injective
    rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, uncurry_pre_app,
      MonoidalClosed.uncurry_curry, hG₂]

end InfinityCat.RightCompleteness
