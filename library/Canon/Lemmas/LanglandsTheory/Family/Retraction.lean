import Canon.Lemmas.LanglandsTheory.Family.LiftsAlongParts
import Canon.Lemmas.LanglandsTheory.Family.RetractionTransport

/-!
# Retraction of the points over the parts of an operator onto its start

Let every part of an operator have one position at its level, and let the spaces over the
operations be covariant in the operations and lift backwards along the lowering of parts to the
start, as they do if they depend only on the outputs or lift along all arrows between the parts.
The points over the parts then retract, over the base, onto the points over the start of the
operator: first move back to the lowered parts, then push forward to the parts at the start.

See more: Lurie, *Higher topos theory*, 2.1.2.

## Main results

* `LanglandsTheory.exists_partRetraction`: the retraction.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat
open LanglandsSpectral (constantChain vertexBase partAt lowerPart lowerFunctor lowerHom lowerTrans
  lowerArrows)

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {σ : ComposableArrows O 1}

/-- The constant map of levels at the start lies below the identity. -/
theorem const_zero_le (l : Fin 2) :
    (OrderHom.const (Fin 2) (0 : Fin 2)) l ≤ l :=
  Fin.zero_le l

variable (hleaf : ∀ x : SubOperation π σ, x.leaves.card = 1)

/-- The position of a part at level zero. -/
def startRoot (x : SubOperation π σ) : Fin (π.obj (σ.obj 0)).card :=
  (lowerPart const_zero_le x).leaves.orderEmbOfFin rfl
    ⟨0, (hleaf (lowerPart const_zero_le x)).ge⟩

/-- It goes to the output. -/
theorem positionMap_startRoot (x : SubOperation π σ) :
    positionMap π (σ.map (homOfLE (Fin.zero_le x.last))) (startRoot hleaf x) = some x.root :=
  SubOperation.mem_leaves.1 ((lowerPart const_zero_le x).leaves.orderEmbOfFin_mem rfl _)

include hleaf in
/-- A part has one position at its level. -/
theorem eq_of_mem_leaves {x : SubOperation π σ} {a b : Fin (π.obj (σ.obj x.level)).card}
    (ha : a ∈ x.leaves) (hb : b ∈ x.leaves) : a = b :=
  Finset.card_le_one.1 (hleaf x).le a ha b hb

/-- A position at level zero that goes to the output is the position of the part there. -/
theorem eq_startRoot {x : SubOperation π σ} {a : Fin (π.obj (σ.obj 0)).card}
    (ha : positionMap π (σ.map (homOfLE (Fin.zero_le x.last))) a = some x.root) :
    a = startRoot hleaf x :=
  eq_of_mem_leaves hleaf (x := lowerPart const_zero_le x) (SubOperation.mem_leaves.2 ha)
    (SubOperation.mem_leaves.2 (positionMap_startRoot hleaf x))

/-- Positions at level zero follow the maps of parts. -/
theorem startRoot_eq_of_map {x y : SubOperation π σ} (f : x ⟶ y) :
    startRoot hleaf y = startRoot hleaf x := by
  refine eq_startRoot hleaf ?_
  rw [← SubOperation.map_map (Fin.zero_le y.last) f.last_le, positionMap_comp,
    positionMap_startRoot, Option.bind_some, f.map_root]

/-- The part at the start under a part. -/
def collapsedPart : SubOperation π σ ⥤ SubOperation π σ where
  obj x := ⟨0, 0, 0, le_rfl, le_rfl, startRoot hleaf x⟩
  map {x y} f := ⟨le_rfl, le_rfl, le_rfl, by
    rw [show σ.map (homOfLE (le_refl (0 : Fin 2))) = 𝟙 _ from σ.map_id _, positionMap_id,
      startRoot_eq_of_map hleaf f]⟩
  map_id _ := Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  map_comp _ _ := Subsingleton.elim (α := SubOperation.Hom _ _) _ _

/-- The part of the start under a part. -/
def startFunctor :
    SubOperation π σ ⥤ SubOperation π (constantChain (levelTuple σ 0) 0) where
  obj x := ⟨0, 0, 0, le_rfl, le_rfl, startRoot hleaf x⟩
  map f := ⟨le_rfl, le_rfl, le_rfl, ((collapsedPart hleaf).map f).map_root⟩
  map_id _ := Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  map_comp _ _ := Subsingleton.elim (α := SubOperation.Hom _ _) _ _

/-- Seen in the operator it is the part at the start. -/
theorem startFunctor_toOperation :
    startFunctor hleaf ⋙ SubOperation.toOperation (constantChain (levelTuple σ 0) 0) =
      collapsedPart hleaf ⋙ SubOperation.toOperation σ :=
  rfl

/-- The lowered parts go to the parts at the start. -/
def toCollapsedPart : lowerFunctor (π := π) (σ := σ) const_zero_le ⟶ collapsedPart hleaf where
  app x := ⟨le_rfl, le_rfl, Fin.zero_le _, positionMap_startRoot hleaf x⟩
  naturality _ _ _ := Subsingleton.elim (α := SubOperation.Hom _ _) _ _

/-- The positions of the parts at the start are those of the parts. -/
theorem startFunctor_toFinPtd :
    startFunctor hleaf ⋙ SubOperation.toFinPtd (constantChain (levelTuple σ 0) 0) =
      SubOperation.toFinPtd σ := by
  have hid : ∀ a : Fin (π.obj (σ.obj 0)).card,
      positionMap π (σ.map (homOfLE (le_refl (0 : Fin 2)))) a = some a := fun a =>
    (congrArg (fun g => positionMap π g a) (σ.map_id _)).trans (congrFun (positionMap_id π _) a)
  have hs : ∀ y, ((startFunctor hleaf).obj y).leaves = {startRoot hleaf y} := fun y =>
    Finset.ext fun a => SubOperation.mem_leaves.trans (Iff.trans
      ⟨fun h => Option.some_injective _ ((hid a).symm.trans h),
        fun h => (hid a).trans (congrArg some h)⟩ Finset.mem_singleton.symm)
  have hs₁ : ∀ y, ((startFunctor hleaf).obj y).leaves.card = 1 := fun y =>
    (congrArg Finset.card (hs y)).trans (Finset.card_singleton _)
  refine CategoryTheory.Functor.hext
    (fun x => congrArg FinPtd.of ((hs₁ x).trans (hleaf x).symm)) fun x y f => ?_
  have key : ∀ {a a' b b' : ℕ} (_ : a = 1) (_ : a' = 1) (_ : b = 1) (_ : b' = 1)
      (g : Fin a → Option (Fin b)) (g' : Fin a' → Option (Fin b')),
      (∀ i, (g i).isSome) → (∀ i, (g' i).isSome) → HEq g g' := by
    rintro _ _ _ _ rfl rfl rfl rfl g g' hg hg'
    refine heq_of_eq (funext fun i => ?_)
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (hg i)
    obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.1 (hg' i)
    rw [hj, hj', Subsingleton.elim j j']
  refine key (hs₁ x) (hleaf x) (hs₁ y) (hleaf y)
    (SubOperation.leavesMap ((startFunctor hleaf).map f)) (SubOperation.leavesMap f)
    (fun i => ?_) fun i => ?_
  · have hmem : ∀ {a}, a ∈ ((startFunctor hleaf).obj x).leaves →
        a ∈ ((startFunctor hleaf).obj y).leaves := fun {a} ha =>
      (Finset.ext_iff.1 (hs y) a).2 (Finset.mem_singleton.2 ((Finset.mem_singleton.1
        ((Finset.ext_iff.1 (hs x) a).1 ha)).trans (startRoot_eq_of_map hleaf f).symm))
    exact Option.isSome_iff_exists.2 ⟨_, Option.bind_eq_some_iff.2
      ⟨_, hid _, dif_pos (hmem (Finset.orderEmbOfFin_mem _ rfl i))⟩⟩
  · have e := positionMap_startRoot hleaf y
    rw [← SubOperation.map_map (Fin.zero_le y.level) y.le_last, positionMap_comp,
      Option.bind_eq_some_iff] at e
    obtain ⟨c, hc, hy⟩ := e
    rw [← SubOperation.map_map (Fin.zero_le x.level) f.level_le, positionMap_comp,
      Option.bind_eq_some_iff] at hc
    obtain ⟨d, -, hd⟩ := hc
    rw [SubOperation.leavesMap, eq_of_mem_leaves hleaf (Finset.orderEmbOfFin_mem _ rfl i)
      (SubOperation.mem_leaves_of_map f hd (SubOperation.mem_leaves.2 hy)), hd, Option.bind_some,
      dif_pos (SubOperation.mem_leaves.2 hy)]
    rfl

variable (ω) in
/-- The points over the parts that end at the start. -/
def endingAtStart : (partPoints ω σ).Subcomplex where
  obj _ := {z | ∀ k, (partAt ω σ z k).last = 0}
  map φ z hz k := (LanglandsSpectral.partAt_map ω σ φ z k).symm ▸ hz _

include hleaf in
/-- A part that ends at the start is the part there. -/
theorem startPart_eq {x : SubOperation π σ} (hx : x.last = 0) :
    (collapsedPart hleaf).obj x = x ∧ lowerPart const_zero_le x = x := by
  obtain ⟨a, l, b, ha, hl, r⟩ := x
  obtain rfl : b = 0 := hx
  obtain rfl : l = 0 := le_antisymm hl (Fin.zero_le _)
  obtain rfl : a = 0 := le_antisymm ha (Fin.zero_le _)
  have h : r = startRoot hleaf ⟨0, 0, 0, ha, hl, r⟩ := eq_startRoot hleaf (by
    rw [show σ.map (homOfLE (Fin.zero_le (0 : Fin 2))) = 𝟙 _ from σ.map_id _, positionMap_id])
  exact ⟨congrArg (fun r => (⟨0, 0, 0, le_rfl, le_rfl, r⟩ : SubOperation π σ)) h.symm, rfl⟩

/-- A natural map of parts is constant where its two ends are the part. -/
theorem nerveHomotopy_app_eq_of_obj {F G : SubOperation π σ ⥤ SubOperation π σ} (α : F ⟶ G)
    {d : SimplexCategoryᵒᵖ} (z : (nerve (SubOperation π σ)).obj d) (t : (Δ[1] : SSet.{w}).obj d)
    (hz : ∀ i, F.obj (z.obj i) = z.obj i ∧ G.obj (z.obj i) = z.obj i) :
    (nerveHomotopy α).app d (z, t) = z :=
  LanglandsSpectral.chain_ext fun i => by
    change (transformationFunctor α).obj (SSet.stdSimplex.asOrderHom t i, z.obj i) = _
    rcases Fin.exists_fin_two.1 ⟨SSet.stdSimplex.asOrderHom t i, rfl⟩ with h | h <;> rw [h]
    exacts [(hz i).1, (hz i).2]

include hleaf in
/-- **The retraction of the parts onto the start.** -/
theorem exists_partRetraction (hW : leftFibrations (lift ω β))
    (hlow : LiftsBackwardsAlong ω β fun a =>
      ∃ x : SubOperation π σ, a = (lowerArrows const_zero_le).obj x) :
    ∃ ret : partPoints ω σ ⟶ partPoints ω (constantChain (levelTuple σ 0) 0),
      ret ≫ vertexBase ω β (levelTuple σ 0) = partPoints.base ω β σ ∧
        levelPoints ω σ 0 ≫ ret = 𝟙 _ ∧
        ret ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap (startFunctor hleaf) := by
  let C := partPoints ω σ
  let q : C ⟶ nerve (SubOperation π σ) := pullback.fst _ ω
  let A : C.Subcomplex := endingAtStart ω
  let lo : lowerFunctor (π := π) (σ := σ) const_zero_le ⟶ 𝟭 _ := lowerTrans const_zero_le
  have hconst : ∀ {F G : SubOperation π σ ⥤ SubOperation π σ} (α : F ⟶ G),
      (∀ x : SubOperation π σ, x.last = 0 → F.obj x = x ∧ G.obj x = x) →
      A.ι ▷ Δ[1] ≫ q ▷ Δ[1] ≫ nerveHomotopy α = fst _ _ ≫ A.ι ≫ q := by
    intro F G α hα
    ext d ⟨⟨z, hz⟩, t⟩
    exact nerveHomotopy_app_eq_of_obj α (q.app d z) t fun i => hα _ (hz i)
  -- backwards to the lowered parts
  have hcyl : nerveArrowCylinder (q ≫ nerveMap (lowerArrows const_zero_le)) =
      q ▷ Δ[1] ≫ nerveHomotopy lo ≫ nerveMap (SubOperation.toOperation σ) := by
    rw [← LanglandsSpectral.nerveArrowCylinder_lowerArrows]
    change (q ≫ nerveMap (lowerArrows const_zero_le)) ▷ Δ[1] ≫ _ = _
    rw [comp_whiskerRight_assoc]
  have hA₁ : A.ι ▷ Δ[1] ≫ q ▷ Δ[1] ≫ nerveHomotopy lo = fst _ _ ≫ A.ι ≫ q :=
    hconst lo fun x hx => ⟨(startPart_eq hleaf hx).2, rfl⟩
  obtain ⟨l, hl₁, hlA, hlω, hlβ⟩ := hlow (q ≫ nerveMap (lowerArrows const_zero_le))
    (fun c => ⟨(q.app _ c).obj 0, rfl⟩) A (pullback.snd _ ω)
    (pullback.condition.symm.trans (Category.assoc q (nerveMap (lowerArrows const_zero_le))
      (nerveMap Arrow.rightFunc)).symm)
    (by rw [hcyl, reassoc_of% hA₁, pullback.condition])
  -- forwards to the parts at the start
  have hA₂ : A.ι ▷ Δ[1] ≫ q ▷ Δ[1] ≫ nerveHomotopy (toCollapsedPart hleaf) = fst _ _ ≫ A.ι ≫ q :=
    hconst _ fun x hx => ⟨(startPart_eq hleaf hx).2, (startPart_eq hleaf hx).1⟩
  obtain ⟨L, hL, hLA, hL₀⟩ := hW.exists_homotopy_lift A.ι
    (lift (q ▷ Δ[1] ≫ nerveHomotopy (toCollapsedPart hleaf) ≫
      nerveMap (SubOperation.toOperation σ)) (fst C Δ[1] ≫ pullback.snd _ _ ≫ β))
    (fst (A : SSet.{w}) Δ[1] ≫ A.ι ≫ pullback.snd _ _) (ι₀ ≫ l) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, lift_fst]
        rw [reassoc_of% hA₂, pullback.condition]
      · simp only [Category.assoc, lift_snd, whiskerRight_fst_assoc]) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, lift_fst]
        rw [hlω, hcyl, ι₀_comp_assoc, ι₀_nerveHomotopy_assoc, ι₀_comp_assoc,
          ι₀_nerveHomotopy_assoc]
      · simp only [Category.assoc, lift_snd, ι₀_fst_assoc, hlβ]) (by
      rw [ι₀_fst_assoc, ← ι₀_comp_assoc, hlA, ι₀_fst_assoc])
  let ret : C ⟶ partPoints ω (constantChain (levelTuple σ 0) 0) :=
    pullback.lift (q ≫ nerveMap (startFunctor hleaf)) (ι₁ ≫ L) (by
      have e : (ι₁ : C ⟶ C ⊗ Δ[1]) ≫ L ≫ ω =
          q ≫ nerveMap (collapsedPart hleaf) ≫ nerveMap (SubOperation.toOperation σ) := by
        rw [show L ≫ ω = q ▷ Δ[1] ≫ nerveHomotopy (toCollapsedPart hleaf) ≫
            nerveMap (SubOperation.toOperation σ) from by
          simpa only [Category.assoc, lift_fst] using hL =≫ fst _ _,
          ι₁_comp_assoc, ι₁_nerveHomotopy_assoc]
      rw [Category.assoc, Category.assoc, e]
      rfl)
  refine ⟨ret, ?_, ?_, pullback.lift_fst _ _ _⟩
  · refine (comp_lift _ _ _).trans (congrArg₂ lift ?_ ?_)
    · have e : L ≫ β = fst C Δ[1] ≫ pullback.snd _ _ ≫ β := by
        simpa only [Category.assoc, lift_snd] using hL =≫ snd _ _
      rw [pullback.lift_snd_assoc, Category.assoc, e, ι₁_fst_assoc]
    · refine (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
      exact congrArg (q ≫ ·) (congrArg nerveMap (startFunctor_toFinPtd hleaf))
  · let i : partPoints ω (constantChain (levelTuple σ 0) 0) ⟶ (A : SSet.{w}) :=
      Subcomplex.lift (levelPoints ω σ 0) (by
        rintro d _ ⟨z, rfl⟩ k
        exact congrArg SubOperation.last
          (LanglandsSpectral.partAt_restrict ω σ (OrderHom.const (Fin 1) (0 : Fin 2)) z k))
    have hi : i ≫ A.ι = levelPoints ω σ 0 := Subcomplex.lift_ι _ _
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← Category.assoc]
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z =>
        LanglandsSpectral.chain_ext fun k => ?_
      change (startFunctor hleaf).obj (partAt ω σ ((levelPoints ω σ 0).app d z) k) =
        partAt ω (constantChain (levelTuple σ 0) 0) z k
      refine (congrArg (startFunctor hleaf).obj
        (LanglandsSpectral.partAt_restrict ω σ (OrderHom.const (Fin 1) (0 : Fin 2)) z k)).trans ?_
      refine LanglandsSpectral.part_ext (Subtype.ext (Prod.ext
        (Subsingleton.elim (α := Fin 1) _ _) (Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
          (Subsingleton.elim (α := Fin 1) _ _)))) (heq_of_eq ?_)
      exact (eq_startRoot hleaf ((congrArg (fun g => positionMap π g _) (σ.map_id _)).trans
        (congrFun (positionMap_id π _) _))).symm
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp, ← hi, Category.assoc,
        ← ι₁_comp_assoc, hLA, ι₁_fst_assoc, ← Category.assoc i, hi]
      exact LanglandsSpectral.restrict_snd ω _

end LanglandsTheory

end
