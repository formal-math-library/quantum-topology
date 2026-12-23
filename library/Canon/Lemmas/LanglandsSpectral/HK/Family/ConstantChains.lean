import Canon.InfinityCat.CorrespondenceFibre
import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.InfinityCat.MarkedDescent.Sections
import Canon.Lemmas.LanglandsSpectral.HK.Family.PartPointsFaces

/-!
# Sections over the parts of a constant chain

The parts of a constant chain at a tuple are those of the tuple together with a triple of levels.
Changing the triples gives maps between the points over them, so that a simplex in the fibre of a
family on correspondences over the tuple has values at every chain of triples, and simplices of
coCartesian sections over the tuple give simplices of the fibre.

## Main definitions

* `LanglandsSpectral.partsMap`, `LanglandsSpectral.insertParts`: the maps of points.
* `LanglandsSpectral.vertexSections`: the coCartesian sections over the tuple.
* `LanglandsSpectral.toFamily`: sections over the tuple as simplices of the family.
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace LanglandsSpectral

open InfinityCat

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (p : E ⟶ B ⊗ NFin.{w})
  (σ₀ : ComposableArrows O 0) {n m j : ℕ}

/-- The constant chain at a tuple, as the restriction of the chain with that vertex. -/
abbrev constantChain (n : ℕ) : ComposableArrows O n :=
  σ₀.whiskerLeft (OrderHom.const (Fin (n + 1)) (0 : Fin 1)).monotone.functor

/-- The levels of a part: first, intermediate and last, ordered as parts are. -/
abbrev LevelTriple (n : ℕ) : Type :=
  {t : Fin (n + 1) × Fin (n + 1) × (Fin (n + 1))ᵒᵈ //
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ OrderDual.ofDual t.2.2}

/-- The triple of levels of a part. -/
def tripleOf {σ : ComposableArrows O n} (x : SubOperation π σ) : LevelTriple n :=
  ⟨(x.first, x.level, OrderDual.toDual x.last), x.first_le, x.le_last⟩

/-- Maps of parts increase triples. -/
theorem tripleOf_le {σ : ComposableArrows O n} {x y : SubOperation π σ} (f : x ⟶ y) :
    tripleOf x ≤ tripleOf y :=
  ⟨f.first_le, f.level_le, f.last_le⟩

variable {σ₀} in
/-- The part of a constant chain with given triple and output. -/
def partOfTriple (r : Fin (π.obj (σ₀.obj 0)).card) (t : LevelTriple n) :
    SubOperation π (constantChain σ₀ n) :=
  ⟨t.1.1, t.1.2.1, OrderDual.ofDual t.1.2.2, t.2.1, t.2.2, r⟩

/-- A monotone change of triples, on the parts of constant chains. -/
def partsMapFunctor (g : LevelTriple m →o LevelTriple n) :
    SubOperation π (constantChain σ₀ m) ⥤ SubOperation π (constantChain σ₀ n) where
  obj x := partOfTriple x.root (g (tripleOf x))
  map f := ⟨(g.monotone (tripleOf_le f)).1, (g.monotone (tripleOf_le f)).2.1,
    (g.monotone (tripleOf_le f)).2.2, f.map_root⟩
  map_id _ := Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  map_comp _ _ := Subsingleton.elim (α := SubOperation.Hom _ _) _ _

/-- The parts of the tuple placed along a chain of triples. -/
def insertPartsFunctor (g : Fin (m + 1) →o LevelTriple n) :
    SubOperation π (constantChain σ₀ 0) × Fin (m + 1) ⥤
      SubOperation π (constantChain σ₀ n) where
  obj x := partOfTriple x.1.root (g x.2)
  map f :=
    ⟨(g.monotone f.2.le).1, (g.monotone f.2.le).2.1, (g.monotone f.2.le).2.2, f.1.map_root⟩
  map_id _ := Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  map_comp _ _ := Subsingleton.elim (α := SubOperation.Hom _ _) _ _

/-- A change of triples keeps the operations. -/
theorem partsMapFunctor_toOperation (g : LevelTriple m →o LevelTriple n) :
    partsMapFunctor (π := π) σ₀ g ⋙ SubOperation.toOperation _ =
      SubOperation.toOperation _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (Operation.Hom.ext rfl rfl)

/-- Parts placed along triples keep the operations. -/
theorem insertPartsFunctor_toOperation (g : Fin (m + 1) →o LevelTriple n) :
    insertPartsFunctor (π := π) σ₀ g ⋙ SubOperation.toOperation _ =
      CategoryTheory.Prod.fst _ _ ⋙ SubOperation.toOperation _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (Operation.Hom.ext rfl rfl)

/-- **The change of triples** on the points over the parts of constant chains. -/
def partsMap (g : LevelTriple m →o LevelTriple n) :
    partPoints ω (constantChain σ₀ m) ⟶ partPoints ω (constantChain σ₀ n) :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap (partsMapFunctor σ₀ g)) (pullback.snd _ _) (by
    rw [Category.assoc]
    refine Eq.trans ?_ pullback.condition
    exact congrArg (_ ≫ ·) (congrArg nerveMap (partsMapFunctor_toOperation σ₀ g)))

/-- The chains of pairs of a part and a vertex, placed along triples. -/
def insertPartsNerve (g : Fin (m + 1) →o LevelTriple n) :
    nerve (SubOperation π (constantChain σ₀ 0)) ⊗ Δ[m] ⟶
      nerve (SubOperation π (constantChain σ₀ n)) where
  app _ := ↾fun x =>
    Functor.prod' x.1 (stdSimplex.asOrderHom x.2).monotone.functor ⋙ insertPartsFunctor σ₀ g
  naturality _ _ _ := rfl

/-- **The points over the tuple placed along a chain of triples.** -/
def insertParts (g : Fin (m + 1) →o LevelTriple n) :
    partPoints ω (constantChain σ₀ 0) ⊗ Δ[m] ⟶ partPoints ω (constantChain σ₀ n) :=
  pullback.lift (pullback.fst _ _ ▷ Δ[m] ≫ insertPartsNerve σ₀ g)
    (fst _ _ ≫ pullback.snd _ _) (by
      rw [Category.assoc, Category.assoc]
      have e : insertPartsNerve (π := π) σ₀ g ≫ nerveMap (SubOperation.toOperation _) =
          fst _ _ ≫ nerveMap (SubOperation.toOperation _) := by
        ext d x
        exact congrArg
          (fun F => Functor.prod' x.1 (stdSimplex.asOrderHom x.2).monotone.functor ⋙ F)
          (insertPartsFunctor_toOperation σ₀ g)
      rw [e, whiskerRight_fst_assoc]
      exact congrArg (fst _ _ ≫ ·) pullback.condition)

/-- The points over the tuple under the points over the parts of a constant chain. -/
abbrev collapse (n : ℕ) :
    partPoints ω (constantChain σ₀ n) ⟶ partPoints ω (constantChain σ₀ 0) :=
  partPoints.restrict ω (constantChain σ₀ 0) (OrderHom.const (Fin (n + 1)) (0 : Fin 1))

/-- The points over the tuple and the level, under the points over the parts. -/
abbrev toLevel (n : ℕ) :
    partPoints ω (constantChain σ₀ n) ⟶ partPoints ω (constantChain σ₀ 0) ⊗ Δ[n] :=
  lift (collapse ω σ₀ n) (pullback.fst _ _ ≫ SubOperation.levelMap _)

variable {σ₀} in
/-- Parts of a constant chain with the same triple and output are equal. -/
theorem part_ext {x y : SubOperation π (constantChain σ₀ n)}
    (ht : tripleOf x = tripleOf y) (hr : HEq x.root y.root) : x = y := by
  obtain ⟨f, l, la, _, _, r⟩ := x
  obtain ⟨f', l', la', _, _, r'⟩ := y
  simp only [tripleOf, Subtype.mk.injEq, Prod.mk.injEq, OrderDual.toDual_inj] at ht
  obtain ⟨rfl, rfl, rfl⟩ := ht
  obtain rfl := eq_of_heq hr
  rfl

variable {ω σ₀} in
/-- Maps to the points over parts agree when their parts and their points do. -/
theorem hom_ext_of_partAt {σ : ComposableArrows O n} {K : SSet.{w}} {f g : K ⟶ partPoints ω σ}
    (h : ∀ d (x : K.obj d) k, partAt ω σ (f.app d x) k = partAt ω σ (g.app d x) k)
    (h' : f ≫ pullback.snd _ _ = g ≫ pullback.snd _ _) : f = g := by
  refine pullback.hom_ext ?_ h'
  ext d x
  exact CategoryTheory.Functor.ext (h d x) fun _ _ _ =>
    Subsingleton.elim (α := SubOperation.Hom _ _) _ _

/-- The part of a changed point. -/
theorem partAt_partsMap (g : LevelTriple m →o LevelTriple n) {d : SimplexCategoryᵒᵖ}
    (x : (partPoints ω (constantChain σ₀ m)).obj d) (k : Fin (d.unop.len + 1)) :
    partAt ω _ ((partsMap ω σ₀ g).app d x) k =
      partOfTriple (partAt ω _ x k).root (g (tripleOf (partAt ω _ x k))) :=
  congrArg (fun F => F.obj k) (ConcreteCategory.congr_hom (NatTrans.congr_app
    (show partsMap ω σ₀ g ≫ pullback.fst (nerveMap (SubOperation.toOperation _)) ω = _
      from pullback.lift_fst _ _ _) d) x)

/-- The part of a placed point. -/
theorem partAt_insertParts (g : Fin (m + 1) →o LevelTriple n) {d : SimplexCategoryᵒᵖ}
    (x : (partPoints ω (constantChain σ₀ 0) ⊗ Δ[m]).obj d) (k : Fin (d.unop.len + 1)) :
    partAt ω _ ((insertParts ω σ₀ g).app d x) k =
      partOfTriple (partAt ω _ x.1 k).root (g (stdSimplex.asOrderHom x.2 k)) :=
  congrArg (fun F => F.obj k) (ConcreteCategory.congr_hom (NatTrans.congr_app
    (show insertParts ω σ₀ g ≫ pullback.fst (nerveMap (SubOperation.toOperation _)) ω = _
      from pullback.lift_fst _ _ _) d) x)

/-- A changed point has the same point. -/
theorem partsMap_snd (g : LevelTriple m →o LevelTriple n) :
    partsMap ω σ₀ g ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- A placed point has the same point. -/
theorem insertParts_snd (g : Fin (m + 1) →o LevelTriple n) :
    insertParts ω σ₀ g ≫ pullback.snd _ _ = fst _ _ ≫ pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- A restricted point has the same point. -/
theorem restrict_snd {σ : ComposableArrows O n} (τ : Fin (m + 1) →o Fin (n + 1)) :
    partPoints.restrict ω σ τ ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- The image of triples under a map of levels. -/
def tripleMap (θ : Fin (m + 1) →o Fin (n + 1)) : LevelTriple m →o LevelTriple n where
  toFun t := ⟨(θ t.1.1, θ t.1.2.1, OrderDual.toDual (θ (OrderDual.ofDual t.1.2.2))),
    θ.monotone t.2.1, θ.monotone t.2.2⟩
  monotone' _ _ h := ⟨θ.monotone h.1, θ.monotone h.2.1, θ.monotone h.2.2⟩

/-- Restrictions of constant chains are changes of triples. -/
theorem restrict_eq_partsMap (θ : Fin (m + 1) →o Fin (n + 1)) :
    partPoints.restrict ω (constantChain σ₀ n) θ = partsMap ω σ₀ (tripleMap θ) := by
  refine hom_ext_of_partAt (fun d x k => ?_)
    ((restrict_snd ω θ).trans (partsMap_snd ω σ₀ _).symm)
  exact (partAt_restrict ω (constantChain σ₀ n) θ x k).trans
    (partAt_partsMap ω σ₀ (tripleMap θ) (m := m) x k).symm

/-- Changes of triples compose. -/
theorem partsMap_comp (g : LevelTriple j →o LevelTriple m)
    (h : LevelTriple m →o LevelTriple n) :
    partsMap ω σ₀ g ≫ partsMap ω σ₀ h = partsMap ω σ₀ (h.comp g) := by
  refine hom_ext_of_partAt (fun d x k => ?_) ?_
  · rw [NatTrans.comp_app_apply, partAt_partsMap, partAt_partsMap, partAt_partsMap]
    rfl
  · rw [Category.assoc, partsMap_snd, partsMap_snd, partsMap_snd]

/-- A change of triples after placing along triples. -/
theorem insertParts_partsMap (g : Fin (j + 1) →o LevelTriple m)
    (h : LevelTriple m →o LevelTriple n) :
    insertParts ω σ₀ g ≫ partsMap ω σ₀ h = insertParts ω σ₀ (h.comp g) := by
  refine hom_ext_of_partAt (fun d x k => ?_) ?_
  · rw [NatTrans.comp_app_apply, partAt_partsMap, partAt_insertParts, partAt_insertParts]
    rfl
  · rw [Category.assoc, partsMap_snd, insertParts_snd, insertParts_snd]

/-- Placing along a restricted chain of triples. -/
theorem whiskerLeft_insertParts (g : Fin (m + 1) →o LevelTriple n) (φ : ⦋j⦌ ⟶ ⦋m⦌) :
    partPoints ω (constantChain σ₀ 0) ◁ stdSimplex.map φ ≫ insertParts ω σ₀ g =
      insertParts ω σ₀ (g.comp φ.toOrderHom) := by
  refine hom_ext_of_partAt (fun d x k => ?_) ?_
  · rw [NatTrans.comp_app_apply, partAt_insertParts, partAt_insertParts]
    rfl
  · rw [Category.assoc, insertParts_snd, insertParts_snd, whiskerLeft_fst_assoc]

/-- Placing after taking point and level is a change of triples. -/
theorem toLevel_insertParts (g : Fin (m + 1) →o LevelTriple n) :
    toLevel ω σ₀ m ≫ insertParts ω σ₀ g =
      partsMap ω σ₀ (g.comp ⟨fun t => t.1.2.1, fun _ _ h => h.2.1⟩) := by
  refine hom_ext_of_partAt (fun d x k => ?_) ?_
  · rw [NatTrans.comp_app_apply, partAt_insertParts, partAt_partsMap]
    refine congrArg₂ partOfTriple (eq_of_heq ?_) rfl
    exact (congr_arg_heq SubOperation.root
      (partAt_restrict ω (constantChain σ₀ 0) (OrderHom.const _ 0) x k)).trans HEq.rfl
  · rw [Category.assoc, insertParts_snd, partsMap_snd, lift_fst_assoc]
    exact restrict_snd ω _

/-- The points over the tuple, over the base and the pointed sets. -/
abbrev vertexBase : partPoints ω (constantChain σ₀ 0) ⟶ B ⊗ NFin.{w} :=
  partPoints.base ω β (constantChain σ₀ 0)

/-- Collapsing keeps the base. -/
theorem collapse_base (n : ℕ) :
    collapse ω σ₀ n ≫ vertexBase ω β σ₀ = partPoints.base ω β (constantChain σ₀ n) :=
  partPoints.restrict_base ω β (constantChain σ₀ 0) _

/-- A change of triples keeps the base. -/
theorem partsMap_base (g : LevelTriple m →o LevelTriple n) :
    partsMap ω σ₀ g ≫ partPoints.base ω β (constantChain σ₀ n) =
      partPoints.base ω β (constantChain σ₀ m) := by
  rw [← collapse_base, ← Category.assoc, collapse, restrict_eq_partsMap, partsMap_comp,
    ← collapse_base, collapse, restrict_eq_partsMap]
  rfl

/-- Placing along triples keeps the base. -/
theorem insertParts_base (g : Fin (m + 1) →o LevelTriple n) :
    insertParts ω σ₀ g ≫ partPoints.base ω β (constantChain σ₀ n) =
      fst _ _ ≫ vertexBase ω β σ₀ := by
  rw [← collapse_base, ← Category.assoc]
  congr 1
  refine hom_ext_of_partAt (fun d x k => ?_) ?_
  · rw [NatTrans.comp_app_apply]
    refine (partAt_restrict ω (constantChain σ₀ 0) (OrderHom.const _ 0) _ k).trans
      ((congrArg (SubOperation.restrict (constantChain σ₀ 0) (OrderHom.const _ 0)).obj
        (partAt_insertParts ω σ₀ g x k)).trans ?_)
    exact part_ext (Subtype.ext (Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
      (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (Subsingleton.elim (α := Fin 1) _ _))))
      HEq.rfl
  · rw [Category.assoc]
    exact (congrArg (_ ≫ ·) (restrict_snd ω _)).trans (insertParts_snd ω σ₀ g)

/-- A change of triples that keeps equal levels equal keeps edges of constant level. -/
theorem partsMap_mem_levelEdges (g : LevelTriple m →o LevelTriple n)
    (hg : ∀ t t' : LevelTriple m, t.1.2.1 = t'.1.2.1 → (g t).1.2.1 = (g t').1.2.1)
    {e : (partPoints ω (constantChain σ₀ m)) _⦋1⦌}
    (he : e ∈ levelEdges ω (constantChain σ₀ m)) :
    (partsMap ω σ₀ g).app _ e ∈ levelEdges ω (constantChain σ₀ n) :=
  (congrArg SubOperation.level (partAt_partsMap ω σ₀ g e 0)).trans
    ((hg (tripleOf (partAt ω _ e 0)) (tripleOf (partAt ω _ e 1)) he).trans
      (congrArg SubOperation.level (partAt_partsMap ω σ₀ g e 1)).symm)

/-- A change of triples that keeps equal levels equal takes sections to sections. -/
theorem isCorrespondenceSection_partsMap {s : partPoints ω (constantChain σ₀ n) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (constantChain σ₀ n) s)
    (g : LevelTriple m →o LevelTriple n)
    (hg : ∀ t t' : LevelTriple m, t.1.2.1 = t'.1.2.1 → (g t).1.2.1 = (g t').1.2.1) :
    IsCorrespondenceSection ω β p (constantChain σ₀ m) (partsMap ω σ₀ g ≫ s) :=
  ⟨by rw [Category.assoc, hs.1, partsMap_base],
    fun e he => hs.2 _ (partsMap_mem_levelEdges ω σ₀ g hg he)⟩

/-- The coCartesian sections on the points over the tuple. -/
abbrev vertexSections : SSet.{w} :=
  (MarkedPair.sectionsAt p
    (fst (partPoints ω (constantChain σ₀ 0)) Δ[0] ≫ vertexBase ω β σ₀)
    (stdSimplex.obj₀Equiv.symm 0) : SSet.{w})

/-- The family of the coCartesian sections on the points over the tuple. -/
abbrev vertexFamily : partPoints ω (constantChain σ₀ 0) ⊗ vertexSections ω β p σ₀ ⟶ E :=
  MarkedPair.sectionFamily p _ _

/-- The family of a map to the sections lies over the base. -/
theorem whiskerLeft_vertexFamily_comp {L : SSet.{w}} (z : L ⟶ vertexSections ω β p σ₀) :
    (partPoints ω (constantChain σ₀ 0) ◁ z ≫ vertexFamily ω β p σ₀) ≫ p =
      fst _ _ ≫ vertexBase ω β σ₀ :=
  (MarkedPair.whiskerLeft_sectionFamily_spec z).1.trans (congrArg (fst _ _ ≫ ·)
    (show MarkedPair.baseAt _ _ = _ from lift_fst_assoc _ _ _ |>.trans (Category.id_comp _)))

/-- A section over the parts has values along every chain of triples. -/
theorem exists_valueSimplex {s : partPoints ω (constantChain σ₀ n) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (constantChain σ₀ n) s)
    (g : Fin (m + 1) →o LevelTriple n) :
    ∃ z : Δ[m] ⟶ vertexSections ω β p σ₀,
      partPoints ω (constantChain σ₀ 0) ◁ z ≫ vertexFamily ω β p σ₀ =
        insertParts ω σ₀ g ≫ s := by
  refine MarkedPair.exists_hom_sectionsAt _ ?_ fun e y => hs.2 _ ?_
  · rw [Category.assoc, hs.1, insertParts_base]
    exact congrArg (fst _ _ ≫ ·) ((lift_fst_assoc _ _ _).trans (Category.id_comp _)).symm
  · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
    let u : (partPoints ω (constantChain σ₀ 0) ⊗ Δ[m] : SSet.{w}) _⦋1⦌ :=
      (e, (Δ[m] : SSet.{w}).σ 0 (stdSimplex.obj₀Equiv.symm i))
    exact (congrArg SubOperation.level (partAt_insertParts ω σ₀ g u 0)).trans
      (congrArg SubOperation.level (partAt_insertParts ω σ₀ g u 1)).symm

/-- **The values of a section along a chain of triples**, as a simplex of sections. -/
def valueSimplex {s : partPoints ω (constantChain σ₀ n) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (constantChain σ₀ n) s)
    (g : Fin (m + 1) →o LevelTriple n) : Δ[m] ⟶ vertexSections ω β p σ₀ :=
  (exists_valueSimplex ω β p σ₀ hs g).choose

/-- The family of the values. -/
theorem whiskerLeft_valueSimplex {s : partPoints ω (constantChain σ₀ n) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (constantChain σ₀ n) s)
    (g : Fin (m + 1) →o LevelTriple n) :
    partPoints ω (constantChain σ₀ 0) ◁ valueSimplex ω β p σ₀ hs g ≫ vertexFamily ω β p σ₀ =
      insertParts ω σ₀ g ≫ s :=
  (exists_valueSimplex ω β p σ₀ hs g).choose_spec

/-- Values restrict along maps of chains of triples. -/
theorem map_valueSimplex {s : partPoints ω (constantChain σ₀ n) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (constantChain σ₀ n) s)
    (g : Fin (m + 1) →o LevelTriple n) (φ : ⦋j⦌ ⟶ ⦋m⦌) :
    stdSimplex.map φ ≫ valueSimplex ω β p σ₀ hs g =
      valueSimplex ω β p σ₀ hs (g.comp φ.toOrderHom) := by
  refine MarkedPair.sectionsAt_hom_ext ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  change _ ◁ stdSimplex.map φ ≫ _ ◁ _ ≫ vertexFamily ω β p σ₀ = _ ◁ _ ≫ vertexFamily ω β p σ₀
  rw [whiskerLeft_valueSimplex, whiskerLeft_valueSimplex, ← Category.assoc,
    whiskerLeft_insertParts]

/-- Collapse and level commute with restriction. -/
theorem restrict_toLevel (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    partPoints.restrict ω (constantChain σ₀ n) θ.toOrderHom ≫ toLevel ω σ₀ n =
      toLevel ω σ₀ m ≫ _ ◁ stdSimplex.map θ := by
  rw [comp_lift, lift_whiskerLeft]
  refine congrArg₂ lift ?_ ?_
  · exact (partPoints.restrict_comp ω (constantChain σ₀ 0) θ.toOrderHom
      (OrderHom.const (Fin (n + 1)) (0 : Fin 1))).symm
  · refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ SubOperation.levelMap _) (pullback.lift_fst _ _ _)).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (pullback.fst _ _ ≫ ·) (SubOperation.restrict_levelMap _ θ)

/-- The section over the parts of a simplex of sections over the tuple. -/
theorem isCorrespondenceSection_toLevel (z : Δ[n] ⟶ vertexSections ω β p σ₀) :
    IsCorrespondenceSection ω β p (constantChain σ₀ n)
      (toLevel ω σ₀ n ≫ _ ◁ z ≫ vertexFamily ω β p σ₀) := by
  refine ⟨?_, fun e he => ?_⟩
  · rw [Category.assoc, whiskerLeft_vertexFamily_comp, lift_fst_assoc, collapse_base]
  · let l := (((pullback.fst (nerveMap (SubOperation.toOperation (constantChain σ₀ n)))
      ω).app _ e).obj 0).level
    let u : (partPoints ω (constantChain σ₀ 0) ⊗ Δ[n] : SSet.{w}) _⦋1⦌ :=
      ((collapse ω σ₀ n).app _ e, (Δ[n] : SSet.{w}).σ 0 (stdSimplex.obj₀Equiv.symm l))
    have hu : u = (toLevel ω σ₀ n).app (op ⦋1⦌) e := Prod.ext rfl (Eq.trans
      (b := stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋n⦌ l))
      (stdSimplex.ext _ _ fun _ => rfl) (SubOperation.levelMap_eq_of_isLevelEdge _ he).symm)
    have h : IsCoCartesianEdge p
        ((partPoints ω (constantChain σ₀ 0) ◁ z ≫ vertexFamily ω β p σ₀).app _ u) :=
      (MarkedPair.whiskerLeft_sectionFamily_spec z).2 _ _
    rw [hu] at h
    exact h

/-- **Sections over the tuple as simplices of the family.** -/
def toFamily : vertexSections ω β p σ₀ ⟶ correspondenceFamily ω β p where
  app d := ↾fun x => ⟨constantChain σ₀ d.unop.len, _,
    isCorrespondenceSection_toLevel ω β p σ₀ (SSet.yonedaEquiv.symm x)⟩
  naturality {d d'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine CorrespondenceSimplex.mk_congr ?_ _ _
    change toLevel ω σ₀ _ ≫ _ ◁ SSet.yonedaEquiv.symm ((vertexSections ω β p σ₀).map θ x) ≫ _ =
      partPoints.restrict ω _ θ.unop.toOrderHom ≫ toLevel ω σ₀ _ ≫ _ ◁ _ ≫ _
    rw [← Category.assoc (partPoints.restrict ω _ _), restrict_toLevel ω σ₀ θ.unop]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (toLevel ω σ₀ _ ≫ ·) ?_
    exact (congrArg (fun f => partPoints ω (constantChain σ₀ 0) ◁ f ≫ vertexFamily ω β p σ₀)
      (SSet.yonedaEquiv_symm_naturality_left θ.unop x).symm).trans
        (MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _)

/-- Values along triples, as a simplex of the family, are a change of triples. -/
theorem toFamily_valueSimplex {s : partPoints ω (constantChain σ₀ n) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (constantChain σ₀ n) s)
    (g : Fin (m + 1) →o LevelTriple n)
    (h : IsCorrespondenceSection ω β p (constantChain σ₀ m)
      (partsMap ω σ₀ (g.comp ⟨fun t => t.1.2.1, fun _ _ h => h.2.1⟩) ≫ s)) :
    (toFamily ω β p σ₀).app (op ⦋m⦌) (SSet.yonedaEquiv (valueSimplex ω β p σ₀ hs g)) =
      ⟨constantChain σ₀ m, _, h⟩ := by
  refine CorrespondenceSimplex.mk_congr ?_ _ _
  change toLevel ω σ₀ m ≫ _ ◁ SSet.yonedaEquiv.symm _ ≫ vertexFamily ω β p σ₀ = _
  rw [Equiv.symm_apply_apply, whiskerLeft_valueSimplex, ← Category.assoc, toLevel_insertParts]

end LanglandsSpectral
