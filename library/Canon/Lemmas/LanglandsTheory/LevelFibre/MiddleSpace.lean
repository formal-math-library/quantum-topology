import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.LanglandsTheory.LevelFibre.LevelChains
import Canon.Lemmas.LanglandsSpectral.HK.Family.FamilyEdges

/-!
# Sections over the chains of triples

For a family on correspondences and a tuple, the sections over the points over the tuple times
the chains of triples ordered by middle levels, coCartesian where the level stays, form a
simplicial set between the coCartesian sections over the tuple and the fibre: it restricts to the
fibre along the increasing chains, and it retracts onto the sections over the tuple along the
simplex, by a homotopy whose components are degenerate.

## Main definitions and results

* `LanglandsTheory.LevelFibre.intoChains`: the points over parts among the points times chains.
* `LanglandsTheory.LevelFibre.chainSections`: the simplicial set.
* `LanglandsTheory.LevelFibre.fromVertexSections`, `toTupleFibre`: the maps, with composite
  `LanglandsSpectral.toFibre`.
* `LanglandsTheory.LevelFibre.isEquivalence_fromVertexSections`.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat
open LanglandsSpectral (LevelTriple tripleMap tripleOf constantChain collapse vertexBase levelEdges
  partAt vertexSections vertexFamily tupleFibre sectionSimplex atTime)

noncomputable section

namespace LanglandsTheory.LevelFibre

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (p : E ⟶ B ⊗ NFin.{w})
  (σ₀ : ComposableArrows O 0) {n m : ℕ}

/-- The triples of a point over the parts of a constant chain. -/
def tripleChain (n : ℕ) : partPoints ω (constantChain σ₀ n) ⟶ levelChains.{w} n where
  app _ := ↾fun z => ⟨⟨fun i => tripleOf (partAt ω (constantChain σ₀ n) z i), fun _ _ h =>
    (((pullback.fst (nerveMap (SubOperation.toOperation (constantChain σ₀ n))) ω).app _ z).map
      (homOfLE h)).level_le⟩⟩
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun z => levelChains_ext fun i =>
    congrArg tripleOf (LanglandsSpectral.partAt_map ω _ θ z i)

/-- **The points over parts among the points over the tuple times chains.** -/
def intoChains (n : ℕ) : partPoints ω (constantChain σ₀ n) ⟶
    partPoints ω (constantChain σ₀ 0) ⊗ levelChains.{w} n :=
  lift (collapse ω σ₀ n) (tripleChain ω σ₀ n)

/-- They are natural in the simplex. -/
theorem restrict_intoChains (θ : Fin (m + 1) →o Fin (n + 1)) :
    partPoints.restrict ω (constantChain σ₀ n) θ ≫ intoChains ω σ₀ n =
      intoChains ω σ₀ m ≫ _ ◁ mapChains θ := by
  rw [intoChains, intoChains, comp_lift, lift_whiskerLeft]
  refine congrArg₂ lift ?_ ?_
  · exact (partPoints.restrict_comp ω (constantChain σ₀ 0) θ
      (OrderHom.const (Fin (n + 1)) (0 : Fin 1))).symm
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => levelChains_ext fun i => ?_
    exact congrArg tripleOf (LanglandsSpectral.partAt_restrict ω (constantChain σ₀ n) θ z i)

/-- The middle levels of the chains are the levels of the parts. -/
theorem intoChains_levelOf :
    intoChains ω σ₀ n ≫ _ ◁ levelOf n = LanglandsSpectral.toLevel ω σ₀ n := by
  rw [intoChains, lift_whiskerLeft]
  refine congrArg (lift _) (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
  exact SSet.stdSimplex.ext _ _ fun _ => rfl

/-- The increasing chains are those of the points over parts. -/
theorem exists_intoChains_eq {d : SimplexCategoryᵒᵖ}
    {x : (partPoints ω (constantChain σ₀ 0) ⊗ levelChains.{w} n).obj d}
    (hx : x.2 ∈ (ascending n).obj d) : ∃ z, (intoChains ω σ₀ n).app d z = x := by
  let g : Fin (d.unop.len + 1) →o LevelTriple n := ⟨tripleAt x.2, hx⟩
  let u : (partPoints ω (constantChain σ₀ 0) ⊗ (Δ[d.unop.len] : SSet.{w})).obj d :=
    (x.1, stdSimplex.objEquiv.symm (𝟙 _))
  refine ⟨(LanglandsSpectral.insertParts ω σ₀ g).app d u, Prod.ext ?_ (levelChains_ext fun i => ?_)⟩
  · have e : LanglandsSpectral.insertParts ω σ₀ g ≫ collapse ω σ₀ n = fst _ _ := by
      refine LanglandsSpectral.hom_ext_of_partAt (fun d y k => ?_) ?_
      · rw [NatTrans.comp_app_apply]
        refine (LanglandsSpectral.partAt_restrict ω (constantChain σ₀ 0) (OrderHom.const _ 0)
          _ k).trans ((congrArg (SubOperation.restrict (constantChain σ₀ 0)
            (OrderHom.const _ 0)).obj
              (LanglandsSpectral.partAt_insertParts ω σ₀ g y k)).trans ?_)
        exact LanglandsSpectral.part_ext (Subtype.ext (Prod.ext
          (Subsingleton.elim (α := Fin 1) _ _) (Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
            (Subsingleton.elim (α := Fin 1) _ _)))) HEq.rfl
      · rw [Category.assoc]
        exact (congrArg (_ ≫ ·) (LanglandsSpectral.restrict_snd ω _)).trans
          (LanglandsSpectral.insertParts_snd ω σ₀ g)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e d) u
  · exact congrArg tripleOf (LanglandsSpectral.partAt_insertParts ω σ₀ g u i)

/-- The triples of points over parts increase. -/
theorem intoChains_mem_ascending {d : SimplexCategoryᵒᵖ}
    (z : (partPoints ω (constantChain σ₀ n)).obj d) :
    ((intoChains ω σ₀ n).app d z).2 ∈ (ascending n).obj d := fun _ _ h =>
  LanglandsSpectral.tripleOf_le
    (((pullback.fst (nerveMap (SubOperation.toOperation (constantChain σ₀ n))) ω).app _ z).map
      (homOfLE h))

/-- A point over parts is determined by its point and its triples. -/
theorem intoChains_app_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((intoChains ω σ₀ n).app d) := by
  intro a b h
  refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_
  · refine CategoryTheory.Functor.ext (fun i => ?_)
      fun _ _ _ => Subsingleton.elim (α := SubOperation.Hom _ _) _ _
    have hc : (collapse ω σ₀ n).app d a = (collapse ω σ₀ n).app d b := congrArg Prod.fst h
    have hr := ((LanglandsSpectral.partAt_restrict ω (constantChain σ₀ 0)
        (OrderHom.const _ 0) a i).symm.trans
      ((congrArg (fun z => partAt ω (constantChain σ₀ 0) z i) hc).trans
        (LanglandsSpectral.partAt_restrict ω (constantChain σ₀ 0) (OrderHom.const _ 0) b i)) :)
    refine LanglandsSpectral.part_ext (congrArg (fun e => tripleAt e.2 i) h) ?_
    exact (congr_arg_heq SubOperation.root hr :)
  · have e : collapse ω σ₀ n ≫ pullback.snd _ ω = pullback.snd _ ω :=
      LanglandsSpectral.restrict_snd ω _
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app e d) a).symm.trans
      ((congrArg (fun z => (pullback.snd _ ω).app d z) (congrArg Prod.fst h)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app e d) b))

/-- A section over the points over the tuple times chains: a map over the base, coCartesian where
the middle level stays. -/
def IsChainSection (n : ℕ)
    (u : partPoints ω (constantChain σ₀ 0) ⊗ levelChains.{w} n ⟶ E) : Prop :=
  u ≫ p = fst _ _ ≫ vertexBase ω β σ₀ ∧
    ∀ e, middle (tripleAt e.2 0) = middle (tripleAt e.2 1) →
      IsCoCartesianEdge p (u.app (op ⦋1⦌) e)

variable {ω β p σ₀}

/-- Sections restrict along moves of chains that keep equal middle levels equal. -/
theorem IsChainSection.comp
    {u : partPoints ω (constantChain σ₀ 0) ⊗ levelChains.{w} n ⟶ E}
    (hu : IsChainSection ω β p σ₀ n u) (φ : levelChains.{w} m ⟶ levelChains.{w} n)
    (hφ : ∀ c : (levelChains.{w} m) _⦋1⦌, middle (tripleAt c 0) = middle (tripleAt c 1) →
      middle (tripleAt (φ.app _ c) 0) = middle (tripleAt (φ.app _ c) 1)) :
    IsChainSection ω β p σ₀ m (_ ◁ φ ≫ u) :=
  ⟨by rw [Category.assoc, hu.1, whiskerLeft_fst_assoc], fun e he => hu.2 _ (hφ e.2 he)⟩

/-- Sections over the chains give sections over the parts. -/
theorem IsChainSection.isCorrespondenceSection
    {u : partPoints ω (constantChain σ₀ 0) ⊗ levelChains.{w} n ⟶ E}
    (hu : IsChainSection ω β p σ₀ n u) :
    IsCorrespondenceSection ω β p (constantChain σ₀ n) (intoChains ω σ₀ n ≫ u) := by
  refine ⟨?_, fun e he => hu.2 _ he⟩
  rw [Category.assoc, hu.1, intoChains, lift_fst_assoc, LanglandsSpectral.collapse_base]

variable (ω β p σ₀)

/-- **The sections over the chains of triples.** -/
def chainSections : SSet.{w} where
  obj d := {u // IsChainSection ω β p σ₀ d.unop.len u}
  map θ := ↾fun u => ⟨_ ◁ mapChains θ.unop.toOrderHom ≫ u.1,
    u.2.comp _ fun _ h => congrArg θ.unop.toOrderHom h⟩
  map_id d := ConcreteCategory.hom_ext _ _ fun u => Subtype.ext (by
    change _ ◁ mapChains (OrderHom.id) ≫ u.1 = u.1
    rw [mapChains_id, MonoidalCategory.whiskerLeft_id, Category.id_comp])
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun u => Subtype.ext (by
    change _ ◁ mapChains (θ.unop.toOrderHom.comp θ'.unop.toOrderHom) ≫ u.1 = _ ◁ _ ≫ _ ◁ _ ≫ u.1
    rw [← mapChains_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc])

/-- Sections over the tuple, constant along the middle levels. -/
theorem isChainSection_levelOf (z : Δ[n] ⟶ vertexSections ω β p σ₀) :
    IsChainSection ω β p σ₀ n (_ ◁ levelOf n ≫ _ ◁ z ≫ vertexFamily ω β p σ₀) := by
  refine ⟨?_, fun e he => ?_⟩
  · rw [Category.assoc, LanglandsSpectral.whiskerLeft_vertexFamily_comp, whiskerLeft_fst_assoc]
  · have hu : (levelOf n).app (op ⦋1⦌) e.2 =
        (Δ[n] : SSet.{w}).σ 0 (stdSimplex.obj₀Equiv.symm (middle (tripleAt e.2 0))) :=
      SSet.stdSimplex.ext _ _ fun i => by fin_cases i; exacts [rfl, he.symm]
    have h : IsCoCartesianEdge p ((partPoints ω (constantChain σ₀ 0) ◁ z ≫
        vertexFamily ω β p σ₀).app _ (e.1, (levelOf n).app (op ⦋1⦌) e.2)) := by
      rw [hu]
      exact (MarkedPair.whiskerLeft_sectionFamily_spec z).2 _ _
    exact h

/-- **The sections over the tuple as sections over the chains.** -/
def fromVertexSections : vertexSections ω β p σ₀ ⟶ chainSections ω β p σ₀ where
  app d := ↾fun x => ⟨_, isChainSection_levelOf ω β p σ₀ (SSet.yonedaEquiv.symm x)⟩
  naturality {d d'} θ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (by
    change _ ◁ levelOf _ ≫ _ ◁ SSet.yonedaEquiv.symm ((vertexSections ω β p σ₀).map θ x) ≫ _ =
      _ ◁ mapChains θ.unop.toOrderHom ≫ _ ◁ levelOf _ ≫ _ ◁ SSet.yonedaEquiv.symm x ≫ _
    refine (congrArg (fun φ => _ ◁ levelOf _ ≫ partPoints ω (constantChain σ₀ 0) ◁ φ ≫
      vertexFamily ω β p σ₀) (SSet.yonedaEquiv_symm_naturality_left θ.unop x).symm).trans ?_
    refine Eq.trans ?_ ((congrArg (fun φ => partPoints ω (constantChain σ₀ 0) ◁ φ ≫
      _ ◁ SSet.yonedaEquiv.symm x ≫ vertexFamily ω β p σ₀)
        (mapChains_levelOf θ.unop).symm).trans (MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _))
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc])

/-- **Restriction to the increasing chains**, in the fibre. -/
def toTupleFibre : chainSections ω β p σ₀ ⟶ tupleFibre ω β p σ₀ where
  app d := ↾fun u => sectionSimplex (n := d.unop.len) u.2.isCorrespondenceSection
  naturality {d d'} θ := ConcreteCategory.hom_ext _ _ fun u => by
    refine Eq.trans ?_ (LanglandsSpectral.map_sectionSimplex u.2.isCorrespondenceSection θ.unop
      (LanglandsSpectral.isCorrespondenceSection_partsMap ω β p σ₀ u.2.isCorrespondenceSection _
        fun _ _ h => congrArg θ.unop.toOrderHom h)).symm
    refine LanglandsSpectral.sectionSimplex_congr _ _ ?_
    rw [← LanglandsSpectral.restrict_eq_partsMap]
    exact (((congrArg (· ≫ u.1) (restrict_intoChains ω σ₀ θ.unop.toOrderHom)).trans
      (Category.assoc _ _ _)).symm.trans (Category.assoc _ _ _))

/-- The composite is the map of sections over the tuple to the fibre. -/
theorem fromVertexSections_toTupleFibre :
    fromVertexSections ω β p σ₀ ≫ toTupleFibre ω β p σ₀ = LanglandsSpectral.toFibre ω β p σ₀ := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine (LanglandsSpectral.sectionSimplex_congr _
    (LanglandsSpectral.isCorrespondenceSection_toLevel ω β p σ₀ (SSet.yonedaEquiv.symm x)) ?_).trans
    rfl
  rw [← intoChains_levelOf]
  exact (Category.assoc _ _ _).symm

/-- A section over the chains gives a simplex of sections over the tuple along the diagonal. -/
theorem exists_vertexSimplex {u : partPoints ω (constantChain σ₀ 0) ⊗ levelChains.{w} n ⟶ E}
    (hu : IsChainSection ω β p σ₀ n u) :
    ∃ z : Δ[n] ⟶ vertexSections ω β p σ₀, _ ◁ z ≫ vertexFamily ω β p σ₀ = _ ◁ diagonal n ≫ u := by
  refine MarkedPair.exists_hom_sectionsAt _ ?_ fun e y => hu.2 _ ?_
  · rw [Category.assoc, hu.1, whiskerLeft_fst_assoc]
    exact congrArg (fst _ _ ≫ ·) ((lift_fst_assoc _ _ _).trans (Category.id_comp _)).symm
  · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
    rfl

/-- **The sections over the chains along the diagonal.** -/
def toVertexSections : chainSections ω β p σ₀ ⟶ vertexSections ω β p σ₀ where
  app d := ↾fun u => SSet.yonedaEquiv (exists_vertexSimplex ω β p σ₀ u.2).choose
  naturality {d d'} θ := ConcreteCategory.hom_ext _ _ fun u => by
    refine SSet.yonedaEquiv.symm.injective (MarkedPair.sectionsAt_hom_ext ?_)
    change _ ◁ SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) ≫ vertexFamily ω β p σ₀ =
      _ ◁ SSet.yonedaEquiv.symm ((vertexSections ω β p σ₀).map θ (SSet.yonedaEquiv _)) ≫
        vertexFamily ω β p σ₀
    refine Eq.trans ?_ (congrArg (fun φ => partPoints ω (constantChain σ₀ 0) ◁ φ ≫
      vertexFamily ω β p σ₀) ((SSet.yonedaEquiv_symm_naturality_left θ.unop _).symm.trans
        (congrArg (SSet.stdSimplex.map θ.unop ≫ ·) (Equiv.symm_apply_apply _ _))).symm)
    rw [Equiv.symm_apply_apply,
      (exists_vertexSimplex ω β p σ₀ ((chainSections ω β p σ₀).map θ u).2).choose_spec]
    refine Eq.trans ?_ ((congrArg (_ ◁ SSet.stdSimplex.map θ.unop ≫ ·)
      (exists_vertexSimplex ω β p σ₀ u.2).choose_spec.symm).trans
        (MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _).symm)
    refine (MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _).symm.trans
      ((congrArg (fun φ => partPoints ω (constantChain σ₀ 0) ◁ φ ≫ u.1)
        (diagonal_mapChains θ.unop)).trans (MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _))

/-- It retracts the sections over the tuple. -/
theorem fromVertexSections_toVertexSections :
    fromVertexSections ω β p σ₀ ≫ toVertexSections ω β p σ₀ = 𝟙 _ := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine SSet.yonedaEquiv.symm.injective (MarkedPair.sectionsAt_hom_ext ?_)
  change _ ◁ SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) ≫ vertexFamily ω β p σ₀ =
    _ ◁ SSet.yonedaEquiv.symm x ≫ vertexFamily ω β p σ₀
  rw [Equiv.symm_apply_apply, (exists_vertexSimplex ω β p σ₀
    ((fromVertexSections ω β p σ₀).app d x).2).choose_spec]
  change _ ◁ diagonal _ ≫ _ ◁ levelOf _ ≫ _ = _
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, diagonal_levelOf, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- The move of chains onto the diagonal at the times of a simplex of the interval. -/
def diagonalMove (a : Fin (n + 1) →o Fin 2) : levelChains.{w} n ⟶ levelChains.{w} n where
  app _ := ↾fun c => ⟨⟨fun i => if a (middle (tripleAt c i)) = 0 then tripleAt c i
    else constTriple (middle (tripleAt c i)),
    fun i i' h => by
      dsimp only
      split_ifs <;> exact c.down.2 h⟩⟩
  naturality _ _ _ := rfl

/-- It keeps middle levels. -/
theorem middle_diagonalMove (a : Fin (n + 1) →o Fin 2) {d : SimplexCategoryᵒᵖ}
    (c : (levelChains.{w} n).obj d) (i : Fin (d.unop.len + 1)) :
    middle (tripleAt ((diagonalMove a).app d c) i) = middle (tripleAt c i) := by
  change middle (if _ then _ else _) = _
  split_ifs <;> rfl

/-- It is natural in the simplex. -/
theorem mapChains_diagonalMove (θ : Fin (m + 1) →o Fin (n + 1)) (a : Fin (n + 1) →o Fin 2) :
    mapChains.{w} θ ≫ diagonalMove a = diagonalMove (a.comp θ) ≫ mapChains θ := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun c => levelChains_ext fun i => ?_
  exact (apply_ite (tripleMap θ) (a (θ (middle (tripleAt c i))) = 0) (tripleAt c i)
    (constTriple (middle (tripleAt c i)))).symm

/-- The homotopy onto the diagonal. -/
def diagonalHomotopy : chainSections ω β p σ₀ ⊗ Δ[1] ⟶ chainSections ω β p σ₀ where
  app d := ↾fun x => ⟨_, x.1.2.comp (diagonalMove (stdSimplex.asOrderHom x.2))
    fun c h => (middle_diagonalMove _ c 0).trans (h.trans (middle_diagonalMove _ c 1).symm)⟩
  naturality {d d'} θ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (by
    change _ ◁ diagonalMove _ ≫ _ ◁ mapChains θ.unop.toOrderHom ≫ x.1.1 =
      _ ◁ mapChains θ.unop.toOrderHom ≫ _ ◁ diagonalMove _ ≫ x.1.1
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      mapChains_diagonalMove]
    rfl)

/-- At time `0` it is the identity. -/
theorem ι₀_diagonalHomotopy : ι₀ ≫ diagonalHomotopy ω β p σ₀ = 𝟙 _ := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun u => Subtype.ext ?_
  change _ ◁ diagonalMove _ ≫ u.1 = u.1
  conv_rhs => rw [← Category.id_comp u.1,
    ← MonoidalCategory.whiskerLeft_id (partPoints ω (constantChain σ₀ 0))]
  congr 2

/-- At time `1` it is the retraction. -/
theorem ι₁_diagonalHomotopy : ι₁ ≫ diagonalHomotopy ω β p σ₀ =
    toVertexSections ω β p σ₀ ≫ fromVertexSections ω β p σ₀ := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun u => Subtype.ext ?_
  change _ ◁ diagonalMove _ ≫ u.1 =
    _ ◁ levelOf _ ≫ _ ◁ SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) ≫ vertexFamily ω β p σ₀
  rw [Equiv.symm_apply_apply, (exists_vertexSimplex ω β p σ₀ u.2).choose_spec,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  congr 2

/-- **The sections over the chains are equivalent to those over the tuple.** -/
theorem isEquivalence_fromVertexSections [Quasicategory (vertexSections ω β p σ₀)]
    [Quasicategory (chainSections ω β p σ₀)] : IsEquivalence (fromVertexSections ω β p σ₀) := by
  refine ⟨inferInstance, inferInstance, toVertexSections ω β p σ₀, ?_,
    AreNaturallyEquivalent.symm ⟨diagonalHomotopy ω β p σ₀, ι₀_diagonalHomotopy ω β p σ₀,
      ι₁_diagonalHomotopy ω β p σ₀, fun u => ?_⟩⟩
  · rw [fromVertexSections_toVertexSections]
    exact areNaturallyEquivalent_refl _
  · refine isInvertibleEdge_of_edge_eq (f := Edge.id u) ?_ (isInvertibleEdge_id u)
    refine Subtype.ext ?_
    change _ ◁ mapChains (SimplexCategory.σ (0 : Fin 1)).toOrderHom ≫ u.1 =
      _ ◁ diagonalMove _ ≫ _ ◁ mapChains _ ≫ u.1
    rw [← MonoidalCategory.whiskerLeft_comp_assoc]
    refine congrArg (fun φ => partPoints ω (constantChain σ₀ 0) ◁ φ ≫ u.1) ?_
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun c => levelChains_ext fun i => ?_
    exact Subtype.ext (Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
      (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (Subsingleton.elim (α := Fin 1) _ _)))

end LanglandsTheory.LevelFibre

end
