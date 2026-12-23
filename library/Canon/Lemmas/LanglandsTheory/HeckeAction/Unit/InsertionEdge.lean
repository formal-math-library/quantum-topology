import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.FamilyMaps
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.InsertionOperad
import Canon.Lemmas.LanglandsSpectral.HK.Family.PartPointsFaces

/-!
# The edge that inserts a section at the positions dropped

A map to a family on correspondences over chains of tuples pulls back to chains of stages where
no position is lost.  Over the two lower stages the points over parts split by whether the output
is dropped, so a map over the source and a section on the points with dropped output give a map
over the lower stages, with the pulled back map at both ends when the two agree there.

## Main definitions and results

* `LanglandsTheory.InsertionData.pullStages`: maps over chains of stages where nothing is lost.
* `LanglandsTheory.InsertionData.insertionEdge`: the map over the lower stages.
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory LanglandsSpectral

noncomputable section

namespace LanglandsTheory

/-- The map of a chain to the nerve. -/
def chainMap {C : Type w} [Category.{0} C] {n : ℕ} (τ : ComposableArrows C n) :
    (Δ[n] : SSet.{w}) ⟶ nerve C where
  app _ := ↾fun t => τ.whiskerLeft (stdSimplex.asOrderHom t).monotone.functor
  naturality _ _ _ := rfl

namespace InsertionData

open InsertionStage

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} (D : InsertionData π)
  {B E W W' : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {ω' : W' ⟶ nerve (Operation D.positions)} {κ : W' ⟶ W}
  (hκ : κ ≫ ω = ω' ≫ nerveMap D.toBaseOperation)

/-- Points of equal chains go to points of equal chains. -/
theorem castChain_toBasePoints {n : ℕ} {τ τ' : ComposableArrows InsertionStage.{w} n} (e : τ = τ') :
    castChain e ≫ D.toBasePoints hκ τ' =
      D.toBasePoints hκ τ ≫ castChain (congrArg (fun ρ => ρ ⋙ D.toBase) e) := by
  subst e
  exact (Category.id_comp _).trans (Category.comp_id _).symm

section

variable {T T' : SSet.{w}} (q : T ⟶ nerve InsertionStage.{w})
  (hl : ∀ d (t : T.obj d) (x : SubOperation D.positions (q.app d t)), D.IsLossless x)
  (h : T ⟶ correspondenceFamily ω β p)
  (hq : h ≫ correspondenceFamily.proj ω β p = q ≫ nerveMap D.toBase)

/-- **A map over chains of stages where nothing is lost**, pulled back. -/
def pullStages : T ⟶ correspondenceFamily ω' (κ ≫ β) p :=
  toCorrespondenceFamily q (fun d t => D.toBasePoints hκ (q.app d t) ≫ valueOver h hq t)
    (fun d t => D.isCorrespondenceSection_toBasePoints hκ
      (isCorrespondenceSection_valueOver h hq t) (hl d t))
    fun d d' θ t e => by
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ valueOver h hq t) (D.restrict_toBasePoints hκ _ _)).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (D.toBasePoints hκ _ ≫ ·)
        (restrict_valueOver h hq θ t (congrArg (fun ρ => ρ ⋙ D.toBase) e))).trans ?_
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ valueOver h hq (T.map θ t))
        (D.castChain_toBasePoints hκ e).symm).trans (Category.assoc _ _ _))

/-- It lies over the stages. -/
theorem pullStages_proj :
    D.pullStages hκ q hl h hq ≫ correspondenceFamily.proj ω' (κ ≫ β) p = q :=
  rfl

/-- Its sections are the pulled back ones. -/
theorem valueOver_pullStages {d : SimplexCategoryᵒᵖ} (t : T.obj d) :
    valueOver (D.pullStages hκ q hl h hq) (D.pullStages_proj hκ q hl h hq) t =
      D.toBasePoints hκ (q.app d t) ≫ valueOver h hq t :=
  Category.id_comp _

/-- A map into a pulled back map pulls back the composite. -/
theorem comp_pullStages (g : T' ⟶ T) (h' : T' ⟶ correspondenceFamily ω β p) (hh' : g ≫ h = h')
    (hq' : h' ≫ correspondenceFamily.proj ω β p = (g ≫ q) ≫ nerveMap D.toBase) :
    g ≫ D.pullStages hκ q hl h hq =
      D.pullStages hκ (g ≫ q) (fun d t => hl d (g.app d t)) h' hq' := by
  subst hh'
  refine eq_of_valueOver_eq (q := g ≫ q) (by rw [Category.assoc, pullStages_proj])
    (pullStages_proj _ _ _ _ _ _) fun d t => ?_
  refine (valueOver_comp _ (D.pullStages_proj hκ q hl h hq) g _ t rfl).trans ?_
  refine (Category.id_comp _).trans ?_
  refine (D.valueOver_pullStages hκ q hl h hq _).trans
    (Eq.trans ?_ (D.valueOver_pullStages hκ (g ≫ q) (fun d t => hl d (g.app d t)) _ hq'
      t).symm)
  exact congrArg (D.toBasePoints hκ _ ≫ ·)
    ((valueOver_comp h hq g hq' t rfl).trans (Category.id_comp _)).symm

end

/-- A chain of the two lower stages. -/
abbrev lowerChain {n : ℕ} (θ : Fin (n + 1) →o Fin 2) : ComposableArrows InsertionStage.{w} n :=
  ComposableArrows.whiskerLeft (lowerPair : ComposableArrows InsertionStage.{w} 1)
    θ.monotone.functor

variable {n m : ℕ} {θ : Fin (n + 1) →o Fin 2}

/-- Whether the output of a part of the lower stages is kept. -/
def IsKept (x : SubOperation D.positions (lowerChain θ)) : Prop :=
  D.drop x.root = some x.root

/-- Maps of parts of the lower stages keep the output. -/
theorem root_eq {x y : SubOperation D.positions (lowerChain θ)} (f : x ⟶ y) :
    (y.root : Fin (π.obj D.source).card) = x.root :=
  Option.some_injective _
    ((congrFun (π.map_id _) _).symm.trans (D.positionMap_of_positions _ f.map_root))

/-- Parts of the lower stages with kept output lose nothing. -/
theorem isLossless_of_isKept {x : SubOperation D.positions (lowerChain θ)} (hx : D.IsKept x) :
    D.IsLossless x := by
  refine Finset.ext fun a => SubOperation.mem_leaves.trans
    (Iff.trans ?_ (SubOperation.mem_leaves (x := x)).symm)
  refine ⟨fun h => ?_, fun h => D.positionMap_of_positions _ h⟩
  obtain rfl : (a : Fin (π.obj D.source).card) = x.root :=
    Option.some_injective _ ((congrFun (π.map_id _) a).symm.trans h)
  have key : ∀ {b c : Bool} (f : (InsertionStage.lower b : InsertionStage.{w}) ⟶ .lower c),
      D.positions.map f x.root = some x.root := by
    intro b c f
    rcases b with _ | _ <;> rcases c with _ | _ <;>
      first
        | exact hx
        | rfl
        | (obtain ⟨h⟩ := f; simp [rank] at h)
  exact key _

variable (θ) in
/-- The points with kept output. -/
def keptPoints (ω' : W' ⟶ nerve (Operation D.positions)) :
    (partPoints ω' (lowerChain θ)).Subcomplex :=
  (partsIn (lowerChain θ) {x | D.IsKept x}).preimage (pullback.fst _ ω')

variable (θ) in
/-- The points with dropped output. -/
def droppedPoints (ω' : W' ⟶ nerve (Operation D.positions)) :
    (partPoints ω' (lowerChain θ)).Subcomplex :=
  (partsIn (lowerChain θ) {x | ¬ D.IsKept x}).preimage (pullback.fst _ ω')

/-- Every simplex has kept or dropped output. -/
theorem mem_kept_or_dropped {d : SimplexCategoryᵒᵖ} (z : (partPoints ω' (lowerChain θ)).obj d) :
    z ∈ (D.keptPoints θ ω').obj d ∨ z ∈ (D.droppedPoints θ ω').obj d := by
  have h : ∀ k, (partAt ω' _ z k).root = (partAt ω' _ z 0).root := fun k =>
    D.root_eq (((pullback.fst (nerveMap (SubOperation.toOperation _)) ω').app d z).map
      (homOfLE (Fin.zero_le k)))
  by_cases h₀ : D.IsKept (partAt ω' _ z 0)
  · exact Or.inl fun k => show D.drop _ = some _ by rw [h k]; exact h₀
  · exact Or.inr fun k hk => h₀ (show D.drop _ = some _ by rw [← h k]; exact hk)

open scoped Classical in
/-- The map with given restrictions to kept and dropped output. -/
def splitSection (a : (D.keptPoints θ ω' : SSet.{w}) ⟶ E)
    (b : (D.droppedPoints θ ω' : SSet.{w}) ⟶ E) : partPoints ω' (lowerChain θ) ⟶ E where
  app d := ↾fun z => if hz : z ∈ (D.keptPoints θ ω').obj d then a.app d ⟨z, hz⟩
    else b.app d ⟨z, (D.mem_kept_or_dropped z).resolve_left hz⟩
  naturality {d d'} φ := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    change (if hz : _ then _ else _) = E.map φ (if hz : _ then _ else _)
    by_cases hz : z ∈ (D.keptPoints θ ω').obj d
    · refine (dif_pos ((D.keptPoints θ ω').map φ hz)).trans
        (Eq.trans ?_ (congrArg (E.map φ) (dif_pos hz)).symm)
      exact NatTrans.naturality_apply a φ ⟨z, hz⟩
    · have hd := (D.mem_kept_or_dropped z).resolve_left hz
      have hd' := (D.droppedPoints θ ω').map φ hd
      refine (dif_neg fun h => hd' 0 (h 0)).trans
        (Eq.trans ?_ (congrArg (E.map φ) (dif_neg hz)).symm)
      exact NatTrans.naturality_apply b φ ⟨z, hd⟩

/-- Its value at kept output. -/
theorem splitSection_kept {a : (D.keptPoints θ ω' : SSet.{w}) ⟶ E}
    {b : (D.droppedPoints θ ω' : SSet.{w}) ⟶ E} {d : SimplexCategoryᵒᵖ}
    {z : (partPoints ω' (lowerChain θ)).obj d} (hz : z ∈ (D.keptPoints θ ω').obj d) :
    (D.splitSection a b).app d z = a.app d ⟨z, hz⟩ :=
  dif_pos hz

/-- Its value at dropped output. -/
theorem splitSection_dropped {a : (D.keptPoints θ ω' : SSet.{w}) ⟶ E}
    {b : (D.droppedPoints θ ω' : SSet.{w}) ⟶ E} {d : SimplexCategoryᵒᵖ}
    {z : (partPoints ω' (lowerChain θ)).obj d} (hz : z ∈ (D.droppedPoints θ ω').obj d) :
    (D.splitSection a b).app d z = b.app d ⟨z, hz⟩ :=
  dif_neg fun h => hz 0 (h 0)

/-- Restriction keeps the output kept. -/
theorem restrict_mem_kept {φ : Fin (m + 1) →o Fin (n + 1)} {d : SimplexCategoryᵒᵖ}
    {z : (partPoints ω' (lowerChain (θ.comp φ))).obj d}
    (hz : z ∈ (D.keptPoints (θ.comp φ) ω').obj d) :
    (partPoints.restrict ω' (lowerChain θ) φ).app d z ∈ (D.keptPoints θ ω').obj d := fun k => by
  refine (congrArg D.IsKept (partAt_restrict ω' (lowerChain θ) φ z k)).mpr ?_
  exact hz k

/-- Restriction keeps the output dropped. -/
theorem restrict_mem_dropped {φ : Fin (m + 1) →o Fin (n + 1)} {d : SimplexCategoryᵒᵖ}
    {z : (partPoints ω' (lowerChain (θ.comp φ))).obj d}
    (hz : z ∈ (D.droppedPoints (θ.comp φ) ω').obj d) :
    (partPoints.restrict ω' (lowerChain θ) φ).app d z ∈ (D.droppedPoints θ ω').obj d := fun k => by
  refine (congrArg (fun x => ¬ D.IsKept x) (partAt_restrict ω' (lowerChain θ) φ z k)).mpr ?_
  exact hz k

variable (θ) in
/-- The dropped points of a chain of lower stages as dropped points of the two stages. -/
def toDroppedPair (ω' : W' ⟶ nerve (Operation D.positions)) :
    (D.droppedPoints θ ω' : SSet.{w}) ⟶ (D.droppedPoints OrderHom.id ω' : SSet.{w}) :=
  Subcomplex.lift ((D.droppedPoints θ ω').ι ≫
    partPoints.restrict ω' (lowerChain OrderHom.id) θ) (by
      rintro d _ ⟨z, rfl⟩
      exact D.restrict_mem_dropped (θ := OrderHom.id) (φ := θ) z.2)

variable (θ) in
/-- The section over a chain of lower stages of a section over the source and one at dropped
outputs. -/
def insertionSection (v : partPoints ω (lowerChain θ ⋙ D.toBase) ⟶ E)
    (s₀ : (D.droppedPoints OrderHom.id ω' : SSet.{w}) ⟶ E) :
    partPoints ω' (lowerChain θ) ⟶ E :=
  D.splitSection ((D.keptPoints θ ω').ι ≫ D.toBasePoints hκ (lowerChain θ) ≫ v)
    (D.toDroppedPair θ ω' ≫ s₀)

variable {s₀ : (D.droppedPoints OrderHom.id ω' : SSet.{w}) ⟶ E}
  (hs₀ : s₀ ≫ p = (D.droppedPoints OrderHom.id ω').ι ≫ partPoints.base ω' (κ ≫ β) _)
  (hs₁ : ∀ e : (D.droppedPoints OrderHom.id ω' : SSet.{w}) _⦋1⦌,
    e.1 ∈ levelEdges ω' (lowerChain OrderHom.id) → IsCoCartesianEdge p (s₀.app _ e))

include hs₀ hs₁ in
/-- It is a section. -/
theorem isCorrespondenceSection_insertionSection {v : partPoints ω (lowerChain θ ⋙ D.toBase) ⟶ E}
    (hv : IsCorrespondenceSection ω β p (lowerChain θ ⋙ D.toBase) v) :
    IsCorrespondenceSection ω' (κ ≫ β) p (lowerChain θ) (D.insertionSection hκ θ v s₀) := by
  refine ⟨SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_, fun e he => ?_⟩
  · refine (NatTrans.comp_app_apply _ p d z).trans ?_
    rcases D.mem_kept_or_dropped z with hz | hz
    · refine (congrArg (p.app d) (D.splitSection_kept hz)).trans ?_
      have h := (congrArg (fun u => (D.keptPoints θ ω').ι ≫ D.toBasePoints hκ _ ≫ u) hv.1).trans
        (D.comp_toBasePoints_base hκ _ fun _ t k => D.isLossless_of_isKept (t.2 k))
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) ⟨z, hz⟩
    · refine (congrArg (p.app d) (D.splitSection_dropped hz)).trans ?_
      have h : (D.toDroppedPair θ ω' ≫ s₀) ≫ p =
          (D.droppedPoints θ ω').ι ≫ partPoints.base ω' (κ ≫ β) (lowerChain θ) := by
        rw [Category.assoc, hs₀]
        exact congrArg ((D.droppedPoints θ ω').ι ≫ ·)
          (partPoints.restrict_base ω' (κ ≫ β) (lowerChain OrderHom.id) θ)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) ⟨z, hz⟩
  · rcases D.mem_kept_or_dropped e with hz | hz
    · refine (congrArg (IsCoCartesianEdge p) (D.splitSection_kept hz)).mpr (hv.2 _ ?_)
      have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app (D.toBasePoints_fst hκ (lowerChain θ)) (op ⦋1⦌)) e
      rw [NatTrans.comp_app_apply] at h
      exact (congrArg SubOperation.IsLevelEdge h).mpr he
    · refine (congrArg (IsCoCartesianEdge p) (D.splitSection_dropped hz)).mpr (hs₁ _ ?_)
      exact (congrArg SubOperation.level (partAt_restrict ω' (lowerChain OrderHom.id) θ e 0)).trans
        ((congrArg θ he).trans
          (congrArg SubOperation.level (partAt_restrict ω' (lowerChain OrderHom.id) θ e 1)).symm)

/-- It restricts to the section of the restrictions. -/
theorem restrict_insertionSection (φ : Fin (m + 1) →o Fin (n + 1))
    {v : partPoints ω (lowerChain θ ⋙ D.toBase) ⟶ E}
    {v' : partPoints ω (lowerChain (θ.comp φ) ⋙ D.toBase) ⟶ E}
    (hv : partPoints.restrict ω (lowerChain θ ⋙ D.toBase) φ ≫ v = v') :
    partPoints.restrict ω' (lowerChain θ) φ ≫ D.insertionSection hκ θ v s₀ =
      D.insertionSection hκ (θ.comp φ) v' s₀ := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  change (D.insertionSection hκ θ v s₀).app d
    ((partPoints.restrict ω' (lowerChain θ) φ).app d z) = _
  rcases D.mem_kept_or_dropped (θ := θ.comp φ) z with hz | hz
  · refine (D.splitSection_kept (D.restrict_mem_kept hz)).trans
      (Eq.trans ?_ (D.splitSection_kept hz).symm)
    subst hv
    have h := congrArg (· ≫ v) (D.restrict_toBasePoints hκ (lowerChain θ) φ)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) z
  · refine (D.splitSection_dropped (D.restrict_mem_dropped hz)).trans
      (Eq.trans ?_ (D.splitSection_dropped hz).symm)
    refine congrArg (s₀.app d) (Subtype.ext ?_)
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (partPoints.restrict_comp ω' (lowerChain OrderHom.id) φ θ) d) z).symm

variable {T : SSet.{w}} (i : T ⟶ correspondenceFamily ω β p)
  (hi : i ≫ correspondenceFamily.proj ω β p =
    (ι₀ ≫ snd T Δ[1] ≫ chainMap lowerPair) ≫ nerveMap D.toBase)

/-- **The edge that inserts a section at dropped positions**: over the lower stages, from a map
over the source and a section on the points with dropped output. -/
def insertionEdge : T ⊗ Δ[1] ⟶ correspondenceFamily ω' (κ ≫ β) p :=
  toCorrespondenceFamily (snd _ _ ≫ chainMap lowerPair)
    (fun _ x => D.insertionSection hκ (stdSimplex.asOrderHom x.2) (valueOver i hi x.1) s₀)
    (fun _ x => D.isCorrespondenceSection_insertionSection hκ hs₀ hs₁
      (isCorrespondenceSection_valueOver i hi x.1))
    fun _ _ φ x _ => (D.restrict_insertionSection hκ (θ := stdSimplex.asOrderHom x.2)
      φ.unop.toOrderHom
      ((restrict_valueOver i hi φ x.1 rfl).trans (Category.id_comp _))).trans
        (Category.id_comp _).symm

/-- It lies over the lower stages. -/
theorem insertionEdge_proj :
    D.insertionEdge hκ hs₀ hs₁ i hi ≫ correspondenceFamily.proj ω' (κ ≫ β) p =
      snd _ _ ≫ chainMap lowerPair :=
  rfl

/-- Its ends are the pull-backs of the map when the section agrees with it there. -/
theorem insertionEdge_end (j : Fin 2) (e : T ⟶ T ⊗ Δ[1])
    (he : e = lift (𝟙 T) (SSet.const (stdSimplex.obj₀Equiv.symm j)))
    (hl : ∀ d (t : T.obj d) (x : SubOperation D.positions
      (((SSet.const (stdSimplex.obj₀Equiv.symm j) : T ⟶ Δ[1]) ≫ chainMap lowerPair).app d t)),
      D.IsLossless x)
    (hi' : i ≫ correspondenceFamily.proj ω β p =
      ((SSet.const (stdSimplex.obj₀Equiv.symm j) : T ⟶ Δ[1]) ≫ chainMap lowerPair) ≫
        nerveMap D.toBase)
    (hend : ∀ d (t : T.obj d) d'
      (z : (D.droppedPoints (OrderHom.const (Fin (d.unop.len + 1)) j) ω' : SSet.{w}).obj d'),
      (D.toDroppedPair (OrderHom.const (Fin (d.unop.len + 1)) j) ω' ≫ s₀).app d' z =
        (D.toBasePoints hκ (lowerChain (OrderHom.const (Fin (d.unop.len + 1)) j)) ≫
          valueOver i hi' t).app d' z.1) :
    e ≫ D.insertionEdge hκ hs₀ hs₁ i hi =
      D.pullStages hκ (SSet.const (stdSimplex.obj₀Equiv.symm j) ≫ chainMap lowerPair) hl i hi' := by
  subst he
  refine eq_of_valueOver_eq
    (q := SSet.const (stdSimplex.obj₀Equiv.symm j) ≫ chainMap lowerPair)
    (by rw [Category.assoc, insertionEdge_proj, lift_snd_assoc]) (pullStages_proj _ _ _ _ _ _)
    fun d t => ?_
  refine Eq.trans ?_ (D.valueOver_pullStages hκ _ hl i hi' t).symm
  unfold insertionEdge
  refine (valueOver_comp _ (toCorrespondenceFamily_proj _ _ _ _) _ _ t rfl).trans ?_
  refine (Category.id_comp _).trans ((valueOver_toCorrespondenceFamily _ _ _ _ _).trans ?_)
  refine SSet.hom_ext fun d' => ConcreteCategory.hom_ext _ _ fun z => ?_
  rcases D.mem_kept_or_dropped z with hz | hz
  · exact D.splitSection_kept hz
  · exact (D.splitSection_dropped hz).trans (hend d t d' ⟨z, hz⟩)

end InsertionData

end LanglandsTheory
