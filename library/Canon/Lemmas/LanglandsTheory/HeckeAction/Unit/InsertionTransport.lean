import Canon.InfinityCat.CorrespondenceFibre
import Canon.Lemmas.InfinityCat.CartesianAdjunction
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.InsertionEdge
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.InsertionForget

/-!
# Transports along the map that drops positions

A transport along a map of tuples and a section at the dropped positions compose, over the
stages of the insertion, to a map over the composite, which is a map over the map that drops
these positions.  It has the ends of the transport.

## Main definitions and results

* `LanglandsTheory.InsertionData.forgetStages`: maps over stages as maps over the dropping map.
* `LanglandsTheory.InsertionData.exists_forgetTransport`: the composite transport.
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory LanglandsSpectral

noncomputable section

namespace LanglandsTheory

namespace InsertionStage

/-- Chains of stages with the same stages are equal. -/
theorem chain_ext {n : ℕ} {τ τ' : ComposableArrows InsertionStage.{w} n}
    (h : ∀ i, τ.obj i = τ'.obj i) : τ = τ' :=
  CategoryTheory.Functor.ext h fun _ _ _ => PLift.down_injective (Subsingleton.elim _ _)

/-- The inserted stage and the target. -/
def upperPair : ComposableArrows InsertionStage.{w} 1 :=
  ComposableArrows.mk₁ (X₀ := lower true) (X₁ := target) ⟨by simp [rank]⟩

/-- The source and the target. -/
def longPair : ComposableArrows InsertionStage.{w} 1 :=
  ComposableArrows.mk₁ (X₀ := lower false) (X₁ := target) ⟨by simp [rank]⟩

/-- The three stages. -/
def triangle : ComposableArrows InsertionStage.{w} 2 :=
  ComposableArrows.mk₂ (X₀ := lower false) (X₁ := lower true) (X₂ := target)
    ⟨by simp [rank]⟩ ⟨by simp [rank]⟩

/-- Nothing on the upper stages is the source. -/
theorem upperPair_obj_ne (i : Fin 2) : upperPair.{w}.obj i ≠ lower false := by
  fin_cases i <;> simp [upperPair]

/-- The composite avoids the inserted stage. -/
theorem longPair_obj_ne (i : Fin 2) : longPair.{w}.obj i ≠ lower true := by
  fin_cases i <;> simp [longPair]

/-- The constant map at a stage. -/
def constMap (T : SSet.{w}) (x : InsertionStage.{w}) : T ⟶ nerve InsertionStage.{w} where
  app d := ↾fun _ => constChain x d.unop.len
  naturality _ _ _ := rfl

/-- A constant map followed by a chain is the constant map at the stage there. -/
theorem const_chainMap {T : SSet.{w}} {n : ℕ} (τ : ComposableArrows InsertionStage.{w} n)
    (j : Fin (n + 1)) :
    SSet.const (stdSimplex.obj₀Equiv.symm j) ≫ chainMap τ = constMap T (τ.obj j) :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun t => chain_ext fun (k : Fin (d.unop.len + 1)) =>
    congrArg τ.obj (show stdSimplex.asOrderHom
      ((SSet.const (stdSimplex.obj₀Equiv.symm j) : T ⟶ Δ[n]).app d t) k = j from rfl)

/-- A face of a chain of stages has the stages of the face. -/
theorem map_chainMap {n m : ℕ} {τ : ComposableArrows InsertionStage.{w} n}
    {τ' : ComposableArrows InsertionStage.{w} m} (φ : ⦋m⦌ ⟶ ⦋n⦌)
    (h : ∀ i, τ.obj (φ.toOrderHom i) = τ'.obj i) :
    SSet.stdSimplex.map φ ≫ chainMap τ = chainMap τ' :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun t =>
    chain_ext fun k => h (stdSimplex.asOrderHom t k)

/-- The faces of the triangle of stages. -/
theorem face_triangle {i : Fin 3} {τ' : ComposableArrows InsertionStage.{w} 1}
    (h : ∀ k, triangle.obj (i.succAbove k) = τ'.obj k) :
    SSet.stdSimplex.δ i ≫ chainMap triangle = chainMap τ' :=
  map_chainMap (SimplexCategory.δ i) h

end InsertionStage

namespace InsertionData

open InsertionStage

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} (D : InsertionData π)
  {B E W W' : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {ω' : W' ⟶ nerve (Operation D.positions)} {κ : W' ⟶ W}
  (hκ : κ ≫ ω = ω' ≫ nerveMap D.toBaseOperation)
  (U : D.forgetPoints ω ⟶ W')
  (hU : U ≫ ω' = pullback.fst _ _ ≫ nerveMap D.AvoidsInsertion.ι)
  (hU' : U ≫ κ ≫ β = pullback.snd _ _ ≫ β)

/-- Points of equal chains go to points of equal chains. -/
theorem castChain_fromForgetPoints {n : ℕ} {τ τ' : ComposableArrows InsertionStage.{w} n}
    (e : τ = τ') (hτ : ∀ i, τ.obj i ≠ .lower true) (hτ' : ∀ i, τ'.obj i ≠ .lower true) :
    castChain (congrArg (fun ρ => ρ ⋙ D.toForget) e) ≫ D.fromForgetPoints τ' hτ' U hU =
      D.fromForgetPoints τ hτ U hU ≫ castChain e := by
  subst e
  exact (Category.id_comp _).trans (Category.comp_id _).symm

variable {T T' : SSet.{w}} (q : T ⟶ nerve InsertionStage.{w})
  (hq₀ : ∀ d (t : T.obj d) i, (q.app d t).obj i ≠ .lower true)
  (h : T ⟶ correspondenceFamily ω' (κ ≫ β) p)
  (hq : h ≫ correspondenceFamily.proj ω' (κ ≫ β) p = q)

/-- **A map over stages avoiding the inserted one, along the map that drops positions.** -/
def forgetStages : T ⟶ correspondenceFamily ω β p :=
  toCorrespondenceFamily (q ≫ nerveMap D.toForget)
    (fun d t => D.fromForgetPoints (q.app d t) (hq₀ d t) U hU ≫ valueOver h hq t)
    (fun d t => D.isCorrespondenceSection_fromForgetPoints _ _ U hU hU'
      (isCorrespondenceSection_valueOver h hq t))
    fun d d' θ t e => by
      have e' : (q.app d t).whiskerLeft θ.unop.toOrderHom.monotone.functor =
          q.app d' (T.map θ t) := (NatTrans.naturality_apply q θ t).symm
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ valueOver h hq t)
        (D.restrict_fromForgetPoints (q.app d t) (hq₀ d t) U hU θ.unop.toOrderHom)).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (D.fromForgetPoints _ _ U hU ≫ ·) (restrict_valueOver h hq θ t e')).trans ?_
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ valueOver h hq (T.map θ t))
        (D.castChain_fromForgetPoints U hU e' _ _).symm).trans (Category.assoc _ _ _))

/-- It lies over the map that drops positions. -/
theorem forgetStages_proj :
    D.forgetStages U hU hU' q hq₀ h hq ≫ correspondenceFamily.proj ω β p =
      q ≫ nerveMap D.toForget :=
  rfl

/-- Its sections are the pulled back ones. -/
theorem valueOver_forgetStages {d : SimplexCategoryᵒᵖ} (t : T.obj d) :
    valueOver (D.forgetStages U hU hU' q hq₀ h hq) (D.forgetStages_proj U hU hU' q hq₀ h hq) t =
      D.fromForgetPoints (q.app d t) (hq₀ d t) U hU ≫ valueOver h hq t :=
  Category.id_comp _

/-- A map into such a map is that of the composite. -/
theorem comp_forgetStages (g : T' ⟶ T) (h' : T' ⟶ correspondenceFamily ω' (κ ≫ β) p)
    (hh' : g ≫ h = h') (hq' : h' ≫ correspondenceFamily.proj ω' (κ ≫ β) p = g ≫ q) :
    g ≫ D.forgetStages U hU hU' q hq₀ h hq =
      D.forgetStages U hU hU' (g ≫ q) (fun d t => hq₀ d (g.app d t)) h' hq' := by
  subst hh'
  refine eq_of_valueOver_eq (q := (g ≫ q) ≫ nerveMap D.toForget)
    (by rw [Category.assoc, forgetStages_proj, Category.assoc]) (forgetStages_proj _ _ _ _ _ _ _ _)
    fun d t => ?_
  refine (valueOver_comp _ (D.forgetStages_proj U hU hU' q hq₀ h hq) g _ t rfl).trans ?_
  refine (Category.id_comp _).trans ?_
  refine (D.valueOver_forgetStages U hU hU' q hq₀ h hq _).trans (Eq.trans ?_
    (D.valueOver_forgetStages U hU hU' (g ≫ q) (fun d t => hq₀ d (g.app d t)) _ hq' t).symm)
  exact congrArg (D.fromForgetPoints _ _ U hU ≫ ·)
    ((valueOver_comp h hq g hq' t rfl).trans (Category.id_comp _)).symm

omit U hU hU' q hq₀ h hq in
/-- Pull-backs along equal maps of stages are equal. -/
theorem pullStages_congr {q q' : T ⟶ nerve InsertionStage.{w}} (e : q = q') {hl hl'}
    {h h' : T ⟶ correspondenceFamily ω β p} (e' : h = h') {hq hq'} :
    D.pullStages hκ q hl h hq = D.pullStages hκ q' hl' h' hq' := by
  subst e e'
  rfl

/-- A map dropping positions only depends on the map of stages and the map. -/
theorem forgetStages_congr {q q' : T ⟶ nerve InsertionStage.{w}} (e : q = q') {hq₀ hq₀'}
    {h h' : T ⟶ correspondenceFamily ω' (κ ≫ β) p} (e' : h = h') {hq hq'} :
    D.forgetStages U hU hU' q hq₀ h hq = D.forgetStages U hU hU' q' hq₀' h' hq' := by
  subst e e'
  rfl

variable (hUκ : ∀ (d : SimplexCategoryᵒᵖ) (z : (D.forgetPoints ω).obj d),
  (∀ k, (((pullback.fst _ _ : D.forgetPoints ω ⟶ _).app d z).obj k).obj.src =
    (((pullback.fst _ _ : D.forgetPoints ω ⟶ _).app d z).obj k).obj.tgt) →
  κ.app d (U.app d z) = (pullback.snd _ _ : D.forgetPoints ω ⟶ W).app d z)

omit q hq₀ h hq in
include hUκ in
/-- Over a constant stage both pull-backs undo each other on the points. -/
theorem fromForgetPoints_toBasePoints (x : InsertionStage.{w}) (hx : x ≠ .lower true) (n : ℕ) :
    HEq (D.fromForgetPoints (constChain x n) (fun _ => hx) U hU ≫
      D.toBasePoints hκ (constChain x n)) (𝟙 (partPoints ω (constChain x n ⋙ D.toForget))) := by
  have hx' : constChain x n ⋙ D.toForget = constChain x n ⋙ D.toBase := by
    rcases x with _ | _ <;> rfl
  have main : ∀ (d : SimplexCategoryᵒᵖ)
      (z : (partPoints ω (constChain x n ⋙ D.toForget)).obj d),
      κ.app d (U.app d ((D.toForgetPoints (constChain x n) (fun _ => hx)).app d z)) =
        (pullback.snd (nerveMap (SubOperation.toOperation _)) ω).app d z := fun d z => by
    have hf := ConcreteCategory.congr_hom (NatTrans.congr_app
      (D.toForgetPoints_fst (constChain x n) (fun _ => hx) (ω := ω)) d) z
    rw [NatTrans.comp_app_apply] at hf
    refine (hUκ d _ fun k => ?_).trans ?_
    · rw [hf]
      rfl
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (show D.toForgetPoints (constChain x n) (fun _ => hx) ≫ pullback.snd _ ω =
          pullback.snd (nerveMap (SubOperation.toOperation _)) ω from pullback.lift_snd _ _ _) d) z
  rcases x with _ | _
  all_goals
    refine heq_of_eq (pullback.hom_ext (f := nerveMap (SubOperation.toOperation _)) (g := ω) ?_ ?_)
    · refine (Category.assoc _ _ _).trans ((congrArg (D.fromForgetPoints _ _ U hU ≫ ·)
        (D.toBasePoints_fst hκ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap (D.toBaseParts _))
        (D.fromForgetPoints_fst _ _ U hU)).trans ?_)
      exact (Category.assoc _ _ _).trans (Category.comp_id _) |>.trans (Category.id_comp _).symm
    · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
      refine Eq.trans ?_ (main d z)
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app
        (show D.toBasePoints hκ _ ≫ pullback.snd _ ω = _ from pullback.lift_snd _ _ _) d)
          ((D.fromForgetPoints _ (fun _ => hx) U hU).app d z)
      refine e.trans (congrArg (κ.app d) ?_)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (show D.fromForgetPoints _ (fun _ => hx) U hU ≫ pullback.snd _ ω' = _ from
          pullback.lift_snd _ _ _) d) z

omit q hq₀ h hq hUκ in
/-- Constant chains of stages lose nothing. -/
theorem isLossless_constMap (x : InsertionStage.{w}) (d : SimplexCategoryᵒᵖ) (t : T.obj d)
    (y : SubOperation D.positions ((constMap T x).app d t)) : D.IsLossless y := by
  refine Finset.ext fun a => SubOperation.mem_leaves.trans
    (Iff.trans ?_ (SubOperation.mem_leaves (x := y)).symm)
  exact iff_of_eq (congrArg (fun u : Fin _ → Option _ => u a = some y.root)
    ((D.toBase.map_id x ▸ π.map_id _).trans (D.positions.map_id x).symm :
      π.map (D.toBase.map (𝟙 x)) = D.positions.map (𝟙 x)))

omit q hq₀ h hq in
include hUκ in
/-- **Over a constant stage a map pulled back to stages drops nothing.** -/
theorem forgetStages_pullStages (x : InsertionStage.{w}) (hx : x ≠ .lower true)
    (h : T ⟶ correspondenceFamily ω β p)
    (hq : h ≫ correspondenceFamily.proj ω β p = constMap T x ≫ nerveMap D.toBase) :
    D.forgetStages U hU hU' (constMap T x) (fun _ _ _ => hx)
      (D.pullStages hκ (constMap T x) (D.isLossless_constMap x) h hq) (pullStages_proj _ _ _ _ _ _) =
        h := by
  have hcast : constMap T x ≫ nerveMap D.toBase = constMap T x ≫ nerveMap D.toForget := by
    rcases x with _ | _ <;> rfl
  refine eq_of_valueOver_eq (forgetStages_proj _ _ _ _ _ _ _ _) (hq.trans hcast) fun d t => ?_
  refine (D.valueOver_forgetStages U hU hU' _ _ _ _ t).trans ?_
  refine (congrArg (D.fromForgetPoints _ _ U hU ≫ ·)
    (D.valueOver_pullStages hκ (constMap T x) (D.isLossless_constMap x) h hq t)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  have e := D.fromForgetPoints_toBasePoints hκ U hU hUκ x hx d.unop.len
  rcases x with _ | _
  all_goals exact (congrArg (· ≫ valueOver h hq t) (eq_of_heq e)).trans (Category.id_comp _)

variable {s₀ : (D.droppedPoints OrderHom.id ω' : SSet.{w}) ⟶ E}
  (hs₀ : s₀ ≫ p = (D.droppedPoints OrderHom.id ω').ι ≫ partPoints.base ω' (κ ≫ β) _)
  (hs₁ : ∀ e : (D.droppedPoints OrderHom.id ω' : SSet.{w}) _⦋1⦌,
    e.1 ∈ levelEdges ω' (lowerChain OrderHom.id) → IsCoCartesianEdge p (s₀.app _ e))

omit q hq₀ h hq in
include hUκ in
/-- **The composite transport**: a transport `h` of the map `i` along the map that keeps all
positions and a section at the dropped positions that agrees with `i` at both ends compose to a
map over the stages whose long edge gives a map over the map that drops positions with the ends
of `h`. -/
theorem exists_forgetTransport [InnerFibration (correspondenceFamily.proj ω' (κ ≫ β) p)]
    (i : T ⟶ correspondenceFamily ω β p)
    (hi : i ≫ correspondenceFamily.proj ω β p =
      (ι₀ ≫ snd T Δ[1] ≫ chainMap lowerPair) ≫ nerveMap D.toBase)
    (hi' : ∀ j : Fin 2, i ≫ correspondenceFamily.proj ω β p =
      ((SSet.const (stdSimplex.obj₀Equiv.symm j) : T ⟶ Δ[1]) ≫ chainMap lowerPair) ≫
        nerveMap D.toBase)
    (hend : ∀ (j : Fin 2) d (t : T.obj d) d'
      (z : (D.droppedPoints (OrderHom.const (Fin (d.unop.len + 1)) j) ω' : SSet.{w}).obj d'),
      (D.toDroppedPair (OrderHom.const (Fin (d.unop.len + 1)) j) ω' ≫ s₀).app d' z =
        (D.toBasePoints hκ (lowerChain (OrderHom.const (Fin (d.unop.len + 1)) j)) ≫
          valueOver i (hi' j) t).app d' z.1)
    (h : T ⊗ Δ[1] ⟶ correspondenceFamily ω β p)
    (hh : h ≫ correspondenceFamily.proj ω β p =
      (snd T Δ[1] ≫ chainMap upperPair) ≫ nerveMap D.toBase)
    (h₀ : ι₀ ≫ h = i) :
    ∃ (σ : T ⊗ Δ[2] ⟶ correspondenceFamily ω' (κ ≫ β) p)
      (hL : (T ◁ stdSimplex.δ 1 ≫ σ) ≫ correspondenceFamily.proj ω' (κ ≫ β) p =
        snd T Δ[1] ≫ chainMap longPair),
      σ ≫ correspondenceFamily.proj ω' (κ ≫ β) p = snd T Δ[2] ≫ chainMap triangle ∧
      T ◁ stdSimplex.δ 2 ≫ σ = D.insertionEdge hκ hs₀ hs₁ i hi ∧
      T ◁ stdSimplex.δ 0 ≫ σ = D.pullStages hκ (snd T Δ[1] ≫ chainMap upperPair)
        (fun _ _ _ => D.isLossless_of_ne (upperPair_obj_ne _)) h hh ∧
      ι₀ ≫ D.forgetStages U hU hU' (snd T Δ[1] ≫ chainMap longPair)
        (fun _ _ _ => longPair_obj_ne _) (T ◁ stdSimplex.δ 1 ≫ σ) hL = i ∧
      ι₁ ≫ D.forgetStages U hU hU' (snd T Δ[1] ≫ chainMap longPair)
        (fun _ _ _ => longPair_obj_ne _) (T ◁ stdSimplex.δ 1 ≫ σ) hL = ι₁ ≫ h := by
  let a := D.insertionEdge hκ hs₀ hs₁ i hi
  let b := D.pullStages hκ (snd T Δ[1] ≫ chainMap upperPair)
    (fun _ _ _ => D.isLossless_of_ne (upperPair_obj_ne _)) h hh
  have hc : ∀ (j : Fin 2), (SSet.const (stdSimplex.obj₀Equiv.symm j) : T ⟶ Δ[1]) ≫
      chainMap lowerPair = constMap T (lowerPair.obj j) := const_chainMap _
  have hu : ∀ (j : Fin 2), (SSet.const (stdSimplex.obj₀Equiv.symm j) : T ⟶ Δ[1]) ≫
      chainMap upperPair = constMap T (upperPair.obj j) := const_chainMap _
  have ha : ∀ (j : Fin 2) (e : T ⟶ T ⊗ Δ[1])
      (_ : e = lift (𝟙 T) (SSet.const (stdSimplex.obj₀Equiv.symm j))),
      e ≫ a = D.pullStages hκ (constMap T (lowerPair.obj j))
        (D.isLossless_constMap (lowerPair.obj j)) i ((hi' j).trans (by rw [hc])) := fun j e he => by
    refine (D.insertionEdge_end hκ hs₀ hs₁ i hi j e he (fun d t => ?_) (hi' j) (hend j)).trans
      (D.pullStages_congr hκ (hc j) rfl)
    rw [hc]
    exact D.isLossless_constMap _ d t
  have hι₀ : (ι₀ : T ⟶ T ⊗ Δ[1]) = lift (𝟙 T) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := rfl
  have hι₁ : (ι₁ : T ⟶ T ⊗ Δ[1]) = lift (𝟙 T) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := rfl
  have hab : ι₁ ≫ a = ι₀ ≫ b := by
    refine (ha 1 _ hι₁).trans (Eq.symm ((D.comp_pullStages hκ _ _ h hh ι₀ i h₀ ?_).trans ?_))
    · rw [← h₀]
      simp only [Category.assoc, hh]
    · exact D.pullStages_congr hκ ((lift_snd_assoc _ _ _).trans (hu 0)) rfl
  have hτa : T ◁ stdSimplex.δ 2 ≫ snd T Δ[2] ≫ chainMap triangle =
      a ≫ correspondenceFamily.proj ω' (κ ≫ β) p := by
    rw [whiskerLeft_snd_assoc, D.insertionEdge_proj]
    exact congrArg (snd T Δ[1] ≫ ·) (face_triangle fun k => by fin_cases k <;> rfl)
  have hτb : T ◁ stdSimplex.δ 0 ≫ snd T Δ[2] ≫ chainMap triangle =
      b ≫ correspondenceFamily.proj ω' (κ ≫ β) p := by
    rw [whiskerLeft_snd_assoc, D.pullStages_proj]
    exact congrArg (snd T Δ[1] ≫ ·) (face_triangle fun k => by fin_cases k <;> rfl)
  obtain ⟨σ, -, hσa, hσb, hσ⟩ := exists_triangle_family
    (p := correspondenceFamily.proj ω' (κ ≫ β) p) (⊥ : T.Subcomplex) a b hab
    (snd T Δ[2] ≫ chainMap triangle) hτa hτb
    (fst _ _ ≫ Subcomplex.isInitialBot.to (correspondenceFamily ω' (κ ≫ β) p))
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim)
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim)
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim)
  have hL : (T ◁ stdSimplex.δ 1 ≫ σ) ≫ correspondenceFamily.proj ω' (κ ≫ β) p =
      snd T Δ[1] ≫ chainMap longPair := by
    rw [Category.assoc, hσ, whiskerLeft_snd_assoc]
    exact congrArg (snd T Δ[1] ≫ ·) (face_triangle fun k => by fin_cases k <;> rfl)
  have hend₀ : (ι₀ : T ⟶ T ⊗ Δ[1]) ≫ T ◁ stdSimplex.δ 1 = ι₀ ≫ T ◁ stdSimplex.δ 2 := by
    rw [hι₀, lift_whiskerLeft, lift_whiskerLeft, SSet.const_comp, SSet.const_comp]
    exact congrArg (fun v => lift (𝟙 T) (SSet.const v))
      (SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl)
  have hend₁ : (ι₁ : T ⟶ T ⊗ Δ[1]) ≫ T ◁ stdSimplex.δ 1 = ι₁ ≫ T ◁ stdSimplex.δ 0 := by
    rw [hι₁, lift_whiskerLeft, lift_whiskerLeft, SSet.const_comp, SSet.const_comp]
    exact congrArg (fun v => lift (𝟙 T) (SSet.const v))
      (SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl)
  refine ⟨σ, hL, hσ, hσa, hσb, ?_, ?_⟩
  · have hl : ι₀ ≫ T ◁ stdSimplex.δ 1 ≫ σ = D.pullStages hκ (constMap T (lower false))
        (D.isLossless_constMap _) i ((hi' 0).trans (by rw [hc]; rfl)) := by
      rw [reassoc_of% hend₀, hσa]
      exact ha 0 _ hι₀
    refine (D.comp_forgetStages U hU hU' _ _ _ hL ι₀ _ hl ?_).trans ?_
    · rw [pullStages_proj]
      exact ((lift_snd_assoc _ _ _).trans (const_chainMap longPair 0)).symm
    · refine (D.forgetStages_congr U hU hU' (q' := constMap T (lower false))
        (hq₀' := fun _ _ _ => longPair_obj_ne 0) ((lift_snd_assoc _ _ _).trans
          (const_chainMap longPair 0)) rfl (hq' := pullStages_proj _ _ _ _ _ _)).trans ?_
      exact D.forgetStages_pullStages hκ U hU hU' hUκ (lower false) (by simp) i
        ((hi' 0).trans (by rw [hc]; rfl))
  · have hq₁ : (ι₁ ≫ h) ≫ correspondenceFamily.proj ω β p =
        constMap T InsertionStage.target ≫ nerveMap D.toBase := by
      rw [Category.assoc, hh, ← Category.assoc ι₁]
      exact congrArg (· ≫ nerveMap D.toBase)
        ((lift_snd_assoc _ _ _).trans (const_chainMap upperPair 1))
    have hl : ι₁ ≫ T ◁ stdSimplex.δ 1 ≫ σ = D.pullStages hκ (constMap T InsertionStage.target)
        (D.isLossless_constMap _) (ι₁ ≫ h) hq₁ := by
      rw [reassoc_of% hend₁, hσb]
      refine (D.comp_pullStages hκ _ _ h hh ι₁ _ rfl ?_).trans
        (D.pullStages_congr hκ ((lift_snd_assoc _ _ _).trans (const_chainMap upperPair 1)) rfl)
      simp only [Category.assoc, hh]
    refine (D.comp_forgetStages U hU hU' _ _ _ hL ι₁ _ hl ?_).trans ?_
    · rw [pullStages_proj]
      exact ((lift_snd_assoc _ _ _).trans (const_chainMap longPair 1)).symm
    · refine (D.forgetStages_congr U hU hU' (q' := constMap T InsertionStage.target)
        (hq₀' := fun _ _ _ => longPair_obj_ne 1) ((lift_snd_assoc _ _ _).trans
          (const_chainMap longPair 1)) rfl (hq' := pullStages_proj _ _ _ _ _ _)).trans ?_
      exact D.forgetStages_pullStages hκ U hU hU' hUκ InsertionStage.target (by simp) _ hq₁

end InsertionData

end LanglandsTheory
