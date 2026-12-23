import Canon.Lemmas.InfinityCat.CatElements.ConstantStages
import Canon.Lemmas.InfinityCat.CatElements.StagePairings
import Canon.Lemmas.Quasicategory.NerveArrows

/-!
# The fibre of elements over a vertex whose value is a category

An element over a degenerate simplex consists of compatible maps from the chains of stages to the
value at the vertex.  When that value is the nerve of a category, an arrow between two stages goes
to an arrow that depends on their starts alone, so the element is a simplex of the value.

## Main results

* `FurtherTheory.InfinityCat.app_stageEdge`: the arrows of such a family of maps.
* `FurtherTheory.InfinityCat.fibreInclusion_surjective`: every simplex of the fibre comes from the
  value.
-/

universe v u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite
  CartesianMonoidalCategory SSet
open InfinityCat CoherentNerve

namespace FurtherTheory.InfinityCat

variable {J : Type v} [LinearOrder J] {D : Type v} [SmallCategory D]

/-- An arrow between two stages, as a chain. -/
def stageEdge {j : J} {a b : Stage (SimplicialThickening.mk j)} (h : a ≤ b) :
    (StageChains j).obj (op ⦋1⦌) :=
  ComposableArrows.mk₁ (homOfLE h)

/-- The direct stage from an earlier vertex precedes the stage that starts at its end. -/
theorem short_le_short {r j : J} (h : r ≤ j) :
    (Stage.short r h : Stage (SimplicialThickening.mk j)) ≤ Stage.short j le_rfl :=
  ⟨h, fun _ ht hjt => Or.inr (ht.elim (fun e => le_antisymm (e.le.trans h) hjt) id)⟩

section Arrows

variable {c : ∀ j : J, StageChains j ⟶ nerve D}
  (hc : ∀ (i j : J) (d : SimplexCategoryᵒᵖ) (v : (StageChains i).obj d)
    (w : (Chains i j).obj d), (c j).app d (StageChains.comp v w) = (c i).app d v)

include hc

/-- An arrow between two stages with the same start adds nothing to a further arrow. -/
theorem app_stageEdge_trans {j : J} {a a' b : Stage (SimplicialThickening.mk j)} (h : a ≤ a')
    (hs : a.start = a'.start) (h' : a' ≤ b) :
    (c j).app _ (stageEdge (h.trans h')) = (c j).app _ (stageEdge h') := by
  have thr : StageChains.Through a.start.as (stageEdge h) := fun k => by
    fin_cases k
    · exact a.path.left
    · change a.start.as ∈ a'.path.I
      rw [hs]
      exact a'.path.left
  let t : (StageChains j).obj (op ⦋2⦌) := ComposableArrows.mk₂ (homOfLE h) (homOfLE h')
  have h₂ : (nerve D).δ 2 ((c j).app _ t) = (nerve D).σ 0 ((c a.start.as).app _
      (ComposableArrows.mk₀ (Stage.short a.start.as le_rfl))) := by
    refine (δ_naturality_apply (c j) (n := 1) 2 t).symm.trans ?_
    refine Eq.trans (congrArg ((c j).app _) (?_ : _ = stageEdge h)) ?_
    · exact StageChains.ext (fun k => by fin_cases k <;> rfl) fun k => by fin_cases k <;> rfl
    rw [← StageChains.comp_cutLeft_cutRight thr, hc]
    refine Eq.trans (congrArg ((c _).app _) ?_) (σ_naturality_apply (c _) (n := 0) 0 _)
    have hst : ∀ k, ((StageChains.cutLeft thr).obj k).start.as = a.start.as := fun k => by
      fin_cases k
      · rfl
      · exact congrArg SimplicialThickening.as hs.symm
    refine StageChains.ext hst fun k => Set.ext fun x => ⟨fun hx => Or.inl ?_, fun hx => ?_⟩
    · exact le_antisymm (((StageChains.cutLeft thr).obj k).path.le_right x hx)
        ((hst k).symm.le.trans (((StageChains.cutLeft thr).obj k).path.left_le x hx))
    · obtain rfl : x = a.start.as := hx.elim id id
      exact ((StageChains.cutLeft thr).obj k).path.right
  refine Eq.trans ?_ ((nerve.δ_one_eq_δ_zero_of_δ_two_eq_σ _ _ h₂).trans ?_)
  · refine Eq.trans (congrArg ((c j).app _) ?_) (δ_naturality_apply (c j) (n := 1) 1 t)
    exact StageChains.ext (fun k => by fin_cases k <;> rfl) fun k => by fin_cases k <;> rfl
  · refine Eq.trans (δ_naturality_apply (c j) (n := 1) 0 t).symm (congrArg ((c j).app _) ?_)
    exact StageChains.ext (fun k => by fin_cases k <;> rfl) fun k => by fin_cases k <;> rfl

/-- An arrow between two stages goes to the arrow at their starts. -/
theorem app_stageEdge {j : J} {a b : Stage (SimplicialThickening.mk j)} (h : a ≤ b) :
    (c j).app _ (stageEdge h) = (c b.start.as).app _ (stageEdge (short_le_short h.1)) := by
  have h₁ : a ≤ a.addVertex b.start.as := ⟨le_rfl, fun t ht _ => Or.inl ht⟩
  have h₂ : a.addVertex b.start.as ≤ b := ⟨h.1, fun t ht hbt =>
    ht.elim (fun ht => h.2 t ht hbt) fun ht => ht.1 ▸ b.path.left⟩
  have thr : StageChains.Through b.start.as (stageEdge h₂) := fun k => by
    fin_cases k
    · exact Or.inr ⟨rfl, h.1, b.start_le⟩
    · exact b.path.left
  let a' := (StageChains.cutLeft thr).obj 0
  have h₃ : Stage.short a.start.as h.1 ≤ a' := ⟨le_rfl, fun t ht _ => by
    rcases ht with rfl | rfl
    · exact a'.path.left
    · exact a'.path.right⟩
  have h₄ : a' ≤ Stage.short b.start.as le_rfl := ⟨h.1, fun t ht hbt =>
    Or.inr (le_antisymm (a'.path.le_right t ht) hbt)⟩
  rw [app_stageEdge_trans hc h₁ rfl h₂, ← StageChains.comp_cutLeft_cutRight thr, hc,
    app_stageEdge_trans hc h₃ rfl h₄]
  refine congrArg ((c _).app _) (StageChains.ext (fun k => by fin_cases k <;> rfl) fun k => ?_)
  fin_cases k
  · rfl
  · refine Set.ext fun x =>
      ⟨fun hx => Or.inl (le_antisymm hx.2 (b.path.left_le x hx.1)), fun hx => ?_⟩
    obtain rfl : x = b.start.as := hx.elim id id
    exact ⟨b.path.left, le_rfl⟩

end Arrows

/-- The chain of the stages at the last vertex of a simplex whose paths pass through all later
vertices. -/
def fullChain (e : SimplexCategoryᵒᵖ) : (StageChains (⟨Fin.last _⟩ : Idx.{v} e)).obj e :=
  Monotone.functor
    (f := fun r : Fin (e.unop.len + 1) =>
      (⟨⟨⟨r⟩⟩, { I := Set.Ici ⟨r⟩
                 left := Set.self_mem_Ici
                 right := Fin.le_last r
                 left_le := fun _ h => h
                 le_right := fun k _ => Fin.le_last k.down }⟩ :
        Stage (SimplicialThickening.mk (⟨Fin.last _⟩ : Idx.{v} e))))
    fun _ _ h => ⟨h, fun _ _ h' => h'⟩

/-- A compatible family of maps from the chains of stages to the nerve of a category is a simplex
of that nerve. -/
theorem toStageDiagrams_surjective {X : SSet.{v}} (i : X ≅ nerve D) (e : SimplexCategoryᵒᵖ) :
    Function.Surjective ((toStageDiagrams X).app e) := fun c => by
  let c' : StageDiagram (nerve D) e :=
    ⟨fun j => c.1 j ≫ i.hom, fun j k d v w => congrArg (i.hom.app d) (c.2 j k d v w)⟩
  let x := (c'.1 ⟨Fin.last _⟩).app e (fullChain e)
  have h : (toStageDiagrams (nerve D)).app e x = c' := by
    refine Subtype.ext (funext fun j => ?_)
    have h₁ : ∀ v : (StageChains j) _⦋1⦌, (nerve D).map (startOperator v) x =
        (c'.1 j).app _ v := fun v => by
      obtain ⟨a, b, h, rfl⟩ : ∃ a b, ∃ h : a ≤ b, v = stageEdge h := by
        obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective v
        exact ⟨a, b, leOfHom f, rfl⟩
      refine (NatTrans.naturality_apply (c'.1 _) (startOperator _) (fullChain e)).symm.trans ?_
      have hfull : (StageChains (⟨Fin.last _⟩ : Idx.{v} e)).map
          (startOperator (stageEdge h)) (fullChain e) =
          stageEdge (leOfHom ((fullChain e).map (homOfLE h.1))) :=
        StageChains.ext (fun k => by fin_cases k <;> rfl) fun k => by fin_cases k <;> rfl
      rw [hfull, app_stageEdge c'.2]
      exact (app_stageEdge c'.2 h).symm
    refine nerve.hom_ext_of_edges (fun v => ?_) h₁
    rw [← δ_comp_σ_self'_apply (j := 0) (i := 0) rfl v]
    exact (δ_naturality_apply _ (n := 0) 0 _).trans ((congrArg ((nerve D).δ 0) (h₁ _)).trans
      (δ_naturality_apply _ (n := 0) 0 _).symm)
  refine ⟨i.inv.app e x, StageDiagram.ext' fun d j v => ?_⟩
  refine (NatTrans.naturality_apply i.inv (startOperator v) x).symm.trans
    ((congrArg (fun c : StageDiagram (nerve D) e => i.inv.app d ((c.1 j).app d v)) h).trans ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app i.hom_inv_id d) ((c.1 j).app d v)

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {F : EnrichedFunctor SSet.{v} C SSet.{v}}

/-- An element over a degeneracy of a vertex whose value is a category is a simplex of the
value. -/
theorem exists_ofValue_eq
    (s : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C)
    (i : F.obj (s.obj ⟨⟨0⟩⟩) ≅ nerve D) {d : SimplexCategoryᵒᵖ}
    (c : ElementCone F ((SimplicialThickening.functor
      (d.unop.const ⦋0⦌ 0 ≫ 𝟙 _ : d.unop ⟶ ⦋0⦌).toOrderHom.uliftMap).comp SSet s)) :
    ∃ x, ElementCone.ofValue s x = c := by
  let f := SimplicialThickening.functor
    (d.unop.const ⦋0⦌ 0 ≫ 𝟙 _ : d.unop ⟶ ⦋0⦌).toOrderHom.uliftMap
  have h : ∀ i j, f.map i j ≫ s.map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩ ≫ F.map (s.obj ⟨⟨0⟩⟩) (s.obj ⟨⟨0⟩⟩) =
      toUnit _ ≫ eId SSet (F.obj (s.obj ⟨⟨0⟩⟩)) := fun i j =>
    (congrArg (· ≫ _) (ElementCone.point_hom_eq (f.map i j))).trans
      ((Category.assoc _ _ _).trans (congrArg (toUnit _ ≫ ·)
        ((reassoc_of% (s.map_id ⟨⟨0⟩⟩)) _ |>.trans (F.map_id _))))
  have hact : ∀ i j, Stage.act i j ≫ c.diagram j = fst _ _ ≫ c.diagram i := fun i j =>
    (c.diagram_act i j).trans (congrArg (fun m => (c.diagram i ⊗ₘ m) ≫ evalMap _ _)
      ((Category.assoc _ _ _).trans (h i j)))
  obtain ⟨x, hx⟩ := toStageDiagrams_surjective i d ⟨fun j => c.diagram ⟨j⟩, fun i j e v w =>
    congrArg (fun φ : (StageChains i ⊗ Chains i j : SSet.{v}) ⟶ _ => φ.app e
      (show (StageChains i ⊗ Chains i j : SSet.{v}).obj e from (v, w))) (hact ⟨i⟩ ⟨j⟩)⟩
  exact ⟨x, Subtype.ext (funext fun j => congrArg (fun c : StageDiagram _ d => c.1 j.as) hx)⟩

variable (F) {K : SSet.{v}} (p : SSet.uliftFunctor.{u, v}.obj K ⟶ SimplicialNerve C)

/-- **The fibre over a vertex whose value is a category**: every simplex of it comes from the
value, by the comparison map. -/
theorem fibreInclusion_surjective (k : K _⦋0⦌) (i : elements.value F p k ≅ nerve D)
    (d : SimplexCategoryᵒᵖ) : Function.Surjective ((elements.fibreInclusion F p k).app d) := by
  rintro ⟨⟨b, c⟩, hz⟩
  obtain ⟨g, hg⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hz
  obtain rfl : K.map (d.unop.const ⦋0⦌ 0 ≫ 𝟙 _).op k = b :=
    (congrArg (fun g : d.unop ⟶ ⦋0⦌ => K.map g.op k) (Subsingleton.elim _ _)).trans hg
  have h : p.app d ⟨K.map (d.unop.const ⦋0⦌ 0 ≫ 𝟙 _).op k⟩ =
      (SimplicialNerve C).map (d.unop.const ⦋0⦌ 0 ≫ 𝟙 _).op (p.app _ ⟨k⟩) :=
    NatTrans.naturality_apply p (d.unop.const ⦋0⦌ 0 ≫ 𝟙 _).op ⟨k⟩
  obtain ⟨x, hx⟩ := exists_ofValue_eq (F := F) _ i (h ▸ c)
  exact ⟨x, Subtype.ext (elements.Simplex.ext F p rfl
    ((eqRec_heq _ _).trans ((heq_of_eq hx).trans (eqRec_heq _ _))))⟩

end FurtherTheory.InfinityCat
