import Canon.InfinityCat.Elements
import Canon.Lemmas.InfinityCat.CoherentChains
import Mathlib.Order.Hom.WithTopBot

/-!
# Stages at the vertices of a simplex with a new least element

For a simplex with linearly ordered vertices `J`, the stages at a vertex `j` in `WithBot J` are
the pairs of a starting point, a vertex or the new least element, and a path from it to `j`.
They contain both the paths from the new least element to `j` and the stages at `j` in `J`.

## Main definitions

* `InfinityCat.BotStages e j`: the nerve of the ordered set of these stages.
* `InfinityCat.BotStages.comp`, `InfinityCat.BotStages.push`: extension by a chain of paths and
  the action of simplicial operators.
* `InfinityCat.BotStages.ofChain`: a chain of paths from the new least element as stages.
* `InfinityCat.BotStages.vertexStage`: the stage that starts and ends at `j`.
* `InfinityCat.BotStages.support`: the vertices that a chain of stages meets; an operator that
  fixes them fixes the chain.
-/

universe u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet CoherentNerve

namespace InfinityCat

/-- The vertices of a simplex of dimension `e`. -/
abbrev Idx (e : SimplexCategoryᵒᵖ) : Type u :=
  ULift.{u} (Fin (e.unop.len + 1))

/-- The monotone map of vertices that a simplicial operator gives. -/
abbrev idxMap {e e' : SimplexCategoryᵒᵖ} (φ : e ⟶ e') : Idx.{u} e' →o Idx.{u} e :=
  φ.unop.toOrderHom.uliftMap

/-- Stages with the same start and the same path are equal. -/
theorem stage_ext {J : Type u} [LinearOrder J] {j : SimplicialThickening J} {a b : Stage j}
    (h : a.start.as = b.start.as) (hI : a.path.I = b.path.I) : a = b := by
  obtain ⟨⟨r⟩, S⟩ := a
  obtain ⟨⟨r'⟩, S'⟩ := b
  obtain rfl : r = r' := h
  exact congrArg (Sigma.mk _) (SimplicialThickening.Path.ext hI)

/-- The stages at the vertex `j` of a simplex with a new least element. -/
abbrev BotStages (e : SimplexCategoryᵒᵖ) (j : Idx.{u} e) : SSet.{u} :=
  nerve (Stage (SimplicialThickening.mk (↑j : WithBot (Idx.{u} e))))

namespace BotStages

variable {e e' e'' : SimplexCategoryᵒᵖ} {i j : Idx.{u} e} {d d' : SimplexCategoryᵒᵖ}

/-- A chain of stages at `i` followed by a chain of paths from `i` to `j`. -/
noncomputable def comp (v : (BotStages e i).obj d) (w : (Chains i j).obj d) : (BotStages e j).obj d :=
  (Stage.act _ _).app d (v, Chains.push WithBot.coeOrderHom.toOrderHom w)

/-- The extension of chains of stages commutes with the simplicial operators. -/
theorem comp_map (θ : d ⟶ d') (v : (BotStages e i).obj d) (w : (Chains i j).obj d) :
    comp ((BotStages e i).map θ v) ((Chains i j).map θ w) = (BotStages e j).map θ (comp v w) :=
  rfl

/-- The image of a chain of stages under a simplicial operator. -/
def push (φ : e ⟶ e') {k : Idx.{u} e'} (v : (BotStages e' k).obj d) :
    (BotStages e (idxMap φ k)).obj d :=
  (nerveMap (Stage.functor (idxMap φ).withBotMap _)).app d v

/-- The image of a chain of stages commutes with the simplicial operators. -/
theorem push_map (φ : e ⟶ e') {k : Idx.{u} e'} (θ : d ⟶ d') (v : (BotStages e' k).obj d) :
    push φ ((BotStages e' k).map θ v) = (BotStages e _).map θ (push φ v) :=
  rfl

/-- A path from the new least element, as a stage. -/
def pathStage (j : Idx.{u} e) :
    (SimplicialThickening.mk (⊥ : WithBot (Idx.{u} e)) ⟶ SimplicialThickening.mk ↑j) ⥤
      Stage (SimplicialThickening.mk (↑j : WithBot (Idx.{u} e))) where
  obj T := ⟨_, T⟩
  map {T T'} f := homOfLE ⟨le_rfl, fun _ ht _ => f.1.1.1 ht⟩

/-- A chain of paths from the new least element to `j`, as a chain of stages. -/
def ofChain (s : (Chains (⊥ : WithBot (Idx.{u} e)) ↑j).obj d) : (BotStages e j).obj d :=
  (nerveMap (pathStage j)).app d s

/-- Chains of paths become chains of stages compatibly with the simplicial operators. -/
theorem ofChain_map (θ : d ⟶ d') (s : (Chains (⊥ : WithBot (Idx.{u} e)) ↑j).obj d) :
    ofChain ((Chains _ _).map θ s) = (BotStages e j).map θ (ofChain s) :=
  rfl

/-- The constant chain at the stage that starts and ends at `j`. -/
def vertexStage (j : Idx.{u} e) (d : SimplexCategoryᵒᵖ) : (BotStages e j).obj d :=
  (Functor.const _).obj (⟨SimplicialThickening.mk (↑j : WithBot (Idx.{u} e)), 𝟙 _⟩ :
    Stage (SimplicialThickening.mk (↑j : WithBot (Idx.{u} e))))

/-- Chains of stages at one vertex with the same starts and paths are equal. -/
theorem sigma_ext {j' : Idx.{u} e} {v : (BotStages e j).obj d} {v' : (BotStages e j').obj d}
    (hj : j = j') (hstart : ∀ i, (v.obj i).start.as = (v'.obj i).start.as)
    (hI : ∀ i, (v.obj i).path.I = (v'.obj i).path.I) :
    (⟨j, v⟩ : Σ k : Idx.{u} e, (BotStages e k).obj d) = ⟨j', v'⟩ := by
  subst hj
  congr 1
  refine CategoryTheory.Functor.ext (fun i => ?_) fun _ _ _ => Subsingleton.elim _ _
  exact stage_ext (hstart i) (hI i)

/-- The vertices that a chain of stages meets. -/
def support (v : (BotStages e j).obj d) : Set (Idx.{u} e) :=
  {x | ∃ i, (↑x : WithBot (Idx.{u} e)) ∈ (v.obj i).path.I}

theorem mem_support_self (v : (BotStages e j).obj d) : j ∈ support v :=
  ⟨0, (v.obj 0).path.right⟩

theorem le_of_mem_support {v : (BotStages e j).obj d} {x : Idx.{u} e} (h : x ∈ support v) :
    x ≤ j := by
  obtain ⟨i, hi⟩ := h
  exact WithBot.coe_le_coe.1 ((v.obj i).path.le_right _ hi)

theorem support_map_subset (θ : d ⟶ d') (v : (BotStages e j).obj d) :
    support ((BotStages e j).map θ v) ⊆ support v :=
  fun _ ⟨i, hi⟩ => ⟨θ.unop.toOrderHom i, hi⟩

theorem support_subset_support_comp (v : (BotStages e i).obj d) (w : (Chains i j).obj d) :
    support v ⊆ support (comp v w) :=
  fun _ ⟨k, hk⟩ => ⟨k, Or.inl hk⟩

theorem mem_support_comp_right (v : (BotStages e i).obj d) (w : (Chains i j).obj d)
    {k : Fin (d.unop.len + 1)} {x : Idx.{u} e} (hx : x ∈ (w.obj k).I) :
    x ∈ support (comp v w) :=
  ⟨k, Or.inr ⟨x, hx, rfl⟩⟩

theorem image_support_subset (φ : e ⟶ e') {k : Idx.{u} e'} (v : (BotStages e' k).obj d) :
    idxMap φ '' support v ⊆ support (push φ v) := by
  rintro _ ⟨x, ⟨i, hi⟩, rfl⟩
  exact ⟨i, ⟨↑x, hi, rfl⟩⟩

theorem support_push_subset (φ : e ⟶ e') {k : Idx.{u} e'} (v : (BotStages e' k).obj d) :
    support (push φ v) ⊆ idxMap φ '' support v := by
  rintro x ⟨i, y, hy, hyx⟩
  induction y with
  | bot => exact absurd hyx (by exact fun h => WithBot.bot_ne_coe h)
  | coe y => exact ⟨y, ⟨i, hy⟩, WithBot.coe_injective hyx⟩

/-- An operator that fixes the support of a chain of stages fixes the chain. -/
theorem sigma_push_eq (φ : e ⟶ e) (v : (BotStages e j).obj d)
    (h : ∀ x ∈ support v, idxMap φ x = x) :
    (⟨idxMap φ j, push φ v⟩ : Σ k : Idx.{u} e, (BotStages e k).obj d) = ⟨j, v⟩ := by
  have hfix : ∀ i, ∀ y ∈ (v.obj i).path.I, (idxMap φ).withBotMap y = y := by
    intro i y hy
    induction y with
    | bot => rfl
    | coe y => exact congrArg WithBot.some (h y ⟨i, hy⟩)
  refine sigma_ext (h j (mem_support_self v)) (fun i => hfix i _ (v.obj i).path.left) fun i => ?_
  exact (Set.image_congr (hfix i)).trans (Set.image_id' _)

/-- Extension by chains of paths commutes with operators. -/
theorem push_comp (φ : e ⟶ e') {k l : Idx.{u} e'} (v : (BotStages e' k).obj d)
    (w : (Chains k l).obj d) : push φ (comp v w) = comp (push φ v) (Chains.push (idxMap φ) w) := by
  refine eq_of_heq (Sigma.mk.inj_iff.1 (sigma_ext (v := push φ (comp v w))
    (v' := comp (push φ v) (Chains.push (idxMap φ) w)) rfl (fun _ => rfl) fun i => ?_)).2
  change (idxMap φ).withBotMap '' (_ ∪ _) = _ ∪ _
  rw [Set.image_union]
  congr 1
  change _ '' (_ '' (w.obj i).I) = WithBot.coeOrderHom.toOrderHom '' (idxMap φ '' (w.obj i).I)
  rw [Set.image_image, Set.image_image]
  rfl

/-- The images of a chain of stages under two successive operators and under their composite. -/
theorem sigma_push_push (φ : e ⟶ e') (ψ : e' ⟶ e'') {k : Idx.{u} e''}
    (v : (BotStages e'' k).obj d) :
    (⟨idxMap (φ ≫ ψ) k, push (φ ≫ ψ) v⟩ : Σ k : Idx.{u} e, (BotStages e k).obj d) =
      ⟨idxMap φ (idxMap ψ k), push φ (push ψ v)⟩ := by
  have hfun : ∀ y, (idxMap (φ ≫ ψ)).withBotMap y =
      (idxMap.{u} φ).withBotMap ((idxMap ψ).withBotMap y) := fun y => by
    induction y with
    | bot => rfl
    | coe y => rfl
  refine sigma_ext rfl (fun i => hfun _) fun i => ?_
  exact (Set.image_congr fun y _ => hfun y).trans (Set.image_image _ _ _).symm

end BotStages

end InfinityCat
