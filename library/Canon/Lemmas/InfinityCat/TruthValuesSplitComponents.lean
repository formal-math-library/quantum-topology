import Canon.Lemmas.HigherCat.DeltaPowerPullback
import Canon.Lemmas.InfinityCat.TruthValuesSplit

/-!
# The components of a pullback of the truth values along a split functor

If `Φ` splits into `k` copies of `Ψ`, the pullback of the truth values along `Φ` maps to that
along `Ψ` by each component.  These maps are jointly injective and detect coCartesian edges.

## Main definitions and results

* `InfinityCat.PropFam.Split.component`: the map of the component `β`.
* `InfinityCat.PropFam.Split.hom_ext`: maps over the base with the same components are equal.
* `InfinityCat.PropFam.Split.isCoCartesianEdge_iff`: an edge is coCartesian exactly when all its
  components are.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat.PropFam

variable {B : Type u} [Category.{0} B] {Φ Ψ : B ⥤ FinPtd.{u}} {C C₁ : SSet.{u}}
  {t : C ⟶ nerve PropFam.{u}} {r : C ⟶ nerve B} (sq : IsPullback t r proj.{u} (baseMap Φ))
  {t₁ : C₁ ⟶ nerve PropFam.{u}} {r₁ : C₁ ⟶ nerve B}
  (sq₁ : IsPullback t₁ r₁ proj.{u} (baseMap Ψ))

include sq in
/-- The nerve of the pairs maps isomorphically to every pullback of the truth values. -/
theorem isIso_pairMap : IsIso (pairMap sq) := by
  have h₀ := isPullback_nerveMap_pairFam Φ
  have e : pairMap sq = (h₀.isoIsPullback _ _ sq).hom := by
    refine sq.hom_ext ?_ ?_
    · rw [IsPullback.isoIsPullback_hom_fst]
      exact pullMap_comp_fst sq (Pair.forget Φ) (fun x => x.fam) fun f => f.2
    · rw [IsPullback.isoIsPullback_hom_snd]
      exact pairMap_comp_snd sq
  rw [e]
  infer_instance

namespace Split

variable {k : ℕ} (S : Split Φ Ψ k)

/-- The component `β` of a pair. -/
def pairComponent (β : Fin k) : Pair Φ ⥤ Pair Ψ :=
  Pair.lift (Pair.forget Φ) (fun x => S.restr x.fam β) fun {x y} f =>
    (S.forall_imp_iff f.1 x.fam y.fam).1 f.2 β

/-- The map of the component `β` between the pullbacks. -/
noncomputable def component (β : Fin k) : C ⟶ C₁ :=
  (@asIso _ _ _ _ (pairMap sq) (isIso_pairMap sq)).inv ≫ nerveMap (S.pairComponent β) ≫
    pairMap sq₁

/-- The component map on the nerve of pairs. -/
@[reassoc]
theorem pairMap_comp_component (β : Fin k) :
    pairMap sq ≫ S.component sq sq₁ β = nerveMap (S.pairComponent β) ≫ pairMap sq₁ :=
  (@asIso _ _ _ _ (pairMap sq) (isIso_pairMap sq)).hom_inv_id_assoc _

/-- The component maps lie over the base. -/
@[reassoc]
theorem component_comp (β : Fin k) : S.component sq sq₁ β ≫ r₁ = r := by
  have := isIso_pairMap sq
  rw [← cancel_epi (pairMap sq), pairMap_comp_component_assoc, pairMap_comp_snd, pairMap_comp_snd]
  rfl

/-- A component of a map given by families is given by the components of the families. -/
theorem pullMap_comp_component {J : Type u} [Category.{0} J] (G : J ⥤ B)
    (fam : ∀ j, Fin (Φ.obj (G.obj j)).card → Prop)
    (hfam : ∀ {j j' : J} (f : j ⟶ j') (a a'), Φ.map (G.map f) a = some a' → fam j a → fam j' a')
    (β : Fin k) :
    pullMap sq G fam hfam ≫ S.component sq sq₁ β =
      pullMap sq₁ G (fun j => S.restr (fam j) β) fun f =>
        (S.forall_imp_iff (G.map f) _ _).1 (hfam f) β := by
  rw [← nerveMap_lift_comp_pairMap sq, Category.assoc, pairMap_comp_component,
    ← nerveMap_lift_comp_pairMap sq₁]
  rfl

/-- A component of the vertex of a family is the vertex of the component of the family. -/
theorem component_app_pullVertex (β : Fin k) (b : B) (p : Fin (Φ.obj b).card → Prop) :
    (S.component sq sq₁ β).app _ (pullVertex sq b p) = pullVertex sq₁ b (S.restr p β) := by
  rw [← pairMap_app_mk₀ sq ⟨b, p⟩]
  exact (congrArg (fun φ : nerve (Pair Φ) ⟶ C₁ => φ.app (op ⦋0⦌) (ComposableArrows.mk₀ (⟨b, p⟩ : Pair Φ)))
    (S.pairMap_comp_component sq sq₁ β)).trans
      ((congrArg ((pairMap sq₁).app _) (nerveMap_app_mk₀ _ _)).trans (pairMap_app_mk₀ sq₁ _))

/-- A component of the edge of two families is the edge of their components. -/
theorem component_app_pullEdge (β : Fin k) {b b' : B} (f : b ⟶ b')
    (p : Fin (Φ.obj b).card → Prop) (p' : Fin (Φ.obj b').card → Prop)
    (h : ∀ a a', Φ.map f a = some a' → p a → p' a') :
    (S.component sq sq₁ β).app _ (pullEdge sq f p p' h) =
      pullEdge sq₁ f (S.restr p β) (S.restr p' β) ((S.forall_imp_iff f p p').1 h β) := by
  let g : (⟨b, p⟩ : Pair Φ) ⟶ ⟨b', p'⟩ := ⟨f, h⟩
  rw [← pairMap_app_mk₁ sq g]
  exact (congrArg (fun φ : nerve (Pair Φ) ⟶ C₁ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ g))
    (S.pairMap_comp_component sq sq₁ β)).trans
      ((congrArg ((pairMap sq₁).app _) (nerveMap_app_mk₁ _ _)).trans (pairMap_app_mk₁ sq₁ _))

/-- An edge is coCartesian exactly when all its components are. -/
theorem isCoCartesianEdge_iff (e : C _⦋1⦌) :
    IsCoCartesianEdge r e ↔ ∀ β, IsCoCartesianEdge r₁ ((S.component sq sq₁ β).app _ e) := by
  obtain ⟨b, b', f, p, p', h, rfl⟩ := exists_eq_pullEdge sq e
  rw [isCoCartesianEdge_pullEdge_iff, S.forall_push_iff]
  exact forall_congr' fun β => by
    rw [component_app_pullEdge, isCoCartesianEdge_pullEdge_iff]

include sq in
/-- Maps over the base with the same components are equal. -/
theorem hom_ext {K : SSet.{u}} {M M' : K ⟶ C} (h : M ≫ r = M' ≫ r)
    (hc : ∀ β, M ≫ S.component sq sq₁ β = M' ≫ S.component sq sq₁ β) : M = M' := by
  refine pull_hom_ext sq h fun z => ?_
  obtain ⟨b, p, hp⟩ := exists_eq_pullVertex sq (M.app _ z)
  obtain ⟨b', p', hp'⟩ := exists_eq_pullVertex sq (M'.app _ z)
  have hb := congrArg (fun φ : K ⟶ nerve B => φ.app (op ⦋0⦌) z) h
  change r.app _ (M.app _ z) = r.app _ (M'.app _ z) at hb
  rw [hp, hp', snd_pullVertex, snd_pullVertex] at hb
  obtain rfl : b = b' := congrArg (fun s : ComposableArrows B 0 => s.obj 0) hb
  rw [hp, hp']
  refine congrArg (pullVertex sq b) ?_
  rw [← S.join_restr p, ← S.join_restr p']
  refine congrArg S.join (funext fun β => pullVertex_injective sq₁ b ?_)
  rw [← component_app_pullVertex, ← component_app_pullVertex, ← hp, ← hp']
  exact congrArg (fun φ : K ⟶ C₁ => φ.app (op ⦋0⦌) z) (hc β)

end Split

end InfinityCat.PropFam
