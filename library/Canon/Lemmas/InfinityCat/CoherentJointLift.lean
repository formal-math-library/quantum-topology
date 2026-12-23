/-
Lifting horns of coherent nerves along jointly injective simplicial functors.
-/
import Canon.Lemmas.InfinityCat.CoherentRelative

/-!
# Lifting horns along jointly injective simplicial functors

Let simplicial functors `G a` be jointly injective on simplices of mapping objects, and consider
the simplices of their targets with a property `Q a`.  Suppose that whether a family of such
simplices lifts is decided by any of its restrictions, and that the first of two composable
families lifts when the second and the composite do.  Then a horn with a missing face other than
the first, over simplices of the coherent nerves whose values have the properties, has a filler
over them; in dimension one this asks that morphisms into the image of an object lift.

## Main results

* `CoherentNerve.exists_horn_fill_of_lifts`
* `CoherentNerve.exists_edge_lift_of_lifts`
-/

universe v u w

open CategoryTheory Simplicial SimplicialCategory Opposite SSet

namespace CoherentNerve

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D] {A : Type w} (G : A → EnrichedFunctor SSet.{v} C D)

/-- A family of simplices between the images of two objects lifts to one between the objects. -/
def Lifts {X Y : C} {d : SimplexCategoryᵒᵖ}
    (g : ∀ a, (sHom ((G a).obj X) ((G a).obj Y)).obj d) : Prop :=
  ∃ p, ∀ a, ((G a).map X Y).app d p = g a

variable {G}

/-- Restrictions of lifting families lift. -/
theorem Lifts.map {X Y : C} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    {g : ∀ a, (sHom ((G a).obj X) ((G a).obj Y)).obj d} (h : Lifts G g) :
    Lifts G fun a => (sHom ((G a).obj X) ((G a).obj Y)).map θ (g a) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨(sHom X Y).map θ p, fun a =>
    (NatTrans.naturality_apply ((G a).map X Y) θ p).trans (congrArg _ (hp a))⟩

/-- Composites of lifting families lift. -/
theorem Lifts.sComp {X Y Z : C} {d : SimplexCategoryᵒᵖ}
    {g : ∀ a, (sHom ((G a).obj X) ((G a).obj Y)).obj d}
    {g' : ∀ a, (sHom ((G a).obj Y) ((G a).obj Z)).obj d} (h : Lifts G g) (h' : Lifts G g') :
    Lifts G fun a => CoherentNerve.sComp (g a) (g' a) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨p', hp'⟩ := h'
  exact ⟨CoherentNerve.sComp p p', fun a => by rw [map_app_sComp, hp, hp']⟩

/-- Equal families lift together. -/
theorem Lifts.congr {X Y : C} {d : SimplexCategoryᵒᵖ}
    {g g' : ∀ a, (sHom ((G a).obj X) ((G a).obj Y)).obj d} (h : Lifts G g) (e : ∀ a, g a = g' a) :
    Lifts G g' :=
  funext e ▸ h

variable {J : Type v} [LinearOrder J]

section Paths

variable {obj : J → C} (T : ∀ a, Diagram fun x => (G a).obj (obj x))
  (Q : ∀ (a : A) (X Y : D) (d : SimplexCategoryᵒᵖ), (sHom X Y).obj d → Prop)
  (hQ : ∀ a b c d s, Q a _ _ d ((T a).app b c d s))
  (hmap : ∀ (X Y : C) (d d' : SimplexCategoryᵒᵖ) (θ : d ⟶ d')
    (g : ∀ a, (sHom ((G a).obj X) ((G a).obj Y)).obj d), (∀ a, Q a _ _ d (g a)) →
      Lifts G (fun a => (sHom ((G a).obj X) ((G a).obj Y)).map θ (g a)) → Lifts G g)

include hQ hmap

/-- A path gives a lifting family exactly when the path without intermediate element does. -/
theorem lifts_app_edge_iff {b c : J} (hbc : b ≤ c) (u : (Chains b c).obj (op ⦋0⦌)) :
    (Lifts G fun a => (T a).app b c (op ⦋0⦌) (Chains.edge b c hbc _)) ↔
      Lifts G fun a => (T a).app b c _ u := by
  let w : (Chains b c).obj (op ⦋1⦌) :=
    ComposableArrows.mk₁ (X₀ := edgePath b c hbc)
      (X₁ := (u : ComposableArrows _ 0).obj 0) ⟨⟨⟨fun x hx => by
        rcases hx with rfl | rfl
        · exact ((u : ComposableArrows _ 0).obj 0).left
        · exact ((u : ComposableArrows _ 0).obj 0).right⟩⟩⟩
  have hv : ∀ i : Fin 2, (Chains b c).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op w =
      if i = 0 then Chains.edge b c hbc _ else u := by
    intro i
    refine Chains.ext fun l => ?_
    obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
    fin_cases i <;> rfl
  have key : ∀ i : Fin 2, (Lifts G fun a => (T a).app b c _ w) ↔
      Lifts G fun a => (T a).app b c _ (if i = 0 then Chains.edge b c hbc _ else u) := fun i =>
    ⟨fun h => (h.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).congr fun a => by
      rw [← (T a).app_map, hv],
     fun h => hmap _ _ _ _ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op _ (fun a => hQ a b c _ w)
      (h.congr fun a => by rw [← (T a).app_map, hv])⟩
  exact (key 0).symm.trans (key 1)

/-- All chains between two elements give lifting families when the path without intermediate
element does. -/
theorem lifts_app_of_edge {b c : J} (hbc : b ≤ c)
    (h : Lifts G fun a => (T a).app b c (op ⦋0⦌) (Chains.edge b c hbc _))
    (d : SimplexCategoryᵒᵖ) (s : (Chains b c).obj d) : Lifts G fun a => (T a).app b c d s :=
  hmap _ _ d _ (SimplexCategory.const ⦋0⦌ d.unop 0).op _ (fun a => hQ a b c d s)
    (((lifts_app_edge_iff T Q hQ hmap hbc _).1 h).congr fun a => (T a).app_map b c _ s)

end Paths

/-- A partial diagram on the chains avoiding some element other than `k` over diagrams with the
properties gives lifting families everywhere, for `k` not the first element. -/
theorem lifts_app_of_hornDiagram {n : ℕ} {k : Fin (n + 3)} (hk : 0 < k)
    {obj : ULift.{v} (Fin (n + 3)) → C} (P : HornDiagram (ULift.up k) obj)
    (T : ∀ a, Diagram fun x => (G a).obj (obj x))
    (hPT : ∀ a b c d s e (he : e ≠ ULift.up k) (h : s ∈ (Chains.avoid e b c).obj d),
      ((G a).map (obj b) (obj c)).app d (P.app b c d s e he h) = (T a).app b c d s)
    (Q : ∀ (a : A) (X Y : D) (d : SimplexCategoryᵒᵖ), (sHom X Y).obj d → Prop)
    (hQ : ∀ a b c d s, Q a _ _ d ((T a).app b c d s))
    (hmap : ∀ (X Y : C) (d d' : SimplexCategoryᵒᵖ) (θ : d ⟶ d')
      (g : ∀ a, (sHom ((G a).obj X) ((G a).obj Y)).obj d), (∀ a, Q a _ _ d (g a)) →
        Lifts G (fun a => (sHom ((G a).obj X) ((G a).obj Y)).map θ (g a)) → Lifts G g)
    (hcancel : ∀ (X Y Z : C) (d : SimplexCategoryᵒᵖ)
      (g : ∀ a, (sHom ((G a).obj X) ((G a).obj Y)).obj d)
      (g' : ∀ a, (sHom ((G a).obj Y) ((G a).obj Z)).obj d), (∀ a, Q a _ _ d (g a)) →
        (∀ a, Q a _ _ d (g' a)) → Lifts G g' → Lifts G (fun a => sComp (g a) (g' a)) → Lifts G g)
    (b c : ULift.{v} (Fin (n + 3))) (d : SimplexCategoryᵒᵖ) (s : (Chains b c).obj d) :
    Lifts G fun a => (T a).app b c d s := by
  have hbc := Chains.le_of_chain s
  rcases eq_or_lt_of_le hbc with rfl | hlt
  · obtain rfl := Chains.eq_id s
    exact ⟨sId (obj b) d, fun a => by
      refine Eq.trans ?_ ((T a).app_id b d).symm
      exact congrArg (fun φ => φ.app d PUnit.unit) ((G a).map_id (obj b))⟩
  refine lifts_app_of_edge T Q hQ hmap hbc ?_ d s
  have havoid : ∀ (x y : ULift.{v} (Fin (n + 3))) (hxy : x ≤ y) (e : ULift.{v} (Fin (n + 3))),
      e ≠ ULift.up k → e ≠ x → e ≠ y →
        Lifts G fun a => (T a).app x y (op ⦋0⦌) (Chains.edge x y hxy _) := by
    intro x y hxy e he hex hey
    have hmem : Chains.edge x y hxy (op ⦋0⦌) ∈ (Chains.avoid e x y).obj _ :=
      fun i hi => hi.elim hex hey
    exact ⟨_, fun a => hPT a x y _ _ e he hmem⟩
  by_cases h : ∃ e, e ≠ ULift.up k ∧ e ≠ b ∧ e ≠ c
  · obtain ⟨e, he₁, he₂, he₃⟩ := h
    exact havoid b c hbc e he₁ he₂ he₃
  push_neg at h
  have hkb : b ≠ ULift.up k := by
    rintro rfl
    have h0 := h (ULift.up 0) (fun e => hk.ne (congrArg ULift.down e))
      (fun e => hk.ne (congrArg ULift.down e))
    subst h0
    exact absurd hlt (not_lt.2 (Fin.zero_le k))
  have hkc : c ≠ ULift.up k := by
    rintro rfl
    obtain ⟨x, hx⟩ : ∃ x : Fin (n + 3), x ≠ b.down ∧ x ≠ k := by
      simpa using Finset.exists_mem_notMem_of_card_lt_card
        (s := ({b.down, k} : Finset (Fin (n + 3)))) (t := Finset.univ)
        (lt_of_le_of_lt Finset.card_le_two (by simp))
    have := h (ULift.up x) (fun e => hx.2 (congrArg ULift.down e))
      (fun e => hx.1 (congrArg ULift.down e))
    exact hx.2 (congrArg ULift.down this)
  rcases lt_or_gt_of_ne (Ne.symm hkc : ULift.up k ≠ c) with hkc' | hkc'
  · have hbk : b ≤ ULift.up k := by
      by_contra hbk
      have h0 := h (ULift.up 0) (fun e => hk.ne (congrArg ULift.down e)) fun e => hbk (by
        rw [← e]
        exact Fin.zero_le k)
      exact absurd (h0 ▸ hlt) (not_lt.2 (Fin.zero_le _))
    have hp : Lifts G fun a => (T a).app b c (op ⦋0⦌)
        (Chains.comp (Chains.edge b (ULift.up k) hbk _) (Chains.edge (ULift.up k) c hkc'.le _)) := by
      exact ((havoid b _ hbk c hkc hlt.ne' hkc).sComp
        (havoid _ c hkc'.le b hkb hkb hlt.ne)).congr fun a => ((T a).app_comp _ _ _ _ _ _).symm
    exact (lifts_app_edge_iff T Q hQ hmap hbc _).2 hp
  · refine hcancel _ _ (obj (ULift.up k)) _ _
      (fun a => (T a).app c (ULift.up k) _ (Chains.edge c _ hkc'.le _))
      (fun a => hQ a _ _ _ _) (fun a => hQ a _ _ _ _)
      (havoid c _ hkc'.le b hkb hlt.ne hkb) ?_
    exact (lifts_app_of_edge T Q hQ hmap (hbc.trans hkc'.le)
      (havoid b _ (hbc.trans hkc'.le) c hkc hlt.ne' hkc) _ _).congr fun a =>
        (T a).app_comp _ _ _ _ _ _

/-- A horn of dimension at least two with a missing face other than the first fills over
simplices with the properties, when the functors are jointly injective and lifting is decided by
restrictions and cancels on the left. -/
theorem exists_horn_fill_of_lifts {n : ℕ} {k : Fin (n + 3)} (hk : 0 < k)
    (hinj : ∀ (X Y : C) (d : SimplexCategoryᵒᵖ) (p q : (sHom X Y).obj d),
      (∀ a, ((G a).map X Y).app d p = ((G a).map X Y).app d q) → p = q)
    (Q : ∀ (a : A) (X Y : D) (d : SimplexCategoryᵒᵖ), (sHom X Y).obj d → Prop)
    (hmap : ∀ (X Y : C) (d d' : SimplexCategoryᵒᵖ) (θ : d ⟶ d')
      (g : ∀ a, (sHom ((G a).obj X) ((G a).obj Y)).obj d), (∀ a, Q a _ _ d (g a)) →
        Lifts G (fun a => (sHom ((G a).obj X) ((G a).obj Y)).map θ (g a)) → Lifts G g)
    (hcancel : ∀ (X Y Z : C) (d : SimplexCategoryᵒᵖ)
      (g : ∀ a, (sHom ((G a).obj X) ((G a).obj Y)).obj d)
      (g' : ∀ a, (sHom ((G a).obj Y) ((G a).obj Z)).obj d), (∀ a, Q a _ _ d (g a)) →
        (∀ a, Q a _ _ d (g' a)) → Lifts G g' → Lifts G (fun a => sComp (g a) (g' a)) → Lifts G g)
    (σ₀ : (Λ[n + 2, k] : SSet.{max u v}) ⟶ SimplicialNerve C)
    (τ : A → ((Δ[n + 2] : SSet.{max u v}) ⟶ SimplicialNerve D))
    (hτ : ∀ a, σ₀ ≫ mapOfEnriched (G a) = Λ[n + 2, k].ι ≫ τ a)
    (hQ : ∀ a (i j : ULift.{v} (Fin (n + 3))) (d : SimplexCategoryᵒᵖ) (s : (Chains i j).obj d),
      Q a _ _ d ((EnrichedFunctor.map (SSet.yonedaEquiv (τ a) :
        EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 3)))) D) ⟨i⟩ ⟨j⟩).app
          d s)) :
    ∃ σ : Δ[n + 2] ⟶ SimplicialNerve C,
      Λ[n + 2, k].ι ≫ σ = σ₀ ∧ ∀ a, σ ≫ mapOfEnriched (G a) = τ a := by
  let P := HornDiagram.ofHorn σ₀
  let T : ∀ a, Diagram fun x => (G a).obj (hornObj σ₀ x) := fun a =>
    Diagram.ofBase (G a) σ₀ (τ a) (hτ a)
  have hQT : ∀ a b c d s, Q a _ _ d ((T a).app b c d s) := fun a b c d s => by
    refine (congrArg (fun p : Σ X Y : D, (sHom X Y).obj d => Q a p.1 p.2.1 d p.2.2)
      (mk_sCast _ _ _)).mpr (hQ a b c d s)
  have hlift : ∀ b c d s, Lifts G fun a => (T a).app b c d s :=
    lifts_app_of_hornDiagram hk P T (fun a => map_app_ofHorn (G a) σ₀ (τ a) (hτ a)) Q hQT hmap
      hcancel
  choose p hp using hlift
  let F : Diagram (hornObj σ₀) :=
    { app := fun b c d s => p b c d s
      app_map := fun b c d d' θ s => hinj _ _ _ _ _ fun a => by
        rw [hp, NatTrans.naturality_apply, hp]
        exact (T a).app_map b c θ s
      app_id := fun b d => hinj _ _ _ _ _ fun a => by
        refine (hp b b d _ a).trans (((T a).app_id b d).trans ?_)
        exact (congrArg (fun φ => φ.app d PUnit.unit) ((G a).map_id (hornObj σ₀ b))).symm
      app_comp := fun b c e d s t => hinj _ _ _ _ _ fun a => by
        rw [map_app_sComp, hp, hp, hp]
        exact (T a).app_comp b c e d s t }
  have hF : F.Extends P := fun b c d s e he h => hinj _ _ _ _ _ fun a =>
    (hp b c d s a).trans (map_app_ofHorn (G a) σ₀ (τ a) (hτ a) b c d s e he h).symm
  refine ⟨SSet.yonedaEquiv.symm (F.toFunctor : (SimplicialNerve C) _⦋n + 2⦌),
    ι_comp_yonedaEquiv_symm_toFunctor k σ₀ _ (HornDiagram.isFace_ofHorn σ₀) F hF, fun a => ?_⟩
  refine (yonedaEquiv_symm_comp _ _).trans (SSet.yonedaEquiv.symm_apply_eq.2 ?_)
  refine enrichedFunctor_ext_of_sigma fun i j d s => ?_
  exact (congrArg (fun q => (⟨(G a).obj (hornObj σ₀ i.as), (G a).obj (hornObj σ₀ j.as), q⟩ :
    Σ X Y : D, (sHom X Y).obj d)) (hp i.as j.as d s a)).trans (mk_sCast _ _ _)

/-- An edge lifts at its last vertex when its morphisms do. -/
theorem exists_edge_lift_of_lifts (Y : C) {x : A → D} (g : ∀ a, x a ⟶ (G a).obj Y)
    (h : ∃ (X : C) (f : X ⟶ Y), ∀ a, (⟨(G a).obj X, (underlying (G a)).map f⟩ :
      Σ W : D, W ⟶ (G a).obj Y) = ⟨x a, g a⟩) :
    ∃ σ : (SimplicialNerve C) _⦋1⦌,
      (SimplicialNerve C).δ 0 σ = (ofNerve C).app (op ⦋0⦌) (nerveEquiv.symm Y) ∧
        ∀ a, (mapOfEnriched (G a)).app _ σ =
          (ofNerve D).app (op ⦋1⦌) (ComposableArrows.mk₁ (g a)) := by
  obtain ⟨X, f, hf⟩ := h
  refine ⟨(ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f), ?_, fun a => ?_⟩
  · refine (SSet.δ_naturality_apply (ofNerve C) (0 : Fin 2) _).symm.trans
      (congrArg ((ofNerve C).app _) ?_)
    exact ComposableArrows.ext₀ rfl
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (ofNerve_comp_mapOfEnriched (G a))
    (op ⦋1⦌)) (ComposableArrows.mk₁ f)).trans (congrArg ((ofNerve D).app _) ?_)
  have key : ∀ p : Σ W : D, W ⟶ (G a).obj Y, p = ⟨x a, g a⟩ →
      ComposableArrows.mk₁ p.2 = ComposableArrows.mk₁ (g a) := fun p e => e ▸ rfl
  refine Eq.trans ?_ (key _ (hf a))
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end CoherentNerve
