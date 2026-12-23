import Canon.Lemmas.InfinityCat.Operators.Combine
import Canon.Lemmas.InfinityCat.Operators.MonoidalFunctor
import Canon.Lemmas.LanglandsTheory.Sections.TriangleValues

/-!
# Arrows between values, up to identifications

Arrows between the values of a restricted section, of equal simplices and of a pulled-back section
are arrows of the section, of the other simplex and pullbacks of arrows on the base, up to the
identifications of their ends.  At the positions under an output the values form a tuple.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry I*, Chapter 7, §1.

## Main definitions and results

* `LanglandsTheory.Sections.IsCounitAt`: arrows through which arrows from images factor uniquely.
* `LanglandsTheory.Sections.UnderFamily.valueHom_restrict`, `valueHom_congr`: the identifications.
* `LanglandsTheory.Sections.exists_toFinPtd_map_eq_rho`: a position among those under an output.
-/

universe w u u' v v'

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral InfinityCat.Operators

noncomputable section

namespace LanglandsTheory.Sections

section Counit

variable {C : Type u} [Category.{v} C] {P : C ⥤ FinPtd.{w}}
  {C' : Type u'} [Category.{v'} C'] {Q : C' ⥤ FinPtd.{w}} (R : OperatorMap Q P)

/-- An arrow from the image of an object over `{*, 1}` through which every arrow over the identity
from such an image factors once. -/
def IsCounitAt (z : Colour Q) {M : C} (φ : R.functor.obj z.1 ⟶ M) : Prop :=
  ∀ (V : Colour Q) (s : R.functor.obj V.1 ⟶ M), (∃ h, P.map s = eqToHom h) →
    ∃! t : V ⟶ z, R.functor.map t.1 ≫ φ = s

variable {R} in
/-- A counit at a colour is one for the colours. -/
theorem IsCounitAt.bijective {z : Colour Q} {M : Colour P} {c : R.colour z ⟶ M}
    (h : IsCounitAt R z c.1) (hQ : IsOperatorCategory Q) (hP : IsOperatorCategory P)
    (V : Colours hQ) : Function.Bijective fun t : V ⟶ z =>
      ((colourFunctor hQ hP R).map t ≫ c : (colourFunctor hQ hP R).obj V ⟶ M) := by
  refine ⟨fun t t' e => ?_, fun s => ?_⟩
  · exact (h V (R.functor.map t.1 ≫ c.1)
      ⟨(R.obj_eq _).trans (V.2.trans M.2.symm), map_colourHom (x := R.colour V) (y := M)
        ((colourFunctor hQ hP R).map t ≫ c)⟩).unique rfl (congrArg Subtype.val e).symm
  · obtain ⟨t, ht, -⟩ := h V s.1
      ⟨(R.obj_eq _).trans (V.2.trans M.2.symm), map_colourHom (x := R.colour V) (y := M) s⟩
    exact ⟨t, Subtype.ext ht⟩

variable {R} in
/-- A counit followed by an invertible arrow over the identity is a counit. -/
theorem IsCounitAt.comp_isIso {z : Colour Q} {M M' : C} {φ : R.functor.obj z.1 ⟶ M}
    (h : IsCounitAt R z φ) (j : M ⟶ M') [IsIso j] (hj : ∃ e, P.map j = eqToHom e) :
    IsCounitAt R z (φ ≫ j) := by
  intro V s ⟨e', hs⟩
  obtain ⟨e, hj⟩ := hj
  obtain ⟨t, ht, huniq⟩ := h V (s ≫ inv j) ⟨e'.trans e.symm, by simp [hs, hj]⟩
  exact ⟨t, by simp [reassoc_of% ht], fun t' ht' => huniq t' (by simp [← ht'])⟩

end Counit

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n m : ℕ}
  {σ σ' : ComposableArrows O n} {B E W K : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} {ρ₀ : Operation π}

/-- Identifications of the ends compose. -/
theorem eqToHom_conj_conj {C : Type u} [Category.{v} C] {x₀ x₁ x₂ y₀ y₁ y₂ : C} (a₀ : x₀ = x₁)
    (a₁ : x₁ = x₂) (b₁ : y₂ = y₁) (b₀ : y₁ = y₀) (φ : x₂ ⟶ y₂) :
    eqToHom a₀ ≫ (eqToHom a₁ ≫ φ ≫ eqToHom b₁) ≫ eqToHom b₀ =
      eqToHom (a₀.trans a₁) ≫ φ ≫ eqToHom (b₁.trans b₀) := by
  subst a₀ a₁ b₁ b₀
  simp

/-- An arrow from its conjugate. -/
theorem eq_eqToHom_conj {C : Type u} [Category.{v} C] {x₀ x₁ y₀ y₁ : C} {a₀ : x₀ = x₁}
    {b₀ : y₁ = y₀} {φ : x₁ ⟶ y₁} {ψ : x₀ ⟶ y₀} (h : ψ = eqToHom a₀ ≫ φ ≫ eqToHom b₀) :
    φ = eqToHom a₀.symm ≫ ψ ≫ eqToHom b₀.symm := by
  subst a₀ b₀ h
  simp

/-- No position moves along a level. -/
theorem positionMap_map_self {l : Fin (n + 1)} (b : Fin (π.obj (σ.obj l)).card) :
    positionMap π (σ.map (homOfLE (le_refl l))) b = some b :=
  congrFun ((congrArg (positionMap π) (σ.map_id l)).trans (positionMap_id π _)) b

/-- The map of positions onto one of those under an output. -/
theorem exists_toFinPtd_map_eq_rho {fi fi' l la la' : Fin (n + 1)} {h₁ : fi ≤ l} {h₂ : l ≤ la}
    {h₁' : fi' ≤ l} {h₂' : l ≤ la'} {r : Fin (π.obj (σ.obj la)).card}
    {r' : Fin (π.obj (σ.obj la')).card}
    (f : (⟨fi, l, la, h₁, h₂, r⟩ : SubOperation π σ) ⟶ ⟨fi', l, la', h₁', h₂', r'⟩) {N : ℕ}
    (hN : (⟨fi, l, la, h₁, h₂, r⟩ : SubOperation π σ).leaves.card = N) (i : Fin N)
    (h : (⟨fi', l, la', h₁', h₂', r'⟩ : SubOperation π σ).leaves =
      {(⟨fi, l, la, h₁, h₂, r⟩ : SubOperation π σ).leaves.orderEmbOfFin hN i}) :
    ∃ e e', (SubOperation.toFinPtd σ).map f = eqToHom e ≫ FinPtd.rho.{w} N i ≫ eqToHom e' := by
  let x : SubOperation π σ := ⟨fi, l, la, h₁, h₂, r⟩
  let y : SubOperation π σ := ⟨fi', l, la', h₁', h₂', r'⟩
  have hid : positionMap π (σ.map (homOfLE f.level_le)) = some := by
    rw [show σ.map (homOfLE f.level_le) = 𝟙 _ from σ.map_id _, positionMap_id]
  have key : ∀ (S T : Finset (Fin (π.obj (σ.obj l)).card)) (hS : S.card = N)
      (φ : FinPtd.of.{w} S.card ⟶ FinPtd.of T.card), T = {S.orderEmbOfFin hS i} →
      (∀ j : Fin S.card, φ j = if h : S.orderEmbOfFin rfl j ∈ T then
        some ((T.orderIsoOfFin rfl).symm ⟨_, h⟩) else none) →
      ∃ e e', φ = eqToHom e ≫ FinPtd.rho.{w} N i ≫ eqToHom e' := by
    rintro S T rfl φ rfl hφ
    refine ⟨rfl, congrArg FinPtd.of (Finset.card_singleton _).symm, ?_⟩
    rw [eqToHom_refl, Category.id_comp]
    refine funext fun (j : Fin S.card) => (hφ j).trans ?_
    change _ = (FinPtd.rho.{w} S.card i j).bind (eqToHom (_ : FinPtd.of.{w} 1 = _))
    by_cases hj : j = i
    · subst hj
      rw [dif_pos (Finset.mem_singleton_self _), FinPtd.rho, if_pos rfl, Option.bind_some]
      refine Eq.trans ?_ (FinPtd.eqToHom_apply
        (congrArg FinPtd.of (Finset.card_singleton (S.orderEmbOfFin rfl j)).symm) (0 : Fin 1)).symm
      have := (Fintype.card_le_one_iff_subsingleton (α := Fin ({S.orderEmbOfFin rfl j} :
        Finset (Fin (π.obj (σ.obj l)).card)).card)).1 (by simp)
      exact congrArg some (Subsingleton.elim _ _)
    · rw [dif_neg fun h => hj ((S.orderEmbOfFin rfl).injective (Finset.mem_singleton.1 h)),
        FinPtd.rho, if_neg hj]
      rfl
  refine key x.leaves y.leaves hN _ h fun j => ?_
  change SubOperation.leavesMap f j = _
  rw [SubOperation.leavesMap]
  exact congrArg (fun o : Option (Fin (π.obj (σ.obj l)).card) => o.bind _) (congrFun hid _)

/-- The map of positions that merges those under an output. -/
theorem exists_toFinPtd_map_eq_merge {x y : SubOperation π σ} (f : x ⟶ y) {N : ℕ}
    (hN : x.leaves.card = N) (hy : y.leaves.card = 1)
    (h : ∀ b ∈ x.leaves, ∃ b' ∈ y.leaves, positionMap π (σ.map (homOfLE f.level_le)) b = some b') :
    ∃ e e', (SubOperation.toFinPtd σ).map f = eqToHom e ≫
      (fun _ => some (0 : Fin 1) : FinPtd.of.{w} N ⟶ FinPtd.of 1) ≫ eqToHom e' := by
  subst hN
  refine ⟨rfl, congrArg FinPtd.of hy.symm, Eq.trans ?_ (Category.id_comp _).symm⟩
  refine funext fun (j : Fin x.leaves.card) => ?_
  change SubOperation.leavesMap f j = (some (0 : Fin 1)).bind (eqToHom (_ : FinPtd.of.{w} 1 = _))
  obtain ⟨b', hb', hb⟩ := h _ (x.leaves.orderEmbOfFin_mem rfl j)
  rw [SubOperation.leavesMap, hb, Option.bind_some, Option.bind_some, dif_pos hb']
  refine Eq.trans ?_ (FinPtd.eqToHom_apply (congrArg FinPtd.of hy.symm) (0 : Fin 1)).symm
  have := (Fintype.card_le_one_iff_subsingleton (α := Fin y.leaves.card)).1 (by simp [hy])
  exact congrArg some (Subsingleton.elim _ _)

/-- The only position under an output at its own level. -/
theorem leaves_eq_singleton {fi l : Fin (n + 1)} {h : fi ≤ l}
    {r : Fin (π.obj (σ.obj l)).card} :
    (⟨fi, l, l, h, le_rfl, r⟩ : SubOperation π σ).leaves = {r} := by
  ext b
  rw [SubOperation.mem_leaves, Finset.mem_singleton]
  exact ⟨fun h => Option.some_injective _ ((positionMap_map_self b).symm.trans h),
    fun h => (positionMap_map_self b).trans (congrArg some h)⟩

/-- One position lies under an output that no position moves to. -/
theorem card_leaves_eq_one {fi l la : Fin (n + 1)} {h : fi ≤ l} {h' : l ≤ la}
    {r : Fin (π.obj (σ.obj la)).card} (b : Fin (π.obj (σ.obj l)).card)
    (hb : ∀ a, positionMap π (σ.map (homOfLE h')) a = some r ↔ a = b) :
    (⟨fi, l, la, h, h', r⟩ : SubOperation π σ).leaves.card = 1 := by
  refine (congrArg Finset.card (?_ : _ = {b})).trans (Finset.card_singleton b)
  ext a
  rw [SubOperation.mem_leaves, Finset.mem_singleton]
  exact hb a

/-- A map of parts between single positions that keeps them is an identification. -/
theorem exists_toFinPtd_map_eq_eqToHom {x y : SubOperation π σ} (f : x ⟶ y)
    (hx : x.leaves.card = 1) (hy : y.leaves.card = 1)
    (h : ∀ b ∈ x.leaves, ∃ b' ∈ y.leaves, positionMap π (σ.map (homOfLE f.level_le)) b = some b') :
    ∃ e, (SubOperation.toFinPtd σ).map f = eqToHom e := by
  obtain ⟨e, e', he⟩ := exists_toFinPtd_map_eq_merge f hx hy h
  have h1 : (fun _ => some (0 : Fin 1) : FinPtd.of.{w} 1 ⟶ FinPtd.of 1) = 𝟙 (FinPtd.of.{w} 1) := by
    refine funext fun (i : Fin 1) => ?_
    change some (0 : Fin 1) = some i
    rw [Subsingleton.elim i 0]
  exact ⟨e.trans e', he.trans (by rw [h1, Category.id_comp, eqToHom_trans])⟩

section Along

variable {C : Type w} [Category.{0} C] {s : partPoints ω σ ⟶ E}
  (hs : IsCorrespondenceSection ω β p σ s) (Γ : C ⥤ SubOperation π σ) (H : K ⊗ nerve C ⟶ W)
  (hω : H ≫ ω = snd _ _ ≫ nerveMap Γ ≫ nerveMap (SubOperation.toOperation σ))
  (hβ : H ≫ β = fst _ _ ≫ a)

/-- A value at a single position. -/
theorem index_obj_eq_of_one {c : C} {l : Fin (n + 1)} {fi : Fin (n + 1)} {h : fi ≤ l}
    {r : Fin (π.obj (σ.obj l)).card} (hc : Γ.obj c = ⟨fi, l, l, h, le_rfl, r⟩) :
    (sectionsIndex p a).obj ((valuesAlong hs Γ H hω hβ).obj c) = FinPtd.of 1 :=
  (index_obj_valuesAlong hs _ _ _ _ _).trans (((congrArg (SubOperation.toFinPtd σ).obj hc)).trans
    (congrArg FinPtd.of ((congrArg Finset.card leaves_eq_singleton).trans
      (Finset.card_singleton _))))

/-- An arrow between values over a known map of positions. -/
theorem isHomLift_valuesAlong_of_map_eq {c c' : C} (φ : c ⟶ c') {S T : FinPtd.{w}}
    (hS : (sectionsIndex p a).obj ((valuesAlong hs Γ H hω hβ).obj c) = S)
    (hT : (sectionsIndex p a).obj ((valuesAlong hs Γ H hω hβ).obj c') = T) {ψ : S ⟶ T}
    (h : ∃ e e', (SubOperation.toFinPtd σ).map (Γ.map φ) = eqToHom e ≫ ψ ≫ eqToHom e') :
    (sectionsIndex p a).IsHomLift ψ ((valuesAlong hs Γ H hω hβ).map φ) := by
  obtain ⟨e, e', he⟩ := h
  have := isHomLift_valuesAlong hs Γ H hω hβ φ
  refine IsHomLift.of_fac' _ _ _ hS hT ?_
  exact (IsHomLift.fac' (sectionsIndex p a) ((SubOperation.toFinPtd σ).map (Γ.map φ))
    ((valuesAlong hs Γ H hω hβ).map φ)).trans
      ((congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) he).trans (eqToHom_conj_conj _ e e' _ ψ))

/-- A comparison of two arrows from one single position to others is over the identity. -/
theorem exists_index_map_eq_eqToHom {c c₀ c₁ : C} (φ₀ : c ⟶ c₀) (φ₁ : c ⟶ c₁)
    (h₀ : ∃ e, (SubOperation.toFinPtd σ).map (Γ.map φ₀) = eqToHom e)
    (h₁ : ∃ e, (SubOperation.toFinPtd σ).map (Γ.map φ₁) = eqToHom e)
    {φ : (valuesAlong hs Γ H hω hβ).obj c₀ ⟶ (valuesAlong hs Γ H hω hβ).obj c₁}
    (h : (valuesAlong hs Γ H hω hβ).map φ₀ ≫ φ = (valuesAlong hs Γ H hω hβ).map φ₁) :
    ∃ e, (sectionsIndex p a).map φ = eqToHom e := by
  obtain ⟨e₀, h₀⟩ := h₀
  obtain ⟨e₁, h₁⟩ := h₁
  have key : ∀ {c' : C} (φ' : c ⟶ c') {e' : (SubOperation.toFinPtd σ).obj (Γ.obj c) =
      (SubOperation.toFinPtd σ).obj (Γ.obj c')},
      (SubOperation.toFinPtd σ).map (Γ.map φ') = eqToHom e' →
        ∃ e, (sectionsIndex p a).map ((valuesAlong hs Γ H hω hβ).map φ') = eqToHom e := by
    intro c' φ' e' he'
    have := isHomLift_valuesAlong hs Γ H hω hβ φ'
    refine ⟨(index_obj_valuesAlong hs Γ H hω hβ c).trans
      (e'.trans (index_obj_valuesAlong hs Γ H hω hβ c').symm), (IsHomLift.fac' (sectionsIndex p a) ((SubOperation.toFinPtd σ).map (Γ.map φ'))
      ((valuesAlong hs Γ H hω hβ).map φ')).trans
      ((congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) he').trans ?_)⟩
    rw [eqToHom_trans, eqToHom_trans]
  obtain ⟨a₀, k₀⟩ := key φ₀ h₀
  obtain ⟨a₁, k₁⟩ := key φ₁ h₁
  refine ⟨a₀.symm.trans a₁, ?_⟩
  have hφ := (Functor.map_comp (sectionsIndex p a) _ φ).symm.trans
    ((congrArg (sectionsIndex p a).map h).trans k₁)
  rw [k₀, eqToHom_comp_iff] at hφ
  simpa using hφ

end Along

/-- Parts with equal levels and outputs of equal chains. -/
theorem heq_part {σ σ' : ComposableArrows O n} (h : σ = σ')
    {fi l la : Fin (n + 1)} {h₁ : fi ≤ l} {h₂ : l ≤ la}
    {r : Fin (π.obj (σ.obj la)).card} {r' : Fin (π.obj (σ'.obj la)).card} (hr : r.val = r'.val) :
    HEq (⟨fi, l, la, h₁, h₂, r⟩ : SubOperation π σ)
      (⟨fi, l, la, h₁, h₂, r'⟩ : SubOperation π σ') := by
  subst h
  rw [Fin.ext hr]

namespace UnderFamily

variable (P : UnderFamily ω β a ρ₀) {s : partPoints ω σ ⟶ E}
  (hs : IsCorrespondenceSection ω β p σ s)

/-- **An arrow of a restricted section** is an arrow of the section. -/
theorem valueHom_restrict (τ : Fin (m + 1) →o Fin (n + 1))
    {x y : SubOperation π (σ.whiskerLeft τ.monotone.functor)} (f : x ⟶ y)
    (u : ρ₀ ⟶ (SubOperation.toOperation σ).obj ((SubOperation.restrict σ τ).obj x)) :
    ∃ h₀ h₁, P.valueHom (hs.restrict ω β p τ) (x := x) u f =
      eqToHom h₀ ≫ P.valueHom hs u ((SubOperation.restrict σ τ).map f) ≫ eqToHom h₁ := by
  have key : ∀ {F G : Under x ⥤ SectionsHo p a} (_ : F = G) {c c' : Under x} (φ : c ⟶ c'),
      ∃ h₀ h₁, F.map φ = eqToHom h₀ ≫ G.map φ ≫ eqToHom h₁ := by
    rintro F _ rfl c c' φ
    exact ⟨rfl, rfl, by simp⟩
  obtain ⟨h₀, h₁, e⟩ := key (P.values_restrict hs τ x u)
    (Under.homMk f (Subsingleton.elim (α := SubOperation.Hom _ _) _ _) :
      Under.mk (𝟙 x) ⟶ Under.mk f)
  have key' : ∀ {A A' C C' : Under ((SubOperation.restrict σ τ).obj x)}, A = A' → C = C' →
      ∀ (φ : A ⟶ C) (ψ : A' ⟶ C'), ∃ h₀ h₁,
        (P.values hs u).map φ = eqToHom h₀ ≫ (P.values hs u).map ψ ≫ eqToHom h₁ := by
    rintro A _ C _ rfl rfl φ ψ
    exact ⟨rfl, rfl, by
      rw [show φ = ψ from Under.UnderMorphism.ext (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)]
      simp⟩
  obtain ⟨g₀, g₁, e'⟩ := key' (A' := Under.mk (𝟙 ((SubOperation.restrict σ τ).obj x)))
    (C' := Under.mk ((SubOperation.restrict σ τ).map f))
    (congrArg Under.mk (Subsingleton.elim (α := SubOperation.Hom _ _) _ _))
    (congrArg Under.mk (Subsingleton.elim (α := SubOperation.Hom _ _) _ _))
    ((Under.post (SubOperation.restrict σ τ)).map
      (Under.homMk f (Subsingleton.elim (α := SubOperation.Hom _ _) _ _) :
        Under.mk (𝟙 x) ⟶ Under.mk f))
    (Under.homMk ((SubOperation.restrict σ τ).map f)
      (Subsingleton.elim (α := SubOperation.Hom _ _) _ _))
  refine ⟨h₀.trans g₀, g₁.trans h₁, e.trans ?_⟩
  refine (congrArg (fun t => eqToHom h₀ ≫ t ≫ eqToHom h₁) e').trans ?_
  exact eqToHom_conj_conj h₀ g₀ g₁ h₁ _

/-- An arrow under a part under another is a step under that one. -/
theorem valueHom_step {w x y : SubOperation π σ} (q : w ⟶ x) (q' : w ⟶ y) (f : x ⟶ y)
    (u : ρ₀ ⟶ (SubOperation.toOperation σ).obj w)
    (u' : ρ₀ ⟶ (SubOperation.toOperation σ).obj x)
    (hu : u ≫ (SubOperation.toOperation σ).map q = u') :
    ∃ h₀ h₁, P.valueHom hs u' f = eqToHom h₀ ≫ P.valueStep hs u q q' f ≫ eqToHom h₁ := by
  obtain rfl : q' = q ≫ f := Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  have key : ∀ {F G : Under x ⥤ SectionsHo p a} (_ : F = G) {c c' : Under x} (φ : c ⟶ c'),
      ∃ h₀ h₁, F.map φ = eqToHom h₀ ≫ G.map φ ≫ eqToHom h₁ := by
    rintro F _ rfl c c' φ
    exact ⟨rfl, rfl, by simp⟩
  obtain ⟨h₀, h₁, e⟩ := key (P.map_comp_values hs q u u' hu).symm
    (Under.homMk f (Subsingleton.elim (α := SubOperation.Hom _ _) _ _) :
      Under.mk (𝟙 x) ⟶ Under.mk f)
  have key' : ∀ {A A' C C' : Under w}, A = A' → C = C' → ∀ (φ : A ⟶ C) (ψ : A' ⟶ C'),
      ∃ h₀ h₁, (P.values hs u).map φ = eqToHom h₀ ≫ (P.values hs u).map ψ ≫ eqToHom h₁ := by
    rintro A _ C _ rfl rfl φ ψ
    exact ⟨rfl, rfl, by
      rw [show φ = ψ from Under.UnderMorphism.ext (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)]
      simp⟩
  obtain ⟨g₀, g₁, e'⟩ := key' (A' := Under.mk q) (C' := Under.mk (q ≫ f))
    (congrArg Under.mk (Category.comp_id q)) rfl
    ((Under.map q).map (Under.homMk f (Subsingleton.elim (α := SubOperation.Hom _ _) _ _) :
      Under.mk (𝟙 x) ⟶ Under.mk f))
    (Under.homMk f rfl)
  exact ⟨h₀.trans g₀, g₁.trans h₁,
    e.trans ((congrArg (fun t => eqToHom h₀ ≫ t ≫ eqToHom h₁) e').trans
      (eqToHom_conj_conj h₀ g₀ g₁ h₁ _))⟩

/-- **Equal simplices have the same arrows** between values. -/
theorem valueHom_congr {s' : partPoints ω σ' ⟶ E} (hs' : IsCorrespondenceSection ω β p σ' s')
    (h : (⟨σ, s, hs⟩ : (correspondenceFamily ω β p).obj (op ⦋n⦌)) = ⟨σ', s', hs'⟩)
    {x y : SubOperation π σ} {x' y' : SubOperation π σ'} (hx : HEq x x') (hy : HEq y y')
    (f : x ⟶ y) (f' : x' ⟶ y') (u : ρ₀ ⟶ (SubOperation.toOperation σ).obj x)
    (u' : ρ₀ ⟶ (SubOperation.toOperation σ').obj x') (hpre : HEq u.pre u'.pre)
    (hpost : HEq u.post u'.post) :
    ∃ h₀ h₁, P.valueHom hs u f = eqToHom h₀ ≫ P.valueHom hs' u' f' ≫ eqToHom h₁ := by
  obtain rfl : σ = σ' := congrArg Sigma.fst h
  obtain rfl : s = s' := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hy
  obtain rfl : f = f' := Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  obtain rfl : u = u' := Operation.Hom.ext (eq_of_heq hpre) (eq_of_heq hpost)
  exact ⟨rfl, rfl, by simp⟩

/-- Sections with equal restrictions have the same arrows between restricted parts. -/
theorem valueHom_restrict_congr {n' : ℕ} {σ' : ComposableArrows O n'} {s' : partPoints ω σ' ⟶ E}
    (hs' : IsCorrespondenceSection ω β p σ' s') (τ : Fin (m + 1) →o Fin (n + 1))
    (τ' : Fin (m + 1) →o Fin (n' + 1))
    (h : (⟨_, _, hs.restrict ω β p τ⟩ : (correspondenceFamily ω β p).obj (op ⦋m⦌)) =
      ⟨_, _, hs'.restrict ω β p τ'⟩)
    {x y : SubOperation π (σ.whiskerLeft τ.monotone.functor)}
    {x' y' : SubOperation π (σ'.whiskerLeft τ'.monotone.functor)} (hx : HEq x x') (hy : HEq y y')
    (k : x ⟶ y) (k' : x' ⟶ y')
    (u : ρ₀ ⟶ (SubOperation.toOperation σ).obj ((SubOperation.restrict σ τ).obj x))
    (u' : ρ₀ ⟶ (SubOperation.toOperation σ').obj ((SubOperation.restrict σ' τ').obj x'))
    (hpre : HEq u.pre u'.pre) (hpost : HEq u.post u'.post) :
    ∃ h₀ h₁, P.valueHom hs u ((SubOperation.restrict σ τ).map k) =
      eqToHom h₀ ≫ P.valueHom hs' u' ((SubOperation.restrict σ' τ').map k') ≫ eqToHom h₁ := by
  obtain ⟨a₀, a₁, ea⟩ := P.valueHom_restrict hs τ k u
  obtain ⟨b₀, b₁, eb⟩ := P.valueHom_restrict hs' τ' k' u'
  obtain ⟨c₀, c₁, ec⟩ := P.valueHom_congr (hs.restrict ω β p τ) (hs'.restrict ω β p τ') h hx hy
    k k' u u' hpre hpost
  refine ⟨(a₀.symm.trans c₀).trans b₀, b₁.trans (c₁.trans a₁.symm), ?_⟩
  exact (eq_eqToHom_conj ea).trans ((congrArg (fun t => eqToHom a₀.symm ≫ t ≫ eqToHom a₁.symm)
    (ec.trans ((congrArg (fun t => eqToHom c₀ ≫ t ≫ eqToHom c₁) eb).trans
      (eqToHom_conj_conj c₀ b₀ b₁ c₁ _)))).trans (eqToHom_conj_conj _ _ _ _ _))

variable {W' : SSet.{w}} {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B} [IsIso (lift ω' β')]

/-- An arrow on the base of a pulled-back restriction pulls back to an arrow of the section. -/
theorem map_baseValues_eq (g : W ⟶ W') (hgω : g ≫ ω' = ω) (hgβ : g ≫ β' = β)
    (τ : Fin (m + 1) →o Fin (n + 1)) {s' : partPoints ω' (σ.whiskerLeft τ.monotone.functor) ⟶ E}
    (hs' : IsCorrespondenceSection ω' β' p _ s')
    (h : partPoints.restrict ω σ τ ≫ s = partPoints.map g hgω _ ≫ s')
    {x₀ : SubOperation π σ} {x y : SubOperation π (σ.whiskerLeft τ.monotone.functor)} (k : x ⟶ y)
    (q₁ : x₀ ⟶ (SubOperation.restrict σ τ).obj x) (q : x₀ ⟶ (SubOperation.restrict σ τ).obj y)
    (u : ρ₀ ⟶ (SubOperation.toOperation σ).obj x₀) :
    ∃ h₀ h₁, (sectionsFunctor p a (Category.comp_id a)).map ((baseValues hs' (Under.forget x)).map
        (Under.homMk k (Subsingleton.elim (α := SubOperation.Hom _ _) _ _) :
          Under.mk (𝟙 x) ⟶ Under.mk k)) =
      eqToHom h₀ ≫ P.valueStep hs u q₁ q ((SubOperation.restrict σ τ).map k) ≫ eqToHom h₁ := by
  let u₁ : ρ₀ ⟶ (SubOperation.toOperation (σ.whiskerLeft τ.monotone.functor)).obj x :=
    u ≫ (SubOperation.toOperation σ).map q₁
  have key : ∀ {F G : Under x ⥤ SectionsHo p a} (_ : F = G) {c c' : Under x} (φ : c ⟶ c'),
      ∃ h₀ h₁, F.map φ = eqToHom h₀ ≫ G.map φ ≫ eqToHom h₁ := by
    rintro F _ rfl c c' φ
    exact ⟨rfl, rfl, by simp⟩
  obtain ⟨a₀, a₁, ea⟩ := key (valuesAlong_pulledBack hs' g hgω hgβ (Under.forget x)
    (P.partPath u₁) (P.partPath_toOperation u₁) (P.partPath_base u₁)).symm
    (Under.homMk k (Subsingleton.elim (α := SubOperation.Hom _ _) _ _) :
      Under.mk (𝟙 x) ⟶ Under.mk k)
  obtain ⟨b₀, b₁, eb⟩ := P.valueHom_congr (hs'.comp_map p g hgω hgβ) (hs.restrict ω β p τ)
    (congrArg (Sigma.mk (σ.whiskerLeft τ.monotone.functor)) (Subtype.ext h.symm)) HEq.rfl HEq.rfl
    k k u₁ u₁ HEq.rfl HEq.rfl
  obtain ⟨c₀, c₁, ec⟩ := P.valueHom_restrict hs τ k u₁
  obtain ⟨d₀, d₁, ed⟩ := P.valueHom_step hs q₁ q ((SubOperation.restrict σ τ).map k) u _ rfl
  refine ⟨((a₀.trans b₀).trans c₀).trans d₀, d₁.trans (c₁.trans (b₁.trans a₁)),
    ea.trans ((congrArg (fun t => eqToHom a₀ ≫ t ≫ eqToHom a₁)
      (eb.trans ((congrArg (fun t => eqToHom b₀ ≫ t ≫ eqToHom b₁)
        (ec.trans ((congrArg (fun t => eqToHom c₀ ≫ t ≫ eqToHom c₁) ed).trans
          (eqToHom_conj_conj c₀ d₀ d₁ c₁ _)))).trans (eqToHom_conj_conj _ _ _ _ _)))).trans
            (eqToHom_conj_conj _ _ _ _ _))⟩

end UnderFamily

end LanglandsTheory.Sections

end
