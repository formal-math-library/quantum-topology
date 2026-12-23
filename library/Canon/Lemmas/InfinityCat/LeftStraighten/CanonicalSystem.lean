import Canon.InfinityCat.CoherentNerve
import Canon.Lemmas.InfinityCat.LeftStraighten.ChainFamily
import Canon.Lemmas.InfinityCat.LeftStraighten.SystemSpanNerve
import Canon.Lemmas.InfinityCat.SpacesComponents
import Mathlib.CategoryTheory.Functor.Currying

/-!
# The canonical system of a chain of diagrams

Let `S` map to the nerve of a small category `I`.  A chain `x` of `n` maps of diagrams of
simplicial sets on `I` gives at every simplex `(s, j)` of `S ⊗ Δ[n]` a chain of simplicial sets,
hence a family, and the maps of the chain transport the sections over a vertex along the chains
of subsets out of it.  This system reads, in left fibrations over `S`, as the chain of total
objects of the diagrams, with constant simplices.

## Main definitions and results

* `InfinityCat.LeftStraighten.diagramObj ψ F`: the sections of a diagram, over `S`.
* `InfinityCat.LeftStraighten.diagramsToLFib ψ`: this functor on diagrams of Kan complexes.
* `InfinityCat.LeftStraighten.canonicalSystems ψ`: the map from the nerve of diagrams of Kan
  complexes to left systems.
* `InfinityCat.LeftStraighten.canonicalSystems_toNerve`: in left fibrations it is `diagramsToLFib`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open CoherentNerve (Chains)

namespace InfinityCat.LeftStraighten

variable {I : Type u} [SmallCategory I] {S : SSet.{u}} (ψ : S ⟶ CategoryTheory.nerve I) {n : ℕ}

/-- The chain of objects at a simplex of `S`. -/
abbrev objectsAt {d : SimplexCategoryᵒᵖ} (s : S.obj d) : ComposableArrows I d.unop.len :=
  ψ.app d s

theorem objectsAt_map {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (s : S.obj d) :
    objectsAt ψ (S.map θ s) =
      (objectsAt ψ s).whiskerLeft θ.unop.toOrderHom.monotone.functor :=
  NatTrans.naturality_apply ψ θ s

section Chain

variable (x : ComposableArrows (I ⥤ SSet.{u}) n)

/-- The chain of values of a chain of diagrams along a chain of objects and a chain of steps. -/
abbrev chainAt {m : ℕ} (s : ComposableArrows I m) (j : Fin (m + 1) →o Fin (n + 1)) :
    ComposableArrows SSet.{u} m :=
  Functor.prod' s j.monotone.functor ⋙ Functor.uncurry.obj (Functor.flip x)

/-- The transport from the step `i` to later steps. -/
def chainTrans {m : ℕ} (s : ComposableArrows I m) (j : Fin (m + 1) →o Fin (n + 1))
    (i : Fin (n + 1)) (h : ∀ t, i ≤ j t) : s ⋙ x.obj i ⟶ chainAt x s j where
  app t := (x.map (homOfLE (h t))).app (s.obj t)
  naturality t t' f := by
    change (x.obj i).map (s.map f) ≫ (x.map _).app (s.obj t') =
      (x.map (homOfLE (h t))).app (s.obj t) ≫ ((x.obj (j t)).map (s.map f) ≫
        (x.map (homOfLE (j.monotone (leOfHom f)))).app (s.obj t'))
    rw [← (x.map (homOfLE (h t))).naturality_assoc, ← NatTrans.comp_app, ← Functor.map_comp]
    rfl

/-- The transport back from steps that do not pass `i`. -/
def chainTransBack {m : ℕ} (s : ComposableArrows I m) (j : Fin (m + 1) →o Fin (n + 1))
    (i : Fin (n + 1)) (h : ∀ t, j t ≤ i) : chainAt x s j ⟶ s ⋙ x.obj i where
  app t := (x.map (homOfLE (h t))).app (s.obj t)
  naturality t t' f := by
    change ((x.obj (j t)).map (s.map f) ≫
      (x.map (homOfLE (j.monotone (leOfHom f)))).app (s.obj t')) ≫ (x.map _).app (s.obj t') =
      (x.map (homOfLE (h t))).app (s.obj t) ≫ (x.obj i).map (s.map f)
    rw [← (x.map (homOfLE (h t))).naturality, Category.assoc, ← NatTrans.comp_app,
      ← Functor.map_comp]
    rfl

variable {x}

theorem chainTrans_back {m : ℕ} (s : ComposableArrows I m) (j : Fin (m + 1) →o Fin (n + 1))
    (i : Fin (n + 1)) (h : ∀ t, i ≤ j t) (h' : ∀ t, j t ≤ i) :
    chainTrans x s j i h ≫ chainTransBack x s j i h' = 𝟙 _ := by
  ext t : 2
  change (x.map _).app (s.obj t) ≫ (x.map _).app (s.obj t) = _
  rw [← NatTrans.comp_app, ← Functor.map_comp, Subsingleton.elim (homOfLE (h t) ≫ _) (𝟙 i),
    CategoryTheory.Functor.map_id]
  rfl

theorem back_chainTrans {m : ℕ} (s : ComposableArrows I m) (j : Fin (m + 1) →o Fin (n + 1))
    (i : Fin (n + 1)) (h : ∀ t, i ≤ j t) (h' : ∀ t, j t ≤ i) :
    chainTransBack x s j i h' ≫ chainTrans x s j i h = 𝟙 _ := by
  ext t : 2
  change (x.map _).app (s.obj t) ≫ (x.map _).app (s.obj t) = _
  rw [← NatTrans.comp_app, ← Functor.map_comp, Subsingleton.elim (homOfLE (h' t) ≫ _) (𝟙 (j t)),
    CategoryTheory.Functor.map_id]
  rfl

/-- Transports compose. -/
theorem whiskerLeft_map_chainTrans {m : ℕ} (s : ComposableArrows I m)
    (j : Fin (m + 1) →o Fin (n + 1)) {i c : Fin (n + 1)} (hic : i ≤ c) (h : ∀ t, i ≤ j t)
    (h' : ∀ t, c ≤ j t) :
    Functor.whiskerLeft s (x.map (homOfLE hic)) ≫ chainTrans x s j c h' =
      chainTrans x s j i h := by
  ext t : 2
  change (x.map _).app (s.obj t) ≫ (x.map _).app (s.obj t) = (x.map _).app (s.obj t)
  rw [← NatTrans.comp_app, ← Functor.map_comp]
  rfl

/-- Transports at equal chains agree. -/
theorem chainTrans_congr {m : ℕ} {s s' : ComposableArrows I m} {j j' : Fin (m + 1) →o Fin (n + 1)}
    (hs : s = s') (hj : j = j') (i : Fin (n + 1)) (h : ∀ t, i ≤ j t) (h' : ∀ t, i ≤ j' t)
    (e₁ : s' ⋙ x.obj i = s ⋙ x.obj i) (e₂ : chainAt x s j = chainAt x s' j') :
    eqToHom e₁ ≫ chainTrans x s j i h ≫ eqToHom e₂ = chainTrans x s' j' i h' := by
  subst hs hj
  simp

end Chain

/-- Simplices of the total object of a family of chains over equal simplices are equal when
their members agree after moving. -/
theorem Family.ofChains_total_ext {B : SSet.{u}}
    {γ : SSet.uliftFunctor.{u + 1, u}.obj B ⟶ (CategoryTheory.nerve SSet.{u} : SSet.{u + 1})}
    {d : SimplexCategoryᵒᵖ} {t t' : (Family.ofChains γ).total.obj d} (h : t.1 = t'.1)
    (h' : ChainSection.push (eqToHom (congrArg (Family.chainOf γ) h)) t.2 = t'.2) : t = t' := by
  obtain ⟨b, v⟩ := t
  obtain ⟨b', v'⟩ := t'
  obtain rfl : b = b' := h
  exact congrArg (Sigma.mk b) ((ChainSection.push_id v).symm.trans h')

/-- The chain at every simplex of `S` of a diagram. -/
def diagramChains (F : I ⥤ SSet.{u}) :
    SSet.uliftFunctor.{u + 1, u}.obj S ⟶ (CategoryTheory.nerve SSet.{u} : SSet.{u + 1}) where
  app d := ↾fun s => objectsAt ψ s.down ⋙ F
  naturality d d' θ := ConcreteCategory.hom_ext _ _ fun s => by
    change objectsAt ψ (S.map θ s.down) ⋙ F = _
    rw [objectsAt_map]
    rfl

/-- The sections of a diagram, over `S`. -/
def diagramObj (F : I ⥤ SSet.{u}) : Over S :=
  Over.mk (Family.ofChains (diagramChains ψ F)).proj

/-- The map of sections of a map of diagrams. -/
def diagramObjMap {F G : I ⥤ SSet.{u}} (φ : F ⟶ G) : diagramObj ψ F ⟶ diagramObj ψ G :=
  Over.homMk
    { app := fun d => ↾fun p => ⟨p.1, ChainSection.push
        (Functor.whiskerLeft (objectsAt ψ p.1) φ) p.2⟩
      naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ fun p => by
        refine Family.ofChains_total_ext (γ := diagramChains ψ G) rfl ?_
        change ChainSection.push _ (ChainSection.push (eqToHom _)
            (ChainSection.comap θ.unop p.2)) =
          ChainSection.push (eqToHom _) (ChainSection.comap θ.unop (ChainSection.push _ p.2))
        refine (ChainSection.push_push _ _ _).trans (Eq.trans ?_
          (congrArg (ChainSection.push _) (ChainSection.comap_push _ _ _)).symm)
        refine Eq.trans ?_ (ChainSection.push_push _ _ _).symm
        refine (ChainSection.push_push _ _ _).trans ?_
        refine congrArg (fun α => ChainSection.push α (ChainSection.comap θ.unop p.2)) ?_
        have key : ∀ {m : ℕ} {s s' : ComposableArrows I m} (e : s = s')
            (e₁ : s ⋙ F = s' ⋙ F) (e₂ : s ⋙ G = s' ⋙ G),
            eqToHom e₁ ≫ Functor.whiskerLeft s' φ = Functor.whiskerLeft s φ ≫ eqToHom e₂ := by
          rintro m s _ rfl e₁ e₂
          simp
        exact key (objectsAt_map ψ θ p.1).symm _ _ }
    rfl

/-- The chain at every simplex of `S ⊗ Δ[n]` of a chain of diagrams. -/
def systemChains (x : ComposableArrows (I ⥤ SSet.{u}) n) :
    SSet.uliftFunctor.{u + 1, u}.obj (S ⊗ Δ[n]) ⟶
      (CategoryTheory.nerve SSet.{u} : SSet.{u + 1}) where
  app d := ↾fun b => chainAt x (objectsAt ψ b.down.1)
    (stdSimplex.asOrderHom b.down.2)
  naturality d d' θ := ConcreteCategory.hom_ext _ _ fun b => by
    change chainAt x (objectsAt ψ (S.map θ b.down.1))
      (stdSimplex.asOrderHom (Δ[n].map θ b.down.2)) = _
    rw [objectsAt_map]
    rfl

/-- The family over `S ⊗ Δ[n]` of a chain of diagrams. -/
abbrev systemFamily (x : ComposableArrows (I ⥤ SSet.{u}) n) : Family (S ⊗ Δ[n]) :=
  Family.ofChains (systemChains ψ x)

variable (x : ComposableArrows (I ⥤ SSet.{u}) n)

/-- The transport of a simplex of a chain of diagrams along a chain of subsets. -/
def systemTransport (i : Fin (n + 1)) :
    (diagramObj ψ (x.obj i)).left ⊗ out.{u} i ⟶ (systemFamily ψ x).total where
  app d := ↾fun z => ⟨((z.1.1, (out.maxMap i).app d z.2) : (S ⊗ Δ[n]).obj d),
    ChainSection.push (chainTrans x _ _ i fun t => out.le_of_mem z.2 (out.maxHom_mem z.2 t)) z.1.2⟩
  naturality d d' θ := ConcreteCategory.hom_ext _ _ fun z => by
    refine Family.ofChains_total_ext rfl ?_
    change ChainSection.push _ (ChainSection.push _ (ChainSection.push (eqToHom _)
        (ChainSection.comap θ.unop z.1.2))) =
      ChainSection.push (eqToHom _) (ChainSection.comap θ.unop (ChainSection.push _ z.1.2))
    refine (congrArg (ChainSection.push _) (ChainSection.push_push _ _ _)).trans ?_
    refine (ChainSection.push_push _ _ _).trans (Eq.trans ?_
      (congrArg (ChainSection.push _) (ChainSection.comap_push _ _ _)).symm)
    refine Eq.trans ?_ (ChainSection.push_push _ _ _).symm
    refine congrArg (fun α => ChainSection.push α (ChainSection.comap θ.unop z.1.2)) ?_
    have key : ∀ {m : ℕ} {s s' : ComposableArrows I m} (e : s = s')
        (j : Fin (m + 1) →o Fin (n + 1)) (h : ∀ t, i ≤ j t) (h' : ∀ t, i ≤ j t)
        (e₁ : s ⋙ x.obj i = s' ⋙ x.obj i) (e₂ : chainAt x s j = chainAt x s' j)
        (e₃ : chainAt x s' j = chainAt x s' j),
        (eqToHom e₁ ≫ chainTrans x s' j i h) ≫ eqToHom e₃ =
          chainTrans x s j i h' ≫ eqToHom e₂ := by
      rintro m s _ rfl j h h' e₁ e₂ e₃
      simp
    exact key (objectsAt_map ψ θ z.1.1).symm _ _ _ _ _ _

/-- The canonical system of a chain of diagrams. -/
def canonicalSystem : System (systemFamily ψ x) fun i => diagramObj ψ (x.obj i) where
  map := systemTransport ψ x
  map_proj _ := rfl
  existsUnique i d t ht := by
    obtain ⟨⟨s, j⟩, v⟩ := t
    obtain rfl : j = stdSimplex.const n i d := ht
    have hle : ∀ t, stdSimplex.asOrderHom (stdSimplex.const.{u} n i d) t ≤ i := fun _ => le_rfl
    refine ⟨⟨s, ChainSection.push (chainTransBack x _ _ i hle) v⟩, ?_, fun y hy => ?_⟩
    · refine Family.ofChains_total_ext (Prod.ext rfl (out.maxMap_single i)) ?_
      change ChainSection.push _ (ChainSection.push _ (ChainSection.push _ v)) = v
      refine (congrArg (ChainSection.push _) (ChainSection.push_push _ _ _)).trans
        ((ChainSection.push_push _ _ _).trans ?_)
      refine Eq.trans (congrArg (fun α => ChainSection.push α v) ?_) (ChainSection.push_id v)
      have key : ∀ {m : ℕ} (s : ComposableArrows I m) {j j' : Fin (m + 1) →o Fin (n + 1)}
          (e : j = j') (h : ∀ t, i ≤ j t) (h' : ∀ t, j' t ≤ i)
          (e' : chainAt x s j = chainAt x s j'),
          (chainTransBack x s j' i h' ≫ chainTrans x s j i h) ≫ eqToHom e' = 𝟙 _ := by
        rintro m s j _ rfl h h' e'
        rw [back_chainTrans, Category.id_comp, eqToHom_refl]
      exact key _ (congrArg stdSimplex.asOrderHom (out.maxMap_single i)) _ _ _
    · obtain ⟨s', w⟩ := y
      obtain rfl : s' = s := congrArg (fun t : (systemFamily ψ x).total.obj d => t.1.1) hy
      refine congrArg (Sigma.mk s') ?_
      have hw := eq_of_heq (Sigma.mk.inj_iff.1
        ((Family.ofChains_total_ext (γ := systemChains ψ x)
          (t := ⟨((s', (out.maxMap i).app d (out.single i d)) : (S ⊗ Δ[n]).obj d),
            ChainSection.push (chainTrans x _ _ i fun t =>
              out.le_of_mem (out.single i d) (out.maxHom_mem _ t)) w⟩)
          (t' := ⟨((s', stdSimplex.const n i d) : (S ⊗ Δ[n]).obj d),
            ChainSection.push (eqToHom (congrArg (fun p => chainAt x _ (stdSimplex.asOrderHom p))
              (out.maxMap_single i))) (ChainSection.push (chainTrans x _ _ i fun t =>
                out.le_of_mem (out.single i d) (out.maxHom_mem _ t)) w)⟩)
          (Prod.ext rfl (out.maxMap_single i)) rfl).symm.trans hy)).2
      rw [← hw]
      refine Eq.trans ?_ ((congrArg (ChainSection.push _) (ChainSection.push_push _ _ _)).trans
        (ChainSection.push_push _ _ _)).symm
      refine Eq.trans (ChainSection.push_id w).symm (congrArg (fun α => ChainSection.push α w) ?_)
      have key : ∀ {m : ℕ} (s : ComposableArrows I m) {j j' : Fin (m + 1) →o Fin (n + 1)}
          (e : j = j') (h : ∀ t, i ≤ j t) (h' : ∀ t, j' t ≤ i)
          (e' : chainAt x s j = chainAt x s j'),
          𝟙 _ = (chainTrans x s j i h ≫ eqToHom e') ≫ chainTransBack x s j' i h' := by
        rintro m s j _ rfl h h' e'
        rw [eqToHom_refl, Category.comp_id, chainTrans_back]
      exact key _ (congrArg stdSimplex.asOrderHom (out.maxMap_single i)) _ _ _
  split {i c} h {d} p J q hc hq := by
    obtain ⟨s, v⟩ := p
    obtain ⟨s', w⟩ := q
    obtain rfl : s' = s := congrArg (fun t : (systemFamily ψ x).total.obj d => t.1.1) hq
    obtain rfl : w = ChainSection.push (Functor.whiskerLeft _ (x.map (homOfLE h))) v := by
      have hj : (out.maxMap c).app d (out.single c d) =
          (out.maxMap i).app d ((out.below i c h).app d J) :=
        congrArg (fun t : (systemFamily ψ x).total.obj d => t.1.2) hq
      have hle : ∀ t, stdSimplex.asOrderHom ((out.maxMap c).app d (out.single.{u} c d)) t ≤ c :=
        fun t => (congrArg (fun z => stdSimplex.asOrderHom z t) (out.maxMap_single c)).le
      have key : ∀ {m : ℕ} (s : ComposableArrows I m) {j j' : Fin (m + 1) →o Fin (n + 1)}
          (e : j = j') (h₀ : ∀ t, c ≤ j t) (h₁ : ∀ t, i ≤ j' t) (h₃ : ∀ t, j t ≤ c)
          (w : ChainSection (s ⋙ x.obj c)) (v : ChainSection (s ⋙ x.obj i)),
          HEq (ChainSection.push (chainTrans x s j c h₀) w)
              (ChainSection.push (chainTrans x s j' i h₁) v) →
            w = ChainSection.push (Functor.whiskerLeft s (x.map (homOfLE h))) v := by
        rintro m s j _ rfl h₀ h₁ h₃ w v hwv
        have := congrArg (ChainSection.push (chainTransBack x s j c h₃)) (eq_of_heq hwv)
        rw [ChainSection.push_push, ChainSection.push_push, chainTrans_back,
          ChainSection.push_id] at this
        rw [this, ← whiskerLeft_map_chainTrans s j h h₁ h₀, Category.assoc, chainTrans_back,
          Category.comp_id]
      exact key _ (congrArg stdSimplex.asOrderHom hj) _ _ hle w v (Sigma.mk.inj_iff.1 hq).2
    refine Family.ofChains_total_ext (Prod.ext rfl (out.maxMap_above J hc)) ?_
    change ChainSection.push _ (ChainSection.push _ (ChainSection.push _ v)) =
      ChainSection.push _ v
    refine (congrArg (ChainSection.push _) (ChainSection.push_push _ _ _)).trans
      ((ChainSection.push_push _ _ _).trans ?_)
    refine congrArg (fun α => ChainSection.push α v) ?_
    have key : ∀ {m : ℕ} (s : ComposableArrows I m) {j j' : Fin (m + 1) →o Fin (n + 1)}
        (e : j = j') (h₀ : ∀ t, c ≤ j t) (h₁ : ∀ t, i ≤ j' t) (e' : chainAt x s j = chainAt x s j'),
        (Functor.whiskerLeft s (x.map (homOfLE h)) ≫ chainTrans x s j c h₀) ≫ eqToHom e' =
          chainTrans x s j' i h₁ := by
      rintro m s j _ rfl h₀ h₁ e'
      rw [eqToHom_refl, Category.comp_id, whiskerLeft_map_chainTrans]
    exact key _ (congrArg stdSimplex.asOrderHom (out.maxMap_above J hc)) _ _ _

/-- Along a chain of paths the canonical system moves a section by the map of the chain. -/
theorem canonicalSystem_along {a b : ULift.{u} (Fin (n + 1))} (h : a.down ≤ b.down)
    {d : SimplexCategoryᵒᵖ} (p : (Chains a b).obj d)
    (z : (diagramObj ψ (x.obj a.down)).left.obj d) :
    (canonicalSystem ψ x).along p z =
      (diagramObjMap ψ (x.map (homOfLE h))).left.app d z := by
  refine (canonicalSystem ψ x).point_eq _ _ _ ?_
  refine Family.ofChains_total_ext
    (Prod.ext rfl ((out.maxMap_single b.down).trans (out.maxMap_ofPath p).symm)) ?_
  change ChainSection.push _ (ChainSection.push _ (ChainSection.push _ z.2)) =
    ChainSection.push _ z.2
  refine (congrArg (ChainSection.push _) (ChainSection.push_push _ _ _)).trans
    ((ChainSection.push_push _ _ _).trans ?_)
  refine congrArg (fun α => ChainSection.push α z.2) ?_
  have key : ∀ {m : ℕ} (s : ComposableArrows I m) {j j' : Fin (m + 1) →o Fin (n + 1)}
      (e : j = j') (h₀ : ∀ t, b.down ≤ j t) (h₁ : ∀ t, a.down ≤ j' t)
      (e' : chainAt x s j = chainAt x s j'),
      (Functor.whiskerLeft s (x.map (homOfLE h)) ≫ chainTrans x s j b.down h₀) ≫ eqToHom e' =
        chainTrans x s j' a.down h₁ := by
    rintro m s j _ rfl h₀ h₁ e'
    rw [eqToHom_refl, Category.comp_id, whiskerLeft_map_chainTrans]
  exact key _ (congrArg stdSimplex.asOrderHom
    ((out.maxMap_single b.down).trans (out.maxMap_ofPath p).symm)) _ _ _

section Kan

/-- The diagrams underlying diagrams of Kan complexes. -/
abbrev kanDiagrams : (I ⥤ InfinityCat.Kan.{u}) ⥤ I ⥤ SSet.{u} :=
  (Functor.whiskeringRight I InfinityCat.Kan.{u} SSet.{u}).obj (ObjectProperty.ι _)

/-- The sections of diagrams of Kan complexes, as left fibrations over `S`. -/
def diagramsToLFib : (I ⥤ InfinityCat.Kan.{u}) ⥤ SSet.LFib S where
  obj F := ⟨diagramObj ψ (kanDiagrams.obj F), Family.isLeft_ofChains fun _ _ => (F.obj _).property⟩
  map φ := ObjectProperty.homMk (diagramObjMap ψ (kanDiagrams.map φ))
  map_id _ := rfl
  map_comp _ _ := rfl

variable {ψ}

/-- The canonical system of a chain of diagrams of Kan complexes, with its family and objects. -/
def canonicalSimplex (ψ : S ⟶ CategoryTheory.nerve I) {d : SimplexCategory}
    (x : ComposableArrows (I ⥤ InfinityCat.Kan.{u}) d.len) : SystemSimplex S d :=
  ⟨systemFamily ψ (x ⋙ kanDiagrams), fun i => ((diagramsToLFib ψ).obj (x.obj i)).obj,
    canonicalSystem ψ (x ⋙ kanDiagrams)⟩

/-- Restricting a chain of diagrams restricts its canonical system. -/
theorem canonicalSimplex_restrict {d e : SimplexCategory} (θ : e ⟶ d)
    (x : ComposableArrows (I ⥤ InfinityCat.Kan.{u}) d.len) :
    canonicalSimplex ψ (x.whiskerLeft θ.toOrderHom.monotone.functor) =
      (canonicalSimplex ψ x).restrict θ := by
  refine SystemSimplex.ext_pull (systemFamily ψ (x ⋙ kanDiagrams)) rfl
    (canonicalSystem ψ (x.whiskerLeft θ.toOrderHom.monotone.functor ⋙ kanDiagrams))
    ((canonicalSystem ψ (x ⋙ kanDiagrams)).restrict θ) fun i => ?_
  refine NatTrans.ext <| funext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_
  obtain ⟨z, J⟩ := z
  refine Eq.trans ?_ ((canonicalSystem ψ (x ⋙ kanDiagrams)).restrictMap_pullMap θ i z J).symm
  have hJ : (SSet.stdSimplex.map θ).app m ((out.maxMap i).app m J) =
      (out.maxMap (θ.toOrderHom i)).app m ((out.image θ.toOrderHom i).app m J) :=
    out.stdSimplex_ext fun j => (out.maxHom_image θ.toOrderHom i J j).symm
  refine Family.ofChains_total_ext (Prod.ext rfl hJ) ?_
  change ChainSection.push _ (ChainSection.push _ z.2) = ChainSection.push _ z.2
  refine (ChainSection.push_push _ _ _).trans ?_
  refine congrArg (fun α => ChainSection.push α z.2) ?_
  have key : ∀ {m : ℕ} (s : ComposableArrows I m) (j : Fin (m + 1) →o Fin (e.len + 1))
      {j' : Fin (m + 1) →o Fin (d.len + 1)} (hj : θ.toOrderHom.comp j = j')
      (h₀ : ∀ t, i ≤ j t) (h₁ : ∀ t, θ.toOrderHom i ≤ j' t)
      (e' : chainAt (x.whiskerLeft θ.toOrderHom.monotone.functor ⋙ kanDiagrams) s j =
        chainAt (x ⋙ kanDiagrams) s j'),
      chainTrans (x.whiskerLeft θ.toOrderHom.monotone.functor ⋙ kanDiagrams) s j i h₀ ≫
          eqToHom e' =
        chainTrans (x ⋙ kanDiagrams) s j' (θ.toOrderHom i) h₁ := by
    rintro m s j _ rfl h₀ h₁ e'
    exact Category.comp_id _
  exact key _ _ (congrArg stdSimplex.asOrderHom hJ) _ _ _

variable (ψ)

/-- **The canonical systems of chains of diagrams of Kan complexes.** -/
def canonicalSystems :
    (CategoryTheory.nerve (I ⥤ InfinityCat.Kan.{u}) : SSet.{u + 1}) ⟶ leftSystems S where
  app d := ↾fun x => (⟨canonicalSimplex ψ x,
    Family.isLeft_ofChains fun _ _ => ((x.obj _).obj _).property,
    fun i => ((diagramsToLFib ψ).obj (x.obj i)).property⟩ :
      {q : SystemSimplex S d.unop // IsLeftSimplex d.unop q})
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext (canonicalSimplex_restrict θ.unop x)

/-- **In left fibrations the canonical systems are the sections of diagrams.** -/
theorem canonicalSystems_toNerve :
    canonicalSystems ψ ≫ leftSystemsToNerve S =
      nerveMap (diagramsToLFib ψ) ≫ CoherentNerve.ofNerve (SSet.LFib S) := by
  refine NatTrans.ext <| funext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine CoherentNerve.enrichedFunctor_ext_of_sigma fun i j d p => ?_
  refine congrArg (fun v => (⟨(diagramsToLFib ψ).obj (x.obj i.as.down),
    (diagramsToLFib ψ).obj (x.obj j.as.down), v⟩ :
      Σ A B : SSet.LFib S, (SSet.overSHom A.obj B.obj).obj d)) ?_
  exact System.value_ext fun k f z =>
    canonicalSystem_along ψ (x ⋙ kanDiagrams) ((p.obj 0).left_le j.as (p.obj 0).right) _ z

end Kan

end InfinityCat.LeftStraighten
