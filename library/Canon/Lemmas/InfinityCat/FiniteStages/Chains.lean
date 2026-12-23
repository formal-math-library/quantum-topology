import Canon.Lemmas.InfinityCat.FiniteStages.Values

/-!
# Chains of finite stages

A chain of finite stages is determined by the chain of the lengths of its lists, the indices of
its last list, and the value at its first list; maps of formal coproducts act on the last two.

## Main definitions

* `InfinityCat.FiniteStages.Arity`: the category of lengths.
* `InfinityCat.FiniteStages.ChainData`, `InfinityCat.FiniteStages.chainEquiv`
-/

universe u v w

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.FiniteStages

variable {C : Type v} [Category.{w} C] (G : FormalCoproduct.{u} C ⥤ Type u)
  {X Y : FormalCoproduct.{u} C}

/-- The lengths of lists, with the maps of lists as morphisms. -/
structure Arity : Type u where
  /-- The length. -/
  len : ℕ

instance : Category.{u} Arity.{u} where
  Hom a b := Label.{u} a.len → Label.{u} b.len
  id _ := id
  comp f g := g ∘ f

/-- The length of the list of a stage. -/
def arityFunctor (X : FormalCoproduct.{u} C) : Stage G X ⥤ Arity.{u} where
  obj e := ⟨e.arity⟩
  map f := f.φ

variable {r : ℕ}

/-- The map of lists from the first to the last one of a chain. -/
abbrev firstToLast (c : ComposableArrows Arity.{u} r) :
    Label.{u} (c.obj 0).len → Label (c.obj (Fin.last r)).len :=
  c.map (homOfLE (Fin.zero_le _))

theorem map_comp_map (c : ComposableArrows Arity.{u} r) {i j l : Fin (r + 1)} (f : i ⟶ j)
    (g : j ⟶ l) (h : i ⟶ l) :
    (c.map g : Label.{u} _ → Label.{u} _) ∘ c.map f = c.map h := by
  rw [show h = f ≫ g from Subsingleton.elim _ _, c.map_comp]
  rfl

/-- The indices of the last list of a chain and a value at the first one. -/
abbrev ChainData (c : ComposableArrows Arity.{u} r) (X : FormalCoproduct.{u} C) : Type u :=
  Σ s : Label (c.obj (Fin.last r)).len → X.I, G.obj (restrict X (s ∘ firstToLast c))

variable {G}

theorem map_restrictMap {ι κ μ : Type u} {s : ι → X.I} {s' : κ → X.I} {s'' : μ → X.I}
    {φ : ι → κ} {ψ : κ → μ} {χ : ι → μ} (hχ : ψ ∘ φ = χ) (h : s' ∘ φ = s) (h' : s'' ∘ ψ = s')
    (u : G.obj (restrict X s)) :
    G.map (restrictMap ψ h') (G.map (restrictMap φ h) u) =
      G.map (restrictMap χ (show s'' ∘ χ = s by rw [← hχ, ← h, ← h']; rfl)) u := by
  subst hχ
  rw [← Functor.map_comp_apply, restrictMap_comp]

theorem map_restrictMap_eq_self {ι : Type u} {s : ι → X.I} {φ : ι → ι} (hφ : φ = id)
    (h : s ∘ φ = s) (u : G.obj (restrict X s)) : G.map (restrictMap φ h) u = u := by
  subst hφ
  exact Functor.map_id_apply G _ u

theorem stage_ext {m : ℕ} {s s' : Label m → X.I} {u : G.obj (restrict X s)}
    {u' : G.obj (restrict X s')} (h : s = s') (hu : G.map (restrictMap id h.symm) u = u') :
    (⟨m, s, u⟩ : Stage G X) = ⟨m, s', u'⟩ := by
  subst h hu
  exact congrArg (Stage.mk m s) (Functor.map_id_apply G _ u).symm

theorem chainData_ext {c : ComposableArrows Arity.{u} r} {d d' : ChainData G c X} (h : d.1 = d'.1)
    (hu : G.map (restrictMap id (congrArg (· ∘ firstToLast c) h.symm)) d.2 = d'.2) : d = d' := by
  obtain ⟨s, u⟩ := d
  obtain ⟨s', u'⟩ := d'
  obtain rfl : s = s' := h
  exact congrArg (Sigma.mk s) ((Functor.map_id_apply G _ u).symm.trans hu)

/-- The chain of stages with given data. -/
abbrev ofChainData (c : ComposableArrows Arity.{u} r) (d : ChainData G c X) :
    ComposableArrows (Stage G X) r where
  obj i := ⟨(c.obj i).len, d.1 ∘ c.map (homOfLE (Fin.le_last i)),
    G.map (restrictMap (c.map (homOfLE (Fin.zero_le i)))
      ((Function.comp_assoc d.1 _ _).trans (congrArg (d.1 ∘ ·) (map_comp_map c _ _ _)))) d.2⟩
  map {i j} g := ⟨c.map g,
    (Function.comp_assoc d.1 _ _).trans (congrArg (d.1 ∘ ·) (map_comp_map c g _ _)),
    map_restrictMap (map_comp_map c _ g _) _ _ _⟩
  map_id i := Stage.hom_ext (c.map_id i)
  map_comp f g := Stage.hom_ext (c.map_comp f g)

variable (G)

/-- The data of a chain of stages. -/
abbrev toChainData (e : ComposableArrows (Stage G X) r) :
    Σ c : ComposableArrows Arity.{u} r, ChainData G c X :=
  ⟨e ⋙ arityFunctor G X, (e.obj (Fin.last r)).label,
    G.map (restrictMap id (e.map (homOfLE (Fin.zero_le (Fin.last r)))).comm) (e.obj 0).value⟩

theorem ofChainData_toChainData (e : ComposableArrows (Stage G X) r) :
    ofChainData (toChainData G e).1 (toChainData G e).2 = e := by
  have hobj : ∀ i, (ofChainData (toChainData G e).1 (toChainData G e).2).obj i = e.obj i :=
    fun i => by
    refine stage_ext (e.map (homOfLE (Fin.le_last i))).comm ?_
    refine Eq.trans ?_ (e.map (homOfLE (Fin.zero_le i))).map_value
    exact (congrArg (G.map (restrictMap id _))
      (map_restrictMap (Function.comp_id _) _ _ _)).trans (map_restrictMap (Function.id_comp _) _ _ _)
  refine CategoryTheory.Functor.ext hobj fun i j g => Stage.hom_ext ?_
  funext l
  exact (φ_conj G (hobj i) (e.map g) (hobj j).symm l).symm

theorem toChainData_ofChainData (c : ComposableArrows Arity.{u} r) (d : ChainData G c X) :
    toChainData G (ofChainData c d) = ⟨c, d⟩ := by
  refine congrArg (Sigma.mk c) (chainData_ext
    (congrArg (d.1 ∘ ·) (show (c.map (homOfLE (Fin.le_last (Fin.last r))) :
      Label.{u} _ → Label.{u} _) = id from c.map_id _)) ?_)
  have h₀ : (c.map (homOfLE (Fin.zero_le (0 : Fin (r + 1)))) : Label.{u} _ → Label.{u} _) = id :=
    c.map_id _
  exact (map_restrictMap (Function.id_comp id) _ _ _).trans
    ((map_restrictMap (Function.id_comp _) _ _ _).trans (map_restrictMap_eq_self h₀ _ _))

/-- Chains of stages are their data. -/
abbrev chainEquiv (X : FormalCoproduct.{u} C) (r : ℕ) :
    ComposableArrows (Stage G X) r ≃ Σ c : ComposableArrows Arity.{u} r, ChainData G c X where
  toFun := toChainData G
  invFun d := ofChainData d.1 d.2
  left_inv := ofChainData_toChainData G
  right_inv d := toChainData_ofChainData G d.1 d.2

/-- A map of formal coproducts acts on the data of chains. -/
abbrev ChainData.push (f : X ⟶ Y) {c : ComposableArrows Arity.{u} r} (d : ChainData G c X) :
    ChainData G c Y :=
  ⟨f.f ∘ d.1, G.map (restrictHom f _) d.2⟩

theorem toChainData_push (f : X ⟶ Y) (e : ComposableArrows (Stage G X) r) :
    toChainData G (e ⋙ pushFunctor G f) =
      ⟨(toChainData G e).1, (toChainData G e).2.push G f⟩ := by
  refine congrArg (fun u => (⟨e ⋙ arityFunctor G X, f.f ∘ (e.obj (Fin.last r)).label, u⟩ :
    Σ c : ComposableArrows Arity.{u} r, ChainData G c Y)) ?_
  exact ((Functor.map_comp_apply G _ _ _).symm.trans (congrArg (fun h => G.map h (e.obj 0).value)
    (restrictMap_restrictHom f id (e.map (homOfLE (Fin.zero_le (Fin.last r)))).comm).symm)).trans
    (Functor.map_comp_apply G _ _ _)

end InfinityCat.FiniteStages
