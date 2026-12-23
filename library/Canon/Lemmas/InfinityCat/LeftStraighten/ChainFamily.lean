import Canon.Lemmas.InfinityCat.LeftStraighten.Universe
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Category.ULift

/-!
# The family of a chain of simplicial sets at every simplex

A chain `C` of simplicial sets has sections: simplices of the values at the last vertices of all
operators into the chain, compatible as in the relative nerve.  A map from a simplicial set `B` to
the nerve of simplicial sets gives a chain at every simplex, and the sections form a family over
`B`, strictly compatible with restriction; it is left when the values are Kan complexes.

## Main definitions and results

* `InfinityCat.LeftStraighten.ChainSection`, with `push` and `comap`.
* `InfinityCat.LeftStraighten.Family.ofChains`, with `Family.ofChains_pull`.
* `InfinityCat.LeftStraighten.Family.isLeft_ofChains`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat.LeftStraighten

variable {m l : ℕ}

/-- A section of a chain of simplicial sets: for every operator into the chain a simplex of the
value at its last vertex, compatibly with the operators. -/
@[ext]
structure ChainSection (C : ComposableArrows SSet.{u} m) : Type u where
  /-- The simplex at an operator. -/
  val : ∀ (k : SimplexCategory) (θ : k ⟶ ⦋m⦌),
    (C.obj (θ.toOrderHom (Fin.last k.len))).obj (op k)
  compat : ∀ (k j : SimplexCategory) (φ : j ⟶ k) (θ : k ⟶ ⦋m⦌),
    (C.map (homOfLE (θ.toOrderHom.monotone (Fin.le_last _)))).app (op j) (val j (φ ≫ θ)) =
      (C.obj (θ.toOrderHom (Fin.last k.len))).map φ.op (val k θ)

namespace ChainSection

variable {C C' C'' : ComposableArrows SSet.{u} m}

/-- The image of a section under a map of chains. -/
def push (α : C ⟶ C') (x : ChainSection C) : ChainSection C' where
  val k θ := (α.app _).app (op k) (x.val k θ)
  compat k j φ θ := by
    refine Eq.trans ?_ (NatTrans.naturality_apply (α.app _) φ.op (x.val k θ))
    rw [← x.compat k j φ θ]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality _) (op j)) _).symm

@[simp]
theorem push_id (x : ChainSection C) : push (𝟙 C) x = x := rfl

theorem push_push (α : C ⟶ C') (β : C' ⟶ C'') (x : ChainSection C) :
    push β (push α x) = push (α ≫ β) x := rfl

theorem push_eqToHom_trans (h : C = C') (h' : C' = C'') (x : ChainSection C) :
    push (eqToHom h') (push (eqToHom h) x) = push (eqToHom (h.trans h')) x := by
  rw [push_push, eqToHom_trans]

/-- The restriction of a section along an operator. -/
def comap (f : ⦋l⦌ ⟶ ⦋m⦌) (x : ChainSection C) :
    ChainSection (C.whiskerLeft f.toOrderHom.monotone.functor) where
  val k θ := x.val k (θ ≫ f)
  compat k j φ θ := x.compat k j φ (θ ≫ f)

theorem comap_push (f : ⦋l⦌ ⟶ ⦋m⦌) (α : C ⟶ C') (x : ChainSection C) :
    comap f (push α x) = push (Functor.whiskerLeft f.toOrderHom.monotone.functor α) (comap f x) :=
  rfl

theorem comap_push_eqToHom (f : ⦋l⦌ ⟶ ⦋m⦌) (h : C = C') (x : ChainSection C) :
    comap f (push (eqToHom h) x) =
      push (eqToHom (congrArg (fun D : ComposableArrows SSet.{u} m =>
        D.whiskerLeft f.toOrderHom.monotone.functor) h)) (comap f x) := by
  subst h
  rfl

theorem comap_comap {j : ℕ} (g : ⦋j⦌ ⟶ ⦋l⦌) (f : ⦋l⦌ ⟶ ⦋m⦌) (x : ChainSection C) :
    comap g (comap f x) = comap (g ≫ f) x :=
  rfl

/-- Simplices of a section at equal operators are identified by the identity of the values. -/
theorem val_congr (x : ChainSection C) {k : SimplexCategory} {θ θ' : k ⟶ ⦋m⦌} (e : θ' = θ)
    (f : C.obj (θ'.toOrderHom (Fin.last k.len)) ⟶ C.obj (θ.toOrderHom (Fin.last k.len)))
    (hf : f = eqToHom (by rw [e])) : f.app (op k) (x.val k θ') = x.val k θ := by
  subst e hf
  rfl

/-- Restriction along the identity, moved back, does nothing. -/
theorem push_comap_id (h : C.whiskerLeft (𝟙 ⦋m⦌ : ⦋m⦌ ⟶ ⦋m⦌).toOrderHom.monotone.functor = C)
    (x : ChainSection C) : push (eqToHom h) (comap (𝟙 _) x) = x := by
  refine ChainSection.ext (funext fun k => funext fun θ => ?_)
  exact x.val_congr (Category.comp_id θ) ((eqToHom h).app (θ.toOrderHom (Fin.last k.len)))
    (eqToHom_app h _)

end ChainSection

namespace Family

variable {B B' : SSet.{u}}
  (γ : SSet.uliftFunctor.{u + 1, u}.obj B ⟶ (CategoryTheory.nerve SSet.{u} : SSet.{u + 1}))

/-- The chain of a map to the nerve of simplicial sets at a simplex. -/
abbrev chainOf {d : SimplexCategoryᵒᵖ} (b : B.obj d) : ComposableArrows SSet.{u} d.unop.len :=
  γ.app d ⟨b⟩

theorem chainOf_map {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (b : B.obj d) :
    chainOf γ (B.map θ b) = (chainOf γ b).whiskerLeft θ.unop.toOrderHom.monotone.functor :=
  NatTrans.naturality_apply γ θ (⟨b⟩ : (SSet.uliftFunctor.{u + 1, u}.obj B).obj d)

/-- The family of sections of the chains of a map to the nerve of simplicial sets. -/
def ofChains : Family B where
  Fibre b := ChainSection (chainOf γ b)
  act {d d' b b'} θ h x :=
    ChainSection.push (eqToHom (by rw [← h, chainOf_map]))
      (ChainSection.comap θ.unop x)
  act_id {d b} h x := ChainSection.push_comap_id _ x
  act_act {d d' d'' b b' b''} θ h θ' h' x :=
    (congrArg (ChainSection.push _) (ChainSection.comap_push_eqToHom θ'.unop _ _)).trans
      (ChainSection.push_eqToHom_trans _ _ _)

variable {γ}

/-- Restricting the family of chains is taking the family of the restricted chains. -/
theorem ofChains_pull (γ : SSet.uliftFunctor.{u + 1, u}.obj B ⟶
    (CategoryTheory.nerve SSet.{u} : SSet.{u + 1})) (f : B' ⟶ B) :
    (ofChains γ).pull f = ofChains (SSet.uliftFunctor.{u + 1, u}.map f ≫ γ) :=
  rfl

section Left

/-- A compatible choice of simplices on a horn, in the values at the last vertices, extends to a
section of the chain when the last value is a Kan complex. -/
theorem exists_chainSection_of_horn {n : ℕ} {C : ComposableArrows SSet.{u} (n + 1)}
    {i : Fin (n + 2)} (hi : i ≠ Fin.last (n + 1))
    (hK : KanComplex (C.obj (Fin.last (n + 1))))
    (u : ∀ (k : SimplexCategory) (θ : k ⟶ ⦋n + 1⦌), stdSimplex.objEquiv.symm θ ∈
        (horn.{u} (n + 1) i).obj (op k) → (C.obj (θ.toOrderHom (Fin.last k.len))).obj (op k))
    (hu : ∀ (k j : SimplexCategory) (φ : j ⟶ k) (θ : k ⟶ ⦋n + 1⦌) (hθ) (hθ'),
      (C.map (homOfLE (θ.toOrderHom.monotone (Fin.le_last _)))).app (op j) (u j (φ ≫ θ) hθ') =
        (C.obj (θ.toOrderHom (Fin.last k.len))).map φ.op (u k θ hθ)) :
    ∃ x : ChainSection C, ∀ k θ hθ, x.val k θ = u k θ hθ := by
  classical
  have hmem : ∀ {k j : SimplexCategory} (φ : j ⟶ k) (θ : k ⟶ ⦋n + 1⦌),
      stdSimplex.objEquiv.symm θ ∈ (horn.{u} (n + 1) i).obj (op k) →
        stdSimplex.objEquiv.symm (φ ≫ θ) ∈ (horn.{u} (n + 1) i).obj (op j) :=
    fun φ θ h => (horn.{u} (n + 1) i).map φ.op h
  let w : (horn.{u} (n + 1) i : SSet.{u}) ⟶ C.obj (Fin.last (n + 1)) :=
    { app := fun d => ↾fun a =>
        (C.map (homOfLE (Fin.le_last _))).app d
          (u d.unop (stdSimplex.objEquiv a.1) (by rw [Equiv.symm_apply_apply]; exact a.2))
      naturality := fun d d' φ => ConcreteCategory.hom_ext _ _ fun a => by
        have key := hu d.unop d'.unop φ.unop (stdSimplex.objEquiv a.1)
          (by rw [Equiv.symm_apply_apply]; exact a.2)
          (hmem φ.unop _ (by rw [Equiv.symm_apply_apply]; exact a.2))
        refine Eq.trans ?_ (NatTrans.naturality_apply (C.map (homOfLE (Fin.le_last _))) φ _)
        refine Eq.trans ?_ (congrArg ((C.map _).app d') key)
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (C.map_comp
          (homOfLE ((stdSimplex.objEquiv a.1).toOrderHom.monotone (Fin.le_last _)))
          (homOfLE (Fin.le_last _))) d') _ }
  obtain ⟨y, hy⟩ := @KanComplex.hornFilling _ hK n i w
  let Y := yonedaEquiv y
  have hyθ : ∀ (k : SimplexCategory) (θ : k ⟶ ⦋n + 1⦌) (hθ),
      (C.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k.len))))).app (op k) (u k θ hθ) =
        (C.obj (Fin.last (n + 1))).map θ.op Y := fun k θ hθ => by
    refine (congrArg (fun g : (horn.{u} (n + 1) i : SSet.{u}) ⟶ _ =>
      g.app (op k) ⟨stdSimplex.objEquiv.symm θ, hθ⟩) hy).trans ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply y θ.op _)
    refine congrArg (y.app (op k)) ?_
    exact (congrArg stdSimplex.objEquiv.symm (Category.comp_id θ)).symm
  have hlast : ∀ (k : SimplexCategory) (θ : k ⟶ ⦋n + 1⦌),
      stdSimplex.objEquiv.symm θ ∉ (horn.{u} (n + 1) i).obj (op k) →
        θ.toOrderHom (Fin.last k.len) = Fin.last (n + 1) := fun k θ ha => by
    rw [mem_horn_iff, not_not] at ha
    rcases (ha ▸ Set.mem_univ (Fin.last (n + 1)) :
        Fin.last (n + 1) ∈ Set.range (stdSimplex.asOrderHom (stdSimplex.objEquiv.symm θ)) ∪ {i})
      with ⟨z, hz⟩ | h
    · exact le_antisymm (Fin.le_last _) (hz ▸ θ.toOrderHom.monotone (Fin.le_last z))
    · exact absurd h.symm hi
  refine ⟨⟨fun k θ => if hθ : stdSimplex.objEquiv.symm θ ∈ (horn.{u} (n + 1) i).obj (op k)
      then u k θ hθ else (C.map (eqToHom (hlast k θ hθ).symm)).app (op k)
        ((C.obj (Fin.last (n + 1))).map θ.op Y), fun k j φ θ => ?_⟩, fun k θ hθ => dif_pos hθ⟩
  by_cases hθ : stdSimplex.objEquiv.symm θ ∈ (horn.{u} (n + 1) i).obj (op k)
  · rw [dif_pos hθ, dif_pos (hmem φ θ hθ)]
    exact hu k j φ θ hθ (hmem φ θ hθ)
  rw [dif_neg hθ]
  have cast_map : ∀ {a b : Fin (n + 2)} (f g : a ⟶ b) (z : (C.obj a).obj (op j)),
      (C.map f).app (op j) z = (C.map g).app (op j) z := fun f g z => by
    rw [Subsingleton.elim f g]
  have map_map : ∀ {a b c : Fin (n + 2)} (f : a ⟶ b) (g : b ⟶ c) (z : (C.obj a).obj (op j)),
      (C.map g).app (op j) ((C.map f).app (op j) z) = (C.map (f ≫ g)).app (op j) z :=
    fun f g z => by rw [C.map_comp]; rfl
  refine Eq.trans ?_ (NatTrans.naturality_apply (C.map (eqToHom (hlast k θ hθ).symm)) φ.op _)
  rw [← Functor.map_comp_apply, ← op_comp]
  by_cases hφ : stdSimplex.objEquiv.symm (φ ≫ θ) ∈ (horn.{u} (n + 1) i).obj (op j)
  · rw [dif_pos hφ, ← hyθ j (φ ≫ θ) hφ]
    refine Eq.trans ?_ (map_map _ _ _).symm
    exact cast_map _ _ _
  · rw [dif_neg hφ]
    refine (map_map _ _ _).trans ?_
    exact cast_map _ _ _

end Left

/-- **The family of chains of Kan complexes is left.** -/
theorem isLeft_ofChains
    (hγ : ∀ {d : SimplexCategoryᵒᵖ} (b : B.obj d) (t : Fin (d.unop.len + 1)),
      KanComplex ((chainOf γ b).obj t)) : (ofChains γ).IsLeft := by
  rintro _ _ _ ⟨i, hi⟩
  rename_i n
  refine ⟨fun {a t} sq => ?_⟩
  obtain ⟨b, rfl⟩ := yonedaEquiv.symm.surjective t
  let hb : ∀ {k : SimplexCategory} (θ : k ⟶ ⦋n + 1⦌) (hθ : stdSimplex.objEquiv.symm θ ∈
      (horn.{u} (n + 1) i).obj (op k)),
      (a.app (op k) ⟨_, hθ⟩).1 = B.map θ.op b := fun θ hθ =>
    (congrArg (fun g : (horn.{u} (n + 1) i : SSet.{u}) ⟶ B => g.app _ ⟨_, hθ⟩) sq.w)
  let v : ∀ {k : SimplexCategory} (θ : k ⟶ ⦋n + 1⦌) (hθ : stdSimplex.objEquiv.symm θ ∈
      (horn.{u} (n + 1) i).obj (op k)),
      ChainSection ((chainOf γ b).whiskerLeft θ.toOrderHom.monotone.functor) :=
    fun θ hθ => ChainSection.push (eqToHom (by rw [hb θ hθ]; exact chainOf_map γ θ.op b))
      (a.app _ ⟨_, hθ⟩).2
  have hv : ∀ {k j : SimplexCategory} (φ : j ⟶ k) (θ : k ⟶ ⦋n + 1⦌) (hθ) (hθ'),
      v (φ ≫ θ) hθ' = ChainSection.comap φ (v θ hθ) := fun {k j} φ θ hθ hθ' => by
    have hnat : a.app (op j) ⟨_, hθ'⟩ = (ofChains γ).total.map φ.op (a.app (op k) ⟨_, hθ⟩) :=
      (congrArg (a.app (op j)) (show (⟨_, hθ'⟩ : (horn.{u} (n + 1) i : SSet.{u}).obj (op j)) =
        (horn.{u} (n + 1) i : SSet.{u}).map φ.op ⟨_, hθ⟩ from Subtype.ext rfl)).trans
        (NatTrans.naturality_apply a φ.op _)
    have key : ∀ (p : (ofChains γ).total.obj (op j)) (_ : p = (ofChains γ).total.map φ.op
        (a.app (op k) ⟨_, hθ⟩)) (e : chainOf γ p.1 =
          (chainOf γ b).whiskerLeft (φ ≫ θ).toOrderHom.monotone.functor),
        ChainSection.push (eqToHom e) p.2 = ChainSection.comap φ (v θ hθ) := by
      rintro _ rfl e
      refine (ChainSection.push_eqToHom_trans _ _ _).trans ?_
      exact (ChainSection.comap_push_eqToHom φ
        ((congrArg (chainOf γ) (hb θ hθ)).trans (chainOf_map γ θ.op b))
        (a.app (op k) ⟨_, hθ⟩).2).symm
    exact key _ hnat _
  obtain ⟨x, hx⟩ := exists_chainSection_of_horn hi.ne (hγ b _)
    (fun k θ hθ => (v θ hθ).val k (𝟙 k)) fun k j φ θ hθ hθ' => by
      refine Eq.trans ?_ ((v θ hθ).compat k j φ (𝟙 k))
      rw [hv φ θ hθ hθ']
      rfl
  let L : (Δ[n + 1] : SSet.{u}) ⟶ (ofChains γ).total :=
    yonedaEquiv.symm (⟨b, x⟩ : (ofChains γ).total.obj (op ⦋n + 1⦌))
  refine ⟨⟨⟨L, ?_, ?_⟩⟩⟩
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
    obtain ⟨z, hz⟩ := z
    obtain ⟨θ, rfl⟩ := stdSimplex.objEquiv.symm.surjective z
    change (ofChains γ).total.map θ.op ⟨b, x⟩ = a.app d ⟨_, hz⟩
    have hvx : ChainSection.comap θ x = v θ hz := by
      refine ChainSection.ext (funext fun k => funext fun φ => ?_)
      have hφ : stdSimplex.objEquiv.symm (φ ≫ θ) ∈ (horn.{u} (n + 1) i).obj (op k) :=
        (horn.{u} (n + 1) i).map φ.op hz
      refine (hx k (φ ≫ θ) hφ).trans ((congrArg (fun s => s.val k (𝟙 k)) (hv φ θ hz hφ)).trans ?_)
      exact (v θ hz).val_congr (Category.id_comp φ) (𝟙 _) (eqToHom_refl _ _).symm
    refine (ofChains γ).total_ext (hb θ hz).symm
      (((ofChains γ).transport_act θ.op rfl _ _).trans ?_)
    refine (congrArg (ChainSection.push _) hvx).trans ?_
    exact ChainSection.push_eqToHom_trans _ _ _
  · exact yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      ((congrArg _ (Equiv.apply_symm_apply _ _)).trans (Equiv.apply_symm_apply _ _).symm))

end Family

end InfinityCat.LeftStraighten
