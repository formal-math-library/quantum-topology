import Canon.Lemmas.CobordismProgram.Bisimplicial.Diagonal
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.SigmaWeakEquivalence

/-!
# Maps of simplicial sets with weakly contractible slices

Let `i : N ⟶ X` be a map of simplicial sets, where the simplices of `X` are given on all ordered
sets.  If for each simplex `σ` of `X` the simplicial set of simplices of `N` joined to `σ` in `X` is
weakly contractible, then `i` is a weak homotopy equivalence: the simplices of `N` joined to a
simplex of `X` form a bisimplicial set, whose diagonal is equivalent to `N` and to `X`.

## Main definitions

* `FurtherProofs.MultifusionClassification.OrderSimplices`: simplices on all ordered sets.
* `FurtherProofs.MultifusionClassification.Join P Q`: the elements of `P` followed by those of
  `Q`.

## Main results

* `FurtherProofs.MultifusionClassification.isWeakEquivalence_of_join`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

namespace FurtherProofs.MultifusionClassification

/-- Simplices on all ordered sets, with their reindexing along monotone maps. -/
structure OrderSimplices where
  /-- The simplices on an ordered set. -/
  obj (I : Type) [Preorder I] : Type u
  /-- Reindexing. -/
  map {I J : Type} [Preorder I] [Preorder J] (f : J →o I) : obj I → obj J
  map_id {I : Type} [Preorder I] (x : obj I) : map OrderHom.id x = x
  map_comp {I J K : Type} [Preorder I] [Preorder J] [Preorder K] (f : J →o I) (g : K →o J)
    (x : obj I) : map g (map f x) = map (f.comp g) x

/-- The simplicial set of the simplices on the finite ordinals. -/
def OrderSimplices.toSSet (S : OrderSimplices.{u}) : SSet.{u} where
  obj n := S.obj (Fin (n.unop.len + 1))
  map θ := ↾(S.map θ.unop.toOrderHom)
  map_id _ := ConcreteCategory.hom_ext _ _ fun x => S.map_id x
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun x => (S.map_comp _ _ x).symm

/-- The elements of `P` followed by those of `Q`. -/
inductive Join (P Q : Type)
  /-- The elements of `P`. -/
  | front (i : P)
  /-- The elements of `Q`. -/
  | back (j : Q)

namespace Join

variable {P Q P' Q' : Type} [Preorder P] [Preorder Q] [Preorder P'] [Preorder Q']

instance : Preorder (Join P Q) where
  le
    | front i, front i' => i ≤ i'
    | front _, back _ => True
    | back _, front _ => False
    | back j, back j' => j ≤ j'
  le_refl
    | front i => le_refl i
    | back j => le_refl j
  le_trans
    | front _, front _, front _, h, h' => le_trans (α := P) h h'
    | front _, front _, back _, _, _ => trivial
    | front _, back _, back _, _, _ => trivial
    | back _, back _, back _, h, h' => le_trans (α := Q) h h'

/-- The inclusion of the first part. -/
def frontHom : P →o Join P Q := ⟨front, fun _ _ h => h⟩

/-- The inclusion of the second part. -/
def backHom : Q →o Join P Q := ⟨back, fun _ _ h => h⟩

/-- The map of joins given by maps of the parts. -/
def map (f : P →o P') (g : Q →o Q') : Join P Q →o Join P' Q' where
  toFun
    | front i => front (f i)
    | back j => back (g j)
  monotone'
    | front _, front _, h => f.monotone h
    | front _, back _, _ => trivial
    | back _, back _, h => g.monotone h

/-- The elements of the first part, the second part being moved to the last of them. -/
def collapse {m : ℕ} : Join (Fin (m + 1)) Q →o Fin (m + 1) where
  toFun
    | front i => i
    | back _ => Fin.last m
  monotone'
    | front _, front _, h => h
    | front i, back _, _ => Fin.le_last i
    | back _, back _, _ => le_rfl

/-- The elements of the second part at which `t` vanishes are moved to the last one of the first
part. -/
def cut {m : ℕ} (t : Q →o Fin 2) : Join (Fin (m + 1)) Q →o Join (Fin (m + 1)) Q where
  toFun
    | front i => front i
    | back j => if t j = 0 then front (Fin.last m) else back j
  monotone' := by
    rintro (i | j) (i' | j') h
    · exact h
    · change front i ≤ if t j' = 0 then front (Fin.last m) else back j'
      split_ifs
      exacts [Fin.le_last i, trivial]
    · exact h.elim
    · change (if t j = 0 then front (Fin.last m) else back j) ≤
        if t j' = 0 then front (Fin.last m) else back j'
      have hj : t j ≤ t j' := t.monotone h
      split_ifs with h₀ h₁ h₁
      · exact le_rfl
      · trivial
      · exact absurd (Fin.le_zero_iff.1 (h₁ ▸ hj)) h₀
      · exact h

/-- The elements of the first part at which `t` vanishes and those of the second part at which it
does not. -/
def mix (t : P →o Fin 2) : P →o Join P P where
  toFun j := if t j = 0 then front j else back j
  monotone' j j' h := by
    change (if t j = 0 then front j else back j) ≤ if t j' = 0 then front j' else back j'
    have hj : t j ≤ t j' := t.monotone h
    split_ifs with h₀ h₁ h₁
    · exact h
    · trivial
    · exact absurd (Fin.le_zero_iff.1 (h₁ ▸ hj)) h₀
    · exact h

end Join

variable (S : OrderSimplices.{u}) {N : SSet.{u}} (i : N ⟶ S.toSSet)

/-- The simplices of `N` of one degree joined to simplices of another degree. -/
abbrev Joined (p q : SimplexCategoryᵒᵖ) : Type u :=
  {x : N.obj p × S.obj (Join (Fin (p.unop.len + 1)) (Fin (q.unop.len + 1))) //
    S.map Join.frontHom x.2 = i.app p x.1}

/-- The reindexing of joined simplices. -/
def Joined.map {p q p' q' : SimplexCategoryᵒᵖ} (θ : p ⟶ p') (η : q ⟶ q') (x : Joined S i p q) :
    Joined S i p' q' :=
  ⟨(N.map θ x.1.1, S.map (Join.map θ.unop.toOrderHom η.unop.toOrderHom) x.1.2), by
    have h := NatTrans.naturality_apply i θ x.1.1
    rw [h, ← x.2]
    change _ = S.map θ.unop.toOrderHom (S.map Join.frontHom x.1.2)
    rw [S.map_comp, S.map_comp]
    rfl⟩

theorem Joined.map_id {p q : SimplexCategoryᵒᵖ} (x : Joined S i p q) :
    Joined.map S i (𝟙 p) (𝟙 q) x = x := by
  refine Subtype.ext (Prod.ext (by simp [Joined.map]) ?_)
  refine Eq.trans (congrArg (fun f => S.map f x.1.2) ?_) (S.map_id _)
  ext (_ | _) <;> rfl

theorem Joined.map_map {p q p' q' p'' q'' : SimplexCategoryᵒᵖ} (θ : p ⟶ p') (η : q ⟶ q')
    (θ' : p' ⟶ p'') (η' : q' ⟶ q'') (x : Joined S i p q) :
    Joined.map S i θ' η' (Joined.map S i θ η x) = Joined.map S i (θ ≫ θ') (η ≫ η') x := by
  refine Subtype.ext (Prod.ext (by simp [Joined.map]) ?_)
  refine Eq.trans (S.map_comp _ _ _) (congrArg (fun f => S.map f x.1.2) ?_)
  ext (_ | _) <;> rfl

theorem Joined.map_comm {p q p' q' : SimplexCategoryᵒᵖ} (θ : p ⟶ p') (η : q ⟶ q')
    (x : Joined S i p q) : Joined.map S i θ (𝟙 q') (Joined.map S i (𝟙 p) η x) =
      Joined.map S i (𝟙 p') η (Joined.map S i θ (𝟙 q) x) := by
  rw [Joined.map_map, Joined.map_map, Category.comp_id, Category.id_comp, Category.id_comp,
    Category.comp_id]

/-- The joined simplices, as a bisimplicial set. -/
def joined : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj q :=
    { obj := fun p => Joined S i p q
      map := fun θ => ↾(Joined.map S i θ (𝟙 q))
      map_id := fun _ => ConcreteCategory.hom_ext _ _ fun x => Joined.map_id S i x
      map_comp := fun θ θ' => ConcreteCategory.hom_ext _ _ fun x => by
        exact (Joined.map_map S i θ (𝟙 q) θ' (𝟙 q) x).symm }
  map η :=
    { app := fun p => ↾(Joined.map S i (𝟙 p) η)
      naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun x =>
        (Joined.map_comm S i θ η x).symm }
  map_id _ := NatTrans.ext <| funext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
    Joined.map_id S i x
  map_comp η η' := NatTrans.ext <| funext fun p => ConcreteCategory.hom_ext _ _ fun x => by
    exact (Joined.map_map S i (𝟙 p) η (𝟙 p) η' x).symm

/-- The simplex of `X` of a joined simplex. -/
def joinedBack : joined S i ⟶ S.toSSet ⋙ discrete where
  app q :=
    { app := fun _ => ↾fun x => S.map Join.backHom x.1.2
      naturality := fun p p' θ => ConcreteCategory.hom_ext _ _ fun x => by
        change S.map Join.backHom (S.map _ x.1.2) = S.map Join.backHom x.1.2
        rw [S.map_comp]
        rfl }
  naturality q q' η := NatTrans.ext <| funext fun p => ConcreteCategory.hom_ext _ _ fun x => by
    change S.map Join.backHom (S.map _ x.1.2) = S.map η.unop.toOrderHom (S.map Join.backHom x.1.2)
    rw [S.map_comp, S.map_comp]
    rfl

/-- The simplex of `N` of a joined simplex. -/
def joinedFront : (joined S i).flip ⟶ N ⋙ discrete where
  app p := { app := fun _ => ↾fun x => x.1.1
             naturality := fun q q' η => ConcreteCategory.hom_ext _ _ fun x => by
              exact Functor.map_id_apply N p x.1.1 }
  naturality _ _ _ := rfl

/-- The homotopy that moves a joined simplex to the last vertex of the simplex of `N`. -/
noncomputable def joinedFrontHomotopy (p : SimplexCategoryᵒᵖ) :
    (joined S i).flip.obj p ⊗ (Δ[1] : SSet.{u}) ⟶ (joined S i).flip.obj p where
  app q := ↾fun z => ⟨(z.1.1.1, S.map (Join.cut (SSet.stdSimplex.asOrderHom z.2)) z.1.1.2), by
    rw [← z.1.2, S.map_comp]
    rfl⟩
  naturality q q' η := ConcreteCategory.hom_ext _ _ fun z => by
    refine Subtype.ext (Prod.ext rfl ?_)
    change S.map _ (S.map _ z.1.1.2) = S.map _ (S.map _ z.1.1.2)
    rw [S.map_comp, S.map_comp]
    refine congrArg (fun f => S.map f z.1.1.2) (OrderHom.ext _ _ (funext ?_))
    rintro (a | j)
    · rfl
    · exact apply_ite (Join.map _ _) (SSet.stdSimplex.asOrderHom z.2 (η.unop.toOrderHom j) = 0)
        (Join.front (Fin.last _)) (Join.back j)

/-- A simplex of `N`, with its last vertex joined to it. -/
def joinedSection (p : SimplexCategoryᵒᵖ) : discrete.obj (N.obj p) ⟶ (joined S i).flip.obj p where
  app q := ↾fun c => ⟨(c, S.map Join.collapse (i.app p c)),
    (S.map_comp Join.collapse Join.frontHom _).trans (S.map_id _)⟩
  naturality q q' η := ConcreteCategory.hom_ext _ _ fun c => by
    refine Subtype.ext (Prod.ext (Functor.map_id_apply N p c).symm ?_)
    refine Eq.trans (congrArg (fun f => S.map f (i.app p c)) (OrderHom.ext _ _ (funext ?_)))
      (S.map_comp _ _ _).symm
    rintro (a | j) <;> rfl

/-- The joined simplices with a fixed part in one degree of `N` are equivalent to a point. -/
theorem isWeakEquivalence_joinedFront (p : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((joinedFront S i).app p) := by
  refine isWeakEquivalence_of_homotopyInverse _ (joinedSection S i p)
    (HomotopyClass.mk_eq_of_homotopy
      { h := joinedFrontHomotopy S i p
        h₀ := ?_
        h₁ := ?_
        rel := ?_ }) ?_
  · refine NatTrans.ext <| funext fun q => ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Subtype.ext (Prod.ext rfl ?_)
    refine Eq.trans ?_ (congrArg (S.map Join.collapse) x.2)
    refine Eq.trans (congrArg (fun f => S.map f x.1.2) (OrderHom.ext _ _ (funext ?_)))
      (S.map_comp _ _ _).symm
    rintro (a | j) <;> rfl
  · refine NatTrans.ext <| funext fun q => ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Subtype.ext (Prod.ext rfl ?_)
    refine Eq.trans (congrArg (fun f => S.map f x.1.2) (OrderHom.ext _ _ (funext ?_))) (S.map_id _)
    rintro (a | j) <;> rfl
  · ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx
  · rfl

/-- The simplices of `N` joined to a given simplex of `X`. -/
def slice {q : SimplexCategoryᵒᵖ} (σ : S.obj (Fin (q.unop.len + 1))) : SSet.{u} where
  obj p := {x : Joined S i p q // S.map Join.backHom x.1.2 = σ}
  map θ := ↾fun x => ⟨Joined.map S i θ (𝟙 q) x.1, by
    refine Eq.trans ?_ x.2
    exact (S.map_comp _ _ _).trans rfl⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (Joined.map_id S i x.1)
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (by
    exact (Joined.map_map S i θ (𝟙 q) θ' (𝟙 q) x.1).symm)

/-- The simplices joined to simplices of `X` of one degree, sorted by the latter. -/
def joinedSigmaIso (q : SimplexCategoryᵒᵖ) :
    sigmaSSet (fun σ : S.obj (Fin (q.unop.len + 1)) => slice S i σ) ≅ (joined S i).obj q :=
  NatIso.ofComponents (fun p =>
    { hom := ↾fun x => x.2.1
      inv := ↾fun x => ⟨S.map Join.backHom x.1.2, ⟨x, rfl⟩⟩
      hom_inv_id := ConcreteCategory.hom_ext _ _ fun ⟨_, ⟨_, h⟩⟩ => by
        subst h
        rfl
      inv_hom_id := rfl }) fun _ => rfl

/-- The coproduct of points. -/
def sigmaUnitIso (T : Type u) : sigmaSSet (fun _ : T => 𝟙_ SSet.{u}) ≅ discrete.obj T :=
  NatIso.ofComponents (fun _ =>
    { hom := ↾fun x => x.1
      inv := ↾fun x => ⟨x, PUnit.unit⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }) fun _ => rfl

/-- The homotopy between the two simplices of `X` of a joined simplex. -/
noncomputable def joinedHomotopy :
    CobordismProgram.Bisimplicial.diag.obj (joined S i) ⊗ (Δ[1] : SSet.{u}) ⟶ S.toSSet where
  app _ := ↾fun z => S.map (Join.mix (SSet.stdSimplex.asOrderHom z.2)) z.1.1.2
  naturality p p' θ := ConcreteCategory.hom_ext _ _ fun z => by
    change S.map _ (S.map _ (S.map _ z.1.1.2)) = S.map _ (S.map _ z.1.1.2)
    rw [S.map_comp, S.map_comp, S.map_comp]
    refine congrArg (fun f => S.map f z.1.1.2) (OrderHom.ext _ _ (funext fun j => ?_))
    exact apply_ite ((Join.map OrderHom.id θ.unop.toOrderHom).comp
      (Join.map θ.unop.toOrderHom OrderHom.id))
      (SSet.stdSimplex.asOrderHom z.2 (θ.unop.toOrderHom j) = 0) (Join.front j) (Join.back j)

/-- A map of simplicial sets is a weak homotopy equivalence when the simplices of its source
joined to any given simplex of its target form a weakly contractible simplicial set. -/
theorem isWeakEquivalence_of_join
    (h : ∀ (q : SimplexCategoryᵒᵖ) (σ : S.obj (Fin (q.unop.len + 1))),
      IsWeakEquivalence (toUnit (slice S i σ))) : IsWeakEquivalence i := by
  have hb : ∀ q, IsWeakEquivalence ((joinedBack S i).app q) := fun q => by
    have e : (joinedSigmaIso S i q).hom ≫ (joinedBack S i).app q =
        (sigmaMap fun σ => toUnit (slice S i σ)) ≫ (sigmaUnitIso _).hom :=
      NatTrans.ext <| funext fun _ => ConcreteCategory.hom_ext _ _ fun ⟨_, x⟩ => x.2
    refine (isWeakEquivalence_of_isIso (joinedSigmaIso S i q).hom).of_comp_left ?_
    exact e ▸ (isWeakEquivalence_sigmaMap (fun σ => toUnit (slice S i σ)) (h q)).comp
      (isWeakEquivalence_of_isIso (sigmaUnitIso (S.obj (Fin (q.unop.len + 1)))).hom)
  let D := CobordismProgram.Bisimplicial.diag.obj (joined S i)
  let a : D ⟶ N :=
    { app := fun _ => ↾fun x => x.1.1
      naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun x => by
        change N.map θ (N.map (𝟙 _) x.1.1) = N.map θ x.1.1
        rw [Functor.map_id_apply] }
  let b : D ⟶ S.toSSet :=
    { app := fun _ => ↾fun x => S.map Join.backHom x.1.2
      naturality := fun p p' θ => ConcreteCategory.hom_ext _ _ fun x => by
        change S.map Join.backHom (S.map _ (S.map _ x.1.2)) =
          S.map θ.unop.toOrderHom (S.map Join.backHom x.1.2)
        rw [S.map_comp, S.map_comp, S.map_comp]
        rfl }
  have ha : IsWeakEquivalence a := by
    let e : D ≅ CobordismProgram.Bisimplicial.diag.obj (joined S i).flip :=
      NatIso.ofComponents (fun _ => Iso.refl _) fun θ => ConcreteCategory.hom_ext _ _ fun x =>
        Joined.map_comm S i θ θ x
    let e' : CobordismProgram.Bisimplicial.diag.obj (N ⋙ discrete) ≅ N :=
      NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl
    exact ((isWeakEquivalence_of_isIso e.hom).comp
      (CobordismProgram.Bisimplicial.isWeakEquivalence_diag_map _
        (isWeakEquivalence_joinedFront S i))).comp (isWeakEquivalence_of_isIso e'.hom)
  have hb' : IsWeakEquivalence b := by
    let e' : CobordismProgram.Bisimplicial.diag.obj (S.toSSet ⋙ discrete) ≅ S.toSSet :=
      NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl
    exact (CobordismProgram.Bisimplicial.isWeakEquivalence_diag_map _ hb).comp
      (isWeakEquivalence_of_isIso e'.hom)
  refine ha.of_comp_left (hb'.of_homotopyClass_eq (HomotopyClass.mk_eq_of_homotopy
    { h := joinedHomotopy S i
      h₀ := ?_
      h₁ := ?_
      rel := ?_ }).symm)
  · exact NatTrans.ext <| funext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2
  · rfl
  · ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

end FurtherProofs.MultifusionClassification
