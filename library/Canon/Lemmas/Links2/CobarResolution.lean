import Canon.Published2.CobarResolution.Correspondence

/-!
# Maps into the cobar resolution

Homotopy coherent natural transformations from `F` to `G`, with parameters in a simplicial set `K`,
are the same as ordinary natural transformations from `F × K` to the cobar resolution of `G`.

## Main definitions

* `Published2.CobarResolution.homEquiv`: this bijection.

## Main results

* `Published2.CobarResolution.corresponds_iff`: two elements correspond to each other exactly when
  the bijection takes one to the other.
-/

open CategoryTheory Simplicial MonoidalCategory Opposite
open Published3 (cobarDiagram)

universe u

namespace Published2.CobarResolution

/-! ### Maps out of a product of three simplicial sets -/

section

variable {A A' B B' C C' X X' : SSet.{u}} {Δ Δ' : SimplexCategoryᵒᵖ}

/-- The value of a map on a simplex of a product. -/
def val (φ : A ⊗ B ⊗ C ⟶ X) (a : A.obj Δ) (b : B.obj Δ) (c : C.obj Δ) : X.obj Δ :=
  φ.app Δ (a, b, c)

theorem map_val (φ : A ⊗ B ⊗ C ⟶ X) (u : Δ ⟶ Δ') (a : A.obj Δ) (b : B.obj Δ) (c : C.obj Δ) :
    X.map u (val φ a b c) = val φ (A.map u a) (B.map u b) (C.map u c) :=
  (NatTrans.naturality_apply φ u _).symm

theorem hom_ext {φ ψ : A ⊗ B ⊗ C ⟶ X} (h : ∀ {Δ} (a : A.obj Δ) (b : B.obj Δ) (c : C.obj Δ),
    val φ a b c = val ψ a b c) : φ = ψ :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun q => h q.1 q.2.1 q.2.2)

/-- A map out of a product from its values. -/
def ofVal (f : ∀ {Δ}, A.obj Δ → B.obj Δ → C.obj Δ → X.obj Δ)
    (h : ∀ {Δ Δ'} (u : Δ ⟶ Δ') a b c, X.map u (f a b c) = f (A.map u a) (B.map u b) (C.map u c)) :
    A ⊗ B ⊗ C ⟶ X where
  app _ := ↾fun q => f q.1 q.2.1 q.2.2
  naturality _ _ u := ConcreteCategory.hom_ext _ _ fun q => (h u q.1 q.2.1 q.2.2).symm

end

variable {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{u}} {K : SSet.{u}}
  {d e : D} {Δ Δ' : SimplexCategoryᵒᵖ}

theorem isCoherent_iff {φ : HigherCat.CoherentFamily F G K} : φ.IsCoherent ↔
    ∀ (m n : ℕ) (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : ComposableArrows D n) {Δ} (x : F.obj σ.left |>.obj Δ)
      (s : Δ[m].obj Δ) (k : K.obj Δ),
      (G.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last m)))))).app Δ
        (val (φ m ((nerve D).map θ.op σ))
          ((F.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).app Δ x) s k) =
        val (φ n σ) x ((SSet.stdSimplex.map θ).app Δ s) k :=
  ⟨fun h m n θ σ _ x s k => congrArg (fun f => val f x s k) (h m n θ σ),
    fun h m n θ σ => hom_ext fun x s k => h m n θ σ x s k⟩

/-! ### From a coherent family to a natural transformation -/

/-- The family of maps from `D(d, -)` to `G` that a simplex `x` of `F(d)` and a simplex `k` of the
parameters define: the prism of the arrow `f` is the prism of `φ` at the image of `x` under `f`. -/
def pull (φ : HigherCat.CoherentFamily F G K) (x : (F.obj d).obj Δ) (k : K.obj Δ) :
    HigherCat.CoherentFamily
      (coyoneda.obj (op d) ⋙ uliftFunctor.{u} ⋙ Functor.const SimplexCategoryᵒᵖ) G
      (SSet.stdSimplex.obj Δ.unop) := fun n σ =>
  ofVal (fun f s t => val (φ n σ)
    ((F.map f.down).app _ ((F.obj d).map (SSet.stdSimplex.objEquiv t).op x)) s
    (K.map (SSet.stdSimplex.objEquiv t).op k)) fun u f s t => by
      rw [map_val, ← NatTrans.naturality_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
      rfl

theorem map_comp_app (f : d ⟶ e) {e' : D} (g : e ⟶ e') (x : (F.obj d).obj Δ) :
    (F.map (f ≫ g)).app Δ x = (F.map g).app Δ ((F.map f).app Δ x) := by
  rw [F.map_comp]
  rfl

theorem isCoherent_pull {φ : HigherCat.CoherentFamily F G K} (h : φ.IsCoherent)
    (x : (F.obj d).obj Δ) (k : K.obj Δ) : (pull φ x k).IsCoherent := by
  rw [isCoherent_iff] at h ⊢
  exact fun m n θ σ _ f s t => (congrArg (fun y => (G.map (σ.map (homOfLE _))).app _
    (val (φ m ((nerve D).map θ.op σ)) y s (K.map (SSet.stdSimplex.objEquiv t).op k)))
    (map_comp_app f.down _ _)).trans (h m n θ σ _ s _)

theorem pull_map (φ : HigherCat.CoherentFamily F G K) (u : Δ ⟶ Δ') (x : (F.obj d).obj Δ)
    (k : K.obj Δ) :
    pull φ ((F.obj d).map u x) (K.map u k) = (pull φ x k).comap (SSet.stdSimplex.map u.unop) :=
  funext fun n => funext fun σ => hom_ext fun f s t => by
    change val (φ n σ) _ s _ = val (φ n σ) _ s _
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
    rfl

theorem pull_app (φ : HigherCat.CoherentFamily F G K) (g : d ⟶ e) (x : (F.obj d).obj Δ)
    (k : K.obj Δ) : pull φ ((F.map g).app Δ x) k =
      (pull φ x k).precomp (Functor.whiskerRight (coyoneda.map g.op) _) :=
  funext fun n => funext fun σ => hom_ext fun f s t => by
    change val (φ n σ) _ s _ = val (φ n σ) _ s _
    rw [← NatTrans.naturality_apply, ← map_comp_app]
    rfl

/-- The natural transformation to the cobar resolution that belongs to a coherent family. -/
def toCobar (φ : HigherCat.CoherentFamily F G K) (h : φ.IsCoherent) :
    F ⊗ (Functor.const D).obj K ⟶ (cobarDiagram D).obj G where
  app _ :=
    { app _ := ↾fun p => ⟨pull φ p.1 p.2, isCoherent_pull h p.1 p.2⟩
      naturality _ _ u := ConcreteCategory.hom_ext _ _ fun p =>
        Subtype.ext (pull_map φ u p.1 p.2) }
  naturality _ _ g := NatTrans.ext <| funext fun _ => ConcreteCategory.hom_ext _ _ fun p =>
    Subtype.ext (pull_app φ g p.1 p.2)

/-! ### From a natural transformation to a coherent family -/

/-- The coherent family of maps from `D(d, -)` to `G` that `α` assigns to a pair of simplices. -/
def push (α : F ⊗ (Functor.const D).obj K ⟶ (cobarDiagram D).obj G) (x : (F.obj d).obj Δ)
    (k : K.obj Δ) :
    HigherCat.CoherentFamily
      (coyoneda.obj (op d) ⋙ uliftFunctor.{u} ⋙ Functor.const SimplexCategoryᵒᵖ) G
      (SSet.stdSimplex.obj Δ.unop) :=
  ((α.app d).app Δ (x, k)).1

theorem push_map (α : F ⊗ (Functor.const D).obj K ⟶ (cobarDiagram D).obj G) (u : Δ ⟶ Δ')
    (x : (F.obj d).obj Δ) (k : K.obj Δ) :
    push α ((F.obj d).map u x) (K.map u k) = (push α x k).comap (SSet.stdSimplex.map u.unop) := by
  have h := ConcreteCategory.congr_hom ((α.app d).naturality u)
    ((x, k) : (F.obj d).obj Δ × K.obj Δ)
  exact congrArg Subtype.val h

theorem push_app (α : F ⊗ (Functor.const D).obj K ⟶ (cobarDiagram D).obj G) (g : d ⟶ e)
    (x : (F.obj d).obj Δ) (k : K.obj Δ) : push α ((F.map g).app Δ x) k =
      (push α x k).precomp (Functor.whiskerRight (coyoneda.map g.op) _) := by
  have h : ((F ⊗ (Functor.const D).obj K).map g ≫ α.app e).app Δ =
    (α.app d ≫ ((cobarDiagram D).obj G).map g).app Δ := by rw [α.naturality]
  exact congrArg Subtype.val
    (ConcreteCategory.congr_hom h ((x, k) : (F.obj d).obj Δ × K.obj Δ))

/-- The coherent family that belongs to a natural transformation to the cobar resolution. -/
def ofCobar (α : F ⊗ (Functor.const D).obj K ⟶ (cobarDiagram D).obj G) :
    HigherCat.CoherentFamily F G K :=
  fun n σ => ofVal (fun x s k => val (push α x k n σ) ⟨𝟙 _⟩ s (SSet.stdSimplex.objEquiv.symm (𝟙 _)))
    fun u x s k => by rw [push_map]; exact map_val _ u _ _ _

theorem val_ofCobar (α : F ⊗ (Functor.const D).obj K ⟶ (cobarDiagram D).obj G) {n : ℕ}
    {σ : ComposableArrows D n} (g : d ⟶ σ.left) (x : (F.obj d).obj Δ) (s : Δ[n].obj Δ)
    (k : K.obj Δ) :
    val (ofCobar α n σ) ((F.map g).app Δ x) s k =
      val (push α x k n σ) ⟨g⟩ s (SSet.stdSimplex.objEquiv.symm (𝟙 _)) := by
  change val (push α _ k n σ) ⟨𝟙 _⟩ s _ = _
  rw [push_app]
  exact congrArg (fun g => val (push α x k n σ) (ULift.up g) s _) (Category.comp_id g)

theorem isCoherent_ofCobar (α : F ⊗ (Functor.const D).obj K ⟶ (cobarDiagram D).obj G) :
    (ofCobar α).IsCoherent := by
  rw [isCoherent_iff]
  intro m n θ σ Δ x s k
  refine Eq.trans (congrArg ((G.map (σ.map (homOfLE _))).app _) ((val_ofCobar α _ x s k).trans
    (congrArg (fun g => val (push α x k m ((nerve D).map θ.op σ)) (ULift.up g) s _)
      (Category.id_comp _).symm))) (isCoherent_iff.mp ((α.app σ.left).app Δ (x, k)).2 m n θ σ _ _ _)

/-- Homotopy coherent natural transformations with parameters in `K` as natural transformations to
the cobar resolution. -/
def homEquiv : {φ : HigherCat.CoherentFamily F G K // φ.IsCoherent} ≃
    (F ⊗ (Functor.const D).obj K ⟶ (cobarDiagram D).obj G) where
  toFun φ := toCobar φ.1 φ.2
  invFun α := ⟨ofCobar α, isCoherent_ofCobar α⟩
  left_inv φ := Subtype.ext <| funext fun n => funext fun σ => hom_ext fun x s k => by
    change val (φ.1 n σ) ((F.map (𝟙 _)).app _ ((F.obj _).map (𝟙 _) x)) s (K.map (𝟙 _) k) = _
    rw [F.map_id, Functor.map_id_apply, Functor.map_id_apply]
    rfl
  right_inv α := by
    refine NatTrans.ext <| funext fun d => NatTrans.ext <| funext fun Δ =>
      ConcreteCategory.hom_ext _ _ fun p => Subtype.ext <| funext fun n => funext fun σ =>
        hom_ext fun f s t => ?_
    refine (val_ofCobar α f.down _ s _).trans ?_
    rw [push_map]
    exact congrArg (val (push α p.1 p.2 n σ) f s) ((congrArg SSet.stdSimplex.objEquiv.symm
      (Category.id_comp _)).trans (Equiv.symm_apply_apply _ t))

/-- A coherent family and a natural transformation correspond to each other exactly when the
bijection takes one to the other. -/
theorem corresponds_iff {φ : HigherCat.CoherentFamily F G K}
    {α : F ⊗ (Functor.const D).obj K ⟶ (cobarDiagram D).obj G} : Corresponds φ α ↔ φ = ofCobar α :=
  ⟨fun h => funext fun n => funext fun σ => hom_ext fun {Δ} x s k => h n σ Δ.unop.len x s k,
    fun h n σ _ x s k => congrArg (fun φ : HigherCat.CoherentFamily F G K => val (φ n σ) x s k) h⟩

end Published2.CobarResolution
