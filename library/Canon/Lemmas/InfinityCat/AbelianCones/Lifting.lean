import Canon.Lemmas.InfinityCat.AbelianCones.Simplex
import Canon.Lemmas.InfinityCat.LeftAnodyne

/-!
# Extending cones into diagrams of simplicial abelian groups

Let `f : D ⟶ D'` be a map of coherent diagrams of simplicial abelian groups on a category `P`,
`A ≤ A'` simplicial subsets of the nerve of `P` and `K ⊆ B` parameters.  A cone in `D` on `A`,
one with parameters in `K` on all chains and a cone in `D'` that agree extend to a cone on `A'`
if the components of `f` are trivial fibrations, if they are Kan fibrations and `K ⊆ B` is
anodyne, or if they are Kan fibrations and `A ⊆ A'` is left anodyne.  The proof lifts against a
simplicial set over the nerve whose simplices are chains of `P` with a cone on a simplex.

## Main results

* `CoherentNerve.AbDiagram.cones.exists_extension_of_trivialFibration`;
* `CoherentNerve.AbDiagram.cones.exists_extension_of_anodyne`;
* `CoherentNerve.AbDiagram.cones.exists_extension_of_leftAnodyne`.
-/

universe v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HomotopicalAlgebra MorphismProperty SSet.modelCategoryQuillen

namespace CoherentNerve

variable {P Q : Type v} [Category.{v} P] [Category.{v} Q]

/-- A chain, as a functor on the simplex. -/
abbrev simplexFunctor {n : ℕ} (σ : ComposableArrows P n) : Simplex.{v} n ⥤ P :=
  AsSmall.down ⋙ σ

/-- A map of simplices, as a functor. -/
abbrev simplexMap {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) : Simplex.{v} m ⥤ Simplex.{v} n :=
  simplexFunctor (simplexOf g)

/-- Every subcomplex is pulled back from the whole nerve. -/
theorem le_preimage_top (u : Q ⥤ P) {A : (nerve Q).Subcomplex} :
    A ≤ (⊤ : (nerve P).Subcomplex).preimage (nerveMap u) :=
  fun _ _ _ => trivial

/-- A chain in a simplicial subset pulls the nerve of its simplex into it. -/
theorem top_le_preimage_simplexFunctor {n : ℕ} {A : (nerve P).Subcomplex}
    {σ : ComposableArrows P n} (hσ : σ ∈ A.obj (op ⦋n⦌)) :
    (⊤ : (nerve (Simplex.{v} n)).Subcomplex) ≤ A.preimage (nerveMap (simplexFunctor σ)) := by
  intro d τ _
  have h := A.map (orderHomOf (τ : ComposableArrows (Simplex.{v} n) d.unop.len)).op hσ
  rw [← simplexOf_orderHomOf (τ : ComposableArrows (Simplex.{v} n) d.unop.len)]
  exact h

namespace AbDiagram.cones

variable {D D' : AbDiagram P} (f : Hom D D') {B : SSet.{v}} (K : B.Subcomplex)
variable (a : D.cones ⊤ K) (b : D'.cones ⊤ B)

/-- A chain with a cone on its simplex that extends the given ones. -/
def Piece (n : ℕ) : Type v :=
  Σ σ : ComposableArrows P n, {H : (D.comap (simplexFunctor σ)).cones ⊤ B //
    cones.restrict _ le_rfl K.ι H = cones.comap D (simplexFunctor σ) (le_preimage_top _) a ∧
      cones.map (f.comap (simplexFunctor σ)) H =
        cones.comap D' (simplexFunctor σ) (le_preimage_top _) b}

/-- The pullback of a chain with a cone along a map of simplices. -/
def Piece.comap {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) (x : Piece f K a b n) : Piece f K a b m :=
  ⟨x.1.whiskerLeft (SimplexCategory.toCat.map g).toFunctor,
    cones.comap (D.comap (simplexFunctor x.1)) (simplexMap g) (le_preimage_top _) x.2.1,
    congrArg (cones.comap (D.comap (simplexFunctor x.1)) (simplexMap g) (le_preimage_top _))
      x.2.2.1,
    congrArg (cones.comap (D'.comap (simplexFunctor x.1)) (simplexMap g) (le_preimage_top _))
      x.2.2.2⟩

/-- The simplicial set of chains with cones on their simplices. -/
def pieces : SSet.{v} where
  obj d := Piece f K a b d.unop.len
  map θ := ↾(Piece.comap f K a b θ.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The chain of a piece. -/
def piecesProj : pieces f K a b ⟶ nerve P where
  app _ := ↾fun x => x.1
  naturality _ _ _ := rfl

variable {f K a b}

/-- The cone of a piece over a given chain. -/
def Piece.cone {n : ℕ} {σ : ComposableArrows P n} (x : Piece f K a b n) (e : x.1 = σ) :
    (D.comap (simplexFunctor σ)).cones ⊤ B := by
  subst e
  exact x.2.1

/-- The cone of a piece has the given values on `K`. -/
theorem Piece.restrict_cone {n : ℕ} {σ : ComposableArrows P n} (x : Piece f K a b n)
    (e : x.1 = σ) : cones.restrict _ le_rfl K.ι (x.cone e) =
      cones.comap D (simplexFunctor σ) (le_preimage_top _) a := by
  subst e
  exact x.2.2.1

/-- The cone of a piece has the given image. -/
theorem Piece.map_cone {n : ℕ} {σ : ComposableArrows P n} (x : Piece f K a b n) (e : x.1 = σ) :
    cones.map (f.comap (simplexFunctor σ)) (x.cone e) =
      cones.comap D' (simplexFunctor σ) (le_preimage_top _) b := by
  subst e
  exact x.2.2.2

/-- Taking the cone commutes with pullback. -/
theorem Piece.cone_comap {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) {σ : ComposableArrows P n}
    (x : Piece f K a b n) (e : x.1 = σ)
    (e' : (Piece.comap f K a b g x).1 = σ.whiskerLeft (SimplexCategory.toCat.map g).toFunctor) :
    (Piece.comap f K a b g x).cone e' =
      cones.comap (D.comap (simplexFunctor σ)) (simplexMap g) (le_preimage_top _) (x.cone e) := by
  subst e
  rfl

/-- Pieces with the same chain and cone are equal. -/
theorem Piece.ext_cone {n : ℕ} {σ : ComposableArrows P n} {x y : Piece f K a b n} (ex : x.1 = σ)
    (ey : y.1 = σ) (h : x.cone ex = y.cone ey) : x = y := by
  subst ex
  obtain ⟨τ, H⟩ := y
  obtain rfl : τ = x.1 := ey
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext h))

section OfMap

variable (u : Q ⥤ P) {A : (nerve Q).Subcomplex} (t : (A : SSet.{v}) ⟶ pieces f K a b)
  (ht : t ≫ piecesProj f K a b = A.ι ≫ nerveMap u)

include ht in
/-- The chains of a map to the pieces. -/
theorem chain_eq {d : SimplexCategoryᵒᵖ} (τ : A.obj d) :
    (t.app d τ).1 = (nerveMap u).app d τ.1 :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app ht d) τ :)

/-- The cone on the simplex of a chain given by a map to the pieces. -/
def pieceCone {n : ℕ} (τ : A.obj (op ⦋n⦌)) :
    (D.comap (simplexFunctor ((τ.1 : ComposableArrows Q n) ⋙ u))).cones ⊤ B :=
  (t.app _ τ : Piece f K a b n).cone (chain_eq u t ht τ)

/-- These cones are natural in the chain. -/
theorem pieceCone_map {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) (τ : A.obj (op ⦋n⦌)) :
    pieceCone u t ht ((A : SSet.{v}).map g.op τ) =
      cones.comap (D.comap (simplexFunctor ((τ.1 : ComposableArrows Q n) ⋙ u))) (simplexMap g)
        (le_preimage_top _) (pieceCone u t ht τ) := by
  have key : ∀ (y : Piece f K a b m) (e : y = Piece.comap f K a b g (t.app _ τ))
      (hy : y.1 = ComposableArrows.whiskerLeft ((τ.1 : ComposableArrows Q n) ⋙ u)
        (SimplexCategory.toCat.map g).toFunctor),
      y.cone hy = cones.comap (D.comap (simplexFunctor ((τ.1 : ComposableArrows Q n) ⋙ u)))
        (simplexMap g) (le_preimage_top _) (pieceCone u t ht τ) := by
    rintro _ rfl hy
    exact Piece.cone_comap g (t.app _ τ : Piece f K a b n) (chain_eq u t ht τ) hy
  exact key _ (NatTrans.naturality_apply t g.op τ) _

/-- The cone given by a map to the pieces. -/
def coneOfMap : (D.comap u).cones A B :=
  ⟨fun n τ j d x s => (pieceCone u t ht τ).1 n ⟨simplexOf (𝟙 _), mem_top _⟩ j d x s, by
    refine ⟨fun n τ j _ _ θ x s => val_map (pieceCone u t ht τ) ⟨simplexOf (𝟙 _), mem_top _⟩ j θ x s,
      fun m n g τ j d x s => ?_, fun n τ i j _ x s w => ?_⟩
    · refine Eq.trans ?_ (congrArg (fun z : (D.comap (simplexFunctor
        (ComposableArrows.whiskerLeft ((τ.1 : ComposableArrows Q n) ⋙ u)
          (SimplexCategory.toCat.map g).toFunctor))).cones ⊤ B =>
        z.1 m ⟨simplexOf (𝟙 _), mem_top _⟩ j d x s) (pieceCone_map u t ht g τ)).symm
      exact val_comap (pieceCone u t ht τ) g ⟨simplexOf (𝟙 _), mem_top _⟩ j x s
    · exact val_comp (pieceCone u t ht τ) ⟨simplexOf (𝟙 _), mem_top _⟩ i j x s w⟩

/-- The cone given by a map has the given values on `K`. -/
theorem restrict_coneOfMap :
    cones.restrict _ le_rfl K.ι (coneOfMap u t ht) =
      cones.comap D u (le_preimage_top u) a := by
  refine Subtype.ext (funext fun n => funext fun τ => funext fun j => funext fun d =>
    funext fun x => funext fun s => ?_)
  exact congrArg (fun z : (D.comap (simplexFunctor ((τ.1 : ComposableArrows Q n) ⋙ u))).cones ⊤
    (K : SSet.{v}) => z.1 n ⟨simplexOf (𝟙 _), mem_top _⟩ j d x s)
    (Piece.restrict_cone (t.app _ τ : Piece f K a b n) (chain_eq u t ht τ))

/-- The cone given by a map has the given image. -/
theorem map_coneOfMap :
    cones.map (f.comap u) (coneOfMap u t ht) = cones.comap D' u (le_preimage_top u) b := by
  refine Subtype.ext (funext fun n => funext fun τ => funext fun j => funext fun d =>
    funext fun x => funext fun s => ?_)
  exact congrArg (fun z : (D'.comap (simplexFunctor ((τ.1 : ComposableArrows Q n) ⋙ u))).cones ⊤
    B => z.1 n ⟨simplexOf (𝟙 _), mem_top _⟩ j d x s)
    (Piece.map_cone (t.app _ τ : Piece f K a b n) (chain_eq u t ht τ))

/-- The cone given by a map restricts to the cone of each piece. -/
theorem comap_coneOfMap {n : ℕ} (τ : A.obj (op ⦋n⦌)) :
    cones.comap (D.comap u) (simplexFunctor (τ.1 : ComposableArrows Q n))
        (top_le_preimage_simplexFunctor τ.2) (coneOfMap u t ht) =
      pieceCone u t ht τ := by
  refine Subtype.ext (funext fun m => funext fun σ => funext fun j => funext fun d =>
    funext fun x => funext fun s => ?_)
  obtain ⟨σ, hσ⟩ := σ
  obtain ⟨g, rfl⟩ : ∃ g, σ = simplexOf g := ⟨_, (simplexOf_orderHomOf σ).symm⟩
  exact congrArg (fun z : (D.comap (simplexFunctor (ComposableArrows.whiskerLeft ((τ.1 : ComposableArrows Q n) ⋙ u)
    (SimplexCategory.toCat.map g).toFunctor))).cones ⊤ B =>
      z.1 m ⟨simplexOf (𝟙 _), mem_top _⟩ j d x s) (pieceCone_map u t ht g τ)

end OfMap

variable (f K a b)

/-- A square from a subcomplex of a simplex to the pieces over the nerve lifts if cones extend
from its faces. -/
theorem exists_lift_of_faces (hab : cones.map f a = cones.restrict D' le_rfl K.ι b) {n : ℕ} {S : Set (Fin (n + 1))} (hS : Fin.last n ∈ S)
    {C : (Δ[n] : SSet.{v}).Subcomplex}
    (hC : ∀ (m : ℕ) (g : ⦋m⦌ ⟶ ⦋n⦌),
      stdSimplex.objEquiv.symm g ∈ C.obj (op ⦋m⦌) ↔ ∃ c ∈ S, ∀ i, g.toOrderHom i ≠ c)
    (hlift : ∀ p, HasLiftingProperty (K.unionProd (knownPart.{v} S)).ι
      (Functor.whiskerRight (f.app p) (forget AddCommGrpCat.{v}))) :
    HasLiftingProperty C.ι (piecesProj f K a b) := by
  refine ⟨fun {t₀ τ₀} sq => ?_⟩
  let σ : ComposableArrows P n := SSet.yonedaEquiv τ₀
  have hτ₀ : ∀ {m : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌),
      τ₀.app (op ⦋m⦌) (stdSimplex.objEquiv.symm g) =
        σ.whiskerLeft (SimplexCategory.toCat.map g).toFunctor := fun g => by
    refine (congrArg (τ₀.app _) ?_).trans
      (NatTrans.naturality_apply τ₀ g.op (SSet.yonedaEquiv (𝟙 Δ[n])))
    exact stdSimplex.objEquiv.injective (Category.comp_id g).symm
  let ρ : (faces.{v} S : SSet.{v}) ⟶ (C : SSet.{v}) :=
    { app := fun d => ↾fun x => ⟨stdSimplex.objEquiv.symm (orderHomOf x.1),
        (hC d.unop.len (orderHomOf x.1)).2 x.2⟩
      naturality := fun _ _ _ => rfl }
  have ht : (ρ ≫ t₀) ≫ piecesProj f K a b = (faces.{v} S).ι ≫ nerveMap (simplexFunctor σ) := by
    rw [Category.assoc, sq.w]
    ext d x
    refine (hτ₀ (m := d.unop.len) (orderHomOf x.1)).trans ?_
    exact congrArg (fun y : ComposableArrows (Simplex.{v} n) d.unop.len => y ⋙ simplexFunctor σ)
      (simplexOf_orderHomOf x.1)
  obtain ⟨H, hH₁, hH₂, hH₃⟩ := cones.exists_extension_simplex hS (f.comap (simplexFunctor σ)) K
    (coneOfMap (simplexFunctor σ) (ρ ≫ t₀) ht)
    (cones.comap D (simplexFunctor σ) (le_preimage_top _) a)
    (cones.comap D' (simplexFunctor σ) (le_preimage_top _) b)
    (restrict_coneOfMap (simplexFunctor σ) (ρ ≫ t₀) ht)
    (map_coneOfMap (simplexFunctor σ) (ρ ≫ t₀) ht)
    (congrArg (cones.comap D' (simplexFunctor σ) (le_preimage_top _)) hab) (hlift _)
  let e : (pieces f K a b).obj (op ⦋n⦌) := ⟨σ, H, hH₂, hH₃⟩
  refine ⟨⟨⟨SSet.yonedaEquiv.symm e, ?_, ?_⟩⟩⟩
  · ext ⟨⟨m⟩⟩ ⟨x, hx⟩
    obtain ⟨g, rfl⟩ := stdSimplex.objEquiv.symm.surjective x
    let τ : (faces.{v} S).obj (op ⦋m⦌) := ⟨simplexOf g, (hC m g).1 hx⟩
    have hτ : (ρ ≫ t₀).app _ τ = t₀.app _ ⟨stdSimplex.objEquiv.symm g, hx⟩ :=
      congrArg (t₀.app _) (Subtype.ext (congrArg stdSimplex.objEquiv.symm
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))))
    refine Eq.trans ?_ hτ
    change Piece.comap f K a b g e = _
    refine (Piece.ext_cone (σ := σ.whiskerLeft (SimplexCategory.toCat.map g).toFunctor) rfl
      (chain_eq (simplexFunctor σ) (ρ ≫ t₀) ht τ) ?_)
    refine Eq.trans ?_ (comap_coneOfMap (simplexFunctor σ) (ρ ≫ t₀) ht τ)
    exact congrArg (cones.comap ((D.comap (simplexFunctor σ))) (simplexMap g)
      (top_le_preimage_simplexFunctor τ.2)) hH₁
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl

/-- A cone on `A` extends to `A'` if the inclusion lifts against the pieces over the nerve. -/
theorem exists_extension {A A' : (nerve P).Subcomplex} (hA : A ≤ A') (h : D.cones A B)
    (hha : cones.restrict D le_rfl K.ι h = cones.restrict D le_top (𝟙 _) a)
    (hhb : cones.map f h = cones.restrict D' le_top (𝟙 _) b)
    (hlift : HasLiftingProperty (Subcomplex.homOfLE hA) (piecesProj f K a b)) :
    ∃ H : D.cones A' B, cones.restrict D hA (𝟙 _) H = h ∧
      cones.restrict D le_rfl K.ι H = cones.restrict D le_top (𝟙 _) a ∧
        cones.map f H = cones.restrict D' le_top (𝟙 _) b := by
  let t : (A : SSet.{v}) ⟶ pieces f K a b :=
    { app := fun d => ↾fun τ => ⟨τ.1,
        cones.comap D (simplexFunctor (τ.1 : ComposableArrows P d.unop.len))
          (top_le_preimage_simplexFunctor τ.2) h,
        congrArg (cones.comap D (simplexFunctor (τ.1 : ComposableArrows P d.unop.len))
          (top_le_preimage_simplexFunctor τ.2)) hha,
        congrArg (cones.comap D' (simplexFunctor (τ.1 : ComposableArrows P d.unop.len))
          (top_le_preimage_simplexFunctor τ.2)) hhb⟩
      naturality := fun _ _ _ => rfl }
  have sq : CommSq t (Subcomplex.homOfLE hA) (piecesProj f K a b) A'.ι := ⟨rfl⟩
  have hfac : sq.lift ≫ piecesProj f K a b = A'.ι ≫ nerveMap (𝟭 P) := sq.fac_right
  refine ⟨coneOfMap (𝟭 P) sq.lift hfac, ?_, restrict_coneOfMap (𝟭 P) sq.lift hfac,
    map_coneOfMap (𝟭 P) sq.lift hfac⟩
  refine Subtype.ext (funext fun n => funext fun τ => funext fun j => funext fun d =>
    funext fun x => funext fun s => ?_)
  have key : ∀ (y : Piece f K a b n) (e : y = t.app _ τ) (hy : y.1 = τ.1),
      (y.cone hy).1 n ⟨simplexOf (𝟙 _), mem_top _⟩ j d x s = h.1 n τ j d x s := by
    rintro _ rfl hy
    rfl
  exact key _ (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left _) τ) _

/-- Cones extend along every inclusion of chains if all components are trivial fibrations. -/
theorem exists_extension_of_trivialFibration {A A' : (nerve P).Subcomplex} (hA : A ≤ A')
    (h : D.cones A B)
    (hha : cones.restrict D le_rfl K.ι h = cones.restrict D le_top (𝟙 _) a)
    (hhb : cones.map f h = cones.restrict D' le_top (𝟙 _) b)
    (hab : cones.map f a = cones.restrict D' le_rfl K.ι b)
    (hf : ∀ p, (MorphismProperty.monomorphisms SSet.{v}).rlp
      (Functor.whiskerRight (f.app p) (forget AddCommGrpCat.{v}))) :
    ∃ H : D.cones A' B, cones.restrict D hA (𝟙 _) H = h ∧
      cones.restrict D le_rfl K.ι H = cones.restrict D le_top (𝟙 _) a ∧
        cones.map f H = cones.restrict D' le_top (𝟙 _) b := by
  have hproj : (MorphismProperty.monomorphisms SSet.{v}).rlp (piecesProj f K a b) := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact exists_lift_of_faces f K a b hab (S := Set.univ) trivial
      (fun m g => (SSet.mem_boundary_iff_notMem_range _).trans <| by
        simp only [Set.mem_univ, true_and, Set.mem_range, not_exists]
        exact Iff.rfl)
      fun p => hf p _ (MorphismProperty.monomorphisms.infer_property _)
  exact exists_extension f K a b hA h hha hhb
    (hproj _ (MorphismProperty.monomorphisms.infer_property _))

/-- Cones extend along every inclusion of chains if the components are Kan fibrations and the
inclusion of parameters is anodyne. -/
theorem exists_extension_of_anodyne {A A' : (nerve P).Subcomplex} (hA : A ≤ A')
    (h : D.cones A B)
    (hha : cones.restrict D le_rfl K.ι h = cones.restrict D le_top (𝟙 _) a)
    (hhb : cones.map f h = cones.restrict D' le_top (𝟙 _) b)
    (hab : cones.map f a = cones.restrict D' le_rfl K.ι b)
    (hK : SSet.anodyneExtensions K.ι)
    (hf : ∀ p, Fibration (Functor.whiskerRight (f.app p) (forget AddCommGrpCat.{v}))) :
    ∃ H : D.cones A' B, cones.restrict D hA (𝟙 _) H = h ∧
      cones.restrict D le_rfl K.ι H = cones.restrict D le_top (𝟙 _) a ∧
        cones.map f H = cones.restrict D' le_top (𝟙 _) b := by
  have hproj : (MorphismProperty.monomorphisms SSet.{v}).rlp (piecesProj f K a b) := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact exists_lift_of_faces f K a b hab (S := Set.univ) trivial
      (fun m g => (SSet.mem_boundary_iff_notMem_range _).trans <| by
        simp only [Set.mem_univ, true_and, Set.mem_range, not_exists]
        exact Iff.rfl)
      fun p => SSet.anodyneExtensions_unionProd_ι' K _ hK _
        ((HomotopicalAlgebra.fibration_iff _).1 (hf p))
  exact exists_extension f K a b hA h hha hhb
    (hproj _ (MorphismProperty.monomorphisms.infer_property _))

/-- The known part of an inner vertex is the box at the vertex. -/
theorem knownPart_eq_innerBox {n : ℕ} {i : Fin (n + 1)} :
    knownPart.{v} {c | c ≠ i} =
      Chains.innerBox (apex.{v} n) (aboveApex n ⟨i⟩) (aboveApex n ⟨Fin.last n⟩) := by
  ext d s
  constructor
  · rintro (⟨c, hc, hs⟩ | ⟨e, he, hs⟩)
    · have hcl : c ≠ Fin.last n := fun h => hs 0 (h ▸ (s.obj 0).right)
      exact Or.inl ⟨aboveApex n ⟨c⟩, (Fin.succ_pos c :),
        (Fin.succ_lt_succ_iff.2 (lt_of_le_of_ne (Fin.le_last c) hcl) :),
        fun h => hc (Fin.succ_injective _ (congrArg ULift.down h)), hs⟩
    · exact Or.inr ⟨aboveApex n ⟨e⟩, (Fin.succ_pos e :), (Fin.succ_lt_succ_iff.2 he :), hs⟩
  · rintro (⟨c, hc₀, -, hci, hs⟩ | ⟨c, hc₀, hcl, hs⟩)
    all_goals rcases eq_apex_or_aboveApex c with rfl | ⟨e, rfl⟩
    · exact absurd hc₀ (lt_irrefl _)
    · exact Or.inl ⟨e, fun h => hci (congrArg (fun e => aboveApex n ⟨e⟩) h), hs⟩
    · exact absurd hc₀ (lt_irrefl _)
    · exact Or.inr ⟨e, Fin.succ_lt_succ_iff.1 hcl, hs⟩

/-- Cones extend along left anodyne inclusions of chains if the components are Kan fibrations. -/
theorem exists_extension_of_leftAnodyne {A A' : (nerve P).Subcomplex} (hA : A ≤ A')
    (h : D.cones A B)
    (hha : cones.restrict D le_rfl K.ι h = cones.restrict D le_top (𝟙 _) a)
    (hhb : cones.map f h = cones.restrict D' le_top (𝟙 _) b)
    (hab : cones.map f a = cones.restrict D' le_rfl K.ι b)
    (hA' : SSet.leftAnodyne (Subcomplex.homOfLE hA))
    (hf : ∀ p, Fibration (Functor.whiskerRight (f.app p) (forget AddCommGrpCat.{v}))) :
    ∃ H : D.cones A' B, cones.restrict D hA (𝟙 _) H = h ∧
      cones.restrict D le_rfl K.ι H = cones.restrict D le_top (𝟙 _) a ∧
        cones.map f H = cones.restrict D' le_top (𝟙 _) b := by
  have hproj : SSet.leftFibrations (piecesProj f K a b) := by
    intro _ _ _ ⟨i, hi⟩
    refine exists_lift_of_faces f K a b hab (S := {c | c ≠ i}) hi.ne' (fun m g => ?_) fun p => ?_
    · rw [SSet.mem_horn_iff_notMem_range]
      simp only [Set.mem_range, not_exists, exists_prop]
      exact Iff.rfl
    · have hbox : SSet.anodyneExtensions (knownPart.{v} {c | c ≠ i}).ι := by
        rw [knownPart_eq_innerBox]
        intro E M q hq
        have : Fibration q := (HomotopicalAlgebra.fibration_iff q).2 hq
        refine ⟨fun {g τ} sq => ?_⟩
        obtain ⟨φ, h₁, h₂⟩ := Chains.exists_lift_of_innerBox (z := apex.{v} _)
          (o := aboveApex _ ⟨i⟩) (t := aboveApex _ ⟨Fin.last _⟩) (Fin.succ_pos i :)
          (Fin.succ_lt_succ_iff.2 hi :) q g τ sq.w
        exact ⟨⟨⟨φ, h₁, h₂⟩⟩⟩
      exact SSet.anodyneExtensions_unionProd_ι K _ hbox _ ((HomotopicalAlgebra.fibration_iff _).1 (hf p))
  exact exists_extension f K a b hA h hha hhb (hA' _ hproj)

end AbDiagram.cones

end CoherentNerve
