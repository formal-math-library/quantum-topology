import Canon.LanglandsStatement.SatakeFunctor.ChainPoint
import Canon.ClassicalLanglands.MarkedPoints

/-!
# Chains on discs are fibred in groupoids over parts and algebras

A chain of modifications on discs has an image along any map to a part of its operation and any
map of algebras: the points move, different clusters stay disjoint, and the bundles are the
inverse images of those at the lifts of the nodes.

## Main definitions and results

* `LanglandsSpectral.ChainPoint.push`, `LanglandsSpectral.ChainPoint.toPush`: the image.
* `LanglandsSpectral.ChainPoint.existsUnique_factor`: the unique factorisation.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Opposite ClassicalLanglands InfinityCat LanglandsStatement

namespace LanglandsSpectral.ChainPoint

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] (A : ChainPoint.{u, w} X G)
  {ρ : FactorisationOperation.{w}} (o : A.operation ⟶ ρ) {R : CommAlgCat.{u} k}
  (φ : A.algebra ⟶ R)

/-- The points of the image. -/
def pushPoints : FactorisationOperation.Label ρ → (testScheme R ⟶ X) :=
  fun i => testHom φ ≫ A.points (FactorisationOperation.labelMap o i)

/-- Different clusters of the image stay disjoint. -/
theorem pushPoints_disjoint :
    IsClusterDisjoint X (FactorisationOperation.colour ρ) (pushPoints A o φ) := fun i j h => by
  have := (A.disjoint _ _ fun hc => h (o.post.reflects _ _ o.map_root i j hc)).restrict
    (testHom φ).left
  simpa [pushPoints, FactorisationOperation.labelMap] using this

/-- The restriction of discs from a node of the image to one of the chain. -/
def pushDiscHom (n : ChainNode ρ) :
    (n.lift o).disc A.points ⟶ n.disc (pushPoints A o φ) where
  map := φ
  exists_eq q hq := by
    obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨_, (ChainNode.mem_pointsAt _).2 ⟨_, ⟨i, hi, rfl⟩, rfl⟩, rfl⟩
  mem_punctured p hp := by
    obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp
    exact Or.inl ((ChainNode.mem_pointsAt _).2 ⟨i, hi, rfl⟩)

/-- The bundle of the image at a node. -/
def pushTorsor (n : ChainNode ρ) :
    SchemeTorsor G (testScheme (PuncturedDiscData.functionsFunctor.obj
      (n.disc (pushPoints A o φ)))) :=
  (A.torsor (n.lift o)).pullback (functionsTestHom X (pushDiscHom A o φ n))

/-- The map from the bundle of the image to that of the chain. -/
def pushMap (n : ChainNode ρ) :
    SchemeTorsor.MapOver (functionsTestHom X (pushDiscHom A o φ n)) (pushTorsor A o φ n)
      (A.torsor (n.lift o)) :=
  SchemeTorsor.MapOver.ofPullback _ _

/-- The restriction of the bundles of the image. -/
def pushRestrict (n n' : ChainNode ρ) (h : n ≤ n') :
    SchemeTorsor.MapOver
      (functionsTestHom X (ChainNode.discHom (pushPoints_disjoint A o φ) h))
      (pushTorsor A o φ n') (pushTorsor A o φ n) :=
  (pushMap A o φ n).lift ((pushMap A o φ n').comp (A.restrict (ChainNode.lift_monotone o h))) _
    ((ChainPoint.functionsTestHom_comp (pushDiscHom A o φ n)
        (ChainNode.discHom (pushPoints_disjoint A o φ) h)
        (pushDiscHom A o φ n ≫ ChainNode.discHom (pushPoints_disjoint A o φ) h) rfl).trans
      (ChainPoint.functionsTestHom_comp (ChainNode.discHom A.disjoint _)
        (pushDiscHom A o φ n') _
        (by exact (Category.id_comp φ).trans (Category.comp_id φ).symm)).symm)

/-- The restriction of the image is that of the chain. -/
theorem pushRestrict_hom_fst {n n' : ChainNode ρ} (h : n ≤ n') :
    (pushRestrict A o φ n n' h).hom ≫ (pushMap A o φ n).hom =
      (pushMap A o φ n').hom ≫ (A.restrict (ChainNode.lift_monotone o h)).hom :=
  SchemeTorsor.MapOver.lift_hom_fst (pushMap A o φ n) _ _ _

/-- The restriction of the image along a reflexive step is the identity. -/
theorem pushRestrict_refl (n : ChainNode ρ) :
    (pushRestrict A o φ n n (le_refl n)).hom = 𝟙 _ := by
  apply (pushMap A o φ n).isPullback.hom_ext
  · rw [pushRestrict_hom_fst, A.restrict_refl, Category.comp_id, Category.id_comp]
  · refine ((pushRestrict A o φ n n (le_refl n)).isPullback.w).trans ?_
    rw [Category.id_comp, functionsTestHom,
      show ChainNode.discHom (pushPoints_disjoint A o φ) (le_refl n) = 𝟙 _ from
        PuncturedDiscData.Hom.ext rfl,
      CategoryTheory.Functor.map_id, PuncturedDiscData.testHom_id, Category.comp_id]

/-- The restrictions of the image compose. -/
theorem pushRestrict_trans (n n' n'' : ChainNode ρ) (h : n ≤ n') (h' : n' ≤ n'') :
    (pushRestrict A o φ n' n'' h').hom ≫ (pushRestrict A o φ n n' h).hom =
      (pushRestrict A o φ n n'' (h.trans h')).hom := by
  apply (pushMap A o φ n).isPullback.hom_ext
  · rw [Category.assoc, pushRestrict_hom_fst, ← Category.assoc, pushRestrict_hom_fst,
      Category.assoc, A.restrict_trans, pushRestrict_hom_fst]
  · refine Eq.trans ?_ (pushRestrict A o φ n n'' (h.trans h')).isPullback.w.symm
    rw [Category.assoc, (pushRestrict A o φ n n' h).isPullback.w, ← Category.assoc,
      (pushRestrict A o φ n' n'' h').isPullback.w, Category.assoc]
    exact congrArg (_ ≫ ·) (ChainPoint.functionsTestHom_comp _ _ _ (Category.id_comp _))

/-- A chain on discs given by its points, bundles and restrictions. -/
def ofRestrictions {σ : FactorisationOperation.{w}} {S : CommAlgCat.{u} k}
    (x : FactorisationOperation.Label σ → (testScheme S ⟶ X))
    (hx : IsClusterDisjoint X (FactorisationOperation.colour σ) x)
    (t : (n : ChainNode σ) →
      SchemeTorsor G (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc x))))
    (r : ∀ (n n' : ChainNode σ) (h : n ≤ n'),
      SchemeTorsor.MapOver (functionsTestHom X (ChainNode.discHom hx h)) (t n') (t n))
    (hr : ∀ n, (r n n (le_refl n)).hom = 𝟙 _)
    (ht : ∀ (n n' n'' : ChainNode σ) (h : n ≤ n') (h' : n' ≤ n''),
      (r n' n'' h').hom ≫ (r n n' h).hom = (r n n'' (h.trans h')).hom) :
    ChainPoint.{u, w} X G :=
  ⟨σ, S, x, hx, t, fun {n n'} h => r n n' h, hr, fun {n n' n''} h h' => ht n n' n'' h h'⟩

/-- The image of a chain along a map to a part and a map of algebras. -/
def push : ChainPoint.{u, w} X G :=
  ofRestrictions (pushPoints A o φ) (pushPoints_disjoint A o φ) (pushTorsor A o φ)
    (pushRestrict A o φ) (pushRestrict_refl A o φ) (pushRestrict_trans A o φ)

/-- The morphism from a chain to its image. -/
def toPush : ChainPoint.Hom A (push A o φ) where
  operation := o
  map := φ
  points_eq _ := rfl
  torsor n := pushMap A o φ n
  naturality h := pushRestrict_hom_fst A o φ h

variable {A} {C D : ChainPoint.{u, w} X G}

/-- Equal morphisms have maps of bundles with equal maps of total spaces. -/
theorem torsor_hom_congr {f g : ChainPoint.Hom A D} (e : f = g) (n : ChainNode D.operation)
    (h : n.lift g.operation ≤ n.lift f.operation) :
    (f.torsor n).hom ≫ (A.restrict h).hom = (g.torsor n).hom := by
  subst e
  exact ChainPoint.comp_restrict_self _ h

/-- **A morphism of chains on discs factors uniquely** every morphism out of its source whose
operation and algebra factor through its own. -/
theorem existsUnique_factor (m : ChainPoint.Hom A C) (l : ChainPoint.Hom A D)
    (g : C.operation ⟶ D.operation) (ψ : C.algebra ⟶ D.algebra)
    (hg : m.operation ≫ g = l.operation) (hψ : m.map ≫ ψ = l.map) :
    ∃! χ : ChainPoint.Hom C D,
      χ.operation = g ∧ χ.map = ψ ∧ ChainPoint.Hom.comp m χ = l := by
  obtain ⟨lo, lφ, lp, lt, ln⟩ := l
  dsimp only at hg hψ
  subst hg hψ
  have hp : ∀ i, D.points i =
      testHom ψ ≫ C.points (FactorisationOperation.labelMap g i) := fun i => by
    rw [m.points_eq, lp i, FactorisationOperation.labelMap_comp, PuncturedDiscData.testHom_comp,
      Category.assoc]
  let e := fun n : ChainNode D.operation => (m.torsor (n.lift g)).comp
    (A.restrict (ChainNode.lift_comp_le m.operation g n).1)
  have hw : ∀ n : ChainNode D.operation,
      functionsTestHom X (ChainPoint.liftDiscHom g ψ hp n) ≫
          functionsTestHom X
              (ChainPoint.liftDiscHom m.operation m.map m.points_eq (n.lift g)) ≫
            functionsTestHom X
              (ChainNode.discHom A.disjoint (ChainNode.lift_comp_le m.operation g n).1) =
        functionsTestHom X (ChainPoint.liftDiscHom (m.operation ≫ g) (m.map ≫ ψ) lp n) :=
    fun n => (congrArg (_ ≫ ·) (ChainPoint.functionsTestHom_comp
        (ChainNode.discHom A.disjoint _)
        (ChainPoint.liftDiscHom m.operation m.map m.points_eq (n.lift g))
        (ChainNode.discHom A.disjoint _ ≫ ChainPoint.liftDiscHom _ _ m.points_eq _) rfl)).trans
      (ChainPoint.functionsTestHom_comp _ _ _ (by
        exact (Category.assoc _ _ _).trans (Category.id_comp _)))
  let t := fun n => (e n).lift (lt n) (functionsTestHom X (ChainPoint.liftDiscHom g ψ hp n)) (hw n)
  have ht : ∀ n, (t n).hom ≫ (m.torsor (n.lift g)).hom ≫
      (A.restrict (ChainNode.lift_comp_le m.operation g n).1).hom = (lt n).hom := fun n =>
    SchemeTorsor.MapOver.lift_hom_fst (e n) _ _ _
  let χ : ChainPoint.Hom C D :=
    { operation := g
      map := ψ
      points_eq := hp
      torsor := t
      naturality := fun {n n'} h => by
        apply (e n).isPullback.hom_ext
        · change ((D.restrict h).hom ≫ (t n).hom) ≫ (m.torsor (n.lift g)).hom ≫
              (A.restrict _).hom =
            ((t n').hom ≫ (C.restrict _).hom) ≫ (m.torsor (n.lift g)).hom ≫ (A.restrict _).hom
          rw [Category.assoc, ht, ln h, ← ht n', Category.assoc, Category.assoc,
            Category.assoc, ← Category.assoc (C.restrict _).hom, m.naturality, Category.assoc,
            A.restrict_trans, A.restrict_trans]
        · rw [Category.assoc, (t n).isPullback.w, ← Category.assoc, (D.restrict h).isPullback.w,
            Category.assoc, Category.assoc, (C.restrict _).isPullback.w,
              ← Category.assoc (t n').hom,
            (t n').isPullback.w, Category.assoc]
          refine congrArg (_ ≫ ·) ?_
          refine (ChainPoint.functionsTestHom_comp (ChainPoint.liftDiscHom g ψ hp n)
            (ChainNode.discHom D.disjoint h)
            (ChainPoint.liftDiscHom g ψ hp n ≫ ChainNode.discHom D.disjoint h) rfl).trans
              (ChainPoint.functionsTestHom_comp (ChainNode.discHom C.disjoint _) _ _ ?_).symm
          exact (Category.id_comp ψ).trans (Category.comp_id ψ).symm }
  have hcomp : ∀ n : ChainNode D.operation, ((ChainPoint.Hom.comp m χ).torsor n).hom =
      (lt n).hom := fun n => (Category.assoc _ _ _).trans (ht n)
  refine ⟨χ, ⟨rfl, rfl, ChainPoint.Hom.ext' rfl rfl fun n => ?_⟩, ?_⟩
  · exact (ChainPoint.comp_restrict_self _ _).trans (hcomp n)
  · rintro ⟨go, gφ, gp, gt, gn⟩ ⟨h₁, h₂, h₃⟩
    dsimp only at h₁ h₂
    subst h₁ h₂
    refine ChainPoint.Hom.ext' rfl rfl fun n => ?_
    refine (ChainPoint.comp_restrict_self _ _).trans ?_
    apply (e n).isPullback.hom_ext
    · refine Eq.trans ?_ (ht n).symm
      refine (Category.assoc _ _ _).symm.trans ?_
      exact (ChainPoint.comp_restrict_self _ _).symm.trans (torsor_hom_congr h₃ n le_rfl)
    · exact (gt n).isPullback.w.trans (t n).isPullback.w.symm

end LanglandsSpectral.ChainPoint
