import Canon.LanglandsStatement.GlobalChain

/-!
# Chains on the curve are fibred in groupoids over parts and algebras

A chain of modifications on the curve has an image along any map to a part of its operation and
any map of algebras: the inverse images of the bundles at the lifts of the nodes.  Every morphism
of chains is such an image, so a morphism out of its source whose operation and algebra factor
through its own factors uniquely through it.

## Main definitions and results

* `LanglandsSpectral.GlobalChain.push`, `LanglandsSpectral.GlobalChain.toPush`: the image.
* `LanglandsSpectral.GlobalChain.existsUnique_factor`: the unique factorisation.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
    LanglandsStatement

namespace LanglandsSpectral.GlobalChain

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] (A : GlobalChain.{u, w} X G)
  {ρ : ModuleOperation.{w}} (o : A.operation ⟶ ρ) {R : CommAlgCat.{u} k} (φ : A.algebra ⟶ R)

/-- The points of the image. -/
def pushPoints : Fin ρ.tgt.size → (testScheme R ⟶ X) :=
  fun i => testHom φ ≫ A.points (ModuleOperation.labelMap o i)

/-- The map of the parts of the curve of the image at a node. -/
def pushDomain (n : GlobalNode ρ) :
    n.domain (pushPoints A o φ) ⟶
      (n.lift o).domain A.points :=
  GlobalNode.domainHom A.points (n.lift o) n φ fun p hp => by
    obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := (GlobalNode.mem_puncturedPoints _).1 hp
    exact (GlobalNode.mem_puncturedPoints _).2 ⟨i, hi, rfl⟩

/-- The bundle of the image at a node. -/
def pushTorsor (n : GlobalNode ρ) : SchemeTorsor G (n.domain (pushPoints A o φ)) :=
  (A.torsor (n.lift o)).pullback (pushDomain A o φ n)

/-- The map from the bundle of the image to that of the chain. -/
def pushMap (n : GlobalNode ρ) :
    SchemeTorsor.MapOver (pushDomain A o φ n) (pushTorsor A o φ n) (A.torsor (n.lift o)) :=
  SchemeTorsor.MapOver.ofPullback _ _

/-- The restriction of the bundles of the image. -/
def pushRestrict (n n' : GlobalNode ρ) (h : n ≤ n') :
    SchemeTorsor.MapOver (GlobalNode.restrictDomain (pushPoints A o φ) h)
      (pushTorsor A o φ n') (pushTorsor A o φ n) :=
  (pushMap A o φ n).lift ((pushMap A o φ n').comp (A.restrict (GlobalNode.lift_monotone o h))) _
    (graphsComplement.hom_ext (by
      simp only [pushDomain, pushPoints, GlobalNode.restrictDomain, Category.assoc,
        GlobalNode.domainHom_ι]
      simp only [← Category.assoc, GlobalNode.domainHom_ι]
      simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        ← PuncturedDiscData.testHom_comp, Category.id_comp, Category.comp_id]))

/-- The restriction of the image is that of the chain. -/
theorem pushRestrict_hom_fst {n n' : GlobalNode ρ} (h : n ≤ n') :
    (pushRestrict A o φ n n' h).hom ≫ (pushMap A o φ n).hom =
      (pushMap A o φ n').hom ≫
        (A.restrict (GlobalNode.lift_monotone o h)).hom :=
  SchemeTorsor.MapOver.lift_hom_fst (pushMap A o φ n) _ _ _

/-- The restriction of the image along a reflexive step is the identity. -/
theorem pushRestrict_refl (n : GlobalNode ρ) :
    (pushRestrict A o φ n n (le_refl n)).hom = 𝟙 _ := by
  apply (pushMap A o φ n).isPullback.hom_ext
  · rw [pushRestrict_hom_fst, A.restrict_refl, Category.comp_id, Category.id_comp]
  · refine ((pushRestrict A o φ n n (le_refl n)).isPullback.w).trans ?_
    rw [Category.id_comp]
    refine (congrArg (_ ≫ ·) (graphsComplement.hom_ext ?_)).trans (Category.comp_id _)
    simp [GlobalNode.restrictDomain, GlobalNode.domainHom_ι, testHom]

/-- The restrictions of the image compose. -/
theorem pushRestrict_trans (n n' n'' : GlobalNode ρ) (h : n ≤ n') (h' : n' ≤ n'') :
    (pushRestrict A o φ n' n'' h').hom ≫ (pushRestrict A o φ n n' h).hom =
      (pushRestrict A o φ n n'' (h.trans h')).hom := by
  apply (pushMap A o φ n).isPullback.hom_ext
  · rw [Category.assoc, pushRestrict_hom_fst, ← Category.assoc, pushRestrict_hom_fst,
      Category.assoc, A.restrict_trans, pushRestrict_hom_fst]
  · refine Eq.trans ?_ (pushRestrict A o φ n n'' (h.trans h')).isPullback.w.symm
    rw [Category.assoc, (pushRestrict A o φ n n' h).isPullback.w, ← Category.assoc,
      (pushRestrict A o φ n' n'' h').isPullback.w, Category.assoc]
    refine congrArg (_ ≫ ·) (graphsComplement.hom_ext ?_)
    simp only [GlobalNode.restrictDomain, Category.assoc, GlobalNode.domainHom_ι]
    simp only [← Category.assoc, GlobalNode.domainHom_ι]
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← PuncturedDiscData.testHom_comp, Category.id_comp]

/-- A chain given by its points, bundles and restrictions, on a fixed operation and algebra. -/
def ofRestrictions {σ : ModuleOperation.{w}} {S : CommAlgCat.{u} k}
    (x : Fin σ.tgt.size → (testScheme S ⟶ X))
    (t : (n : GlobalNode σ) → SchemeTorsor G (n.domain x))
    (r : ∀ (n n' : GlobalNode σ) (h : n ≤ n'),
      SchemeTorsor.MapOver (GlobalNode.restrictDomain x h) (t n') (t n))
    (hr : ∀ n, (r n n (le_refl n)).hom = 𝟙 _)
    (ht : ∀ (n n' n'' : GlobalNode σ) (h : n ≤ n') (h' : n' ≤ n''),
      (r n' n'' h').hom ≫ (r n n' h).hom = (r n n'' (h.trans h')).hom) :
    GlobalChain.{u, w} X G :=
  ⟨σ, S, x, t, fun {n n'} h => r n n' h, hr, fun {n n' n''} h h' => ht n n' n'' h h'⟩

/-- The image of a chain along a map to a part and a map of algebras. -/
def push : GlobalChain.{u, w} X G :=
  ofRestrictions (pushPoints A o φ) (pushTorsor A o φ) (pushRestrict A o φ)
    (pushRestrict_refl A o φ) (pushRestrict_trans A o φ)

/-- The morphism from a chain to its image. -/
def toPush : GlobalChain.Hom A (push A o φ) where
  operation := o
  map := φ
  points_eq _ := rfl
  torsor n := pushMap A o φ n
  naturality h := pushRestrict_hom_fst A o φ h

variable {A} {C D : GlobalChain.{u, w} X G}

/-- **A morphism of chains factors uniquely** every morphism out of its source whose operation and
algebra factor through its own. -/
theorem existsUnique_factor (m : GlobalChain.Hom A C) (l : GlobalChain.Hom A D)
    (g : C.operation ⟶ D.operation) (ψ : C.algebra ⟶ D.algebra)
    (hg : m.operation ≫ g = l.operation) (hψ : m.map ≫ ψ = l.map) :
    ∃! χ : GlobalChain.Hom C D,
      χ.operation = g ∧ χ.map = ψ ∧ GlobalChain.Hom.comp m χ = l := by
  obtain ⟨lo, lφ, lp, lt, ln⟩ := l
  dsimp only at hg hψ
  subst hg hψ
  have hp : ∀ i, D.points i = testHom ψ ≫ C.points (ModuleOperation.labelMap g i) := fun i => by
    rw [m.points_eq, lp i, PuncturedDiscData.testHom_comp, Category.assoc]
    rfl
  have hw : ∀ n : GlobalNode D.operation,
      GlobalChain.liftDomain g ψ hp n ≫
          GlobalChain.liftDomain m.operation m.map m.points_eq (n.lift g) ≫
            GlobalNode.restrictDomain A.points (GlobalNode.lift_comp m.operation g n).le =
        GlobalChain.liftDomain (m.operation ≫ g) (m.map ≫ ψ) lp n := fun n =>
    graphsComplement.hom_ext (by
      simp only [GlobalNode.restrictDomain, GlobalChain.liftDomain, Category.assoc,
        GlobalNode.domainHom_ι]
      simp only [← Category.assoc, GlobalNode.domainHom_ι]
      simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        ← PuncturedDiscData.testHom_comp, Category.id_comp])
  let e := fun n : GlobalNode D.operation => (m.torsor (n.lift g)).comp
    (A.restrict (GlobalNode.lift_comp m.operation g n).le)
  let t := fun n => (e n).lift (lt n) (GlobalChain.liftDomain g ψ hp n) (hw n)
  have ht : ∀ n, (t n).hom ≫ (m.torsor (n.lift g)).hom ≫
      (A.restrict (GlobalNode.lift_comp m.operation g n).le).hom = (lt n).hom := fun n =>
    SchemeTorsor.MapOver.lift_hom_fst (e n) _ _ _
  let χ : GlobalChain.Hom C D :=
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
          refine congrArg (_ ≫ ·) (graphsComplement.hom_ext ?_)
          simp only [GlobalNode.restrictDomain, GlobalChain.liftDomain, Category.assoc,
            GlobalNode.domainHom_ι]
          simp only [← Category.assoc, GlobalNode.domainHom_ι]
          simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
            ← PuncturedDiscData.testHom_comp, Category.id_comp, Category.comp_id] }
  have hcomp : ∀ n : GlobalNode D.operation, ((GlobalChain.Hom.comp m χ).torsor n).hom =
      (lt n).hom := fun n => (Category.assoc _ _ _).trans (ht n)
  refine ⟨χ, ⟨rfl, rfl, GlobalChain.Hom.ext' rfl rfl fun n => ?_⟩, ?_⟩
  · exact (GlobalChain.comp_restrict_self _ _).trans (hcomp n)
  · rintro ⟨go, gφ, gp, gt, gn⟩ ⟨h₁, h₂, h₃⟩
    dsimp only at h₁ h₂
    subst h₁ h₂
    refine GlobalChain.Hom.ext' rfl rfl fun n => ?_
    refine (GlobalChain.comp_restrict_self _ _).trans ?_
    apply (e n).isPullback.hom_ext
    · refine Eq.trans ?_ (ht n).symm
      injection h₃ with _ _ h
      exact (Category.assoc _ _ _).symm.trans
        (congrArg SchemeTorsor.MapOver.hom (congrFun h n))
    · exact (gt n).isPullback.w.trans (t n).isPullback.w.symm

end LanglandsSpectral.GlobalChain
