import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.NodeBijective
import Canon.Lemmas.LanglandsSpectral.HK.GlobalChainPush

/-!
# Chains on the curve lift backwards along node bijective maps

Along a node bijective map of operations a chain over the part gives one over the whole: the same
points and, at a node, the bundle of the node of the part, on the same part of the curve.  The map
to the given chain is cartesian: a map into the given chain whose operation factors through the
node bijective map factors uniquely.

## Main definitions and results

* `LanglandsTheory.ChainBack.chain`, `LanglandsTheory.ChainBack.fromChain`: the lift.
* `LanglandsTheory.ChainBack.existsUnique_factor`: it is cartesian.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement

namespace LanglandsTheory.ChainBack

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] (A : GlobalChain.{u, w} X G)
  {ρ : ModuleOperation.{w}} {o : ρ ⟶ A.operation} (ho : IsNodeBijective o)

/-- The points of the lift. -/
def points : Fin ρ.tgt.size → (testScheme A.algebra ⟶ X) :=
  fun j => A.points (ho.labelBack j)

/-- The part of the curve of a node of the lift is that of the node of the part. -/
def domain (n : GlobalNode ρ) : n.domain (points A ho) ⟶ (ho.nodeBack n).domain A.points :=
  GlobalNode.domainHom A.points (ho.nodeBack n) n (𝟙 _) fun p hp => by
    obtain ⟨i, hi, rfl⟩ := (GlobalNode.mem_puncturedPoints _).1 hp
    exact (GlobalNode.mem_puncturedPoints _).2
      ⟨ModuleOperation.labelMap o i, ho.labelMap_mem hi, by simp [points, testHom]⟩

/-- The bundle of the lift at a node. -/
def torsor (n : GlobalNode ρ) : SchemeTorsor G (n.domain (points A ho)) :=
  (A.torsor (ho.nodeBack n)).pullback (domain A ho n)

/-- The map from the bundle of the lift to that of the part. -/
def backMap (n : GlobalNode ρ) :
    SchemeTorsor.MapOver (domain A ho n) (torsor A ho n) (A.torsor (ho.nodeBack n)) :=
  SchemeTorsor.MapOver.ofPullback _ _

/-- The restriction of the bundles of the lift. -/
def restrict (n n' : GlobalNode ρ) (h : n ≤ n') :
    SchemeTorsor.MapOver (GlobalNode.restrictDomain (points A ho) h)
      (torsor A ho n') (torsor A ho n) :=
  (backMap A ho n).lift ((backMap A ho n').comp (A.restrict (ho.nodeBack_monotone h))) _
    (graphsComplement.hom_ext (by
      simp only [domain, GlobalNode.restrictDomain, Category.assoc, GlobalNode.domainHom_ι]
      simp only [← Category.assoc, GlobalNode.domainHom_ι]))

/-- The restriction of the lift is that of the chain. -/
theorem restrict_hom_fst {n n' : GlobalNode ρ} (h : n ≤ n') :
    (restrict A ho n n' h).hom ≫ (backMap A ho n).hom =
      (backMap A ho n').hom ≫ (A.restrict (ho.nodeBack_monotone h)).hom :=
  SchemeTorsor.MapOver.lift_hom_fst (backMap A ho n) _ _ _

/-- The restriction of the lift along a reflexive step is the identity. -/
theorem restrict_refl (n : GlobalNode ρ) : (restrict A ho n n (le_refl n)).hom = 𝟙 _ := by
  apply (backMap A ho n).isPullback.hom_ext
  · rw [restrict_hom_fst, A.restrict_refl, Category.comp_id, Category.id_comp]
  · refine ((restrict A ho n n (le_refl n)).isPullback.w).trans ?_
    rw [Category.id_comp]
    refine (congrArg (_ ≫ ·) (graphsComplement.hom_ext ?_)).trans (Category.comp_id _)
    simp [GlobalNode.restrictDomain, GlobalNode.domainHom_ι, testHom]

/-- The restrictions of the lift compose. -/
theorem restrict_trans (n n' n'' : GlobalNode ρ) (h : n ≤ n') (h' : n' ≤ n'') :
    (restrict A ho n' n'' h').hom ≫ (restrict A ho n n' h).hom =
      (restrict A ho n n'' (h.trans h')).hom := by
  apply (backMap A ho n).isPullback.hom_ext
  · rw [Category.assoc, restrict_hom_fst, ← Category.assoc, restrict_hom_fst,
      Category.assoc, A.restrict_trans, restrict_hom_fst]
  · refine Eq.trans ?_ (restrict A ho n n'' (h.trans h')).isPullback.w.symm
    rw [Category.assoc, (restrict A ho n n' h).isPullback.w, ← Category.assoc,
      (restrict A ho n' n'' h').isPullback.w, Category.assoc]
    refine congrArg (_ ≫ ·) (graphsComplement.hom_ext ?_)
    simp only [GlobalNode.restrictDomain, Category.assoc, GlobalNode.domainHom_ι]
    simp only [← Category.assoc, GlobalNode.domainHom_ι]
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← PuncturedDiscData.testHom_comp, Category.id_comp]

variable (t : (n : GlobalNode ρ) → SchemeTorsor G (n.domain (points A ho)))
  (b : (n : GlobalNode ρ) →
    SchemeTorsor.MapOver (domain A ho n) (t n) (A.torsor (ho.nodeBack n)))
  (r : (n n' : GlobalNode ρ) → (h : n ≤ n') →
    SchemeTorsor.MapOver (GlobalNode.restrictDomain (points A ho) h) (t n') (t n))
  (hr : ∀ n, (r n n (le_refl n)).hom = 𝟙 _)
  (ht : ∀ (n n' n'' : GlobalNode ρ) (h : n ≤ n') (h' : n' ≤ n''),
    (r n' n'' h').hom ≫ (r n n' h).hom = (r n n'' (h.trans h')).hom)
  (hb : ∀ (n n' : GlobalNode ρ) (h : n ≤ n'), (r n n' h).hom ≫ (b n).hom =
    (b n').hom ≫ (A.restrict (ho.nodeBack_monotone h)).hom)

/-- The points of the part are those of the lift. -/
theorem points_labelMap (i : Fin A.operation.tgt.size) :
    A.points i = testHom (𝟙 A.algebra) ≫ points A ho (ModuleOperation.labelMap o i) := by
  simp [points, testHom]

/-- The map of the part of the curve of a node of the part to that of its lift. -/
def fromDomain (n : GlobalNode A.operation) : n.domain A.points ⟶ (n.lift o).domain (points A ho) :=
  GlobalNode.domainHom (points A ho) (n.lift o) n (𝟙 _) fun p hp => by
    obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := (GlobalNode.mem_puncturedPoints _).1 hp
    exact (GlobalNode.mem_puncturedPoints _).2 ⟨i, hi, points_labelMap A ho i⟩

/-- The map of bundles to the part at a node. -/
def fromTorsor (n : GlobalNode A.operation) :
    SchemeTorsor.MapOver (fromDomain A ho n) (A.torsor n) (t (n.lift o)) :=
  (b (n.lift o)).lift (A.restrict (ho.nodeBack_lift n).le) _
    (graphsComplement.hom_ext (by
      simp only [domain, fromDomain, GlobalNode.restrictDomain, Category.assoc,
        GlobalNode.domainHom_ι]
      simp only [← Category.assoc, GlobalNode.domainHom_ι]
      simp [testHom]))

/-- The map of bundles to the part is that of the bundles of the nodes of the part. -/
theorem fromTorsor_backMap (n : GlobalNode A.operation) :
    (fromTorsor A ho t b n).hom ≫ (b (n.lift o)).hom =
      (A.restrict (ho.nodeBack_lift n).le).hom :=
  SchemeTorsor.MapOver.lift_hom_fst (b (n.lift o)) _ _ _

include hb in
/-- The maps of bundles to the part respect restriction. -/
theorem fromTorsor_naturality {n n' : GlobalNode A.operation} (h : n ≤ n') :
    (A.restrict h).hom ≫ (fromTorsor A ho t b n).hom = (fromTorsor A ho t b n').hom ≫
      (r (n.lift o) (n'.lift o) (GlobalNode.lift_monotone o h)).hom := by
  apply (b (n.lift o)).isPullback.hom_ext
  · rw [Category.assoc, Category.assoc, fromTorsor_backMap, hb, ← Category.assoc
      (fromTorsor A ho t b n').hom, fromTorsor_backMap, A.restrict_trans, A.restrict_trans]
  · rw [Category.assoc, (fromTorsor A ho t b n).isPullback.w, ← Category.assoc,
      (A.restrict h).isPullback.w, Category.assoc, Category.assoc,
      (r _ _ (GlobalNode.lift_monotone o h)).isPullback.w,
      ← Category.assoc (fromTorsor A ho t b n').hom, (fromTorsor A ho t b n').isPullback.w,
      Category.assoc]
    refine congrArg (_ ≫ ·) (graphsComplement.hom_ext ?_)
    simp only [fromDomain, GlobalNode.restrictDomain, Category.assoc, GlobalNode.domainHom_ι]
    simp only [← Category.assoc, GlobalNode.domainHom_ι]

include hb in
/-- The bundle of the lift comes back to itself through the map to the part. -/
theorem backMap_fromTorsor (n : GlobalNode ρ) :
    (b n).hom ≫ (fromTorsor A ho t b (ho.nodeBack n)).hom ≫
        (r _ _ (ho.lift_nodeBack n).ge).hom = 𝟙 _ := by
  apply (b n).isPullback.hom_ext
  · rw [Category.id_comp, Category.assoc, Category.assoc, hb,
      ← Category.assoc (fromTorsor A ho t b _).hom, fromTorsor_backMap, A.restrict_trans]
    exact GlobalChain.comp_restrict_self _ _
  · rw [Category.id_comp, Category.assoc, Category.assoc,
      (r _ _ (ho.lift_nodeBack n).ge).isPullback.w,
      ← Category.assoc (fromTorsor A ho t b _).hom, (fromTorsor A ho t b _).isPullback.w,
      Category.assoc, ← Category.assoc, (b n).isPullback.w, Category.assoc]
    refine (congrArg (_ ≫ ·) (graphsComplement.hom_ext ?_)).trans (Category.comp_id _)
    simp only [domain, fromDomain, GlobalNode.restrictDomain, Category.assoc,
      GlobalNode.domainHom_ι]
    simp only [← Category.assoc, GlobalNode.domainHom_ι]
    simp [testHom]

/-- The chain with given bundles at the nodes of the parts of the curve of the lift. -/
abbrev ofBundles : GlobalChain.{u, w} X G :=
  LanglandsSpectral.GlobalChain.ofRestrictions (points A ho) t r hr ht

/-- The map to the part. -/
def fromOfBundles : GlobalChain.Hom (ofBundles A ho t r hr ht) A where
  operation := o
  map := 𝟙 _
  points_eq := points_labelMap A ho
  torsor := fromTorsor A ho t b
  naturality h := fromTorsor_naturality A ho t b r hb h

variable {B : GlobalChain.{u, w} X G} (g : GlobalChain.Hom B A) (v : B.operation ⟶ ρ)
  (hv : v ≫ o = g.operation)

include hv in
/-- A node of the whole goes where its node of the part goes. -/
theorem lift_eq (n : GlobalNode ρ) : n.lift v = (ho.nodeBack n).lift g.operation := by
  rw [← hv, GlobalNode.lift_comp, ho.lift_nodeBack]

include hv in
/-- The points of the lift come from those of the source of a map to the part. -/
theorem points_eq (j : Fin ρ.tgt.size) :
    points A ho j = testHom g.map ≫ B.points (ModuleOperation.labelMap v j) := by
  change A.points (ho.labelBack j) = _
  rw [g.points_eq, ← hv]
  exact congrArg (fun l => testHom g.map ≫ B.points (ModuleOperation.labelMap v l))
    (ho.labelMap_labelBack j)

/-- The map of the parts of the curve of a map that factors. -/
def factorDomain (n : GlobalNode ρ) : n.domain (points A ho) ⟶ (n.lift v).domain B.points :=
  GlobalNode.domainHom B.points (n.lift v) n g.map fun p hp => by
    obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := (GlobalNode.mem_puncturedPoints _).1 hp
    exact (GlobalNode.mem_puncturedPoints _).2 ⟨i, hi, points_eq A ho g v hv i⟩

/-- The maps of bundles of a map that factors. -/
def factorTorsor (n : GlobalNode ρ) :
    SchemeTorsor.MapOver (factorDomain A ho g v hv n) (t n) (B.torsor (n.lift v)) :=
  ((b n).comp (g.torsor (ho.nodeBack n))).compOver
    (B.restrict (lift_eq A ho g v hv n).le) (graphsComplement.hom_ext (by
      simp only [domain, factorDomain, GlobalNode.restrictDomain, GlobalChain.liftDomain,
        Category.assoc, GlobalNode.domainHom_ι]
      simp only [← Category.assoc, GlobalNode.domainHom_ι]
      simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        ← PuncturedDiscData.testHom_comp, Category.id_comp, Category.comp_id]))

include hb in
/-- They respect restriction. -/
theorem factorTorsor_naturality {n n' : GlobalNode ρ} (h : n ≤ n') :
    (r n n' h).hom ≫ (factorTorsor A ho t b g v hv n).hom =
      (factorTorsor A ho t b g v hv n').hom ≫
        (B.restrict (GlobalNode.lift_monotone v h)).hom := by
  change (r n n' h).hom ≫ ((b n).hom ≫ (g.torsor _).hom) ≫
    (B.restrict _).hom = (((b n').hom ≫ (g.torsor _).hom) ≫
      (B.restrict _).hom) ≫ (B.restrict _).hom
  rw [Category.assoc, ← Category.assoc (r n n' h).hom, hb,
    Category.assoc, ← Category.assoc (A.restrict _).hom, g.naturality, Category.assoc,
    B.restrict_trans, Category.assoc, Category.assoc, B.restrict_trans]

/-- The map that factors a map to the part. -/
def factor : GlobalChain.Hom B (ofBundles A ho t r hr ht) where
  operation := v
  map := g.map
  points_eq := points_eq A ho g v hv
  torsor := factorTorsor A ho t b g v hv
  naturality h := factorTorsor_naturality A ho t b r hb g v hv h

/-- It factors the map. -/
theorem factor_comp : GlobalChain.Hom.comp (factor A ho t b r hr ht hb g v hv)
    (fromOfBundles A ho t b r hr ht hb) = g := by
  refine GlobalChain.Hom.ext' hv (Category.comp_id _) fun n => ?_
  refine (GlobalChain.comp_restrict _ _ _).trans ?_
  change ((fromTorsor A ho t b n).hom ≫ ((b (n.lift o)).hom ≫
    (g.torsor (ho.nodeBack (n.lift o))).hom) ≫ (B.restrict (lift_eq A ho g v hv (n.lift o)).le).hom) ≫
      (B.restrict _).hom = _
  rw [Category.assoc (b _).hom, ← Category.assoc (fromTorsor A ho t b n).hom,
    fromTorsor_backMap, ← Category.assoc (A.restrict _).hom, g.naturality]
  exact (congrArg (· ≫ _) (GlobalChain.comp_restrict _ _ _)).trans
    ((GlobalChain.comp_restrict _ _ _).trans (GlobalChain.comp_restrict_self _ _))

/-- There is no other map that factors. -/
theorem eq_factor (χ : GlobalChain.Hom B (ofBundles A ho t r hr ht)) (h₁ : χ.operation = v)
    (h₂ : χ.map = g.map)
    (h₃ : GlobalChain.Hom.comp χ (fromOfBundles A ho t b r hr ht hb) = g) :
    χ = factor A ho t b r hr ht hb g v hv := by
  subst h₁
  refine GlobalChain.Hom.ext' rfl h₂ fun n => ?_
  refine (GlobalChain.comp_restrict_self _ _).trans ?_
  subst h₃
  change (χ.torsor n).hom = ((b n).hom ≫
    (((fromTorsor A ho t b (ho.nodeBack n)).hom ≫ (χ.torsor _).hom) ≫ (B.restrict _).hom)) ≫
      (B.restrict _).hom
  have nat : (r n _ (ho.lift_nodeBack n).ge).hom ≫ (χ.torsor n).hom =
      (χ.torsor _).hom ≫
        (B.restrict (GlobalNode.lift_monotone χ.operation (ho.lift_nodeBack n).ge)).hom :=
    χ.naturality (ho.lift_nodeBack n).ge
  have e : ∀ {P Q R S T U : Over (Spec (CommRingCat.of k))} (x : P ⟶ Q) (y : Q ⟶ R) (z : R ⟶ S)
      (p : S ⟶ T) (q : T ⟶ U), (x ≫ (y ≫ z) ≫ p) ≫ q = x ≫ y ≫ z ≫ p ≫ q := by
    intros; simp
  refine Eq.trans ?_ (e _ _ _ _ _).symm
  refine Eq.trans ?_ (congrArg
    (fun z => (b n).hom ≫ (fromTorsor A ho t b _).hom ≫ (χ.torsor _).hom ≫ z)
    (B.restrict_trans _ _)).symm
  refine Eq.trans ?_ (congrArg (fun z => (b n).hom ≫ (fromTorsor A ho t b _).hom ≫ z) nat)
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg ((b n).hom ≫ ·)
    (Category.assoc _ _ _)))
  exact (Category.id_comp _).symm.trans
    (congrArg (· ≫ (χ.torsor n).hom) (backMap_fromTorsor A ho t b r hb n).symm)

/-- **The lift of a chain backwards.** -/
abbrev chain : GlobalChain.{u, w} X G :=
  ofBundles A ho (torsor A ho) (restrict A ho) (restrict_refl A ho) (restrict_trans A ho)

/-- The map to the part. -/
abbrev fromChain : GlobalChain.Hom (chain A ho) A :=
  fromOfBundles A ho (torsor A ho) (backMap A ho) (restrict A ho) (restrict_refl A ho)
    (restrict_trans A ho) fun _ _ h => restrict_hom_fst A ho h

include hv in
/-- **The map to the part is cartesian.** -/
theorem existsUnique_factor :
    ∃! χ : GlobalChain.Hom B (chain A ho), χ.operation = v ∧ χ.map = g.map ∧
      GlobalChain.Hom.comp χ (fromChain A ho) = g :=
  ⟨factor A ho (torsor A ho) (backMap A ho) (restrict A ho) (restrict_refl A ho)
      (restrict_trans A ho) (fun _ _ h => restrict_hom_fst A ho h) g v hv,
    ⟨rfl, rfl, factor_comp A ho _ _ _ _ _ _ g v hv⟩,
    fun χ h => eq_factor A ho _ _ _ _ _ _ g v hv χ h.1 h.2.1 h.2.2⟩

end LanglandsTheory.ChainBack

end
