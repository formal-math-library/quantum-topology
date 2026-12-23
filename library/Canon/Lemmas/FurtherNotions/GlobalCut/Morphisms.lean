import Canon.LanglandsStatement.GlobalCut
import Canon.Lemmas.LanglandsTheory.ColourChains.GlobalMorphisms
import Canon.Lemmas.LanglandsStatement.GlobalCutFixtures

/-!
# Morphisms of chains from maps of bundles at cuts

A morphism of chains is determined by its map of operations and its maps of bundles at cuts.  The
identity of the module without labels has one cut, and its chains have as morphisms the maps of
the bundles at that cut.

## Main results

* `FurtherNotions.GlobalCut.hom_eq_of_cutMap_eq`;
* `FurtherNotions.GlobalCut.existsUnique_cutMap_eq`.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsStatement.GlobalCutFixtures
open AlgebraicGeometry.SchemeTorsor
open LanglandsTheory.ColourChains (nodeι liftDomain_nodeι restrictDomain_liftDomain)

namespace FurtherNotions.GlobalCut

section

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' U U' : Over B}
  {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'} {P' : SchemeTorsor G U} {Q' : SchemeTorsor G U'}

/-- A map of the inverse images of torsors along isomorphisms comes from one of the torsors. -/
theorem exists_comp_eq {j : U ⟶ Y} {j' : U' ⟶ Y'} {i' : Y' ⟶ U'} (h : i' ≫ j' = 𝟙 Y')
    (h' : j' ≫ i' = 𝟙 U') (p : MapOver j P' P) (q : MapOver j' Q' Q) {f : U' ⟶ U}
    (m : MapOver f Q' P') {g : Y' ⟶ Y} (hg : i' ≫ f ≫ j = g) :
    ∃ v : MapOver g Q P, m.hom ≫ p.hom = q.hom ≫ v.hom := by
  let t := q.lift (MapOver.idMap Q rfl) _ h
  have ht : q.hom ≫ t.hom = 𝟙 _ := by
    refine q.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, MapOver.lift_hom_fst]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · rw [Category.assoc, t.isPullback.w, ← Category.assoc, q.isPullback.w, Category.assoc, h']
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  refine ⟨(t.comp m).compOver p ((Category.assoc _ _ _).trans hg), ?_⟩
  change _ = q.hom ≫ (t.hom ≫ m.hom) ≫ p.hom
  rw [Category.assoc, reassoc_of% ht]

end

/-- The cut with the colours of a node. -/
def cutOf {ρ : ModuleOperation.{w}} (n : GlobalNode ρ) : GlobalCut ρ :=
  ⟨⟨n.inputs, ∅, n.inputs_subset, n.mem_of_before⟩, rfl⟩

/-- It restricts to the node. -/
theorem cutOf_le {ρ : ModuleOperation.{w}} (n : GlobalNode ρ) : (cutOf n).1 ≤ n :=
  ⟨Set.empty_subset _, fun _ h => absurd Iff.rfl h⟩

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {A B : GlobalChain.{u, w} X G}

/-- A morphism of chains is determined by its map of operations and its maps of bundles at cuts. -/
theorem hom_eq_of_cutMap_eq {f g : GlobalChain.Hom A B} (ho : f.operation = g.operation)
    (h : ∀ (D : GlobalCut A.operation) (c : GlobalCut B.operation)
      (hf : D.1 ≤ c.1.lift f.operation) (hg : D.1 ≤ c.1.lift g.operation),
      GlobalChain.cutMap f hf = GlobalChain.cutMap g hg) : f = g := by
  have hm : f.map = g.map := congrArg BunPoint.Hom.map
    (h ((cutOf (before _)).lift f.operation) (cutOf (before _)) le_rfl (by rw [← ho]; exact le_rfl))
  obtain ⟨o, φ, hp, t, hn⟩ := f
  obtain ⟨o', φ', hp', t', hn'⟩ := g
  dsimp only at ho hm
  subst ho hm
  have hc (c : GlobalCut B.operation) : (t c.1).hom = (t' c.1).hom := by
    have e := congrArg (fun m => (BunPoint.Hom.torsor m).hom ≫ (A.torsor _).pullbackFst _)
      (h (c.lift o) c le_rfl le_rfl)
    have := GlobalNode.isIso_ι B.points c.2
    have : IsIso (c.1.wholeCurve B.points c.2) := by
      rw [GlobalNode.wholeCurve]
      infer_instance
    have : IsIso ((B.torsor c.1).pullbackFst (c.1.wholeCurve B.points c.2)) :=
      IsPullback.isIso_fst_of_isIso ((B.torsor c.1).isPullback_pullbackFst _) inferInstance
    refine (cancel_epi ((B.torsor c.1).pullbackFst (c.1.wholeCurve B.points c.2))).1 ?_
    have e₁ := (GlobalChain.cutMap_pullbackFst _ _).symm.trans
      (e.trans (GlobalChain.cutMap_pullbackFst _ _))
    exact (congrArg (_ ≫ ·) (GlobalChain.comp_restrict_self (t c.1).hom le_rfl)).symm.trans
      (e₁.trans (congrArg (_ ≫ ·) (GlobalChain.comp_restrict_self (t' c.1).hom le_rfl)))
  obtain rfl : t = t' := funext fun n => MapOver.ext
    ((A.restrict (GlobalNode.lift_monotone o (cutOf_le n))).isPullback.hom_ext
      ((hn (cutOf_le n)).symm.trans ((congrArg (_ ≫ ·) (hc (cutOf n))).trans (hn' (cutOf_le n))))
      ((t n).isPullback.w.trans (t' n).isPullback.w.symm))
  rfl

/-- The bundle at a cut maps to that of its node. -/
def cutFst (A : GlobalChain.{u, w} X G) (c : GlobalCut A.operation) :
    MapOver (c.1.wholeCurve A.points c.2) (A.cutBundle c.1 c.2).torsor (A.torsor c.1) :=
  MapOver.ofPullback _ _

/-- A bundle on the curve that restricts to that of the node of a cut maps to the one at the cut. -/
def toCut {D : GlobalCut A.operation} {P : SchemeTorsor G (X ⊗ testScheme A.algebra)}
    (e : MapOver (nodeι A.points D.1) (A.torsor D.1) P) :
    (⟨A.algebra, P⟩ : BunPoint X G) ⟶ A.cutBundle D.1 D.2 :=
  ⟨𝟙 _, (cutFst A D).compOver e ((GlobalNode.wholeCurve_ι A.points D.1 D.2).trans
    (show X ◁ testHom (𝟙 A.algebra) = 𝟙 _ by simp [testHom]).symm)⟩

/-- It is the bundle at the cut. -/
def cutIso {D : GlobalCut A.operation} {P : SchemeTorsor G (X ⊗ testScheme A.algebra)}
    (e : MapOver (nodeι A.points D.1) (A.torsor D.1) P) :
    (⟨A.algebra, P⟩ : BunPoint X G) ≅ A.cutBundle D.1 D.2 :=
  have := BunPoint.isStronglyCocartesian (toCut e)
  have : IsIso ((BunPoint.toAlgebra X G).map (toCut e)) := IsIso.id A.algebra
  have := Functor.IsStronglyCocartesian.isIso_of_base_isIso (BunPoint.toAlgebra X G)
    ((BunPoint.toAlgebra X G).map (toCut e)) (toCut e)
  asIso (toCut e)

/-- Maps of bundles on the curve that restrict to those of a morphism of chains are its maps of the
bundles at cuts. -/
theorem comp_cutIso {D : GlobalCut A.operation} {c : GlobalCut B.operation}
    {P : SchemeTorsor G (X ⊗ testScheme A.algebra)} {Q : SchemeTorsor G (X ⊗ testScheme B.algebra)}
    (e : MapOver (nodeι A.points D.1) (A.torsor D.1) P)
    (e' : MapOver (nodeι B.points c.1) (B.torsor c.1) Q) (f : GlobalChain.Hom A B)
    (h : D.1 ≤ c.1.lift f.operation) (m : (⟨A.algebra, P⟩ : BunPoint X G) ⟶ ⟨B.algebra, Q⟩)
    (hm : BunPoint.Hom.map m = f.map)
    (ht : (f.torsor c.1).hom ≫ (A.restrict h).hom ≫ e.hom = e'.hom ≫ (BunPoint.Hom.torsor m).hom) :
    m ≫ (cutIso e').hom = (cutIso e).hom ≫ GlobalChain.cutMap f h := by
  refine BunPoint.Hom.ext ((Category.comp_id _).trans (hm.trans (Category.id_comp _).symm)) ?_
  change ((B.torsor c.1).pullbackFst _ ≫ e'.hom) ≫ (BunPoint.Hom.torsor m).hom =
    (BunPoint.Hom.torsor (GlobalChain.cutMap f h)).hom ≫ (A.torsor D.1).pullbackFst _ ≫ e.hom
  rw [Category.assoc, ← ht, ← Category.assoc (BunPoint.Hom.torsor _).hom,
    GlobalChain.cutMap_pullbackFst]
  simp only [Category.assoc]

/-- A map of the bundles at two cuts is one of the bundles of their nodes. -/
theorem exists_node_map {D : GlobalCut A.operation} {c : GlobalCut B.operation}
    (m : A.cutBundle D.1 D.2 ⟶ B.cutBundle c.1 c.2) {g : c.1.domain B.points ⟶ D.1.domain A.points}
    (hg : g ≫ nodeι A.points D.1 = nodeι B.points c.1 ≫ (X ◁ testHom (BunPoint.Hom.map m))) :
    ∃ v : MapOver g (B.torsor c.1) (A.torsor D.1),
      (BunPoint.Hom.torsor m).hom ≫ (cutFst A D).hom = (cutFst B c).hom ≫ v.hom :=
  have := GlobalNode.isIso_ι B.points c.2
  exists_comp_eq (IsIso.hom_inv_id _) (GlobalNode.wholeCurve_ι _ _ c.2) (cutFst A D)
    (cutFst B c) (BunPoint.Hom.torsor m) (by
      refine graphsComplement.hom_ext ?_
      rw [Category.assoc, Category.assoc, GlobalNode.wholeCurve_ι]
      exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans hg.symm)

/-- A map of the bundles at a node below all the others gives a morphism of chains. -/
theorem exists_hom_of_node (o : A.operation ⟶ B.operation) (φ : A.algebra ⟶ B.algebra)
    (hp : ∀ i, B.points i = testHom φ ≫ A.points (ModuleOperation.labelMap o i))
    {n₀ : GlobalNode B.operation} (h₀ : ∀ n, n₀ ≤ n)
    (v : MapOver (GlobalChain.liftDomain o φ hp n₀) (B.torsor n₀) (A.torsor (n₀.lift o))) :
    ∃ f : GlobalChain.Hom A B, ∃ ho : f.operation = o, f.map = φ ∧
      (f.torsor n₀).hom ≫ (A.restrict (n := n₀.lift o) (by rw [ho])).hom = v.hom := by
  have hl {n n' : GlobalNode B.operation} (h : n ≤ n') := restrictDomain_liftDomain o φ hp h
  have ht (n : GlobalNode B.operation) :
      ∃ t : MapOver (GlobalChain.liftDomain o φ hp n) (B.torsor n) (A.torsor (n.lift o)),
        t.hom ≫ (A.restrict (GlobalNode.lift_monotone o (h₀ n))).hom =
          (B.restrict (h₀ n)).hom ≫ v.hom :=
    ⟨(A.restrict (GlobalNode.lift_monotone o (h₀ n))).lift ((B.restrict (h₀ n)).comp v) _
      (hl (h₀ n)).symm, MapOver.lift_hom_fst _ _ _ _⟩
  choose t ht using ht
  refine ⟨⟨o, φ, hp, t, fun {n n'} h => ?_⟩, rfl, rfl, ?_⟩
  · refine (A.restrict (GlobalNode.lift_monotone o (h₀ n))).isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, ht, Category.assoc, A.restrict_trans, ht, ← Category.assoc,
        B.restrict_trans]
    · rw [Category.assoc, (t n).isPullback.w, ← Category.assoc, (B.restrict h).isPullback.w,
        Category.assoc, hl, Category.assoc, (A.restrict _).isPullback.w, ← Category.assoc]
      exact (congrArg (· ≫ _) (t n').isPullback.w.symm).trans (Category.assoc _ _ _)
  · refine (ht n₀).trans ?_
    rw [B.restrict_refl]
    exact Category.id_comp _

/-- A map of the bundles at a cut below every node that takes points to points is that of a
morphism of chains. -/
theorem exists_cutMap_eq (o : A.operation ⟶ B.operation) {c : GlobalCut B.operation}
    (h₀ : ∀ n, c.1 ≤ n) (m : A.cutBundle (c.lift o).1 (c.lift o).2 ⟶ B.cutBundle c.1 c.2)
    (hp : ∀ i, B.points i =
      testHom (BunPoint.Hom.map m) ≫ A.points (ModuleOperation.labelMap o i)) :
    ∃ (f : GlobalChain.Hom A B) (h : (c.lift o).1 ≤ c.1.lift f.operation),
      GlobalChain.cutMap f h = m := by
  obtain ⟨v, hv⟩ := exists_node_map m (g := GlobalChain.liftDomain o _ hp c.1)
    (liftDomain_nodeι o _ hp c.1)
  obtain ⟨f, ho, hm, hf⟩ := exists_hom_of_node o _ hp h₀ v
  have h : (c.lift o).1 ≤ c.1.lift f.operation := by
    rw [ho]
    exact le_rfl
  have e := (GlobalChain.cutMap_pullbackFst f h).trans
    ((congrArg (_ ≫ ·) hf).trans hv.symm)
  have hm' : BunPoint.Hom.map (GlobalChain.cutMap f h) = BunPoint.Hom.map m := hm
  refine ⟨f, h, ?_⟩
  generalize GlobalChain.cutMap f h = m' at e hm'
  obtain ⟨φ, t⟩ := m
  obtain ⟨φ', t'⟩ := m'
  obtain rfl : φ' = φ := hm'
  exact BunPoint.Hom.ext rfl (((A.torsor _).isPullback_pullbackFst _).hom_ext e
    (t'.isPullback.w.trans t.isPullback.w.symm))

/-- The tuple without colours and labels has no map to itself but the identity. -/
theorem hom_obj (f g : HeckeExamples.obj.{w} 0 true 0 0 ⟶ HeckeExamples.obj 0 true 0 0) :
    f = g := by
  obtain ⟨⟨i, l, _, _, _, b, _, _, _, _, _⟩, s, a, _, _, t, c, _, _, _, _⟩ := f
  obtain ⟨⟨i', l', _, _, _, b', _, _, _, _, _⟩, s', a', _, _, t', c', _, _, _, _⟩ := g
  obtain rfl : i = i' := funext fun a => Fin.elim0 a
  obtain rfl : l = l' := funext fun a => Fin.elim0 a
  obtain rfl : b = b' := funext fun a => Fin.elim0 a
  obtain rfl : s = s' := funext fun a => Fin.elim0 a
  obtain rfl : a = a' := funext fun a => Fin.elim0 a
  obtain rfl : t = t' := funext fun a => Fin.elim0 a
  obtain rfl : c = c' := funext fun a => Fin.elim0 a
  rfl

/-- The identity of the module without labels has no other endomorphism. -/
theorem hom_still {ρ ρ' : ModuleOperation.{w}} (h : ρ = still) (h' : ρ' = still) (f g : ρ ⟶ ρ') :
    f = g := by
  subst h h'
  exact InfinityCat.Operation.Hom.ext (hom_obj _ _) (hom_obj _ _)

/-- Over the identity of the module without labels each map of the bundles at the cuts is that of
exactly one morphism of chains. -/
theorem existsUnique_cutMap_eq (hA : A.operation = still) (hB : B.operation = still)
    {D : GlobalCut A.operation} {c : GlobalCut B.operation}
    (m : A.cutBundle D.1 D.2 ⟶ B.cutBundle c.1 c.2) :
    ∃! f : GlobalChain.Hom A B, ∃ h : D.1 ≤ c.1.lift f.operation, GlobalChain.cutMap f h = m := by
  have hn {ρ : ModuleOperation.{w}} (h : ρ = still) (n n' : GlobalNode ρ) : n = n' := by
    subst h
    exact (node_still n).trans (node_still n').symm
  have : IsEmpty (Fin B.operation.tgt.size) := by
    rw [hB]
    exact inferInstanceAs (IsEmpty (Fin 0))
  obtain rfl : D = c.lift (eqToHom (hA.trans hB.symm)) := Subtype.ext (hn hA _ _)
  obtain ⟨f, h, hf⟩ := exists_cutMap_eq _ (fun n => (hn hB _ _).le) m isEmptyElim
  refine ⟨f, ⟨h, hf⟩, fun g ⟨h', hg⟩ =>
    hom_eq_of_cutMap_eq (hom_still hA hB _ _) fun D' c' h₁ h₂ => ?_⟩
  obtain rfl : D' = c.lift (eqToHom (hA.trans hB.symm)) := Subtype.ext (hn hA _ _)
  obtain rfl : c' = c := Subtype.ext (hn hB _ _)
  exact hg.trans hf.symm

end FurtherNotions.GlobalCut

end
