import Canon.LanglandsStatement.GlobalChain
import Canon.Lemmas.LanglandsStatement.GlobalNodeExamples

/-!
# The chains of one bundle

The operation of the identity of the module without labels has one node and that of one acting
Hecke colour has nodes before and after it. A bundle on the curve gives a chain over each tuple.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands InfinityCat

namespace LanglandsStatement.GlobalCutFixtures

/-- The identity of the module without labels. -/
def still : ModuleOperation.{w} :=
  ⟨HeckeExamples.obj 0 true 0 0, HeckeExamples.obj 0 true 0 0, 𝟙 _⟩

/-- One Hecke colour acts on the module without labels. -/
def oneStep : ModuleOperation.{w} :=
  ⟨HeckeExamples.obj 1 true 0 0, HeckeExamples.obj 0 true 0 1, HeckeExamples.hecke⟩

/-- The node before any modification. -/
def before (ρ : ModuleOperation.{w}) : GlobalNode ρ :=
  ⟨∅, ∅, Set.empty_subset _, fun _ _ _ h => h.elim⟩

/-- The node of all modifications. -/
def after (ρ : ModuleOperation.{w}) : GlobalNode ρ :=
  ⟨ModuleOperation.actingInputs ρ, ∅, subset_rfl,
    fun a b h _ => (ρ.hom.acting_of_before a b h).1⟩

/-- The identity of the module without labels has one node. -/
theorem node_still (n : GlobalNode still.{w}) : n = before still :=
  GlobalNode.ext (Set.ext fun a => Fin.elim0 a) (Set.ext fun a => Fin.elim0 a)

/-- All modifications of one step differ from none. -/
theorem before_ne_after : before oneStep.{w} ≠ after oneStep := fun h => by
  have hm : (0 : Fin 1) ∈ (after oneStep.{w}).inputs := ⟨rfl, rfl⟩
  rw [← h] at hm
  exact hm

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

section Restriction

variable {B : Scheme.{u}} {H : Over B} [GrpObj H] {Y U U' U'' : Over B} (P : SchemeTorsor H Y)
  {j : U ⟶ Y} {j' : U' ⟶ Y} {j'' : U'' ⟶ Y}

/-- The restriction of inverse images of one bundle. -/
def restrictPullback (g : U' ⟶ U) (w : g ≫ j = j' ≫ 𝟙 Y) :
    SchemeTorsor.MapOver g (P.pullback j') (P.pullback j) :=
  (SchemeTorsor.MapOver.idMap P rfl).restrict g w

/-- The inverse images of one bundle restrict by the identity along the identity. -/
theorem restrict_id {g : U ⟶ U} (hg : g = 𝟙 U) (w : g ≫ j = j ≫ 𝟙 Y) :
    (restrictPullback P g w).hom = 𝟙 _ := by
  refine (P.isPullback_pullbackFst j).hom_ext ?_ ?_
  · rw [restrictPullback, SchemeTorsor.MapOver.restrict_hom_fst]
    simp
  · rw [restrictPullback, SchemeTorsor.MapOver.restrict_hom_proj, hg]
    simp

/-- They restrict in stages. -/
theorem restrict_comp {g : U' ⟶ U} {g' : U'' ⟶ U'} {g'' : U'' ⟶ U} (h : g' ≫ g = g'')
    (w : g ≫ j = j' ≫ 𝟙 Y) (w' : g' ≫ j' = j'' ≫ 𝟙 Y) (w'' : g'' ≫ j = j'' ≫ 𝟙 Y) :
    (restrictPullback P g' w').hom ≫ (restrictPullback P g w).hom =
      (restrictPullback P g'' w'').hom := by
  simp only [restrictPullback]
  refine (P.isPullback_pullbackFst j).hom_ext ?_ ?_
  · rw [Category.assoc, SchemeTorsor.MapOver.restrict_hom_fst,
      SchemeTorsor.MapOver.restrict_hom_fst_assoc, SchemeTorsor.MapOver.restrict_hom_fst]
    simp
  · rw [Category.assoc, SchemeTorsor.MapOver.restrict_hom_proj,
      SchemeTorsor.MapOver.restrict_hom_proj, SchemeTorsor.MapOver.restrict_hom_proj_assoc, h]

/-- The inverse images of one bundle along a system of parts form a system of bundles. -/
theorem exists_system {N : Type} [Preorder N] (V : N → Over B) (i : ∀ n, V n ⟶ Y)
    (a : ∀ {n n'}, n ≤ n' → (V n' ⟶ V n)) (w : ∀ {n n'} (h : n ≤ n'), a h ≫ i n = i n' ≫ 𝟙 Y)
    (ha : ∀ n, a (le_refl n) = 𝟙 _)
    (ha' : ∀ {n n' n''} (h : n ≤ n') (h' : n' ≤ n''), a h' ≫ a h = a (h.trans h')) :
    ∃ (t : ∀ n, SchemeTorsor H (V n))
      (r : ∀ {n n'} (h : n ≤ n'), SchemeTorsor.MapOver (a h) (t n') (t n)),
      (∀ n, (r (le_refl n)).hom = 𝟙 _) ∧
      (∀ {n n' n''} (h : n ≤ n') (h' : n' ≤ n''), (r h').hom ≫ (r h).hom = (r (h.trans h')).hom) ∧
      ∀ n, Nonempty (SchemeTorsor.MapOver (i n) (t n) P) :=
  ⟨fun n => P.pullback (i n), fun h => restrictPullback P (a h) (w h),
    fun n => restrict_id P (ha n) (w _), fun h h' => restrict_comp P (ha' h h') (w h) (w h') _,
    fun n => ⟨.ofPullback P (i n)⟩⟩

end Restriction

omit [GrpObj G] in
/-- Restriction along nodes is inclusion in the curve. -/
theorem restrictDomain_ι {ρ : ModuleOperation.{w}} {R : CommAlgCat.{u} k}
    (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) {n n' : GlobalNode ρ} (h : n ≤ n') :
    GlobalNode.restrictDomain x h ≫ graphsComplementι _ =
      graphsComplementι (fun p : {p // p ∈ n'.puncturedPoints x} => p.1) ≫ 𝟙 _ := by
  rw [GlobalNode.restrictDomain, GlobalNode.domainHom_ι]
  simp [testHom]

variable {ρ : ModuleOperation.{w}} {R : CommAlgCat.{u} k}
  (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) (P : SchemeTorsor G (X ⊗ testScheme R))

omit [GrpObj G] in
theorem restrictDomain_refl (n : GlobalNode ρ) :
    GlobalNode.restrictDomain x (le_refl n) = 𝟙 _ :=
  graphsComplement.hom_ext ((restrictDomain_ι x (le_refl n)).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm))

omit [GrpObj G] in
theorem restrictDomain_trans {n n' n'' : GlobalNode ρ} (h : n ≤ n') (h' : n' ≤ n'') :
    GlobalNode.restrictDomain x h' ≫ GlobalNode.restrictDomain x h =
      GlobalNode.restrictDomain x (h.trans h') :=
  graphsComplement.hom_ext (by
    rw [Category.assoc, restrictDomain_ι, Category.comp_id, restrictDomain_ι, restrictDomain_ι])

/-- The inverse images of a bundle at the nodes, with their restrictions. -/
theorem exists_constant :
    ∃ (t : ∀ n : GlobalNode ρ, SchemeTorsor G (n.domain x))
      (r : ∀ {n n' : GlobalNode ρ} (h : n ≤ n'),
        SchemeTorsor.MapOver (GlobalNode.restrictDomain x h) (t n') (t n)),
      (∀ n, (r (le_refl n)).hom = 𝟙 _) ∧
      (∀ {n n' n'' : GlobalNode ρ} (h : n ≤ n') (h' : n' ≤ n''),
        (r h').hom ≫ (r h).hom = (r (h.trans h')).hom) ∧
      ∀ n, Nonempty (SchemeTorsor.MapOver (graphsComplementι _) (t n) P) :=
  exists_system P (GlobalNode.domain x) (fun _ => graphsComplementι _)
    (fun h => GlobalNode.restrictDomain x h) (restrictDomain_ι x) (restrictDomain_refl x)
    (restrictDomain_trans x)

end LanglandsStatement.GlobalCutFixtures

end
