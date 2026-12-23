import Canon.LanglandsStatement.GlobalChain
import Canon.Lemmas.ClassicalLanglands.Torsor.SquareRootTwo
import Canon.Lemmas.LanglandsStatement.GlobalNodeExamples

/-!
# A modification that changes the bundle

If nothing of the curve is left off the graphs of the points, any two bundles form a system of
torsors along the nodes.  Over `ℚ`, with a point as the curve and `μ₂` as the group, the trivial bundle and
the bundle of square roots of two are then the bundles before and after a modification, and they
are not isomorphic.

## Main definitions

* `LanglandsStatement.TwoBundles.curve`, `group`: the point over `ℚ` and `μ₂`.

## Main results

* `LanglandsStatement.TwoBundles.exists_system`: a system of torsors from two bundles.
* `LanglandsStatement.TwoBundles.exists_chain`: a chain with two bundles that are not isomorphic.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open scoped MonObj

namespace LanglandsStatement.TwoBundles

/-- The Hecke functor as an operation with the module as output. -/
def operation : ModuleOperation.{w} :=
  ⟨HeckeExamples.obj 1 true 0 0, HeckeExamples.obj 0 true 0 1, HeckeExamples.hecke⟩

open scoped Classical in
/-- The side of a node: whether the colour has acted. -/
def side (n : GlobalNode operation.{w}) : Bool :=
  decide ((0 : Fin 1) ∈ n.inputs)

/-- A node restricts to one on the other side only where the point is punctured. -/
theorem side_eq_of_le {n n' : GlobalNode operation.{w}} (h : n ≤ n')
    (hn : n'.punctured = ∅) : side n' = side n := by
  classical
  refine decide_eq_decide.2 (Classical.byContradiction fun hne => ?_)
  have := h.2 (0 : Fin 1) (fun e => hne e.symm) (0 : Fin 1) ⟨_, rfl, (0 : Fin 1), rfl⟩
  rw [hn] at this
  exact this

section Empty

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' : Over B}

omit [GrpObj G] in
/-- Maps out of something empty are equal. -/
theorem subsingleton_hom {P Q : Over B} (hP : IsEmpty P.left) : Subsingleton (P ⟶ Q) :=
  ⟨fun _ _ => Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)⟩

/-- A torsor on something empty is empty. -/
theorem isEmpty_tot (P : SchemeTorsor G Y) (hY : IsEmpty Y.left) : IsEmpty P.tot.left :=
  Function.isEmpty P.proj.left.base

/-- There is a map to any torsor from one on something empty. -/
theorem exists_map_of_isEmpty (P : SchemeTorsor G Y) (P' : SchemeTorsor G Y') (f : Y' ⟶ Y)
    (hY : IsEmpty Y'.left) : Nonempty (SchemeTorsor.MapOver f P' P) := by
  have hP := isEmpty_tot P' hY
  have hsub : ∀ {S Q : Over B}, IsEmpty S.left → Subsingleton (S ⟶ Q) := fun h => subsingleton_hom h
  let o : ∀ {S Q : Over B}, IsEmpty S.left → (S ⟶ Q) := fun {S Q} _ =>
    Over.homMk (isInitialOfIsEmpty.to Q.left) (isInitialOfIsEmpty.hom_ext _ _)
  refine ⟨⟨o hP, ⟨⟨(hsub hP).elim _ _⟩, ⟨Limits.PullbackCone.IsLimit.mk _
    (fun s => o (Function.isEmpty s.snd.left.base))
    (fun s => (hsub (Function.isEmpty s.snd.left.base)).elim _ _)
    (fun s => (hsub (Function.isEmpty s.snd.left.base)).elim _ _)
    (fun s _ _ _ => (hsub (Function.isEmpty s.snd.left.base)).elim _ _)⟩⟩,
    (hsub (Function.isEmpty (fst P'.tot G).left.base)).elim _ _⟩⟩

end Empty

section System

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y U U' : Over B}

/-- An inverse image of one of two bundles maps to that of the other when they are equal or the
source is empty, and then by the projections where they are equal. -/
theorem exists_map (P : Bool → SchemeTorsor G Y) {b b' : Bool} (j : U ⟶ Y) (j' : U' ⟶ Y)
    (r : U' ⟶ U) (w : r ≫ j = j') (h : IsEmpty U'.left ∨ b' = b) :
    ∃ m : SchemeTorsor.MapOver r ((P b').pullback j') ((P b).pullback j),
      ∀ e : b' = b, m.hom ≫ (P b).pullbackFst j =
        (P b').pullbackFst j' ≫ eqToHom (congrArg (fun c => (P c).tot) e) := by
  by_cases e : b' = b
  · subst e
    exact ⟨(SchemeTorsor.MapOver.ofPullback _ j).lift (SchemeTorsor.MapOver.ofPullback _ j') r w,
      fun _ => (SchemeTorsor.MapOver.lift_hom_fst _ _ _ _).trans (Category.comp_id _).symm⟩
  · obtain ⟨m⟩ := exists_map_of_isEmpty ((P b).pullback j) ((P b').pullback j') r
      (h.resolve_right e)
    exact ⟨m, fun e' => absurd e' e⟩

/-- The inverse images of two bundles along a system of open parts form a system of torsors when
comparable parts take one bundle or the smaller one is empty. -/
theorem exists_system {N : Type} [Preorder N] (P : Bool → SchemeTorsor G Y) (U : N → Over B)
    (j : ∀ n, U n ⟶ Y) [∀ n, Mono (j n)] (r : ∀ {n n'}, n ≤ n' → (U n' ⟶ U n))
    (w : ∀ {n n'} (h : n ≤ n'), r h ≫ j n = j n') (s : N → Bool)
    (hs : ∀ {n n'}, n ≤ n' → IsEmpty (U n').left ∨ s n' = s n) :
    ∃ (t : ∀ n, SchemeTorsor G (U n))
      (e : ∀ {n n'} (h : n ≤ n'), SchemeTorsor.MapOver (r h) (t n') (t n)),
      (∀ n, (e (le_refl n)).hom = 𝟙 _) ∧
      (∀ {n n' n''} (h : n ≤ n') (h' : n' ≤ n''), (e h').hom ≫ (e h).hom = (e (h.trans h')).hom) ∧
      ∀ n, Nonempty (t n ≅ (P (s n)).pullback (j n)) := by
  choose m hm using fun n n' (h : n ≤ n') =>
    exists_map P (j n) (j n') (r h) (w h) (hs h)
  refine ⟨fun n => (P (s n)).pullback (j n), fun {n n'} h => m n n' h, fun n => ?_,
    fun {n n' n''} h h' => ?_, fun _ => ⟨Iso.refl _⟩⟩
  · refine ((P (s n)).isPullback_pullbackFst (j n)).hom_ext ?_ ?_
    · rw [hm n n _ rfl, eqToHom_refl, Category.comp_id, Category.id_comp]
    · rw [(m n n _).isPullback.w,
        (cancel_mono (j n)).1 ((w (le_refl n)).trans (Category.id_comp _).symm)]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  · by_cases hn : IsEmpty (U n'').left
    · exact (subsingleton_hom (isEmpty_tot _ hn)).elim _ _
    · have e' := (hs h').resolve_left hn
      have hn' : ¬ IsEmpty (U n').left := fun h0 => hn (Function.isEmpty (r h').left.base)
      have e := (hs h).resolve_left hn'
      refine ((P (s n)).isPullback_pullbackFst (j n)).hom_ext ?_ ?_
      · rw [Category.assoc, hm n n' h e, ← Category.assoc, hm n' n'' h' e', Category.assoc,
          eqToHom_trans, hm n n'' _ (e'.trans e)]
      · rw [Category.assoc, (m n n' h).isPullback.w, reassoc_of% (m n' n'' h').isPullback.w,
          (m n n'' _).isPullback.w]
        exact congrArg (_ ≫ ·)
          ((cancel_mono (j n)).1 (by rw [Category.assoc, w, w, w]))

end System

section Glue

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {R : CommAlgCat.{u} k} (x : Fin operation.{w}.tgt.size → (testScheme R ⟶ X))

/-- The inclusion of the part of the curve of a node. -/
abbrev inclusion {ρ : ModuleOperation.{w}} (x : Fin ρ.tgt.size → (testScheme R ⟶ X))
    (n : GlobalNode ρ) : n.domain x ⟶ X ⊗ testScheme R :=
  graphsComplementι fun p : {p // p ∈ n.puncturedPoints x} => p.1

/-- Restriction is the inclusion of open parts. -/
theorem restrictDomain_inclusion {n n' : GlobalNode operation.{w}} (h : n ≤ n') :
    GlobalNode.restrictDomain x h ≫ inclusion x n = inclusion x n' := by
  rw [GlobalNode.restrictDomain, GlobalNode.domainHom_ι]
  simp [testHom]

end Glue

section Point

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsIso X.hom]
  {R : CommAlgCat.{u} k} (x : Fin operation.{w}.tgt.size → (testScheme R ⟶ X))

/-- On a curve that is a point nothing is left off the graph of a point. -/
theorem isEmpty_domain {n : GlobalNode operation.{w}} (hn : n.punctured.Nonempty) :
    IsEmpty (n.domain x).left := by
  obtain ⟨i, hi⟩ := hn
  refine ⟨fun z => ?_⟩
  have hz : (inclusion x n).left z ∈ graphsComplementOpens
      fun p : {p // p ∈ n.puncturedPoints x} => p.1 := z.2
  refine (mem_graphsComplementOpens _ _).1 hz
    ⟨_, (GlobalNode.mem_puncturedPoints x).2 ⟨i, hi, rfl⟩⟩
    ⟨(Limits.pullback.snd X.hom (testScheme R).hom) ((inclusion x n).left z), ?_⟩
  rw [← Scheme.Hom.comp_apply]
  have h : Limits.pullback.snd X.hom (testScheme R).hom ≫
      Limits.pullback.lift (x i).left (𝟙 _)
        ((Over.w (x i)).trans (Category.id_comp _).symm) = 𝟙 _ := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, Category.id_comp, ← cancel_mono X.hom,
        Category.assoc, Over.w (x i), Limits.pullback.condition]
    · rw [Category.assoc, Limits.pullback.lift_snd, Category.id_comp, Category.comp_id]
  exact congrArg (fun f : Limits.pullback X.hom (testScheme R).hom ⟶
    Limits.pullback X.hom (testScheme R).hom => f ((inclusion x n).left z)) h

end Point

open SchemeTorsor (squaring rootsOfTwo)

/-- The point as the curve. -/
abbrev curve : Over (Spec (CommRingCat.of ℚ)) :=
  𝟙_ _

/-- The square roots of unity as the group. -/
abbrev group : Over (Spec (CommRingCat.of ℚ)) :=
  SchemeTorsor.Kernel squaring

instance isIso_curve : IsIso curve.hom := by
  rw [Over.tensorUnit_hom]
  exact inferInstanceAs (IsIso (𝟙 (Spec (CommRingCat.of ℚ))))

instance isProper_curve : IsProper curve.hom := by
  rw [Over.tensorUnit_hom]
  exact inferInstanceAs (IsProper (𝟙 (Spec (CommRingCat.of ℚ))))

instance flat_group : Flat group.hom :=
  have : Subsingleton ↥(Spec (CommRingCat.of ℚ)) := SchemeTorsor.subsingleton_spec ℚ
  inferInstance

instance locallyOfFinitePresentation_group : LocallyOfFinitePresentation group.hom :=
  LocallyOfFinitePresentation.iff_locallyOfFiniteType.2
    (SchemeTorsor.locallyOfFiniteType_fibre η)

/-- The algebra of the chain. -/
abbrev algebra : CommAlgCat.{0} ℚ :=
  CommAlgCat.of ℚ ℚ

/-- The curve over the algebra. -/
abbrev base : Over (Spec (CommRingCat.of ℚ)) :=
  curve ⊗ testScheme algebra

/-- The rational point of the curve over the algebra. -/
def basePoint : 𝟙_ _ ⟶ base :=
  lift (𝟙 _) SchemeTorsor.toSpecRat

/-- The bundle on either side of the modification. -/
def bundle : Bool → SchemeTorsor group base
  | false => SchemeTorsor.trivial group base
  | true => rootsOfTwo.pullback (toUnit base)

/-- The two bundles are not isomorphic. -/
theorem isEmpty_iso_bundle : IsEmpty (bundle false ≅ bundle true) :=
  ⟨fun e => SchemeTorsor.isEmpty_rootsOfTwo.false
    (basePoint ≫ lift (𝟙 base) 1 ≫ e.hom.hom ≫ rootsOfTwo.pullbackFst (toUnit base))⟩

/-- There is a chain over `ℚ` with two bundles on the whole curve that are not isomorphic: the
trivial one before a modification and that of square roots of two after it. -/
theorem exists_chain : ∃ (A : GlobalChain.{0, w} curve group) (n n' : GlobalNode A.operation)
    (P P' : SchemeTorsor group (curve ⊗ testScheme A.algebra)),
    n.punctured = ∅ ∧ n'.punctured = ∅ ∧ Subsingleton (A.algebra →ₐ[ℚ] A.algebra) ∧
      IsEmpty (P ≅ P') ∧ Nonempty (A.torsor n ≅ P.pullback (inclusion A.points n)) ∧
      Nonempty (A.torsor n' ≅ P'.pullback (inclusion A.points n')) := by
  classical
  let x : Fin operation.{w}.tgt.size → (testScheme algebra ⟶ curve) := fun _ => toUnit _
  obtain ⟨t, r, h₁, h₂, ht⟩ := exists_system bundle (GlobalNode.domain x) (inclusion x)
    (fun h => GlobalNode.restrictDomain x h) (restrictDomain_inclusion x) side fun {n n'} h => by
      rcases n'.punctured.eq_empty_or_nonempty with hn | hn
      · exact Or.inr (side_eq_of_le h hn)
      · exact Or.inl (isEmpty_domain x hn)
  let before : GlobalNode operation.{w} := ⟨∅, ∅, Set.empty_subset _, fun _ _ _ h => h⟩
  let after : GlobalNode operation.{w} :=
    ⟨Set.univ, ∅, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ => Set.mem_univ _⟩
  have hb : side before = false := decide_eq_false (Set.notMem_empty (0 : Fin 1))
  have ha : side after = true := decide_eq_true (Set.mem_univ (0 : Fin 1))
  refine ⟨⟨operation, algebra, x, t, fun h => r h, h₁, fun h h' => h₂ h h'⟩, before, after,
    bundle false, bundle true, rfl, rfl, inferInstanceAs (Subsingleton (ℚ →ₐ[ℚ] ℚ)),
    isEmpty_iso_bundle, ?_, ?_⟩
  · exact hb ▸ ht before
  · exact ha ▸ ht after

end LanglandsStatement.TwoBundles
