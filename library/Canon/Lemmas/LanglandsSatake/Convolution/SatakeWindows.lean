import Canon.LanglandsSatake.ConvolutionPairing
import Canon.LanglandsSatake.DeltaSystem
import Canon.Lemmas.CategoryTheory.StableSystem.ExtendHom
import Canon.Lemmas.ClassicalLanglands.DModule.StructureHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.ModuleEquivalence
import Canon.Lemmas.LanglandsSatake.Convolution.LiftDelta
import Canon.Lemmas.LanglandsSatake.Convolution.LiftLevelZero
import Canon.Lemmas.LanglandsSatake.Graph.LoopRelations
import Canon.Lemmas.LanglandsSatake.Level.Spreading
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologyInclusion
import Canon.Lemmas.LanglandsStatement.Satake.SystemBiproducts

/-!
# The windows of the Satake category

For levels `a` and `b` the modules of the Satake category at level `b` that vanish off the
Schubert varieties of level `b - a` form the category of the window `(a, b)`, with their lifts to
the graphs of loops.  An object of the Satake category has a level, from which on its members lie
in these categories, and the members are full and faithful in the maps of objects of the level.

## Main definitions

* `LanglandsSatake.windowModules`, `LanglandsSatake.moduleWindowLift`: the windows and their lifts.
* `LanglandsSatake.satakeLevel`: the level of an object.
* `LanglandsSatake.memberFunctor`, `LanglandsSatake.satakeMember`: the members, as functors to
  the windows.

## Main results

* `LanglandsSatake.bijective_satakeMember_map`: the members are full and faithful.
* `LanglandsSatake.exists_satakeMember_map_eq`: representatives of a map are its members.
* `LanglandsSatake.bijective_windowLift_member_map`: so are the lifts at windows from `0`.
* `LanglandsSatake.exists_delta_satakeLevel_zero`: the delta object, of level `0`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsStatement.MatrixRealisation ClassicalLanglands.ProperComparison

namespace LanglandsSatake

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient smooth_rationalPoint

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

/-- The modules of the window `(a, b)`: those of the Satake category at level `b` that vanish off
the Schubert varieties of level `b - a`, and only the zero modules when `b < a`. -/
abbrev windowModules (a b : ℕ) :
    ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))) :=
  fun M => ρ.IsSatakeModule P b M ∧ VanishesOffLevel ρ P (b - a) b M ∧ (a ≤ b ∨ Limits.IsZero M)

/-- The lifts of the modules of a window to the graphs of loops. -/
abbrev moduleWindowLift (a b : ℕ) : (windowModules ρ P a b).FullSubcategory ⥤
    SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a b)) :=
  (windowModules ρ P a b).ι ⋙ graphLift ρ a b

variable {ρ P}

omit [CharZero k] in
theorem VanishesOffLevel.mono {N M c : ℕ}
    {Y : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
    (h : VanishesOffLevel ρ P N c Y) (hNM : N ≤ M) : VanishesOffLevel ρ P M c Y :=
  let ⟨S, hS, h⟩ := h
  ⟨S, fun l hl => (hS l hl).mono hNM, h⟩

omit [CharZero k] in
theorem VanishesOffLevel.of_iso {N c : ℕ}
    {Y Y' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
    (e : Y ≅ Y') (h : VanishesOffLevel ρ P N c Y) : VanishesOffLevel ρ P N c Y' :=
  let ⟨S, hS, h⟩ := h
  ⟨S, hS, fun O hO => (h O hO).of_iso e⟩

/-- The inclusion of a level keeps the level off which a module vanishes. -/
theorem VanishesOffLevel.push {N c : ℕ}
    {Y : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
    (h : VanishesOffLevel ρ P N c Y) :
    VanishesOffLevel ρ P N (c + 1) ((pushforwardDModule (ρ.ambientInclusion c k)).obj Y) := by
  have := ρ.isClosedImmersion_ambientInclusion c k
  obtain ⟨S, hS, hY⟩ := h
  refine ⟨S, hS, fun V hV => (isZeroOn_pushforwardDModule_iff (ρ.ambientInclusion c k) Y).2
    (hY _ (Set.disjoint_left.2 fun x hx hxS => ?_))⟩
  obtain ⟨l, hl, hxl⟩ := Set.mem_iUnion₂.1 hxS
  exact Set.disjoint_left.1 hV hx
    (Set.mem_biUnion hl (image_schubertVariety_subset ρ P l ⟨x, hxl, rfl⟩))

/-- The zero modules lie in every window. -/
theorem windowModules_of_isZero {a b : ℕ}
    {Y : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hY : Limits.IsZero Y) : windowModules ρ P a b Y :=
  ⟨isSatakeModule_of_zero hY, ⟨∅, by simp, fun O _ W _ => ⟨fun x y => sub_eq_zero.1
    (congrArg (fun g : Y ⟶ Y => (g.val.app (Opposite.op W)).hom (x - y))
      (hY.eq_of_src (𝟙 Y) 0))⟩⟩, Or.inr hY⟩

/-- At a window in order the modules are those of the Satake category of level `b - a`. -/
theorem windowModules_iff {a b : ℕ} (hab : a ≤ b)
    {Y : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))} :
    windowModules ρ P a b Y ↔ ρ.IsSatakeModule P b Y ∧ VanishesOffLevel ρ P (b - a) b Y :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, Or.inl hab⟩⟩

variable (ρ P)

/-- An object has level `N` when from `N` on it is stable with members in the windows of width
`N`. -/
def HasSatakeLevel (A : ρ.SatakeCategory P) (N : ℕ) : Prop :=
  StableSystem.start A.obj ≤ N ∧ ∀ b, N ≤ b → ρ.IsSatakeModule P b (StableSystem.obj A.obj b) ∧
    VanishesOffLevel ρ P N b (StableSystem.obj A.obj b)

/-- Every object has a level. -/
theorem exists_hasSatakeLevel (A : ρ.SatakeCategory P) : ∃ N, HasSatakeLevel ρ P A N := by
  obtain ⟨m, hm⟩ := A.property
  let n₀ := max (StableSystem.start A.obj) m
  obtain ⟨-, ⟨S, hS⟩, -⟩ := hm n₀ (le_max_right _ _)
  choose f hf using fun l : X →+ ℤ => ρ.exists_isBounded (P.loopPoint l)
  let N := max n₀ (S.sup f)
  have hN : ∀ b, n₀ ≤ b → VanishesOffLevel ρ P N b (StableSystem.obj A.obj b) := fun b hb => by
    induction b, hb using Nat.le_induction with
    | base =>
      exact ⟨S, fun l hl => (hf l).mono ((Finset.le_sup hl).trans (le_max_right _ _)), hS⟩
    | succ b hb ih =>
      exact ih.push.of_iso (A.obj.iso b ((le_max_left _ m).trans hb))
  exact ⟨N, ((le_max_left _ m).trans (le_max_left _ _)), fun b hb =>
    ⟨hm b ((le_max_right _ m).trans ((le_max_left _ _).trans hb)),
      hN b ((le_max_left _ _).trans hb)⟩⟩

/-- The level of an object. -/
def satakeLevel (A : ρ.SatakeCategory P) : ℕ :=
  sInf {N | HasSatakeLevel ρ P A N}

theorem hasSatakeLevel_satakeLevel (A : ρ.SatakeCategory P) :
    HasSatakeLevel ρ P A (satakeLevel ρ P A) :=
  Nat.sInf_mem (exists_hasSatakeLevel ρ P A)

variable {ρ P} {a b : ℕ}

theorem start_le_of_satakeLevel_le {A : ρ.SatakeCategory P} (h : satakeLevel ρ P A ≤ b - a) :
    StableSystem.start A.obj ≤ b :=
  (hasSatakeLevel_satakeLevel ρ P A).1.trans (h.trans (Nat.sub_le b a))

/-- A member of an object of level `b - a` is a module of the window. -/
theorem windowModules_member (hab : a ≤ b) {A : ρ.SatakeCategory P}
    (h : satakeLevel ρ P A ≤ b - a) :
    windowModules ρ P a b (StableSystem.obj A.obj b) :=
  have hA := (hasSatakeLevel_satakeLevel ρ P A).2 b (h.trans (Nat.sub_le b a))
  (windowModules_iff hab).2 ⟨hA.1, hA.2.mono h⟩

omit [IsAlgClosed k] in
/-- The inclusions of the levels are faithful on modules. -/
theorem faithful_pushforwardDModule_ambientInclusion (n : ℕ) :
    (pushforwardDModule (ρ.ambientInclusion n k)).Faithful := by
  have := ρ.isClosedImmersion_ambientInclusion n k
  exact ⟨fun {A B} _ _ h => (bijective_map_pushforwardDModule _ A B).1 h⟩

omit [IsAlgClosed k] in
/-- Maps of the members at a level where two systems are stable are the maps of the systems. -/
theorem bijective_extendHom_member
    {A B : StableSystemCat k fun n => pushforwardDModule (ρ.ambientInclusion n k)}
    (hA : StableSystem.start A ≤ b) (hB : StableSystem.start B ≤ b) :
    Function.Bijective (StableSystemCat.extendHom (R := k) hA hB) := by
  have := fun n => faithful_pushforwardDModule_ambientInclusion (ρ := ρ) n
  refine ⟨StableSystemCat.extendHom_injective hA hB, fun f => ?_⟩
  obtain ⟨φ, rfl⟩ := StableSystem.Hom.mk_surjective f
  obtain ⟨m, hm⟩ := φ.2
  have key : ∀ n, b ≤ n → ∀ g : StableSystem.obj A n ⟶ StableSystem.obj B n,
      ∃ g₀, ∀ (hA' : StableSystem.start A ≤ n) (hB' : StableSystem.start B ≤ n),
        StableSystemCat.extendHom (R := k) hA hB g₀ =
          StableSystemCat.extendHom hA' hB' g := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => exact fun g => ⟨g, fun _ _ => rfl⟩
    | succ n hn ih =>
      intro g
      have := ρ.isClosedImmersion_ambientInclusion n k
      obtain ⟨g₁, hg₁⟩ := (bijective_map_pushforwardDModule (ρ.ambientInclusion n k) _ _).2
        ((A.iso n (hA.trans hn)).hom ≫ g ≫ (B.iso n (hB.trans hn)).inv)
      obtain ⟨g₀, hg₀⟩ := ih g₁
      refine ⟨g₀, fun _ _ => (hg₀ (hA.trans hn) (hB.trans hn)).trans ?_⟩
      obtain ⟨f, hf, hfc⟩ := StableSystemCat.exists_germ_extend (R := k) (hA.trans hn)
        (hB.trans hn) g₁
      subst hf
      have h := hfc n le_rfl (hA.trans hn) (hB.trans hn)
      rw [hg₁, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        cancel_epi] at h
      rw [← StableSystemCat.germ_eq_extendHom _ _ hfc, StableSystemCat.germ_eq_extendHom
        ((hA.trans hn).trans (Nat.le_succ n)) ((hB.trans hn).trans (Nat.le_succ n))
        fun i hi => hfc i ((Nat.le_succ n).trans hi), ← h]
  let n := max b m
  obtain ⟨g₀, hg₀⟩ := key n (le_max_left _ _) (φ.1 n)
  exact ⟨g₀, (hg₀ (hA.trans (le_max_left _ _)) (hB.trans (le_max_left _ _))).trans
    (StableSystemCat.germ_eq_extendHom _ _ fun i hi => hm i ((le_max_right _ _).trans hi)).symm⟩

variable (ρ P)

/-- The member at level `b` of a map of objects of level `b - a`. -/
def memberMap {A B : ρ.SatakeCategory P} (hA : satakeLevel ρ P A ≤ b - a)
    (hB : satakeLevel ρ P B ≤ b - a) (f : A ⟶ B) :
    StableSystem.obj A.obj b ⟶ StableSystem.obj B.obj b :=
  ((bijective_extendHom_member (start_le_of_satakeLevel_le hA)
    (start_le_of_satakeLevel_le hB)).2 f.hom).choose

theorem extendHom_memberMap {A B : ρ.SatakeCategory P} (hA : satakeLevel ρ P A ≤ b - a)
    (hB : satakeLevel ρ P B ≤ b - a) (f : A ⟶ B) :
    StableSystemCat.extendHom (R := k) (start_le_of_satakeLevel_le hA)
      (start_le_of_satakeLevel_le hB) (memberMap ρ P hA hB f) = f.hom :=
  ((bijective_extendHom_member (start_le_of_satakeLevel_le hA)
    (start_le_of_satakeLevel_le hB)).2 f.hom).choose_spec

/-- **The members at level `b`**, from the objects of level `b - a` to the modules of the
window, for `a ≤ b`. -/
def memberFunctor {a b : ℕ} (hab : a ≤ b) :
    ObjectProperty.FullSubcategory
        (fun A => satakeLevel ρ P A ≤ b - a : ObjectProperty (ρ.SatakeCategory P)) ⥤
      (windowModules ρ P a b).FullSubcategory where
  obj A := ⟨StableSystem.obj A.obj.obj b, windowModules_member hab A.property⟩
  map {A B} f := ObjectProperty.homMk (memberMap ρ P A.property B.property f.hom)
  map_id A := ObjectProperty.hom_ext _ <| (bijective_extendHom_member
      (start_le_of_satakeLevel_le A.property) (start_le_of_satakeLevel_le A.property)).1 <|
    (extendHom_memberMap ρ P A.property A.property (𝟙 A.obj)).trans
      (StableSystemCat.extendHom_id _).symm
  map_comp {A B D} f g := ObjectProperty.hom_ext _ <| (bijective_extendHom_member
      (start_le_of_satakeLevel_le A.property) (start_le_of_satakeLevel_le D.property)).1 <| by
    refine (extendHom_memberMap ρ P A.property D.property (f.hom ≫ g.hom)).trans ?_
    change _ = StableSystemCat.extendHom _ _
      (memberMap ρ P A.property B.property f.hom ≫ memberMap ρ P B.property D.property g.hom)
    rw [← StableSystemCat.extendHom_comp _ (start_le_of_satakeLevel_le B.property) _,
      extendHom_memberMap, extendHom_memberMap]
    rfl

/-- The members as functors to all the windows: zero when `b < a`. -/
def satakeMember (a b : ℕ) :
    ObjectProperty.FullSubcategory
        (fun A => satakeLevel ρ P A ≤ b - a : ObjectProperty (ρ.SatakeCategory P)) ⥤
      (windowModules ρ P a b).FullSubcategory :=
  if hab : a ≤ b then memberFunctor ρ P hab
  else
    open Limits ZeroObject in
    (Functor.const _).obj ⟨0, windowModules_of_isZero (isZero_zero _)⟩

theorem satakeMember_eq {a b : ℕ} (hab : a ≤ b) :
    satakeMember ρ P a b = memberFunctor ρ P hab :=
  dif_pos hab

/-- **The members are full and faithful.** -/
theorem bijective_satakeMember_map {a b : ℕ} (hab : a ≤ b) (A B : ObjectProperty.FullSubcategory
    (fun A => satakeLevel ρ P A ≤ b - a : ObjectProperty (ρ.SatakeCategory P))) :
    Function.Bijective fun f : A ⟶ B => (satakeMember ρ P a b).map f := by
  rw [satakeMember_eq ρ P hab]
  have hb := bijective_extendHom_member (start_le_of_satakeLevel_le A.property)
    (start_le_of_satakeLevel_le B.property)
  refine ⟨fun f g h => ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ ?_), fun g => ?_⟩
  · exact (extendHom_memberMap ρ P A.property B.property f.hom).symm.trans
      ((congrArg (fun m => StableSystemCat.extendHom _ _ m.hom) h).trans
        (extendHom_memberMap ρ P A.property B.property g.hom))
  · refine ⟨ObjectProperty.homMk (ObjectProperty.homMk (StableSystemCat.extendHom
      (start_le_of_satakeLevel_le A.property) (start_le_of_satakeLevel_le B.property) g.hom)),
      ObjectProperty.hom_ext _ (hb.1 ?_)⟩
    exact extendHom_memberMap ρ P A.property B.property _

/-- The representatives of a map are its members from some level on. -/
theorem exists_satakeMember_map_eq {A B : ρ.SatakeCategory P} (f : A ⟶ B)
    (fs : StableSystem.compatibleFamilies k A.obj B.obj) (hf : StableSystem.Hom.mk fs = f.hom) :
    ∃ n, ∀ a b (hab : a ≤ b), n ≤ b → ∀ (hA : satakeLevel ρ P A ≤ b - a) (hB : satakeLevel ρ P B ≤ b - a),
      ((memberFunctor ρ P hab).map (ObjectProperty.homMk f :
        (⟨A, hA⟩ : ObjectProperty.FullSubcategory
          (fun A => satakeLevel ρ P A ≤ b - a : ObjectProperty (ρ.SatakeCategory P))) ⟶
          ⟨B, hB⟩)).hom = fs.1 b := by
  obtain ⟨m, hm⟩ := fs.2
  refine ⟨m, fun a b _ hb hA hB => (bijective_extendHom_member (start_le_of_satakeLevel_le hA)
    (start_le_of_satakeLevel_le hB)).1 ((extendHom_memberMap ρ P hA hB f).trans ?_)⟩
  exact hf.symm.trans
    (StableSystemCat.germ_eq_extendHom _ _ fun i hi => hm i (hb.trans hi))

/-- **The lifts at the windows from `0` are full and faithful on objects.** -/
theorem bijective_windowLift_member_map (b : ℕ) (A B : ObjectProperty.FullSubcategory
    (fun A => satakeLevel ρ P A ≤ b - 0 : ObjectProperty (ρ.SatakeCategory P))) :
    Function.Bijective fun f : A ⟶ B => (satakeMember ρ P 0 b ⋙ moduleWindowLift ρ P 0 b).map f :=
  ((bijective_graphLift_zero_map ρ b (((satakeMember ρ P 0 b).obj A).property.2.1.isZeroOn_compl)
    (((satakeMember ρ P 0 b).obj B).property.2.1.isZeroOn_compl)).comp
      (ObjectProperty.fullyFaithfulι _).homEquiv.bijective).comp
        (bijective_satakeMember_map ρ P (Nat.zero_le b) A B)

omit [CharZero k] in
/-- The loop of the zero cocharacter is trivial. -/
theorem loopPoint_zero_eq_one : P.loopPoint 0 = 1 :=
  mul_left_cancel (a := P.loopPoint 0)
    (by rw [← HopfAlgebra.BorelTorus.loopPoint_add, zero_add, mul_one])

variable [ConnectedSpace (PrimeSpectrum H)]

/-- **The delta object at the base point, of level zero.** -/
theorem exists_delta_satakeLevel_zero (hG : HopfAlgebra.IsReductive k H) :
    ∃ A : ρ.SatakeCategory P, satakeLevel ρ P A = 0 ∧ StableSystem.start A.obj = 0 ∧
      IsDeltaAtBasePoint ρ P A := by
  let pt := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))
  have : IsClosedImmersion pt.hom := by
    have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
      rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
      infer_instance
    exact inferInstanceAs (IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap k k))))
  have hcl : ∀ n, IsClosedImmersion (ρ.loopPoint (K := k) n 1).left := fun n => by
    have : IsClosedImmersion ((ρ.loopPoint (K := k) n 1).left ≫ (ρ.latticeAmbient n k).hom) := by
      rw [Over.w]; infer_instance
    exact IsClosedImmersion.of_comp _ (ρ.latticeAmbient n k).hom
  have := hcl 0
  let δ : ∀ n, SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k)) := fun n =>
    (pushforwardDModule (ρ.loopPoint (K := k) n 1)).obj (DModule.structureSheaf pt).obj
  -- the support of level zero
  have hsupp : ∀ V : (ρ.latticeAmbient 0 k).left.Opens,
      Disjoint (V : Set (ρ.latticeAmbient 0 k).left) (⋃ l ∈ ({0} : Finset (X →+ ℤ)),
        ρ.schubertVariety P 0 l) → IsZeroOn (δ 0) V := fun V hV => by
    refine (isZeroOn_pushforwardDModule_iff _ _).2 fun U hU => ?_
    have hU' : U = ⊥ := eq_bot_iff.2 fun x hx => Set.disjoint_left.1 hV (hU hx)
      (Set.mem_biUnion (Finset.mem_singleton_self 0) (subset_closure ⟨1,
        ⟨isBounded_one ρ 0, ⟨1, by simp [loopPoint_zero_eq_one]⟩⟩, ?_⟩))
    · subst hU'
      exact subsingleton_sections_empty _
    · exact congrArg (ρ.loopPoint (K := k) 0 1).left.base
        (Subsingleton.elim (α := Spec (CommRingCat.of k)) _ _)
  have hδ : ρ.IsSatakeModule P 0 (δ 0) := by
    let : ∀ Z : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z)) :=
      fun Z => HasDerivedCategory.standard _
    let Y : SmoothVariety k := ⟨_, smoothSeparated_latticeAmbient ρ 0⟩
    let S : SmoothVariety k := ⟨pt, smooth_rationalPoint, inferInstance, inferInstance⟩
    let f : S ⟶ Y := ObjectProperty.homMk (ρ.loopPoint (K := k) 0 1)
    have : IsClosedImmersion (toSchemeHom f) := hcl 0
    have hol : IsHolonomicDModule (δ 0) :=
      isHolonomicDModule_pushforward f isHolonomicDModule_structureModule
    refine ⟨hol, ⟨{0}, hsupp⟩, ?_⟩
    have : Algebra.Smooth k H := hG.1
    have := ρ.smooth_ambientAction (k := k) 0
    have := JetAlgebra.smooth k H (2 * 0)
    have := ρ.smooth_latticeAmbient_jets (k := k) 0
    have e : ρ.ambientAction (k := k) 0 = ρ.ambientProjection 0 _ := by
      have key : ∀ (j : Fin ρ.count)
          (C : Matrix (ρ.Slots j 0) (ρ.Slots j 0) (JetAlgebra k H (2 * 0))) (hC : ∃ D, C * D = 1),
          latticeFactorMap (CommRingCat.ofHom (algebraMap k (JetAlgebra k H (2 * 0)))).hom C hC =
            latticeFactorMap _ (1 : Matrix (ρ.Slots j 0) (ρ.Slots j 0) _) ⟨1, one_mul 1⟩ :=
        fun j C hC => by
          obtain rfl : C = 1 :=
            Matrix.ext fun i => absurd i.down.2.isLt (Nat.not_lt_zero _)
          rfl
      exact congrArg Limits.Pi.lift (funext fun j => congrArg (_ ≫ ·) (key j _ _))
    rw [IsInvariantAlong, e]
    exact ⟨_, transferUnit _ _, transferUnit _ _,
      isUniversal_transferUnit _ hol.1.1, isUniversal_transferUnit _ hol.1.1⟩
  obtain ⟨A, ⟨e₀⟩, hstart, hsat⟩ := exists_satakeCategory_of_module ρ hG hδ
  have hlevel : HasSatakeLevel ρ P A 0 := by
    refine ⟨hstart, fun b hb => ⟨hsat b hb, ?_⟩⟩
    clear hb
    induction b with
    | zero =>
      refine VanishesOffLevel.of_iso e₀.symm ⟨{0}, fun l hl => ?_, hsupp⟩
      rw [Finset.mem_singleton.1 hl, loopPoint_zero_eq_one]
      exact isBounded_one ρ 0
    | succ b ih => exact ih.push.of_iso (A.obj.iso b (hstart.trans (Nat.zero_le b)))
  refine ⟨A, Nat.le_zero.1 (Nat.sInf_le hlevel), Nat.le_zero.1 hstart, 0, fun n _ => ?_⟩
  induction n with
  | zero => exact ⟨e₀⟩
  | succ n ih =>
    obtain ⟨e⟩ := ih (Nat.zero_le n)
    have := hcl n
    have := ρ.isClosedImmersion_ambientInclusion n k
    obtain ⟨c⟩ := nonempty_pushforwardDModule_comp_iso (ρ.loopPoint (K := k) n 1)
      (ρ.ambientInclusion n k)
    rw [ρ.loopPoint_ambientInclusion n (isBounded_one ρ n)] at c
    exact ⟨(A.obj.iso n (hstart.trans (Nat.zero_le n))).symm ≪≫
      (pushforwardDModule (ρ.ambientInclusion n k)).mapIso e ≪≫ c.app _⟩

end LanglandsSatake

end
