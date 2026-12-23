import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.InfinityCat.MarkedDescent.Equivalence
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Sections on a covered base, in homotopy categories

Let a simplicial set be covered by two monomorphisms with their intersection.  In homotopy
categories, morphisms of coCartesian sections with compatible restrictions to the parts lift, a
morphism invertible on both parts is invertible, and sections on the parts with an isomorphism on
the intersection glue.  This is all that is needed to work with sheaves on two opens and their
overlap.

## Main definitions and results

* `InfinityCat.MarkedPair.IsSectionsCover`: the restrictions to the parts of a cover.
* `InfinityCat.MarkedPair.IsSectionsCover.exists_map_eq`: morphisms lift.
* `InfinityCat.MarkedPair.IsSectionsCover.isIso_of_isIso`: restrictions detect isomorphisms.
* `InfinityCat.MarkedPair.IsSectionsCover.exists_obj`: sections glue.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open Truncated (HomotopyCategory.homMk)

/-- A morphism of homotopy categories over an edge of the base of an inner fibration is the class
of an edge over it. -/
theorem exists_homMk_eq_and_map_eq {X Y : SSet.{u}} (F : X ⟶ Y) [InnerFibration F]
    [Quasicategory X] [Quasicategory Y] {x y : X _⦋0⦌}
    (m : Truncated.HomotopyCategory.mk (V := (truncation 2).obj X) x ⟶
      Truncated.HomotopyCategory.mk y)
    (e' : Edge (F.app _ x) (F.app _ y))
    (h : (hoFunctor.map F).toFunctor.map m = Truncated.HomotopyCategory.homMk e'.toTruncated) :
    ∃ e : Edge x y, Truncated.HomotopyCategory.homMk e.toTruncated = m ∧
      F.app _ e.edge = e'.edge := by
  obtain ⟨e₀, rfl⟩ := TwoCells.exists_homMk_eq m
  obtain ⟨τ⟩ := (TwoCells.nonempty_compStruct_iff (e₀.map F) (Edge.id _) e').2 (by
    rw [← h]
    exact (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _))
  obtain ⟨σ, h₂, h₀, hσ⟩ := exists_triangle_over F e₀.edge (Edge.id y).edge
    (e₀.tgt_eq.trans (Edge.id y).src_eq.symm) τ.simplex τ.d₂
    (τ.d₀.trans (σ_naturality_apply F 0 y).symm)
  let e : Edge x y := Edge.mk (X.δ 1 σ)
    (by rw [← e₀.src_eq, ← h₂]; exact (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl σ).symm)
    (by
      rw [← (Edge.id y).tgt_eq, ← h₀]
      exact δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ)
  refine ⟨e, ?_, by rw [← τ.d₁, ← hσ, ← δ_naturality_apply]; rfl⟩
  have := (TwoCells.nonempty_compStruct_iff e₀ (Edge.id y) e).1
    ⟨Edge.CompStruct.mk σ h₂ h₀ rfl⟩
  rw [← this]
  exact (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _)

/-- The class of an edge with renamed endpoints. -/
theorem homMk_ofEq {X : SSet.{u}} {x y x' y' : X _⦋0⦌} (e : Edge x y) (hx : x = x') (hy : y = y')
    (ex : Truncated.HomotopyCategory.mk (V := (truncation 2).obj X) x =
      Truncated.HomotopyCategory.mk x')
    (ey : Truncated.HomotopyCategory.mk (V := (truncation 2).obj X) y =
      Truncated.HomotopyCategory.mk y') :
    Truncated.HomotopyCategory.homMk e.toTruncated ≫ eqToHom ey =
      eqToHom ex ≫ Truncated.HomotopyCategory.homMk (e.ofEq hx hy).toTruncated := by
  subst hx hy
  simp
  rfl

/-- The compatibility of a glued object with the given isomorphism on the intersection. -/
theorem glue_compatible {C C' D : Type*} [Category* C] [Category* C'] [Category* D] (F : C ⥤ D)
    (G : C' ⥤ D) {r a : C} {r' c c' : C'} (p : r = a) (p' : r' = c') (ε : c ≅ c')
    (η : G.obj c' = F.obj a) (h : F.obj r = G.obj r') :
    F.map (eqToIso p).hom ≫ (eqToIso η).inv ≫ (G.mapIso ε).inv =
      eqToHom h ≫ G.map (eqToIso p' ≪≫ ε.symm).hom := by
  subst p p'
  simp

namespace MarkedPair

/-- The component at a vertex of a restricted homotopy. -/
theorem app_σ_of_eq_whiskerRight_comp {KA K X : SSet.{u}} {i : KA ⟶ K} {uA : KA ⊗ Δ[1] ⟶ X}
    {u : K ⊗ Δ[1] ⟶ X} (h : uA = i ▷ _ ≫ u) (v : KA _⦋0⦌) :
    uA.app _ (KA.σ 0 v, stdSimplex.objEquiv.symm (𝟙 _)) =
      u.app _ (K.σ 0 (i.app _ v), stdSimplex.objEquiv.symm (𝟙 _)) := by
  subst h
  exact congrArg (fun z => u.app _ ((z, stdSimplex.objEquiv.symm (𝟙 _)) : (K ⊗ Δ[1]) _⦋1⦌))
    (σ_naturality_apply i 0 v)

variable {X S T K KA KC P L : SSet.{u}}

/-- Restrictions of the coCartesian sections at a vertex to the two parts of a cover and on to
their intersection. -/
structure IsSectionsCover (q : X ⟶ S) {g : K ⊗ T ⟶ S} {gA : KA ⊗ T ⟶ S} {gC : KC ⊗ T ⟶ S}
    {gP : P ⊗ T ⟶ S} {t : T _⦋0⦌} (i : KA ⟶ K) (j : KC ⟶ K) (a : P ⟶ KA) (b : P ⟶ KC)
    (RA : (sectionsAt q g t : SSet.{u}) ⟶ (sectionsAt q gA t : SSet.{u}))
    (RC : (sectionsAt q g t : SSet.{u}) ⟶ (sectionsAt q gC t : SSet.{u}))
    (FA : (sectionsAt q gA t : SSet.{u}) ⟶ (sectionsAt q gP t : SSet.{u}))
    (FC : (sectionsAt q gC t : SSet.{u}) ⟶ (sectionsAt q gP t : SSet.{u})) : Prop where
  cover : ∀ (Δ : SimplexCategoryᵒᵖ) (x : K.obj Δ), (∃ y, i.app Δ y = x) ∨ ∃ y, j.app Δ y = x
  inter : ∀ (Δ : SimplexCategoryᵒᵖ) (x : KA.obj Δ) (y : KC.obj Δ), i.app Δ x = j.app Δ y →
    ∃ p, a.app Δ p = x ∧ b.app Δ p = y
  comm : a ≫ i = b ≫ j
  baseA : i ▷ T ≫ g = gA
  baseC : j ▷ T ≫ g = gC
  baseP : b ▷ T ≫ gC = gP
  familyA : KA ◁ RA ≫ sectionFamily q gA t = i ▷ _ ≫ sectionFamily q g t
  familyC : KC ◁ RC ≫ sectionFamily q gC t = j ▷ _ ≫ sectionFamily q g t
  familyA' : P ◁ FA ≫ sectionFamily q gP t = a ▷ _ ≫ sectionFamily q gA t
  familyC' : P ◁ FC ≫ sectionFamily q gP t = b ▷ _ ≫ sectionFamily q gC t

namespace IsSectionsCover

variable {q : X ⟶ S} {g : K ⊗ T ⟶ S} {gA : KA ⊗ T ⟶ S} {gC : KC ⊗ T ⟶ S} {gP : P ⊗ T ⟶ S}
  {t : T _⦋0⦌} {i : KA ⟶ K} {j : KC ⟶ K} {a : P ⟶ KA} {b : P ⟶ KC}
  {RA : (sectionsAt q g t : SSet.{u}) ⟶ (sectionsAt q gA t : SSet.{u})}
  {RC : (sectionsAt q g t : SSet.{u}) ⟶ (sectionsAt q gC t : SSet.{u})}
  {FA : (sectionsAt q gA t : SSet.{u}) ⟶ (sectionsAt q gP t : SSet.{u})}
  {FC : (sectionsAt q gC t : SSet.{u}) ⟶ (sectionsAt q gP t : SSet.{u})}
  (H : IsSectionsCover q i j a b RA RC FA FC)

include H

/-- Maps out of a product with a covered base are determined on the parts. -/
theorem whiskerRight_hom_ext {Y : SSet.{u}} {G G' : K ⊗ L ⟶ Y} (hA : i ▷ L ≫ G = i ▷ L ≫ G')
    (hC : j ▷ L ≫ G = j ▷ L ≫ G') : G = G' := by
  ext Δ ⟨x, s⟩
  obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := H.cover Δ x
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hA Δ) ((y, s) : (KA ⊗ L).obj Δ)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hC Δ) ((y, s) : (KC ⊗ L).obj Δ)

/-- Maps out of products with the two parts that agree on the intersection glue, edge by edge. -/
theorem exists_whiskerRight_desc [Mono i] [Mono j] (uA : KA ⊗ L ⟶ X) (uC : KC ⊗ L ⟶ X)
    (h : a ▷ L ≫ uA = b ▷ L ≫ uC)
    (hAe : ∀ (e : KA _⦋1⦌) (s : L _⦋0⦌), IsCoCartesianEdge q (uA.app _ (e, L.σ 0 s)))
    (hCe : ∀ (e : KC _⦋1⦌) (s : L _⦋0⦌), IsCoCartesianEdge q (uC.app _ (e, L.σ 0 s))) :
    ∃ G : K ⊗ L ⟶ X, i ▷ L ≫ G = uA ∧ j ▷ L ≫ G = uC ∧
      ∀ (e : K _⦋1⦌) (s : L _⦋0⦌), IsCoCartesianEdge q (G.app _ (e, L.σ 0 s)) := by
  have hmono : ∀ {A : SSet.{u}} (f : A ⟶ K) [Mono f], Mono (f ▷ L) := fun f _ =>
    (NatTrans.mono_iff_mono_app _).2 fun Δ => (mono_iff_injective _).2 fun x y hxy => Prod.ext
      ((mono_iff_injective (f.app Δ)).1 inferInstance (congrArg Prod.fst hxy :))
      (congrArg Prod.snd hxy :)
  have := hmono i
  have := hmono j
  obtain ⟨w, hwA, hwC⟩ := exists_map_on_union (i ▷ L) (j ▷ L) uA uC (by
    rintro Δ ⟨x, s⟩ ⟨y, s'⟩ hxy
    obtain rfl : s = s' := (congrArg Prod.snd hxy :)
    obtain ⟨p, rfl, rfl⟩ := H.inter Δ x y (congrArg Prod.fst hxy :)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h Δ) ((p, s) : (P ⊗ L).obj Δ))
  have hle : (⊤ : (K ⊗ L).Subcomplex) ≤
      Subcomplex.range (i ▷ L) ⊔ Subcomplex.range (j ▷ L) := by
    rintro Δ ⟨x, s⟩ -
    obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := H.cover Δ x
    exacts [Or.inl ⟨(y, s), rfl⟩, Or.inr ⟨(y, s), rfl⟩]
  refine ⟨Subcomplex.lift (𝟙 _) (fun Δ x _ => hle Δ trivial) ≫ w, ?_, ?_, fun e s => ?_⟩
  · ext Δ x
    exact hwA Δ x _
  · ext Δ x
    exact hwC Δ x _
  · obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := H.cover _ e
    · exact (congrArg (IsCoCartesianEdge q) (hwA _ ((y, L.σ 0 s) : (KA ⊗ L) _⦋1⦌) _)).mpr (hAe y s)
    · exact (congrArg (IsCoCartesianEdge q) (hwC _ ((y, L.σ 0 s) : (KC ⊗ L) _⦋1⦌) _)).mpr (hCe y s)

/-- The two restrictions to the intersection agree. -/
theorem w : RA ≫ FA = RC ≫ FC := by
  have h₁ := whiskerLeft_restrict_sectionFamily H.familyA' RA
  have h₂ := whiskerLeft_restrict_sectionFamily H.familyC' RC
  rw [H.familyA] at h₁
  rw [H.familyC] at h₂
  refine sectionsAt_hom_ext (h₁.trans (Eq.trans ?_ h₂.symm))
  generalize sectionFamily q g t = F
  rw [← Category.assoc, ← Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight, H.comm]

/-- Maps to the sections are determined by their restrictions to the parts. -/
theorem hom_ext {l l' : L ⟶ (sectionsAt q g t : SSet.{u})} (hA : l ≫ RA = l' ≫ RA)
    (hC : l ≫ RC = l' ≫ RC) : l = l' := by
  refine sectionsAt_hom_ext ?_
  have eA : i ▷ L ≫ K ◁ l ≫ sectionFamily q g t = i ▷ L ≫ K ◁ l' ≫ sectionFamily q g t := by
    rw [← whiskerLeft_restrict_sectionFamily H.familyA l,
      ← whiskerLeft_restrict_sectionFamily H.familyA l', hA]
  have eC : j ▷ L ≫ K ◁ l ≫ sectionFamily q g t = j ▷ L ≫ K ◁ l' ≫ sectionFamily q g t := by
    rw [← whiskerLeft_restrict_sectionFamily H.familyC l,
      ← whiskerLeft_restrict_sectionFamily H.familyC l', hC]
  exact H.whiskerRight_hom_ext eA eC

/-- Maps to the sections on the parts that agree on the intersection glue. -/
theorem exists_hom [Mono i] [Mono j] (lA : L ⟶ (sectionsAt q gA t : SSet.{u}))
    (lC : L ⟶ (sectionsAt q gC t : SSet.{u})) (h : lA ≫ FA = lC ≫ FC) :
    ∃ l : L ⟶ (sectionsAt q g t : SSet.{u}), l ≫ RA = lA ∧ l ≫ RC = lC := by
  obtain ⟨hAq, hAe⟩ := whiskerLeft_sectionFamily_spec lA
  obtain ⟨hCq, hCe⟩ := whiskerLeft_sectionFamily_spec lC
  replace hAq : (KA ◁ lA ≫ sectionFamily q gA t) ≫ q = fst _ _ ≫ i ≫ baseAt g t :=
    hAq.trans (by rw [← H.baseA, baseAt_whiskerRight])
  replace hCq : (KC ◁ lC ≫ sectionFamily q gC t) ≫ q = fst _ _ ≫ j ≫ baseAt g t :=
    hCq.trans (by rw [← H.baseC, baseAt_whiskerRight])
  have hag : a ▷ L ≫ KA ◁ lA ≫ sectionFamily q gA t = b ▷ L ≫ KC ◁ lC ≫ sectionFamily q gC t := by
    rw [← whiskerLeft_restrict_sectionFamily H.familyA' lA,
      ← whiskerLeft_restrict_sectionFamily H.familyC' lC, h]
  obtain ⟨G, hGA, hGC, hGe⟩ := H.exists_whiskerRight_desc (KA ◁ lA ≫ sectionFamily q gA t)
    (KC ◁ lC ≫ sectionFamily q gC t) hag hAe hCe
  have hGq : G ≫ q = fst _ _ ≫ baseAt g t := by
    refine H.whiskerRight_hom_ext ?_ ?_
    · rw [← Category.assoc, hGA, hAq, whiskerRight_fst_assoc]
    · rw [← Category.assoc, hGC, hCq, whiskerRight_fst_assoc]
  obtain ⟨l, hl⟩ := exists_hom_sectionsAt G hGq hGe
  refine ⟨l, sectionsAt_hom_ext ?_, sectionsAt_hom_ext ?_⟩
  · rw [whiskerLeft_restrict_sectionFamily H.familyA, hl, hGA]
  · rw [whiskerLeft_restrict_sectionFamily H.familyC, hl, hGC]

variable (hq : IsCoCartesianFibration q)

include hq

/-- **Morphisms lift**: compatible morphisms between the restrictions of two sections come from
a morphism of the sections. -/
theorem exists_map_eq [Mono i] [Mono j] [Mono b]
    {x y : (hoFunctor.obj (sectionsAt q g t : SSet.{u}) : Cat.{u, u})}
    (mA : (hoFunctor.map RA).toFunctor.obj x ⟶ (hoFunctor.map RA).toFunctor.obj y)
    (mC : (hoFunctor.map RC).toFunctor.obj x ⟶ (hoFunctor.map RC).toFunctor.obj y)
    (hw : (hoFunctor.map RA).toFunctor ⋙ (hoFunctor.map FA).toFunctor =
      (hoFunctor.map RC).toFunctor ⋙ (hoFunctor.map FC).toFunctor)
    (h : (hoFunctor.map FA).toFunctor.map mA ≫ eqToHom (Functor.congr_obj hw y) =
      eqToHom (Functor.congr_obj hw x) ≫ (hoFunctor.map FC).toFunctor.map mC) :
    ∃ m : x ⟶ y, (hoFunctor.map RA).toFunctor.map m = mA ∧
      (hoFunctor.map RC).toFunctor.map m = mC := by
  have := quasicategory_sectionsAt (g := g) (t := t) hq.1
  have := quasicategory_sectionsAt (g := gA) (t := t) hq.1
  have := quasicategory_sectionsAt (g := gC) (t := t) hq.1
  have := quasicategory_sectionsAt (g := gP) (t := t) hq.1
  have := hq.1
  have : InnerFibration FC := innerFibration_restrict H.baseP H.familyC'
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective x
  obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective y
  obtain ⟨eA, hA⟩ := TwoCells.exists_homMk_eq mA
  have ho : ∀ v : (sectionsAt q g t : SSet.{u}) _⦋0⦌,
      FA.app _ (RA.app _ v) = FC.app _ (RC.app _ v) := fun v =>
    ConcreteCategory.congr_hom (NatTrans.congr_app H.w _) v
  obtain ⟨eC, hC, hCe⟩ := exists_homMk_eq_and_map_eq FC mC ((eA.map FA).ofEq (ho x) (ho y)) (by
    rw [← hA] at h
    refine ((cancel_epi (eqToHom (Functor.congr_obj hw _))).1 (h.symm.trans ?_))
    exact homMk_ofEq (eA.map FA) (ho x) (ho y) _ _)
  obtain ⟨l, hlA, hlC⟩ := H.exists_hom (SSet.yonedaEquiv.symm eA.edge)
    (SSet.yonedaEquiv.symm eC.edge) (by
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hCe]
      rfl)
  have key : ∀ (i : Fin 2) (v : (sectionsAt q g t : SSet.{u}) _⦋0⦌),
      (sectionsAt q gA t : SSet.{u}).δ i eA.edge = RA.app _ v →
      (sectionsAt q gC t : SSet.{u}).δ i eC.edge = RC.app _ v →
      (sectionsAt q g t : SSet.{u}).δ i (SSet.yonedaEquiv l) = v := fun i v hvA hvC => by
    refine SSet.yonedaEquiv.symm.injective (H.hom_ext ?_ ?_)
    · rw [← yonedaEquiv_symm_δ, Equiv.symm_apply_apply, Category.assoc, hlA, yonedaEquiv_symm_δ,
        hvA, SSet.yonedaEquiv_symm_comp]
    · rw [← yonedaEquiv_symm_δ, Equiv.symm_apply_apply, Category.assoc, hlC, yonedaEquiv_symm_δ,
        hvC, SSet.yonedaEquiv_symm_comp]
  let e : Edge x y := Edge.mk (SSet.yonedaEquiv l) (key 1 x eA.src_eq eC.src_eq)
    (key 0 y eA.tgt_eq eC.tgt_eq)
  refine ⟨Truncated.HomotopyCategory.homMk e.toTruncated, hA ▸ ?_, hC ▸ ?_⟩
  · exact congrArg (fun d : Edge _ _ => Truncated.HomotopyCategory.homMk d.toTruncated)
      (Edge.ext (e := e.map RA) (e' := eA)
        (((SSet.yonedaEquiv_comp l RA).symm.trans (congrArg _ hlA)).trans
        (Equiv.apply_symm_apply _ _)))
  · exact congrArg (fun d : Edge _ _ => Truncated.HomotopyCategory.homMk d.toTruncated)
      (Edge.ext (e := e.map RC) (e' := eC)
        (((SSet.yonedaEquiv_comp l RC).symm.trans (congrArg _ hlC)).trans
        (Equiv.apply_symm_apply _ _)))

variable [Quasicategory S] [Quasicategory T]

/-- **Restrictions detect isomorphisms**: a morphism invertible on both parts is invertible. -/
theorem isIso_of_isIso {x y : (hoFunctor.obj (sectionsAt q g t : SSet.{u}) : Cat.{u, u})}
    (m : x ⟶ y) [IsIso ((hoFunctor.map RA).toFunctor.map m)]
    [IsIso ((hoFunctor.map RC).toFunctor.map m)] : IsIso m := by
  have := quasicategory_sectionsAt (g := g) (t := t) hq.1
  have := quasicategory_sectionsAt (g := gA) (t := t) hq.1
  have := quasicategory_sectionsAt (g := gC) (t := t) hq.1
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective x
  obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective y
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m
  obtain ⟨JA⟩ := (isInvertibleEdge_iff_isIso_homMk (e.map RA)).2
    (inferInstanceAs (IsIso ((hoFunctor.map RA).toFunctor.map
      (Truncated.HomotopyCategory.homMk e.toTruncated))))
  obtain ⟨JC⟩ := (isInvertibleEdge_iff_isIso_homMk (e.map RC)).2
    (inferInstanceAs (IsIso ((hoFunctor.map RC).toFunctor.map
      (Truncated.HomotopyCategory.homMk e.toTruncated))))
  have hA := isCoCartesianEdge_component_sectionsAt hq.1 (e.map RA) ⟨JA.ofEq rfl⟩
  have hC := isCoCartesianEdge_component_sectionsAt hq.1 (e.map RC) ⟨JC.ofEq rfl⟩
  have eA := whiskerLeft_restrict_sectionFamily H.familyA (SSet.yonedaEquiv.symm e.edge)
  have eC := whiskerLeft_restrict_sectionFamily H.familyC (SSet.yonedaEquiv.symm e.edge)
  rw [SSet.yonedaEquiv_symm_comp] at eA eC
  obtain ⟨J⟩ := nonempty_invStruct_sectionsAt hq.1 e.edge fun k => by
    obtain ⟨k', rfl⟩ | ⟨k', rfl⟩ := H.cover _ k
    · exact (congrArg (IsCoCartesianEdge q) (app_σ_of_eq_whiskerRight_comp eA k')).mp (hA k')
    · exact (congrArg (IsCoCartesianEdge q) (app_σ_of_eq_whiskerRight_comp eC k')).mp (hC k')
  exact (isInvertibleEdge_iff_isIso_homMk e).1 ⟨J.ofEq rfl⟩

/-- **Sections glue**: sections on the parts with an isomorphism on the intersection come from a
section, compatibly with that isomorphism. -/
theorem exists_obj [Mono i] [Mono j] [Mono b]
    {xA : (hoFunctor.obj (sectionsAt q gA t : SSet.{u}) : Cat.{u, u})}
    {xC : (hoFunctor.obj (sectionsAt q gC t : SSet.{u}) : Cat.{u, u})}
    (φ : (hoFunctor.map FA).toFunctor.obj xA ≅ (hoFunctor.map FC).toFunctor.obj xC)
    (hw : (hoFunctor.map RA).toFunctor ⋙ (hoFunctor.map FA).toFunctor =
      (hoFunctor.map RC).toFunctor ⋙ (hoFunctor.map FC).toFunctor) :
    ∃ (x : (hoFunctor.obj (sectionsAt q g t : SSet.{u}) : Cat.{u, u}))
      (α : (hoFunctor.map RA).toFunctor.obj x ≅ xA) (β : (hoFunctor.map RC).toFunctor.obj x ≅ xC),
      (hoFunctor.map FA).toFunctor.map α.hom ≫ φ.hom =
        eqToHom (Functor.congr_obj hw x) ≫ (hoFunctor.map FC).toFunctor.map β.hom := by
  have := quasicategory_sectionsAt (g := gC) (t := t) hq.1
  have := quasicategory_sectionsAt (g := gP) (t := t) hq.1
  obtain ⟨(xA : (sectionsAt q gA t : SSet.{u}) _⦋0⦌), rfl⟩ :=
    Truncated.HomotopyCategory.mk_surjective xA
  obtain ⟨(xC : (sectionsAt q gC t : SSet.{u}) _⦋0⦌), rfl⟩ :=
    Truncated.HomotopyCategory.mk_surjective xC
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq φ.inv
  have hfi : IsIso (Truncated.HomotopyCategory.homMk f.toTruncated) := by
    rw [hf]
    exact φ.isIso_inv
  obtain ⟨I⟩ := (isInvertibleEdge_iff_isIso_homMk f).2 hfi
  obtain ⟨-, -, -, hlift⟩ := isIsofibration_restrict hq H.baseP H.familyC'
  obtain ⟨c, e, ⟨J⟩, he⟩ := hlift xC _ f ⟨I.ofEq rfl⟩
  have hc : FC.app _ c = FA.app _ xA :=
    ((e.map FC).tgt_eq.symm.trans (congrArg _ he)).trans f.tgt_eq
  obtain ⟨l, hlA, hlC⟩ := H.exists_hom (SSet.yonedaEquiv.symm xA) (SSet.yonedaEquiv.symm c) (by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hc])
  have hxA : RA.app _ (SSet.yonedaEquiv l) = xA := by
    rw [← SSet.yonedaEquiv_comp, hlA, Equiv.apply_symm_apply]
  have hxC : RC.app _ (SSet.yonedaEquiv l) = c := by
    rw [← SSet.yonedaEquiv_comp, hlC, Equiv.apply_symm_apply]
  have : IsIso (Truncated.HomotopyCategory.homMk e.toTruncated) :=
    (isInvertibleEdge_iff_isIso_homMk e).1 ⟨J.ofEq rfl⟩
  let C₀ : Cat.{u, u} := hoFunctor.obj (sectionsAt q gC t : SSet.{u})
  let C₁ : Cat.{u, u} := hoFunctor.obj (sectionsAt q gP t : SSet.{u})
  let ε : (Truncated.HomotopyCategory.mk xC : C₀) ≅ Truncated.HomotopyCategory.mk c :=
    @asIso _ _ _ _ (Truncated.HomotopyCategory.homMk e.toTruncated) this
  refine ⟨Truncated.HomotopyCategory.mk (SSet.yonedaEquiv l),
    eqToIso (congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj _)) hxA),
    eqToIso (congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj _)) hxC) ≪≫ ε.symm,
    ?_⟩
  have key := homMk_ofEq (e.map FC) rfl hc rfl
    (congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj _)) hc)
  rw [eqToHom_refl, Category.id_comp, show (e.map FC).ofEq rfl hc = f from Edge.ext he] at key
  let η : ((hoFunctor.map FC).toFunctor.obj (Truncated.HomotopyCategory.mk c) : C₁) ≅
      (hoFunctor.map FA).toFunctor.obj (Truncated.HomotopyCategory.mk xA) :=
    eqToIso (congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj _)) hc)
  have hφ : φ.symm = (hoFunctor.map FC).toFunctor.mapIso ε ≪≫ η := Iso.ext (key.trans hf).symm
  rw [show φ = ((hoFunctor.map FC).toFunctor.mapIso ε ≪≫ η).symm by rw [← hφ, Iso.symm_symm_eq]]
  exact glue_compatible (hoFunctor.map FA).toFunctor (hoFunctor.map FC).toFunctor
    (congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj _)) hxA)
    (congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj _)) hxC) ε _ _

end IsSectionsCover

end MarkedPair

end InfinityCat
