import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction
import Canon.Lemmas.LanglandsSpectral.SL.CompositesBaseChange
import Canon.Lemmas.LanglandsSpectral.SL.LiftsAlongSquare
import Canon.Lemmas.LanglandsSpectral.SL.LiftsCompatibility
import Canon.Lemmas.LanglandsSpectral.SL.StructureArrowsClasses

/-!
# The element of a map between representing families

Let `a` be the pushforward of the unit along `q : P ⟶ K` and let `b` classify lifts to
`r : Z ⟶ K'`, where `f : K' ⟶ K` is a left fibration.  A map `c` from the base change of `q` to
`Z` is a morphism `u : b ⟶ f^* a`.  Composing `u` with the pullback of a morphism from `a` to a
pushforward of units along `z` is then bijective as soon as `c` is bijective on the lifts of
`z`: for algebras, Hom from algebras of affine morphisms are lifts.

## Main results

* `LanglandsSpectral.whiskerLeft_restriction_family`: restriction of sections on families.
* `LanglandsSpectral.exists_element_bijective`: the morphism and the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.sectionsAt
open InfinityCat.MarkedPair (sectionsOver restriction)
open LanglandsSpectral.StructureArrows (HasCartesianComposites HasInitialComposites structureUnder)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsSpectral

variable {E D K K' P P' Z : SSet.{u}} {p : E ⟶ D} {v : K ⟶ D}

/-- The only vertex of the trivial parameters. -/
abbrev trivialParameter : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- The section that a vertex of the sections over a map is. -/
abbrev universalSectionValue (a : (sectionsOver p v) _⦋0⦌) : K ⟶ E :=
  value p (fst K Δ[0] ≫ v) trivialParameter a

/-- The map to the base of the sections over a map. -/
theorem base_fst (v : K ⟶ D) : base (fst K (Δ[0] : SSet.{u}) ≫ v) trivialParameter = v :=
  MarkedPair.baseAt_fst v

/-- A section over a map lies over it. -/
theorem universalSectionValue_comp (a : (sectionsOver p v) _⦋0⦌) :
    universalSectionValue a ≫ p = v :=
  (value_comp a).trans (base_fst v)

/-- Restriction of sections on families. -/
theorem whiskerLeft_restriction_family {v' : K' ⟶ D} (j : K' ⟶ K) (hj : j ≫ v = v') :
    K' ◁ restriction p j hj ≫ family p (fst K' Δ[0] ≫ v') trivialParameter =
      j ▷ _ ≫ family p (fst K Δ[0] ≫ v) trivialParameter := by
  have h : ∀ {L : SSet.{u}} (w : L ⟶ D), family p (fst L Δ[0] ≫ w) trivialParameter =
      MarkedPair.sectionFamily p (fst L (Δ[0] : SSet.{u}) ≫ w) trivialParameter := fun w => by
    rw [family, InfinityCat.sectionFamily, MarkedPair.sectionFamily,
      ← MonoidalClosed.uncurry_natural_left]
  rw [h, h]
  exact MarkedPair.restriction_family j hj

/-- A coCartesian family over a map is a section over it. -/
theorem exists_universalSectionValue_eq (C : K ⟶ E) (hC : C ≫ p = v)
    (hCc : ∀ e, IsCoCartesianEdge p (C.app _ e)) :
    ∃ a : (sectionsOver p v) _⦋0⦌, universalSectionValue a = C := by
  obtain ⟨h, hh⟩ := sectionsAt.exists_lift (q := p) (G := fst K Δ[0] ≫ v) (t := trivialParameter)
    (fst K (Δ[0] : SSet.{u}) ≫ C) (by rw [Category.assoc, hC, base_fst])
    (fun y e => by rw [lift_fst_assoc, Category.id_comp]; exact hCc e)
  refine ⟨SSet.yonedaEquiv h, ?_⟩
  have e : (SSet.const (SSet.yonedaEquiv h) : K ⟶ _) = SSet.const trivialParameter ≫ h := by
    rw [const_comp]
    obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective h
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_symm_zero]
    rfl
  rw [universalSectionValue, value, e, ← lift_whiskerLeft_assoc, hh, lift_fst_assoc,
    Category.id_comp]

variable {s : D ⟶ E} (hp : IsCoCartesianFibration p) [Quasicategory D] [Quasicategory K]
  [Quasicategory K'] (hs : s ≫ p = 𝟙 D) (hsc : ∀ e, IsCoCartesianEdge p (s.app _ e))
  (hv : SSet.leftFibrations v) {f : K' ⟶ K} (hf : SSet.leftFibrations f) {v' : K' ⟶ D}
  (hfv : f ≫ v = v') {q : P ⟶ K} (hq : SSet.leftFibrations q) {q' : P' ⟶ K'} {gP : P' ⟶ P}
  (sqP : IsPullback gP q' q f) {r : Z ⟶ K'} (hr : SSet.leftFibrations r) (c : P' ⟶ Z)
  (hc : c ≫ r = q')
include hp hs hsc hv hf hfv hq sqP hr hc

/-- **The element of a map between representing families**, with the criterion for composition
with it to be bijective. -/
theorem exists_element_bijective (a : (sectionsOver p v) _⦋0⦌) (b : (sectionsOver p v') _⦋0⦌)
    (mA : P ⟶ sectionArrows p (universalSectionValue a) (v ≫ s))
    (hmA : mA ≫ sectionArrows.proj p (universalSectionValue a) (v ≫ s) = q)
    (hyA : ∀ y, ∃ u : (Δ[0] : SSet.{u}) ⟶ underObjects q y,
      IsStronglyInitial (SSet.yonedaEquiv u) ∧
        HasCartesianComposites (u ≫ structureUnder mA hmA y))
    (hyA' : ∀ y, ∃ u : (Δ[0] : SSet.{u}) ⟶ underObjects q y,
      IsStronglyInitial (SSet.yonedaEquiv u) ∧
        HasInitialComposites (u ≫ structureUnder mA hmA y))
    (mB : Z ⟶ sectionArrows p (universalSectionValue b) (v' ≫ s))
    (hmB : mB ≫ sectionArrows.proj p (universalSectionValue b) (v' ≫ s) = r)
    (hyB : ∀ y, ∃ u : (Δ[0] : SSet.{u}) ⟶ underObjects r y,
      IsStronglyInitial (SSet.yonedaEquiv u) ∧
        HasInitialComposites (u ≫ structureUnder mB hmB y)) :
    ∃ u : Edge b ((restriction p f hfv).app _ a),
      ∀ (C : (sectionsOver p v) _⦋0⦌) {A : SSet.{u}} (z : A ⟶ K)
        (mC : A ⟶ sectionArrows p (universalSectionValue C) (v ≫ s))
        (hmC : mC ≫ sectionArrows.proj p (universalSectionValue C) (v ≫ s) = z),
        (∀ y, ∃ x : (Δ[0] : SSet.{u}) ⟶ underObjects z y,
          IsStronglyInitial (SSet.yonedaEquiv x) ∧
            HasCartesianComposites (x ≫ structureUnder mC hmC y)) →
        Function.Bijective (SSet.mapπ₀ (liftsAlong sqP c hc
          (z' := pullback.snd z f) (g := pullback.fst z f) pullback.condition.symm)) →
        Function.Bijective fun φ : HomotopyCategory.mk
            (V := (truncation 2).obj (sectionsOver p v)) a ⟶ HomotopyCategory.mk C =>
          HomotopyCategory.homMk u.toTruncated ≫
            (mapHomotopyCategory ((truncation 2).map (restriction p f hfv))).map φ := by
  subst hfv
  have := hp.1
  have hqc : ∀ {L : SSet.{u}} (w : L ⟶ D), Quasicategory (sectionsOver p w) :=
    MarkedPair.quasicategory_sectionsOver hp.1
  have := hqc v
  have := hqc (f ≫ v)
  have hvf : SSet.leftFibrations (f ≫ v) :=
    MorphismProperty.comp_mem (W := SSet.leftHornInclusions.rlp) _ _ hf hv
  have hunit : ∀ {L : SSet.{u}} (w : L ⟶ D) (e : L _⦋1⦌),
      IsCoCartesianEdge p ((w ≫ s).app _ e) := fun w e => by
    rw [NatTrans.comp_app_apply]
    exact hsc _
  have hbs : ∀ {L : SSet.{u}} (w : L ⟶ D), (w ≫ s) ≫ p = w := fun w => by
    rw [Category.assoc, hs, Category.comp_id]
  have hst : ∀ {L : SSet.{u}} {M : K' ⟶ E} (m : L ⟶ sectionArrows p M ((f ≫ v) ≫ s))
      (hM : M ≫ p = f ≫ v),
      ((β_ L Δ[1]).hom ≫ sectionArrows.arrow m) ≫ p =
        fst _ _ ≫ (m ≫ sectionArrows.proj p _ _) ≫ f ≫ v := fun m hM => by
    rw [Category.assoc, sectionArrows.arrow_comp_proj, hM, braiding_hom_snd_assoc]
    exact congrArg (fst _ _ ≫ ·) (Category.assoc _ _ _).symm
  -- the transport of a structure map along `f`
  have hbase : ∀ (C : (sectionsOver p v) _⦋0⦌) {A A' : SSet.{u}} {z : A ⟶ K} {z' : A' ⟶ K'}
      {g : A' ⟶ A} (sq : IsPullback g z' z f)
      (mC : A ⟶ sectionArrows p (universalSectionValue C) (v ≫ s))
      (hmC : mC ≫ sectionArrows.proj p (universalSectionValue C) (v ≫ s) = z),
      ∃ (mC' : A' ⟶ sectionArrows p (f ≫ universalSectionValue C) ((f ≫ v) ≫ s))
        (_ : mC' ≫ sectionArrows.proj p (f ≫ universalSectionValue C) ((f ≫ v) ≫ s) = z'),
        sectionArrows.arrow mC' = sectionArrows.arrow (g ≫ mC) := by
    intro C A A' z z' g sq mC hmC
    have hgz : (g ≫ mC) ≫ sectionArrows.proj p (universalSectionValue C) (v ≫ s) = z' ≫ f := by
      rw [Category.assoc, hmC, sq.w]
    obtain ⟨mC', h₁, h₂⟩ := sectionArrows.exists_lift (q := p) (a := f ≫ universalSectionValue C)
      (b := (f ≫ v) ≫ s) z' (sectionArrows.arrow (g ≫ mC))
      (by
        rw [sectionArrows.endIncl_zero_arrow]
        exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ universalSectionValue C) hgz)).trans
          (Category.assoc _ _ _))
      (by
        rw [sectionArrows.endIncl_one_arrow]
        exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ v ≫ s) hgz)).trans
          (by simp only [Category.assoc]))
      (by
        rw [sectionArrows.arrow_comp_proj]
        refine congrArg (snd _ _ ≫ ·) ?_
        exact ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ universalSectionValue C ≫ p) hgz)).trans (by simp only [Category.assoc]))
    exact ⟨mC', h₁, h₂⟩
  have hres : ∀ C : (sectionsOver p v) _⦋0⦌,
      universalSectionValue ((restriction p f (rfl : f ≫ v = f ≫ v)).app _ C) = f ≫
        universalSectionValue C :=
    fun C => value_app (whiskerLeft_restriction_family f rfl) C
  have hbij : ∀ (C : (sectionsOver p v) _⦋0⦌) {A A' : SSet.{u}} {z : A ⟶ K} {z' : A' ⟶ K'}
      {g : A' ⟶ A} (sq : IsPullback g z' z f)
      (mC : A ⟶ sectionArrows p (universalSectionValue C) (v ≫ s))
      (hmC : mC ≫ sectionArrows.proj p (universalSectionValue C) (v ≫ s) = z)
      (_ : ∀ y, ∃ x : (Δ[0] : SSet.{u}) ⟶ underObjects z y,
          IsStronglyInitial (SSet.yonedaEquiv x) ∧
            HasCartesianComposites (x ≫ structureUnder mC hmC y))
      (b' : (sectionsOver p (f ≫ v)) _⦋0⦌)
      {N : (sectionsOver p (z' ≫ f ≫ v)) _⦋0⦌} (_ : universalSectionValue N = (z' ≫ f ≫ v) ≫ s)
      (ε : Edge ((restriction p z' rfl).app _ ((restriction p f rfl).app _ C)) N)
      (_ : cylinder ε = (β_ A' Δ[1]).hom ≫ sectionArrows.arrow (g ≫ mC)),
      Function.Bijective fun φ : HomotopyCategory.mk
          (V := (truncation 2).obj (sectionsOver p (f ≫ v))) b' ⟶
            HomotopyCategory.mk ((restriction p f rfl).app _ C) =>
        (mapHomotopyCategory ((truncation 2).map (restriction p z' rfl))).map φ ≫
          HomotopyCategory.homMk ε.toTruncated := by
    intro C A A' z z' g sq mC hmC hyC b' N hN ε hε
    have := hqc (z' ≫ f ≫ v)
    obtain ⟨mC', hmC', harr⟩ := hbase C sq mC hmC
    have key : ∀ (M : K' ⟶ E) (m : A' ⟶ sectionArrows p M ((f ≫ v) ≫ s))
        (hm : m ≫ sectionArrows.proj p M ((f ≫ v) ≫ s) = z'),
        (universalSectionValue ((restriction p f (rfl : f ≫ v = f ≫ v)).app _ C) = M) →
        cylinder ε = (β_ A' Δ[1]).hom ≫ sectionArrows.arrow m →
        (∀ y, ∃ x : (Δ[0] : SSet.{u}) ⟶ underObjects z' y,
          IsStronglyInitial (SSet.yonedaEquiv x) ∧
            HasCartesianComposites (x ≫ structureUnder m hm y)) →
        Function.Bijective fun φ : HomotopyCategory.mk
            (V := (truncation 2).obj (sectionsOver p (f ≫ v))) b' ⟶
              HomotopyCategory.mk ((restriction p f rfl).app _ C) =>
          (mapHomotopyCategory ((truncation 2).map (restriction p z' rfl))).map φ ≫
            HomotopyCategory.homMk ε.toTruncated := by
      intro M m hm hM hm' hy
      subst hM
      exact StructureArrows.bijective_map_comp hp hs (whiskerLeft_restriction_family z' rfl) b' _ ε
        (((congrArg (fun w => z' ≫ w ≫ s) (base_fst (f ≫ v))).trans
          (by simp only [Category.assoc])).trans hN.symm) m hm hm' hy
    refine key _ mC' hmC' (hres C) (by rw [hε, harr]) fun y => ?_
    exact StructureArrows.exists_hasCartesianComposites_baseChange hf sq harr y (hyC _)
  have hlifts : ∀ {L A : SSet.{u}} {w : L ⟶ D} {i : A ⟶ L} (_ : SSet.leftFibrations w)
      (x : (sectionsOver p w) _⦋0⦌) {M : SSet.{u}} {j : M ⟶ L} (_ : SSet.leftFibrations j)
      (m : M ⟶ sectionArrows p (universalSectionValue x) (w ≫ s))
      (hm : m ≫ sectionArrows.proj p (universalSectionValue x) (w ≫ s) = j)
      (_ : ∀ y, ∃ u : (Δ[0] : SSet.{u}) ⟶ underObjects j y,
        IsStronglyInitial (SSet.yonedaEquiv u) ∧
          HasInitialComposites (u ≫ structureUnder m hm y))
      {N : (sectionsOver p (i ≫ w)) _⦋0⦌} (_ : universalSectionValue N = (i ≫ w) ≫ s),
      ∃ Ψ : π₀ (mapOver i j) → (HomotopyCategory.mk
          (V := (truncation 2).obj (sectionsOver p (i ≫ w))) ((restriction p i rfl).app _ x) ⟶
            HomotopyCategory.mk N),
        Function.Bijective Ψ ∧ ∀ l, ∃ d : Edge ((restriction p i rfl).app _ x) N,
          cylinder d = mapOverVertex l ▷ Δ[1] ≫ (β_ M Δ[1]).hom ≫ sectionArrows.arrow m ∧
            Ψ (π₀.mk l) = HomotopyCategory.homMk d.toTruncated := by
    intro L A w i hw x M j hj m hm hy N hN
    have := hqc (i ≫ w)
    obtain ⟨Ψ, hΨ, hΨ'⟩ := StructureArrows.exists_bijective_lifts (p := p) (s := s)
      (G' := fst A Δ[0] ≫ i ≫ w) (t := trivialParameter) (j := i) m hm
      (StructureArrows.isWeakEquivalence_postcomp_of_underObjects hs
        (universalSectionValue_comp x) hw
        (isCoCartesianEdge_value x) hj m hm i fun t => hy _)
      (x := (restriction p i rfl).app _ x) (y := N)
      (value_app (whiskerLeft_restriction_family i rfl) x).symm
      (by simp only [← Category.assoc] at hN ⊢; exact hN.symm)
    refine ⟨Ψ, hΨ, fun l => ?_⟩
    obtain ⟨d, hd, hd'⟩ := hΨ' l
    refine ⟨d, ?_, hd'⟩
    rw [hd, sectionArrows.arrow_comp, BraidedCategory.braiding_naturality_left_assoc]
  -- the element
  obtain ⟨N₀, hN₀⟩ := exists_universalSectionValue_eq (p := p) ((q' ≫ f ≫ v) ≫ s) (hbs _) (hunit _)
  obtain ⟨εA', hεA'⟩ := exists_edge_of_cylinder (p := p) (G := fst P' Δ[0] ≫ q' ≫ f ≫ v)
    (t := trivialParameter) (a := (restriction p q' rfl).app _ ((restriction p f rfl).app _ a))
    (b := N₀) ((β_ P' Δ[1]).hom ≫ sectionArrows.arrow (gP ≫ mA))
    (by
      rw [Category.assoc, sectionArrows.arrow_comp_proj, braiding_hom_snd_assoc,
        universalSectionValue_comp,
        Category.assoc gP, reassoc_of% hmA, reassoc_of% sqP.w, base_fst])
    (by
      rw [← Category.assoc, show ι₀ ≫ (β_ P' Δ[1]).hom = endIncl 0 P' from rfl,
        sectionArrows.endIncl_zero_arrow, Category.assoc gP, reassoc_of% hmA, reassoc_of% sqP.w,
        value_app (whiskerLeft_restriction_family q' rfl),
        value_app (whiskerLeft_restriction_family f rfl)])
    (by
      rw [← Category.assoc, show ι₁ ≫ (β_ P' Δ[1]).hom = endIncl 1 P' from rfl,
        sectionArrows.endIncl_one_arrow, Category.assoc gP, reassoc_of% hmA, reassoc_of% sqP.w]
      simp only [← Category.assoc] at hN₀ ⊢
      exact hN₀.symm)
  obtain ⟨d₀, hd₀⟩ := exists_edge_of_cylinder (p := p) (G := fst P' Δ[0] ≫ q' ≫ f ≫ v)
    (t := trivialParameter) (a := (restriction p q' rfl).app _ b)
    (b := N₀) (c ▷ Δ[1] ≫ (β_ Z Δ[1]).hom ≫ sectionArrows.arrow mB)
    (by
      rw [Category.assoc, hst mB (universalSectionValue_comp b), hmB, whiskerRight_fst_assoc,
        reassoc_of% hc, base_fst])
    (by
      rw [ι₀_comp_assoc, ← Category.assoc ι₀, show ι₀ ≫ (β_ Z Δ[1]).hom = endIncl 0 Z from rfl,
        sectionArrows.endIncl_zero_arrow, reassoc_of% hmB, reassoc_of% hc,
        value_app (whiskerLeft_restriction_family q' rfl)])
    (by
      rw [ι₁_comp_assoc, ← Category.assoc ι₁, show ι₁ ≫ (β_ Z Δ[1]).hom = endIncl 1 Z from rfl,
        sectionArrows.endIncl_one_arrow, reassoc_of% hmB, reassoc_of% hc]
      simp only [← Category.assoc] at hN₀ ⊢
      exact hN₀.symm)
  obtain ⟨φ, hφ⟩ := (hbij a sqP mA hmA hyA b hN₀ εA' hεA').2
    (HomotopyCategory.homMk d₀.toTruncated)
  obtain ⟨u, rfl⟩ := TwoCells.exists_homMk_eq φ
  have := hqc (q' ≫ f ≫ v)
  obtain ⟨Q, hQ, hQ₂, hQ₀, hQ₁⟩ := exists_prism_of_comp_eq _ _ _
    ((congrArg (· ≫ _) (SSet.Truncated.mapHomotopyCategory_homMk _ _).symm).trans hφ)
  refine ⟨u, fun C A z mC hmC hyC hσ => ?_⟩
  -- the criterion
  let g := pullback.fst z f
  let z' := pullback.snd z f
  have sq : IsPullback g z' z f := IsPullback.of_hasPullback z f
  obtain ⟨N, hN⟩ := exists_universalSectionValue_eq (p := p) ((z ≫ v) ≫ s) (hbs _) (hunit _)
  obtain ⟨N', hN'⟩ := exists_universalSectionValue_eq (p := p) ((z' ≫ f ≫ v) ≫ s) (hbs _) (hunit _)
  obtain ⟨εC, hεC⟩ := exists_edge_of_cylinder (p := p) (G := fst A Δ[0] ≫ z ≫ v)
    (t := trivialParameter) (a := (restriction p z rfl).app _ C)
    (b := N) ((β_ A Δ[1]).hom ≫ sectionArrows.arrow mC)
    (by
      rw [Category.assoc, sectionArrows.arrow_comp_proj, braiding_hom_snd_assoc,
        universalSectionValue_comp,
        reassoc_of% hmC, base_fst])
    (by
      rw [← Category.assoc, show ι₀ ≫ (β_ A Δ[1]).hom = endIncl 0 A from rfl,
        sectionArrows.endIncl_zero_arrow, reassoc_of% hmC,
        value_app (whiskerLeft_restriction_family z rfl)])
    (by
      rw [← Category.assoc, show ι₁ ≫ (β_ A Δ[1]).hom = endIncl 1 A from rfl,
        sectionArrows.endIncl_one_arrow, reassoc_of% hmC]
      simp only [← Category.assoc] at hN ⊢
      exact hN.symm)
  obtain ⟨εC', hεC'⟩ := exists_edge_of_cylinder (p := p) (G := fst (pullback z f) Δ[0] ≫ z' ≫ f ≫ v)
    (t := trivialParameter) (a := (restriction p z' rfl).app _ ((restriction p f rfl).app _ C))
    (b := N') (g ▷ Δ[1] ≫ cylinder εC)
    (by rw [Category.assoc, cylinder_comp, whiskerRight_fst_assoc, base_fst, base_fst,
      reassoc_of% sq.w])
    (by
      rw [ι₀_comp_assoc, ι₀_cylinder, value_app (whiskerLeft_restriction_family z rfl),
        value_app (whiskerLeft_restriction_family z' rfl),
        value_app (whiskerLeft_restriction_family f rfl), reassoc_of% sq.w])
    (by
      rw [ι₁_comp_assoc, ι₁_cylinder]
      change g ≫ universalSectionValue N = universalSectionValue N'
      rw [hN, hN']
      simp only [Category.assoc, reassoc_of% sq.w])
  have := hqc (z ≫ v)
  have := hqc (z' ≫ f ≫ v)
  have hA : Function.Bijective fun φ : HomotopyCategory.mk
      (V := (truncation 2).obj (sectionsOver p v)) a ⟶ HomotopyCategory.mk C =>
      (mapHomotopyCategory ((truncation 2).map (restriction p z rfl))).map φ ≫
        HomotopyCategory.homMk εC.toTruncated := by
    exact StructureArrows.bijective_map_comp hp hs (whiskerLeft_restriction_family z rfl) a C εC
      (((congrArg (fun w => z ≫ w ≫ s) (base_fst v)).trans
        (by simp only [Category.assoc])).trans hN.symm) mC hmC hεC hyC
  obtain ⟨ΨA, hΨA, hΨA'⟩ := hlifts hv a hq mA hmA hyA' hN
  obtain ⟨ΨB, hΨB, hΨB'⟩ := hlifts hvf b hr mB hmB hyB hN'
  refine bijective_comp_map_of_lifts (q := q) (r := r) (q' := q') (gP := gP) (c' := c) sq.w.symm
    (whiskerLeft_restriction_family z rfl) (whiskerLeft_restriction_family z' rfl)
    (whiskerLeft_restriction_family f rfl) εC εC' hεC' hA
    (hbij C sq mC hmC hyC b hN' εC' (by
      rw [hεC', hεC, sectionArrows.arrow_comp, BraidedCategory.braiding_naturality_left_assoc]))
    _ _ hΨA hΨA' hΨB hΨB' _ hσ (exists_mapOverVertex_liftsAlong sqP c hc _) u Q
    (by rw [hQ, base_fst, base_fst]) (hQ₂.trans
      (cylinder_map (whiskerLeft_restriction_family q' rfl) u))
    (hQ₀.trans (hεA'.trans (by
      rw [sectionArrows.arrow_comp, BraidedCategory.braiding_naturality_left_assoc])))
    (hQ₁.trans hd₀)

end LanglandsSpectral

end
