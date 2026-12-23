import Canon.Lemmas.FurtherTheory.SheafColimits.Sheaves
import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.LanglandsTheory.RightAdjointUnique
import Canon.Lemmas.LanglandsStatement.TwistedCohomologyShift
import Canon.Lemmas.LanglandsStatement.TwistedCohomologyValues
import Canon.Lemmas.LanglandsStatement.Whittaker.Untwist

/-!
# Cohomology twisted by an invertible sheaf is corepresented

The functor `F ↦ Γ(Z, Q F ⊗ x)[n]` is unique up to natural equivalence.  If `x` has the inverse `x'`
it is a right adjoint: that of `V ↦ P (π^* V ⊗ x'[-n])`, for `π` the map from `Z` to the point and
`P` a left adjoint of `Q`.  In general its classes of degree zero are the maps from `x'[-n]` to
`Q F`, so that a value of `P` at `x'[-n]` alone corepresents it.

## Main results

* `LanglandsStatement.TwistedValues.isTwistedCohomology_iff_areNaturallyEquivalent`: uniqueness.
* `LanglandsStatement.TwistedValues.isShift_app_of_isTwistedCohomology`: the number is a shift.
* `LanglandsStatement.TwistedValues.isTwistedCohomology_iff_isLeftAdjoint`: the right adjoint.
* `LanglandsStatement.TwistedValues.nonempty_iso_coyoneda_of_isTwistedCohomology`: the classes of
  degree zero.
* `LanglandsStatement.TwistedValues.nonempty_corepresentableBy_of_isTwistedCohomology`:
  corepresentation by the value of a partial left adjoint.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace LanglandsStatement.TwistedValues

open DerivedGeometry LanglandsTheory.RankOne

section Maps

/-- A universal arrow corepresents, in the homotopy category, the maps from its start to the values
of the functor. -/
theorem nonempty_corepresentableBy_of_isUniversalArrow {C D : SSet.{u}} [Quasicategory C]
    [Quasicategory D] {G : D ⟶ C} {v : C _⦋0⦌} {a : D _⦋0⦌} {e : Edge v (G.app _ a)}
    (he : InfinityCat.IsUniversalArrow G e) :
    Nonempty (((hoFunctor.map G).toFunctor ⋙ coyoneda.obj (op (hoObj v))).CorepresentableBy
      (hoObj a)) := by
  let Γ := (hoFunctor.map G).toFunctor
  let α : hoObj v ⟶ Γ.obj (hoObj a) := Truncated.HomotopyCategory.homMk e.toTruncated
  have hb : ∀ Y, Function.Bijective fun f : hoObj a ⟶ Y => α ≫ Γ.map f := fun Y => by
    obtain ⟨b, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
    refine ⟨fun f g hfg => ?_, fun f => ?_⟩
    · obtain ⟨f, rfl⟩ := TwoCells.exists_homMk_eq f
      obtain ⟨g, rfl⟩ := TwoCells.exists_homMk_eq g
      obtain ⟨h, hh⟩ := TwoCells.exists_homMk_eq
        (α ≫ Γ.map (Truncated.HomotopyCategory.homMk f.toTruncated))
      exact he.homotopic ((TwoCells.nonempty_compStruct_iff _ _ _).2 hh.symm)
        ((TwoCells.nonempty_compStruct_iff _ _ _).2 (hfg.symm.trans hh.symm))
    · obtain ⟨f, rfl⟩ := TwoCells.exists_homMk_eq f
      obtain ⟨g, hg⟩ := he.exists_compStruct f
      exact ⟨Truncated.HomotopyCategory.homMk g.toTruncated,
        (TwoCells.nonempty_compStruct_iff _ _ _).1 hg⟩
  exact ⟨{ homEquiv := fun {Y} => Equiv.ofBijective _ (hb Y)
           homEquiv_comp := fun f g =>
             (congrArg (α ≫ ·) (Γ.map_comp g f)).trans (Category.assoc _ _ _).symm }⟩

/-- **Maps to the values of a right adjoint** are maps from the values of the functor, naturally. -/
theorem nonempty_iso_coyoneda_of_isRightAdjointOn {X C D : SSet.{u}} [Quasicategory X]
    [Quasicategory C] [Quasicategory D] {π : C ⟶ D} {T : X ⟶ D} {R : X ⟶ C}
    (h : IsRightAdjointOn π T R) (w : C _⦋0⦌) :
    Nonempty ((hoFunctor.map R).toFunctor ⋙ coyoneda.obj (op (hoObj w)) ≅
      (hoFunctor.map T).toFunctor ⋙ coyoneda.obj (op (hoObj (π.app _ w)))) := by
  obtain ⟨ε, h₀, h₁, hε⟩ := h
  let f : (⟨X, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨D, inferInstance⟩ := InducedCategory.homMk (R ≫ π)
  let g : (⟨X, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨D, inferInstance⟩ := InducedCategory.homMk T
  let e (x : X _⦋0⦌) : Edge (π.app _ (R.app _ x)) (T.app _ x) :=
    TwoCells.componentEdge (f := f) (g := g) ε h₀ h₁ x
  let α : HoCat.functor f ⟶ HoCat.functor g := Truncated.HomotopyCategory.mkNatTrans
    (fun x => HoCat.component (f := f) (g := g) ε h₀ h₁ x)
    fun _ _ e => HoCat.component_natural (f := f) (g := g) ε h₀ h₁ (SSet.Edge.ofTruncated e)
  let P := (hoFunctor.map π).toFunctor
  have hb : ∀ x : hoFunctor.obj X, Function.Bijective
      fun m : hoObj w ⟶ (hoFunctor.map R).toFunctor.obj x => P.map m ≫ α.app x := fun x => by
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective x
    obtain ⟨v, hv, hbase, hhom⟩ := hε x
    have := quasicategory_overObjects π (T.app _ x)
    refine overObjects.bijective_map_comp_of_isStronglyFinal (F := π) (ε := e x)
      (overObjects.eq_yonedaEquiv_pointOfEdge (e x) hbase ?_ ▸
        (isStronglyFinal_iff_isHomTerminal v).2 hv) w
    rw [hhom, lift_whiskerRight_assoc, const_comp]
    refine Eq.trans ?_ (Equiv.symm_apply_apply _ _).symm
    exact congrArg (fun w => lift (SSet.const w) (𝟙 Δ[1]) ≫ ε)
      (InitialVertex.const_app_zero x _)
  refine ⟨NatIso.ofComponents (fun x => (Equiv.ofBijective _ (hb x)).toIso) fun {a b} m => ?_⟩
  obtain ⟨a, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
  obtain ⟨b, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
  obtain ⟨m, rfl⟩ := TwoCells.exists_homMk_eq m
  ext r
  exact (congrArg (· ≫ α.app _) (P.map_comp r _)).trans ((Category.assoc _ _ _).trans
    ((congrArg (P.map r ≫ ·) (α.naturality _)).trans (Category.assoc _ _ _).symm))

/-- An equivalence does not change the maps from an object. -/
theorem nonempty_iso_coyoneda_of_isEquivalence {X C D : SSet.{u}} {E : C ⟶ D}
    (hE : InfinityCat.IsEquivalence E) (f : X ⟶ C) (w : C _⦋0⦌) :
    Nonempty ((hoFunctor.map f).toFunctor ⋙ coyoneda.obj (op (hoObj w)) ≅
      (hoFunctor.map (f ≫ E)).toFunctor ⋙ coyoneda.obj (op (hoObj (E.app _ w)))) := by
  let P := (hoFunctor.map E).toFunctor
  have : P.IsEquivalence := InfinityCat.isEquivalence_hoFunctor_map hE
  let i : coyoneda.obj (op (hoObj w)) ≅ P ⋙ coyoneda.obj (op (hoObj (E.app _ w))) :=
    NatIso.ofComponents (fun _ => (Functor.FullyFaithful.ofFullyFaithful P).homEquiv.toIso)
      fun m => by ext r; exact P.map_comp r m
  exact ⟨Functor.isoWhiskerLeft _ i ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f E))).symm _⟩

/-- Maps from an object to the values of a functor, up to equivalence of both. -/
theorem nonempty_iso_coyoneda_of_areNaturallyEquivalent {X C : SSet.{u}} [Quasicategory X]
    [Quasicategory C] {f g : X ⟶ C} (h : AreNaturallyEquivalent f g) {v w : C _⦋0⦌}
    (i : hoObj v ≅ hoObj w) :
    Nonempty ((hoFunctor.map f).toFunctor ⋙ coyoneda.obj (op (hoObj v)) ≅
      (hoFunctor.map g).toFunctor ⋙ coyoneda.obj (op (hoObj w))) :=
  let ⟨φ⟩ := h.nonempty_iso_hoFunctor
  ⟨Functor.isoWhiskerRight φ _ ≪≫ Functor.isoWhiskerLeft _ (coyoneda.mapIso i.symm.op)⟩

end Maps

variable {k : Type u} [CommRing k] [Algebra ℚ k]

section Unique

variable {X : SSet.{u + 1}} {Z : Prestack k}
  {Q : X ⟶ Prestack.QCoh Z} {x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} {n : ℤ}
  {c c' : X ⟶ Prestack.QCoh (Prestack.point k)}

/-- The cohomology before the shift is unique up to natural equivalence. -/
theorem areNaturallyEquivalent_unshifted {T T' : X ⟶ Prestack.QCoh Z}
    (hT : IsTensorWith x Q T) (hT' : IsTensorWith x Q T')
    (h : IsRightAdjointOn (Prestack.underlyingPullback (Prestack.toPoint Z)) T c)
    (h' : IsRightAdjointOn (Prestack.underlyingPullback (Prestack.toPoint Z)) T' c') :
    AreNaturallyEquivalent c c' := by
  have := quasicategory_sheaves Z
  have := quasicategory_sheaves (Prestack.point k)
  exact LanglandsTheory.areNaturallyEquivalent_of_isRightAdjointOn
    (hT.unique (isSymmetricMonoidal_sheaves Z) hT' (areNaturallyEquivalent_refl _)
      (areNaturallyEquivalent_refl _)) h h'

/-- **The twisted cohomology is unique** up to natural equivalence. -/
theorem isTwistedCohomology_iff_areNaturallyEquivalent (h : IsTwistedCohomology Q x n c) :
    IsTwistedCohomology Q x n c' ↔ AreNaturallyEquivalent c c' := by
  have := quasicategory_sheaves (Prestack.point k)
  have hst := isStableCategory_ihom X (isStableCategory_point (k := k))
  rw [isTwistedCohomology_iff] at h ⊢
  obtain ⟨T, c₀, hT, h₀, hc⟩ := h
  refine ⟨fun ⟨T', c₀', hT', h₀', hc'⟩ => ?_, fun e => ⟨T, c₀, hT, h₀, ?_⟩⟩
  · obtain ⟨i⟩ := areNaturallyEquivalent_iff_vertexIso.1
      (areNaturallyEquivalent_unshifted hT hT' h₀ h₀')
    exact areNaturallyEquivalent_iff_vertexIso.2 (hc.nonempty_iso hst i hc')
  · obtain ⟨i⟩ := areNaturallyEquivalent_iff_vertexIso.1 e
    exact hc.of_iso hst (Iso.refl _) i

/-- **The shift is one of the values**: with the number `n` the cohomology of each object is the
shift by `n` of the one with the number `0`. -/
theorem isShift_app_of_isTwistedCohomology (h : IsTwistedCohomology Q x 0 c)
    (h' : IsTwistedCohomology Q x n c') (a : X _⦋0⦌) :
    IsShift (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) n (c.app _ a) (c'.app _ a) := by
  have hst := isStableCategory_point (k := k)
  have := hst.quasicategory
  obtain ⟨T, c₀, hT, h₀, ⟨i⟩⟩ := isTwistedCohomology_iff.1 h
  obtain ⟨T', c₀', hT', h₀', hc'⟩ := isTwistedCohomology_iff.1 h'
  obtain ⟨j⟩ := areNaturallyEquivalent_iff_vertexIso.1
    (areNaturallyEquivalent_unshifted hT hT' h₀ h₀')
  exact isShift_app hst
    (hc'.of_iso (isStableCategory_ihom X hst) (j.symm ≪≫ i) (Iso.refl _)) a

end Unique

section Corepresented

variable {Z : Prestack k} {x x' y : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} {n : ℤ}

/-- The product of the inverse with the pullback of a shifted unit is the shifted inverse. -/
theorem isShift_of_isTensorWith_pullback
    {w : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌}
    (hw : IsShift (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) n
      (Prestack.structureSheaf (Prestack.point k)) w)
    (h : IsTensorWith x' (SSet.const ((Prestack.underlyingPullback (Prestack.toPoint Z)).app _ w) :
      Δ[0] ⟶ Prestack.QCoh Z) (SSet.const y)) :
    IsShift (Prestack.QCoh Z : SSet.{u + 1}) n x' y := by
  have hZ := isSymmetricMonoidal_sheaves Z
  have hst := (SheafSuspensions.qcoh_stable_colimits Z).1
  have hw' := hw.map (F := Prestack.underlyingPullback (Prestack.toPoint Z)) fun _ _ h =>
    SheafSuspensions.isSuspension_underlyingPullback _ h
  rw [show (Prestack.underlyingPullback (Prestack.toPoint Z)).app _
      (Prestack.structureSheaf (Prestack.point k)) = Prestack.structureSheaf Z from
    Subtype.ext (Prestack.pullback_structureSheaf (Prestack.toPoint Z))] at hw'
  have h' := isShift_app hst ((h.comm hZ).isShift hZ hst
    (fun _ hK => FurtherTheory.SheafColimits.isCompatibleWithColimitsOfShape_qcohProj hK Z)
    (Prestack.isUnitVertex_structureSheaf Z) hw') (stdSimplex.obj₀Equiv.symm 0)
  rwa [SSet.const_app_vertex, SSet.const_app_vertex] at h'

/-- **Twisted cohomology by an invertible sheaf is a right adjoint**: the functor
`F ↦ Γ(Z, Q F ⊗ x)[n]` is `Q` followed by the right adjoint of `V ↦ π^* V ⊗ x'[-n]`, where `x'` is
the inverse of `x`. -/
theorem exists_isLeftAdjoint_isTwistedCohomology_iff
    {Γ : (Prestack.QCoh Z : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (hΓ : InfinityCat.IsLeftAdjoint (Prestack.underlyingPullback (Prestack.toPoint Z)) Γ)
    (hx : IsTensorWith x' (SSet.const x : Δ[0] ⟶ Prestack.QCoh Z)
      (SSet.const (Prestack.structureSheaf Z)))
    (hy : IsShift (Prestack.QCoh Z : SSet.{u + 1}) (-n) x' y)
    {Ψ : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ Prestack.QCoh Z}
    (hΨ : IsTensorWith y (Prestack.underlyingPullback (Prestack.toPoint Z)) Ψ) :
    ∃ G : (Prestack.QCoh Z : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k),
      InfinityCat.IsLeftAdjoint Ψ G ∧ ∀ {X : SSet.{u + 1}} (Q : X ⟶ Prestack.QCoh Z)
        (c : X ⟶ Prestack.QCoh (Prestack.point k)),
        IsTwistedCohomology Q x n c ↔ AreNaturallyEquivalent c (Q ≫ G) := by
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have hZ := isSymmetricMonoidal_sheaves Z
  have hpt := isStableCategory_point (k := k)
  have hst := (SheafSuspensions.qcoh_stable_colimits Z).1
  have hten := fun (K : SSet.{u + 1}) (hK : ∀ m, Small.{u} (K.obj m)) =>
    FurtherTheory.SheafColimits.isCompatibleWithColimitsOfShape_qcohProj hK (Prestack.point k)
  let C : SSet.QCat.{u + 1} :=
    ⟨(Prestack.QCoh (Prestack.point k) : SSet.{u + 1}), hpt.quasicategory⟩
  let D : SSet.QCat.{u + 1} := ⟨(Prestack.QCoh Z : SSet.{u + 1}), hst.quasicategory⟩
  have := hpt.quasicategory
  have := hst.quasicategory
  obtain ⟨adj⟩ := InfinityCat.IsLeftAdjoint.nonempty_adjunction (C := C) (D := D)
    (F := InducedCategory.homMk (Prestack.underlyingPullback (Prestack.toPoint Z)))
    (G := InducedCategory.homMk Γ) hΓ
  have hadj := fun d => adj.exists_isStronglyFinal_overObjects d
  have huntwist : ∀ {X : SSet.{u + 1}} {Q : X ⟶ Prestack.QCoh Z}
      {c : X ⟶ Prestack.QCoh (Prestack.point k)}, IsTwistedCohomology Q x n c →
      ∃ Ψ', AreNaturallyEquivalent Ψ' Ψ ∧ IsRightAdjointOn Ψ' Q c := fun {X Q c} hc => by
    obtain ⟨w, y', Ψ', hw, hy', hΨ', hR⟩ := hc.exists_untwist hq hpt hten hadj hx
    obtain ⟨i⟩ := (isShift_of_isTensorWith_pullback hw hy').nonempty_iso hst (Iso.refl _) hy
    obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
    exact ⟨Ψ', hΨ'.unique hZ hΨ (areNaturallyEquivalent_refl _)
      (areNaturallyEquivalent_const_of_edge e he), hR⟩
  obtain ⟨G, hG⟩ := exists_isTwistedCohomology hZ hpt hadj (𝟙 _) x n
  have key : ∀ {Ψ'}, AreNaturallyEquivalent Ψ' Ψ → Nonempty (InfinityCat.Adjunction (C := C)
      (D := D) (InducedCategory.homMk Ψ') (InducedCategory.homMk G)) := fun {Ψ'} e => by
    obtain ⟨Ψ₁, e₁, h₁⟩ := huntwist hG
    obtain ⟨a⟩ := (isRightAdjointOn_id_iff (C := C) (D := D) (InducedCategory.homMk Ψ₁)
      (InducedCategory.homMk G)).1 h₁
    obtain ⟨i⟩ := nonempty_iso_of_areNaturallyEquivalent (C := C) (D := D)
      (f := InducedCategory.homMk Ψ₁) (g := InducedCategory.homMk Ψ') (e₁.trans e.symm)
    obtain ⟨b⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).1 ⟨a⟩
    exact (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2
      (Bicategory.Adjunction.nonempty_of_isoLeft b i)
  have hc : ∀ {X : SSet.{u + 1}} {Q : X ⟶ Prestack.QCoh Z}
      {c : X ⟶ Prestack.QCoh (Prestack.point k)}, IsTwistedCohomology Q x n c →
      AreNaturallyEquivalent c (Q ≫ G) := fun {X Q c} hc => by
    obtain ⟨Ψ', e, hR⟩ := huntwist hc
    obtain ⟨a⟩ := key e
    exact (isRightAdjointOn_iff a Q c).1 hR
  obtain ⟨a⟩ := key (areNaturallyEquivalent_refl Ψ)
  refine ⟨G, a.isLeftAdjoint, fun {X} Q c => ⟨hc, fun h => ?_⟩⟩
  obtain ⟨c₂, h₂⟩ := exists_isTwistedCohomology hZ hpt hadj Q x n
  exact (isTwistedCohomology_iff_areNaturallyEquivalent h₂).2 ((hc h₂).trans h.symm)

variable {D : SSet.{u + 1}} [Quasicategory D] {Q : D ⟶ Prestack.QCoh Z}
  {c : D ⟶ Prestack.QCoh (Prestack.point k)}
  {Γ : (Prestack.QCoh Z : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}

/-- **The twisted cohomology as a corepresented functor**: if `P` is left adjoint to `Q`, then
`F ↦ Γ(Z, Q F ⊗ x)[n]` is the right adjoint of `V ↦ P (π^* V ⊗ x'[-n])`, where `x'` is the inverse
of `x`. -/
theorem isTwistedCohomology_iff_isLeftAdjoint
    (hΓ : InfinityCat.IsLeftAdjoint (Prestack.underlyingPullback (Prestack.toPoint Z)) Γ)
    (hx : IsTensorWith x' (SSet.const x : Δ[0] ⟶ Prestack.QCoh Z)
      (SSet.const (Prestack.structureSheaf Z)))
    (hy : IsShift (Prestack.QCoh Z : SSet.{u + 1}) (-n) x' y)
    {Ψ : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ Prestack.QCoh Z}
    (hΨ : IsTensorWith y (Prestack.underlyingPullback (Prestack.toPoint Z)) Ψ)
    {P : (Prestack.QCoh Z : SSet.{u + 1}) ⟶ D} (hP : InfinityCat.IsLeftAdjoint P Q) :
    IsTwistedCohomology Q x n c ↔ InfinityCat.IsLeftAdjoint (Ψ ≫ P) c := by
  have hpt := quasicategory_sheaves (Prestack.point k)
  have hZ := quasicategory_sheaves Z
  let A : SSet.QCat.{u + 1} := ⟨(Prestack.QCoh (Prestack.point k) : SSet.{u + 1}), hpt⟩
  let B : SSet.QCat.{u + 1} := ⟨(Prestack.QCoh Z : SSet.{u + 1}), hZ⟩
  let E : SSet.QCat.{u + 1} := ⟨D, inferInstance⟩
  obtain ⟨G, hG, h⟩ := exists_isLeftAdjoint_isTwistedCohomology_iff hΓ hx hy hΨ
  obtain ⟨a⟩ := InfinityCat.IsLeftAdjoint.nonempty_adjunction (C := A) (D := B)
    (F := InducedCategory.homMk Ψ) (G := InducedCategory.homMk G) hG
  obtain ⟨b⟩ := InfinityCat.IsLeftAdjoint.nonempty_adjunction (C := B) (D := E)
    (F := InducedCategory.homMk P) (G := InducedCategory.homMk Q) hP
  obtain ⟨ab⟩ := InfinityCat.Adjunction.nonempty_comp a b
  have key := isRightAdjointOn_iff ab (𝟙 D) c
  rw [Category.id_comp] at key
  rw [h, ← show _ ↔ AreNaturallyEquivalent c (Q ≫ G) from key]
  refine (isRightAdjointOn_id_iff (C := A) (D := E) _ (InducedCategory.homMk c)).trans
    ⟨fun ⟨adj⟩ => adj.isLeftAdjoint, fun h => ?_⟩
  exact InfinityCat.IsLeftAdjoint.nonempty_adjunction (C := A) (D := E)
    (F := InducedCategory.homMk (Ψ ≫ P)) (G := InducedCategory.homMk c) h

/-- **The classes of degree zero in twisted cohomology**: those of `Γ(Z, Q F ⊗ x)[n]` are the maps
from `x'[-n]` to `Q F`, naturally in `F`, where `x'` is the inverse of `x`. -/
theorem nonempty_iso_coyoneda_of_isTwistedCohomology
    (hx : IsTensorWith x' (SSet.const x : Δ[0] ⟶ Prestack.QCoh Z)
      (SSet.const (Prestack.structureSheaf Z)))
    (hy : IsShift (Prestack.QCoh Z : SSet.{u + 1}) (-n) x' y) (hc : IsTwistedCohomology Q x n c) :
    Nonempty ((hoFunctor.map c).toFunctor ⋙
        coyoneda.obj (op (hoObj (Prestack.structureSheaf (Prestack.point k)))) ≅
      (hoFunctor.map Q).toFunctor ⋙ coyoneda.obj (op (hoObj y))) := by
  obtain ⟨T, c₀, hT, h₀, hshift⟩ := isTwistedCohomology_iff.1 hc
  have hpt := isStableCategory_point (k := k)
  have hst := (SheafSuspensions.qcoh_stable_colimits Z).1
  have := hpt.quasicategory
  have := hst.quasicategory
  have hP := isSymmetricMonoidal_sheaves (Prestack.point k)
  have hZ := isSymmetricMonoidal_sheaves Z
  have he := Prestack.isUnitVertex_structureSheaf (k := k)
  have hten := fun (K : SSet.{u + 1}) (hK : ∀ m, Small.{u} (K.obj m)) =>
    FurtherTheory.SheafColimits.isCompatibleWithColimitsOfShape_qcohProj hK (Prestack.point k)
  let O := Prestack.structureSheaf (Prestack.point k)
  let v₀ : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  -- the shift on the point is an equivalence
  obtain ⟨w, hw⟩ := exists_isShift_of_isStableCategory hpt (-n) O
  obtain ⟨w', hw'⟩ := exists_isShift_of_isStableCategory hpt n O
  obtain ⟨S, hS, -⟩ := exists_isTensorWith_and_unique w (𝟙 _)
  have hcS : AreNaturallyEquivalent (c ≫ S) c₀ := by
    have h := (hS.comp_left c).isShift hP hpt hten (he _) hw
    rw [Category.comp_id] at h
    exact areNaturallyEquivalent_iff_vertexIso.2
      (h.nonempty_iso (isStableCategory_ihom _ hpt) (Iso.refl _)
        (hshift.neg (isStableCategory_ihom _ hpt)))
  have hSw' : IsTensorWith w (SSet.const w' : Δ[0] ⟶ _) (SSet.const O) := by
    have h := hS.comp_left (SSet.const w' : Δ[0] ⟶ _)
    rw [Category.comp_id, const_comp] at h
    have h' := isShift_app hpt (h.isShift hP hpt hten (he _) hw) v₀
    rw [SSet.const_app_vertex, SSet.const_app_vertex] at h'
    obtain ⟨i⟩ := h'.nonempty_iso hpt (Iso.refl _) (hw'.neg hpt)
    obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
    obtain ⟨T', -, hT'⟩ := exists_isTensorWith_and_unique w (SSet.const w' : Δ[0] ⟶ _)
    exact (hT' _).2 (((hT' _).1 h).trans (areNaturallyEquivalent_const_of_edge e he))
  have hSO : Nonempty (hoObj (S.app _ O) ≅ hoObj w) := by
    have h := hS.comp_left (SSet.const O : Δ[0] ⟶ _)
    rw [Category.comp_id, const_comp] at h
    obtain ⟨i⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent
      (h.unique hP (isTensorWith_structureSheaf_left w) (areNaturallyEquivalent_refl _)
        (areNaturallyEquivalent_refl _)) v₀
    rw [SSet.const_app_vertex, SSet.const_app_vertex] at i
    exact ⟨i⟩
  -- the twist is an equivalence
  obtain ⟨U, hU, -⟩ := exists_isTensorWith_and_unique x' (𝟙 (Prestack.QCoh Z : SSet.{u + 1}))
  have hTU : AreNaturallyEquivalent (T ≫ U) Q :=
    IsTensorWith.areNaturallyEquivalent_cancel hZ (he Z) hx hT
      (by simpa only [Category.comp_id] using hU.comp_left T)
  let w₁ := (Prestack.underlyingPullback (Prestack.toPoint Z)).app _ w
  have hUw : Nonempty (hoObj (U.app _ w₁) ≅ hoObj y) := by
    have h := hU.comp_left (SSet.const w₁ : Δ[0] ⟶ _)
    rw [Category.comp_id, const_comp] at h
    exact (isShift_of_isTensorWith_pullback hw h).nonempty_iso hst (Iso.refl _) hy
  obtain ⟨a₁⟩ := nonempty_iso_coyoneda_of_isEquivalence
    (isEquivalence_of_isTensorWith hP (he _) hSw' hS) c O
  obtain ⟨a₂⟩ := nonempty_iso_coyoneda_of_areNaturallyEquivalent hcS hSO.some
  obtain ⟨a₃⟩ := nonempty_iso_coyoneda_of_isRightAdjointOn h₀ w
  obtain ⟨a₄⟩ := nonempty_iso_coyoneda_of_isEquivalence
    (isEquivalence_of_isTensorWith hZ (he Z) hx hU) T w₁
  obtain ⟨a₅⟩ := nonempty_iso_coyoneda_of_areNaturallyEquivalent hTU hUw.some
  exact ⟨a₁ ≪≫ a₂ ≪≫ a₃ ≪≫ a₄ ≪≫ a₅⟩

/-- **Corepresentation by the value of a partial left adjoint**: if `Q` has a universal arrow from
`x'[-n]`, with `x'` the inverse of `x`, then its end corepresents the classes of degree zero in
`Γ(Z, Q F ⊗ x)[n]`, naturally in `F`. -/
theorem nonempty_corepresentableBy_of_isTwistedCohomology
    (hx : IsTensorWith x' (SSet.const x : Δ[0] ⟶ Prestack.QCoh Z)
      (SSet.const (Prestack.structureSheaf Z)))
    (hy : IsShift (Prestack.QCoh Z : SSet.{u + 1}) (-n) x' y) (hc : IsTwistedCohomology Q x n c)
    {a : D _⦋0⦌} {e : Edge y (Q.app _ a)} (he : InfinityCat.IsUniversalArrow Q e) :
    Nonempty (((hoFunctor.map c).toFunctor ⋙ coyoneda.obj
      (op (hoObj (Prestack.structureSheaf (Prestack.point k))))).CorepresentableBy (hoObj a)) := by
  have := quasicategory_sheaves Z
  obtain ⟨r⟩ := nonempty_corepresentableBy_of_isUniversalArrow he
  obtain ⟨i⟩ := nonempty_iso_coyoneda_of_isTwistedCohomology hx hy hc
  exact ⟨r.ofIso i.symm⟩

end Corepresented

end LanglandsStatement.TwistedValues

end
