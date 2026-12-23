import Canon.Lemmas.InfinityCat.CoCartesianPreserveLifts
import Canon.Lemmas.InfinityCat.FibrewiseEquivalence
import Canon.Lemmas.InfinityCat.RelativeLocalization.FibreLift
import Canon.Lemmas.InfinityCat.RelativeLocalization.LargeFibres

/-!
# A localization of an opfibration is tested on its fibres

Let `p : D ⥤ I` be an opfibration and `W` a class of vertical morphisms that is stable under
cocartesian transport. A map from the nerve of `D` to a coCartesian fibration over the nerve of `I`
that keeps cocartesian lifts is the localization at `W` when it is one on every fibre (Hinich,
*Dwyer–Kan localization revisited*, 2.1.4).

## Main results

* `FurtherTheory.isLocalizationAt_of_fibres`, for small categories, and
  `FurtherTheory.isLocalizationAt_of_large_fibres`, for categories whose morphisms lie in the
  universe below that of their objects.
* `FurtherTheory.isLocalizationAt_of_equivalence_comp`
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace FurtherTheory

open InfinityCat InfinityCat.RelativeLocalization CobordismGeneral.Localisation

section General

variable {D I : Type (max v u)} [Category.{v} D] [Category.{v} I] {p : D ⥤ I}
  {W : MorphismProperty D} {Q E : SSet.{max v u}} {q : Q ⟶ nerve I} {q₀ : E ⟶ nerve I}
  {Λ : nerve D ⟶ Q} {L : nerve D ⟶ E}

/-- A map over the base inverts a class of vertical morphisms if it does so on every fibre. -/
theorem isInvertibleEdge_of_fibres (hW : IsStableVertical p W) (hΛ : Λ ≫ q = nerveMap p)
    (hfib : ∀ i, IsLocalizationAt (nerveEdges (W.inverseImage Functor.Fiber.fiberInclusion))
      (fibreLift hΛ i)) (e : (nerve D) _⦋1⦌) (he : nerveEdges W e) :
    Q.IsInvertibleEdge (Λ.app _ e) := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have := hW.vertical f he
  let x := ComposableArrows.mk₁ (Functor.Fiber.homMk p (p.obj a) f)
  have h := LocalizationExistence.isInvertibleEdge_app (fibre q _).ι ((hfib (p.obj a)).1 x he)
  have hx := congrArg (fun φ : nerve (p.Fiber (p.obj a)) ⟶ Q => φ.app (op ⦋1⦌) x)
    (fibreLift_ι hΛ (p.obj a))
  rw [show ComposableArrows.mk₁ f = (nerveMap (Functor.Fiber.fiberInclusion :
    p.Fiber (p.obj a) ⥤ D)).app (op ⦋1⦌) x from ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm]
  exact hx ▸ h

/-- A map over the base that keeps cocartesian lifts is a localization if it is one on every
fibre, given a localization over the base that restricts to localizations of the fibres. -/
theorem isLocalizationAt_of_localization_over [Quasicategory E] (hp : ∀ (d : D) {i : I}
      (f : p.obj d ⟶ i), ∃ (d' : D) (φ : d ⟶ d'), p.IsStronglyCocartesian f φ ∧
        IsCoCartesianEdge q (Λ.app (op ⦋1⦌) (ComposableArrows.mk₁ φ)))
    (hq : IsCoCartesianFibration q) (hΛ : Λ ≫ q = nerveMap p)
    (hinv : ∀ e, nerveEdges W e → Q.IsInvertibleEdge (Λ.app _ e))
    (hfib : ∀ i, IsLocalizationAt (nerveEdges (W.inverseImage Functor.Fiber.fiberInclusion))
      (fibreLift hΛ i))
    (hq₀ : IsCoCartesianFibration q₀) (hLq : L ≫ q₀ = nerveMap p)
    (hL : IsLocalizationAt (nerveEdges W) L)
    (hcc₀ : ∀ {a b : D} (φ : a ⟶ b), p.IsStronglyCocartesian (p.map φ) φ →
      IsCoCartesianEdge q₀ (L.app (op ⦋1⦌) (ComposableArrows.mk₁ φ)))
    (hfib₀ : ∀ i : I, ∃ l : nerve (p.Fiber i) ⟶ (fibre q₀ (nerveEquiv.symm i) : SSet.{max v u}),
      l ≫ (fibre q₀ (nerveEquiv.symm i)).ι =
          nerveMap (Functor.Fiber.fiberInclusion : p.Fiber i ⥤ D) ≫ L ∧
        IsLocalizationAt (nerveEdges (W.inverseImage Functor.Fiber.fiberInclusion)) l) :
    IsLocalizationAt (nerveEdges W) Λ := by
  have := hq.1
  have := hq₀.1
  have : Quasicategory Q := quasicategory_of_innerFibration q
  obtain ⟨T, hTq, hover⟩ :=
    exists_extension_over_of_isLocalizationAt hq hL hinv (hLq.trans hΛ.symm)
  have hT₀ : (L ≫ T) ≫ q = nerveMap p := by rw [Category.assoc, hTq, hLq]
  subst hTq
  have hTcc : ∀ e, IsCoCartesianEdge (T ≫ q) e → IsCoCartesianEdge q (T.app _ e) := fun e he => by
    refine isCoCartesianEdge_app_of_representatives.{v, u} hq₀ hq.1
      (fun a => ∃ x, a = L.app _ x) (fun y => ?_) ?_ he
    · obtain ⟨x, ⟨i⟩⟩ := exists_vertexIso_of_isLocalizationAt hL y
      exact ⟨_, ⟨x, rfl⟩, ⟨i.symm⟩⟩
    · rintro _ ⟨x, rfl⟩ j f
      obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
      have hX : nerveEquiv ((T ≫ q).app _ (L.app (op ⦋0⦌) (nerveEquiv.symm X))) = p.obj X :=
        congrArg (fun G : nerve D ⟶ nerve I =>
          nerveEquiv (G.app (op ⦋0⦌) (nerveEquiv.symm X))) hLq
      obtain ⟨Y, φ, hφ, hΛφ⟩ := hp X (eqToHom hX.symm ≫ f)
      have := hφ.toIsHomLift
      have hY : p.obj Y = j := IsHomLift.codomain_eq p (eqToHom hX.symm ≫ f) φ
      have hφ' : ∀ {i j : I} (g : i ⟶ j), p.IsStronglyCocartesian g φ →
          p.IsStronglyCocartesian (p.map φ) φ := fun g h => by
        subst_hom_lift p g φ
        exact h
      refine ⟨L.app _ (ComposableArrows.mk₁ φ), ?_, ?_, hcc₀ φ (hφ' _ hφ), ?_⟩
      · exact (δ_naturality_apply L 1 _).symm.trans
          (congrArg (L.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
      · have e := congrArg (fun G : nerve D ⟶ nerve I =>
          G.app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) hLq
        refine e.trans ?_
        refine ComposableArrows.ext₁ hX.symm hY ?_
        refine (IsHomLift.fac' p (eqToHom hX.symm ≫ f) φ).trans ?_
        simp only [eqToHom_trans_assoc, Category.assoc]
        rfl
      · obtain ⟨H, h₀, h₁, hH⟩ := hover.areNaturallyEquivalent.symm
        have h := isCoCartesianEdge_app_end hq.1 H (ComposableArrows.mk₁ φ) (h₀ ▸ hΛφ)
          (isCoCartesianEdge_component_of_isInvertibleTransformation hq hH)
        rwa [h₁] at h
  have hT : IsEquivalence T := by
    refine isEquivalence_of_fibrewise hq hq₀ hTcc fun s => ?_
    obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective s
    obtain ⟨l₀, hl₀, hloc⟩ := hfib₀ i
    have := quasicategory_fibre q (nerveEquiv.symm i)
    have := quasicategory_fibre (T ≫ q) (nerveEquiv.symm i)
    have e : l₀ ≫ fibreMap T (rfl : T ≫ q = T ≫ q) (nerveEquiv.symm i) =
        nerveFiberLift p i ≫ fibreMap (L ≫ T) hT₀ (nerveEquiv.symm i) := by
      apply (cancel_mono (fibre q (nerveEquiv.symm i)).ι).1
      exact (Category.assoc _ _ _).trans
        ((congrArg (l₀ ≫ ·) (Straightening.fibreMap_ι T rfl _)).trans
          (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T) hl₀).trans
            (Category.assoc _ _ _))).trans
            (((Category.assoc _ _ _).trans
              ((congrArg (nerveFiberLift p i ≫ ·)
                (Straightening.fibreMap_ι (L ≫ T) hT₀ _)).trans
                (nerveFiberLift_ι_assoc _ _))).symm)))
    obtain ⟨T₁, hT₁, hlT⟩ := exists_isEquivalence_of_isLocalizationAt hloc (hfib i)
    refine hT₁.of_areNaturallyEquivalent (areNaturallyEquivalent_of_natEquiv
      (natEquiv_symm (natEquiv_of_comp hloc inferInstance (natEquiv_trans ?_
        (natEquiv_symm hlT)))))
    exact natEquiv_of_areNaturallyEquivalent (e ▸ (hover.fibreMap (hF := hT₀) (hG := hΛ)
      (nerveEquiv.symm i)).comp_left (nerveFiberLift p i))
  exact isLocalizationAt_of_natEquiv inferInstance inferInstance
    (isLocalizationAt_comp_of_isEquivalence hL hT)
    (natEquiv_of_areNaturallyEquivalent hover.areNaturallyEquivalent)

end General

section Large

variable {D I : Type (u + 1)} [Category.{u} D] [Category.{u} I] {p : D ⥤ I}
  {W : MorphismProperty D} {Q : SSet.{u + 1}} {q : Q ⟶ nerve I} {Λ : nerve D ⟶ Q}

/-- **A localization of an opfibration is tested on its fibres**, for categories whose morphisms lie
in the universe below that of their objects. -/
theorem isLocalizationAt_of_large_fibres (hp : ∀ (d : D) {i : I} (f : p.obj d ⟶ i),
      ∃ (d' : D) (φ : d ⟶ d'), p.IsStronglyCocartesian f φ ∧
        IsCoCartesianEdge q (Λ.app (op ⦋1⦌) (ComposableArrows.mk₁ φ)))
    (hW : IsStableVertical p W) (hq : IsCoCartesianFibration q) (hΛ : Λ ≫ q = nerveMap p)
    (hfib : ∀ i, IsLocalizationAt (nerveEdges (W.inverseImage Functor.Fiber.fiberInclusion))
      (fibreLift hΛ i)) : IsLocalizationAt (nerveEdges W) Λ := by
  obtain ⟨E, L, q₀, hE, hq₀, hLq, hL, hcc₀, hfib₀⟩ := exists_localization_over_large_fibres
    (fun d _ f => (hp d f).imp fun _ ⟨φ, h, _⟩ => ⟨φ, h⟩) hW (𝟙 (nerve I))
  exact isLocalizationAt_of_localization_over.{u, u + 1} hp hq hΛ
    (isInvertibleEdge_of_fibres.{u, u + 1} hW hΛ hfib) hfib hq₀
    (hLq.trans (Category.comp_id _)) hL hcc₀ hfib₀

end Large

variable {D I : Type u} [SmallCategory D] [SmallCategory I] {p : D ⥤ I} {W : MorphismProperty D}
  {Q : SSet.{u}} {q : Q ⟶ nerve I} {Λ : nerve D ⟶ Q}

/-- **A localization of an opfibration is tested on its fibres.** -/
theorem isLocalizationAt_of_fibres (hp : ∀ (d : D) {i : I} (f : p.obj d ⟶ i),
      ∃ (d' : D) (φ : d ⟶ d'), p.IsStronglyCocartesian f φ)
    (hW : IsStableVertical p W) (hq : IsCoCartesianFibration q) (hΛ : Λ ≫ q = nerveMap p)
    (hinv : ∀ e, nerveEdges W e → Q.IsInvertibleEdge (Λ.app _ e))
    (hcc : ∀ {a b : D} (φ : a ⟶ b), p.IsStronglyCocartesian (p.map φ) φ →
      IsCoCartesianEdge q (Λ.app (op ⦋1⦌) (ComposableArrows.mk₁ φ)))
    (hfib : ∀ i, IsLocalizationAt (nerveEdges (W.inverseImage Functor.Fiber.fiberInclusion))
      (fibreLift hΛ i)) : IsLocalizationAt (nerveEdges W) Λ := by
  obtain ⟨E, L, q₀, hE, hq₀, hLq, hL, hcc₀, hfib₀⟩ :=
    exists_localization_over_fibres hp hW (𝟙 (nerve I))
  refine isLocalizationAt_of_localization_over.{u, u} (fun d i f => ?_) hq hΛ hinv hfib hq₀
    (hLq.trans (Category.comp_id _)) hL hcc₀ hfib₀
  obtain ⟨d', φ, hφ⟩ := hp d f
  exact ⟨d', φ, hφ, hcc φ (have := hφ; isStronglyCocartesian_map f φ)⟩

/-- A map on the nerve of a category is a localization when it is one after an equivalence. -/
theorem isLocalizationAt_of_equivalence_comp {F B : Type u} [Category.{v} F] [Category.{v} B]
    (J : F ⥤ B) [J.IsEquivalence] {T : MorphismProperty B}
    (hiso : ∀ ⦃a b : B⦄ (f : a ⟶ b) [IsIso f], T f)
    (hcomp : ∀ ⦃a b c : B⦄ (f : a ⟶ b) (g : b ⟶ c), T f → T g → T (f ≫ g))
    {M : SSet.{max u v}} [Quasicategory M] {m : nerve B ⟶ M}
    (h : IsLocalizationAt (nerveEdges (T.inverseImage J)) (nerveMap J ≫ m)) :
    IsLocalizationAt (nerveEdges T) m := by
  let e := J.asEquivalence
  have hc : ∀ x, IsIso (e.counit.app x) := fun x => (e.counitIso.app x).isIso_hom
  have hc' : ∀ x, IsIso (e.counitInv.app x) := fun x => (e.counitIso.app x).isIso_inv
  have hu : ∀ x, IsIso (e.unit.app x) := fun x => (e.unitIso.app x).isIso_hom
  have key := isLocalizationAt_nerveMap_comp_of_deformation (T := T) h e.inverse J
    (fun x y f hf => show T (J.map (e.inverse.map f)) by
      rw [show J.map (e.inverse.map f) = e.counit.app x ≫ f ≫ e.counitInv.app y from
        e.fun_inv_map x y f]
      exact hcomp _ _ (@hiso _ _ _ (hc x)) (hcomp _ _ hf (@hiso _ _ _ (hc' y))))
    (fun _ _ _ hf => hf) e.counitInv (fun x => @hiso _ _ _ (hc' x)) e.unit
    (fun x => hiso (J.map (e.unit.app x)))
  have hm : NatEquiv (nerveMap (e.inverse ⋙ e.functor) ≫ m) (nerveMap (𝟭 B) ≫ m) :=
    natEquiv_nerveMap_comp_of_app (T := MorphismProperty.isomorphisms B)
      (fun z hz => by
        obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective z
        have : IsIso f := hz
        exact LocalizationExistence.isInvertibleEdge_app m (isInvertibleEdge_nerve_mk₁ f))
      e.counit hc
  exact isLocalizationAt_of_natEquiv inferInstance inferInstance key hm

end FurtherTheory
