import Canon.Lemmas.LanglandsSpectral.HK.SquareRootPush
import Canon.Lemmas.LanglandsStatement.HeckeStackChains
import Canon.Lemmas.SatakeTheory.HeckeKernel.FibreProducts

/-!
# Chains with roots by which one Hecke colour acts are the Hecke stack with roots at both bundles

Over an operation with the module as output by which one Hecke colour acts, at all labels of the
module, a chain on the curve with square roots of a line at its cuts is a point of the Hecke stack
with a square root of the line at the bundle before the modification and one at the modified bundle.

## Main definitions

* `LanglandsStatement.HeckeStackChains.rootedHeckeStack`: the Hecke stack with roots at both
  bundles.
* `LanglandsStatement.HeckeStackChains.toRootedHeckeStack`: the modification of a chain with roots.

## Main results

* `LanglandsStatement.HeckeStackChains.isEquivalence_toRootedHeckeStack`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke DerivedGeometry
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst)

namespace LanglandsStatement.HeckeStackChains

section Roots

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] (L : StackLine (bunStack X G))

/-- The Hecke stack with a square root of a line at the bundle before the modification and one at
the modified bundle. -/
abbrev rootedHeckeStack (ι : Type u) [Fintype ι] : ClassicalPrestack k :=
  fiberProduct ((fiberProductFst (heckeModified X G ι) (squareRootGerbeProj L)).comp
    (heckeSource X G ι)) (squareRootGerbeProj L)

variable {ρ : ModuleOperation.{u + 1}}

/-- The bundle under the root at a cut is that of the chain. -/
def rootFunctorProj (c : GlobalCut ρ) : (forgetCurveRoots L ρ).comp (cutFunctor c) ⟶
    (rootFunctor L c).comp (squareRootGerbeProj L) where
  app a := 𝟙 ((cutFunctor c).obj ((forgetCurveRoots L ρ).obj a))
  naturality _ _ φ := (Category.comp_id _).trans
    ((rootHom_point φ c).symm.trans (Category.id_comp _).symm)
  isHomLift' _ := IsHomLift.id rfl

/-- A family over a type with two elements, from its values. -/
theorem exists_family {α : Type*} {P : α → Type*} {s f : α} (h : ∀ D, D = s ∨ D = f)
    (hne : f ≠ s) (x : P s) (y : P f) : ∃ u : ∀ D, P D, u s = x ∧ u f = y := by
  classical
  exact ⟨fun D => if hD : D = s then hD ▸ x else (h D).resolve_left hD ▸ y, dif_pos rfl,
    dif_neg hne⟩

/-- The two cuts of an operation by which one colour acts differ. -/
theorem finish_ne_start (h : IsStep (allLabels ρ)) : finish ρ ≠ GlobalCut.start ρ := fun e => by
  obtain ⟨a, ha, -⟩ := h.exists_actingInputs
  have h₁ : a ∈ (finish ρ).1.inputs := ha.ge (Set.mem_singleton a)
  rw [e] at h₁
  exact h₁

variable {L}

/-- A chain with given roots at its cuts. -/
theorem exists_rooted (a : (curveFibre X G ρ).obj) (P : GlobalCut ρ → SquareRootPoint L)
    (hP : ∀ D, (P D).point = (cutFunctor D).obj a) :
    ∃ (b : (rootedCurveFibre L ρ).obj) (h : (forgetCurveRoots L ρ).obj b = a),
      ∀ D, ∃ m : P D ⟶ (rootFunctor L D).obj b,
        m.point = eqToHom (hP D) ≫ (cutFunctor D).map (eqToHom h.symm) := by
  have parts : ∀ (Q : SquareRootPoint L) (x : (bunStack X G).obj) (_ : Q.point = x),
      ∃ (N : ModuleCat.{u} ((bunStack X G).p.obj x))
        (hN : Module.Invertible ((bunStack X G).p.obj x) N)
        (sq : N →ₗ[(bunStack X G).p.obj x] N →ₗ[(bunStack X G).p.obj x] L.module x)
        (hs : Function.Surjective (TensorProduct.lift sq)), Q = ⟨x, N, hN, sq, hs⟩ := by
    rintro ⟨x, N, hN, sq, hs⟩ _ rfl
    exact ⟨N, hN, sq, hs, rfl⟩
  choose down hdown using exists_cutAt_eq a
  choose N hN sq hs hQ using fun c : GlobalCut a.1.operation =>
    parts (P (down c)) (a.1.cutBundle c.1 c.2) ((hP (down c)).trans
      (congrArg (fun c' : GlobalCut a.1.operation => a.1.cutBundle c'.1 c'.2) (hdown c)))
  let b : (rootedCurveFibre L ρ).obj := ⟨⟨a.1, N, hN, sq, hs⟩, a.2⟩
  refine ⟨b, rfl, fun D => ?_⟩
  have hD : down (cutAt a D) = D := by
    have := congrArg (GlobalCut.lift (eqToHom (operation_eq a).symm)) (hdown (cutAt a D))
    rwa [cutAt, cutAt, lift_lift, lift_lift, eqToHom_trans, eqToHom_refl, lift_id, lift_id] at this
  have e : P D = (rootFunctor L D).obj b := (congrArg P hD.symm).trans (hQ (cutAt a D))
  have key : ∀ {Q Q' : SquareRootPoint L} (e : Q = Q'),
      SquareRootPoint.Hom.point (eqToHom e) = eqToHom (congrArg SquareRootPoint.point e) := by
    rintro Q _ rfl
    rfl
  have h : eqToHom (hP D) ≫ (cutFunctor D).map (𝟙 a) = eqToHom (hP D) :=
    (congrArg (eqToHom (hP D) ≫ ·) ((cutFunctor D).map_id a)).trans (Category.comp_id _)
  exact ⟨eqToHom e, (key e).trans h.symm⟩

end Roots

section Equivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ρ : ModuleOperation.{u + 1}} (L : StackLine (bunStack X (hopfGroup k H)))
  (h : IsStep (allLabels ρ))

set_option maxHeartbeats 400000 in -- points of two fibre products
/-- **The modification of a chain with roots**, with the roots at the start and at the end. -/
def toRootedHeckeStack : (rootedCurveFibre L ρ).toBasedCategory ⥤ᵇ
    (rootedHeckeStack L (ULift.{u} (Fin ρ.tgt.size))).toBasedCategory :=
  pairLift (p := (fiberProductFst _ _).comp (heckeSource X (hopfGroup k H) _))
    (pairLift (p := heckeModified X (hopfGroup k H) _)
      ((forgetCurveRoots L ρ).comp (stepModification X H h)) (rootFunctor L (finish ρ))
      (rootFunctorProj L (finish ρ)))
    (rootFunctor L (GlobalCut.start ρ)) (rootFunctorProj L (GlobalCut.start ρ))

/-- It is faithful. -/
theorem faithful_toRootedHeckeStack : (toRootedHeckeStack L h).toFunctor.Faithful where
  map_injective {a b φ ψ} e := by
    have e₁ := congrArg ClassicalPrestack.FiberProductPoint.Hom.fst e
    refine hom_ext_rootHom ((faithful_modification (start_le_offNode _) h.finish_le_offNode
      subset_rfl).map_injective (congrArg ClassicalPrestack.FiberProductPoint.Hom.fst e₁))
      fun D => ?_
    rcases h.eq_start_or_eq_finish D with rfl | rfl
    exacts [congrArg ClassicalPrestack.FiberProductPoint.Hom.snd e,
      congrArg ClassicalPrestack.FiberProductPoint.Hom.snd e₁]

set_option maxHeartbeats 400000 in -- morphisms of two fibre products
/-- It is full. -/
theorem full_toRootedHeckeStack : (toRootedHeckeStack L h).toFunctor.Full where
  map_surjective {a b} m := by
    let a' := (forgetCurveRoots L ρ).obj a
    let b' := (forgetCurveRoots L ρ).obj b
    let m₂ : (stepModification X H h).obj a' ⟶ (stepModification X H h).obj b' := m.fst.fst
    let m₁ : (rootFunctor L (finish ρ)).obj a ⟶ (rootFunctor L (finish ρ)).obj b := m.fst.snd
    let m₀ : (rootFunctor L (GlobalCut.start ρ)).obj a ⟶
      (rootFunctor L (GlobalCut.start ρ)).obj b := m.snd
    have h₁ : SquareRootPoint.Hom.point m₁ = (heckeModified X (hopfGroup k H) _).map m₂ :=
      ((Category.comp_id _).symm.trans (m.fst.w.trans (Category.id_comp _))).symm
    have h₀ : SquareRootPoint.Hom.point m₀ = (heckeSource X (hopfGroup k H) _).map m₂ :=
      ((Category.comp_id _).symm.trans (m.w.trans (Category.id_comp _))).symm
    obtain ⟨φ, hφ⟩ := exists_map_stepModification_eq h m₂ fun j => HeckePoint.Hom.points_eq m₂ ⟨j⟩
    obtain ⟨u, hu₀, hu₁⟩ := exists_family (P := fun D =>
      a.1.rootPoint (cutAt a' D) ⟶ b.1.rootPoint (cutAt b' D)) h.eq_start_or_eq_finish
      (finish_ne_start h) m₀ m₁
    have hu : ∀ D, (u D).point = (cutFunctor D).map φ := fun D => by
      rcases h.eq_start_or_eq_finish D with rfl | rfl
      · rw [hu₀]
        exact h₀.trans (congrArg (heckeSource X (hopfGroup k H) _).map hφ.symm)
      · rw [hu₁]
        exact h₁.trans (congrArg (heckeModified X (hopfGroup k H) _).map hφ.symm)
    obtain ⟨χ, hχ, hχ'⟩ := exists_rootHom_eq φ u hu
    exact ⟨χ, ClassicalPrestack.FiberProductPoint.Hom.ext
      (ClassicalPrestack.FiberProductPoint.Hom.ext
        ((congrArg (stepModification X H h).map hχ).trans hφ) ((hχ' _).trans hu₁))
        ((hχ' _).trans hu₀)⟩

/-- Every point of the Hecke stack with roots at both bundles is that of a chain with roots. -/
theorem essSurj_toRootedHeckeStack : (toRootedHeckeStack L h).toFunctor.EssSurj where
  mem_essImage w := by
    obtain ⟨⟨⟨R, x, S, Q, β⟩, δ, i₁, h₁⟩, γ, i₀, h₀⟩ := w
    obtain ⟨a, g, hg, -⟩ := exists_hom_stepModification h (fun i => x ⟨i⟩) β
    have := LanglandsTheory.BunPicard.isIso_of_isHomLift_id _ g (R := R)
    let s₀ : (γ : SquareRootPoint L).point ⟶ (cutFunctor (GlobalCut.start ρ)).obj a :=
      i₀.inv ≫ (heckeSource X (hopfGroup k H) _).map g
    let s₁ : (δ : SquareRootPoint L).point ⟶ (cutFunctor (finish ρ)).obj a :=
      i₁.inv ≫ (heckeModified X (hopfGroup k H) _).map g
    obtain ⟨N₀, hN₀, sq₀, hs₀, m₀, hm₀⟩ := exists_squareRootPoint_push γ s₀
    obtain ⟨N₁, hN₁, sq₁, hs₁, m₁, hm₁⟩ := exists_squareRootPoint_push δ s₁
    obtain ⟨P, hP₀, hP₁⟩ := exists_family
      (P := fun D => { Q : SquareRootPoint L // Q.point = (cutFunctor D).obj a })
      h.eq_start_or_eq_finish (finish_ne_start h) ⟨⟨_, N₀, hN₀, sq₀, hs₀⟩, rfl⟩
      ⟨⟨_, N₁, hN₁, sq₁, hs₁⟩, rfl⟩
    obtain ⟨b, rfl, hb⟩ := exists_rooted a (fun D => (P D).1) fun D => (P D).2
    have root : ∀ (D : GlobalCut ρ) (Q : { Q : SquareRootPoint L //
        Q.point = (cutFunctor D).obj ((forgetCurveRoots L ρ).obj b) }) (_ : P D = Q),
        ∃ m : Q.1 ⟶ (rootFunctor L D).obj b, m.point = eqToHom Q.2 := by
      rintro D _ rfl
      obtain ⟨m, hm⟩ := hb D
      exact ⟨m, hm.trans ((congrArg (eqToHom (P D).2 ≫ ·) ((cutFunctor D).map_id _)).trans
        (Category.comp_id _))⟩
    obtain ⟨n₀, hn₀⟩ := root _ _ hP₀
    obtain ⟨n₁, hn₁⟩ := root _ _ hP₁
    have e₀ : SquareRootPoint.Hom.point (m₀ ≫ n₀) = s₀ :=
      (congrArg₂ (· ≫ ·) hm₀ hn₀).trans (Category.comp_id _)
    have e₁ : SquareRootPoint.Hom.point (m₁ ≫ n₁) = s₁ :=
      (congrArg₂ (· ≫ ·) hm₁ hn₁).trans (Category.comp_id _)
    let Y := rootedHeckeStack L (ULift.{u} (Fin ρ.tgt.size))
    let μ : (⟨⟨⟨R, x, S, Q, β⟩, δ, i₁, h₁⟩, γ, i₀, h₀⟩ : Y.obj) ⟶ (toRootedHeckeStack L h).obj b :=
      ⟨⟨g, m₁ ≫ n₁, (Category.comp_id _).trans ((Iso.hom_inv_id_assoc i₁ _).symm.trans
        (congrArg (i₁.hom ≫ ·) e₁.symm))⟩, m₀ ≫ n₀, (Category.comp_id _).trans
          ((Iso.hom_inv_id_assoc i₀ _).symm.trans (congrArg (i₀.hom ≫ ·) e₀.symm))⟩
    have := Y.isStronglyCocartesian μ
    have : IsIso (Y.p.map μ) :=
      inferInstanceAs (IsIso ((heckeStack X (hopfGroup k H) _).p.map g))
    have := Functor.IsStronglyCocartesian.isIso_of_base_isIso Y.p (Y.p.map μ) μ
    exact ⟨b, ⟨(@asIso _ _ _ _ μ this).symm⟩⟩

/-- **Chains with roots by which one Hecke colour acts at all labels are the Hecke stack with roots
at both bundles.** -/
theorem isEquivalence_toRootedHeckeStack : (toRootedHeckeStack L h).toFunctor.IsEquivalence where
  faithful := faithful_toRootedHeckeStack L h
  full := full_toRootedHeckeStack L h
  essSurj := essSurj_toRootedHeckeStack L h

end Equivalence

end LanglandsStatement.HeckeStackChains

end
