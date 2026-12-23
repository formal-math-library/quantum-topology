import Canon.Lemmas.LanglandsStatement.HeckeStackChains.InTurn
import Canon.Lemmas.LanglandsStatement.HeckeStackRoots

/-!
# The chains with roots by which two Hecke colours act in turn

Over an operation with the module as output by which two Hecke colours act in turn, a chain on the
curve with square roots of a line at its cuts is a pair of points of the Hecke stacks with roots at
both bundles, of which the second starts from the bundle and the root where the first ends.

## Main results

* `LanglandsStatement.HeckeStackChains.exists_isEquivalence_lifts`: a fibre product of stacks with
  lifts of three images.
* `LanglandsStatement.HeckeStackChains.exists_isEquivalence_rootedPairs`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory.Hecke LanglandsTheory.BunPicard DerivedGeometry
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd
  FiberProductPoint)

namespace LanglandsStatement.HeckeStackChains

section Lifts

variable {k : Type u} [CommRing k] {V C Y Z B Q : ClassicalPrestack k}

section

variable (s t : Y.toBasedCategory ⥤ᵇ B.toBasedCategory)
  (π : Q.toBasedCategory ⥤ᵇ B.toBasedCategory)

/-- The points of a stack with lifts of two images. -/
abbrev withLifts : ClassicalPrestack k :=
  fiberProduct ((fiberProductFst t π).comp s) π

/-- The lift of the first image. -/
abbrev firstLift : (withLifts s t π).toBasedCategory ⥤ᵇ Q.toBasedCategory :=
  fiberProductSnd _ _

/-- The lift of the second image. -/
abbrev secondLift : (withLifts s t π).toBasedCategory ⥤ᵇ Q.toBasedCategory :=
  (fiberProductFst ((fiberProductFst t π).comp s) π).comp (fiberProductSnd t π)

end

/-- Squares along isomorphisms of their first two corners. -/
theorem comp_inv_comp_eq_iff {𝒞 : Type*} [Category 𝒞] {x x' y y' z z' : 𝒞} (i : x ≅ y)
    (j : x' ≅ y') {f : x ⟶ x'} {g : y ⟶ y'} {a : x ⟶ z} {b : x' ⟶ z'} {r : z ⟶ z'} (hb : IsIso b)
    (h : f ≫ b = a ≫ r) : g ≫ j.inv ≫ b = (i.inv ≫ a) ≫ r ↔ f ≫ j.hom = i.hom ≫ g := by
  rw [Category.assoc, ← h, ← Category.assoc g, ← Category.assoc i.inv, cancel_mono,
    Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, eq_comm]

/-- A square from its last side. -/
theorem comp_eq_of_eq {𝒞 : Type*} [Category 𝒞] {x x' y z : 𝒞} (i : x ≅ y) {g : x ⟶ x'}
    {e : x' ⟶ x'} (he : e = 𝟙 x') {a : x' ⟶ z} {m : y ⟶ z} (h : m = (i.inv ≫ g) ≫ e ≫ a) :
    g ≫ a = i.hom ≫ m := by
  simp [h, he]

variable {s t : Y.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {s' t' : Z.toBasedCategory ⥤ᵇ B.toBasedCategory} {π : Q.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {F : C.toBasedCategory ⥤ᵇ (fiberProduct t s').toBasedCategory}
  {U : V.toBasedCategory ⥤ᵇ C.toBasedCategory} {R₀ R₁ R₂ : V.toBasedCategory ⥤ᵇ Q.toBasedCategory}

/-- The lift of the image that two points have in common, over the image of the second. -/
def liftOfSecond (α : U.comp (F.comp ((fiberProductFst t s').comp t)) ⟶ R₁.comp π) :
    U.comp (F.comp ((fiberProductSnd t s').comp s')) ⟶ R₁.comp π where
  app v := (F.obj (U.obj v)).iso.inv ≫ α.app v
  naturality {a b} f := (comp_inv_comp_eq_iff (F.obj (U.obj a)).iso (F.obj (U.obj b)).iso
    (@isIso_of_isHomLift_id _ _ B (V.p.obj b) _ _ (α.app b) (α.isHomLift' b)) (α.naturality f)).2
      (F.map (U.map f)).w
  isHomLift' v := by
    have h : B.p.IsHomLift (𝟙 (V.p.obj v)) (F.obj (U.obj v)).iso.hom :=
      (F.w_obj (U.obj v)).trans (U.w_obj v) ▸ (F.obj (U.obj v)).isHomLift
    exact @IsHomLift.comp_of_lift_id _ _ _ _ B.p (V.p.obj v) _ _ _ _ _
      (IsHomLift.lift_id_inv B.p (V.p.obj v) (F.obj (U.obj v)).iso) (α.isHomLift' v)

/-- **Lifts of three images.**  Let the points of a stack be pairs with an image in common.  A stack
over it, in which the points and the morphisms have lifts of the three images and are given by them,
is the fibre product of the two stacks with lifts over that of the lifts. -/
theorem exists_isEquivalence_lifts (hF : F.toFunctor.IsEquivalence)
    {p q r : C.toBasedCategory ⥤ᵇ B.toBasedCategory}
    (hp : F.comp ((fiberProductFst t s').comp s) = p)
    (hq : F.comp ((fiberProductFst t s').comp t) = q)
    (hr : F.comp ((fiberProductSnd t s').comp t') = r) (α₀ : U.comp p ⟶ R₀.comp π)
    (α₁ : U.comp q ⟶ R₁.comp π) (α₂ : U.comp r ⟶ R₂.comp π)
    (hext : ∀ {a b : V.obj} {φ ψ : a ⟶ b}, U.map φ = U.map ψ → R₀.map φ = R₀.map ψ →
      R₁.map φ = R₁.map ψ → R₂.map φ = R₂.map ψ → φ = ψ)
    (hmap : ∀ {a b : V.obj} (φ : U.obj a ⟶ U.obj b) (m₀ : R₀.obj a ⟶ R₀.obj b)
      (m₁ : R₁.obj a ⟶ R₁.obj b) (m₂ : R₂.obj a ⟶ R₂.obj b),
      p.map φ ≫ α₀.app b = α₀.app a ≫ π.map m₀ → q.map φ ≫ α₁.app b = α₁.app a ≫ π.map m₁ →
        r.map φ ≫ α₂.app b = α₂.app a ≫ π.map m₂ →
          ∃ χ : a ⟶ b, U.map χ = φ ∧ R₀.map χ = m₀ ∧ R₁.map χ = m₁ ∧ R₂.map χ = m₂)
    (hobj : ∀ (x : C.obj) (y₀ y₁ y₂ : Q.obj) (s₀ : π.obj y₀ ⟶ p.obj x) (s₁ : π.obj y₁ ⟶ q.obj x)
      (s₂ : π.obj y₂ ⟶ r.obj x), ∃ (a : V.obj) (h : U.obj a = x) (m₀ : y₀ ⟶ R₀.obj a)
        (m₁ : y₁ ⟶ R₁.obj a) (m₂ : y₂ ⟶ R₂.obj a),
        π.map m₀ = s₀ ≫ p.map (eqToHom h.symm) ≫ α₀.app a ∧
          π.map m₁ = s₁ ≫ q.map (eqToHom h.symm) ≫ α₁.app a ∧
            π.map m₂ = s₂ ≫ r.map (eqToHom h.symm) ≫ α₂.app a) :
    ∃ G : V.toBasedCategory ⥤ᵇ
        (fiberProduct (secondLift s t π) (firstLift s' t' π)).toBasedCategory,
      G.toFunctor.IsEquivalence := by
  subst hp hq hr
  let G : V.toBasedCategory ⥤ᵇ
      (fiberProduct (secondLift s t π) (firstLift s' t' π)).toBasedCategory :=
    pairLift (pairLift (p := (fiberProductFst t π).comp s)
        (pairLift (U.comp (F.comp (fiberProductFst t s'))) R₁ α₁) R₀ α₀)
      (pairLift (p := (fiberProductFst t' π).comp s')
        (pairLift (U.comp (F.comp (fiberProductSnd t s'))) R₂ α₂) R₁ (liftOfSecond α₁)) (𝟙 R₁)
  have hα (v : V.obj) : IsIso (α₁.app v) :=
    @isIso_of_isHomLift_id _ _ B (V.p.obj v) _ _ (α₁.app v) (α₁.isHomLift' v)
  refine ⟨G, ⟨fun {a b φ ψ} e => ?_⟩, ⟨fun {a b} m => ?_⟩, ⟨fun w => ?_⟩⟩
  · have e₁ := congrArg FiberProductPoint.Hom.fst e
    have e₂ := congrArg FiberProductPoint.Hom.snd e
    have e₃ := congrArg FiberProductPoint.Hom.fst e₁
    have e₄ := congrArg FiberProductPoint.Hom.fst e₂
    have e₅ := congrArg FiberProductPoint.Hom.fst e₃
    have e₆ := congrArg FiberProductPoint.Hom.fst e₄
    exact hext (F.toFunctor.map_injective (FiberProductPoint.Hom.ext e₅ e₆))
      (congrArg FiberProductPoint.Hom.snd e₁) (congrArg FiberProductPoint.Hom.snd e₃)
      (congrArg FiberProductPoint.Hom.snd e₄)
  · have hr : m.fst.fst.snd = m.snd.snd :=
      (Category.comp_id _).symm.trans (m.w.trans (Category.id_comp _))
    have hw := (comp_inv_comp_eq_iff (F.obj (U.obj a)).iso (F.obj (U.obj b)).iso (hα b)
      m.fst.fst.w).1 (m.snd.w.trans
        (congrArg (fun f => ((F.obj (U.obj a)).iso.inv ≫ α₁.app a) ≫ π.map f) hr.symm))
    obtain ⟨φ, hφ⟩ := F.toFunctor.map_surjective
      (show F.obj (U.obj a) ⟶ F.obj (U.obj b) from ⟨m.fst.fst.fst, m.snd.fst.fst, hw⟩)
    have e₁ := congrArg FiberProductPoint.Hom.fst hφ
    have e₂ := congrArg FiberProductPoint.Hom.snd hφ
    obtain ⟨χ, rfl, h₀, h₁, h₂⟩ := hmap φ m.fst.snd m.fst.fst.snd m.snd.fst.snd
      ((congrArg (fun f => s.map f ≫ α₀.app b) e₁).trans m.fst.w)
      ((congrArg (fun f => t.map f ≫ α₁.app b) e₁).trans m.fst.fst.w)
      ((congrArg (fun f => t'.map f ≫ α₂.app b) e₂).trans m.snd.fst.w)
    exact ⟨χ, FiberProductPoint.Hom.ext
      (FiberProductPoint.Hom.ext (FiberProductPoint.Hom.ext e₁ h₁) h₀)
      (FiberProductPoint.Hom.ext (FiberProductPoint.Hom.ext e₂ h₂) (h₁.trans hr))⟩
  · have hz : Z.p.obj w.snd.fst.fst = Y.p.obj w.fst.fst.fst := w.base_eq
    obtain ⟨⟨⟨y, y₁, i₁, h₁⟩, y₀, i₀, h₀⟩, ⟨⟨z, y₂, i₂, h₂⟩, y₁', i₁', h₁'⟩, j, hj⟩ := w
    -- The pair under the point.
    let e : t.obj y ≅ s'.obj z := i₁ ≪≫ π.toFunctor.mapIso j ≪≫ i₁'.symm
    have he : B.p.IsHomLift (𝟙 (Y.p.obj y)) e.hom := by
      have k₁ : B.p.IsHomLift (𝟙 (Y.p.obj y)) i₁'.hom := hz ▸ h₁'
      have k₂ : B.p.IsHomLift (𝟙 (Y.p.obj y)) (π.map j.hom) := (π.isHomLift_iff _ _).2 hj
      exact @IsHomLift.comp_of_lift_id _ _ _ _ B.p (Y.p.obj y) _ _ _ _ _ h₁
        (@IsHomLift.comp_of_lift_id _ _ _ _ B.p (Y.p.obj y) _ _ _ _ _ k₂
          (IsHomLift.lift_id_inv B.p (Y.p.obj y) i₁'))
    obtain ⟨c, ⟨g⟩⟩ := hF.essSurj.mem_essImage ⟨y, z, e, he⟩
    let gy : y ⟶ (F.obj c).fst := g.inv.fst
    let gz : z ⟶ (F.obj c).snd := g.inv.snd
    obtain ⟨a, rfl, m₀, m₁, m₂, e₀, e₁, e₂⟩ := hobj c y₀ y₁ y₂ (i₀.inv ≫ s.map gy)
      (i₁.inv ≫ t.map gy) (i₂.inv ≫ t'.map gz)
    have k₀ := comp_eq_of_eq i₀ ((F.comp ((fiberProductFst t s').comp s)).map_id _) e₀
    have k₁ := comp_eq_of_eq i₁ ((F.comp ((fiberProductFst t s').comp t)).map_id _) e₁
    have k₂ := comp_eq_of_eq i₂ ((F.comp ((fiberProductSnd t s').comp t')).map_id _) e₂
    have k₃ : s'.map gz ≫ (F.obj (U.obj a)).iso.inv ≫ α₁.app a = i₁'.hom ≫ π.map (j.inv ≫ m₁) :=
      ((comp_inv_comp_eq_iff e (F.obj (U.obj a)).iso (hα a) k₁).2 g.inv.w).trans
        ((congrArg (· ≫ π.map m₁) ((Iso.comp_inv_eq i₁).1 rfl).symm).trans
          ((Category.assoc _ _ _).trans (congrArg (i₁'.hom ≫ ·) (π.map_comp _ _).symm)))
    let T := fiberProduct (secondLift s t π) (firstLift s' t' π)
    let μ : (⟨⟨⟨y, y₁, i₁, h₁⟩, y₀, i₀, h₀⟩, ⟨⟨z, y₂, i₂, h₂⟩, y₁', i₁', h₁'⟩, j, hj⟩ : T.obj) ⟶
        G.obj a :=
      ⟨⟨⟨gy, m₁, k₁⟩, m₀, k₀⟩, ⟨⟨gz, m₂, k₂⟩, j.inv ≫ m₁, k₃⟩,
        (Category.comp_id _).trans (Iso.hom_inv_id_assoc j m₁).symm⟩
    have := T.isStronglyCocartesian μ
    have : IsIso (T.p.map μ) :=
      @Functor.map_isIso _ _ _ _ _ _ (fiberProduct t s').p g.inv (Iso.isIso_inv g)
    have := Functor.IsStronglyCocartesian.isIso_of_base_isIso T.p (T.p.map μ) μ
    exact ⟨a, ⟨(@asIso _ _ _ _ μ this).symm⟩⟩

end Lifts

section Roots

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}
  {ρ : ModuleOperation.{u + 1}}

/-- A chain with given roots over its bundles at the cuts. -/
theorem exists_rooted_of_hom (x : (curveFibre X G ρ).obj)
    (P : ∀ D : GlobalCut ρ, Σ Q : SquareRootPoint L, Q.point ⟶ (cutFunctor D).obj x) :
    ∃ (y : (rootedCurveFibre L ρ).obj) (h : (forgetCurveRoots L ρ).obj y = x),
      ∀ D, ∃ m : (P D).1 ⟶ (rootFunctor L D).obj y,
        m.point = (P D).2 ≫ (cutFunctor D).map (eqToHom h.symm) := by
  choose N hN sq hs m hm using fun D => exists_squareRootPoint_push (P D).1 (P D).2
  obtain ⟨y, rfl, hy⟩ := exists_rooted x (fun D => ⟨_, N D, hN D, sq D, hs D⟩) fun _ => rfl
  refine ⟨y, rfl, fun D => ?_⟩
  obtain ⟨n, hn⟩ := hy D
  exact ⟨m D ≫ n, congrArg₂ (· ≫ ·) (hm D) (hn.trans (Category.id_comp _))⟩

/-- A family over three elements, from its values. -/
theorem exists_family_of_three {α : Type*} {P : α → Type*} {a b c : α}
    (h : ∀ D, D = a ∨ D = b ∨ D = c) (hba : b ≠ a) (hca : c ≠ a) (hcb : c ≠ b) (x : P a) (y : P b)
    (z : P c) : ∃ u : ∀ D, P D, u a = x ∧ u b = y ∧ u c = z := by
  classical
  exact ⟨fun D => if hD : D = a then hD ▸ x else if hD' : D = b then hD' ▸ y else
    (((h D).resolve_left hD).resolve_left hD') ▸ z, dif_pos rfl, (dif_neg hba).trans (dif_pos rfl),
    (dif_neg hca).trans (dif_neg hcb)⟩

end Roots

section Equivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (L : StackLine (bunStack X (hopfGroup k H))) {ρ : ModuleOperation.{u + 1}} {ι ι' : Type u}
  [Fintype ι] [Fintype ι'] {l : ι → Fin ρ.tgt.size} {l' : ι' → Fin ρ.tgt.size}

/-- **The chains with roots by which two Hecke colours act in turn** are the fibre product of two
Hecke stacks with roots, over the stack of bundles with a root. -/
theorem exists_isEquivalence_rootedPairs (h : IsPairOfSteps l l')
    (hl : Function.Bijective (Sum.elim l l')) :
    ∃ F : (rootedCurveFibre L ρ).toBasedCategory ⥤ᵇ (fiberProduct
        (secondLift (heckeSource X (hopfGroup k H) ι) (heckeModified X (hopfGroup k H) ι)
          (squareRootGerbeProj L))
        (firstLift (heckeSource X (hopfGroup k H) ι') (heckeModified X (hopfGroup k H) ι')
          (squareRootGerbeProj L))).toBasedCategory, F.toFunctor.IsEquivalence := by
  have hF : (toPair X H h).toFunctor.IsEquivalence :=
    { faithful := faithful_toPair h
      full := full_toPair h fun j => by
        obtain ⟨i | i, rfl⟩ := hl.2 j
        exacts [Or.inl ⟨i, rfl⟩, Or.inr ⟨i, rfl⟩]
      essSurj := essSurj_toPair h hl }
  obtain ⟨a, b, hab, hact, -, -⟩ := h.exists_actingInputs
  have ha : a ∈ (finish ρ).1.inputs := hact.ge (Or.inl rfl)
  have hb : b ∈ (finish ρ).1.inputs := hact.ge (Or.inr rfl)
  have hba : beforeLast ρ ≠ GlobalCut.start ρ := fun e =>
    (congrArg (fun c : GlobalCut ρ => a ∈ c.1.inputs) e).mp ⟨b, hab⟩
  have hca : finish ρ ≠ GlobalCut.start ρ := fun e =>
    (congrArg (fun c : GlobalCut ρ => a ∈ c.1.inputs) e).mp ha
  have hcb : finish ρ ≠ beforeLast ρ := fun e => ρ.hom.before_irrefl b
    ((inputs_beforeLast hab hact).le (e ▸ hb) ▸ hab)
  refine exists_isEquivalence_lifts hF (p := cutFunctor (GlobalCut.start ρ))
    (q := cutFunctor (beforeLast ρ)) (r := cutFunctor (finish ρ)) rfl rfl rfl (rootFunctorProj L _)
    (rootFunctorProj L _) (rootFunctorProj L _) (fun e e₀ e₁ e₂ => hom_ext_rootHom e fun D => ?_)
      (fun {x y} φ m₀ m₁ m₂ w₀ w₁ w₂ => ?_) fun x y₀ y₁ y₂ s₀ s₁ s₂ => ?_
  · rcases h.eq_start_or D with rfl | rfl | rfl
    exacts [e₀, e₁, e₂]
  · obtain ⟨u, rfl, rfl, rfl⟩ := exists_family_of_three (P := fun D =>
      (rootFunctor L D).obj x ⟶ (rootFunctor L D).obj y) h.eq_start_or hba hca hcb m₀ m₁ m₂
    have hu : ∀ D, (u D).point = (cutFunctor D).map φ := fun D => by
      rcases h.eq_start_or D with rfl | rfl | rfl
      exacts [((Category.comp_id _).symm.trans (w₀.trans (Category.id_comp _))).symm,
        ((Category.comp_id _).symm.trans (w₁.trans (Category.id_comp _))).symm,
        ((Category.comp_id _).symm.trans (w₂.trans (Category.id_comp _))).symm]
    obtain ⟨χ, hχ, hχ'⟩ := exists_rootHom_eq φ u hu
    exact ⟨χ, hχ, hχ' _, hχ' _, hχ' _⟩
  · obtain ⟨P, h₀, h₁, h₂⟩ := exists_family_of_three (P := fun D =>
      Σ Q : SquareRootPoint L, Q.point ⟶ (cutFunctor D).obj x) h.eq_start_or hba hca hcb ⟨y₀, s₀⟩
        ⟨y₁, s₁⟩ ⟨y₂, s₂⟩
    obtain ⟨v, rfl, hv⟩ := exists_rooted_of_hom x P
    have key : ∀ (D : GlobalCut ρ) (Q : Σ Q : SquareRootPoint L, Q.point ⟶ (cutFunctor D).obj
        ((forgetCurveRoots L ρ).obj v)) (_ : P D = Q), ∃ m : Q.1 ⟶ (rootFunctor L D).obj v,
          m.point = Q.2 ≫ (cutFunctor D).map (𝟙 _) ≫ 𝟙 _ := by
      rintro D _ rfl
      obtain ⟨m, hm⟩ := hv D
      exact ⟨m, hm.trans (congrArg ((P D).2 ≫ ·) (Category.comp_id _).symm)⟩
    obtain ⟨m₀, e₀⟩ := key _ _ h₀
    obtain ⟨m₁, e₁⟩ := key _ _ h₁
    obtain ⟨m₂, e₂⟩ := key _ _ h₂
    exact ⟨v, rfl, m₀, m₁, m₂, e₀, e₁, e₂⟩

end Equivalence

end LanglandsStatement.HeckeStackChains

end
