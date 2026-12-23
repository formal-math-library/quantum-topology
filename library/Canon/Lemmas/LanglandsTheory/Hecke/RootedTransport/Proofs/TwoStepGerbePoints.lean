import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamEquivalence
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyFibration
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.TwoStepGerbe
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.StepSolutions

/-!
# The slice of two steps with roots has the crystals of the gerbe of the first step

Every root of the first step at a point of the slice of chains is that of a point of the slice of
chains with roots over the same algebra.  So the roots of the first step give equivalences over
every algebra, hence an equivalence of crystals.

## Main results

* `LanglandsTheory.Hecke.exists_hom_firstRootGerbe`
* `LanglandsTheory.Hecke.isEquivalence_inducedFunctor_firstRootGerbe`
* `LanglandsTheory.Hecke.isEquivalence_dmodPullback_firstRootGerbe`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  DerivedGeometry DerivedGeometry.ClassicalPrestack
open scoped TensorProduct

namespace LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hinv : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet A.operation),
    Module.Invertible A.algebra (A.RunDet D))
  (hpush : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E,
      Submodule.span B.algebra (Set.range p) = ⊤ ∧
        ∀ x y, ChainPoint.IsRunPushed f h x y ↔ y = p x)

/-- The prescribed relative determinants span. -/
theorem span_transferDet {c c' : ChainPoint.{u, u + 1} X (hopfGroup k H)} (t : c ⟶ c')
    [IsIso (ChainPoint.Hom.map t)] {v : RootedChainPoint.{u, u + 1} k H X} (μ : v.chain ⟶ c')
    (p : RootSet c'.operation) :
    Submodule.span c.algebra (Set.range (transferDet hinv hpush t μ p)) = ⊤ := by
  have := hinv c (RootSet.comap (ChainPoint.Hom.operation t) p)
  have := hinv c' p
  obtain ⟨g, hg, -⟩ := exists_inverse_of_span
    (τ := (inv (ChainPoint.Hom.map t)).hom.toRingHom)
    (fun r => congrArg (fun e : c.algebra ⟶ c.algebra => e.hom r)
      (IsIso.hom_inv_id (ChainPoint.Hom.map t)))
    (fun s => congrArg (fun e : c'.algebra ⟶ c'.algebra => e.hom s)
      (IsIso.inv_hom_id (ChainPoint.Hom.map t)))
    (span_runPush @hpush t (RootSet.isComap_comap _ p))
  rw [show Set.range (transferDet hinv hpush t μ p) =
      Set.range (fun z => g (runPush hpush μ (RootSet.isComap_comap _ p) z)) from
    congrArg Set.range (funext fun z => ((congrArg g (runPush_transferDet hinv @hpush t μ p z)).symm
      |>.trans (hg _)).symm)]
  exact span_range_comp (f := (runPush hpush μ (RootSet.isComap_comap _ p)).toAddMonoidHom)
    (span_runPush @hpush μ _) (g := g.toAddMonoidHom) (fun r z => g.map_smulₛₗ r z)
    (top_unique fun z _ => Submodule.subset_span ⟨_, hg z⟩)

variable
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)
  (hC : ∀ (a : ChainPoint.{u, u + 1} X (hopfGroup k H)) {d : OperationWithAlgebra k}
    (f : (chainBase k H X).obj a ⟶ d),
    ∃ (b : ChainPoint.{u, u + 1} X (hopfGroup k H)) (φ : a ⟶ b),
      (chainBase k H X).IsHomLift f φ)
  (hC' : ∀ {a b c : ChainPoint.{u, u + 1} X (hopfGroup k H)} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (chainBase k H X).obj b ⟶ (chainBase k H X).obj c),
    (chainBase k H X).map φ ≫ w = (chainBase k H X).map g →
      ∃! χ : b ⟶ c, (chainBase k H X).map χ = w ∧ φ ≫ χ = g)
  (hmul : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet A.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃),
    ∃ m : A.RunDet D₁ ⊗[A.algebra] A.RunDet D₂ →ₗ[A.algebra] A.RunDet D₃,
      Function.Bijective m ∧ ∀ x₁ x₂ x₃, A.IsRunComposite h x₁ x₂ x₃ ↔ x₃ = m (x₁ ⊗ₜ x₂))
  (hcomp : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D₁ D₂ D₃ : RootSet A.operation} {E₁ E₂ E₃ : RootSet B.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {x₁ x₂ x₃ y₁ y₂ y₃},
    ChainPoint.IsRunPushed f h₁ x₁ y₁ → ChainPoint.IsRunPushed f h₂ x₂ y₂ →
      ChainPoint.IsRunPushed f h₃ x₃ y₃ → A.IsRunComposite h x₁ x₂ x₃ →
        B.IsRunComposite h' y₁ y₂ y₃)
  {ρ σ : FactorisationOperation.{u + 1}} (f : ρ ⟶ σ) {D₁ D₂ D₃ : RootSet ρ} {E : RootSet σ}
  (hD : RootSet.IsSplit D₁ D₂ D₃) (hall : ∀ D, D = D₁ ∨ D = D₂ ∨ D = D₃)
  (honly : ∀ {a b c : RootSet ρ}, RootSet.IsSplit a b c → a = D₁ ∧ b = D₂ ∧ c = D₃)
  (hE : RootSet.IsComap f D₃ E) (hone : ∀ p : RootSet σ, p = E)
  (v : RootedFibre k H X σ)

include hD hall honly hE hone hmul hcomp in
/-- **Every root of the first step is that of a point of the slice** over the same algebra. -/
theorem exists_hom_firstRootGerbe
    {y : (sliceTotal (operationTransport (chainBase k H X) hC hC' f) (forgetObj v)).obj}
    (R : RootAt (runLineOn hinv hpush hC hC' f (forgetObj v) D₁) y) :
    ∃ (w : (sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR' f) v).obj)
      (φ : (R.point : (squareRootGerbe (runLineOn hinv hpush hC hC' f (forgetObj v) D₁)).obj) ⟶
        (firstRootGerbe hinv hpush hR hR' hC hC' f v D₁).obj w)
      (h : (squareRootGerbe (runLineOn hinv hpush hC hC' f (forgetObj v) D₁)).p.obj R.point =
        (squareRootGerbe (runLineOn hinv hpush hC hC' f (forgetObj v) D₁)).p.obj
          ((firstRootGerbe hinv hpush hR hR' hC hC' f v D₁).obj w)),
      (squareRootGerbe (runLineOn hinv hpush hC hC' f (forgetObj v) D₁)).p.map φ = eqToHom h := by
  obtain ⟨⟨c, hc⟩, μ⟩ := y
  subst hc
  let t : c ⟶ (transportObj (chainBase k H X) hC f (selfFibre c)).1 :=
    transportHom (chainBase k H X) hC f (selfFibre c)
  let μ₁ : v.1.chain ⟶ (transportObj (chainBase k H X) hC f (selfFibre c)).1 := μ.1
  have : IsIso (ChainPoint.Hom.map t) := isIso_map_transportHom hC f
  have : IsIso (ChainPoint.Hom.operation μ₁) := isIso_operation μ
  let F := runAt (transportObj (chainBase k H X) hC f (selfFibre c)) E
  have hb : RootSet.comap (ChainPoint.Hom.operation t) F = D₃ :=
    (isComap_cast hE rfl (transportObj (chainBase k H X) hC f (selfFibre c)).2
      (congrArg Prod.fst (map_transportHom (chainBase k H X) hC f (selfFibre c)))).eq_comap.symm
  have hone' := eq_runAt_of_forall (transportObj (chainBase k H X) hC f (selfFibre c)) hone
  have := finite_rootSet (transportObj (chainBase k H X) hC f (selfFibre c)).1.operation
  let M : ModuleCat.{u} c.algebra := rootModule hC hC'
    (hspan := fun {_ _} g {_ _} h => span_runPush @hpush g h)
    (hid := fun {_ _} h x => runPush_id @hpush h x)
    (hcomp' := fun {_ _ _} _ g' {_ _ _} _ h' h'' x => (runPush_comp @hpush g' h' rfl h'' x).symm) R
  let pairing : M →ₗ[c.algebra] M →ₗ[c.algebra] c.RunDet D₁ := rootPairing hC hC'
    (hspan := fun {_ _} g {_ _} h => span_runPush @hpush g h)
    (hid := fun {_ _} h x => runPush_id @hpush h x)
    (hcomp' := fun {_ _ _} _ g' {_ _ _} _ h' h'' x => (runPush_comp @hpush g' h' rfl h'' x).symm) R
  have hsurj : Function.Surjective (TensorProduct.lift pairing) := surjective_rootPairing hC @hC'
    (hspan := fun {_ _} g {_ _} h => span_runPush @hpush g h)
    (hid := fun {_ _} h x => runPush_id @hpush h x)
    (hcomp' := fun {_ _ _} _ g' {_ _ _} _ h' h'' x => (runPush_comp @hpush g' h' rfl h'' x).symm) R
  have : Module.Invertible c.algebra M := invertible_rootModule hC @hC'
    (hspan := fun {_ _} g {_ _} h => span_runPush @hpush g h)
    (hid := fun {_ _} h x => runPush_id @hpush h x)
    (hcomp' := fun {_ _ _} _ g' {_ _ _} _ h' h'' x => (runPush_comp @hpush g' h' rfl h'' x).symm) R
  obtain ⟨Q, e, he, hsol⟩ := exists_step_solution hinv hmul (c := c) (v := v.1)
    (P := RootSet (transportObj (chainBase k H X) hC f (selfFibre c)).1.operation)
    (a := RootSet.comap (ChainPoint.Hom.operation μ₁))
    (b := RootSet.comap (ChainPoint.Hom.operation t)) (σ₀ := transferMap t μ₁)
    (θ₀ := transferDet hinv hpush t μ₁) hD hall (fun h => honly h) F hone' hb
    (span_transferDet hinv @hpush t μ₁ F) M (liftPairing M pairing)
    (bijective_liftPairing hinv M this hsurj)
  obtain ⟨sol₀⟩ := hsol
  let sol : (rootTable Q (transferDet hinv hpush t μ₁) hmul).Solution
      (S := (pushed c (𝟙 c.algebra)).algebra) (pushHom c (𝟙 c.algebra)).map := sol₀
  let S := ofTableSolution hinv hpush hmul hcomp sol
  let w₁ : RootedFibre k H X c.operation := pointOver S.point rfl
  let g₀ : selfFibre c ⟶ forgetObj w₁ := fibreHom S.hom rfl
  obtain ⟨m, hm, -⟩ := exists_hom_of_solution hinv @hpush t μ₁ S
    (transportHom (RootedChainPoint.toBase k H X) hR f w₁) (imageHom hR hC hC' f g₀).1
    (transportHom_comp_imageHom hR hC @hC' f g₀)
  let mf : v ⟶ transportObj (RootedChainPoint.toBase k H X) hR f w₁ := rootedFibreHom m
    ((congrArg ChainPoint.Hom.operation hm).trans
      (chainFibre_hom_operation (μ ≫ imageHom hR hC hC' f g₀)))
  have hmf : forgetMap mf = μ ≫ imageHom hR hC hC' f g₀ := Subtype.ext hm
  let w : (sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR' f) v).obj :=
    (⟨w₁, mf⟩ : ((operationTransport (RootedChainPoint.toBase k H X) hR hR' f).toFunctor ⋙
      coyoneda.obj (Opposite.op v)).Elements)
  let y₀ : (sliceTotal (operationTransport (chainBase k H X) hC hC' f) (forgetObj v)).obj :=
    (⟨selfFibre c, μ⟩ : ((operationTransport (chainBase k H X) hC hC' f).toFunctor ⋙
      coyoneda.obj (Opposite.op (forgetObj v))).Elements)
  let g : y₀ ⟶ (sliceForget hR hR' hC hC' f v).obj w := CategoryOfElements.homMk _ _ g₀ (by
    change μ ≫ (operationTransport (chainBase k H X) hC hC' f).map g₀ =
      forgetMap mf ≫ (forgetTransportIso hR hC hC' f w₁).hom
    rw [hmf]
    exact ((Category.assoc _ _ _).trans (congrArg (μ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (forgetTransportIso hR hC hC' f w₁).inv_hom_id).trans
        (Category.comp_id _))))).symm)
  let r := semilinearComp (ν := (ChainPoint.Hom.map g₀.1).hom.toRingHom)
    (S.root (isComap_runAt g₀ D₁)) e (fun _ => rfl)
  obtain ⟨φ, hφ, -⟩ := exists_squareRootPoint_hom
    (P := R.point)
    (Q := ((sliceRoots hinv hpush hR hR' hC hC' f v).root D₁ w).point) g r.toAddMonoidHom
    (fun a x => r.map_smulₛₗ a x) fun x y =>
      ((congrArg (runPush hpush g₀.1 (isComap_runAt g₀ D₁)) (he x y)).symm.trans
        ((isRunPushed_iff @hpush _ _).1 (S.root_square (isComap_runAt g₀ D₁) (e x) (e y))).symm :)
  exact ⟨w, φ, rfl, congrArg
    ((sliceTotal (operationTransport (chainBase k H X) hC hC' f) (forgetObj v)).p.map) hφ⟩

include hD hall honly hE hone hmul hcomp in
/-- **The slice of chains with roots is the gerbe of the first step** over every algebra. -/
theorem isEquivalence_inducedFunctor_firstRootGerbe (R : CommAlgCat.{u} k) :
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq
      (firstRootGerbe hinv hpush hR hR' hC hC' f v D₁) R)).IsEquivalence where
  faithful := ⟨fun {a b} m n h => by
    have := faithful_firstRootGerbe hinv @hpush hR @hR' hC @hC' f hD hall @honly hE hone hmul @hcomp
      v
    exact Functor.Fiber.hom_ext
      ((firstRootGerbe hinv hpush hR hR' hC hC' f v D₁).toFunctor.map_injective
        (congrArg Subtype.val h))⟩
  full := ⟨fun {a b} m => by
    have := full_firstRootGerbe hinv @hpush hR @hR' hC @hC' f hD hall @honly hE hone hmul @hcomp v
    obtain ⟨n, hn⟩ :=
      (firstRootGerbe hinv hpush hR hR' hC hC' f v D₁).toFunctor.map_surjective m.1
    have : (sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR' f) v).p.IsHomLift
        (𝟙 R) n := by
      rw [← (firstRootGerbe hinv hpush hR hR' hC hC' f v D₁).isHomLift_iff, hn]
      exact m.2
    exact ⟨⟨n, this⟩, Functor.Fiber.hom_ext hn⟩⟩
  essSurj := ⟨fun ⟨P, hP⟩ => by
    obtain ⟨w, φ, h, hφ⟩ := exists_hom_firstRootGerbe hinv @hpush hR @hR' hC @hC' hmul @hcomp f hD
      hall @honly hE hone v ⟨P.root, P.invertible, P.square, P.square_surjective⟩
    let Z := squareRootGerbe (runLineOn hinv hpush hC hC' f (forgetObj v) D₁)
    let Γ := firstRootGerbe hinv hpush hR hR' hC hC' f v D₁
    have hw : (sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR' f) v).p.obj w =
        R := (Γ.w_obj w).symm.trans (h.symm.trans hP)
    let a : (sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR' f) v).p.Fiber R :=
      ⟨w, hw⟩
    have hl : Z.p.IsHomLift (𝟙 R) φ :=
      IsHomLift.of_fac' _ _ _ hP (h.symm.trans hP) (hφ.trans
        ((congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm)
    have hiso : IsIso φ := by
      have := Z.isStronglyCocartesian φ
      have : IsIso (Z.p.map φ) := by
        rw [hφ]
        infer_instance
      exact Functor.IsStronglyCocartesian.isIso_of_base_isIso Z.p (Z.p.map φ) φ
    let χ := @asIso _ _ _ _ φ hiso
    have h₁ : Z.p.IsHomLift (𝟙 R) χ.hom := hl
    exact ⟨a, ⟨{ hom := ⟨χ.inv, IsHomLift.lift_id_inv Z.p R χ⟩
                 inv := ⟨χ.hom, h₁⟩
                 hom_inv_id := Functor.Fiber.hom_ext χ.inv_hom_id
                 inv_hom_id := Functor.Fiber.hom_ext χ.hom_inv_id }⟩⟩⟩

include hD hall honly hE hone hmul hcomp in
/-- **Crystals on the slice of chains with roots are those on the gerbe of the first step.** -/
theorem isEquivalence_dmodPullback_firstRootGerbe [CharZero k] :
    InfinityCat.IsEquivalence (dmodPullback (firstRootGerbe hinv hpush hR hR' hC hC' f v D₁)) := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  exact isEquivalence_pullback_deRhamMap (firstRootGerbe hinv hpush hR hR' hC hC' f v D₁)
    fun R _ => isEquivalence_inducedFunctor_firstRootGerbe hinv @hpush hR @hR' hC @hC' hmul @hcomp f
      hD hall @honly hE hone v R

end LanglandsTheory.Hecke
