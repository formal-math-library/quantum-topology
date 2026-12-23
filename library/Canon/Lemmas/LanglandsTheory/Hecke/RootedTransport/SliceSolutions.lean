import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.RunMaps
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.UniversalRoots

/-!
# Chains with roots under a chain with roots over an image

Let `t : c ⟶ c'` keep the algebra and `μ : v ⟶ c'` start at a chain with roots.  The roots of `v`
prescribe, up to sign, roots of the runs of `c` over those of `c'`.  A chain with roots under
these is the same as a chain with roots over `c` with a morphism from `v` to its image.

## Main definitions

* `LanglandsTheory.Hecke.transferDet`: the prescribed relative determinants;
* `LanglandsTheory.Hecke.solutionOfHom`: the solution of a chain with roots over `c`.

## Main results

* `LanglandsTheory.Hecke.exists_hom_of_solution`
* `LanglandsTheory.Hecke.carries_iff_comp_eq`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
open scoped TensorProduct

namespace LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hinv : ∀ (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation),
    Module.Invertible A.algebra (A.RunDet D))
  (hpush : ∀ {A B : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E,
      Submodule.span B.algebra (Set.range p) = ⊤ ∧
        ∀ x y, ChainPoint.IsRunPushed f h x y ↔ y = p x)
  {c c' : ChainPoint.{u, w} X (hopfGroup k H)} (t : c ⟶ c') [IsIso (ChainPoint.Hom.map t)]
  {v : RootedChainPoint.{u, w} k H X} (μ : v.chain ⟶ c')

/-- The map of algebras from `v` to `c`. -/
abbrev transferMap : v.chain.algebra ⟶ c.algebra :=
  ChainPoint.Hom.map μ ≫ inv (ChainPoint.Hom.map t)

include hinv hpush in
/-- An element pushed to the image comes from one on `c`. -/
theorem exists_transferDet (p : RootSet c'.operation) :
    ∃ θ : v.chain.RunDet (RootSet.comap (ChainPoint.Hom.operation μ) p) →ₛₗ[
        (transferMap t μ).hom.toRingHom] c.RunDet (RootSet.comap (ChainPoint.Hom.operation t) p),
      ∀ z, runPush hpush t (RootSet.isComap_comap _ p) (θ z) =
        runPush hpush μ (RootSet.isComap_comap _ p) z := by
  have := hinv c (RootSet.comap (ChainPoint.Hom.operation t) p)
  have := hinv c' p
  obtain ⟨g, -, hg⟩ := exists_inverse_of_span
    (τ := (inv (ChainPoint.Hom.map t)).hom.toRingHom)
    (fun r => congrArg (fun e : c.algebra ⟶ c.algebra => e.hom r)
      (IsIso.hom_inv_id (ChainPoint.Hom.map t)))
    (fun s => congrArg (fun e : c'.algebra ⟶ c'.algebra => e.hom s)
      (IsIso.inv_hom_id (ChainPoint.Hom.map t)))
    (span_runPush hpush t (RootSet.isComap_comap _ p))
  exact ⟨semilinearComp g (runPush hpush μ (RootSet.isComap_comap _ p)) (fun _ => rfl),
    fun z => hg _⟩

/-- The prescribed relative determinants. -/
def transferDet (p : RootSet c'.operation) :
    v.chain.RunDet (RootSet.comap (ChainPoint.Hom.operation μ) p) →ₛₗ[
      (transferMap t μ).hom.toRingHom] c.RunDet (RootSet.comap (ChainPoint.Hom.operation t) p) :=
  (exists_transferDet hinv hpush t μ p).choose

/-- The prescribed elements go to the images. -/
theorem runPush_transferDet (p : RootSet c'.operation)
    (z : v.chain.RunDet (RootSet.comap (ChainPoint.Hom.operation μ) p)) :
    runPush hpush t (RootSet.isComap_comap _ p) (transferDet hinv hpush t μ p z) =
      runPush hpush μ (RootSet.isComap_comap _ p) z :=
  (exists_transferDet hinv hpush t μ p).choose_spec z

/-- The chains with roots under given roots and the prescribed ones. -/
abbrev SliceSolution (Q : RunRoots c) :=
  RootSolution Q v (RootSet.comap (ChainPoint.Hom.operation μ))
    (RootSet.comap (ChainPoint.Hom.operation t)) (transferMap t μ) (transferDet hinv hpush t μ)

variable {Q : RunRoots c} [IsIso (ChainPoint.Hom.operation μ)]

/-- Runs with one run over them are one. -/
theorem eq_comap_of_comp {B : ChainPoint.{u, w} X (hopfGroup k H)} (ν : c' ⟶ B)
    {p : RootSet c'.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap (ChainPoint.Hom.operation μ ≫ ChainPoint.Hom.operation ν)
      (RootSet.comap (ChainPoint.Hom.operation μ) p) E) :
    p = RootSet.comap (ChainPoint.Hom.operation ν) E :=
  (eq_of_isComap (RootSet.isComap_comap _ p)).trans (eq_of_isComap h.of_comp).symm

include hpush in
/-- **A solution gives a morphism from `v` to its image.** -/
theorem exists_hom_of_solution (s : SliceSolution hinv hpush t μ Q)
    {B : RootedChainPoint.{u, w} k H X} (m₀ : s.point ⟶ B) (ν : c' ⟶ B.chain)
    (hν : t ≫ ν = ChainPoint.Hom.comp s.hom (RootedChainPoint.Hom.chain m₀)) :
    ∃ m : v ⟶ B, RootedChainPoint.Hom.chain m = μ ≫ ν ∧
      ∀ {p E₀ E} (h₀ : RootSet.IsComap s.hom.operation
        (RootSet.comap (ChainPoint.Hom.operation t) p) E₀)
        (hE : RootSet.IsComap (RootedChainPoint.Hom.chain m₀).operation E₀ E)
        (hm : RootSet.IsComap (RootedChainPoint.Hom.chain m).operation
          (RootSet.comap (ChainPoint.Hom.operation μ) p) E)
        (x : v.root (RootSet.comap (ChainPoint.Hom.operation μ) p)),
        m.root hm x = m₀.root hE (s.extra h₀ x) := by
  have hop : ChainPoint.Hom.operation t ≫ ChainPoint.Hom.operation ν =
      s.hom.operation ≫ (RootedChainPoint.Hom.chain m₀).operation :=
    congrArg ChainPoint.Hom.operation hν
  have hmap : ChainPoint.Hom.map t ≫ ChainPoint.Hom.map ν =
      s.hom.map ≫ (RootedChainPoint.Hom.chain m₀).map :=
    congrArg ChainPoint.Hom.map hν
  have hring : ∀ r, (ChainPoint.Hom.map (μ ≫ ν)).hom.toRingHom r =
      (RootedChainPoint.Hom.chain m₀).map.hom.toRingHom
        ((transferMap t μ ≫ s.hom.map).hom.toRingHom r) := fun r =>
    congrArg (fun e : v.chain.algebra ⟶ B.chain.algebra => e.hom r)
      (show ChainPoint.Hom.map μ ≫ ChainPoint.Hom.map ν = _ by
        rw [Category.assoc, Category.assoc, ← hmap, IsIso.inv_hom_id_assoc] :
      _ = (transferMap t μ ≫ s.hom.map) ≫ (RootedChainPoint.Hom.chain m₀).map)
  have h₀ : ∀ E : RootSet B.chain.operation, RootSet.IsComap s.hom.operation
      (RootSet.comap (ChainPoint.Hom.operation t) (RootSet.comap (ChainPoint.Hom.operation ν) E))
      (RootSet.comap (RootedChainPoint.Hom.chain m₀).operation E) := fun E =>
    RootSet.IsComap.of_comp (hop ▸
      (RootSet.isComap_comap _ _).comp (RootSet.isComap_comap (ChainPoint.Hom.operation ν) E))
  have hD : ∀ {D : RootSet v.chain.operation} {E : RootSet B.chain.operation},
      RootSet.IsComap (ChainPoint.Hom.operation (μ ≫ ν)) D E →
        D = RootSet.comap (ChainPoint.Hom.operation μ)
          (RootSet.comap (ChainPoint.Hom.operation ν) E) :=
    fun h => (RootSet.IsComap.of_comp h).eq_comap
  let r : ∀ {D : RootSet v.chain.operation} {E : RootSet B.chain.operation},
      RootSet.IsComap (ChainPoint.Hom.operation (μ ≫ ν)) D E →
        v.root D →ₛₗ[(ChainPoint.Hom.map (μ ≫ ν)).hom.toRingHom] B.root E := fun {D E} h =>
    semilinearComp (m₀.root (RootSet.isComap_comap _ E))
      ((s.extra (h₀ E)).comp (v.rootCast (hD h))) hring
  have hsq : ∀ {D E} (h : RootSet.IsComap (ChainPoint.Hom.operation (μ ≫ ν)) D E) (x y : v.root D),
      B.square E (r h x ⊗ₜ r h y) = runPush hpush (μ ≫ ν) h (v.square D (x ⊗ₜ y)) := by
    intro D E h x y
    obtain rfl := hD h
    change B.square E (m₀.root _ (s.extra (h₀ E) x) ⊗ₜ m₀.root _ (s.extra (h₀ E) y)) = _
    rw [square_root hpush m₀, (isRunPushed_iff hpush _ _).1 (s.extra_square (h₀ E) x y)]
    refine (runPush_comp hpush (RootedChainPoint.Hom.chain m₀) _ hν.symm
      ((RootSet.isComap_comap _ _).comp (RootSet.isComap_comap _ E)) _).trans ?_
    refine (runPush_comp hpush (h := RootSet.isComap_comap _ _) ν (RootSet.isComap_comap _ E)
      rfl _ _).symm.trans ?_
    rw [runPush_transferDet]
    exact runPush_comp hpush ν _ rfl h _
  have hmul : ∀ {D₁ D₂ D₃ E₁ E₂ E₃}
      (g₁ : RootSet.IsComap (ChainPoint.Hom.operation (μ ≫ ν)) D₁ E₁)
      (g₂ : RootSet.IsComap (ChainPoint.Hom.operation (μ ≫ ν)) D₂ E₂)
      (g₃ : RootSet.IsComap (ChainPoint.Hom.operation (μ ≫ ν)) D₃ E₃)
      (g : RootSet.IsSplit D₁ D₂ D₃) (g' : RootSet.IsSplit E₁ E₂ E₃) (x : v.root D₁)
      (y : v.root D₂), r g₃ (v.mul g (x ⊗ₜ y)) = B.mul g' (r g₁ x ⊗ₜ r g₂ y) := by
    intro D₁ D₂ D₃ E₁ E₂ E₃ g₁ g₂ g₃ g g' x y
    obtain rfl := hD g₁
    obtain rfl := hD g₂
    obtain rfl := hD g₃
    change m₀.root _ (s.extra (h₀ E₃) (v.mul g (x ⊗ₜ y))) =
      B.mul g' (m₀.root _ (s.extra (h₀ E₁) x) ⊗ₜ m₀.root _ (s.extra (h₀ E₂) y))
    rw [s.extra_mul (h₀ E₁) (h₀ E₂) (h₀ E₃) g
      (g'.comap (RootSet.isComap_comap _ E₁) (RootSet.isComap_comap _ E₂)
        (RootSet.isComap_comap _ E₃))]
    exact RootedChainPoint.Hom.root_mul m₀ _ _ _ _ g' _ _
  obtain ⟨m, hm, hr⟩ := exists_rootedHom hinv hpush (A := v) (B := B) (μ ≫ ν) r hsq hmul
  refine ⟨m, hm, fun {p E₀ E} e₀ eE em x => ?_⟩
  have em' := em
  rw [hm] at em'
  obtain rfl : p = _ := eq_comap_of_comp μ ν em'
  obtain rfl := eE.eq_comap
  exact hr em' em x

section OfHom

variable {w' B : RootedChainPoint.{u, w} k H X} (g : ChainPoint.Hom c w'.chain)
  [IsIso g.operation] (t' : w' ⟶ B) [IsIso (RootedChainPoint.Hom.chain t').map] (ν : c' ⟶ B.chain)
  [IsIso (ChainPoint.Hom.operation ν)]
  (hνg : t ≫ ν = ChainPoint.Hom.comp g (RootedChainPoint.Hom.chain t')) (m : v ⟶ B)
  (hm : RootedChainPoint.Hom.chain m = μ ≫ ν)

include hνg hm

omit [IsIso (ChainPoint.Hom.map t)] [IsIso (ChainPoint.Hom.operation μ)]
  [IsIso (RootedChainPoint.Hom.chain t').map] in
/-- The run of the image over a run over a prescribed one. -/
theorem isComap_image_run {p : RootSet c'.operation} {E : RootSet w'.chain.operation}
    (h : RootSet.IsComap g.operation (RootSet.comap (ChainPoint.Hom.operation t) p) E) :
    RootSet.IsComap (RootedChainPoint.Hom.chain t').operation E
        (RootSet.comap (inv (ChainPoint.Hom.operation ν)) p) ∧
      RootSet.IsComap (RootedChainPoint.Hom.chain m).operation
        (RootSet.comap (ChainPoint.Hom.operation μ) p)
        (RootSet.comap (inv (ChainPoint.Hom.operation ν)) p) := by
  have hν' := isComap_inv (ChainPoint.Hom.operation ν) p
  have h₁ : RootSet.IsComap (ChainPoint.Hom.operation t ≫ ChainPoint.Hom.operation ν)
      (RootSet.comap (ChainPoint.Hom.operation t) p)
      (RootSet.comap (inv (ChainPoint.Hom.operation ν)) p) :=
    (RootSet.isComap_comap _ p).comp hν'
  rw [show ChainPoint.Hom.operation t ≫ ChainPoint.Hom.operation ν =
    g.operation ≫ (RootedChainPoint.Hom.chain t').operation from
      congrArg ChainPoint.Hom.operation hνg] at h₁
  refine ⟨?_, ?_⟩
  · rw [eq_of_isComap h, ← eq_of_isComap h₁.of_comp]
    exact RootSet.isComap_comap _ _
  · rw [hm]
    exact (RootSet.isComap_comap _ p).comp hν'

omit [IsIso (ChainPoint.Hom.operation μ)] [IsIso g.operation]
  [IsIso (RootedChainPoint.Hom.chain t').map] [IsIso (ChainPoint.Hom.operation ν)] in
/-- The map of algebras is that through the image. -/
theorem map_transfer_comp : (transferMap t μ ≫ g.map) ≫ (RootedChainPoint.Hom.chain t').map =
    (RootedChainPoint.Hom.chain m).map := by
  rw [hm, Category.assoc, Category.assoc,
    ← show ChainPoint.Hom.map t ≫ ChainPoint.Hom.map ν =
      g.map ≫ (RootedChainPoint.Hom.chain t').map from congrArg ChainPoint.Hom.map hνg,
    IsIso.inv_hom_id_assoc]
  rfl

/-- The maps of the prescribed roots to a chain with roots over `c`. -/
theorem exists_extraOfHom :
    ∃ ex : ∀ {p : RootSet c'.operation} {E : RootSet w'.chain.operation},
      RootSet.IsComap g.operation (RootSet.comap (ChainPoint.Hom.operation t) p) E →
        v.root (RootSet.comap (ChainPoint.Hom.operation μ) p) →ₛₗ[
          (transferMap t μ ≫ g.map).hom.toRingHom] w'.root E,
      ∀ {p E E'} (h : RootSet.IsComap g.operation
        (RootSet.comap (ChainPoint.Hom.operation t) p) E)
        (hE : RootSet.IsComap (RootedChainPoint.Hom.chain t').operation E E')
        (h' : RootSet.IsComap (RootedChainPoint.Hom.chain m).operation
          (RootSet.comap (ChainPoint.Hom.operation μ) p) E') (x),
        t'.root hE (ex h x) = m.root h' x := by
  have := fun E => w'.invertible E
  have := fun E => B.invertible E
  choose inv' hinv₁ hinv₂ using fun {E E'} (h : RootSet.IsComap
      (RootedChainPoint.Hom.chain t').operation E E') => exists_inverse_of_span
    (τ := (inv (RootedChainPoint.Hom.chain t').map).hom.toRingHom)
    (fun r => congrArg (fun e : w'.chain.algebra ⟶ w'.chain.algebra => e.hom r)
      (IsIso.hom_inv_id (RootedChainPoint.Hom.chain t').map))
    (fun s => congrArg (fun e : B.chain.algebra ⟶ B.chain.algebra => e.hom s)
      (IsIso.inv_hom_id (RootedChainPoint.Hom.chain t').map))
    (RootedChainPoint.Hom.span_root t' h)
  have hring : ∀ r, (transferMap t μ ≫ g.map).hom.toRingHom r =
      (inv (RootedChainPoint.Hom.chain t').map).hom.toRingHom
        ((RootedChainPoint.Hom.chain m).map.hom.toRingHom r) := fun r =>
    congrArg (fun e : v.chain.algebra ⟶ w'.chain.algebra => e.hom r)
      ((IsIso.eq_comp_inv _).2 (map_transfer_comp t μ g t' ν hνg m hm))
  refine ⟨fun {p E} h => semilinearComp
    (inv' (isComap_image_run t μ g t' ν hνg m hm h).1)
    (m.root (isComap_image_run t μ g t' ν hνg m hm h).2) hring,
    fun {p E E'} h hE h' x => ?_⟩
  obtain rfl : E' = RootSet.comap (inv (ChainPoint.Hom.operation ν)) p := by
    have h'' := h'
    rw [hm] at h''
    exact (eq_of_isComap (eq_comap_of_comp μ ν h'' ▸ RootSet.isComap_comap _ E') :)
  exact hinv₂ hE (m.root h' x)

/-- The maps of the prescribed roots of a chain with roots over `c`. -/
def extraOfHom {p : RootSet c'.operation} {E : RootSet w'.chain.operation}
    (h : RootSet.IsComap g.operation (RootSet.comap (ChainPoint.Hom.operation t) p) E) :
    v.root (RootSet.comap (ChainPoint.Hom.operation μ) p) →ₛₗ[
      (transferMap t μ ≫ g.map).hom.toRingHom] w'.root E :=
  (exists_extraOfHom t μ g t' ν hνg m hm).choose h

/-- They go to the roots of the morphism from `v`. -/
theorem root_extraOfHom {p E E'}
    (h : RootSet.IsComap g.operation (RootSet.comap (ChainPoint.Hom.operation t) p) E)
    (hE : RootSet.IsComap (RootedChainPoint.Hom.chain t').operation E E')
    (h' : RootSet.IsComap (RootedChainPoint.Hom.chain m).operation
      (RootSet.comap (ChainPoint.Hom.operation μ) p) E') (x) :
    t'.root hE (extraOfHom t μ g t' ν hνg m hm h x) = m.root h' x :=
  (exists_extraOfHom t μ g t' ν hνg m hm).choose_spec h hE h' x

variable (r : ∀ {D : RootSet c.operation} {E : RootSet w'.chain.operation},
    RootSet.IsComap g.operation D E → Q.root D →ₛₗ[g.map.hom.toRingHom] w'.root E)
  (hr : ∀ {D E} (h : RootSet.IsComap g.operation D E),
    ∀ x y, ChainPoint.IsRunPushed g h (Q.square D (x ⊗ₜ y)) (w'.square E (r h x ⊗ₜ r h y)))

include hpush in
/-- The solution of a chain with roots over `c` with a morphism from `v` to its image. -/
def solutionOfHom : SliceSolution hinv hpush t μ Q where
  point := w'
  hom := g
  isIso := inferInstance
  root := r
  root_square := hr
  extra := extraOfHom t μ g t' ν hνg m hm
  extra_square {p E} h x y := by
    obtain ⟨hE, h'⟩ := isComap_image_run t μ g t' ν hνg m hm h
    refine (isRunPushed_iff hpush g h).2 ?_
    apply injective_runPush hinv hpush (f := RootedChainPoint.Hom.chain t') (h := hE) inferInstance
    rw [← square_root hpush t' hE, root_extraOfHom t μ g t' ν hνg m hm h hE h',
      root_extraOfHom t μ g t' ν hνg m hm h hE h', square_root hpush m h',
      runPush_congr hpush hm ((RootSet.isComap_comap _ p).comp (isComap_inv _ p))]
    refine (runPush_comp hpush (f := μ) (h := RootSet.isComap_comap _ p) ν (isComap_inv _ p)
      rfl _ _).symm.trans ?_
    rw [← runPush_transferDet hinv hpush t μ p]
    exact (runPush_comp hpush ν _ hνg (h.comp hE) _).trans
      (runPush_comp hpush (RootedChainPoint.Hom.chain t') hE rfl (h.comp hE) _).symm
  extra_mul {p q r' E₁ E₂ E₃} h₁ h₂ h₃ ha he x y := by
    obtain ⟨e₁, f₁⟩ := isComap_image_run t μ g t' ν hνg m hm h₁
    obtain ⟨e₂, f₂⟩ := isComap_image_run t μ g t' ν hνg m hm h₂
    obtain ⟨e₃, f₃⟩ := isComap_image_run t μ g t' ν hνg m hm h₃
    have hop : IsIso (RootedChainPoint.Hom.chain m).operation := by
      rw [hm]
      exact inferInstanceAs (IsIso (ChainPoint.Hom.operation μ ≫ ChainPoint.Hom.operation ν))
    have hs := ha.comap
      (eq_of_isComap f₁ ▸ RootSet.isComap_comap (inv (RootedChainPoint.Hom.chain m).operation) _)
      (eq_of_isComap f₂ ▸ RootSet.isComap_comap (inv (RootedChainPoint.Hom.chain m).operation) _)
      (eq_of_isComap f₃ ▸ RootSet.isComap_comap (inv (RootedChainPoint.Hom.chain m).operation) _)
    apply injective_root t' inferInstance e₃
    rw [root_extraOfHom t μ g t' ν hνg m hm h₃ e₃ f₃,
      RootedChainPoint.Hom.root_mul t' e₁ e₂ e₃ he hs,
      root_extraOfHom t μ g t' ν hνg m hm h₁ e₁ f₁, root_extraOfHom t μ g t' ν hνg m hm h₂ e₂ f₂]
    exact RootedChainPoint.Hom.root_mul m f₁ f₂ f₃ ha hs x y

include hpush in
/-- **A morphism of solutions carries the prescribed roots exactly when it is compatible with
the morphisms from `v`.** -/
theorem carries_iff_comp_eq (s : SliceSolution hinv hpush t μ Q)
    {B₀ : RootedChainPoint.{u, w} k H X} (m₀ : s.point ⟶ B₀) (ν₀ : c' ⟶ B₀.chain)
    (m₁ : v ⟶ B₀) (hm₁ : RootedChainPoint.Hom.chain m₁ = μ ≫ ν₀)
    (hs : ∀ {p E₀ E} (h₀ : RootSet.IsComap s.hom.operation
        (RootSet.comap (ChainPoint.Hom.operation t) p) E₀)
        (hE : RootSet.IsComap (RootedChainPoint.Hom.chain m₀).operation E₀ E)
        (hm' : RootSet.IsComap (RootedChainPoint.Hom.chain m₁).operation
          (RootSet.comap (ChainPoint.Hom.operation μ) p) E)
        (x : v.root (RootSet.comap (ChainPoint.Hom.operation μ) p)),
        m₁.root hm' x = m₀.root hE (s.extra h₀ x))
    (χ : s.point ⟶ w') (χB : B₀ ⟶ B) (hsq : m₀ ≫ χB = χ ≫ t')
    (hc : ChainPoint.Hom.comp s.hom (RootedChainPoint.Hom.chain χ) = g)
    (hν : ν₀ ≫ (RootedChainPoint.toChain k H X).map χB = ν) :
    s.Carries (solutionOfHom hinv hpush t μ g t' ν hνg m hm r hr) χ ↔
      (m₁ ≫ χB = m ∧ ∀ {D E E'} (h : RootSet.IsComap s.hom.operation D E)
        (h' : RootSet.IsComap g.operation D E')
        (e : RootSet.IsComap (RootedChainPoint.Hom.chain χ).operation E E') (x : Q.root D),
        χ.root e (s.root h x) = r h' x) := by
  have := s.isIso
  have key : ∀ {p E E' E''}
      (h : RootSet.IsComap s.hom.operation (RootSet.comap (ChainPoint.Hom.operation t) p) E)
      (hE : RootSet.IsComap (RootedChainPoint.Hom.chain χ).operation E E')
      (ht : RootSet.IsComap (RootedChainPoint.Hom.chain t').operation E' E'')
      (hm' : RootSet.IsComap (RootedChainPoint.Hom.chain (m₁ ≫ χB)).operation
        (RootSet.comap (ChainPoint.Hom.operation μ) p) E'') (x),
      (m₁ ≫ χB).root hm' x = t'.root ht (χ.root hE (s.extra h x)) := by
    intro p E E' E'' h hE ht hm' x
    have hop : (RootedChainPoint.Hom.chain m₀).operation ≫
        (RootedChainPoint.Hom.chain χB).operation =
      (RootedChainPoint.Hom.chain χ).operation ≫ (RootedChainPoint.Hom.chain t').operation :=
      congrArg (fun f => (RootedChainPoint.Hom.chain f).operation) hsq
    have h₂ : RootSet.IsComap ((RootedChainPoint.Hom.chain m₀).operation ≫
        (RootedChainPoint.Hom.chain χB).operation) E E'' := hop ▸ hE.comp ht
    refine (RootedChainPoint.Hom.comp_root m₁ χB hm' hm'.of_comp
      (RootSet.isComap_comap _ _) x).trans ?_
    rw [hs h h₂.of_comp hm'.of_comp]
    refine (RootedChainPoint.Hom.comp_root m₀ χB h₂ h₂.of_comp (RootSet.isComap_comap _ _)
      (s.extra h x)).symm.trans ?_
    exact (rootedHom_root_congr hsq h₂ (hE.comp ht) (s.extra h x)).trans
      (RootedChainPoint.Hom.comp_root χ t' (hE.comp ht) hE ht _)
  have hchain : RootedChainPoint.Hom.chain (m₁ ≫ χB) = RootedChainPoint.Hom.chain m := by
    change ChainPoint.Hom.comp (RootedChainPoint.Hom.chain m₁) (RootedChainPoint.Hom.chain χB) = _
    exact ((congrArg (· ≫ (RootedChainPoint.toChain k H X).map χB) hm₁).trans
      (Category.assoc μ ν₀ _)).trans ((congrArg (μ ≫ ·) hν).trans hm.symm)
  refine ⟨fun ⟨_, hroot, hextra⟩ => ⟨RootedChainPoint.Hom.ext' hchain fun {D E''} e e' x => ?_,
    fun {D E E'} h h' e x => hroot h h' e x⟩, fun ⟨hmm, hroot⟩ => ⟨hc,
      fun {D E E'} h h' e x => hroot h h' e x, fun {p E E'} h h' e x => ?_⟩⟩
  · obtain rfl : D = RootSet.comap (ChainPoint.Hom.operation μ)
        (RootSet.comap (ChainPoint.Hom.operation ν) E'') := by
      have e'' := e'
      rw [hm] at e''
      exact e''.of_comp.eq_comap
    have hp := isComap_inv (ChainPoint.Hom.operation ν)
      (RootSet.comap (ChainPoint.Hom.operation ν) E'')
    rw [← eq_of_isComap (RootSet.isComap_comap (ChainPoint.Hom.operation ν) E'')] at hp
    let p := RootSet.comap (ChainPoint.Hom.operation ν) E''
    let E := RootSet.comap (inv s.hom.operation) (RootSet.comap (ChainPoint.Hom.operation t) p)
    have h : RootSet.IsComap s.hom.operation (RootSet.comap (ChainPoint.Hom.operation t) p) E :=
      isComap_inv _ _
    let E' := RootSet.comap (inv g.operation) (RootSet.comap (ChainPoint.Hom.operation t) p)
    have h' : RootSet.IsComap g.operation (RootSet.comap (ChainPoint.Hom.operation t) p) E' :=
      isComap_inv _ _
    have hE : RootSet.IsComap (RootedChainPoint.Hom.chain χ).operation E E' := by
      have h'' : RootSet.IsComap (s.hom.operation ≫ (RootedChainPoint.Hom.chain χ).operation)
          (RootSet.comap (ChainPoint.Hom.operation t) p) E' := by
        rw [show s.hom.operation ≫ (RootedChainPoint.Hom.chain χ).operation = g.operation from
          congrArg ChainPoint.Hom.operation hc]
        exact h'
      rw [show E = _ from (eq_of_isComap h''.of_comp).symm]
      exact RootSet.isComap_comap _ _
    have ht : RootSet.IsComap (RootedChainPoint.Hom.chain t').operation E' E'' := by
      have h'' := (isComap_image_run t μ g t' ν hνg m hm h').1
      rwa [← eq_of_isComap (RootSet.isComap_comap (ChainPoint.Hom.operation ν) E'')] at h''
    exact (key h hE ht e x).trans ((congrArg (t'.root ht) (hextra h h' hE x)).trans
      (root_extraOfHom t μ g t' ν hνg m hm h' ht e' x))
  · obtain ⟨ht, hm'⟩ := isComap_image_run t μ g t' ν hνg m hm h'
    apply injective_root t' inferInstance ht
    refine (key h e ht (hchain ▸ hm') x).symm.trans ?_
    exact (rootedHom_root_congr hmm (hchain ▸ hm') hm' x).trans
      (root_extraOfHom t μ g t' ν hνg m hm h' ht hm' x).symm

end OfHom

end LanglandsTheory.Hecke
