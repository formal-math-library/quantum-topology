import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.RatioProducts
import Canon.Lemmas.LanglandsSpectral.HK.CrossFactor
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.SemilinearLines
import Canon.LanglandsStatement.GlobalAutomorphicPoints

/-!
# Maps to chains with roots on discs factor uniquely

A map from a chain with roots on the curve to one on discs has base changes of the ratios of roots
as roots of the runs, so every other one whose operation and algebra factor through its own
factors through it, in one way.

## Main results

* `LanglandsTheory.rootedCrossChain_existsUnique_factor`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry MonoidalCategory ClassicalLanglands LanglandsStatement
open LanglandsSpectral
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

section Roots

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, w} L}
  {A : RootedGlobalChain.{u, w} L}

/-- Equal maps of chains with roots have equal roots. -/
theorem rootedCrossChain_root_congr {B : RootedColourChain.{u, w} k H X}
    {f g : RootedCrossChain χ A B} (e : f = g) (D : RootSet B.colourChain.chain.operation)
    (u : f.chain.RootRatio D) (u' : g.chain.RootRatio D)
    (hu : ∀ (eb : f.chain.cutBefore D = g.chain.cutBefore D)
      (ea : f.chain.cutAfter D = g.chain.cutAfter D) x,
        u' (A.rootCast eb x) = A.rootCast ea (u x)) : f.root D u = g.root D u' := by
  subst e
  exact congrArg (f.root D) (LinearMap.ext fun x => (hu rfl rfl x).symm)

/-- Pulling back ratios along a map of chains on discs is bijective. -/
theorem bijective_pullRatio {B C : ColourChain.{u, w} X (hopfGroup k H)}
    (f : CrossChain A.chain B) (h : B ⟶ C) {D : RootSet B.chain.operation}
    {D' : RootSet C.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D') :
    Function.Bijective (f.pullRatio h hD) := by
  refine ⟨fun u v e => LinearMap.ext fun x => ?_, f.surjective_pullRatio h hD⟩
  have := congrArg (fun t : f.RootRatio D => A.rootCast (f.cutAfter_postcomp h hD)
    (t (A.rootCast (f.cutBefore_postcomp h hD).symm x))) e
  simpa [CrossChain.pullRatio_apply, RootedGlobalChain.rootCast_rootCast] using this

variable {B C : RootedColourChain.{u, w} k H X} (x : RootedCrossChain χ A B)
  (m₀ : B.colourChain ⟶ C.colourChain)

/-- A map of ratios of roots after a map of chains on discs factors through the root of the run
below. -/
theorem exists_rootFactor {D : RootSet B.colourChain.chain.operation}
    {D' : RootSet C.colourChain.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain m₀)) D D')
    (l : (x.chain.postcomp m₀).RootRatio D' →ₛₗ[(x.chain.postcomp m₀).map.hom.toRingHom]
      C.rootModule D') :
    ∃ r : B.rootModule D →ₛₗ[(ColourChain.Hom.chain m₀).map.hom.toRingHom] C.rootModule D',
      ∀ u, r (x.root D (x.chain.pullRatio m₀ hD u)) = l u := by
  have := invertible_rootRatio x.chain D
  have : Module.Invertible B.colourChain.chain.algebra (B.rootModule D) := B.point.invertible D
  let pull := LinearEquiv.ofBijective (x.chain.pullRatio m₀ hD)
    (bijective_pullRatio x.chain m₀ hD)
  let l' : x.chain.RootRatio D →ₛₗ[(x.chain.postcomp m₀).map.hom.toRingHom] C.rootModule D' :=
    compSemilinear (σ := RingHom.id _) (τ := (x.chain.postcomp m₀).map.hom.toRingHom)
      (fun _ => rfl) l pull.symm.toLinearMap
  obtain ⟨r, hr, -⟩ := existsUnique_semilinear_extension
    (τ := (ColourChain.Hom.chain m₀).map.hom.toRingHom) (x.span_root D) (fun _ => rfl) l'
  exact ⟨r, fun u => (hr _).trans (congrArg l (pull.symm_apply_apply u))⟩

/-- Maps of roots that agree on the images of the ratios are equal. -/
theorem rootFactor_unique {D : RootSet B.colourChain.chain.operation}
    {D' : RootSet C.colourChain.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain m₀)) D D')
    {r r' : B.rootModule D →ₛₗ[(ColourChain.Hom.chain m₀).map.hom.toRingHom] C.rootModule D'}
    (h : ∀ u, r (x.root D (x.chain.pullRatio m₀ hD u)) =
      r' (x.root D (x.chain.pullRatio m₀ hD u))) : r = r' := by
  refine LinearMap.ext_on (x.span_root D) ?_
  rintro _ ⟨v, rfl⟩
  obtain ⟨u, rfl⟩ := x.chain.surjective_pullRatio m₀ hD v
  exact h u

omit m₀ in
/-- The squares of a chain with roots identify roots. -/
theorem isRoot_square (B : RootedColourChain.{u, w} k H X) (D : RootSet B.colourChain.chain.operation) :
    ChainPoint.SquareMap.IsRoot (B.square D) :=
  B.point.isRoot D

/-- Such a factorisation respects the squares. -/
theorem isRootSquare_rootFactor (hχ : IsDetRatio χ) {D : RootSet B.colourChain.chain.operation}
    {D' : RootSet C.colourChain.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain m₀)) D D')
    {p : B.colourChain.chain.RunDet D →ₛₗ[(ColourChain.Hom.chain m₀).map.hom.toRingHom]
      C.colourChain.chain.RunDet D'}
    (hp : ∀ a b, ChainPoint.IsRunPushed (ColourChain.Hom.chain m₀) hD a b ↔ b = p a)
    {l : (x.chain.postcomp m₀).RootRatio D' →ₛₗ[(x.chain.postcomp m₀).map.hom.toRingHom]
      C.rootModule D'}
    (hl : (x.chain.postcomp m₀).RootSquaresTo l (C.square D') (χ (x.chain.postcomp m₀) D'))
    {r : B.rootModule D →ₛₗ[(ColourChain.Hom.chain m₀).map.hom.toRingHom] C.rootModule D'}
    (hr : ∀ u, r (x.root D (x.chain.pullRatio m₀ hD u)) = l u) :
    ChainPoint.IsRootSquare (ColourChain.Hom.chain m₀) hD (isRoot_square B D) (isRoot_square C D') r := by
  have key : p.comp (B.square D) = (C.square D').comp (TensorProduct.map r r) := by
    refine tensor_ext_of_span (x.span_root D) (x.span_root D) fun a b => ?_
    obtain ⟨u, rfl⟩ := x.chain.surjective_pullRatio m₀ hD a
    obtain ⟨v, rfl⟩ := x.chain.surjective_pullRatio m₀ hD b
    obtain ⟨w', hw'⟩ := exists_isRatioProduct (x.chain.postcomp m₀) D' u v
    obtain ⟨w, hw, hc⟩ := x.chain.exists_isRatioProduct_postcomp m₀ hD hw'
    change p (B.square D (_ ⊗ₜ _)) = C.square D' (r _ ⊗ₜ r _)
    rw [hr, hr, x.root_square D _ _ w hw, hl u v w' hw']
    exact (hχ.postcomp x.chain m₀ hD w w' hc _).1 ((hp _ _).2 rfl)
  intro a b
  exact (hp _ _).2 (LinearMap.congr_fun key (a ⊗ₜ b)).symm

/-- Such factorisations respect the products. -/
theorem mul_rootFactor {E₁ E₂ E₃ : RootSet B.colourChain.chain.operation}
    {D₁ D₂ D₃ : RootSet C.colourChain.chain.operation}
    (e₁ : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain m₀)) E₁ D₁)
    (e₂ : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain m₀)) E₂ D₂)
    (e₃ : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain m₀)) E₃ D₃)
    (h : RootSet.IsSplit E₁ E₂ E₃) (h' : RootSet.IsSplit D₁ D₂ D₃)
    {l : ∀ D, (x.chain.postcomp m₀).RootRatio D →ₛₗ[(x.chain.postcomp m₀).map.hom.toRingHom]
      C.rootModule D}
    (hl : ∀ u v, l D₃ ((x.chain.postcomp m₀).composeRatio h' u v) =
      C.point.mul h' (l D₁ u ⊗ₜ l D₂ v))
    {r₁ : B.rootModule E₁ →ₛₗ[(ColourChain.Hom.chain m₀).map.hom.toRingHom] C.rootModule D₁}
    {r₂ : B.rootModule E₂ →ₛₗ[(ColourChain.Hom.chain m₀).map.hom.toRingHom] C.rootModule D₂}
    {r₃ : B.rootModule E₃ →ₛₗ[(ColourChain.Hom.chain m₀).map.hom.toRingHom] C.rootModule D₃}
    (hr₁ : ∀ u, r₁ (x.root E₁ (x.chain.pullRatio m₀ e₁ u)) = l D₁ u)
    (hr₂ : ∀ u, r₂ (x.root E₂ (x.chain.pullRatio m₀ e₂ u)) = l D₂ u)
    (hr₃ : ∀ u, r₃ (x.root E₃ (x.chain.pullRatio m₀ e₃ u)) = l D₃ u)
    (a : B.rootModule E₁) (b : B.rootModule E₂) :
    r₃ (B.point.mul h (a ⊗ₜ b)) = C.point.mul h' (r₁ a ⊗ₜ r₂ b) := by
  have key : r₃.comp (B.point.mul h) = (C.point.mul h').comp (TensorProduct.map r₁ r₂) := by
    refine tensor_ext_of_span (x.span_root E₁) (x.span_root E₂) fun a b => ?_
    obtain ⟨u, rfl⟩ := x.chain.surjective_pullRatio m₀ e₁ a
    obtain ⟨v, rfl⟩ := x.chain.surjective_pullRatio m₀ e₂ b
    change r₃ (B.point.mul h (_ ⊗ₜ _)) = C.point.mul h' (r₁ _ ⊗ₜ r₂ _)
    rw [hr₁, hr₂, ← x.root_mul h]
    refine (congrArg (fun z => r₃ (x.root _ z)) ?_).trans ((hr₃ _).trans (hl u v))
    refine LinearMap.ext fun z => ?_
    simp only [CrossChain.composeRatio, CrossChain.pullRatio_apply, LinearMap.comp_apply,
      RootedGlobalChain.rootCast_rootCast]
  exact LinearMap.congr_fun key (a ⊗ₜ b)

omit m₀ in
/-- A map followed by one of chains with roots is another over the same map of chains when their
roots agree. -/
theorem postcomp_eq_of_root (hχ : IsDetRatio χ) (h : B ⟶ C) {yr yspan ysq ymul}
    (hroot : ∀ D u, x.postcompRoot h D u = yr D u) :
    x.postcomp hχ h =
      (⟨x.chain.postcomp (RootedColourChain.Hom.colourChain h), yr, yspan, ysq, ymul, hχ⟩ :
        RootedCrossChain χ A C) :=
  RootedCrossChain.ext' rfl fun D u _ hu =>
    (hroot D u).trans (congrArg (yr D) (LinearMap.ext fun z => (hu rfl rfl z).symm))

omit m₀ in
/-- Equal composites after a map from the curve have equal roots. -/
theorem postcompRoot_congr (hχ : IsDetRatio χ) {m m' : B ⟶ C}
    (h : x.postcomp hχ m = x.postcomp hχ m') (D : RootSet C.colourChain.chain.operation)
    (u : (x.chain.postcomp (RootedColourChain.Hom.colourChain m)).RootRatio D)
    (u' : (x.chain.postcomp (RootedColourChain.Hom.colourChain m')).RootRatio D)
    (hu : ∀ (eb : (x.chain.postcomp (RootedColourChain.Hom.colourChain m)).cutBefore D =
        (x.chain.postcomp (RootedColourChain.Hom.colourChain m')).cutBefore D)
      (ea : (x.chain.postcomp (RootedColourChain.Hom.colourChain m)).cutAfter D =
        (x.chain.postcomp (RootedColourChain.Hom.colourChain m')).cutAfter D) z,
      u' (A.rootCast eb z) = A.rootCast ea (u z)) :
    x.postcompRoot m D u = x.postcompRoot m' D u' :=
  rootedCrossChain_root_congr h D u u' hu

omit m₀ in
/-- A map with roots is determined by its chain and what it does after a map from the curve. -/
theorem rootedHom_ext_of_postcomp (hχ : IsDetRatio χ) {m m' : B ⟶ C}
    (hc : RootedColourChain.Hom.colourChain m = RootedColourChain.Hom.colourChain m')
    (h : x.postcomp hχ m = x.postcomp hχ m') : m = m' := by
  obtain ⟨o, ⟨c, r, rspan, rsq, rmul⟩, hoc⟩ := m
  obtain ⟨o', ⟨c', r', rspan', rsq', rmul'⟩, hoc'⟩ := m'
  obtain rfl : o = o' := congrArg ColourChain.Hom.operation hc
  obtain rfl : c = c' := congrArg ColourChain.Hom.chain hc
  refine RootedColourChain.Hom.ext' rfl (RootedChainPoint.Hom.ext' rfl fun {E D} e e' a => ?_)
  obtain rfl := e.eq_comap
  refine LinearMap.congr_fun (rootFactor_unique x (⟨o, c, hoc⟩ : B.colourChain ⟶ C.colourChain)
    e fun u => ?_) a
  exact postcompRoot_congr x hχ h D u u fun _ _ _ => rfl

/-- Over a map of chains on discs there is a map of roots through which one map from the curve
goes to the other. -/
theorem exists_rootedHom_over
    (hpush : ∀ {P Q : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
      {D : RootSet P.operation} {E : RootSet Q.operation}
      (h : RootSet.IsComap f.operation D E),
      ∃ p : P.RunDet D →ₛₗ[f.map.hom.toRingHom] Q.RunDet E,
        Submodule.span Q.algebra (Set.range p) = ⊤ ∧
          ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a)
    (hχ : IsDetRatio χ) (y : RootedCrossChain χ A C) (hm : x.chain.postcomp m₀ = y.chain) :
    ∃ m : B ⟶ C, RootedColourChain.Hom.colourChain m = m₀ ∧ x.postcomp hχ m = y := by
  obtain ⟨o, c, hoc⟩ := m₀
  obtain ⟨yc, yr, yspan, ysq, ymul⟩ := y
  dsimp only at hm
  subst hm
  have hE : ∀ D, RootSet.IsComap (ChainPoint.Hom.operation (c))
      (RootSet.comap (ChainPoint.Hom.operation (c)) D) D := fun D =>
    RootSet.isComap_comap _ D
  choose r hr using fun D => exists_rootFactor x _ (hE D) (yr D)
  let mp : RootedChainPoint.Hom B.point C.point :=
    { chain := c
      root := fun {_ D} h => (r D).comp (B.point.rootCast h.eq_comap)
      span_root := fun {_ D} h => by
        obtain rfl := h.eq_comap
        exact top_unique ((yspan D).ge.trans (Submodule.span_mono
          (Set.range_subset_iff.2 fun u => ⟨_, hr D u⟩)))
      root_square := fun {_ D} h => by
        obtain rfl := h.eq_comap
        obtain ⟨p, -, hp⟩ := hpush (c) h
        exact isRootSquare_rootFactor x (⟨o, c, hoc⟩ : B.colourChain ⟶ C.colourChain) hχ h hp (ysq D) (hr D)
      root_mul := fun {_ _ _ D₁ D₂ D₃} e₁ e₂ e₃ h h' a b => by
        obtain rfl := e₁.eq_comap
        obtain rfl := e₂.eq_comap
        obtain rfl := e₃.eq_comap
        exact mul_rootFactor x (⟨o, c, hoc⟩ : B.colourChain ⟶ C.colourChain) e₁ e₂ e₃ h h' (l := yr) (ymul h') (hr D₁) (hr D₂) (hr D₃) a b }
  let m : B ⟶ C := ⟨o, mp, hoc⟩
  exact ⟨m, rfl, postcomp_eq_of_root x hχ m hr⟩

end Roots

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L}

/-- **Maps to chains with roots on discs factor uniquely** those whose operation and algebra
factor through theirs, when relative determinants have one image along every map of chains. -/
theorem rootedCrossChain_existsUnique_factor
    (hpush : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
      {D : RootSet P.operation} {E : RootSet Q.operation}
      (h : RootSet.IsComap f.operation D E),
      ∃ p : P.RunDet D →ₛₗ[f.map.hom.toRingHom] Q.RunDet E,
        Submodule.span Q.algebra (Set.range p) = ⊤ ∧
          ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a)
    (hχ : IsDetRatio χ) {A : RootedGlobalChain.{u, u + 1} L}
    {B C : RootedColourChain.{u, u + 1} k H X} (x : RootedCrossChain χ A B)
    (y : RootedCrossChain χ A C)
    (w : (RootedColourChain.toBase k H X).obj B ⟶ (RootedColourChain.toBase k H X).obj C)
    (h : ((x.chain.operation, x.chain.map) : (RootedGlobalChain.toBase L).obj A ⟶
        (RootedColourChain.toBase k H X).obj B) ≫ w = (y.chain.operation, y.chain.map)) :
    ∃! m : B ⟶ C, (RootedColourChain.toBase k H X).map m = w ∧ x.postcomp hχ m = y := by
  let g : B.operation ⟶ C.operation := w.1
  obtain ⟨m₀, ⟨h₁, h₂, h₃⟩, huniq⟩ := CrossChain.existsUnique_factor g x.chain y.chain w.2
    (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨m, rfl, hm'⟩ := exists_rootedHom_over x m₀ hpush hχ y h₃
  refine ⟨m, ⟨Prod.ext h₁ h₂, hm'⟩, fun m' ⟨hb, hx⟩ =>
    rootedHom_ext_of_postcomp x hχ (huniq _ ?_) (hx.trans hm'.symm)⟩
  exact ⟨congrArg Prod.fst hb, congrArg Prod.snd hb, congrArg RootedCrossChain.chain hx⟩

end LanglandsTheory
