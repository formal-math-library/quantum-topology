import Canon.Lemmas.LanglandsTheory.DetRatio.KerBaseChange
import Canon.Lemmas.LanglandsTheory.DetRatio.RunRatio
import Canon.Lemmas.LanglandsTheory.DetRatio.StageValue
import Canon.Lemmas.LanglandsTheory.DetRatio.RunReadingBijective
import Canon.Lemmas.LanglandsTheory.DetRatio.SquareRatioExists
import Canon.Lemmas.LanglandsSpectral.HK.RelativeDet.Line

/-!
# Every map of values has exactly one ratio along a run

The square ratios of one map of values of a line at the stages of large exponents are carried into
each other, so they are the values of exactly one element of the relative determinant of the run.
The element depends linearly on the map, and every element is the ratio of a map.

## Main results

* `LanglandsTheory.IsRunRatio.eq`, `LanglandsTheory.exists_isRunRatio_eq`
* `LanglandsTheory.exists_runRatioMap`
-/

noncomputable section

universe u w

open CategoryTheory Limits TopologicalSpace MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral
open Module

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

section Kernel

variable {R : CommAlgCat.{u} k} {c : DiscSquare H (X ⊗ testScheme R)} {F G : c.Side}
  {M M₂ M' M₂' : ℕ} {T T₂ : Type u} [AddCommGroup T] [Module R T] [AddCommGroup T₂] [Module R T₂]
  {q : ∀ W : (testScheme R).left.affineOpens,
    T →ₛₗ[openParam R W] ClassModule c F G (adjointComodule k H) M W}
  {q₂ : ∀ W : (testScheme R).left.affineOpens,
    T₂ →ₛₗ[openParam R W] ClassModule c F G (adjointComodule k H) M₂ W}
  [Module.Finite R T] [Module.Projective R T] [Module.Finite R T₂] [Module.Projective R T₂]

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- Near every point the kernel of the map of classes at two exponents is free. -/
theorem exists_open_factorBasis (hle : M ≤ M₂) (hF : F.IsLattice G (adjointComodule k H) M M')
    (hF₂ : F.IsLattice G (adjointComodule k H) M₂ M₂') (hq : IsClassReading q)
    (hq₂ : IsClassReading q₂) {π : T₂ →ₗ[R] T} (hs : Function.Surjective π)
    (hπ : ∀ (W : (testScheme R).left.affineOpens) t,
      q W (π t) = classFactor F G (adjointComodule k H) W hle (q₂ W t))
    {n m : ℕ} (hT : ∀ p, rankAtStalk (R := R) T p = n)
    (hT₂ : ∀ p, rankAtStalk (R := R) T₂ p = n + m) (x : (testScheme R).left) :
    ∃ V : (testScheme R).left.Opens, x ∈ V ∧ ∀ W : (testScheme R).left.affineOpens, W.1 ≤ V →
      Nonempty (Basis (Fin m) Γ((testScheme R).left, W.1)
        (LinearMap.ker (classFactor F G (adjointComodule k H) W hle))) := by
  obtain ⟨⟨_, _⟩, hK⟩ := kerRank hs hT₂ hT
  let p : PrimeSpectrum R := x
  obtain ⟨g, hg, hb⟩ := exists_basis_of_isBaseChangeMap (n := m) p (hK p)
  refine ⟨PrimeSpectrum.basicOpen g, hg, fun W hW => ?_⟩
  let v : LinearMap.ker π →ₛₗ[openParam R W]
      LinearMap.ker (classFactor F G (adjointComodule k H) W hle) :=
    { toFun := fun t => ⟨q₂ W t, by
        rw [LinearMap.mem_ker, ← hπ W, LinearMap.mem_ker.1 t.2, map_zero]⟩
      map_add' := fun a b => Subtype.ext (map_add (q₂ W) a.1 b.1)
      map_smul' := fun r a => Subtype.ext ((q₂ W).map_smulₛₗ r a.1) }
  exact hb _ v.toAddMonoidHom (isUnit_openParam g hW)
    (isBaseChangeMap_ker hs (hπ W) (hq₂.isBaseChangeMap hF₂ W) (hq.isBaseChangeMap hF W)
      (v := v) fun _ => rfl)

end Kernel

section Linear

variable {R : CommAlgCat.{u} k} {L : StackLine (bunStack X (hopfGroup k H))}
  {U₀ U₁ : X.left.affineOpens} (hcov : U₀.1 ⊔ U₁.1 = ⊤) (ev : DetEval L U₀ U₁)
  {c : DiscSquare H (X ⊗ testScheme R)} {E F G : c.Side} {M M₁ M₂ : ℕ}
  {hF : E.IsLattice F (adjointComodule k H) M M₁} {hG : E.IsLattice G (adjointComodule k H) M M₂}
  {T T' : Type u} [AddCommGroup T] [Module R T] [AddCommGroup T'] [Module R T']
  [Module.Finite R T] [Module.Projective R T] [Module.Finite R T'] [Module.Projective R T']
  {q : ∀ W : (testScheme R).left.affineOpens,
    T →ₛₗ[openParam R W] ClassModule c E F (adjointComodule k H) M W}
  {q' : ∀ W : (testScheme R).left.affineOpens,
    T' →ₛₗ[openParam R W] ClassModule c E G (adjointComodule k H) M W}
  (hq : IsClassReading q) (hq' : IsClassReading q') {n : ℕ}
  (hT : ∀ p, rankAtStalk (R := R) T p = n) (hT' : ∀ p, rankAtStalk (R := R) T' p = n)

include hq hq' hT hT' in
/-- Square ratios are given by a linear map. -/
theorem exists_squareRatioMap :
    ∃ Φ : (L.module (sideObj F) →ₗ[R] L.module (sideObj G)) →ₗ[R]
        (⋀[R]^n T →ₗ[R] ⋀[R]^n T'),
      ∀ a, IsSquareRatio hcov ev hF hG q q' n a (Φ a) := by
  choose φ hφ hu using fun a =>
    existsUnique_squareRatio (hF := hF) (hG := hG) hcov ev hq hq' hT hT' a
  exact ⟨{ toFun := φ
           map_add' := fun a b => (hu _ _ ((hφ a).add hcov ev (hφ b))).symm
           map_smul' := fun t a => (hu _ _ ((hφ a).smul hcov ev t)).symm }, hφ⟩

end Linear

section Generic

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {N₀ N₁ : Type u} [AddCommGroup N₀]
  [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁] [Module A N₁] [Module R N₁]
  [IsScalarTower R A N₁] {J : Ideal A} {Γ : Submodule A (N₀ × N₁)}

/-- A compatible family takes at a smaller stage every map carried from its value. -/
theorem eq_of_carries (hΓ₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0) (hΓ₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)
    {ω : Family R J Γ} (hω : IsCompatible ω) {s t : Stage R J Γ} (hle : t.1.1 ≤ s.1.1) {φ ψ}
    (hs : ω s = φ) (hc : ∀ m, s.1.2 + m = t.1.2 → Carries s t φ ψ) : ω t = ψ := by
  subst hs
  cases subsingleton_or_nontrivial R
  · have := Module.subsingleton R (⋀[R]^t.1.2 (N₁ ⧸ t.1.1.map (LinearMap.snd A N₀ N₁)))
    exact LinearMap.ext fun _ => Subsingleton.elim _ _
  · obtain ⟨m, hm⟩ := exists_rank_add hle
    exact (existsUnique_carries_down hΓ₀ hΓ₁ hle hm (ω s)).unique
      (isCompatible_iff.1 hω s t hle) (hc m hm)

end Generic

variable {A : GlobalChain.{u, w} X (hopfGroup k H)}
  {B : ColourChain.{u, w} X (hopfGroup k H)} {L : StackLine (bunStack X (hopfGroup k H))}
  {U₀ U₁ : X.left.affineOpens} (hcov : U₀.1 ⊔ U₁.1 = ⊤) (ev : DetEval L U₀ U₁)
  (f : CrossChain A B) (D : RootSet B.chain.operation)
  [CharZero k] [ConnectedSpace (PrimeSpectrum H)]

/-- From some exponent on the powers give stages whose first members are all multiples, and
lattices of the two sides of the run. -/
theorem exists_runExponent (hH : IsReductive k H) :
    ∃ e₀, ∀ e, e₀ ≤ e →
      (∃ r, IsStage B.chain.algebra (B.chain.graphsSumIdeal D.labels)
      (B.chain.agreeing D.agreesOff_before_after)
      (powerStage (B.chain.graphsSumIdeal D.labels)
        (B.chain.agreeing D.agreesOff_before_after) e) r) ∧
      (∃ e', (beforeSide f D).IsLattice
      (afterSide f D)
      (adjointComodule k H) e e') ∧
      (powerStage (B.chain.graphsSumIdeal D.labels)
        (B.chain.agreeing D.agreesOff_before_after) e).map
      (LinearMap.fst _ _ _) = (B.chain.graphsSumIdeal D.labels) ^ e • ⊤ := by
  obtain ⟨e₁, h₁⟩ := exists_isLattice_runSide f (hL := D.labels_nonempty)
    (agreesOff_refl D.before D.labels) (agreesOff_symm D.agreesOff_before_after) hH
    D.agreesOff_before_after
  obtain ⟨e₂, h₂⟩ := exists_isStage_agreeing hH B.chain D.agreesOff_before_after
  exact ⟨e₁ + e₂, fun e he =>
    ⟨⟨_, (h₁ e (by omega)).1⟩, (h₁ e (by omega)).2, (h₂ e (by omega)).2⟩⟩

section Exponents

variable {e e₂ e' e₂' r : ℕ}
  (hfst : (powerStage (B.chain.graphsSumIdeal D.labels)
        (B.chain.agreeing D.agreesOff_before_after) e).map
      (LinearMap.fst _ _ _) = (B.chain.graphsSumIdeal D.labels) ^ e • ⊤)
  (hs : IsStage B.chain.algebra (B.chain.graphsSumIdeal D.labels)
      (B.chain.agreeing D.agreesOff_before_after)
      (powerStage (B.chain.graphsSumIdeal D.labels)
        (B.chain.agreeing D.agreesOff_before_after) e) r)
  (hl : (beforeSide f D).IsLattice
      (afterSide f D)
      (adjointComodule k H) e e')
  (hH : IsReductive k H)

include hfst hs hH in
/-- At a large exponent every map of values has exactly one square ratio. -/
theorem existsUnique_stageRatio (a : L.module (sideObj (beforeSide f D)) →ₗ[B.chain.algebra]
    L.module (sideObj (afterSide f D))) :
    ∃! φ, IsSquareRatio hcov ev (isLattice_self (beforeSide f D)
        (adjointComodule k H) e) hl
      (runReadingFst f D.labels_nonempty (agreesOff_refl D.before D.labels)
        D.agreesOff_before_after e)
      (runReading f D.labels_nonempty (agreesOff_refl D.before D.labels)
        (agreesOff_symm D.agreesOff_before_after) D.agreesOff_before_after e) r a φ := by
  have := hs.2.1.1
  have := hs.2.1.2.1
  have := hs.2.2.1.1
  have := hs.2.2.1.2.1
  exact existsUnique_squareRatio hcov ev (isClassReading_runReadingFst f _ _ _ hH hfst)
    (isClassReading_runReading f _ _ _ _) hs.2.1.2.2 hs.2.2.1.2.2 a

include hfst hs hH in
/-- At a large exponent every map of the top exterior powers is a square ratio. -/
theorem exists_eq_stageRatio (φ) : ∃ a : L.module (sideObj (beforeSide f D)) →ₗ[B.chain.algebra]
    L.module (sideObj (afterSide f D)),
    IsSquareRatio hcov ev (isLattice_self (beforeSide f D)
        (adjointComodule k H) e) hl
      (runReadingFst f D.labels_nonempty (agreesOff_refl D.before D.labels)
        D.agreesOff_before_after e)
      (runReading f D.labels_nonempty (agreesOff_refl D.before D.labels)
        (agreesOff_symm D.agreesOff_before_after) D.agreesOff_before_after e) r a φ := by
  have := hs.2.1.1
  have := hs.2.1.2.1
  have := hs.2.2.1.1
  have := hs.2.2.1.2.1
  exact exists_eq_squareRatio hcov ev (isClassReading_runReadingFst f _ _ _ hH hfst)
    (isClassReading_runReading f _ _ _ _) hs.2.1.2.2 hs.2.2.1.2.2 φ

include hfst hH in
set_option maxHeartbeats 800000 in -- classes and complexes at two exponents
/-- The square ratios of one map at two large exponents are carried. -/
theorem carries_stageRatio (he : e ≤ e₂)
    (hfst₂ : (powerStage (B.chain.graphsSumIdeal D.labels)
        (B.chain.agreeing D.agreesOff_before_after) e₂).map
      (LinearMap.fst _ _ _) = (B.chain.graphsSumIdeal D.labels) ^ e₂ • ⊤)
    {m : ℕ} (ht : IsStage B.chain.algebra (B.chain.graphsSumIdeal D.labels)
      (B.chain.agreeing D.agreesOff_before_after)
      (powerStage (B.chain.graphsSumIdeal D.labels)
        (B.chain.agreeing D.agreesOff_before_after) e₂) (r + m))
    (hl₂ : (beforeSide f D).IsLattice
      (afterSide f D)
      (adjointComodule k H) e₂ e₂')
    (a : L.module (sideObj (beforeSide f D)) →ₗ[B.chain.algebra]
    L.module (sideObj (afterSide f D))) {φ ψ}
    (hφ : IsSquareRatio hcov ev (isLattice_self (beforeSide f D)
        (adjointComodule k H) e) hl
      (runReadingFst f D.labels_nonempty (agreesOff_refl D.before D.labels)
        D.agreesOff_before_after e)
      (runReading f D.labels_nonempty (agreesOff_refl D.before D.labels)
        (agreesOff_symm D.agreesOff_before_after) D.agreesOff_before_after e) r a φ)
    (hψ : IsSquareRatio hcov ev (isLattice_self (beforeSide f D)
        (adjointComodule k H) e₂) hl₂
      (runReadingFst f D.labels_nonempty (agreesOff_refl D.before D.labels)
        D.agreesOff_before_after e₂)
      (runReading f D.labels_nonempty (agreesOff_refl D.before D.labels)
        (agreesOff_symm D.agreesOff_before_after) D.agreesOff_before_after e₂) (r + m) a ψ) :
    Carries (⟨(_, r), hs⟩ : Stage B.chain.algebra (B.chain.graphsSumIdeal D.labels)
      (B.chain.agreeing D.agreesOff_before_after)) ⟨(_, r + m), ht⟩ φ ψ := by
  have := hs.2.1.1
  have := hs.2.1.2.1
  have := hs.2.2.1.1
  have := hs.2.2.1.2.1
  have := ht.2.1.1
  have := ht.2.1.2.1
  have := ht.2.2.1.1
  have := ht.2.2.1.2.1
  have hq := isClassReading_runReadingFst f D.labels_nonempty (agreesOff_refl D.before D.labels)
    D.agreesOff_before_after hH hfst
  have hq₂ := isClassReading_runReadingFst f D.labels_nonempty (agreesOff_refl D.before D.labels)
    D.agreesOff_before_after hH hfst₂
  have hq' := isClassReading_runReading f D.labels_nonempty (agreesOff_refl D.before D.labels)
    (agreesOff_symm D.agreesOff_before_after) D.agreesOff_before_after (e := e)
  have hq₂' := isClassReading_runReading f D.labels_nonempty (agreesOff_refl D.before D.labels)
    (agreesOff_symm D.agreesOff_before_after) D.agreesOff_before_after (e := e₂)
  have key : ∀ x : (testScheme B.chain.algebra).left,
      ∃ W : (testScheme B.chain.algebra).left.affineOpens,
      x ∈ W.1 ∧ _ := fun x => by
    obtain ⟨V₀, h₀, b₀⟩ := exists_open_factorBasis he
      (isLattice_self (beforeSide f D) (adjointComodule k H) e)
      (isLattice_self (beforeSide f D) (adjointComodule k H) e₂) hq hq₂
      (factor_restrictScalars_surjective (R := B.chain.algebra) _)
      (runReadingFst_factor f D.labels_nonempty (agreesOff_refl D.before D.labels)
        D.agreesOff_before_after he) hs.2.1.2.2 ht.2.1.2.2 x
    obtain ⟨V₁, h₁, b₁⟩ := exists_open_classBasis (isLattice_self _ _ _) hq hs.2.1.2.2 x
    obtain ⟨V₂, h₂, b₂⟩ := exists_open_classBasis hl hq' hs.2.2.1.2.2 x
    obtain ⟨V₃, h₃, b₃⟩ := exists_open_classBasis (isLattice_self _ _ _) hq₂ ht.2.1.2.2 x
    obtain ⟨V₄, h₄, b₄⟩ := exists_open_classBasis hl₂ hq₂' ht.2.2.1.2.2 x
    obtain ⟨V₅, h₅, b₅⟩ := exists_open_pairRes hcov (beforeSide f D) x
    obtain ⟨V₆, h₆, b₆⟩ := exists_open_pairRes hcov (afterSide f D) x
    obtain ⟨W, hxW, hW⟩ := exists_affine_le (W := V₀ ⊓ V₁ ⊓ V₂ ⊓ V₃ ⊓ V₄ ⊓ V₅ ⊓ V₆) (x := x)
      ⟨⟨⟨⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩
    simp only [le_inf_iff] at hW
    obtain ⟨⟨⟨⟨⟨⟨w₀, w₁⟩, w₂⟩, w₃⟩, w₄⟩, w₅⟩, w₆⟩ := hW
    obtain ⟨ξ⟩ := b₀ W w₀
    obtain ⟨β⟩ := b₁ W w₁
    obtain ⟨β'⟩ := b₂ W w₂
    obtain ⟨γ⟩ := b₃ W w₃
    obtain ⟨γ'⟩ := b₄ W w₄
    obtain ⟨b⟩ := b₅ W w₅
    obtain ⟨b'⟩ := b₆ W w₆
    obtain ⟨res⟩ := exists_res_of_classes (latticeClasses hcov (isLattice_self _ _ e)) b β
    obtain ⟨res₂⟩ := exists_res_of_classes (latticeClasses hcov (isLattice_self _ _ e₂)) b γ
    exact ⟨W, hxW, Nonempty.intro (ξ, β, β', γ, γ', res, res₂, b, b')⟩
  choose Wi hxW hloc using key
  exact carries_of_isSquareRatio f D.labels_nonempty (agreesOff_refl D.before D.labels)
    (agreesOff_symm D.agreesOff_before_after) hcov ev D.agreesOff_before_after
    (eq_zero_of_mem_agreeing hH B.chain _).1 (eq_zero_of_mem_agreeing hH B.chain _).2 he hl hl₂ hs
    ht Wi (fun x => hq₂'.isBaseChangeMap hl₂ (Wi x))
    (fun _ hr => eq_zero_of_openParam_eq_zero Wi (fun x => ⟨x, hxW x⟩) hr) hloc a hφ hψ


include hfst hs hH in
/-- An element with the square ratio of a map at one exponent has it at every larger one. -/
theorem stageRatio_of_le {ω : B.chain.RunDet D} (he : e ≤ e₂)
    (hfst₂ : (powerStage (B.chain.graphsSumIdeal D.labels)
        (B.chain.agreeing D.agreesOff_before_after) e₂).map
      (LinearMap.fst _ _ _) = (B.chain.graphsSumIdeal D.labels) ^ e₂ • ⊤)
    {r₂ : ℕ} (ht : IsStage B.chain.algebra (B.chain.graphsSumIdeal D.labels)
      (B.chain.agreeing D.agreesOff_before_after)
      (powerStage (B.chain.graphsSumIdeal D.labels)
        (B.chain.agreeing D.agreesOff_before_after) e₂) r₂)
    (hl₂ : (beforeSide f D).IsLattice
      (afterSide f D)
      (adjointComodule k H) e₂ e₂')
    {a : L.module (sideObj (beforeSide f D)) →ₗ[B.chain.algebra]
    L.module (sideObj (afterSide f D))}
    (hω : IsSquareRatio hcov ev (isLattice_self (beforeSide f D)
        (adjointComodule k H) e) hl
      (runReadingFst f D.labels_nonempty (agreesOff_refl D.before D.labels)
        D.agreesOff_before_after e)
      (runReading f D.labels_nonempty (agreesOff_refl D.before D.labels)
        (agreesOff_symm D.agreesOff_before_after) D.agreesOff_before_after e) r a
        (ChainPoint.RunDet.family ω ⟨(_, r), hs⟩)) :
    IsSquareRatio hcov ev (isLattice_self (beforeSide f D)
        (adjointComodule k H) e₂) hl₂
      (runReadingFst f D.labels_nonempty (agreesOff_refl D.before D.labels)
        D.agreesOff_before_after e₂)
      (runReading f D.labels_nonempty (agreesOff_refl D.before D.labels)
        (agreesOff_symm D.agreesOff_before_after) D.agreesOff_before_after e₂) r₂ a
        (ChainPoint.RunDet.family ω ⟨(_, r₂), ht⟩) := by
  have h := existsUnique_stageRatio hcov ev f D hfst₂ ht hl₂ hH a
  refine h.exists.elim fun ψ hψ => ?_
  refine (congrArg (IsSquareRatio hcov ev _ hl₂ _ _ r₂ a) ?_).mpr hψ
  exact eq_of_carries (eq_zero_of_mem_agreeing hH B.chain _).1
    (eq_zero_of_mem_agreeing hH B.chain _).2 (isCompatible_family hH B.chain ω)
    (s := ⟨(_, r), hs⟩) (t := ⟨(_, r₂), ht⟩) (powerStage_anti he D.agreesOff_before_after) rfl
    fun m hm => by
      subst hm
      exact carries_stageRatio hcov ev f D hfst hs hl hH he hfst₂ ht hl₂ a hω hψ

end Exponents

variable {hcov ev f D} (hH : IsReductive k H)
  {a b : L.module (sideObj (beforeSide f D)) →ₗ[B.chain.algebra]
    L.module (sideObj (afterSide f D))}
  {ω ω' : B.chain.RunDet D}

include hH in
/-- **A map of values has one ratio along a run.** -/
theorem IsRunRatio.eq (h : IsRunRatio hcov ev f D a ω) (h' : IsRunRatio hcov ev f D a ω') :
    ω = ω' := by
  obtain ⟨e₀, he₀⟩ := exists_runExponent f D hH
  obtain ⟨e₁, he₁⟩ := h
  obtain ⟨e₂, he₂⟩ := h'
  obtain ⟨⟨r, hr⟩, ⟨e', hl⟩, hfst⟩ := he₀ (e₀ + e₁ + e₂) (by omega)
  exact eq_of_family_apply_eq hH (s := ⟨(_, r), hr⟩)
    ((existsUnique_stageRatio hcov ev f D hfst hr hl hH a).unique
      (he₁ _ (by omega) r e' hr hl) (he₂ _ (by omega) r e' hr hl))

include hH in
variable (hcov ev f D) in
/-- **Every element of the relative determinant is a ratio.** -/
theorem exists_isRunRatio_eq (ω : B.chain.RunDet D) : ∃ a, IsRunRatio hcov ev f D a ω := by
  obtain ⟨e₀, he₀⟩ := exists_runExponent f D hH
  obtain ⟨⟨r, hs⟩, ⟨e', hl⟩, hfst⟩ := he₀ e₀ le_rfl
  obtain ⟨a, ha⟩ := exists_eq_stageRatio hcov ev f D hfst hs hl hH
    (ChainPoint.RunDet.family ω ⟨(_, r), hs⟩)
  exact ⟨a, e₀, fun e he t e'' ht hlt => stageRatio_of_le hcov ev f D hfst hs hl hH he
    (he₀ e he).2.2 ht hlt ha⟩

include hH in
variable (hcov ev f D) in
set_option maxHeartbeats 800000 in -- instances of quotients of sections
/-- **Ratios along a run form a surjective linear map** to the relative determinant. -/
theorem exists_runRatioMap :
    ∃ Ω : (L.module (sideObj (beforeSide f D)) →ₗ[B.chain.algebra]
    L.module (sideObj (afterSide f D))) →ₗ[B.chain.algebra] B.chain.RunDet D,
      Function.Surjective Ω ∧ ∀ a, IsRunRatio hcov ev f D a (Ω a) := by
  obtain ⟨e₀, he₀⟩ := exists_runExponent f D hH
  obtain ⟨⟨r, hs⟩, ⟨e', hl⟩, hfst⟩ := he₀ e₀ le_rfl
  have := hs.2.1.1
  have := hs.2.1.2.1
  have := hs.2.2.1.1
  have := hs.2.2.1.2.1
  obtain ⟨Φ, hΦ⟩ := exists_squareRatioMap (L := L) (hF := isLattice_self _ (adjointComodule k H) e₀)
    (hG := hl) hcov ev
    (isClassReading_runReadingFst f _ (agreesOff_refl D.before D.labels) _ hH hfst)
    (isClassReading_runReading f _ _ _ _) hs.2.1.2.2 hs.2.2.1.2.2
  obtain ⟨e, he⟩ := exists_stageValueEquiv hH B.chain ⟨(_, r), hs⟩
  let Ω : (L.module (sideObj (beforeSide f D)) →ₗ[B.chain.algebra]
    L.module (sideObj (afterSide f D))) →ₗ[B.chain.algebra] B.chain.RunDet D :=
    e.symm.toLinearMap ∘ₗ Φ
  have hΩ : ∀ a, IsRunRatio hcov ev f D a (Ω a) := fun a =>
    ⟨e₀, fun m hm t m' ht hlt =>
      stageRatio_of_le hcov ev f D hfst hs hl hH hm (he₀ m hm).2.2 ht hlt
      ((congrArg (IsSquareRatio hcov ev _ hl _ _ r a)
        ((he _).symm.trans (e.apply_symm_apply (Φ a)))).mpr (hΦ a))⟩
  exact ⟨Ω, fun ω => (exists_isRunRatio_eq hcov ev f D hH ω).imp fun a ha =>
    (hΩ a).eq hH ha, hΩ⟩

end LanglandsTheory

end
