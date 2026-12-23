import Canon.LanglandsStatement.RootedCrossChain
import Canon.Lemmas.LanglandsTheory.DiscSectionsExamples.SpecialLinear
import Canon.Lemmas.LanglandsStatement.CrossChain.Colours
import Canon.Lemmas.FurtherNotions.CrossChains.TorusPush

/-!
# A step for `SL₂` with a root of its relative determinant

The matrices `diag(c, c⁻¹)` act on a step for `SL₂` that multiplies them into its relative
determinant by `c⁸`.  So over each of them there are exactly two automorphisms of a square root of
the relative determinant, the multiplications by `c⁴` and by `-c⁴`, and they compose by multiplying.

## Main definitions

* `FurtherNotions.CrossChains.scaleHom`: multiplying the root of a chain with one run by a scalar.

## Main results

* `FurtherNotions.CrossChains.exists_eq_scaleHom`: there are no other morphisms.
* `FurtherNotions.CrossChains.exists_rootedStep`: the step as a chain with roots.
* `FurtherNotions.CrossChains.exists_rootedColourStep`: the same over an operation with a colour as
  output.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat HopfAlgebra
open scoped TensorProduct

namespace FurtherNotions.CrossChains

open LanglandsStatement FactorisationOperation SatakeTheory LanglandsTheory
open LanglandsTheory.RunDetExamples

section OneRun

/-- One run does not split. -/
theorem not_isSplit {ρ : FactorisationOperation.{w}} [Subsingleton (RootSet ρ)]
    {D₁ D₂ D₃ : RootSet ρ} : ¬ RootSet.IsSplit D₁ D₂ D₃ := fun h => by
  obtain ⟨a, ha⟩ := D₁.nonempty
  exact Set.disjoint_left.1 h.disjoint ha (Subsingleton.elim D₁ D₂ ▸ ha)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- A module of dimension one over a ring that is a field is the ring. -/
theorem nonempty_linearEquiv {R M : Type*} [CommRing R] (hR : IsField R) [AddCommGroup M]
    [Module R M] (h : Module.finrank R M = 1) : Nonempty (R ≃ₗ[R] M) := by
  let := hR.toField
  exact Module.nonempty_linearEquiv_iff_finrank_eq_one.2 h

/-- **A chain over a field with one run**, whose relative determinant has dimension one, has a
root. -/
theorem exists_rootedChainPoint {P : ChainPoint.{u, w} X (hopfGroup k H)} (hP : IsField P.algebra)
    [Subsingleton (RootSet P.operation)] (h : ∀ D, Module.finrank P.algebra (P.RunDet D) = 1) :
    ∃ A : RootedChainPoint.{u, w} k H X, A.chain = P := by
  let e D := (nonempty_linearEquiv hP (h D)).some
  exact ⟨{  chain := P
            root := fun _ => ModuleCat.of P.algebra P.algebra
            invertible := fun _ => inferInstanceAs (Module.Invertible P.algebra P.algebra)
            square := fun D => ((TensorProduct.lid P.algebra P.algebra).trans (e D)).toLinearMap
            square_bijective := fun D =>
              ((TensorProduct.lid P.algebra P.algebra).trans (e D)).bijective
            mul := fun h => (not_isSplit h).elim
            mul_bijective := fun h => (not_isSplit h).elim
            square_mul := fun h => (not_isSplit h).elim
            mul_mul := fun h => (not_isSplit h).elim
            mul_swap := fun h => (not_isSplit h).elim }, rfl⟩

variable {A : RootedChainPoint.{u, w} k H X} [Subsingleton (RootSet A.chain.operation)]
  {g : ChainPoint.Hom A.chain A.chain}

/-- The run lies over itself. -/
theorem isComap_self (g : ChainPoint.Hom A.chain A.chain) (D D' : RootSet A.chain.operation) :
    RootSet.IsComap g.operation D D' := by
  obtain rfl := Subsingleton.elim (RootSet.comap g.operation D') D
  exact RootSet.isComap_comap g.operation D'

variable (hg : ∀ r, g.map.hom r = r)

/-- Multiplication of the root by a scalar, over a morphism that fixes the algebra. -/
def scaleRoot (s : A.chain.algebra) (D D' : RootSet A.chain.operation) :
    A.root D →ₛₗ[g.map.hom.toRingHom] A.root D' where
  toFun x := s • A.rootCast (Subsingleton.elim D D') x
  map_add' x y := by rw [map_add, smul_add]
  map_smul' r x := by
    rw [map_smul, smul_comm]
    exact congrArg (· • s • A.rootCast _ x) (hg r).symm

/-- **Multiplication of the root by a scalar**, over a morphism that multiplies the relative
determinant by the square of the scalar. -/
def scaleHom (s : A.chain.algebraˣ) (hs : ∀ {D : RootSet A.chain.operation}
      (h : RootSet.IsComap g.operation D D) (ω : A.chain.RunDet D),
        ChainPoint.IsRunPushed g h ω ((s : A.chain.algebra) ^ 2 • ω)) : A ⟶ A where
  chain := g
  root {D D'} _ := scaleRoot hg s D D'
  span_root {D D'} h := by
    obtain rfl := Subsingleton.elim D D'
    refine top_unique fun x _ => Submodule.subset_span ⟨(↑s⁻¹ : A.chain.algebra) • x, ?_⟩
    change (s : A.chain.algebra) • (↑s⁻¹ : A.chain.algebra) • x = x
    rw [smul_smul, s.mul_inv, one_smul]
  root_square {D D'} h x y := by
    obtain rfl := Subsingleton.elim D D'
    have key := hs h (A.square D (x ⊗ₜ y))
    rw [← map_smul, pow_two, ← TensorProduct.smul_tmul_smul] at key
    exact key
  root_mul _ _ _ h := (not_isSplit h).elim

/-- **There are no other morphisms**: over a morphism that multiplies the relative determinant by
`a` every morphism multiplies the root by a scalar with the square `a`. -/
theorem exists_eq_scaleHom [Nonempty (RootSet A.chain.operation)] {a : A.chain.algebraˣ}
    (ha : ∀ {D : RootSet A.chain.operation} (h : RootSet.IsComap g.operation D D)
      (ω ζ : A.chain.RunDet D),
        ChainPoint.IsRunPushed g h ω ζ ↔ ζ = (a : A.chain.algebra) • ω)
    {f : A ⟶ A} (hf : f.chain = g) :
    ∃ (s : A.chain.algebraˣ) (hs : s ^ 2 = a), f = scaleHom hg s fun h ω => (ha h _ _).2 (by
      rw [← hs, Units.val_pow_eq_pow_val]) := by
  obtain ⟨g', r, hr, hq, hm⟩ := f
  obtain rfl : g' = g := hf
  obtain ⟨D⟩ := ‹Nonempty (RootSet A.chain.operation)›
  have h := isComap_self g' D D
  have := A.invertible D
  have : Module.Invertible A.chain.algebra (A.chain.RunDet D) :=
    .congr (LinearEquiv.ofBijective (A.square D) (A.square_bijective D))
  let ψ : Module.End A.chain.algebra (A.root D) :=
    { toFun := r h
      map_add' := (r h).map_add
      map_smul' := fun c x => ((r h).map_smulₛₗ c x).trans (congrArg (· • r h x) (hg c)) }
  obtain ⟨s, hs⟩ := (Module.Invertible.toModuleEnd_bijective A.chain.algebra (A.root D)).2 ψ
  have hφ : ∀ x, r h x = s • x := fun x => (LinearMap.congr_fun hs x).symm
  have hsa : s ^ 2 = a := by
    refine FaithfulSMul.eq_of_smul_eq_smul (α := A.chain.RunDet D) fun ω => ?_
    obtain ⟨t, rfl⟩ := (A.square_bijective D).2 ω
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, smul_zero, smul_zero]
    | add a b ha hb => rw [map_add, smul_add, smul_add, ha, hb]
    | tmul x y =>
      refine Eq.trans ?_ ((ha h _ _).1 (hq h x y))
      rw [← map_smul, hφ, hφ, pow_two, ← TensorProduct.smul_tmul_smul]
  have hu : IsUnit s := isUnit_of_mul_isUnit_left ((pow_two s).symm.trans hsa ▸ a.isUnit)
  refine ⟨hu.unit, Units.ext hsa, RootedChainPoint.Hom.ext' rfl fun {D₁ D₂} h h' x => ?_⟩
  obtain rfl := Subsingleton.elim D D₁
  obtain rfl := Subsingleton.elim D D₂
  exact hφ x

end OneRun

section Scalars

variable {k : Type*} [Field k]

/-- The scalar `±c⁴`. -/
def rootScalar (ε : ℤˣ) (c : kˣ) : kˣ :=
  Units.map (Int.castRingHom k : ℤ →* k) ε * c ^ 4

theorem rootScalar_sq (ε : ℤˣ) (c : kˣ) : rootScalar ε c ^ 2 = c ^ 8 := by
  rw [rootScalar, mul_pow, ← map_pow, Int.units_sq, map_one, one_mul, ← pow_mul]

theorem rootScalar_mul (ε ε' : ℤˣ) (c c' : kˣ) :
    rootScalar ε c * rootScalar ε' c' = rootScalar (ε * ε') (c * c') := by
  rw [rootScalar, rootScalar, rootScalar, map_mul, mul_pow, mul_mul_mul_comm]

end Scalars

section EighthPower

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- The units of the field act on a chain over its identity and multiply relative determinants by
their eighth powers. -/
structure IsEighthPower {P : ChainPoint.{u, w} X (hopfGroup k H)} (t : kˣ → ChainPoint.Hom P P) :
    Prop where
  operation_eq (c : kˣ) : (t c).operation = 𝟙 P.operation
  map_apply (c : kˣ) (r : P.algebra) : (t c).map.hom r = r
  comp (c c' : kˣ) : ChainPoint.Hom.comp (t c) (t c') = t (c * c')
  isRunPushed_iff (c : kˣ) {D : RootSet P.operation} (h : RootSet.IsComap (t c).operation D D)
    (ω ζ : P.RunDet D) :
      ChainPoint.IsRunPushed (t c) h ω ζ ↔ ζ = algebraMap k P.algebra ((c : k) ^ 8) • ω

variable {A : RootedChainPoint.{u, w} k H X} [Subsingleton (RootSet A.chain.operation)]
  {t : kˣ → ChainPoint.Hom A.chain A.chain} (ht : IsEighthPower t)

/-- The morphism over `t c` that multiplies the root by `±c⁴`. -/
def stepHom (ε : ℤˣ) (c : kˣ) : A ⟶ A :=
  scaleHom (g := t c) (ht.map_apply c) (Units.map (algebraMap k A.chain.algebra : k →* _)
    (rootScalar ε c)) fun h ω => (ht.isRunPushed_iff c h _ _).2 (congrArg (· • ω) (by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, rootScalar_sq]
      rfl))

theorem stepHom_root (ε : ℤˣ) (c : kˣ) {D : RootSet A.chain.operation}
    (h : RootSet.IsComap (t c).operation D D) (x : A.root D) :
    RootedChainPoint.Hom.root (stepHom ht ε c) h x =
      algebraMap k A.chain.algebra ((ε : ℤ) * c ^ 4) • x := by
  refine Eq.trans (b := algebraMap k A.chain.algebra (rootScalar ε c) • x) rfl ?_
  simp [rootScalar]

/-- These morphisms multiply. -/
theorem stepHom_comp (ε ε' : ℤˣ) (c c' : kˣ) :
    stepHom ht ε c ≫ stepHom ht ε' c' = stepHom ht (ε * ε') (c * c') := by
  refine RootedChainPoint.Hom.ext' (ht.comp c c') fun {D D'} h h' x => ?_
  obtain rfl := Subsingleton.elim D D'
  refine (RootedChainPoint.Hom.comp_root (D' := D) (stepHom ht ε c) (stepHom ht ε' c') h
    (isComap_self _ _ _) (isComap_self _ _ _) x).trans ?_
  change algebraMap k A.chain.algebra (rootScalar ε' c') •
    algebraMap k A.chain.algebra (rootScalar ε c) • x =
      algebraMap k A.chain.algebra (rootScalar (ε * ε') (c * c')) • x
  rw [smul_smul, ← map_mul, ← rootScalar_mul, Units.val_mul, mul_comm (rootScalar ε c : k)]

/-- There are two morphisms over `t c`. -/
theorem chain_eq_iff [IsDomain A.chain.algebra] [Nonempty (RootSet A.chain.operation)] {c : kˣ}
    {f : A ⟶ A} :
    RootedChainPoint.Hom.chain f = t c ↔ f = stepHom ht 1 c ∨ f = stepHom ht (-1) c := by
  refine ⟨fun hf => ?_, fun h => h.elim (fun h => h ▸ rfl) fun h => h ▸ rfl⟩
  let φ : kˣ →* A.chain.algebraˣ := Units.map (algebraMap k A.chain.algebra : k →* _)
  obtain ⟨s, hs, rfl⟩ := exists_eq_scaleHom (ht.map_apply c) (a := φ (c ^ 8))
    (fun h ω ζ => (ht.isRunPushed_iff c h ω ζ).trans (by rw [← Units.val_pow_eq_pow_val]; rfl)) hf
  have h8 : s ^ 2 = φ (c ^ 4) ^ 2 := by rw [hs, ← map_pow, ← pow_mul]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (congrArg Units.val h8) with h | h
  · obtain rfl : s = φ (rootScalar 1 c) := Units.ext (h.trans (by simp [rootScalar]))
    exact .inl rfl
  · obtain rfl : s = φ (rootScalar (-1) c) := Units.ext (h.trans (by simp [rootScalar, φ]))
    exact .inr rfl

/-- They differ. -/
theorem stepHom_ne [CharZero k] [Nontrivial A.chain.algebra]
    [Nonempty (RootSet A.chain.operation)] (c : kˣ) : stepHom ht 1 c ≠ stepHom ht (-1) c :=
  fun h => by
  obtain ⟨D⟩ := ‹Nonempty (RootSet A.chain.operation)›
  have := A.invertible D
  have key : ∀ {f g : A ⟶ A}, f = g → ∀ (hf : RootSet.IsComap f.chain.operation D D)
      (hg : RootSet.IsComap g.chain.operation D D) (x : A.root D), f.root hf x = g.root hg x :=
    fun e => by subst e; intros; rfl
  have h1 : algebraMap k A.chain.algebra (rootScalar 1 c) =
      algebraMap k A.chain.algebra (rootScalar (-1) c) :=
    FaithfulSMul.eq_of_smul_eq_smul (α := A.root D) fun x =>
      key h (isComap_self (t c) D D) (isComap_self (t c) D D) x
  rw [(algebraMap k A.chain.algebra).injective.eq_iff] at h1
  simp [rootScalar, self_eq_neg] at h1

end EighthPower

/-- A step has one run. -/
instance : Unique (RootSet oneStep.{w}) where
  default := stepRun
  uniq D := RootSet.ext (D.nonempty.elim fun a ha => Set.eq_univ_of_forall fun b =>
    Subsingleton.elim (α := Fin 1) a b ▸ ha)

variable {k : Type} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- The step at a point of a curve has a root, and the diagonal matrices multiply its relative
determinant by eighth powers. -/
theorem exists_isEighthPower (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ (A : RootedChainPoint.{0, w} k (SpecialLinearFunctions k 2) X)
      (t : kˣ → ChainPoint.Hom A.chain A.chain), A.chain.operation = oneStep ∧
        IsField A.chain.algebra ∧ IsEighthPower t ∧ ∀ D, Nontrivial (A.chain.RunDet D) := by
  have := LanglandsTheory.DiscSections.flat_hopfGroup k (SpecialLinearFunctions k 2)
  have := LanglandsTheory.DiscSections.locallyOfFinitePresentation_hopfGroup k
    (SpecialLinearFunctions k 2)
  have hP : ∃ (P : ChainPoint.{0, w} X (hopfGroup k (SpecialLinearFunctions k 2)))
      (t : kˣ → ChainPoint.Hom P P), P.operation = oneStep ∧ IsField P.algebra ∧
        IsEighthPower t ∧ ∀ D, Module.finrank P.algebra (P.RunDet D) = 1 := by
    obtain ⟨u, hu, h⟩ := exists_isRunPushed_iff.{w} x
    have hD : ∀ D : RootSet (sl2Chain u).operation, D = chainRun x u := fun D =>
      Subsingleton.elim (α := RootSet oneStep.{w}) _ _
    refine ⟨sl2Chain u, torusHom u, rfl, Field.toIsField k, ⟨fun _ => rfl, fun _ _ => rfl,
      torusHom_comp u, fun c D hc ω ζ => ?_⟩, fun D => hD D ▸ hu⟩
    obtain rfl := hD D
    rw [show algebraMap k (sl2Chain u).algebra ((c : k) ^ 8) =
      (show (sl2Chain u).algebra from (c : k)) ^ 8 from
        map_pow (algebraMap k (sl2Chain u).algebra) _ 8]
    exact h c hc ω ζ
  obtain ⟨P, t, hop, hP, ht, hD⟩ := hP
  have : Subsingleton (RootSet P.operation) := by
    rw [hop]
    infer_instance
  obtain ⟨A, rfl⟩ := exists_rootedChainPoint hP hD
  have := hP.nontrivial
  exact ⟨A, t, hop, hP, ht, fun D => Module.nontrivial_of_finrank_pos ((hD D).symm ▸ one_pos)⟩

variable [CharZero k]

/-- **A step with a root of its relative determinant, and its automorphisms**: at a point of a curve
there is a step for `SL₂` whose relative determinant is not zero and is multiplied by `c⁸` under the
matrices `diag(c, c⁻¹)`.  Over each of them there are two automorphisms of the root, the
multiplications by `c⁴` and by `-c⁴`, and composing them multiplies the scalars. -/
theorem exists_rootedStep (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ (A : RootedChainPoint.{0, w} k (SpecialLinearFunctions k 2) X)
      (D : RootSet A.chain.operation) (t : kˣ → ChainPoint.Hom A.chain A.chain)
      (f : ℤˣ → kˣ → (A ⟶ A)),
      Nontrivial (A.chain.RunDet D) ∧
      (∀ c h (ω ζ : A.chain.RunDet D), ChainPoint.IsRunPushed (t c) h ω ζ ↔
        ζ = algebraMap k A.chain.algebra (c ^ 8) • ω) ∧
      (∀ c (g : A ⟶ A), RootedChainPoint.Hom.chain g = t c ↔ g = f 1 c ∨ g = f (-1) c) ∧
      (∀ c, f 1 c ≠ f (-1) c) ∧
      (∀ ε c h (v : A.root D), RootedChainPoint.Hom.root (D := D) (D' := D) (f ε c) h v =
        algebraMap k A.chain.algebra ((ε : ℤ) * c ^ 4) • v) ∧
      ∀ ε ε' c c', f ε c ≫ f ε' c' = f (ε * ε') (c * c') := by
  obtain ⟨A, t, hop, hP, ht, hD⟩ := exists_isEighthPower.{w} x
  obtain ⟨hu⟩ : Nonempty (Unique (RootSet A.chain.operation)) := by
    rw [hop]
    exact ⟨inferInstance⟩
  have := hP.isDomain
  exact ⟨A, default, t, stepHom ht, hD _, fun c h ω ζ => ht.isRunPushed_iff c h ω ζ,
    fun c g => chain_eq_iff ht, stepHom_ne ht, fun ε c h v => stepHom_root ht ε c h v,
    stepHom_comp ht⟩

/-- **A step over an operation with a colour as output, with a root of its relative determinant**:
the matrices `diag(c, c⁻¹)` multiply the relative determinant by `c⁸`.  Over each of them there are
two automorphisms of the root, the multiplications by `c⁴` and by `-c⁴`, and composing them
multiplies the scalars. -/
theorem exists_rootedColourStep (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ (B : RootedColourChain.{0, w} k (SpecialLinearFunctions k 2) X)
      (D : RootSet B.colourChain.chain.operation) (t : kˣ → (B.colourChain ⟶ B.colourChain))
      (f : ℤˣ → kˣ → (B ⟶ B)),
      Nontrivial (B.colourChain.chain.RunDet D) ∧
      (∀ c h (ω ζ : B.colourChain.chain.RunDet D),
        ChainPoint.IsRunPushed (ColourChain.Hom.chain (t c)) h ω ζ ↔
          ζ = algebraMap k B.colourChain.chain.algebra (c ^ 8) • ω) ∧
      (∀ c (g : B ⟶ B), RootedColourChain.Hom.colourChain g = t c ↔ g = f 1 c ∨ g = f (-1) c) ∧
      (∀ c, f 1 c ≠ f (-1) c) ∧
      (∀ ε c h (v : B.rootModule D),
        RootedChainPoint.Hom.root (D := D) (D' := D) (RootedColourChain.Hom.point (f ε c)) h v =
          algebraMap k B.colourChain.chain.algebra ((ε : ℤ) * c ^ 4) • v) ∧
      ∀ ε ε' c c', f ε c ≫ f ε' c' = f (ε * ε') (c * c') := by
  obtain ⟨A, t, hop, hP, ht, hD⟩ := exists_isEighthPower.{w} x
  obtain ⟨hu⟩ : Nonempty (Unique (RootSet A.chain.operation)) := by
    rw [hop]
    exact ⟨inferInstance⟩
  have := hP.isDomain
  let τ : ColourOperation.{w} := CrossChainSanity.colourOperation 0 true
  have hτ : A.chain.operation = ColourOperation.toFactorisation.obj τ := hop
  have h1 : ∀ c, eqToHom hτ.symm ≫ (t c).operation ≫ eqToHom hτ =
      ColourOperation.toFactorisation.map (𝟙 τ) := fun c => by
    rw [ht.operation_eq, Category.id_comp, eqToHom_trans]
    exact (ColourOperation.toFactorisation.map_id τ).symm
  have hE : IsEighthPower (P := (RootedColourChain.colourChain ⟨τ, A, hτ⟩).chain) t := ht
  refine ⟨⟨τ, A, hτ⟩, default, fun c => ⟨𝟙 τ, t c, h1 c⟩, fun ε c => ⟨𝟙 τ, stepHom ht ε c, h1 c⟩,
    hD _, fun c h ω ζ => hE.isRunPushed_iff c h ω ζ,
    fun c g => ⟨fun h => ?_, fun h => h.elim (fun h => h ▸ rfl) fun h => h ▸ rfl⟩,
    fun c h => stepHom_ne ht c (congrArg RootedColourChain.Hom.point h),
    fun ε c h v => stepHom_root ht ε c h v,
    fun ε ε' c c' => RootedColourChain.Hom.ext' (Category.id_comp _) (stepHom_comp ht ε ε' c c')⟩
  have h₁ : RootedColourChain.Hom.operation g = 𝟙 τ := congrArg ColourChain.Hom.operation h
  exact ((chain_eq_iff ht).1 (congrArg ColourChain.Hom.chain h)).imp
    (RootedColourChain.Hom.ext' h₁) (RootedColourChain.Hom.ext' h₁)

end FurtherNotions.CrossChains

end
