import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.RatioProducts
import Canon.Lemmas.LanglandsSpectral.HK.CrossRestriction
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.SemilinearLines
import Canon.LanglandsStatement.GlobalAutomorphicPoints

/-!
# Roots on discs under a chain with roots on the curve

Given a map from the chain of a chain with roots on the curve to a chain on discs, the base
changes of the ratios of roots at the cuts of the runs are roots of the relative determinants of
the runs, so the map lifts to chains with roots.  Over a smooth projective curve every map of
operations to a colour and of algebras has such a map of chains over it.

## Main results

* `LanglandsTheory.exists_rootedCrossChain_over`
* `LanglandsTheory.rootedCrossChain_exists_lift`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry MonoidalCategory ClassicalLanglands LanglandsStatement
open LanglandsSpectral
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, w} L}
  {A : RootedGlobalChain.{u, w} L}

/-- The ratio of a composite of two products of roots composes the ratios of the two. -/
theorem isRunComposite_ratio (hχ : IsDetRatio χ) {B : ColourChain.{u, w} X (hopfGroup k H)}
    (f : CrossChain A.chain B) {D₁ D₂ D₃ : RootSet B.chain.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) {u₁ v₁ : f.RootRatio D₁} {u₂ v₂ : f.RootRatio D₂}
    {w₁ : f.LineRatio L D₁.before D₁.after rfl rfl}
    {w₂ : f.LineRatio L D₂.before D₂.after rfl rfl}
    {w₃ : f.LineRatio L D₃.before D₃.after rfl rfl} (h₁ : f.IsRatioProduct D₁ u₁ v₁ w₁)
    (h₂ : f.IsRatioProduct D₂ u₂ v₂ w₂)
    (h₃ : f.IsRatioProduct D₃ (f.composeRatio h u₁ u₂) (f.composeRatio h v₁ v₂) w₃) :
    B.chain.IsRunComposite h (χ f D₁ w₁) (χ f D₂ w₂) (χ f D₃ w₃) := by
  let m : GlobalCut A.chain.operation := f.cut h.middle rfl
  have eb : f.cutBefore D₃ = f.cutBefore D₁ := f.cutBefore_split h
  have em₁ : m = f.cutAfter D₁ := f.cut_eq_of_le h.middle_le_left D₁.labels_nonempty rfl rfl
  have em₂ : m = f.cutBefore D₂ := f.cut_eq_of_le h.middle_le_right D₂.labels_nonempty rfl rfl
  have ea : f.cutAfter D₃ = f.cutAfter D₂ :=
    f.cut_eq_of_le h.after_le_right D₂.labels_nonempty rfl rfl
  obtain ⟨a₀, ha, ha'⟩ := CrossChain.exists_carried (A := A) eb em₁
    ((congrArg Subtype.val eb).le.trans (GlobalNode.lift_id _).ge)
    ((congrArg Subtype.val em₁).le.trans (GlobalNode.lift_id _).ge) u₁ v₁ w₁ h₁
  obtain ⟨b₀, hb, hb'⟩ := CrossChain.exists_carried (A := A) em₂ ea
    ((congrArg Subtype.val em₂).le.trans (GlobalNode.lift_id _).ge)
    ((congrArg Subtype.val ea).le.trans (GlobalNode.lift_id _).ge) u₂ v₂ w₂ h₂
  let a : f.LineRatio L D₃.before h.middle rfl rfl := a₀
  let b : f.LineRatio L h.middle D₃.after rfl rfl := b₀
  have e : w₃ = b ∘ₗ a := by
    let s : A.rootModule (f.cutBefore D₃) →ₗ[A.chain.algebra] A.rootModule (f.cutBefore D₃)
        →ₗ[A.chain.algebra] A.lineModule (f.cutBefore D₃) := A.square (f.cutBefore D₃)
    have hs : Function.Surjective (TensorProduct.lift s) := A.square_surjective _
    refine LinearMap.ext fun z => ?_
    obtain ⟨t, rfl⟩ := hs z
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul x y =>
      rw [TensorProduct.lift.tmul]
      refine (h₃ x y).trans ?_
      symm
      refine (congrArg b₀ (ha' x y)).trans ((hb' _ _).trans ?_)
      simp [CrossChain.composeRatio, RootedGlobalChain.rootCast_rootCast]
  rw [e]
  exact hχ.split f h a b w₁ w₂ ha hb

/-- Base changes of the ratios of roots have the laws of roots of relative determinants. -/
theorem exists_runRoots (hχ : IsDetRatio χ) {B₀ : ColourChain.{u, w} X (hopfGroup k H)}
    (hinv : ∀ D, Module.Invertible B₀.chain.algebra (B₀.chain.RunDet D))
    (hmul : ∀ {D₁ D₂ D₃ : RootSet B₀.chain.operation} (h : RootSet.IsSplit D₁ D₂ D₃),
      ∃ c : B₀.chain.RunDet D₁ ⊗[B₀.chain.algebra] B₀.chain.RunDet D₂ →ₗ[B₀.chain.algebra]
          B₀.chain.RunDet D₃,
        ∀ a₁ a₂ a₃, B₀.chain.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
    (f : CrossChain A.chain B₀) :
    ∃ (N : RootSet B₀.chain.operation → ModuleCat.{u} B₀.chain.algebra)
      (_ : ∀ D, Module.Invertible B₀.chain.algebra (N D)) (sq : ∀ D, B₀.chain.SquareMap D (N D))
      (μ : ∀ {D₁ D₂ D₃}, RootSet.IsSplit D₁ D₂ D₃ →
        N D₁ ⊗[B₀.chain.algebra] N D₂ →ₗ[B₀.chain.algebra] N D₃)
      (i : ∀ D, f.RootRatio D →ₛₗ[f.map.hom.toRingHom] N D),
      (∀ D, ChainPoint.SquareMap.IsBijective (sq D)) ∧
      (∀ {D₁ D₂ D₃} (h : RootSet.IsSplit D₁ D₂ D₃), Function.Bijective (μ h) ∧
        B₀.chain.IsSquareMul h (sq D₁) (sq D₂) (sq D₃) (μ h) ∧
        ∀ u v, i D₃ (f.composeRatio h u v) = μ h (i D₁ u ⊗ₜ i D₂ v)) ∧
      (∀ {D₁ D₂ D₃ D₁₂ D₂₃ D} (h₁₂ : RootSet.IsSplit D₁ D₂ D₁₂) (h : RootSet.IsSplit D₁₂ D₃ D)
        (h₂₃ : RootSet.IsSplit D₂ D₃ D₂₃) (h' : RootSet.IsSplit D₁ D₂₃ D),
        ChainPoint.IsAssociativeMul (μ h₁₂) (μ h) (μ h₂₃) (μ h')) ∧
      (∀ {D₁ D₂ D₃} (h : RootSet.IsSplit D₁ D₂ D₃) (h' : RootSet.IsSplit D₂ D₁ D₃),
        ChainPoint.IsSwappedMul (μ h) (μ h')) ∧
      (∀ D, Submodule.span B₀.chain.algebra (Set.range (i D)) = ⊤) ∧
      ∀ D, f.RootSquaresTo (i D) (sq D) (χ f D) := by
  have : ∀ D, Module.Invertible A.chain.algebra (f.RootRatio D) := invertible_rootRatio f
  choose N i hN hi using fun D : RootSet B₀.chain.operation =>
    exists_baseChange_line f.map.hom.toRingHom (ModuleCat.of A.chain.algebra (f.RootRatio D))
  choose P hP hP' using exists_productRatio f
  choose sq hsq using fun D => exists_tensor_extension (hi D) (hi D) (P D) (χ f D)
  choose K hK hK' using fun {D₁ D₂ D₃ : RootSet B₀.chain.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) => exists_composeRatio_tensor f h
  choose μ hμ using fun {D₁ D₂ D₃ : RootSet B₀.chain.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) => exists_tensor_extension (hi D₁) (hi D₂) (K h) (i D₃)
  have hμ' : ∀ {D₁ D₂ D₃ : RootSet B₀.chain.operation} (h : RootSet.IsSplit D₁ D₂ D₃) u v,
      μ h (i D₁ u ⊗ₜ i D₂ v) = i D₃ (f.composeRatio h u v) := fun h u v =>
    (hμ h u v).trans (congrArg _ (hK' h u v))
  refine ⟨N, hN, sq, fun h => μ h, i, fun D => ?_, fun {D₁ D₂ D₃} h => ⟨?_, ?_, ?_⟩, ?_, ?_, hi, ?_⟩
  · have := hinv D
    exact bijective_of_tensor_extension (hP D) (hχ.span_range f D) (hsq D)
  · exact bijective_of_tensor_extension (hK h) (hi D₃) (hμ h)
  · obtain ⟨c, hc⟩ := hmul h
    intro x₁ y₁ x₂ y₂
    refine (hc _ _ _).2 ?_
    have key : (sq D₃).comp (TensorProduct.map (μ h) (μ h)) =
        c.comp ((TensorProduct.map (sq D₁) (sq D₂)).comp
          (TensorProduct.tensorTensorTensorComm B₀.chain.algebra (N D₁) (N D₂) (N D₁)
            (N D₂)).toLinearMap) := by
      refine tensor_ext_of_span (span_range_tensorMap (hi D₁) (hi D₂))
        (span_range_tensorMap (hi D₁) (hi D₂)) fun p q => ?_
      induction p using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.zero_tmul]
      | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
      | tmul u₁ u₂ =>
        induction q using TensorProduct.induction_on with
        | zero => simp only [map_zero, TensorProduct.tmul_zero]
        | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
        | tmul v₁ v₂ =>
          change sq D₃ (μ h (i D₁ u₁ ⊗ₜ i D₂ u₂) ⊗ₜ μ h (i D₁ v₁ ⊗ₜ i D₂ v₂)) =
            c (sq D₁ (i D₁ u₁ ⊗ₜ i D₁ v₁) ⊗ₜ sq D₂ (i D₂ u₂ ⊗ₜ i D₂ v₂))
          rw [hμ' h, hμ' h, hsq, hsq, hsq]
          exact (hc _ _ _).1
            (isRunComposite_ratio hχ f h (hP' D₁ _ _) (hP' D₂ _ _) (hP' D₃ _ _))
    exact LinearMap.congr_fun key ((x₁ ⊗ₜ x₂) ⊗ₜ (y₁ ⊗ₜ y₂))
  · exact fun u v => (hμ' h u v).symm
  · intro D₁ D₂ D₃ D₁₂ D₂₃ D h₁₂ h h₂₃ h' x y z
    have key : (μ h).comp (TensorProduct.map (μ h₁₂) LinearMap.id) =
        (μ h').comp ((TensorProduct.map LinearMap.id (μ h₂₃)).comp
          (TensorProduct.assoc B₀.chain.algebra (N D₁) (N D₂) (N D₃)).toLinearMap) := by
      refine tensor_ext_of_span (span_range_tensorMap (hi D₁) (hi D₂)) (hi D₃) fun p c => ?_
      induction p using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.zero_tmul]
      | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
      | tmul a b =>
        change μ h (μ h₁₂ (i D₁ a ⊗ₜ i D₂ b) ⊗ₜ i D₃ c) =
          μ h' (i D₁ a ⊗ₜ μ h₂₃ (i D₂ b ⊗ₜ i D₃ c))
        rw [hμ' h₁₂, hμ' h, hμ' h₂₃, hμ' h']
        exact congrArg (i D) (composeRatio_assoc f h₁₂ h h₂₃ h' a b c)
    exact LinearMap.congr_fun key ((x ⊗ₜ y) ⊗ₜ z)
  · intro D₁ D₂ D₃ h h' x y
    have key : (μ h').comp (TensorProduct.comm B₀.chain.algebra (N D₁) (N D₂)).toLinearMap =
        μ h := by
      refine tensor_ext_of_span (hi D₁) (hi D₂) fun a b => ?_
      change μ h' (i D₂ b ⊗ₜ i D₁ a) = _
      rw [hμ' h', hμ' h]
      exact congrArg (i D₃) (composeRatio_swap f h h' a b)
    exact LinearMap.congr_fun key (x ⊗ₜ y)
  · intro D u v w hw
    have e : P D (u ⊗ₜ v) = w := LinearMap.ext fun z => by
      obtain ⟨t, rfl⟩ := (A.square_surjective (f.cutBefore D)) z
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | tmul a b =>
        rw [TensorProduct.lift.tmul]
        exact (hP' D u v a b).trans (hw a b).symm
    exact (hsq D u v).trans (congrArg (χ f D) e)

/-- **A map of chains lifts to chains with roots**, when relative determinants of its chain on
discs are invertible and compose. -/
theorem exists_rootedCrossChain_over (hχ : IsDetRatio χ)
    {B₀ : ColourChain.{u, w} X (hopfGroup k H)}
    (hinv : ∀ D, Module.Invertible B₀.chain.algebra (B₀.chain.RunDet D))
    (hmul : ∀ {D₁ D₂ D₃ : RootSet B₀.chain.operation} (h : RootSet.IsSplit D₁ D₂ D₃),
      ∃ c : B₀.chain.RunDet D₁ ⊗[B₀.chain.algebra] B₀.chain.RunDet D₂ →ₗ[B₀.chain.algebra]
          B₀.chain.RunDet D₃,
        ∀ a₁ a₂ a₃, B₀.chain.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
    (f : CrossChain A.chain B₀) :
    ∃ (P : RootedChainPoint.{u, w} k H X)
      (e : P.chain.operation = ColourOperation.toFactorisation.obj B₀.operation)
      (x : RootedCrossChain χ A ⟨B₀.operation, P, e⟩) (hP : P.chain.algebra = B₀.chain.algebra),
      x.chain.operation = f.operation ∧ x.chain.map ≫ eqToHom hP = f.map := by
  obtain ⟨N, hN, sq, μ, i, hb, hμ, hass, hswap, hi, hsq⟩ := exists_runRoots hχ hinv hmul f
  exact ⟨⟨B₀.chain, N, hN, sq, hb, μ, fun h => (hμ h).1, fun h => (hμ h).2.1, hass, hswap⟩,
    B₀.operation_eq, ⟨f, i, hi, hsq, fun h => (hμ h).2.2, hχ⟩, rfl, rfl, Category.comp_id _⟩

/-- A map of chains gives a map to a chain with roots over its operation and algebra. -/
theorem exists_rootedCrossChain_toBase {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio χ)
    {A : RootedGlobalChain.{u, u + 1} L} {B₀ : ColourChain.{u, u + 1} X (hopfGroup k H)}
    (hinv : ∀ D, Module.Invertible B₀.chain.algebra (B₀.chain.RunDet D))
    (hmul : ∀ {D₁ D₂ D₃ : RootSet B₀.chain.operation} (h : RootSet.IsSplit D₁ D₂ D₃),
      ∃ c : B₀.chain.RunDet D₁ ⊗[B₀.chain.algebra] B₀.chain.RunDet D₂ →ₗ[B₀.chain.algebra]
          B₀.chain.RunDet D₃,
        ∀ a₁ a₂ a₃, B₀.chain.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
    (f : CrossChain A.chain B₀) :
    ∃ (B : RootedColourChain.{u, u + 1} k H X) (x : RootedCrossChain χ A B)
      (e : (RootedColourChain.toBase k H X).obj B = (B₀.operation.whole, B₀.chain.algebra)),
      ((x.chain.operation, x.chain.map) : (RootedGlobalChain.toBase L).obj A ⟶
        (RootedColourChain.toBase k H X).obj B) ≫ eqToHom e =
          ((f.operation, f.map) : (RootedGlobalChain.toBase L).obj A ⟶
            (B₀.operation.whole, B₀.chain.algebra)) := by
  obtain ⟨P, e, x, hR, ho, hm⟩ := exists_rootedCrossChain_over hχ hinv hmul f
  obtain ⟨τ, b, hb⟩ := B₀
  obtain ⟨op, R, b₁, b₂, b₃, b₄, b₅, b₆⟩ := b
  dsimp only at hR
  subst hR
  exact ⟨_, x, rfl, Prod.ext ((Category.comp_id _).trans ho)
    ((Category.comp_id _).trans ((Category.comp_id _).symm.trans hm))⟩

end LanglandsTheory

namespace LanglandsTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L}

/-- **Every map of operations to a colour and of algebras has a map to a chain with roots on
discs over it**, for a smooth projective curve, when relative determinants are invertible and
compose. -/
theorem rootedCrossChain_exists_lift
    (hinv : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet P.operation),
      Module.Invertible P.algebra (P.RunDet D))
    (hmul : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
      (h : RootSet.IsSplit D₁ D₂ D₃),
      ∃ c : P.RunDet D₁ ⊗[P.algebra] P.RunDet D₂ →ₗ[P.algebra] P.RunDet D₃,
        ∀ a₁ a₂ a₃, P.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
    (hχ : IsDetRatio χ) (A : RootedGlobalChain.{u, u + 1} L) {τ : ColourOperation.{u + 1}}
    {R : CommAlgCat.{u} k} (f : (RootedGlobalChain.toBase L).obj A ⟶ (τ.whole, R)) :
    ∃ (B : RootedColourChain.{u, u + 1} k H X) (x : RootedCrossChain χ A B)
      (e : (RootedColourChain.toBase k H X).obj B = (τ.whole, R)),
      ((x.chain.operation, x.chain.map) : (RootedGlobalChain.toBase L).obj A ⟶
        (RootedColourChain.toBase k H X).obj B) ≫ eqToHom e = f :=
  exists_rootedCrossChain_toBase hχ
    (hinv (CrossChain.restrictChain A.chain (f.1 : CrossMap A.chain.operation τ) f.2).chain)
    (hmul (CrossChain.restrictChain A.chain (f.1 : CrossMap A.chain.operation τ) f.2).chain)
    (CrossChain.toRestrict A.chain (f.1 : CrossMap A.chain.operation τ) f.2)

end LanglandsTheory
