import Canon.Lemmas.FurtherTheory.StolzTeichner.FamilyMaps
import Canon.Lemmas.FurtherTheory.StolzTeichner.FunctionsSheaf

/-!
# The trivial family of rank one

The functions on a supermanifold with complex functions form a family of topological vector spaces
over it.  Pullback of functions makes the functions on the source the pullback of those on the
target, and multiplication makes the functions their own tensor square.

## Main definitions

* `FurtherTheory.functionsSheaf S`: the family.
* `FurtherTheory.pullbackMap f`: pullback of functions.
* `FurtherTheory.mulBilinear S`: multiplication of functions.

## Main results

* `FurtherTheory.isPullback_pullbackMap`, `FurtherTheory.isTensor_mulBilinear`.
-/

open TopologicalSpace Set

noncomputable section

set_option maxSynthPendingDepth 3

universe u

namespace FurtherTheory

open CSManifold ModuleSheaf

variable {S T : CSManifold.{u}}

theorem nontrivial_functions {U : Opens S.space} {x : S.space} (hx : x ∈ U) :
    Nontrivial (S.functions U) := by
  obtain ⟨t, ht⟩ := S.locallyTrivial x
  exact (t.eval ht hx).toRingHom.domain_nontrivial

/-- The trivial family of rank `1|0` over `S`: the functions themselves. -/
def functionsSheaf (S : CSManifold.{u}) : ModuleSheaf S :=
  let _ : ∀ U, TopologicalSpace (S.functions U) := S.functionsTopology
  have : ∀ U, IsTopologicalAddGroup (S.functions U) := isTopologicalAddGroup_functions
  { sections := fun U => S.functions U
    module := fun _ => Semiring.toModule
    complexModule := fun _ => Algebra.toModule
    isScalarTower := fun _ => IsScalarTower.right
    uniformSpace := fun U => IsTopologicalAddGroup.rightUniformSpace (S.functions U)
    isUniformAddGroup := fun _ => isUniformAddGroup_of_addCommGroup
    completeSpace := completeSpace_functions
    t2Space := t2Space_functions
    locallyConvexSpace := locallyConvexSpace_functions
    continuous_smul := continuous_mul_functions
    parity := fun U => ((flip S).pullback U).toLinearMap
    parity_parity := fun U => (S.functions U).parity_parity
    parity_smul := fun U => map_mul (S.functions U).parity
    continuous_parity := continuous_pullback (flip S)
    restrict := fun h => (S.restrict h).toLinearMap
    restrict_refl := S.restrict_refl
    restrict_restrict := S.restrict_restrict
    restrict_smul := fun h => map_mul (S.restrict h).toAlgHom
    restrict_parity := fun h => (S.restrict h).map_parity
    glue := S.glue
    isInducing_restrict := isInducing_restrict_functions }

/-- Pullback of functions, as a map of families. -/
def pullbackMap (f : CSManifold.Hom T S) : BaseChange f (functionsSheaf S) (functionsSheaf T) where
  app U := (f.pullback U).toAlgHom.toAddMonoidHom
  continuous := continuous_pullback f
  natural h x := f.pullback_restrict h x
  app_smul U a x := map_mul (f.pullback U).toAlgHom a x
  app_parity U x := (f.pullback U).map_parity x

/-- The map `a ↦ a • v` from the functions to a family, for an even section `v`. -/
def smulHom (V : ModuleSheaf S) (v : V.sections ⊤) (hv : V.parity ⊤ v = v) :
    Hom (.id S) (functionsSheaf S) V where
  app U :=
    (LinearMap.toSpanSingleton (S.functions U) (V.sections U) (V.restrict le_top v)).toAddMonoidHom
  continuous U := by
    let := S.functionsTopology U
    exact (V.continuous_smul U).comp (Continuous.prodMk continuous_id continuous_const)
  natural {U U'} h x := by
    change (S.restrict h x) • V.restrict le_top v =
      V.restrict h ((show S.functions U' from x) • V.restrict le_top v)
    rw [V.restrict_smul, V.restrict_restrict]
  app_smul U a x := mul_smul a (show S.functions U from x) (V.restrict le_top v)
  app_parity U x := by
    change (S.functions U).parity x • V.restrict le_top v =
      V.parity U ((show S.functions U from x) • V.restrict le_top v)
    rw [V.parity_smul, ← V.restrict_parity, hv]

theorem smulHom_one (V : ModuleSheaf S) (v : V.sections ⊤) (hv : V.parity ⊤ v = v) :
    (smulHom V v hv).app ⊤ (1 : S.functions ⊤) = v :=
  (one_smul (S.functions ⊤) _).trans (V.restrict_refl ⊤ v)

/-- A map out of the functions is determined by its value at one. -/
theorem hom_apply {V : ModuleSheaf S} (L : Hom (.id S) (functionsSheaf S) V) {U}
    (x : S.functions U) :
    L.app U x = x • V.restrict le_top (L.app ⊤ (1 : S.functions ⊤)) :=
  ((congrArg (L.app U) (mul_one x).symm).trans (L.app_smul U x (1 : S.functions U))).trans
    (congrArg (x • ·) ((congrArg (L.app U) (map_one (S.restrict le_top).toAlgHom).symm).trans
      (L.natural (le_top : U ≤ ⊤) (1 : S.functions ⊤))))

theorem hom_ext {V : ModuleSheaf S} {L L' : Hom (.id S) (functionsSheaf S) V}
    (h : L.app ⊤ (1 : S.functions ⊤) = L'.app ⊤ (1 : S.functions ⊤)) : L = L' :=
  Hom.ext_app fun _ x =>
    (hom_apply L x).trans ((congrArg _ (congrArg _ h)).trans (hom_apply L' x).symm)

theorem isPullback_pullbackMap (f : CSManifold.Hom T S) : (pullbackMap f).IsPullback := by
  intro W ψ
  have hp : W.parity ⊤ (ψ.app ⊤ (1 : S.functions ⊤)) = ψ.app ⊤ (1 : S.functions ⊤) :=
    (ψ.app_parity ⊤ (1 : S.functions ⊤)).symm.trans
      (congrArg (ψ.app ⊤) (map_one (S.functions ⊤).parity))
  refine ⟨smulHom W (ψ.app ⊤ (1 : S.functions ⊤)) hp, fun U x => ?_, fun L hL => hom_ext ?_⟩
  · have h := ψ.natural (le_top : U ≤ ⊤) (1 : S.functions ⊤)
    change (f.pullback U x) • W.restrict le_top (ψ.app ⊤ _) = ψ.app U x
    exact ((ψ.app_smul U x _).trans (congrArg (f.pullback U x • ·) h)).symm.trans
      (congrArg (ψ.app U) ((congrArg ((show S.functions U from x) * ·)
        (map_one (S.restrict le_top).toAlgHom)).trans (mul_one _)))
  · exact ((congrArg (L.app ⊤) (map_one (f.pullback ⊤).toAlgHom).symm).trans
      (hL ⊤ (1 : S.functions ⊤))).trans (smulHom_one W _ hp).symm

/-- Multiplication of functions. -/
def mulBilinear (S : CSManifold.{u}) :
    Bilinear (functionsSheaf S) (functionsSheaf S) (functionsSheaf S) where
  app U := LinearMap.mul ℂ (S.functions U)
  continuous := continuous_mul_functions
  natural {_ U'} h x y :=
    (map_mul (S.restrict h).toAlgHom (show S.functions U' from x) (show S.functions U' from y)).symm
  app_smul_left U a x y := mul_assoc a (show S.functions U from x) (show S.functions U from y)
  app_smul_right_even U a x y h := by
    suffices ∀ x y : S.functions U, x * (a * y) = a * (x * y) from this x y
    intro x y
    rw [← mul_assoc, ← (S.functions U).even_comm a x h, mul_assoc]
  app_smul_right_odd U a x y h := by
    suffices ∀ x y : S.functions U, x * (a * y) = a * ((S.functions U).parity x * y) from this x y
    intro x y
    rw [← mul_assoc, ← mul_assoc, (S.functions U).odd_comm a _ h, (S.functions U).parity_parity]
  app_parity U x y :=
    map_mul (S.functions U).parity (show S.functions U from x) (show S.functions U from y)

/-- Homogeneous elements of a commutative superalgebra commute up to the sign of their degrees. -/
theorem mul_comm_of_parity (A : SuperCommAlgebra.{u}) {x y : A} {p q : ℕ}
    (hx : A.parity x = (-1 : ℤ) ^ p • x) (hy : A.parity y = (-1 : ℤ) ^ q • y) :
    x * y = (-1 : ℤ) ^ (p * q) • (y * x) := by
  rcases p.even_or_odd with hp | hp
  · rw [hp.neg_one_pow, one_smul] at hx
    rw [(hp.mul_right q).neg_one_pow, one_smul, A.even_comm x y hx]
  · rw [hp.neg_one_pow, neg_one_smul] at hx
    rw [A.odd_comm x y hx, hy, smul_mul_assoc, pow_mul, hp.neg_one_pow]

theorem mul_mul_mul_comm_of_parity (A : SuperCommAlgebra.{u}) {x₁ x₁' x₂ x₂' : A} {p q : ℕ}
    (h : A.parity x₁ = (-1 : ℤ) ^ p • x₁) (h' : A.parity x₂' = (-1 : ℤ) ^ q • x₂') :
    x₂ * x₂' * (x₁ * x₁') = (-1 : ℤ) ^ (p * q) • (x₂ * x₁ * (x₂' * x₁')) := by
  rw [mul_assoc, ← mul_assoc x₂', mul_comm_of_parity A h' h, mul_comm q, smul_mul_assoc,
    mul_smul_comm]
  simp only [mul_assoc]

theorem exists_even_add_odd (A : SuperCommAlgebra.{u}) (a : A) :
    ∃ b c, A.parity b = b ∧ A.parity c = -c ∧ a = b + c := by
  refine ⟨(2⁻¹ : ℝ) • (a + A.parity a), (2⁻¹ : ℝ) • (a - A.parity a), ?_, ?_, ?_⟩
  · rw [map_smul, map_add, A.parity_parity, add_comm]
  · rw [map_smul, map_sub, A.parity_parity, ← smul_neg, neg_sub]
  · rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ a, smul_smul, inv_mul_cancel₀ two_ne_zero,
      one_smul]

/-- A bilinear map is linear over all functions in the second argument if the first one is even. -/
theorem ModuleSheaf.Bilinear.app_smul_right {V V' W : ModuleSheaf S} (b : Bilinear V V' W) {U}
    {x : V.sections U} (hx : V.parity U x = x) (a : S.functions U) (y : V'.sections U) :
    b.app U x (a • y) = a • b.app U x y := by
  obtain ⟨c, d, hc, hd, rfl⟩ := exists_even_add_odd _ a
  rw [add_smul, map_add, b.app_smul_right_even U c x y hc, b.app_smul_right_odd U d x y hd, hx,
    add_smul]

/-- The map `y ↦ b(x, y)` for a bilinear map `b` and an even section `x`. -/
def ModuleSheaf.Bilinear.applyLeft {V V' W : ModuleSheaf S} (b : Bilinear V V' W) (x : V.sections ⊤)
    (hx : V.parity ⊤ x = x) : Hom (.id S) V' W :=
  have h : ∀ U, V.parity U (V.restrict le_top x) = V.restrict le_top x := fun U => by
    rw [← V.restrict_parity, hx]
  { app := fun U => (b.app U (V.restrict le_top x)).toAddMonoidHom
    app_smul := fun U => b.app_smul_right (h U)
    continuous := fun U => (b.continuous U).comp (continuous_const.prodMk continuous_id)
    natural := fun h' y => (congrArg (b.app _ · _) (V.restrict_restrict h' le_top x).symm).trans
      (b.natural h' _ y)
    app_parity := fun U y => (congrArg (b.app U · _) (h U).symm).trans (b.app_parity U _ y).symm }

/-- The map `x ↦ b(x, y)` for a bilinear map `b` and an even section `y`. -/
def ModuleSheaf.Bilinear.applyRight {V V' W : ModuleSheaf S} (b : Bilinear V V' W)
    (y : V'.sections ⊤) (hy : V'.parity ⊤ y = y) : Hom (.id S) V W :=
  .ofLinear
    (fun U =>
      { toFun := fun x => b.app U x (V'.restrict le_top y)
        map_add' := fun x x' => (b.app U).map_add₂ x x' _
        map_smul' := fun a x => b.app_smul_left U a x _ })
    (fun U => (b.continuous U).comp (continuous_id.prodMk continuous_const))
    (fun h x => (congrArg (b.app _ _) (V'.restrict_restrict h le_top y).symm).trans
      (b.natural h x _))
    fun U x => (congrArg (b.app U _) ((congrArg _ hy.symm).trans
      (V'.restrict_parity le_top y))).trans (b.app_parity U x _).symm

/-- A bilinear map out of the functions is determined by its value at one. -/
theorem bilinear_apply {V : ModuleSheaf S} (b : Bilinear (functionsSheaf S) (functionsSheaf S) V)
    (U) (x y : S.functions U) : b.app U x y =
      (x * y) • V.restrict le_top (b.app ⊤ (1 : S.functions ⊤) (1 : S.functions ⊤)) := by
  have h1 : V.restrict le_top (b.app ⊤ (1 : S.functions ⊤) (1 : S.functions ⊤)) =
      b.app U (1 : S.functions U) (1 : S.functions U) :=
    (b.natural (le_top : U ≤ ⊤) (1 : S.functions ⊤) (1 : S.functions ⊤)).symm.trans
      (congrArg (fun x => b.app U x x) (map_one (S.restrict le_top).toAlgHom))
  have hx : b.app U x y = x • b.app U (1 : S.functions U) y :=
    (congrArg (fun x => b.app U x y) (mul_one x).symm).trans
      (b.app_smul_left U x (1 : S.functions U) y)
  have hy : b.app U (1 : S.functions U) y =
      y • b.app U (1 : S.functions U) (1 : S.functions U) :=
    (congrArg (b.app U _) (mul_one y).symm).trans
      (b.app_smul_right (map_one (S.functions U).parity) y (1 : S.functions U))
  rw [h1, hx, hy, mul_smul]

theorem isTensor_mulBilinear (S : CSManifold.{u}) : (mulBilinear S).IsTensor := by
  intro W b
  have hp : W.parity ⊤ (b.app ⊤ (1 : S.functions ⊤) (1 : S.functions ⊤)) =
      b.app ⊤ (1 : S.functions ⊤) (1 : S.functions ⊤) :=
    (b.app_parity ⊤ (1 : S.functions ⊤) (1 : S.functions ⊤)).trans
      (congrArg (fun x => b.app ⊤ x x) (map_one (S.functions ⊤).parity))
  exact ⟨smulHom W _ hp, fun U x y => (bilinear_apply b U x y).symm, fun L hL => hom_ext
    (((congrArg (L.app ⊤) (mul_one (1 : S.functions ⊤)).symm).trans
      (hL ⊤ (1 : S.functions ⊤) (1 : S.functions ⊤))).trans (smulHom_one W _ hp).symm)⟩

end FurtherTheory

end
