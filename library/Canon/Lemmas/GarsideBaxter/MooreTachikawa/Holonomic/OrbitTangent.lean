/-
Tangent vectors of orbits over algebraically closed fields.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentBracket
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Evaluation
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Smooth.Field

/-!
# Tangent vectors of orbits

For a Hamiltonian action of a smooth group `G` and a point `ψ` with values in a field `K`, a
tangent vector at `ψ` that kills the functions vanishing on the orbit of `ψ` is a combination of
the Hamiltonian vectors of the comoments.  In characteristic zero a derivation of the functions
on the orbit extends to the field of a component of the group, where it is a combination of
left-invariant derivations.

## Main results

* `GarsideBaxter.MooreTachikawa.exists_derivation_extend`: derivations extend along formally
  smooth maps into a field.
* `GarsideBaxter.MooreTachikawa.exists_orbit_combination`: the tangent vectors of an orbit.
-/

noncomputable section

open TensorProduct HopfAlgebra RightComodule Coalgebra ComplexAlgebraicGroup

namespace GarsideBaxter.MooreTachikawa

/-- A derivation with values in a formally smooth extension extends to it. -/
theorem exists_derivation_extend {k S F : Type*} [CommRing k] [CommRing S] [Field F] [Algebra k S]
    [Algebra S F] [Algebra k F] [IsScalarTower k S F] [Algebra.FormallySmooth S F]
    (D : Derivation k S F) :
    ∃ D' : Derivation k F F, ∀ s, D' (algebraMap S F s) = D s := by
  let φ : S →+* TrivSqZeroExt F F :=
    { toFun := fun s ↦ TrivSqZeroExt.inl (algebraMap S F s) + TrivSqZeroExt.inr (D s)
      map_one' := by simp
      map_zero' := by simp
      map_add' := fun a b ↦ by ext <;> simp
      map_mul' := fun a b ↦ by
        ext
        · simp
        · simp [smul_eq_mul, mul_comm, Algebra.smul_def (R := S)] }
  let _ : Algebra S (TrivSqZeroExt F F) := φ.toAlgebra
  let g : TrivSqZeroExt F F →ₐ[S] F :=
    { __ := (TrivSqZeroExt.fstHom F F F).toRingHom
      commutes' := fun s ↦ by simp [RingHom.algebraMap_toAlgebra, φ] }
  have hg : Function.Surjective g := fun x ↦ ⟨TrivSqZeroExt.inl x, by simp [g]⟩
  have hg' : IsNilpotent (RingHom.ker (g : TrivSqZeroExt F F →+* F)) := by
    refine ⟨2, le_bot_iff.mp ?_⟩
    rw [Submodule.pow_succ, Submodule.pow_one]
    refine Ideal.mul_le.mpr ?_
    intro r hr s hs
    have hr' : r.fst = 0 := hr
    have hs' : s.fst = 0 := hs
    refine Ideal.mem_bot.mpr ?_
    ext <;> simp [hr', hs']
  let ψ := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id S F) g hg hg'
  have hfst : ∀ x, (ψ x).fst = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id S F) g hg hg'
  have hval : ∀ s, (ψ (algebraMap S F s)).snd = D s := fun s ↦ by
    simp [RingHom.algebraMap_toAlgebra, φ]
  let Dl : F →ₗ[k] F :=
    { toFun := fun x ↦ (ψ x).snd
      map_add' := fun x y ↦ by simp
      map_smul' := fun c x ↦ by
        rw [Algebra.smul_def, map_mul, TrivSqZeroExt.snd_mul, hfst, hfst,
          IsScalarTower.algebraMap_apply k S F, hval, Derivation.map_algebraMap]
        simp [Algebra.smul_def, IsScalarTower.algebraMap_apply k S F] }
  refine ⟨Derivation.mk' Dl fun a b ↦ ?_, fun s ↦ hval s⟩
  show (ψ (a * b)).snd = a • (ψ b).snd + b • (ψ a).snd
  rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst]
  simp [mul_comm]

section Reduced

variable {K R T : Type*} [Field K] [CharZero K] [CommRing R] [IsReduced R] [Algebra K R]
  [CommRing T] [Algebra K T]

/-- A derivation along a map into a reduced algebra of finite type extends to the field of a
component. -/
theorem exists_derivation_atPrime [Algebra.EssFiniteType K R] [Nontrivial R] (f : T →ₐ[K] R)
    (E : T →ₗ[K] R) (hE : ∀ t t', E (t * t') = f t * E t' + E t * f t')
    (hker : ∀ t, f t = 0 → E t = 0) :
    ∃ (η : Ideal R) (_ : η.IsPrime) (_ : η ∈ minimalPrimes R)
      (D : Derivation K (Localization.AtPrime η) (Localization.AtPrime η)),
      ∀ t, D (algebraMap R _ (f t)) = algebraMap R _ (E t) := by
  let B := f.range
  have hex : ∀ b : B, ∃ t, f t = b := fun b ↦ b.2
  choose lft hlft using hex
  have hwd : ∀ t t', f t = f t' → E t = E t' := fun t t' h ↦
    sub_eq_zero.mp ((map_sub E t t').symm.trans (hker _ (by rw [map_sub, h, sub_self])))
  obtain ⟨q, hq⟩ := Ideal.nonempty_minimalPrimes (R := B) (I := ⊥) bot_ne_top
  have : q.IsPrime := hq.1.1
  obtain ⟨η₀, hη₀, hη₀q⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective
    (f := B.val.toRingHom) Subtype.val_injective q hq
  obtain ⟨η, hη, hηle⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := η₀) bot_le
  have := hη.1.1
  have hηq : η.comap B.val.toRingHom = q := by
    refine le_antisymm (hη₀q ▸ Ideal.comap_mono hηle) (hq.2 ⟨inferInstance, bot_le⟩ ?_)
    exact hη₀q ▸ Ideal.comap_mono hηle
  let F := Localization.AtPrime η
  have : Ring.KrullDimLE 0 F := .of_isLocalization _ hη _
  let _ : Field F := Ring.KrullDimLE.isField_of_isReduced.toField
  have : IsReduced B := isReduced_of_injective B.val Subtype.val_injective
  let L := Localization.AtPrime q
  have : Ring.KrullDimLE 0 L := .of_isLocalization _ hq _
  let _ : Field L := Ring.KrullDimLE.isField_of_isReduced.toField
  have hunit : ∀ s : q.primeCompl, IsUnit (algebraMap B F s) := fun s ↦
    IsLocalization.map_units (M := η.primeCompl) F ⟨(s : B).1, fun h ↦ s.2 (hηq ▸ h)⟩
  let toF : L →+* F := IsLocalization.lift (M := q.primeCompl) hunit
  let _ : Algebra L F := toF.toAlgebra
  have : IsScalarTower B L F := IsScalarTower.of_algebraMap_eq fun b ↦
    (IsLocalization.lift_eq (M := q.primeCompl) hunit b).symm
  have : IsScalarTower K L F := IsScalarTower.of_algebraMap_eq fun k ↦ by
    rw [IsScalarTower.algebraMap_apply K B L, ← IsScalarTower.algebraMap_apply B L F,
      ← IsScalarTower.algebraMap_apply K B F]
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : Algebra.EssFiniteType R F := Algebra.EssFiniteType.of_isLocalization _ η.primeCompl
  have : Algebra.EssFiniteType K F := Algebra.EssFiniteType.comp K R F
  have : Algebra.EssFiniteType L F := Algebra.EssFiniteType.of_comp K L F
  have : Algebra.FormallySmooth B L := Algebra.FormallySmooth.of_isLocalization q.primeCompl
  have : Algebra.FormallySmooth B F := Algebra.FormallySmooth.comp B L F
  let DB : B →ₗ[K] F :=
    { toFun := fun b ↦ algebraMap R F (E (lft b))
      map_add' := fun b c ↦ by
        rw [hwd (lft (b + c)) (lft b + lft c) (by simp [hlft]), map_add, map_add]
      map_smul' := fun k b ↦ by
        rw [hwd (lft (k • b)) (k • lft b) (by simp [hlft]), map_smul, Algebra.smul_def,
          Algebra.smul_def, map_mul, RingHom.id_apply,
          ← IsScalarTower.algebraMap_apply K R F] }
  let D₀ : Derivation K B F := Derivation.mk' DB fun a b ↦ by
    simp only [Algebra.smul_def]
    show algebraMap R F (E (lft (a * b))) = algebraMap R F a.1 * algebraMap R F (E (lft b)) +
      algebraMap R F b.1 * algebraMap R F (E (lft a))
    rw [hwd (lft (a * b)) (lft a * lft b) (by simp [hlft]), hE, hlft, hlft, map_add, map_mul,
      map_mul, mul_comm (algebraMap R F (E (lft a)))]
  obtain ⟨D, hD⟩ := exists_derivation_extend D₀
  refine ⟨η, inferInstance, hη, D, fun t ↦ ?_⟩
  refine (hD ⟨f t, t, rfl⟩).trans ?_
  show algebraMap R F (E (lft ⟨f t, t, rfl⟩)) = _
  rw [hwd (lft ⟨f t, t, rfl⟩) t (hlft _)]

omit [IsReduced R] in
/-- A linear relation over the field of a component becomes one over the algebra after
multiplication by a nonzero element. -/
theorem exists_mul_eq_sum [IsNoetherianRing R] {η : Ideal R} [η.IsPrime] {ι α : Type*}
    [Fintype ι] (f : ι → Localization.AtPrime η) (u : α → R) (w : ι → α → R)
    (h : ∀ a, algebraMap R _ (u a) = ∑ j, f j * algebraMap R _ (w j a)) :
    ∃ (s : R) (p : ι → R), s ∉ η ∧ ∀ a, s * u a = ∑ j, p j * w j a := by
  classical
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite η.primeCompl f
  choose p hp using hs
  let N : Ideal R := RingHom.ker (algebraMap R (Localization.AtPrime η))
  obtain ⟨gen, hgen⟩ := IsNoetherian.noetherian N
  have hz : ∀ z : gen, ∃ t : η.primeCompl, (t : R) * z = 0 := fun z ↦
    (IsLocalization.map_eq_zero_iff η.primeCompl (Localization.AtPrime η) _).mp
      (show (z : R) ∈ N from hgen ▸ Submodule.subset_span z.2)
  choose t ht using hz
  have hN : ∀ z ∈ N, ((∏ z, t z : η.primeCompl) : R) * z = 0 := fun z hz ↦ by
    rw [← hgen] at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      rw [Submonoid.coe_finsetProd, ← Finset.prod_erase_mul _ _ (Finset.mem_univ ⟨z, hz⟩),
        mul_assoc, ht ⟨z, hz⟩, mul_zero]
    | zero => rw [mul_zero]
    | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
    | smul k x _ hx => rw [smul_eq_mul, mul_left_comm, hx, mul_zero]
  refine ⟨(∏ z, t z : η.primeCompl) * s, fun j ↦ (∏ z, t z : η.primeCompl) * p j,
    ((∏ z, t z) * s).2, fun a ↦ ?_⟩
  rw [mul_assoc, ← sub_eq_zero]
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [← mul_sub]
  refine hN _ ?_
  show algebraMap R (Localization.AtPrime η) (_ - _) = 0
  rw [map_sub, map_mul, map_sum, h, Finset.mul_sum, sub_eq_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, ← mul_assoc]
  exact congrArg (· * _) ((Algebra.smul_def _ _).symm.trans (hp j).symm)

end Reduced

variable {G : ComplexAlgebraicGroup} {A : Type} [CommRing A] [Algebra ℂ A]
  {P : PoissonAlgebra ℂ A}

open WithConv LinearMap in
/-- A point of the group with values in `F` has its composite with the antipode as inverse for
the convolution. -/
theorem toConv_comp_antipode_mul {F : Type} [Field F] [Algebra ℂ F] (ι : G.functions →ₐ[ℂ] F) :
    toConv (ι.toLinearMap ∘ₗ antipode ℂ) * toConv ι.toLinearMap = 1 ∧
      toConv ι.toLinearMap * toConv (ι.toLinearMap ∘ₗ antipode ℂ) = 1 := by
  constructor <;> refine WithConv.ext ?_
  · have h := LinearMap.algHom_comp_convMul_distrib ι (toConv (antipode ℂ)) (toConv LinearMap.id)
    rw [LinearMap.antipode_mul_id] at h
    refine h.symm.trans ?_
    ext f
    simp
  · have h := LinearMap.algHom_comp_convMul_distrib ι (toConv LinearMap.id) (toConv (antipode ℂ))
    rw [LinearMap.id_mul_antipode] at h
    refine h.symm.trans ?_
    ext f
    simp

open WithConv LinearMap in
/-- A left-invariant derivative at a point is the convolution of the point with the derivation at
the unit. -/
theorem toConv_leftInvariant {F : Type} [Field F] [Algebra ℂ F] (ι : G.functions →ₐ[ℂ] F)
    (ξ : G.LieAlg) :
    toConv (ι.toLinearMap ∘ₗ (PointDerivation.leftInvariant ξ).toLinearMap) =
      toConv ι.toLinearMap *
        toConv (Algebra.linearMap ℂ F ∘ₗ PointDerivation.toForm ℂ G.functions ξ) := by
  refine WithConv.ext (LinearMap.ext fun f ↦ ?_)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    Derivation.coeFn_coe, PointDerivation.leftInvariant_apply]
  refine Eq.trans ?_ (LinearMap.convMul_apply _ _ f).symm
  induction comul (R := ℂ) f using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v => simp [Algebra.smul_def, mul_comm]

/-- A tangent vector at a point of the group with values in a field is a combination of
left-invariant derivations. -/
theorem exists_leftInvariant_combination {F : Type} [Field F] [Algebra ℂ F]
    (ι : G.functions →ₐ[ℂ] F) (v : G.functions →ₗ[ℂ] F) (hv : IsTangentAt ι v) :
    ∃ (r : ℕ) (ξ : Fin r → G.LieAlg) (f : Fin r → F),
      ∀ a, v a = ∑ j, f j * ι (PointDerivation.leftInvariant (ξ j) a) := by
  classical
  let b := Module.finBasis ℂ G.LieAlg
  -- the logarithmic derivative of `v` along `ι`
  let pair : G.functions ⊗[ℂ] G.functions →ₗ[ℂ] F := LinearMap.mul' ℂ F ∘ₗ TensorProduct.map
    (ι.toLinearMap ∘ₗ antipode ℂ) v
  let ω : G.functions →ₗ[ℂ] F := pair ∘ₗ comul
  have hpair : ∀ u v, pair (u * v) =
      (LinearMap.mul' ℂ F ∘ₗ TensorProduct.map (ι.toLinearMap ∘ₗ antipode ℂ) ι.toLinearMap) u *
          pair v +
        pair u * (LinearMap.mul' ℂ F ∘ₗ
          TensorProduct.map (ι.toLinearMap ∘ₗ antipode ℂ) ι.toLinearMap) v := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_mul, map_add, hx, hy]; ring
    | tmul x y =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [mul_add, map_add, hx, hy]; ring
      | tmul z w =>
        simp [pair, HopfAlgebra.antipode_mul_antidistrib, hv y w]
        ring
  have hunit : ∀ a, (LinearMap.mul' ℂ F ∘ₗ
      TensorProduct.map (ι.toLinearMap ∘ₗ antipode ℂ) ι.toLinearMap) (comul a) =
        algebraMap ℂ F (counit a) := fun a ↦
    congrArg (fun u : WithConv (G.functions →ₗ[ℂ] F) ↦ u.ofConv a)
      (toConv_comp_antipode_mul ι).1
  have hω : ∀ a c, ω (a * c) =
      algebraMap ℂ F (counit a) * ω c + ω a * algebraMap ℂ F (counit c) := fun a c ↦ by
    simp only [LinearMap.comp_apply] at hunit
    simp only [ω, LinearMap.comp_apply, Bialgebra.comul_mul, hpair, hunit]
  -- it factors through the values of a basis of the Lie algebra
  let ev : G.functions →ₗ[ℂ] Fin (Module.finrank ℂ G.LieAlg) → ℂ :=
    LinearMap.pi fun j ↦ PointDerivation.toForm ℂ G.functions (b j)
  have hker : LinearMap.ker ev ≤ LinearMap.ker ω := fun a ha ↦ by
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun φ ↦ ?_
    let η : G.LieAlg := PointDerivation.mk (φ ∘ₗ ω) fun a c ↦ by
      simp only [LinearMap.comp_apply, hω, map_add, ← Algebra.smul_def, map_smul, smul_eq_mul,
        ← Algebra.commutes]
      ring
    have hη : η = ∑ j, b.repr η j • b j := (b.sum_repr η).symm
    show PointDerivation.toForm ℂ G.functions η a = 0
    rw [hη, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply,
      show PointDerivation.toForm ℂ G.functions (b j) a = 0 from congrFun ha j, smul_zero]
  obtain ⟨L, hL⟩ := LinearMap.exists_extend
    ((LinearMap.ker ev).liftQ ω hker ∘ₗ ev.quotKerEquivRange.symm.toLinearMap)
  have hωL : ∀ a, ω a = L (ev a) := fun a ↦ by
    refine Eq.symm ((LinearMap.congr_fun hL ⟨ev a, LinearMap.mem_range_self ev a⟩).trans ?_)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact (congrArg _ (ev.quotKerEquivRange_symm_apply_image a _)).trans
      (Submodule.liftQ_apply _ ω a)
  refine ⟨_, fun j ↦ b j, fun j ↦ L (Pi.single j 1), fun a ↦ ?_⟩
  have hid : v a = (LinearMap.mul' ℂ F ∘ₗ TensorProduct.map ι.toLinearMap ω) (comul a) :=
    (congrArg (fun u : WithConv (G.functions →ₗ[ℂ] F) ↦ u.ofConv a)
      (((mul_assoc (WithConv.toConv ι.toLinearMap)
          (WithConv.toConv (ι.toLinearMap ∘ₗ antipode ℂ)) (WithConv.toConv v)).symm.trans
        (congrArg (· * _) (toConv_comp_antipode_mul ι).2)).trans (one_mul _))).symm
  rw [hid]
  have hsum : ∀ u, L u = ∑ j, L (Pi.single j 1) * algebraMap ℂ F (u j) := fun u ↦ by
    conv_lhs => rw [← Finset.univ_sum_single u]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show Pi.single j (u j) = u j • Pi.single j (1 : ℂ) by simp [← Pi.single_smul], map_smul,
      Algebra.smul_def, mul_comm]
  simp only [PointDerivation.leftInvariant_apply]
  induction comul (R := ℂ) a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, mul_add, Finset.sum_add_distrib]
  | tmul x y =>
    rw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply, hωL, hsum (ev y)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, AlgHom.toLinearMap_apply,
      Algebra.smul_def (R := ℂ) (A := F)]
    simp only [ev, LinearMap.pi_apply]
    ring

/-- The value at a point of the group of a function on it with coefficients in `K`. -/
def evalOver (K : Type) [Field K] [Algebra ℂ K] (g : G.Point) :
    K ⊗[ℂ] G.functions →ₐ[K] K :=
  Algebra.TensorProduct.lift (AlgHom.id K K) ((Algebra.ofId ℂ K).comp g) fun _ _ ↦ Commute.all _ _

variable {K : Type} [Field K] [Algebra ℂ K]

/-- The value of a pure tensor. -/
theorem evalOver_tmul (g : G.Point) (x : K) (y : G.functions) :
    evalOver K g (x ⊗ₜ y) = x * algebraMap ℂ K (g y) :=
  Algebra.TensorProduct.lift_tmul _ _ _ x y

/-- The value at a point of the group of the orbit of a linear form with values in `K`. -/
theorem evalOver_map_coact (g : G.Point) (d : HamiltonianAction P G) (v : A →ₗ[ℂ] K) (a : A) :
    evalOver K g (TensorProduct.map v LinearMap.id (d.coaction.coact a)) = v (d.act g a) := by
  rw [d.act_eq_reynolds, reynolds_apply]
  induction d.coaction.coact a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    simp [evalOver_tmul, Algebra.smul_def (R := ℂ) (A := K), mul_comm (v x)]

/-- The points of a smooth group separate the functions with coefficients in `K`. -/
theorem ext_evalOver [Algebra.Smooth ℂ G.functions] {z w : K ⊗[ℂ] G.functions}
    (h : ∀ g, evalOver K g z = evalOver K g w) : z = w :=
  tensor_ext_of_forall_point fun g ↦ by
    have key : ∀ u : K ⊗[ℂ] G.functions,
        TensorProduct.rid ℂ K (g.toLinearMap.lTensor K u) = evalOver K g u := fun u ↦ by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y => simp [evalOver_tmul, Algebra.smul_def, mul_comm]
    rw [key, key]
    exact h g

/-- The functions on a smooth group with coefficients in a field are reduced. -/
theorem isReduced_tensor_functions [Algebra.Smooth ℂ G.functions] :
    IsReduced (K ⊗[ℂ] G.functions) :=
  ⟨fun x ⟨n, hn⟩ ↦ ext_evalOver fun g ↦ by
    rw [map_zero]
    exact eq_zero_of_pow_eq_zero ((map_pow (evalOver K g) x n).symm.trans (by rw [hn, map_zero]))⟩

/-- A left-invariant derivative of the orbit map is the orbit map after the infinitesimal
action. -/
theorem lTensor_leftInvariant_coact (d : HamiltonianAction P G) (ξ : G.LieAlg) (a : A) :
    (PointDerivation.leftInvariant ξ).toLinearMap.lTensor A (d.coaction.coact a) =
      d.coaction.coact (P.bracket (d.comoment ξ) a) := by
  rw [d.bracket_comoment, RightComodule.formAction_apply, ← rid_lTensor_rTensor,
    rid_lTensor_tensor, d.coaction.assoc_rTensor_coact, ← LinearMap.lTensor_comp_apply]
  rfl

/-- A tangent vector at a point over a field that kills the functions vanishing on the orbit of
the point is a combination of the Hamiltonian vectors of the comoments. -/
theorem exists_orbit_combination [Algebra.Smooth ℂ G.functions] (d : HamiltonianAction P G)
    (ψ : A →ₐ[ℂ] K) (v : A →ₗ[ℂ] K) (hv : IsTangentAt ψ v)
    (horb : ∀ (n : ℕ) (c : Fin n → K) (a : Fin n → A),
      (∀ g : G.Point, ∑ i, c i * ψ (d.act g (a i)) = 0) → ∑ i, c i * v (a i) = 0) :
    v ∈ Submodule.span K (Set.range fun ξ ↦ ψ.toLinearMap ∘ₗ P.bracket (d.comoment ξ)) := by
  classical
  have : IsReduced (K ⊗[ℂ] G.functions) := isReduced_tensor_functions
  have : Nontrivial (K ⊗[ℂ] G.functions) :=
    (evalOver K (G := G) unitPoint).toRingHom.domain_nontrivial
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have : IsNoetherianRing (K ⊗[ℂ] G.functions) := Algebra.FiniteType.isNoetherianRing K _
  let o : A →ₐ[ℂ] K ⊗[ℂ] G.functions :=
    (Algebra.TensorProduct.map ψ (AlgHom.id ℂ _)).comp d.coactAlgHom
  let E : A →ₗ[ℂ] K ⊗[ℂ] G.functions := TensorProduct.map v LinearMap.id ∘ₗ d.coaction.coact
  have ev_o : ∀ g a, evalOver K g (o a) = ψ (d.act g a) := fun g a ↦
    evalOver_map_coact g d ψ.toLinearMap a
  have ev_E : ∀ g a, evalOver K g (E a) = v (d.act g a) := fun g a ↦ evalOver_map_coact g d v a
  let oK : K ⊗[ℂ] A →ₐ[K] K ⊗[ℂ] G.functions :=
    Algebra.TensorProduct.lift (Algebra.ofId K _) o fun _ _ ↦ Commute.all _ _
  let EK : K ⊗[ℂ] A →ₗ[K] K ⊗[ℂ] G.functions := E.liftBaseChange K
  have hoK : ∀ k a, oK (k ⊗ₜ a) = k • o a := fun k a ↦ by
    simp [oK, Algebra.smul_def, Algebra.ofId_apply]
  have hleib : ∀ t t', EK (t * t') = oK t * EK t' + EK t * oK t' := by
    intro t t'
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_mul, map_add, hx, hy]; ring
    | tmul k a =>
      induction t' using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [mul_add, map_add, hx, hy]; ring
      | tmul l c =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, hoK, hoK]
        simp only [EK, LinearMap.liftBaseChange_tmul]
        have h : E (a * c) = o a * E c + E a * o c := ext_evalOver fun g ↦ by
          simp only [map_add, map_mul, ev_o, ev_E]
          exact hv _ _
        rw [h, smul_mul_smul_comm, smul_mul_smul_comm, smul_add]
  -- the tangent vector moved around the orbit kills the kernel of the orbit map
  have hwd : ∀ t, oK t = 0 → EK t = 0 := by
    intro t ht
    obtain ⟨S, rfl⟩ := TensorProduct.exists_finset t
    refine ext_evalOver fun g ↦ ?_
    let e := S.equivFin
    rw [map_zero, map_sum, map_sum, ← Finset.sum_coe_sort, ← e.symm.sum_comp]
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      (horb _ (fun i ↦ (e.symm i).1.1) (fun i ↦ d.act g (e.symm i).1.2) fun h ↦ ?_)
    · simp [EK, ev_E]
    · have h0 := congrArg (evalOver K (WithConv.toConv h * WithConv.toConv g).ofConv) ht
      rw [map_zero, map_sum, map_sum, ← Finset.sum_coe_sort, ← e.symm.sum_comp] at h0
      simpa [hoK, ev_o, d.act_act] using h0
  obtain ⟨η, _, hη, D, hD⟩ := exists_derivation_atPrime oK EK hleib hwd
  have : Ring.KrullDimLE 0 (Localization.AtPrime η) := .of_isLocalization _ hη _
  let _ : Field (Localization.AtPrime η) := Ring.KrullDimLE.isField_of_isReduced.toField
  let ιF := IsScalarTower.toAlgHom K (K ⊗[ℂ] G.functions) (Localization.AtPrime η)
  let ι : G.functions →ₐ[ℂ] Localization.AtPrime η :=
    (ιF.restrictScalars ℂ).comp Algebra.TensorProduct.includeRight
  obtain ⟨r, ξ, f, hf⟩ := exists_leftInvariant_combination ι
    ((D.restrictScalars ℂ).toLinearMap ∘ₗ ι.toLinearMap) fun x y ↦ by simp [mul_comm (ι y)]
  have hlin : ∀ w : A ⊗[ℂ] G.functions,
      D (ιF (Algebra.TensorProduct.map ψ (AlgHom.id ℂ _) w)) =
        ∑ j, f j * ιF (Algebra.TensorProduct.map ψ (AlgHom.id ℂ _)
          ((PointDerivation.leftInvariant (ξ j)).toLinearMap.lTensor A w)) := fun w ↦ by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, mul_add, Finset.sum_add_distrib]
    | tmul x y =>
      have hk : ∀ c : K, ∀ z : G.functions, ιF (c ⊗ₜ z) = c • ι z := fun c z ↦ by
        rw [show c ⊗ₜ[ℂ] z = c • ((1 : K) ⊗ₜ[ℂ] z) by simp [TensorProduct.smul_tmul'], map_smul]
        rfl
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, LinearMap.lTensor_tmul,
        hk, Derivation.map_smul]
      rw [show D (ι y) = ((D.restrictScalars ℂ).toLinearMap ∘ₗ ι.toLinearMap) y from rfl, hf,
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (mul_smul_comm _ _ _).symm
  obtain ⟨s, p, hs, hsp⟩ := exists_mul_eq_sum f E
    (fun j a ↦ o (P.bracket (d.comoment (ξ j)) a)) fun a ↦ by
      have hEa : EK (1 ⊗ₜ a) = E a := by simp [EK]
      have hoa : oK (1 ⊗ₜ a) = o a := by simp [hoK]
      rw [← hEa, ← hD, hoa]
      refine (hlin _).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      show _ = f j * ιF (Algebra.TensorProduct.map ψ (AlgHom.id ℂ _) (d.coaction.coact _))
      exact congrArg (fun z ↦ f j * ιF (Algebra.TensorProduct.map ψ (AlgHom.id ℂ _) z))
        (lTensor_leftInvariant_coact d (ξ j) a)
  obtain ⟨h, hne⟩ : ∃ h, evalOver K h s ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hs ((ext_evalOver fun g ↦ (hall g).trans (map_zero _).symm : s = 0) ▸ η.zero_mem)
  have key : v = ∑ j, ((evalOver K h s)⁻¹ * evalOver K h (p j)) •
      (ψ.toLinearMap ∘ₗ P.bracket (d.comoment (PointDerivation.adjoint h (ξ j)))) := by
    refine LinearMap.ext fun z ↦ mul_left_cancel₀ hne ?_
    have hz := congrArg (evalOver K h) (hsp (d.act (pointInv h) z))
    rw [map_mul, map_sum, ev_E, d.act_act_pointInv] at hz
    rw [hz, LinearMap.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, ev_o, d.act_bracket_apply, d.act_comoment_adjoint, d.act_act_pointInv,
      LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  rw [key]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, rfl⟩)

end GarsideBaxter.MooreTachikawa
