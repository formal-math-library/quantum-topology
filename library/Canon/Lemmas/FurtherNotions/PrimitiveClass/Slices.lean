import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.FurtherNotions.PrimitiveClass.FiniteDual
import Canon.Lemmas.SatakeTheory.PinningPart2.Distributions

/-!
# Slices of functionals

A functional `f` on a commutative Hopf algebra has the slices `x ↦ f (x c)`.  They are what the
coproduct of `f` consists of.  Those of a functional whose slices commute with the principal
nilpotent, homogeneous for the sum of the positive coroots, are such functionals themselves, and so
is the functional read through the antipode.

## Main results

* `FurtherNotions.PrimitiveClass.iSup_degreeSpace`: the functions are sums of homogeneous ones.
* `FurtherNotions.PrimitiveClass.forall_commute_slice_iff`: slices commuting with a vector, in terms of
  tensor products of representations.
* `FurtherNotions.PrimitiveClass.IsCentralising.slice`, `IsCentralising.dual`: slices, antipode.
* `FurtherNotions.PrimitiveClass.IsCentralising.eq_zero_of_neg`: no negative degrees.
-/

noncomputable section

open Coalgebra HopfAlgebra WithConv RootPairing
open scoped TensorProduct

universe u v

namespace FurtherNotions.PrimitiveClass

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] LieAlgebra.toModule

section Slice

variable {k : Type u} [Field k] {O : Type v} [CommRing O] [HopfAlgebra k O]

/-- The slice `x ↦ f (x c)` of a functional. -/
def slice (f : WithConv (O →ₗ[k] k)) (c : O) : WithConv (O →ₗ[k] k) :=
  toConv (f.ofConv ∘ₗ LinearMap.mulRight k c)

theorem slice_apply (f : WithConv (O →ₗ[k] k)) (c x : O) : slice f c x = f (x * c) := rfl

/-- Slices of slices are slices. -/
theorem slice_slice (f : WithConv (O →ₗ[k] k)) (c c' : O) :
    slice (slice f c) c' = slice f (c' * c) :=
  ofConv_injective (LinearMap.ext fun x => congrArg f (mul_assoc x c' c))

variable (ξ : PointDerivation k O) (f : WithConv (O →ₗ[k] k)) (x c : O)

/-- The counit on the right of a coproduct. -/
theorem sum_smul_counit :
    ∑ i ∈ (ℛ k c).index, counit (R := k) ((ℛ k c).right i) • (ℛ k c).left i = c := by
  have h := congrArg (TensorProduct.rid k O) (sum_tmul_counit_eq (R := k) (ℛ k c))
  simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using h

/-- The values of a convolution product on products. -/
theorem mul_apply_mul (g : WithConv (O →ₗ[k] k)) :
    (f * g) (x * c) = ∑ i ∈ (ℛ k x).index, ∑ j ∈ (ℛ k c).index,
      f ((ℛ k x).left i * (ℛ k c).left j) * g ((ℛ k x).right i * (ℛ k c).right j) := by
  rw [LinearMap.convMul_apply, Bialgebra.comul_mul, ← (ℛ k x).eq, ← (ℛ k c).eq, Finset.sum_mul_sum]
  simp only [map_sum, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
    LinearMap.mul'_apply]

/-- **The Leibniz rule.** The bracket with a point derivation is a derivation on the functions. -/
theorem bracket_apply_mul :
    let h := PointDerivation.toConvLieHom k O ξ
    (h * f - f * h) (x * c) =
      (h * slice f c - slice f c * h) x + (h * slice f x - slice f x * h) c := by
  intro h
  have hh (y z : O) : h (y * z) = counit (R := k) y * h z + h y * counit (R := k) z := by
    simp [h, PointDerivation.toConvLieHom_apply, PointDerivation.toForm_mul]
  have hl (c y : O) : f (y * c) = ∑ i ∈ (ℛ k c).index,
      counit (R := k) ((ℛ k c).left i) * f (y * (ℛ k c).right i) := by
    conv_lhs => rw [← sum_counit_smul (ℛ k c), Finset.mul_sum]
    simp
  have hr (c y : O) : f (y * c) = ∑ i ∈ (ℛ k c).index,
      counit (R := k) ((ℛ k c).right i) * f (y * (ℛ k c).left i) := by
    conv_lhs => rw [← sum_smul_counit (k := k) c, Finset.mul_sum]
    simp
  have h1 : (h * f) (x * c) = (h * slice f c) x + (h * slice f x) c := by
    rw [mul_apply_mul, (ℛ k x).convMul_apply, (ℛ k c).convMul_apply]
    simp only [slice_apply, hl c, hl x, Finset.mul_sum, hh]
    rw [Finset.sum_comm (s := (ℛ k c).index), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm ((ℛ k c).right j)]; ring
  have h2 : (f * h) (x * c) = (slice f c * h) x + (slice f x * h) c := by
    rw [mul_apply_mul, (ℛ k x).convMul_apply, (ℛ k c).convMul_apply]
    simp only [slice_apply, hr c, hr x, Finset.sum_mul, hh]
    rw [Finset.sum_comm (s := (ℛ k c).index), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm ((ℛ k c).left j)]; ring
  show (h * f) (x * c) - (f * h) (x * c) =
    (h * slice f c) x - (slice f c * h) x + ((h * slice f x) c - (slice f x * h) c)
  rw [h1, h2]
  ring

/-- The functional read through the antipode. -/
def dual (f : WithConv (O →ₗ[k] k)) : WithConv (O →ₗ[k] k) :=
  toConv (f.ofConv ∘ₗ antipode k)

/-- Reading through the antipode reverses products. -/
theorem dual_mul (g : WithConv (O →ₗ[k] k)) : dual (f * g) = dual g * dual f := by
  refine ofConv_injective (LinearMap.ext fun x => ?_)
  have h : comul (antipode k x) = ∑ i ∈ (ℛ k x).index,
      antipode k ((ℛ k x).right i) ⊗ₜ[k] antipode k ((ℛ k x).left i) :=
    Hopf.comul_antipode_eq_sum _ _ _ (ℛ k x).eq.symm
  show (f * g) (antipode k x) = (dual g * dual f) x
  rw [(ℛ k x).convMul_apply, LinearMap.convMul_apply, h]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Reading through the antipode commutes with the bracket with a point derivation. -/
theorem dual_bracket :
    let h : WithConv (O →ₗ[k] k) := PointDerivation.toConvLieHom k O ξ
    dual (h * f - f * h) = h * dual f - dual f * h := by
  intro h
  have hh : dual h = -h := by
    refine ofConv_injective (LinearMap.ext fun x => eq_neg_of_add_eq_zero_right ?_)
    let D := PointDerivation.toForm k O ξ
    have h0 := congrArg D (sum_antipode_mul_eq_algebraMap_counit (ℛ k x))
    rw [Algebra.algebraMap_eq_smul_one, map_smul, PointDerivation.toForm_one, smul_zero] at h0
    have h1 := congrArg D (sum_counit_smul (ℛ k x))
    have h2 := congrArg (D ∘ₗ antipode k) (sum_smul_counit (k := k) x)
    refine (add_comm _ _).trans ((congrArg₂ (· + ·) h2.symm h1.symm).trans (Eq.trans ?_ h0))
    simp [D, PointDerivation.toForm_mul, Finset.sum_add_distrib, mul_comm]
  refine (congrArg₂ (· - ·) (dual_mul h f) (dual_mul f h)).trans ?_
  rw [hh, neg_mul h (dual f), mul_neg (dual f) h]
  exact neg_sub_neg (dual f * h) (h * dual f)

/-- The slices of a functional read through the antipode. -/
theorem slice_dual : slice (dual f) c = dual (slice f (antipode k c)) :=
  ofConv_injective (LinearMap.ext fun x => congrArg f (antipode_mul_distrib x c))

end Slice

section Degree

variable {k : Type u} [Field k] {O : Type v} [CommRing O] [HopfAlgebra k O] {X : Type*}
  [AddCommGroup X] (φ : O →ₐc[k] AddMonoidAlgebra k X) (ν : X →+ ℤ)

/-- The functions of degree `p` under conjugation by a cocharacter. -/
def degreeSpace (p : ℤ) : Submodule k O where
  carrier := {c | ∀ g : WithConv (O →ₗ[k] k),
    (SatakeTheory.cocharConv φ ν * g - g * SatakeTheory.cocharConv φ ν) c = p * g c}
  zero_mem' g := by simp
  add_mem' hc hc' g := by rw [map_add, map_add, hc, hc', mul_add]
  smul_mem' r c hc g := by rw [map_smul, map_smul, hc, mul_smul_comm]

/-- Every function is a matrix coefficient. -/
theorem exists_coeffMap_eq (c : O) :
    ∃ (M : FDComod k O) (ξ : M →ₗ[k] k) (v : M), FDComod.coeffMap M ξ v = c := by
  have hW (ψ : O →ₗ[k] k) (w : O) (hw : w ∈ FDComod.orbitSpan (k := k) c) :=
    FDComod.regAct_mem_orbitSpan c ψ hw
  obtain ⟨x, hx⟩ := FDComod.exists_regularSubIncl_eq _ hW (FDComod.self_mem_orbitSpan c)
  exact ⟨_, _, x, (FDComod.coeffMap_counit_comp _ hW x).trans hx⟩

/-- **The functions are sums of homogeneous ones.** -/
theorem iSup_degreeSpace : ⨆ p, degreeSpace φ ν p = ⊤ := by
  classical
  refine (Submodule.eq_top_iff').2 fun c => ?_
  obtain ⟨M, ξ, v, rfl⟩ := exists_coeffMap_eq (k := k) c
  let π (ψ : X) := FDComod.act (FDComod.weightFunctional φ ψ) M
  let h := FDComod.act (SatakeTheory.cocharConv φ ν).ofConv M
  have hh {χ : X} {w : M} (hw : w ∈ FDComod.weightSpace φ M χ) : h w = (ν χ : k) • w :=
    M.lieAction_torusLie_of_mem hw _
  have hind (p : M → Prop) (h0 : p 0) (hadd : ∀ x y, p x → p y → p (x + y))
      (hmem : ∀ χ, ∀ x ∈ FDComod.weightSpace φ M χ, p x) (w : M) : p w := by
    have hw : w ∈ ⨆ χ, FDComod.weightSpace φ M χ := by rw [FDComod.iSup_weightSpace]; trivial
    exact Submodule.iSup_induction _ (motive := p) hw hmem h0 hadd
  have hπ (ψ : X) (w : M) : π ψ (h w) = (ν ψ : k) • π ψ w := by
    induction w using hind with
    | h0 => simp
    | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add]
    | hmem χ x hx =>
      rw [hh hx, map_smul, FDComod.act_weightFunctional_eq φ M hx]
      split_ifs with e
      · rw [e]
      · rw [smul_zero, smul_zero]
  let S := (FDComod.finite_setOf_weightSpace_ne_bot φ M).toFinset
  have hS (w : M) : ∑ ψ ∈ S, π ψ w = w := by
    induction w using hind with
    | h0 => simp
    | hadd x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]
    | hmem χ x hx =>
      simp only [π, FDComod.act_weightFunctional_eq φ M hx, Finset.sum_ite_eq]
      refine ite_eq_left_iff.2 fun hχ => ?_
      by_contra h0
      exact hχ ((Set.Finite.mem_toFinset _).2 ((Submodule.ne_bot_iff _).2 ⟨x, hx, Ne.symm h0⟩))
  induction v using hind with
  | h0 => simp
  | hadd x y hx hy => rw [map_add]; exact add_mem hx hy
  | hmem χ x hx =>
    have hc : FDComod.coeffMap M ξ x = ∑ ψ ∈ S, FDComod.coeffMap M (ξ ∘ₗ π ψ) x := by
      refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun g => ?_)
      rw [map_sub, map_sum, ← FDComod.apply_act, sub_eq_zero]
      conv_lhs => rw [← hS (FDComod.act g M x), map_sum]
      exact Finset.sum_congr rfl fun ψ _ => FDComod.apply_act M (ξ ∘ₗ π ψ) g x
    rw [hc]
    refine sum_mem fun ψ _ => Submodule.mem_iSup_of_mem (ν ψ - ν χ) fun g => ?_
    refine (FDComod.apply_act M (ξ ∘ₗ π ψ) _ x).symm.trans
      (Eq.trans ?_ (congrArg _ (FDComod.apply_act M (ξ ∘ₗ π ψ) g.ofConv x)))
    have h1 : FDComod.act (SatakeTheory.cocharConv φ ν * g - g * SatakeTheory.cocharConv φ ν).ofConv
        M x = h (FDComod.act g.ofConv M x) - FDComod.act g.ofConv M (h x) := by
      show M.toRightComodule.convAction (_ - _) x = _
      rw [map_sub, map_mul, map_mul]
      rfl
    rw [h1, hh hx, map_sub, map_smul, map_smul, LinearMap.comp_apply, LinearMap.comp_apply, hπ,
      map_smul]
    push_cast
    simp only [smul_eq_mul]
    ring

end Degree

section Tensor

variable {k : Type u} [Field k] {O : Type u} [CommRing O] [HopfAlgebra k O]
  (e : PointDerivation k O) (f : WithConv (O →ₗ[k] k))

/-- Both orders of a vector on the first factor and a functional, as brackets of slices. -/
theorem apply_act_rTensor (V W : FDComod k O) (ξ : V →ₗ[k] k) (θ : W →ₗ[k] k) (v : V) (w : W) :
    let Ξ := LinearMap.mul' k k ∘ₗ TensorProduct.map ξ θ
    let E := LinearMap.rTensor W.carrier (V.lieAction e)
    let g := slice f (FDComod.coeffMap W θ w)
    Ξ (FDComod.act f.ofConv (V.tensorObj W) (E (v ⊗ₜ w))) =
        (g * PointDerivation.toConvLieHom k O e) (FDComod.coeffMap V ξ v) ∧
      Ξ (E (FDComod.act f.ofConv (V.tensorObj W) (v ⊗ₜ w))) =
        (PointDerivation.toConvLieHom k O e * g) (FDComod.coeffMap V ξ v) := by
  intro Ξ E g
  have hg (ξ : V →ₗ[k] k) (v : V) : (LinearMap.mul' k k ∘ₗ TensorProduct.map ξ θ)
      (FDComod.act f.ofConv (V.tensorObj W) (v ⊗ₜ w)) = ξ (FDComod.act g.ofConv V v) := by
    refine (FDComod.apply_act (V.tensorObj W) (LinearMap.mul' k k ∘ₗ TensorProduct.map ξ θ)
      f.ofConv _).trans ?_
    rw [SatakeTheory.coeffMap_tensorObj_tmul]
    exact (FDComod.apply_act V ξ g.ofConv v).symm
  constructor
  · refine (hg ξ (V.lieAction e v)).trans ?_
    refine Eq.trans ?_ (FDComod.apply_act V ξ _ v)
    exact congrArg ξ (LinearMap.congr_fun (FDComod.act_mul g _ V) v).symm
  · have h : Ξ ∘ₗ E = LinearMap.mul' k k ∘ₗ TensorProduct.map (ξ ∘ₗ V.lieAction e) θ :=
      TensorProduct.ext' fun p q => by simp [Ξ, E]
    refine (LinearMap.congr_fun h _).trans ((hg (ξ ∘ₗ V.lieAction e) v).trans ?_)
    refine Eq.trans ?_ (FDComod.apply_act V ξ _ v)
    exact congrArg ξ (LinearMap.congr_fun (FDComod.act_mul _ g V) v).symm

/-- **The slices of a functional commute with a vector exactly when its actions on tensor products
commute with the action of the vector on the first factor.** -/
theorem forall_commute_slice_iff :
    (∀ c, Commute (PointDerivation.toConvLieHom k O e) (slice f c)) ↔
      ∀ V W : FDComod k O, FDComod.act f.ofConv (V.tensorObj W) ∘ₗ
          LinearMap.rTensor W.carrier (V.lieAction e) =
        LinearMap.rTensor W.carrier (V.lieAction e) ∘ₗ FDComod.act f.ofConv (V.tensorObj W) := by
  constructor
  · intro h V W
    refine TensorProduct.ext' fun v w => eq_of_forall_map_eq (f := fun ξ : V →ₗ[k] k => ξ)
      (g := fun θ : W →ₗ[k] k => θ) (fun v => (Module.forall_dual_apply_eq_zero_iff k v).1)
      (fun w => (Module.forall_dual_apply_eq_zero_iff k w).1) fun ξ θ => ?_
    have h' := apply_act_rTensor e f V W ξ θ v w
    exact h'.1.trans ((LinearMap.congr_fun (congrArg ofConv (h (FDComod.coeffMap W θ w)).eq)
      (FDComod.coeffMap V ξ v)).symm.trans h'.2.symm)
  · intro h c
    refine ofConv_injective (LinearMap.ext fun x => ?_)
    obtain ⟨V, ξ, v, rfl⟩ := exists_coeffMap_eq (k := k) x
    obtain ⟨W, θ, w, rfl⟩ := exists_coeffMap_eq (k := k) c
    have h' := apply_act_rTensor e f V W ξ θ v w
    exact h'.2.symm.trans ((congrArg _ (LinearMap.congr_fun (h V W) (v ⊗ₜ w)).symm).trans h'.1)

end Tensor

section Centralising

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {O : Type u} [CommRing O]
  [HopfAlgebra k O] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ι : Type v} [Fintype ι] {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y}
  (P : Pinning k O X) (b : R.Base)

/-- The functional `f` has degree `j` for the sum of the positive coroots, and its slices commute
with the principal nilpotent. -/
structure IsCentralising (j : ℤ) (f : WithConv (O →ₗ[k] k)) : Prop where
  degree : SatakeTheory.rhoConv P b * f - f * SatakeTheory.rhoConv P b = (j : k) • f
  commute : ∀ c, Commute (PointDerivation.toConvLieHom k O P.principalNilpotent) (slice f c)

namespace IsCentralising

variable {P b} {j p : ℤ} {f : WithConv (O →ₗ[k] k)}

omit [CharZero k] in
/-- **Slices.** A slice by a homogeneous function has the difference of the degrees. -/
theorem slice (hf : IsCentralising P b j f) {c : O}
    (hc : c ∈ degreeSpace P.torus (SatakeTheory.twoRhoCheckInt b) p) :
    IsCentralising P b (j - p) (slice f c) := by
  refine ⟨ofConv_injective (LinearMap.ext fun x => ?_), fun c' => slice_slice f c c' ▸ hf.2 _⟩
  have h := bracket_apply_mul (torusLie P.torus (SatakeTheory.cocharMap k
    (SatakeTheory.twoRhoCheckInt b))) f x c
  have h1 := hc (PrimitiveClass.slice f x)
  have h2 := LinearMap.congr_fun (congrArg ofConv hf.1) (x * c)
  rw [slice_apply, mul_comm c x] at h1
  push_cast
  rw [sub_smul]
  refine (eq_sub_of_add_eq h.symm).trans ?_
  exact congrArg₂ (· - ·) h2 h1

omit [CharZero k] in
/-- Read through the antipode, the functional keeps its degree. -/
theorem dual (hf : IsCentralising P b j f) : IsCentralising P b j (dual f) := by
  constructor
  · have h := congrArg PrimitiveClass.dual hf.degree
    exact (dual_bracket (torusLie P.torus (SatakeTheory.cocharMap k (SatakeTheory.twoRhoCheckInt b)))
      f).symm.trans h
  · intro c
    have h := congrArg PrimitiveClass.dual (sub_eq_zero.2 (hf.commute (antipode k c)).eq)
    rw [slice_dual]
    exact sub_eq_zero.1 ((dual_bracket P.principalNilpotent _).symm.trans h)

/-- **There are no such functionals of negative degree** but zero. -/
theorem eq_zero_of_neg [ConnectedSpace (PrimeSpectrum O)]
    [Algebra.FiniteType k O] (hO : IsReductive k O) (hR : P.HasBasedRootDatum R b)
    (hj : j < 0) (hf : IsCentralising P b j f) : f = 0 := by
  refine SatakeTheory.eq_zero_of_commute_principalNilpotent hO hR (c := (j : k)) (fun n hn => ?_)
    (ψ := f) ?_ hf.1
  · have : j = n := by exact_mod_cast hn
    omega
  · have h : PrimitiveClass.slice f 1 = f :=
      ofConv_injective (LinearMap.ext fun x => congrArg f (mul_one x))
    exact h ▸ hf.2 1

end IsCentralising

end Centralising

end FurtherNotions.PrimitiveClass
