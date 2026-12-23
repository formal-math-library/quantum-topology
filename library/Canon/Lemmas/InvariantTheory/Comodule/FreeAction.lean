/-
Free actions with a normalised integral: the affine quotient is a torsor.
-/
import Canon.Lemmas.InvariantTheory.Comodule.Algebra
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The affine quotient by a free action

Let `H` be a commutative Hopf algebra over a field `k` with a normalised integral `μ`, as for a
linearly reductive affine group `G`, and let `A` be a comodule algebra over it with invariants
`B`, as for an action of `G` on `Spec A`. If the action is free, in the sense that the shear map
`A ⊗[B] A → A ⊗ H`, `a ⊗ b ↦ (a ⊗ 1) ρ(b)`, is onto, then `Spec A → Spec B` is a torsor:

* `RightComodule.IsNormalizedIntegral.eq_zero_of_mul`: the form `(g, h) ↦ μ (g h)` is
  nondegenerate.
* `RightComodule.IsAlgebraCoaction.bijective_shear`: the shear map is bijective.
* `RightComodule.IsAlgebraCoaction.faithfullyFlat`: `A` is faithfully flat over `B`.

The proof is Schneider's with the Reynolds operator `R` in place of injectivity of comodules:
for finitely many `x` in `A` there are `aₗ, bₗ` with `x = ∑ aₗ R (bₗ x)`.
-/

noncomputable section

open Coalgebra TensorProduct

namespace RightComodule

section Integral

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H] {μ : H →ₗ[k] k}

/-- In a Hopf algebra, `∑ (S h₁ ⊗ 1) Δ(h₂) = 1 ⊗ h`. -/
theorem sum_antipode_tmul_mul_comul {ι : Type*} {s : Finset ι} {l r : ι → H} {h : H}
    (hh : comul (R := k) h = ∑ i ∈ s, l i ⊗ₜ r i) :
    ∑ i ∈ s, (HopfAlgebra.antipode k (l i) ⊗ₜ[k] (1 : H)) * comul (r i) = 1 ⊗ₜ[k] h := by
  let Ψ : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
    (LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).rTensor H).rTensor H ∘ₗ
      (TensorProduct.assoc k H H H).symm.toLinearMap
  have h₁ : ∀ (a : H) (z : H ⊗[k] H),
      Ψ (a ⊗ₜ z) = (HopfAlgebra.antipode k a ⊗ₜ[k] (1 : H)) * z := fun a z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [Ψ]
    | add z z' hz hz' => simp only [tmul_add, map_add, hz, hz', mul_add]
  have h₂ : Ψ ((comul (R := k)).lTensor H (comul h)) = 1 ⊗ₜ[k] h := by
    rw [← Coalgebra.coassoc_apply]
    simp only [Ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      ← LinearMap.rTensor_comp_apply]
    rw [LinearMap.comp_assoc, HopfAlgebra.mul_antipode_rTensor_comul, LinearMap.rTensor_comp,
      LinearMap.comp_apply, Coalgebra.rTensor_counit_comul]
    simp
  rw [← h₂, hh]
  simp [h₁]

/-- The form `(g, h) ↦ μ (g h)` of a normalised integral is nondegenerate. -/
theorem IsNormalizedIntegral.eq_zero_of_mul (hμ : IsNormalizedIntegral μ) {g : H}
    (hg : ∀ h, μ (g * h) = 0) : g = 0 := by
  classical
  let T : H ⊗[k] H →ₗ[k] H := (TensorProduct.rid k H).toLinearMap ∘ₗ μ.lTensor H
  have hTmul : ∀ (a : H) (z : H ⊗[k] H), T ((a ⊗ₜ 1) * z) = a * T z := fun a z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [T]
    | add z z' hz hz' => simp only [mul_add, map_add, hz, hz']
  have key : ∀ g : H, (∀ h, μ (g * h) = 0) → ∀ h, T (comul g * (1 ⊗ₜ h)) = 0 := by
    intro g hg h
    obtain ⟨s, hs⟩ := TensorProduct.exists_finset (comul (R := k) h)
    rw [← sum_antipode_tmul_mul_comul hs, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [mul_left_comm, ← Bialgebra.comul_mul, hTmul,
      show T (comul (g * p.2)) = μ (g * p.2) • (1 : H) from hμ.contract _, hg, zero_smul,
      mul_zero]
  let e := Module.Basis.ofVectorSpace k H
  have hcoef : ∀ g : H, (∀ h, μ (g * h) = 0) → ∀ i h,
      μ (TensorProduct.equivFinsuppOfBasisLeft e (comul g) i * h) = 0 := by
    intro g hg i h
    have : ∀ z : H ⊗[k] H, e.coord i (T (z * (1 ⊗ₜ h))) =
        μ (TensorProduct.equivFinsuppOfBasisLeft e z i * h) := fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [T, mul_comm]
      | add z z' hz hz' =>
        simp only [add_mul, map_add, hz, hz', Finsupp.add_apply]
    rw [← this, key g hg h, map_zero]
  have hdecomp : ∀ g : H, comul (R := k) g =
      (TensorProduct.equivFinsuppOfBasisLeft e (comul g)).sum fun i c ↦ e i ⊗ₜ c := fun g ↦ by
    rw [← TensorProduct.equivFinsuppOfBasisLeft_symm_apply, LinearEquiv.symm_apply_apply]
  have hcounit : ∀ g : H, (∀ h, μ (g * h) = 0) → counit (R := k) g = 0 := by
    intro g hg
    have h := congrArg μ (HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) g)
    rw [hdecomp g] at h
    simp only [map_finsuppSum, LinearMap.rTensor_tmul, LinearMap.mul'_apply] at h
    rw [Finsupp.sum, Finset.sum_eq_zero fun i _ ↦ by rw [mul_comm]; exact hcoef g hg i _,
      Algebra.algebraMap_eq_smul_one, map_smul, hμ.map_one, smul_eq_mul, mul_one] at h
    exact h.symm
  have h := congrArg (TensorProduct.rid k H) (Coalgebra.lTensor_counit_comul (R := k) g)
  rw [hdecomp g] at h
  simp only [map_finsuppSum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at h
  rw [Finsupp.sum, Finset.sum_eq_zero fun i _ ↦ by
    rw [hcounit _ (hcoef g hg i), zero_smul]] at h
  simpa using h.symm

/-- On a finite-dimensional subspace the counit is `μ (· h)` for some `h`. -/
theorem IsNormalizedIntegral.exists_counit_eq (hμ : IsNormalizedIntegral μ)
    (W : Submodule k H) [Module.Finite k W] :
    ∃ h : H, ∀ w ∈ W, μ (w * h) = counit (R := k) w := by
  let Φ : H →ₗ[k] W →ₗ[k] k := ((LinearMap.mul k H).compr₂ μ).flip.compl₂ W.subtype
  have hinj : Function.Injective Φ.flip := by
    refine (injective_iff_map_eq_zero _).2 fun w hw ↦ Subtype.ext (hμ.eq_zero_of_mul fun h ↦ ?_)
    exact LinearMap.congr_fun hw h
  obtain ⟨h, hh⟩ := LinearMap.flip_surjective_iff₁.mpr hinj |> fun hs ↦
    hs ((counit (R := k) (A := H)) ∘ₗ W.subtype)
  exact ⟨h, fun w hw ↦ LinearMap.congr_fun hh ⟨w, hw⟩⟩

end Integral

namespace IsAlgebraCoaction

variable {k H A : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  {P : RightComodule k H A} (hP : P.IsAlgebraCoaction) {μ : H →ₗ[k] k}

/-- The coaction is linear over the invariants. -/
def invariantAlgHom : A →ₐ[hP.invariantSubalgebra] A ⊗[k] H :=
  { hP.algHom.toRingHom with commutes' := fun b ↦ b.2 }

/-- The invariant coaction is the coaction. -/
@[simp]
theorem invariantAlgHom_apply (a : A) : hP.invariantAlgHom a = P.coact a :=
  rfl

/-- The shear map `A ⊗[B] A → A ⊗ H`, `a ⊗ b ↦ (a ⊗ 1) ρ(b)`, of an action. -/
def shear : A ⊗[hP.invariantSubalgebra] A →ₐ[hP.invariantSubalgebra] A ⊗[k] H :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft hP.invariantAlgHom
    fun _ _ ↦ Commute.all _ _

/-- The value of the shear map on a pure tensor. -/
@[simp]
theorem shear_tmul (a b : A) :
    hP.shear (a ⊗ₜ b) = (a ⊗ₜ[k] (1 : H)) * P.coact b :=
  Algebra.TensorProduct.lift_tmul ..

/-- The shear map is onto when the translates `1 ⊗ s` of generators `s` of `H` are values. -/
theorem surjective_shear_of_adjoin {s : Set H} (hs : Algebra.adjoin k s = ⊤)
    (h : ∀ x ∈ s, (1 : A) ⊗ₜ[k] x ∈ Set.range hP.shear) : Function.Surjective hP.shear := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul a x =>
    obtain ⟨w, hw⟩ : (1 : A) ⊗ₜ[k] x ∈ Set.range hP.shear := by
      have hx : x ∈ Algebra.adjoin k s := hs ▸ Algebra.mem_top
      induction hx using Algebra.adjoin_induction with
      | mem x hx => exact h x hx
      | algebraMap c =>
        refine ⟨algebraMap k A c ⊗ₜ 1, ?_⟩
        rw [shear_tmul, hP.coact_one, mul_one, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one, smul_tmul]
      | add x y _ _ hx hy =>
        obtain ⟨u, hu⟩ := hx
        obtain ⟨v, hv⟩ := hy
        exact ⟨u + v, by rw [map_add, hu, hv, tmul_add]⟩
      | mul x y _ _ hx hy =>
        obtain ⟨u, hu⟩ := hx
        obtain ⟨v, hv⟩ := hy
        exact ⟨u * v, by rw [map_mul, hu, hv, Algebra.TensorProduct.tmul_mul_tmul, one_mul]⟩
    refine ⟨a ⊗ₜ 1 * w, ?_⟩
    rw [map_mul, hw, shear_tmul, hP.coact_one, mul_one, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul]
  | add x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, map_add ..⟩

/-- The Reynolds operator as a projection onto the invariants, linear over them. -/
def invariantProjection (hμ : IsNormalizedIntegral μ) :
    A →ₗ[hP.invariantSubalgebra] hP.invariantSubalgebra where
  toFun a := ⟨P.reynolds μ a, P.reynolds_mem_invariants hμ a⟩
  map_add' a a' := Subtype.ext (map_add (P.reynolds μ) a a')
  map_smul' b a := Subtype.ext (hP.reynolds_mul μ b.2 a)

/-- The projection is the Reynolds operator. -/
@[simp]
theorem coe_invariantProjection (hμ : IsNormalizedIntegral μ) (a : A) :
    (hP.invariantProjection hμ a : A) = P.reynolds μ a :=
  rfl

/-- For a free action finitely many elements are expanded by the Reynolds operator:
`x = ∑ aₗ R (bₗ x)`. -/
theorem exists_expansion (hμ : IsNormalizedIntegral μ) (hfree : Function.Surjective hP.shear)
    (F : Finset A) :
    ∃ L : Finset (A × A), ∀ x ∈ F, ∑ l ∈ L, l.1 * P.reynolds μ (l.2 * x) = x := by
  classical
  choose D hD using fun x : A ↦ TensorProduct.exists_finset (P.coact x)
  let W : Submodule k H := Submodule.span k ↑(F.biUnion fun x ↦ (D x).image Prod.snd)
  have : Module.Finite k W := Module.Finite.span_of_finite k (Finset.finite_toSet _)
  obtain ⟨h, hh⟩ := hμ.exists_counit_eq W
  obtain ⟨z, hz⟩ := hfree (1 ⊗ₜ h)
  obtain ⟨L, rfl⟩ := TensorProduct.exists_finset z
  refine ⟨L, fun x hx ↦ ?_⟩
  let T : A ⊗[k] H →ₗ[k] A := (TensorProduct.rid k A).toLinearMap ∘ₗ μ.lTensor A
  have hT : ∀ (a : A) (w : A ⊗[k] H), T ((a ⊗ₜ 1) * w) = a * T w := fun a w ↦ by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [T]
    | add w w' hw hw' => simp only [mul_add, map_add, hw, hw']
  calc ∑ l ∈ L, l.1 * P.reynolds μ (l.2 * x)
      = T ((∑ l ∈ L, (l.1 ⊗ₜ[k] (1 : H)) * P.coact l.2) * P.coact x) := by
        simp only [Finset.sum_mul, map_sum, mul_assoc, hT, ← hP.coact_mul]
        rfl
    _ = T ((1 ⊗ₜ h) * P.coact x) := by
        rw [← hz, map_sum]
        simp only [shear_tmul]
    _ = TensorProduct.rid k A ((counit (R := k) (A := H)).lTensor A (P.coact x)) := by
        rw [hD x, Finset.mul_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpW : p.2 ∈ W := Submodule.subset_span
          (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image_of_mem _ hp⟩))
        simp [T, mul_comm h, hh _ hpW]
    _ = x := P.rid_lTensor_counit_coact x

/-- The invariants of a free action have the whole algebra as a flat module. -/
theorem flat (hμ : IsNormalizedIntegral μ) (hfree : Function.Surjective hP.shear) :
    Module.Flat hP.invariantSubalgebra A := by
  classical
  refine Module.Flat.iff_lTensor_preserves_injective_linearMap.mpr fun N N' _ _ _ _ f hf ↦ ?_
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset z
  obtain ⟨L, hL⟩ := hP.exists_expansion hμ hfree (S.image Prod.fst)
  let φ : A → A →ₗ[hP.invariantSubalgebra] hP.invariantSubalgebra := fun b ↦
    hP.invariantProjection hμ ∘ₗ LinearMap.mulLeft hP.invariantSubalgebra b
  have hx : ∀ p ∈ S, p.1 = ∑ l ∈ L, φ l.2 p.1 • l.1 := fun p hp ↦ by
    conv_lhs => rw [← hL p.1 (Finset.mem_image_of_mem _ hp)]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  have hz' : ∀ b : A, ∑ p ∈ S, φ b p.1 • f p.2 = 0 := fun b ↦ by
    have := congrArg (fun w ↦ TensorProduct.lid hP.invariantSubalgebra N' ((φ b).rTensor N' w)) hz
    simpa [map_sum] using this
  calc ∑ p ∈ S, p.1 ⊗ₜ[hP.invariantSubalgebra] p.2
      = ∑ p ∈ S, ∑ l ∈ L, l.1 ⊗ₜ[hP.invariantSubalgebra] (φ l.2 p.1 • p.2) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        conv_lhs => rw [hx p hp]
        simp only [sum_tmul, smul_tmul]
    _ = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [← tmul_sum, show ∑ p ∈ S, φ l.2 p.1 • p.2 = 0 from hf (by simpa using hz' l.2),
          tmul_zero]

/-- The algebra of a free action is faithfully flat over its invariants. -/
theorem faithfullyFlat (hμ : IsNormalizedIntegral μ) (hfree : Function.Surjective hP.shear) :
    Module.FaithfullyFlat hP.invariantSubalgebra A := by
  have := hP.flat hμ hfree
  refine Module.FaithfullyFlat.iff_flat_and_lTensor_faithful _ _ |>.2
    ⟨inferInstance, fun N _ _ hN ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_ne (0 : N)
  refine nontrivial_of_ne ((1 : A) ⊗ₜ[hP.invariantSubalgebra] n) 0 fun h ↦ hn ?_
  have := congrArg (fun w ↦ TensorProduct.lid hP.invariantSubalgebra N
    ((hP.invariantProjection hμ).rTensor N w)) h
  have h1 : hP.invariantProjection hμ 1 = 1 :=
    Subtype.ext (P.reynolds_of_mem hμ (show 1 ∈ P.invariants from hP.invariantSubalgebra.one_mem))
  simpa [h1] using this

/-- The shear map of a free action is bijective: the affine quotient is a torsor. -/
theorem bijective_shear (hμ : IsNormalizedIntegral μ) (hfree : Function.Surjective hP.shear) :
    Function.Bijective hP.shear := by
  classical
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦ ?_, hfree⟩
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset z
  obtain ⟨L, hL⟩ := hP.exists_expansion hμ hfree (S.image Prod.snd)
  let R := hP.invariantProjection hμ
  let T : A ⊗[k] H →ₗ[k] A := (TensorProduct.rid k A).toLinearMap ∘ₗ μ.lTensor A
  have hT : ∀ (a : A) (w : A ⊗[k] H), T ((a ⊗ₜ 1) * w) = a * T w := fun a w ↦ by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [T]
    | add w w' hw hw' => simp only [mul_add, map_add, hw, hw']
  have hzero : ∀ b : A, ∑ p ∈ S, p.1 * P.reynolds μ (b * p.2) = 0 := fun b ↦ by
    calc ∑ p ∈ S, p.1 * P.reynolds μ (b * p.2)
        = T (P.coact b * hP.shear (∑ p ∈ S, p.1 ⊗ₜ p.2)) := by
          simp only [map_sum, shear_tmul, Finset.mul_sum, mul_left_comm (P.coact b), hT,
            ← hP.coact_mul]
          rfl
      _ = 0 := by rw [hz, mul_zero, map_zero]
  calc ∑ p ∈ S, p.1 ⊗ₜ[hP.invariantSubalgebra] p.2
      = ∑ p ∈ S, ∑ l ∈ L, (R (l.2 * p.2) • p.1) ⊗ₜ[hP.invariantSubalgebra] l.1 := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        conv_lhs => rw [← hL p.2 (Finset.mem_image_of_mem _ hp), tmul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [smul_tmul, show l.1 * P.reynolds μ (l.2 * p.2) = R (l.2 * p.2) • l.1 from mul_comm _ _]
    _ = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [← sum_tmul, show ∑ p ∈ S, R (l.2 * p.2) • p.1 = 0 from ?_, zero_tmul]
        rw [← hzero l.2]
        exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _

end IsAlgebraCoaction

end RightComodule
