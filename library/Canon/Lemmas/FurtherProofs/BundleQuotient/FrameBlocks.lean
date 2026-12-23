import Canon.Lemmas.FurtherProofs.BundleQuotient.FrameChange
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Frames in blocks over a principal ideal domain

Over a principal ideal domain the sections of a twisted bundle without first cohomology have a frame
in blocks. The number of its members in a block can be read off at any member of the family.

## Main results

* `BundleQuotient.BlockRepresentation.exists_isFrame`: frames in blocks exist.
* `BundleQuotient.BlockRepresentation.card_eq_card`: the number of members in a block.
* `BundleQuotient.Setting.exists_isFrame_of_hom`: frames in the same blocks as one of a member.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)

universe u

namespace BundleQuotient

/-- Over a principal ideal domain a module that is the sum of the ranges of orthogonal projections
has a basis of elements that one of the projections fixes. -/
theorem exists_basis_of_projections {R M ι : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.IsTorsionFree R M] [Fintype ι] {p : ι → M →ₗ[R] M} (hsum : ∀ x, ∑ i, p i x = x)
    (hp : ∀ i j, i ≠ j → ∀ x, p i (p j x) = 0) :
    ∃ (a : ℕ) (β : Fin a → ι) (b : Module.Basis (Fin a) R M), ∀ j, p (β j) (b j) = b j := by
  classical
  have hi : ∀ i x, p i (p i x) = p i x := fun i x ↦ by
    conv_rhs =>
      rw [← hsum x, map_sum, Finset.sum_eq_single i (fun j _ hj ↦ hp i j hj.symm x) (by simp)]
  let e : (∀ i, LinearMap.range (p i)) ≃ₗ[R] M := LinearEquiv.symm
    { toFun := fun x i ↦ ⟨p i x, x, rfl⟩
      map_add' := fun x y ↦ funext fun i ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun r x ↦ funext fun i ↦ Subtype.ext (map_smul _ _ _)
      invFun := fun f ↦ ∑ i, (f i : M)
      left_inv := hsum
      right_inv := fun f ↦ funext fun i ↦ Subtype.ext <| by
        dsimp only
        rw [map_sum, Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp)]
        · obtain ⟨x, hx⟩ := (f i).2
          rw [← hx, hi]
        · obtain ⟨x, hx⟩ := (f j).2
          rw [← hx, hp i j hj.symm] }
  let B := (Pi.basis fun i ↦ Module.Free.chooseBasis R (LinearMap.range (p i))).map e
  refine ⟨_, fun j ↦ ((Fintype.equivFin _).symm j).1, B.reindex (Fintype.equivFin _), fun j ↦ ?_⟩
  obtain ⟨⟨i, l⟩, rfl⟩ := (Fintype.equivFin _).surjective j
  have hB : B ⟨i, l⟩ = Module.Free.chooseBasis R (LinearMap.range (p i)) l := by
    rw [Module.Basis.map_apply, Pi.basis_apply]
    exact (Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)).trans (by simp)
  obtain ⟨x, hx⟩ := (Module.Free.chooseBasis R (LinearMap.range (p i)) l).2
  simp [hB, ← hx, hi]

end BundleQuotient

namespace BundleQuotient.BlockRepresentation

attribute [local instance] AffineTorsor.rowsModule

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} (V : BlockRepresentation k H) (T : TwoChartTorsor H C R) {m : ℤ}

/-- The component of a global section in a block, linear over the parameters. -/
def sectionComponent (m : ℤ) (b : ℕ) :
    LinearMap.ker (T.cechBase V.c m) →ₗ[R] LinearMap.ker (T.cechBase V.c m) where
  toFun x := ⟨V.component T b x.1, by
    have hx := x.2
    rw [LinearMap.mem_ker, TwoChartTorsor.cechBase_apply] at hx ⊢
    exact V.component_mem_sections hx b⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' r x := Subtype.ext (V.component_baseSMul r b x.1)

variable {T}

variable (T m) in
theorem sectionComponent_sectionComponent {b b' : ℕ} (hb : b ≠ b') (x) :
    V.sectionComponent T m b (V.sectionComponent T m b' x) = 0 :=
  Subtype.ext (V.component_component_of_ne hb x.1)

/-- Sections are the sums of their components. -/
theorem sum_component (x : T.P₀.rows V.c × T.P₁.rows V.c) :
    ∑ b ∈ Finset.univ.image V.block, V.component T b x = x := by
  have key : ∀ {B : Type u} [CommRing B] [Algebra k B] {P : AffineTorsor k H B} (v : P.rows V.c),
      ∑ b ∈ Finset.univ.image V.block, V.rowComponent P b v = v := fun v ↦
    Subtype.ext (funext fun i ↦ by simp [rowComponent_apply])
  exact Prod.ext ((Prod.fst_sum ..).trans (key x.1)) ((Prod.snd_sum ..).trans (key x.2))

/-- Over a principal ideal domain there are frames in blocks. -/
theorem exists_isFrame [IsDomain R] [IsPrincipalIdealRing R]
    (hT : Function.Surjective (T.cech V.c m)) :
    ∃ (a : ℕ) (β : Fin a → ℕ) (w : Fin a → T.P₀.rows V.c × T.P₁.rows V.c), T.IsFrame V.c m w ∧
      ∀ i, V.component T (β i) (w i) = w i := by
  obtain ⟨_, _⟩ := T.finite_projective_sections V.isComatrix hT
  obtain ⟨a, β, b, hb⟩ := exists_basis_of_projections (R := R)
    (M := LinearMap.ker (T.cechBase V.c m))
    (p := fun b : Finset.univ.image V.block ↦ V.sectionComponent T m b) (fun x ↦ Subtype.ext <| by
      rw [Submodule.coe_sum]
      exact (Finset.sum_coe_sort _ fun b ↦ V.component T b x.1).trans (V.sum_component x.1))
    fun i j hij ↦ V.sectionComponent_sectionComponent T m (Subtype.coe_ne_coe.2 hij)
  exact ⟨a, fun i ↦ β i, _, T.isFrame_of_basis b, fun i ↦ congrArg Subtype.val (hb i)⟩

/-- Frames in blocks have the same number of members in each block. -/
theorem card_eq_card [Nontrivial R] {a a' : ℕ} {β : Fin a → ℕ} {β' : Fin a' → ℕ}
    {v : Fin a → T.P₀.rows V.c × T.P₁.rows V.c} {w : Fin a' → T.P₀.rows V.c × T.P₁.rows V.c}
    (hv : T.IsFrame V.c m v) (hw : T.IsFrame V.c m w)
    (hvβ : ∀ i, V.component T (β i) (v i) = v i) (hwβ : ∀ i, V.component T (β' i) (w i) = w i)
    (b : ℕ) : Fintype.card {i // β i = b} = Fintype.card {i // β' i = b} := by
  obtain ⟨M, N, h, h', hM, hN⟩ := hv.exists_matrix hw
  have hM0 : ∀ i j, β i ≠ β' j → M i j = 0 := fun i j hij ↦
    V.eq_zero_of_sum_baseSMul (r := fun i ↦ M i j) hv hvβ (by rw [hM, hwβ]) hij
  have hN0 : ∀ i j, β' i ≠ β j → N i j = 0 := fun i j hij ↦
    V.eq_zero_of_sum_baseSMul (r := fun i ↦ N i j) hw hwβ (by rw [hN, hvβ]) hij
  have key : ∀ {a a' : ℕ} {β : Fin a → ℕ} {β' : Fin a' → ℕ} {M : Matrix (Fin a) (Fin a') R}
      {N : Matrix (Fin a') (Fin a) R}, M * N = 1 → (∀ i j, β i ≠ β' j → M i j = 0) →
      (M.submatrix Subtype.val Subtype.val : Matrix {i // β i = b} {i // β' i = b} R) *
        (N.submatrix Subtype.val Subtype.val : Matrix {i // β' i = b} {i // β i = b} R) =
          (1 : Matrix {i // β i = b} {i // β i = b} R) := fun {a a' β β' M N} h h0 ↦ by
    ext i j
    have h1 := congrFun (congrFun h i.1) j.1
    rw [Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype fun x ↦ β' x = b, add_eq_left.2
      (Finset.sum_eq_zero fun x _ ↦ by rw [h0 _ _ fun e ↦ x.2 (e.symm.trans i.2), zero_mul])] at h1
    simpa [Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff] using h1
  exact Matrix.square_of_invertible _ _ (key h hM0) (key h' hN0)

end BundleQuotient.BlockRepresentation

namespace BundleQuotient.Setting

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {D : Setting C H}

/-- The members of a frame are in their blocks. -/
theorem IsThetaFrame.component_eq_self {R : Type u} [CommRing R] [Algebra k R]
    {T : TwoChartTorsor H C R} {l : Fin (D.r * D.e) → Fin D.r → k}
    {w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c} (hw : D.IsThetaFrame l T w) (j : Fin D.a) :
    D.component T (D.frameBlock j) (w j) = w j :=
  D.component_eq_self_iff.2 ⟨hw.fst_eq_zero j, hw.snd_eq_zero j⟩

/-- A family over a principal ideal domain without first cohomology has a frame in the same blocks
as one of its members. -/
theorem exists_isFrame_of_hom {R R' : Type u} [CommRing R] [Algebra k R] [IsDomain R]
    [IsPrincipalIdealRing R] [CommRing R'] [Algebra k R'] [Nontrivial R'] {T : TwoChartTorsor H C R}
    (hT : Function.Surjective (T.cech D.c D.m)) {χ : R →ₐ[k] R'} {T' : TwoChartTorsor H C R'}
    (h : TwoChartTorsor.Hom χ T T') {l : Fin (D.r * D.e) → Fin D.r → k}
    {w : Fin D.a → T'.P₀.rows D.c × T'.P₁.rows D.c} (hw : D.IsThetaFrame l T' w) :
    ∃ v : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c, T.IsFrame D.c D.m v ∧
      ∀ j, D.component T (D.frameBlock j) (v j) = v j := by
  obtain ⟨a, β, v, hv, hvβ⟩ := D.exists_isFrame hT
  have hcard := D.card_eq_card hw.isFrame (h.isFrame D.isComatrix hT hv) hw.component_eq_self
    (β' := β) fun i ↦ by rw [Function.comp_apply, ← D.mapPair_component, hvβ]
  let σ : Fin D.a ≃ Fin a := Equiv.ofFiberEquiv fun b ↦ Fintype.equivOfCardEq (hcard b)
  refine ⟨v ∘ σ, hv.comp_equiv σ, fun j ↦ ?_⟩
  rw [← Equiv.ofFiberEquiv_map (fun b ↦ Fintype.equivOfCardEq (hcard b)) j]
  exact hvβ _

end BundleQuotient.Setting
