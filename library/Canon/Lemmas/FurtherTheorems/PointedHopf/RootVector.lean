import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.PositivePart.Basis

/-!
# The root vectors of a braiding

A twist that carries the strings of a braiding of finite Cartan type to those of the braiding of
`U_ζ` has, up to a scalar, one homogeneous preimage of a root vector modulo the Serre elements.

## Main statements

* `FurtherTheorems.PointedHopf.exists_twist_eq_smul`: twists by symmetric matrices.
* `FurtherTheorems.PointedHopf.exists_proj_eq_smul`: the uniqueness of the root vectors.
-/

noncomputable section

open QuantumGroup QuantumGroup.Uq FreeAlgebra GarsideBaxter.FiniteGeneration.Pointed

namespace FurtherTheorems.PointedHopf

variable {ι k : Type*} [Field k]

/-- The scalar by which a twist multiplies a word. -/
def twistScalar (σ : ι → ι → kˣ) : List ι → kˣ
  | [] => 1
  | i :: w => (w.map (σ i)).prod * twistScalar σ w

/-- A twist multiplies a word by a scalar. -/
theorem twist_wordProd (σ : ι → ι → kˣ) (w : List ι) :
    twist (fun a b => (σ a b : k)) (wordProd w) = (twistScalar σ w : k) • wordProd w := by
  induction w with
  | nil => simp [twistScalar]
  | cons i w ih =>
    have h : (w.map fun b => (σ i b : k)).prod = ((w.map (σ i)).prod : kˣ) := by
      rw [← Units.coeHom_apply, map_list_prod, List.map_map]
      rfl
    rw [wordProd_cons, twist_ι_mul, ih, map_smul, scaleHom_wordProd, h, smul_smul, mul_smul_comm,
      twistScalar, Units.val_mul, mul_comm]

/-- For a symmetric matrix it only depends on the letters. -/
theorem twistScalar_eq_of_perm {σ : ι → ι → kˣ} (hσ : ∀ a b, σ a b = σ b a) {w w' : List ι}
    (h : w.Perm w') : twistScalar σ w = twistScalar σ w' := by
  induction h with
  | nil => rfl
  | cons i h ih => rw [twistScalar, twistScalar, ih, (h.map _).prod_eq]
  | swap i j w =>
    simp only [twistScalar, List.map_cons, List.prod_cons, hσ i j]
    ac_rfl
  | trans _ _ h1 h2 => exact h1.trans h2

/-- **The twist by a symmetric matrix is a scalar in every degree.** -/
theorem exists_twist_eq_smul [DecidableEq ι] {σ : ι → ι → kˣ} (hσ : ∀ a b, σ a b = σ b a)
    (v : ι → ℤ) : ∃ c : kˣ, ∀ u ∈ freePiece k v,
      twist (fun a b => (σ a b : k)) u = (c : k) • u := by
  by_cases hv : ∃ w₀ : List ι, wordDegree w₀ = v
  · obtain ⟨w₀, hw₀⟩ := hv
    refine ⟨twistScalar σ w₀, fun u hu => ?_⟩
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      have hp : w.Perm w₀ := List.perm_iff_count.2 fun i =>
        Nat.cast_injective (R := ℤ) (congrFun (hw.trans hw₀.symm) i)
      rw [twist_wordProd, twistScalar_eq_of_perm hσ hp]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
    | smul r x _ hx => rw [map_smul, hx, smul_comm]
  · refine ⟨1, fun u hu => ?_⟩
    have h0 : freePiece k v = ⊥ := by
      rw [freePiece, Submodule.span_eq_bot]
      rintro _ ⟨w, hw, -⟩
      exact absurd ⟨w, hw⟩ hv
    rw [h0, Submodule.mem_bot] at hu
    simp [hu]

section Unique

variable [Fintype ι] [DecidableEq ι] (P : PositiveDatum k ι)

/-- **The homogeneous elements that a twist carries to a root vector are equal to the root vector up
to one scalar**, modulo the Serre elements. -/
theorem exists_proj_eq_smul {δ : ι → ι → k} (hδ0 : ∀ a b, δ a b ≠ 0)
    (hδ : ∀ a b, baseBraiding P.C P.ζ a b * δ a b = P.q a b * δ b a) (r : Fin P.w.length) :
    ∃ c : kˣ, ∀ x ∈ freePiece k (fun i => (P.rootDegree r i : ℤ)),
      toSpec P.C P.ζ (twist δ x) = deConciniKacSpecialization.posRootVector k P.C P.ζ P.w r →
      P.proj x = (c : k) • P.proj (P.rootVector r) := by
  let σ : ι → ι → kˣ := fun a b => Units.mk0 (P.gamma a b * δ a b)
    (mul_ne_zero (P.gamma_ne_zero a b) (hδ0 a b))
  have hσ : ∀ a b, σ a b = σ b a := fun a b => Units.ext (by
    have e1 := P.q_mul_gamma a b
    have e2 := hδ a b
    have hq := P.q_ne_zero a b
    have hb : baseBraiding P.C P.ζ a b ≠ 0 := baseBraiding_ne_zero a b
    refine mul_left_cancel₀ (mul_ne_zero hq hb) ?_
    simp only [σ, Units.val_mk0]
    linear_combination baseBraiding P.C P.ζ a b * δ a b * e1 +
      baseBraiding P.C P.ζ a b * P.gamma b a * e2)
  obtain ⟨c, hc⟩ := exists_twist_eq_smul hσ fun i => (P.rootDegree r i : ℤ)
  refine ⟨c⁻¹, fun x hx h => ?_⟩
  have h0 : toSpec P.C P.ζ (twist δ x - P.baseRootVector r) = 0 := by
    rw [map_sub, h, P.toSpec_baseRootVector, sub_self]
  have h1 := P.proj_twist_eq_zero_iff.2 h0
  have e : twist (P.gamma * δ) x = (c : k) • x := hc x hx
  rw [map_sub, map_sub, sub_eq_zero, twist_twist, e, map_smul] at h1
  rw [show P.rootVector r = twist P.gamma (P.baseRootVector r) from rfl, ← h1, smul_smul,
    Units.inv_mul, one_smul]

end Unique

end FurtherTheorems.PointedHopf
