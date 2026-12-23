import Canon.Lemmas.LanglandsStatement.Semipurity.StrictBound
import Canon.Lemmas.LanglandsStatement.WeylSymbol

/-!
# Horizontal relations transversal to an orbit

Let vector fields `v_a` be tangent to orbits, `z` functions on which their matrix is invertible and
`w` the commuting combinations dual to the `z`. Operators along a transversal slice, given by a
map of a Weyl algebra whose derivations normalise the span of the `v_a`, correct to operators
commuting with the `w` and the `z` and acting alike on horizontal vectors. So a solution of the
horizontal relations of generators in a module torsion along the slice is a map from the module
they generate over the slice into such a module: it is zero when the latter has no non-zero map to
modules supported at the origin of the slice, as for a middle extension, and then the extensions
in the degree of `StrictBound` vanish.

## Main results

* `Semipurity.exists_transversal_hom`: the corrected operators.
* `Semipurity.subsingleton_ext_of_transversal`: the vanishing.
-/

universe w u

open CategoryTheory Abelian TensorProduct MulOpposite Monodromic

open scoped ModuleCat

noncomputable section

namespace Semipurity

section Commutator

variable {R D : Type*} [CommRing R] [Ring D] {ψ : R →+* D} {d : ℕ} {v : Fin d → D}

/-- An operator that lifts a derivation and normalises the span of a family brackets that span
into itself. -/
theorem lift_commutator_mem_range_combination {E : D} {η : R → R}
    (hE : ∀ a, E * ψ a = ψ a * E + ψ (η a))
    (hEv : ∀ b, E * v b - v b * E ∈ (combination ψ v).range) {Y : D}
    (hY : Y ∈ (combination ψ v).range) : E * Y - Y * E ∈ (combination ψ v).range := by
  obtain ⟨c, rfl⟩ := hY
  simp only [combination_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine sum_mem fun b _ => ?_
  have h : E * (ψ (c b) * v b) - ψ (c b) * v b * E =
      ψ (η (c b)) • v b + ψ (c b) • (E * v b - v b * E) := by
    simp only [smul_eq_mul, ← mul_assoc, hE, add_mul, mul_sub]
    abel
  rw [h]
  exact add_mem (smul_mem_range_combination ψ _ (self_mem_range_combination ψ v b))
    (smul_mem_range_combination ψ _ (hEv b))

end Commutator

variable {k : Type u} [Field k] {R D : Type u} [CommRing R] [Ring D] [Algebra k D] {ψ : R →+* D}
  {d p : ℕ} {v w : Fin d → D} {θ δ : Fin d → Derivation ℤ R R} {z : Fin d → R} {σ : Fin p → R}

section

variable (hψ : Function.Injective ψ) (hv : ∀ a f, v a * ψ f = ψ f * v a + ψ (θ a f))
  (hdet : IsUnit (Matrix.of fun a i => θ a (z i)).det)

include hψ hv hdet in
/-- A combination of the vector fields commuting with the functions `z` is zero. -/
theorem eq_zero_of_commute_functions {Z : D} (hZ : Z ∈ (combination ψ v).range)
    (hzZ : ∀ i, Commute Z (ψ (z i))) : Z = 0 := by
  classical
  obtain ⟨c, rfl⟩ := hZ
  let Θ : Matrix (Fin d) (Fin d) R := Matrix.of fun a i => θ a (z i)
  have hmul : Matrix.vecMul c Θ = 0 := funext fun i => hψ (by
    have h := sub_eq_zero.2 (hzZ i).eq
    simp only [combination_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib] at h
    rw [Pi.zero_apply, map_zero, Matrix.vecMul, dotProduct, map_sum, ← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc, hv, mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul,
      mul_comm (z i), add_sub_cancel_left]
    rfl)
  have hc : c = 0 := by
    have := congrArg (fun y => Matrix.vecMul y Θ⁻¹) hmul
    simpa [Θ, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet] using this
  rw [hc, map_zero]

variable (hbr : ∀ a b, v a * v b - v b * v a ∈ (combination ψ v).range)
  (hspan : ∀ i, w i ∈ (combination ψ v).range)
  (hw : ∀ i f, w i * ψ f = ψ f * w i + ψ (δ i f))
  (hdual : ∀ i j, δ j (z i) = if i = j then 1 else 0)
  (ρ : WeylAlgebra k (Fin p) →ₐ[k] D) (hX : ∀ l, ρ (WeylAlgebra.X l) = ψ (σ l))
  (hσ : ∀ i l, δ i (σ l) = 0) {ε : Fin p → R → R}
  (hE : ∀ l a, ρ (WeylAlgebra.D l) * ψ a = ψ a * ρ (WeylAlgebra.D l) + ψ (ε l a))
  (hEv : ∀ l b, ρ (WeylAlgebra.D l) * v b - v b * ρ (WeylAlgebra.D l) ∈ (combination ψ v).range)

include hψ hv hdet hbr hspan hw hdual hX hσ hE hEv in
/-- Transversal operators correct to operators commuting with the dual fields and the functions
`z`, with the same action on horizontal vectors. -/
theorem exists_transversal_hom :
    ∃ π : WeylAlgebra k (Fin p) →ₐ[k] D, (∀ l, π (WeylAlgebra.X l) = ψ (σ l)) ∧
      (∀ P i, Commute (π P) (w i)) ∧ (∀ P i, Commute (π P) (ψ (z i))) ∧
      ∀ {M : Type u} [AddCommGroup M] [Module D M] (y : M), (∀ i, w i • y = 0) →
        ∀ P, π P • y = ρ P • y := by
  classical
  let E : Fin p → D := fun l => ρ (WeylAlgebra.D l)
  let B : Fin p → D := fun l => ∑ i, ψ (ε l (z i)) * w i
  let E' : Fin p → D := fun l => E l - B l
  let ε' : Fin p → R → R := fun l a => ε l a - ∑ i, ε l (z i) * δ i a
  have hwv : ∀ j b, w j * v b - v b * w j ∈ (combination ψ v).range := fun j b => by
    rw [← neg_sub]
    exact neg_mem (lift_commutator_mem_range_combination (hv b) (hbr b) (hspan j))
  have hBm : ∀ l, B l ∈ (combination ψ v).range := fun l =>
    sum_mem fun i _ => smul_mem_range_combination ψ (N := D) _ (hspan i)
  have hE' : ∀ l a, E' l * ψ a = ψ a * E' l + ψ (ε' l a) := fun l a => by
    simp only [E', B, E, ε', sub_mul, mul_sub, hE, Finset.sum_mul, Finset.mul_sum, map_sub,
      map_sum, mul_assoc, hw, mul_add, Finset.sum_add_distrib, map_mul,
      fun i => ((Commute.all a (ε l (z i))).map ψ).left_comm]
    abel
  have hzE : ∀ l i, Commute (E' l) (ψ (z i)) := fun l i => by
    have h0 : ε' l (z i) = 0 := by
      simp [ε', hdual]
    rw [Commute, SemiconjBy, hE', h0, map_zero, add_zero]
  have hE'v : ∀ l b, E' l * v b - v b * E' l ∈ (combination ψ v).range := fun l b => by
    have h : E' l * v b - v b * E' l =
        (E l * v b - v b * E l) - (B l * v b - v b * B l) := by simp only [E']; noncomm_ring
    rw [h]
    refine sub_mem (hEv l b) ?_
    rw [← neg_sub]
    exact neg_mem (lift_commutator_mem_range_combination (hv b) (hbr b) (hBm l))
  have hwE : ∀ l j, Commute (E' l) (w j) := fun l j => by
    refine sub_eq_zero.1 (eq_zero_of_commute_functions hψ hv hdet
      (lift_commutator_mem_range_combination (hE' l) (hE'v l) (hspan j)) fun i => ?_)
    have h1 := (hzE l i).eq
    have h2 : w j * ψ (z i) = ψ (z i) * w j + ψ (δ j (z i)) := hw j (z i)
    have h3 : E' l * ψ (δ j (z i)) = ψ (δ j (z i)) * E' l := by
      rw [hdual]; split_ifs <;> simp
    generalize E' l = a at h1 h3 ⊢
    rw [Commute, SemiconjBy, sub_mul, mul_sub, mul_assoc, h2, mul_add, h3, ← mul_assoc, h1,
      mul_assoc (w j), h1, ← mul_assoc (w j), h2, add_mul, mul_assoc, mul_assoc]
    abel
  have hEE : ∀ l m, Commute (E' l) (E' m) := fun l m => by
    refine sub_eq_zero.1 (eq_zero_of_commute_functions hψ hv hdet ?_ fun i =>
      ((hzE l i).mul_left (hzE m i)).sub_left ((hzE m i).mul_left (hzE l i)))
    have hc : E l * E m = E m * E l := by
      simp only [E, ← map_mul, (Weyl.D_comm l m).eq]
    have h : E' l * E' m - E' m * E' l =
        (E m * B l - B l * E m) - (E' l * B m - B m * E' l) := by
      simp only [E', mul_sub, sub_mul, hc]
      abel
    rw [h]
    exact sub_mem (lift_commutator_mem_range_combination (hE m) (hEv m) (hBm l))
      (lift_commutator_mem_range_combination (hE' l) (hE'v l) (hBm m))
  have hwσ : ∀ i l, Commute (w i) (ψ (σ l)) := fun i l => by
    rw [Commute, SemiconjBy, hw, hσ, map_zero, add_zero]
  have hEσ : ∀ l m, E' l * ψ (σ m) = ψ (σ m) * E' l + if l = m then 1 else 0 := fun l m => by
    have hr : ρ (WeylAlgebra.D l) * ψ (σ m) =
        ψ (σ m) * ρ (WeylAlgebra.D l) + if l = m then 1 else 0 := by
      rw [← hX m, ← map_mul, ← map_mul]
      split_ifs with h
      · subst h; rw [Weyl.D_X_self, map_add, map_one]
      · rw [Weyl.D_X_of_ne h, add_zero]
    have hB : Commute (B l) (ψ (σ m)) :=
      Commute.sum_left _ _ _ fun i _ => ((Commute.all _ _).map ψ).mul_left (hwσ i m)
    simp only [E', E, sub_mul, mul_sub, hr, hB.eq]
    abel
  let π : WeylAlgebra k (Fin p) →ₐ[k] D := WeylAlgebra.lift (fun l => ψ (σ l)) E'
    (fun i j => ((Commute.all (σ i) (σ j)).map ψ).eq) (fun i j => (hEE i j).eq)
    (fun i j h => by rw [hEσ, if_neg h, add_zero]) (fun i => by rw [hEσ, if_pos rfl])
  have hπX : ∀ l, π (WeylAlgebra.X l) = ψ (σ l) := fun l => by
    simp [π, WeylAlgebra.lift, WeylAlgebra.X]
  have hπD : ∀ l, π (WeylAlgebra.D l) = E' l := fun l => by
    simp [π, WeylAlgebra.lift, WeylAlgebra.D]
  have hgen : ∀ y, (∀ l, Commute (E' l) y) → (∀ l, Commute (ψ (σ l)) y) → ∀ P, Commute (π P) y := by
    intro y hy hy' P
    induction P using Weyl.induction_left with
    | one => rw [map_one]; exact Commute.one_left y
    | add a b ha hb => rw [map_add]; exact ha.add_left hb
    | smul c a ha => rw [map_smul]; exact ha.smul_left c
    | X l a ha => rw [map_mul, hπX]; exact (hy' l).mul_left ha
    | D l a ha => rw [map_mul, hπD]; exact (hy l).mul_left ha
  refine ⟨π, hπX, fun P i => hgen _ (fun l => hwE l i) (fun l => (hwσ i l).symm) P,
    fun P i => hgen _ (fun l => hzE l i) (fun l => (Commute.all _ _).map ψ) P, fun y hy P => ?_⟩
  have hπy : ∀ P i, w i • π P • y = 0 := fun P i => by
    rw [smul_smul, ← (hgen _ (fun l => hwE l i) (fun l => (hwσ i l).symm) P).eq, mul_smul, hy,
      smul_zero]
  induction P using Weyl.induction_left with
  | one => simp
  | add a b ha hb => rw [map_add, map_add, add_smul, add_smul, ha, hb]
  | smul c a ha => rw [map_smul, map_smul, Algebra.smul_def, Algebra.smul_def, mul_smul, mul_smul, ha]
  | X l a ha => rw [map_mul, map_mul, hπX, hX, mul_smul, mul_smul, ha]
  | D l a ha =>
    rw [map_mul, map_mul, hπD, mul_smul, mul_smul, ← ha]
    simp [E', E, B, sub_smul, Finset.sum_smul, mul_smul, hπy]

end

/-- A solution in a module of the relations of generators over a subring is zero when the module
they generate has no non-zero map to modules torsion along some elements. -/
theorem eq_zero_of_relations {A : Type u} [Ring A] (π : A →+* D) {X : Fin p → A} {r : ℕ}
    {M₀ : Type u} [AddCommGroup M₀] [Module A M₀] {m₀ : Fin r → M₀}
    (hm₀ : Submodule.span A (Set.range m₀) = ⊤)
    (hM₀ : ∀ (N : Type u) [AddCommGroup N] [Module A N],
      (∀ l (y : N), ∃ a : ℕ, X l ^ a • y = 0) → ∀ f : M₀ →ₗ[A] N, f = 0)
    {L : Type u} [AddCommGroup L] [Module D L]
    (hL : ∀ l (y : L), ∃ a : ℕ, π (X l) ^ a • y = 0) {ℓ : Fin r → L}
    (hℓ : ∀ P : Fin r → A, ∑ a, P a • m₀ a = 0 → ∑ a, π (P a) • ℓ a = 0) : ℓ = 0 := by
  classical
  let := Module.compHom L π
  let q := Fintype.linearCombination A m₀
  have hq : Function.Surjective q := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hm₀]
  let g : (Fin r → A) →ₗ[A] L := Fintype.linearCombination A ℓ
  let f : M₀ →ₗ[A] L := (LinearMap.ker q).liftQ g (fun P hP => hℓ P hP) ∘ₗ
    (q.quotKerEquivOfSurjective hq).symm.toLinearMap
  have hf := hM₀ L (fun l y => (hL l y).imp fun a ha => by
    change π (X l ^ a) • y = 0
    rw [map_pow, ha]) f
  funext a
  have h := LinearMap.congr_fun hf (q (Pi.single a 1))
  rw [LinearMap.zero_apply] at h
  refine Eq.trans ?_ h
  simp only [f, g, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply]
  exact ((Fintype.linearCombination_apply_single A ℓ a 1).trans (one_smul A (ℓ a))).symm

variable [Module R D] [SMulCommClass R D D] (hright : ∀ (a : R) (P : D), a • P = P * ψ a) {e : ℕ}
  (f : Fin e ↪ Fin d) (hw : ∀ i a, w i * ψ a = ψ a * w i + ψ (δ i a))
  (hwc : ∀ i j, Commute (w i) (w j))
  (hfin : ∀ s : Finset D, ∃ (q : ℕ) (T : Fin q → D), (∀ P ∈ s, P ∈ (combination ψ T).range) ∧
    (∀ j a, w (f j) * T a - T a * w (f j) ∈ (combination ψ T).range) ∧
    ∀ a x, T a * ψ x ∈ (combination ψ T).range)
  {B : Type*} (b : Module.Basis (B × (Fin e →₀ ℕ)) R D)
  (hb : ∀ β α j, b (β, α + Finsupp.single j 1) = b (β, α) * w (f j))
  (hdual : ∀ i j, δ j (z i) = if i = j then 1 else 0) (π : WeylAlgebra k (Fin p) →ₐ[k] D)
  (hπw : ∀ P i, Commute (π P) (w i)) (hπz : ∀ P i, Commute (π P) (ψ (z i)))
  [CharZero k] [HasExt.{w} (ModuleCat.{u} D)] [IsNoetherianRing R] [IsNoetherianRing D]
  {L : ModuleCat.{u} D} (hL : ∀ j (ℓ : L), ∃ a : ℕ, ψ (z (f j) ^ a) • ℓ = 0)
  (hLσ : ∀ l (ℓ : L), ∃ a : ℕ, π (WeylAlgebra.X l) ^ a • ℓ = 0)

include hright hw hwc hfin hb hdual hπw hπz hL hLσ in
/-- A module generated by horizontal vectors whose module over the slice has no non-zero map to
modules supported at the origin has no extensions in degree `e` by a module torsion along the
functions and the slice. -/
theorem subsingleton_ext_of_transversal (hψ : Function.Injective ψ) {M : ModuleCat.{u} D} {r : ℕ}
    (m : Fin r → M) (hgen : Submodule.span D (Set.range m) = ⊤) (hm : ∀ i a, w i • m a = 0)
    {M₀ : Type u} [AddCommGroup M₀] [Module (WeylAlgebra k (Fin p)) M₀] {m₀ : Fin r → M₀}
    (hm₀ : Submodule.span (WeylAlgebra k (Fin p)) (Set.range m₀) = ⊤)
    (hrel : ∀ P : Fin r → WeylAlgebra k (Fin p), ∑ a, P a • m₀ a = 0 → ∑ a, π (P a) • m a = 0)
    (hM₀ : ∀ (N : Type u) [AddCommGroup N] [Module (WeylAlgebra k (Fin p)) N],
      (∀ l (y : N), ∃ a : ℕ, (WeylAlgebra.X l : WeylAlgebra k (Fin p)) ^ a • y = 0) →
        ∀ g : M₀ →ₗ[WeylAlgebra k (Fin p)] N, g = 0) :
    Subsingleton (Ext.{w} M L e) :=
  subsingleton_ext_of_horizontal_generators k hright (w := fun j => w (f j))
    (δ := fun j => δ (f j)) (fun j => hw (f j)) (fun _ _ => hwc _ _) hfin b hb
    (z := fun j => z (f j))
    (fun i j => (hdual (f i) (f j)).trans (if_congr f.injective.eq_iff rfl rfl)) hL hψ m hgen
    (fun j a => hm (f j) a) fun _ _ hℓ =>
      eq_zero_of_relations (π : WeylAlgebra k (Fin p) →+* D) hm₀ hM₀ hLσ fun P hP =>
        hℓ (fun a => π (P a)) (fun _ _ => hπw _ _) (fun _ _ => hπz _ _) (hrel P hP)

end Semipurity
