/-
The Frobenius algebra of a cohomological field theory.
-/
import Canon.Lemmas.FurtherTheory.UnitalCohFT.HomogeneityWeights
import Canon.Lemmas.OpenClosedTFT.SemisimpleBulk
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Boundary.SphereFamily
import Canon.Lemmas.StableMappingClass.Recon.Connected.SmoothJoined

/-!
# The Frobenius algebra of a cohomological field theory

The product of a cohomological field theory with flat unit on the Deligne–Mumford spaces makes its
space of vectors a commutative Frobenius algebra.  It is associative because the space of
four-pointed spheres is connected, so that its boundary points all give the same number.  The
algebra is semisimple exactly if its Euler class is invertible.

## Main results

* `FurtherTheory.CohFT.mul_assoc`, `pairing_mul_left`: the laws of the algebra.
* `FurtherTheory.CohFT.isSemisimple_iff_eulerClass`: semisimplicity.
-/

open AlgebraicTopology StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace FurtherTheory

open StableNodalCurve (Moduli)

/-- The space `M̄_{0,4}` is path connected. -/
theorem DeligneMumford.pathConnectedSpace_zero_four : PathConnectedSpace (Moduli 0 4) := by
  have := locallyPathConnectedSpace_moduli (g := 0) (n := 4) (by norm_num)
  obtain ⟨p, -, hp⟩ := isPathConnected_smooth_zero_four
  have h : ∀ x, Joined p x := fun x => by
    obtain ⟨y, hy, hxy⟩ := (dense_smooth exists_modelFamily).exists_mem_open
      (IsOpen.pathComponent x) ⟨x, mem_pathComponent_self x⟩
    exact (hp hy).joined.trans (hxy : Joined x y).symm
  exact ⟨⟨p⟩, fun x y => (h x).symm.trans (h y)⟩

namespace CohFT

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

/-- The space `M(0, 4)` is path connected. -/
theorem pathConnectedSpace_zero_four (hM : M.IsDeligneMumford) :
    PathConnectedSpace (M.space 0 4) := by
  have := DeligneMumford.pathConnectedSpace_zero_four
  obtain ⟨e, -⟩ := id hM
  exact (e 0 4).symm.surjective.pathConnectedSpace (e 0 4).symm.continuous

/-- **The pairing is invariant**: `η(u · w, x) = η(u, w · x)`. -/
theorem pairing_mul_left (hM : M.IsDeligneMumford) (F : UnitalCohFT M V) (u w x : V) :
    F.pairing (F.mul u w) x = F.pairing u (F.mul w x) := by
  rw [mul_comm' hM, pairing_mul_right_comm hM, F.pairing_isSymm.eq]

/-- **The four-point number at any point of `M(0, 4)`.** -/
theorem valueAt_omega_four (hM : M.IsDeligneMumford) (F : UnitalCohFT M V) (p : M.space 0 4)
    (u v w x : V) :
    ComplexCohomology.valueAt p (F.omega 0 4 ![u, v, w, x]) =
      F.pairing (F.mul u v) (F.mul w x) := by
  have := pathConnectedSpace_zero_four hM
  obtain ⟨q⟩ : Nonempty (M.space 0 3) :=
    (intersectionFacts_of_isDeligneMumford hM).pathConnectedSpace_zero_three.nonempty
  let b := Module.finBasis ℂ V
  have h := F.omega_glueSep (g₁ := 0) (n₁ := 2) (g₂ := 0) (n₂ := 2) (g := 0) (n := 4) rfl rfl
    (by norm_num) (by norm_num) b ![u, v, w, x]
  have h1 : ∀ y : V, Fin.snoc (α := fun _ => V)
      (fun a => ![u, v, w, x] (Fin.cast rfl (Fin.castAdd 2 a))) y = ![u, v, y] := fun y =>
    funext fun a => by fin_cases a <;> rfl
  have h2 : ∀ y : V, Fin.snoc (α := fun _ => V)
      (fun a => ![u, v, w, x] (Fin.cast rfl (Fin.natAdd 2 a))) y = ![w, x, y] := fun y =>
    funext fun a => by fin_cases a <;> rfl
  have h3 : ∀ a c d : V, F.omega 0 (2 + 1) ![a, c, d] = F.pairing (F.mul a c) d • 1 :=
    omega_three_eq hM F
  simp only [h1, h2, h3, map_smul, map_one, smul_mul_smul_comm, _root_.mul_one,
    ← Finset.sum_smul] at h
  rw [valueAt_congr (PathConnectedSpace.joined p ((M.glueSep (g₁ := 0) (n₁ := 2) (g₂ := 0)
    (n₂ := 2) rfl rfl).hom (q, q)))]
  refine (valueAt_pullback _ _ _).symm.trans ((congrArg _ h).trans ?_)
  rw [map_smul, valueAt_unit, smul_eq_mul, _root_.mul_one]
  conv_rhs => rw [← (F.pairing.dualBasis F.pairing_nondegenerate b).sum_repr (F.mul u v)]
  simp only [LinearMap.BilinForm.dualBasis_repr_apply, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (F.pairing_isSymm.eq _ _)

/-- **The product is associative.** -/
theorem mul_assoc (hM : M.IsDeligneMumford) (F : UnitalCohFT M V) (u v w : V) :
    F.mul (F.mul u v) w = F.mul u (F.mul v w) := by
  have := pathConnectedSpace_zero_four hM
  obtain ⟨p⟩ := this.nonempty
  refine (F.pairing.toDual F.pairing_nondegenerate).injective (LinearMap.ext fun x => ?_)
  show F.pairing (F.mul (F.mul u v) w) x = F.pairing (F.mul u (F.mul v w)) x
  have h := F.omega_relabel (g := 0) (by norm_num) (Equiv.swap (1 : Fin 4) 3) ![u, v, w, x]
  rw [show ![u, v, w, x] ∘ Equiv.swap (1 : Fin 4) 3 = ![u, x, w, v] from
    funext fun i => by fin_cases i <;> rfl] at h
  have h1 := congrArg (ComplexCohomology.valueAt p) h
  rw [valueAt_omega_four hM] at h1
  rw [pairing_mul_left hM, pairing_mul_right_comm hM F u (F.mul v w) x, mul_comm' hM F v w, ← h1]
  have h2 := valueAt_pullback (M.relabel (g := 0) (Equiv.swap (1 : Fin 4) 3)).hom p
    (F.omega 0 4 ![u, v, w, x])
  exact (valueAt_omega_four hM F _ u v w x).symm.trans h2.symm

/-- The product is additive in its first factor. -/
theorem add_mul' (F : UnitalCohFT M V) (u v w : V) :
    F.mul (u + v) w = F.mul u w + F.mul v w := by
  rw [← mulRight_apply, map_add, mulRight_apply, mulRight_apply]

/-- The product with zero. -/
theorem zero_mul' (F : UnitalCohFT M V) (w : V) : F.mul 0 w = 0 := by
  rw [← mulRight_apply, map_zero]

/-- A finite-dimensional commutative complex algebra without nilpotent elements, its product given
as a map, is a power of the complex numbers. -/
theorem exists_linearEquiv_pi (m : V → V → V) (e : V)
    (hcomm : ∀ u v, m u v = m v u) (hassoc : ∀ u v w, m (m u v) w = m u (m v w))
    (hone : ∀ u, m u e = u) (hadd : ∀ u v w, m (u + v) w = m u w + m v w)
    (hsmul : ∀ (c : ℂ) u w, m (c • u) w = c • m u w) (hred : ∀ u, m u u = 0 → u = 0) :
    ∃ φ : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ), ∀ u w, φ (m u w) = φ u * φ w := by
  have hzero : ∀ w, m 0 w = 0 := fun w => by simpa using hadd 0 0 w
  let _ : CommRing V :=
    { ‹AddCommGroup V› with
      mul := m
      one := e
      mul_assoc := hassoc
      mul_comm := hcomm
      one_mul := fun u => (hcomm _ _).trans (hone u)
      mul_one := hone
      right_distrib := hadd
      left_distrib := fun u v w => by
        show m u (v + w) = m u v + m u w
        rw [hcomm, hadd, hcomm v, hcomm w]
      zero_mul := hzero
      mul_zero := fun u => (hcomm _ _).trans (hzero u) }
  let _ : Algebra ℂ V := Algebra.ofModule hsmul fun c u v => by
    show m u (c • v) = c • m u v
    rw [hcomm, hsmul, hcomm v]
  have : IsReduced V := (isReduced_iff_pow_one_lt 2 one_lt_two).2 fun u hu =>
    hred u ((sq u).symm.trans hu)
  have : IsArtinianRing V := .of_finite ℂ V
  have := IsArtinianRing.isSemisimpleRing_of_isReduced V
  obtain ⟨n, ⟨φ⟩⟩ := OpenClosedTFT.exists_algEquiv_pi (k := ℂ) (C := V)
  have hn : Module.finrank ℂ V = n := by
    rw [φ.toLinearEquiv.finrank_eq, Module.finrank_fin_fun]
  subst hn
  exact ⟨φ.toLinearEquiv, fun u w => map_mul φ u w⟩

/-- **A theory with invertible Euler class is semisimple**: multiplication by a nilpotent vector
has trace zero, so that the vector pairs to zero with all multiples of the Euler class. -/
theorem isSemisimple_of_eulerClass (hM : M.IsDeligneMumford) (F : UnitalCohFT M V) {m : ℕ}
    (b : Module.Basis (Fin m) ℂ V) {w : V}
    (hw : F.mul (∑ i, F.mul (b i) (F.pairing.dualBasis F.pairing_nondegenerate b i)) w = F.unit) :
    F.IsSemisimple := by
  refine exists_linearEquiv_pi F.mul F.unit (mul_comm' hM F) (mul_assoc hM F) (mul_unit hM F)
    (add_mul' F) (fun c u v => by rw [← mulRight_apply, map_smul, mulRight_apply]) fun u hu => ?_
  set α := ∑ i, F.mul (b i) (F.pairing.dualBasis F.pairing_nondegenerate b i) with hα
  have h0 : F.mul α u = 0 := (F.pairing.toDual F.pairing_nondegenerate).injective <|
    LinearMap.ext fun x => by
      show F.pairing (F.mul α u) x = F.pairing 0 x
      rw [pairing_mul_left hM, hα, pairing_eulerClass hM, map_zero, LinearMap.zero_apply]
      refine (LinearMap.isNilpotent_trace_of_isNilpotent ⟨2, LinearMap.ext fun v => ?_⟩).eq_zero
      rw [pow_two, Module.End.mul_apply, mulRight_apply, mulRight_apply, mul_assoc hM,
        mul_assoc hM F u, mul_comm' hM F x, mul_assoc hM F u, ← mul_assoc hM F u, hu, zero_mul',
        mul_comm' hM, zero_mul', LinearMap.zero_apply]
  rw [← mul_unit hM F u, ← hw, ← mul_assoc hM, mul_comm' hM F u, h0, zero_mul']

/-- **A theory is semisimple exactly if its Euler class is invertible.** -/
theorem isSemisimple_iff_eulerClass (hM : M.IsDeligneMumford) (F : UnitalCohFT M V) {m : ℕ}
    (b : Module.Basis (Fin m) ℂ V) : F.IsSemisimple ↔
      ∃ w, F.mul (∑ i, F.mul (b i) (F.pairing.dualBasis F.pairing_nondegenerate b i)) w =
        F.unit := by
  refine ⟨fun h => ?_, fun ⟨w, hw⟩ => isSemisimple_of_eulerClass hM F b hw⟩
  have := (intersectionFacts_of_isDeligneMumford hM).pathConnectedSpace_zero_three
  obtain ⟨P, hP, hη, hθ, w, hw⟩ := F.exists_idempotents_of_isSemisimple h
  have hdual : ∀ i, F.pairing.dualBasis F.pairing_nondegenerate P i =
      (F.pairing (P i) (P i))⁻¹ • P i := fun i => by
    refine (F.pairing.toDual F.pairing_nondegenerate).injective (P.ext fun j => ?_)
    show F.pairing (F.pairing.dualBasis F.pairing_nondegenerate P i) (P j) =
      F.pairing ((F.pairing (P i) (P i))⁻¹ • P i) (P j)
    rw [LinearMap.BilinForm.apply_dualBasis_left, map_smul, LinearMap.smul_apply, smul_eq_mul]
    split_ifs with hij
    · rw [hij, inv_mul_cancel₀ (hθ i)]
    · rw [hη i j fun h => hij h.symm, mul_zero]
  have hid : mulRight F (∑ i, P i) = LinearMap.id := P.ext fun j => by
    rw [mulRight_apply, mul_comm' hM, ← mulRight_apply, map_sum]
    simp [mulRight_apply, hP]
  have hunit : ∑ i, P i = F.unit := by
    rw [← mul_unit hM F (∑ i, P i), mul_comm' hM, ← mulRight_apply, hid, LinearMap.id_apply]
  refine ⟨w, ?_⟩
  rw [← hunit, ← hw]
  congr 1
  refine (F.pairing.toDual F.pairing_nondegenerate).injective (LinearMap.ext fun x => ?_)
  show F.pairing (∑ i, F.mul (b i) (F.pairing.dualBasis F.pairing_nondegenerate b i)) x =
    F.pairing (∑ i, F.mul (P i) ((F.pairing (P i) (P i))⁻¹ • P i)) x
  simp only [← hdual]
  rw [pairing_eulerClass hM, pairing_eulerClass hM]

end CohFT

end FurtherTheory

end
