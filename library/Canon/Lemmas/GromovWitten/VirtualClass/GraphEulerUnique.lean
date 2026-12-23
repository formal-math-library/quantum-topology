/-
The Euler class of the maps near a fixed map does not depend on the cover of the torus.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.GraphEuler

/-!
# Covers of the torus

A cover of the torus of some degree `m` acts on the charts at the vertices of a fixed map, so the
parameter of their Euler classes is the `m`th part of that of the torus.  Up to this change of the
parameter the Euler classes do not depend on `m`.

## Main results

* `GromovWitten.FixedMaps.graphEuler_eq`: the Euler class of a numbered graph does not depend on the
  cover of the torus.
-/

open Polynomial StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten

open StableNodalCurve (Moduli)

/-- A polynomial whose leading coefficient is a unit is no divisor of zero. -/
theorem isRegular_of_isUnit_coeff {R : Type*} [CommRing R] {p : R[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) (hu : IsUnit (p.coeff n)) : IsRegular p := by
  obtain ⟨u, hu⟩ := hu
  have h : Monic (C (↑u⁻¹ : R) * p) := monic_of_natDegree_le_of_coeff_eq_one n
    ((natDegree_C_mul_le _ _).trans hp) (by rw [coeff_C_mul, ← hu, Units.inv_mul])
  exact (isRegular_mul_iff.1 h.isRegular).2

/-- Euler classes are no divisors of zero, nor are their pull-backs. -/
theorem CurveBundle.isRegular_evenEuler {g n : ℕ} {ι : Type} [Fintype ι] {w : ι → ℕ}
    (V : CurveBundle g n w) (hw : ∀ i, 0 < w i) (hg : 2 < 2 * g + n) {R : Type*} [CommRing R]
    [Algebra ℂ R] (f : evenRing (Moduli g n) →ₐ[ℂ] R) {c : ℂ} (hc : c ≠ 0) :
    IsRegular (((V.evenEuler hw hg).map f.toRingHom).comp (C (algebraMap ℂ R c) * X)) := by
  have h1 : (V.evenEuler hw hg).natDegree ≤ Fintype.card ι := by
    rw [← natDegree_map_eq_of_injective (f := (evenRing (Moduli g n)).val.toRingHom)
      Subtype.val_injective, V.map_evenEuler hg hw]
    exact V.natDegree_eulerPolynomial_le hw hg
  have h2 : (V.evenEuler hw hg).coeff (Fintype.card ι) = algebraMap ℂ _ (∏ i, (w i : ℂ)) := by
    refine Subtype.ext ((V.coe_coeff_evenEuler hg hw _).trans ?_)
    rw [V.coeff_eulerPolynomial_card hw hg, ← Algebra.algebraMap_eq_smul_one]
    rfl
  refine isRegular_of_isUnit_coeff (n := Fintype.card ι) ?_ ?_
  · refine natDegree_comp_le.trans ((Nat.mul_le_mul (natDegree_map_le.trans h1)
      ((natDegree_C_mul_le _ _).trans natDegree_X_le)).trans_eq (mul_one _))
  · rw [comp_C_mul_X_coeff, coeff_map, h2, ← map_pow]
    refine IsUnit.mul ?_ ((IsUnit.mk0 _ (pow_ne_zero _ hc)).map _)
    exact ((IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun i _ =>
      Nat.cast_ne_zero.2 (hw i).ne')).map (algebraMap ℂ _)).map f.toRingHom

section Power

variable {g n : ℕ} {ι : Type} [Fintype ι] {w w' : ι → ℕ} (hg : 2 < 2 * g + n) {k k' m m' : ℕ}

/-- The Euler classes of two powers of a bundle. -/
theorem CurveBundle.evenEuler_power_comp (V : CurveBundle g n w) (hw : ∀ i, 0 < w i) (hk : 0 < k)
    (hk' : 0 < k') (e : k * m' = k' * m) (h : ∀ i, 0 < k * w i) (h' : ∀ i, 0 < k' * w i) :
    ((V.power k).evenEuler h hg).comp (C (algebraMap ℂ _ m') * X) =
      ((V.power k').evenEuler h' hg).comp (C (algebraMap ℂ _ m) * X) := by
  simp only [V.evenEuler_power hg hw hk, V.evenEuler_power hg hw hk', comp_assoc, mul_comp, C_comp,
    X_comp, ← mul_assoc, ← map_mul, ← Nat.cast_mul, e]

/-- The Euler classes of two trivial bundles. -/
theorem CurveBundle.evenEuler_trivial_comp (hw : ∀ i, 0 < w i) (hw' : ∀ i, 0 < w' i)
    (e : ∀ i, w i * m' = w' i * m) :
    ((trivial g n w).evenEuler hw hg).comp (C (algebraMap ℂ _ m') * X) =
      ((trivial g n w').evenEuler hw' hg).comp (C (algebraMap ℂ _ m) * X) := by
  simp only [evenEuler_trivial, prod_comp, mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul,
    ← Nat.cast_mul, e]

/-- The Euler classes of the polar bundle for two covers of the torus. -/
theorem evenEuler_polarBundle_comp {μ k k' : Fin n → ℕ} (e : ∀ i, k i * m' = k' i * m) (hw) (hw') :
    ((polarBundle g μ k).evenEuler hw hg).comp (C (algebraMap ℂ _ m') * X) =
      ((polarBundle g μ k').evenEuler hw' hg).comp (C (algebraMap ℂ _ m) * X) := by
  refine ((congrArg (comp · _) (CurveBundle.evenEuler_pi hg _ hw)).trans (prod_comp ..)).trans
    (Eq.trans (Finset.prod_congr rfl fun i _ => ?_)
      ((congrArg (comp · _) (CurveBundle.evenEuler_pi hg _ hw')).trans (prod_comp ..)).symm)
  have h1 := hw ⟨i, .inl ()⟩
  have h1' := hw' ⟨i, .inl ()⟩
  refine ((congrArg (comp · _) (CurveBundle.evenEuler_sum _ _ hg (fun j => hw ⟨i, .inl j⟩)
    (fun j => hw ⟨i, .inr j⟩) _)).trans (mul_comp ..)).trans (Eq.trans ?_
      ((congrArg (comp · _) (CurveBundle.evenEuler_sum _ _ hg (fun j => hw' ⟨i, .inl j⟩)
        (fun j => hw' ⟨i, .inr j⟩) _)).trans (mul_comp ..)).symm)
  refine congrArg₂ (· * ·) ?_ ?_
  · exact CurveBundle.evenEuler_power_comp hg _ (fun _ => one_pos) (by simpa using h1)
      (by simpa using h1') (e i) _ _
  · exact CurveBundle.evenEuler_trivial_comp hg _ _ fun j => (mul_right_comm ..).trans
      ((congrArg (· * _) (e i)).trans (mul_right_comm ..))

namespace VertexChart

variable {r : ℕ} (hm : 0 < m) (hm' : 0 < m')

/-- The Euler classes of the chart at a stable vertex, for two covers of the torus. -/
theorem evenEuler_stableVertex_comp {N N' : ℕ} {μ k k' : Fin n → ℕ}
    {z z' : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ} (hz : IsMarkCoordinates (N + 1) z)
    (hz' : IsMarkCoordinates (N' + 1) z') (hN : ∀ i, μ i ≤ N) (hN' : ∀ i, μ i ≤ N')
    (hμ : ∀ i, 0 < μ i) (hk : ∀ i, k i * μ i = m) (hk' : ∀ i, k' i * μ i = m')
    (hr : r + 2 = 2 * g + n + ∑ i, μ i) (e : ∀ i, k i * m' = k' i * m) :
    ((stableVertex hg hz hN hμ hm hk hr).bundle.evenEuler
        (stableVertex hg hz hN hμ hm hk hr).weight_pos hg).comp (C (algebraMap ℂ _ m') * .X) =
      ((stableVertex hg hz' hN' hμ hm' hk' hr).bundle.evenEuler
        (stableVertex hg hz' hN' hμ hm' hk' hr).weight_pos hg).comp
          (C (algebraMap ℂ _ m) * .X) := by
  have hw := (stableVertex hg hz hN hμ hm hk hr).weight_pos
  have hw' := (stableVertex hg hz' hN' hμ hm' hk' hr).weight_pos
  refine ((congrArg (comp · _) ((polarBundle g μ k).evenEuler_sum (.trivial g n fun _ : Unit => m)
    hg (fun j => hw (.inl j)) (fun j => hw (.inr j)) hw)).trans (mul_comp ..)).trans (Eq.trans ?_
      ((congrArg (comp · _) ((polarBundle g μ k').evenEuler_sum (.trivial g n fun _ : Unit => m')
        hg (fun j => hw' (.inl j)) (fun j => hw' (.inr j)) hw')).trans (mul_comp ..)).symm)
  exact congrArg₂ (· * ·) (evenEuler_polarBundle_comp hg e _ _)
    (CurveBundle.evenEuler_trivial_comp hg _ _ fun _ => mul_comm m m')

omit hm' in
/-- The Euler class of the chart at the end of a cover. -/
theorem evenEuler_ofCover {d : ℕ} (h : g = 0) (hn : n = 3) (hk : k * d = m) (hr : r = d - 1)
    (hw) : (ofCover h hn hm hk hr).bundle.evenEuler (ofCover h hn hm hk hr).weight_pos hg =
      (CurveBundle.trivial g n fun j : Fin (d - 1) => k * (d - j)).evenEuler hw hg :=
  rfl

omit hm' in
/-- The Euler class of the chart at a node between two covers. -/
theorem evenEuler_ofNode {p q l : ℕ} (h : g = 0) (hn : n = 3) (hk : k * p = m) (hl : l * q = m)
    (hr : r = p + q) (hw) :
    (ofNode h hn hm hk hl hr).bundle.evenEuler (ofNode h hn hm hk hl hr).weight_pos hg =
      (CurveBundle.trivial g n (nodeWeight m p q k l)).evenEuler hw hg :=
  rfl

/-- The Euler classes of the chart at the end of a cover, for two covers of the torus. -/
theorem evenEuler_ofCover_comp {d : ℕ} (h : g = 0) (hn : n = 3) (hk : k * d = m)
    (hk' : k' * d = m') (hr : r = d - 1) (e : k * m' = k' * m) :
    ((ofCover h hn hm hk hr).bundle.evenEuler (ofCover h hn hm hk hr).weight_pos hg).comp
        (C (algebraMap ℂ _ m') * .X) =
      ((ofCover h hn hm' hk' hr).bundle.evenEuler (ofCover h hn hm' hk' hr).weight_pos hg).comp
        (C (algebraMap ℂ _ m) * .X) := by
  rw [evenEuler_ofCover hg hm h hn hk hr (ofCover h hn hm hk hr).weight_pos,
    evenEuler_ofCover hg hm' h hn hk' hr (ofCover h hn hm' hk' hr).weight_pos]
  exact CurveBundle.evenEuler_trivial_comp hg _ _ fun j => (mul_right_comm ..).trans
    ((congrArg (· * _) e).trans (mul_right_comm ..))

/-- The Euler classes of the chart at a node between two covers, for two covers of the torus. -/
theorem evenEuler_ofNode_comp {p q l l' : ℕ} (h : g = 0) (hn : n = 3) (hk : k * p = m)
    (hk' : k' * p = m') (hl : l * q = m) (hl' : l' * q = m') (hr : r = p + q) (e : k * m' = k' * m)
    (f : l * m' = l' * m) :
    ((ofNode h hn hm hk hl hr).bundle.evenEuler (ofNode h hn hm hk hl hr).weight_pos hg).comp
        (C (algebraMap ℂ _ m') * .X) =
      ((ofNode h hn hm' hk' hl' hr).bundle.evenEuler (ofNode h hn hm' hk' hl' hr).weight_pos
        hg).comp (C (algebraMap ℂ _ m) * .X) := by
  rw [evenEuler_ofNode hg hm h hn hk hl hr (ofNode h hn hm hk hl hr).weight_pos,
    evenEuler_ofNode hg hm' h hn hk' hl' hr (ofNode h hn hm' hk' hl' hr).weight_pos]
  refine CurveBundle.evenEuler_trivial_comp hg _ _ ?_
  rintro (j | j | j | j)
  · exact (mul_right_comm ..).trans ((congrArg (· * _) e).trans (mul_right_comm ..))
  · exact (mul_right_comm ..).trans ((congrArg (· * _) f).trans (mul_right_comm ..))
  · exact (add_mul ..).trans ((congrArg₂ (· + ·) e f).trans (add_mul ..).symm)
  · exact mul_comm m m'

end VertexChart

end Power

namespace VertexChart

variable {N m m' : ℕ} {g n r : Fin N → ℕ} (X : ∀ i, VertexChart (g i) (n i) m (r i))
  (X' : ∀ i, VertexChart (g i) (n i) m' (r i)) (hg : ∀ i, 2 < 2 * g i + n i) (hm : 0 < m)
  (hm' : 0 < m')

/-- **The cover of the torus does not matter.** -/
theorem familyEuler_comp_eq (h : ∀ i,
    ((X i).bundle.evenEuler (X i).weight_pos (hg i)).comp (C (algebraMap ℂ _ m') * .X) =
      ((X' i).bundle.evenEuler (X' i).weight_pos (hg i)).comp (C (algebraMap ℂ _ m) * .X)) :
    (familyEuler X hg hm).comp (C (algebraMap ℂ _ m') * .X) =
      (familyEuler X' hg hm').comp (C (algebraMap ℂ _ m) * .X) := by
  let R := evenRing (∀ i, Moduli (g i) (n i))
  let f (i) : evenRing (Moduli (g i) (n i)) →ₐ[ℂ] R :=
    evenPullback ⟨fun x => x i, continuous_apply i⟩
  let F (c : ℕ) : R[X] →+* R[X] := compRingHom (C (algebraMap ℂ R c) * .X)
  have hF (c : ℕ) (i) (p : (evenRing (Moduli (g i) (n i)))[X]) :
      F c (p.map (f i).toRingHom) = (p.comp (C (algebraMap ℂ _ c) * .X)).map (f i).toRingHom := by
    rw [Polynomial.map_comp, Polynomial.map_mul, map_C, map_X]
    exact congrArg (fun a => (p.map _).comp (C a * .X)) ((f i).commutes _).symm
  have h1 := congrArg (F m') (familyEuler_mul X hg hm)
  have h2 := congrArg (F m) (familyEuler_mul X' hg hm')
  rw [map_mul, map_mul, map_prod, map_prod, map_prod] at h1 h2
  have hb (i) := (hF m' i _).trans ((congrArg (map _) (h i)).trans (hF m i _).symm)
  have hH (i) := (hF m' i _).trans ((congrArg (map _) ((hodgeBundle (g i) (n i)).dual
    |>.evenEuler_power_comp (hg i) (fun _ => one_pos) hm hm' (mul_comm m m')
      (fun _ => Nat.mul_pos hm one_pos) fun _ => Nat.mul_pos hm' one_pos)).trans (hF m i _).symm)
  have hp (l : Fin (∑ i, r i)) : F m' (C (algebraMap ℂ _ (m * (l + 1))) * .X) =
      F m (C (algebraMap ℂ _ (m' * (l + 1))) * .X) := by
    simp only [F, coe_compRingHom_apply, C_comp, X_comp, map_mul]
    ring
  have hr : IsRegular (∏ i, F m' (((X i).bundle.evenEuler (X i).weight_pos (hg i)).map
      (f i).toRingHom)) :=
    Finset.prod_induction _ IsRegular (fun _ _ => .mul) isRegular_one fun i _ =>
      CurveBundle.isRegular_evenEuler _ _ _ _ (Nat.cast_ne_zero.2 hm'.ne')
  refine hr.right (h1.trans (Eq.trans ?_ (h2.symm.trans ?_)))
  · exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => hH i)
      (Finset.prod_congr rfl fun l _ => hp l)
  · exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => (hb i).symm)

end VertexChart

namespace FixedMaps

open GromovWitten.TorusKnotBrane

variable {g d a b e m m' : ℕ} {Γ : FixedGraph g d 0 a b e} (hd : 0 < d) (hm : 0 < m) (hm' : 0 < m')
  (hΓ : ∀ k, (Γ.degree k : ℕ) ∣ m) (hΓ' : ∀ k, (Γ.degree k : ℕ) ∣ m')

/-- The Euler classes of the charts at a vertex, for two covers of the torus. -/
theorem evenEuler_vertexChart_comp {v : Fin a ⊕ Fin b}
    {z z' : ∀ C : StableNodalCurve (Γ.genus v) (numPoints Γ ![] v), Fin _ → C.carrier → ℂ}
    (hz : IsMarkCoordinates (m + 1) z) (hz' : IsMarkCoordinates (m' + 1) z')
    (hg : 2 < 2 * (Γ.genus v : ℕ) + numPoints Γ ![] v) :
    ((vertexChart hd hm hΓ hz).bundle.evenEuler (vertexChart hd hm hΓ hz).weight_pos hg).comp
        (C (algebraMap ℂ _ m') * .X) =
      ((vertexChart hd hm' hΓ' hz').bundle.evenEuler (vertexChart hd hm' hΓ' hz').weight_pos
        hg).comp (C (algebraMap ℂ _ m) * .X) := by
  have key (i : ℕ) : m / placeDegree Γ v i * m' = m' / placeDegree Γ v i * m := by
    rw [Nat.div_mul_right_comm (placeDegree_dvd hΓ i), Nat.div_mul_right_comm
      (placeDegree_dvd hΓ' i), mul_comm]
  by_cases h : IsPoint Γ ![] v
  · by_cases h1 : (slots Γ ![] v).length = 1
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := vertexChart_of_length_eq_one hd hm hΓ hz h h1
      obtain ⟨h₁', h₂', h₃', h₄'⟩ := vertexChart_of_length_eq_one hd hm' hΓ' hz' h h1
      rw [h₄, h₄']
      exact VertexChart.evenEuler_ofCover_comp hg hm hm' _ _ _ _ _ (key 0)
    · have h2 : (slots Γ ![] v).length = 2 := by
        have := length_slots_pos (Γ := Γ) (v := v) hd
        rw [IsPoint] at h
        omega
      obtain ⟨h₁, h₂, h₃, h₄⟩ := vertexChart_of_length_eq_two hd hm hΓ hz h h2
      obtain ⟨h₁', h₂', h₃', h₄'⟩ := vertexChart_of_length_eq_two hd hm' hΓ' hz' h h2
      rw [h₄, h₄']
      exact VertexChart.evenEuler_ofNode_comp hg hm hm' _ _ _ _ _ _ _ (key 0) (key 1)
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := vertexChart_of_not_isPoint hd hm hΓ hz h
    obtain ⟨h₁', h₂', h₃', h₄'⟩ := vertexChart_of_not_isPoint hd hm' hΓ' hz' h
    rw [h₄, h₄']
    exact VertexChart.evenEuler_stableVertex_comp hg hm hm' _ _ _ _ _ _ _ _ fun i => key i

/-- A change of the parameter after the change to another cover of the torus. -/
theorem comp_eq_comp {A B : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) {p q : A[X]} {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (h : p.comp (C (algebraMap ℂ A m') * X) = q.comp (C (algebraMap ℂ A m) * X)) (c : ℂ) :
    (p.map f.toRingHom).comp (C (algebraMap ℂ B (c / m)) * X) =
      (q.map f.toRingHom).comp (C (algebraMap ℂ B (c / m')) * X) := by
  have h1 := congrArg (fun p => (p.map f.toRingHom).comp (C (algebraMap ℂ B (c / m / m')) * X)) h
  have hf (k : ℕ) : f.toRingHom (algebraMap ℂ A k) = algebraMap ℂ B k := f.commutes _
  simp only [Polynomial.map_comp, Polynomial.map_mul, map_C, map_X, hf, comp_assoc, mul_comp,
    C_comp, X_comp, ← mul_assoc, ← map_mul] at h1
  rwa [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hm'.ne'), div_right_comm,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hm.ne')] at h1

/-- **The cover of the torus does not matter** for the Euler class of the maps near the fixed maps
with a numbered graph, nor do the coordinates at the marked points: the class is the same for every
common multiple `m` of the degrees of the covers. -/
theorem graphEuler_eq {z : ∀ v, ∀ C : StableNodalCurve (Γ.genus v) (numPoints Γ ![] v),
    Fin _ → C.carrier → ℂ} (hz : ∀ v, IsMarkCoordinates (m + 1) (z v)) :
    graphEuler hd Γ = VertexChart.sidesEuler (fun v => vertexChart hd hm hΓ (hz v))
      (two_lt_numPoints Γ ![]) hm := by
  have hm' : 0 < ∏ k, (Γ.degree k : ℕ) := Finset.prod_pos fun k _ => Γ.degree_pos k
  have hg := two_lt_numPoints Γ ![]
  refine congrArg₂ (· * ·) (comp_eq_comp _ hm' hm ?_ _) (comp_eq_comp _ hm' hm ?_ _) <;>
    exact VertexChart.familyEuler_comp_eq _ _ _ _ _ fun i =>
      evenEuler_vertexChart_comp hd _ _ _ hΓ _ (hz _) (hg _)

end FixedMaps

end GromovWitten
