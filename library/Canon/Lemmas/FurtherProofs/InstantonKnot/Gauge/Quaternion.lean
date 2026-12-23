/-
Bundles of quaternion algebras: turns and potentials.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Basic
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Bundles of quaternion algebras

The turns of a bundle of quaternion algebras preserve real parts, conjugates and inverses.  Its
connection has imaginary quaternions as potentials, because all derivations of the quaternions are
inner.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.potential`: the potential as a quaternion.

## Main results

* `FurtherProofs.InstantonKnot.eq_lie_innerPart`: derivations of the quaternions are inner.
* `FurtherProofs.InstantonKnot.QuaternionBundle.form_apply`: the potential acts by commutators.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The imaginary quaternion whose commutators are a given derivation of the quaternions. -/
def innerPart (D : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) : ℍ[ℝ] :=
  ⟨0, (D ⟨0, 0, 1, 0⟩).imK / 2, (D ⟨0, 0, 0, 1⟩).imI / 2, (D ⟨0, 1, 0, 0⟩).imJ / 2⟩

/-- **Derivations of the quaternions are inner.** -/
theorem eq_lie_innerPart {D : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]} (hD : ∀ p q, D (p * q) = D p * q + p * D q)
    (p : ℍ[ℝ]) : D p = ⁅innerPart D, p⁆ := by
  obtain ⟨i, hi, i0, i1, i2, i3⟩ : ∃ i : ℍ[ℝ], i = ⟨0, 1, 0, 0⟩ ∧ i.re = 0 ∧ i.imI = 1 ∧
    i.imJ = 0 ∧ i.imK = 0 := ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨j, hj, j0, j1, j2, j3⟩ : ∃ i : ℍ[ℝ], i = ⟨0, 0, 1, 0⟩ ∧ i.re = 0 ∧ i.imI = 0 ∧
    i.imJ = 1 ∧ i.imK = 0 := ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨k, hk, k0, k1, k2, k3⟩ : ∃ i : ℍ[ℝ], i = ⟨0, 0, 0, 1⟩ ∧ i.re = 0 ∧ i.imI = 0 ∧
    i.imJ = 0 ∧ i.imK = 1 := ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  have h1 : D 1 = 0 := by simpa using hD 1 1
  have hii := hD i i
  have hjj := hD j j
  have hij := hD i j
  have hji := hD j i
  have e1 : i * i = -1 := by ext <;> simp [i0, i1, i2, i3]
  have e2 : j * j = -1 := by ext <;> simp [j0, j1, j2, j3]
  have e4 : i * j = k := by ext <;> simp [i0, i1, i2, i3, j0, j1, j2, j3, k0, k1, k2, k3]
  have e5 : j * i = -k := by ext <;> simp [i0, i1, i2, i3, j0, j1, j2, j3, k0, k1, k2, k3]
  rw [e1, map_neg, h1, neg_zero] at hii
  rw [e2, map_neg, h1, neg_zero] at hjj
  rw [e4] at hij
  rw [e5, map_neg] at hji
  have hDp : D p = p.imI • D i + p.imJ • D j + p.imK • D k := by
    have hp : p = p.re • (1 : ℍ[ℝ]) + p.imI • i + p.imJ • j + p.imK • k := by
      ext <;> simp [i0, i1, i2, i3, j0, j1, j2, j3, k0, k1, k2, k3]
    conv_lhs => rw [hp]
    simp [h1]
  have c {u v : ℍ[ℝ]} (h : u = v) : u.re = v.re ∧ u.imI = v.imI ∧ u.imJ = v.imJ ∧ u.imK = v.imK :=
    h ▸ ⟨rfl, rfl, rfl, rfl⟩
  have h2 := c hii
  have h3 := c hjj
  have h4 := c hij
  have h5 := c hji
  have a0 : (innerPart D).re = 0 := rfl
  have a1 : (innerPart D).imI = (D j).imK / 2 := by rw [hj]; rfl
  have a2 : (innerPart D).imJ = (D k).imI / 2 := by rw [hk]; rfl
  have a3 : (innerPart D).imK = (D i).imJ / 2 := by rw [hi]; rfl
  simp [i0, i1, i2, i3, j0, j1, j2, j3] at h2 h3 h4 h5
  obtain ⟨h20, h21⟩ := h2
  obtain ⟨h30, h31⟩ := h3
  obtain ⟨h40, h41, h42, h43⟩ := h4
  obtain ⟨h50, h51, h52, h53⟩ := h5
  have r1 : (D i).re = 0 := by linarith
  have r2 : (D j).re = 0 := by linarith
  have r3 : (D k).re = 0 := by linarith
  have s1 : (D i).imI = 0 := by linarith
  have s2 : (D j).imJ = 0 := by linarith
  have s3 : (D k).imK = 0 := by linarith
  have t1 : (D j).imI = -(D i).imJ := by linarith
  have t2 : (D k).imI = -(D i).imK := by linarith
  have t3 : (D k).imJ = -(D j).imK := by linarith
  rw [hDp, Ring.lie_def]
  ext <;> simp [a0, a1, a2, a3, r1, r2, r3, s1, s2, s3, t1, t2, t3] <;> ring

/-- An imaginary quaternion from its commutators. -/
private theorem exists_eq_sum_lie_mul :
    ∃ c : Fin 3 → ℍ[ℝ], ∀ a : ℍ[ℝ], a.re = 0 → a = -(1 / 4 : ℝ) • ∑ l, ⁅a, c l⁆ * c l := by
  obtain ⟨i, i0, i1, i2, i3⟩ : ∃ i : ℍ[ℝ], i.re = 0 ∧ i.imI = 1 ∧ i.imJ = 0 ∧ i.imK = 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨j, j0, j1, j2, j3⟩ : ∃ i : ℍ[ℝ], i.re = 0 ∧ i.imI = 0 ∧ i.imJ = 1 ∧ i.imK = 0 :=
    ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨k, k0, k1, k2, k3⟩ : ∃ i : ℍ[ℝ], i.re = 0 ∧ i.imI = 0 ∧ i.imJ = 0 ∧ i.imK = 1 :=
    ⟨⟨0, 0, 0, 1⟩, rfl, rfl, rfl, rfl⟩
  refine ⟨![i, j, k], fun a ha => ?_⟩
  simp only [Fin.sum_univ_three, Matrix.cons_val, Ring.lie_def]
  ext <;> simp [ha, i0, i1, i2, i3, j0, j1, j2, j3, k0, k1, k2, k3] <;> ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

namespace QuaternionBundle

variable (F : QuaternionBundle T) (k : T.Index)

/-- The turns preserve one. -/
@[simp]
theorem turn_one (x : M) : F.turn k x 1 = 1 := by
  have h1 := F.turn_mul k x 1 1
  rw [mul_one] at h1
  have h2 : F.turn k x 1 ≠ 0 := by simp
  exact (mul_eq_left₀ h2).1 h1.symm

/-- The turns preserve real parts. -/
@[simp]
theorem re_turn (x : M) (p : ℍ[ℝ]) : (F.turn k x p).re = p.re := by
  have h1 : ⟪F.turn k x p, F.turn k x 1⟫ = ⟪p, 1⟫ := (F.turn k x).inner_map_map p 1
  rw [turn_one, Quaternion.inner_def, Quaternion.inner_def] at h1
  simpa using h1

/-- The turns preserve conjugates. -/
theorem turn_star (x : M) (p : ℍ[ℝ]) : F.turn k x (star p) = star (F.turn k x p) := by
  have h1 (q : ℍ[ℝ]) : star q = (2 * q.re) • (1 : ℍ[ℝ]) - q := by
    ext <;> simp
    ring
  rw [h1 p, h1 (F.turn k x p), map_sub, map_smul, turn_one, re_turn]

/-- The turns preserve inverses. -/
theorem turn_inv (x : M) (p : ℍ[ℝ]) : F.turn k x p⁻¹ = (F.turn k x p)⁻¹ := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← F.turn_mul, inv_mul_cancel₀ hp, turn_one]

/-- The potential of the connection in a gauge, along the `i`-th vector of the frame. -/
def potential (i : Fin n) (x : M) : ℍ[ℝ] := innerPart (F.form k i x)

@[simp]
theorem re_potential (i : Fin n) (x : M) : (F.potential k i x).re = 0 := rfl

/-- **The potential acts by commutators.** -/
theorem form_apply (i : Fin n) (x : M) (p : ℍ[ℝ]) : F.form k i x p = ⁅F.potential k i x, p⁆ :=
  eq_lie_innerPart (F.form_mul k i x) p

/-- The potential along the frame of the gauge is smooth. -/
theorem contMDiffOn_potential (i : Fin n) : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞
    (fun x => ∑ j, T.turn k x i j • F.potential k j x) (T.source k) := by
  obtain ⟨c, h1⟩ := exists_eq_sum_lie_mul
  have h2 (x : M) : ∑ j, T.turn k x i j • F.potential k j x =
      -(1 / 4 : ℝ) • ∑ l, (∑ j, T.turn k x i j • F.form k j x (c l)) * c l := by
    simp only [form_apply, Finset.sum_mul, smul_mul_assoc]
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.smul_sum, smul_comm, ← h1 _ (F.re_potential k j x)]
  refine ContMDiffOn.congr ?_ fun x _ => h2 x
  exact (contDiff_const_smul (-(1 / 4 : ℝ))).contMDiff.comp_contMDiffOn
    (contMDiffOn_finsetSum fun l _ => ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip
      (c l)).contDiff.contMDiff.comp_contMDiffOn (F.contMDiffOn_form k i (c l)))

end QuaternionBundle

end FurtherProofs.InstantonKnot
