/-
Links that an orientation-preserving homeomorphism carries onto given arcs.
-/
import Canon.Lemmas.Knot.LinkAmbient
import Canon.Lemmas.Knot.PillowLink.Exists
import Canon.Lemmas.Knot.PillowLink.Torus
import Canon.Lemmas.Topology.ConeExtension
import Canon.Lemmas.Manifold.SphereIsometry

/-!
# Links in the position of Schubert's normal form

An oriented link is in position `(A, β)` if an orientation-preserving homeomorphism of the sphere
carries it onto the set `A` so that it runs forward through the two arcs `β 0` and `β 1`.
Equivalent oriented links are in the same positions.  For coprime `p` and `q` with `q` odd there is
a link in the position of Schubert's normal form; for `q = 1` the torus link `T(2, p)` is one.

## Main definitions and results

* `Knot.PillowLink.InPosition`, `Knot.PillowLink.InPosition.of_equivalent`
* `Knot.PillowLink.exists_inPosition`, `Knot.PillowLink.inPosition_torusLink`
-/

open Real Set Metric Function
open scoped Manifold

noncomputable section

namespace Knot.PillowLink

/-- The oriented link `K` is carried onto the set `A` by an orientation-preserving homeomorphism of
the sphere, so that it runs forward through the arcs `β 0` and `β 1`. -/
def InPosition {n : ℕ} (A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (β : ℝ → ℝ → EuclideanSpace ℝ (Fin 4))
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    PreservesSphereOrientation g ∧ g '' K.carrier = A ∧
      ∀ b ∈ ({0, 1} : Set ℝ), ∃ (i : Fin n) (θ : ℝ ≃o ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
        (g (K i (θ t))).1 = β b t

variable {n n' : ℕ} {A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {β : ℝ → ℝ → EuclideanSpace ℝ (Fin 4)}
  {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'}

/-- Equivalent oriented links are in the same positions. -/
theorem InPosition.of_equivalent (h : OrientedLinkEquivalent K K') (hK : InPosition A β K') :
    InPosition A β K := by
  obtain ⟨f, σ, φ, hf, -, hfK⟩ := h
  obtain ⟨g, hg, hgA, hgβ⟩ := hK
  refine ⟨f.trans g, Sphere.IsOrientationPreserving.comp isOpen_univ hg hf, ?_, fun b hb => ?_⟩
  · rw [← hgA]
    ext x
    simp only [mem_image, Link.carrier, mem_iUnion, mem_range]
    constructor
    · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
      exact ⟨_, ⟨σ i, φ i t, rfl⟩, by rw [← hfK]; rfl⟩
    · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
      refine ⟨_, ⟨σ.symm i, (φ (σ.symm i)).symm t, rfl⟩, ?_⟩
      show g (f _) = _
      rw [hfK, σ.apply_symm_apply, OrderIso.apply_symm_apply]
  · obtain ⟨i, θ, h⟩ := hgβ b hb
    refine ⟨σ.symm i, θ.trans (φ (σ.symm i)).symm, fun t ht => ?_⟩
    rw [← h t ht]
    show (g (f _)).1 = _
    rw [hfK, σ.apply_symm_apply]
    simp

/-- Isotopic links are equivalent. -/
theorem orientedLinkEquivalent_of_isotopicB
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : K.IsotopicB K') :
    OrientedLinkEquivalent K K' := by
  obtain ⟨g, σ, θ, ⟨F⟩, hθ, hγ⟩ := h.orientedLinkAmbientIsotopic_sphere
  exact ⟨g, σ, θ, Sphere.isOrientationPreserving_of_isotopy isOpen_univ
    (h := fun p => F (p.2, p.1)) (F.continuous.comp continuous_swap)
    (fun t => (F.prop t).injective) F.apply_zero fun p => (F.apply_one _).symm, hθ, hγ⟩

/-! ### Torus links -/

/-- The rotation of four-space that puts the core of the torus in the place of the axis of the
closed braids. -/
def axisTurn : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun v := !₂[v 2, v 0, v 3, -v 1]
  invFun v := !₂[v 1, -v 3, v 0, v 2]
  map_add' v w := by ext i; fin_cases i <;> simp; ring
  map_smul' r v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' v := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]
    ring_nf

/-- The rotation has determinant one. -/
theorem det_axisTurn : LinearMap.det (axisTurn.toLinearEquiv :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  have : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (axisTurn.toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      !![0, 0, 1, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, -1, 0, 0] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [axisTurn]
  rw [this]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- The link over the arcs of slope `(q, p)` has `gcd(2, p)` components, each of which closes after
`2 / gcd(2, p)` periods. -/
theorem exists_periods (p : ℕ) : ∃ m : ℕ, 0 < m ∧ m * Int.gcd 2 p = 2 ∧ (2 : ℤ) ∣ m * p ∧
    (∀ (i j : Fin (Int.gcd 2 p)) (k : ℤ), (2 : ℤ) ∣ (j : ℕ) - (i : ℕ) - k * p →
      i = j ∧ (m : ℤ) ∣ k) ∧
    ∀ b : ℤ, ∃ (i : Fin (Int.gcd 2 p)) (k : ℤ), (2 : ℤ) ∣ b - ((i : ℕ) - k * p) := by
  rcases Nat.even_or_odd' p with ⟨r, hr | hr⟩
  · have hg : Int.gcd 2 p = 2 := Nat.gcd_eq_left ⟨r, hr⟩
    have hk : ∀ k : ℤ, k * p = 2 * (k * r) := fun k => by rw [hr]; push_cast; ring
    refine ⟨1, one_pos, by rw [hg], ⟨r, by rw [hr]; push_cast; ring⟩, fun i j k h => ⟨?_, by simp⟩,
      fun b => ?_⟩
    · have hi := i.isLt
      have hj := j.isLt
      rw [hk] at h
      exact Fin.ext (by omega)
    · refine ⟨⟨(b % 2).toNat, by omega⟩, 0, b / 2, ?_⟩
      simp only [zero_mul, sub_zero]
      omega
  · have hg : Int.gcd 2 p = 1 := Nat.coprime_two_left.2 ⟨r, hr⟩
    have hk : ∀ k : ℤ, k * p = 2 * (k * r) + k := fun k => by rw [hr]; push_cast; ring
    refine ⟨2, two_pos, by rw [hg], ⟨p, by push_cast; ring⟩, fun i j k h => ?_, fun b => ?_⟩
    · have hi := i.isLt
      have hj := j.isLt
      rw [hk] at h
      exact ⟨Fin.ext (by omega), by push_cast; omega⟩
    · refine ⟨⟨0, by omega⟩, -b, ?_⟩
      rw [hk]
      exact ⟨b - (b * r + b), by push_cast; ring⟩

/-- The four arcs of Schubert's normal form. -/
def arcs (p : ℕ) (q : ℤ) : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {z | ∃ t ∈ Icc (0 : ℝ) 1, ∃ b ∈ ({0, 1} : Set ℝ),
    z.1 = pillowPoint 1 t b ∨ z.1 = pillowPoint (-1) (q * t) (p * t + b)}

/-- For coprime `p` and `q` with `q` odd there is a link with `gcd(2, p)` components in the position
of Schubert's normal form. -/
theorem exists_inPosition {p : ℕ} {q : ℤ} (hc : IsCoprime (p : ℤ) q) (hq : Odd q) :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Int.gcd 2 p),
      InPosition (arcs p q) (fun b t => pillowPoint 1 t b) K := by
  obtain ⟨m, hm, -, hpm, hcm, hcs⟩ := exists_periods p
  obtain ⟨K, hK⟩ := exists_link hc hq hm (fun i => (i : ℕ)) hpm hcm
  obtain ⟨g, hg, hgA, hgβ, -⟩ := exists_homeomorph_arcs hc hq hm hcs hK
  exact ⟨K, g, hg, hgA, hgβ⟩

/-- The torus link `T(2, p)` is in the position of Schubert's normal form for the slope `(1, p)`. -/
theorem inPosition_torusLink (p : ℕ) :
    InPosition (arcs p 1) (fun b t => pillowPoint 1 t b) (torusLink 2 p) := by
  obtain ⟨m, hm, hmg, hpm, hcm, hcs⟩ := exists_periods p
  obtain ⟨K, hK⟩ := exists_link isCoprime_one_right odd_one hm (fun i => (i : ℕ)) hpm hcm
  obtain ⟨L, hL, hi⟩ := exists_isotopicB_braid hm hpm hcm hK
  obtain ⟨g, hg, hgA, hgβ, -⟩ := exists_homeomorph_arcs isCoprime_one_right odd_one hm hcs hK
  have hKL := InPosition.of_equivalent (orientedLinkEquivalent_of_isotopicB hi.symm)
    (⟨g, hg, hgA, hgβ⟩ : InPosition (arcs p 1) (fun b t => pillowPoint 1 t b) K)
  refine InPosition.of_equivalent ?_ hKL
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hg0 : (Int.gcd 2 p : ℤ) ≠ 0 := by
    rintro h
    rw [Nat.cast_eq_zero.1 h] at hmg
    simp at hmg
  have hmg' : (m : ℝ) * ((Int.gcd 2 p : ℤ) : ℝ) = 2 := by exact_mod_cast hmg
  have hg0' : ((Int.gcd 2 p : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 hg0
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  refine ⟨(Manifold.sphereDiffeomorph (n := 3) axisTurn).toHomeomorph, Equiv.refl _, fun i =>
    OrderIso.addRight (-(2 * π * (i : ℕ) * p / ((4 + p ^ 2) * m))),
    Sphere.isOrientationPreserving_of_det_eq_one axisTurn det_axisTurn fun _ => rfl,
    fun i t => ?_, fun i t => Subtype.ext ?_⟩
  · simp only [OrderIso.addRight_apply]
    ring
  · have h2 : ((2 / (Int.gcd 2 p : ℤ) : ℤ) : ℝ) = m := by
      rw [Int.cast_div (Int.gcd_dvd_left 2 p) hg0', Int.cast_ofNat, ← hmg']
      field_simp
    have hp : (((p : ℤ) / (Int.gcd 2 p : ℤ) : ℤ) : ℝ) = m * p / 2 := by
      rw [Int.cast_div (Int.gcd_dvd_right 2 p) hg0', Int.cast_natCast, ← hmg']
      field_simp
    have hp4 : (4 + p ^ 2 : ℝ) ≠ 0 := by positivity
    rw [OrderIso.addRight_apply]
    set s := t + -(2 * π * (i : ℕ) * p / ((4 + p ^ 2) * m)) with hs
    have hψ : ((2 / (Int.gcd 2 p : ℤ) : ℤ) : ℝ) * t - 2 * π * (i : ℕ) * (p : ℤ) /
        (((2 : ℤ) : ℝ) ^ 2 + ((p : ℤ) : ℝ) ^ 2) = m * s := by
      rw [h2, hs]
      push_cast
      field_simp
      ring
    have hθ : (((p : ℤ) / (Int.gcd 2 p : ℤ) : ℤ) : ℝ) * t + 2 * π * (i : ℕ) * (2 : ℤ) /
        (((2 : ℤ) : ℝ) ^ 2 + ((p : ℤ) : ℝ) ^ 2) =
        -(π * (((i : ℕ) : ℤ) - p * (m * s / (2 * π)))) + (i : ℕ) * (2 * π) := by
      rw [hp, hs]
      push_cast
      field_simp
      ring
    show axisTurn (torusCurve 2 p i t) = (L i s).1
    rw [hL, torusCurve, hψ, hθ]
    ext j
    fin_cases j <;> simp [axisTurn, torusPoint, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]

end Knot.PillowLink
