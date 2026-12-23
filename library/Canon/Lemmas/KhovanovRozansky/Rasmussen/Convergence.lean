import Canon.Lemmas.KhovanovRozansky.Rasmussen.Complex
import Canon.Lemmas.Homology.PageHomology

/-!
# Rasmussen's spectral sequence converges

The cube of resolutions of a braid word over the polynomial ring on its marks is the direct sum
of its pieces of the bidegrees `(i, j)`, and the differentials `d₊` and `d₋ + d_v` are
homogeneous. Hence a boundary of Rasmussen's complex `C(n, D)` that lies in the piece of bidegree
`(i, j)` is the boundary of an element of the piece of bidegree `(i - 1, j)`, and, the
filtration of every bidegree having finite length, the spectral sequence converges.

## Main definitions

* `KhovanovRozansky.Rasmussen.bidegreeProj`: the projection of the cube of resolutions onto its
  piece of bidegree `(i, j)`.

## Main results

* `KhovanovRozansky.Rasmussen.filtration_inf_range_le`: boundaries in a bidegree come from the
  previous bidegree.
* `KhovanovRozansky.Rasmussen.converges`: the spectral sequence converges, in every bidegree.
* `KhovanovRozansky.Rasmussen.directSum_pageInfty_equiv_homology`: the limit page is the
  homology.
-/

namespace KhovanovRozansky
namespace Rasmussen

open MatrixFactorization

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The projection of the cube of resolutions over the polynomial ring on the marks onto its
piece of homological degree `i` and quantum degree `j`: the coefficient at a resolution `ε` and
a set `I` of homological degree `i` is replaced by its homogeneous component of the degree that
the quantum degree `j` prescribes, and every other coefficient by zero. -/
noncomputable def bidegreeProj (i j : ℤ) :
    CubeSpace w (MvPolynomial (Mark w) ℚ) →ₗ[ℚ] CubeSpace w (MvPolynomial (Mark w) ℚ) :=
  LinearMap.pi fun ε => LinearMap.pi fun I =>
    if cubeDegree w ε + I.card - m = i then
      (MvPolynomial.weightedHomogeneousComponent (fun _ => (2 : ℤ))
        (j - n * (writhe w + m - 2 * (I.card : ℤ)) - qShift w ε I)) ∘ₗ
          ((coeff w ε I).restrictScalars ℚ)
    else 0

/-- The coefficients of the projection onto a bidegree. -/
theorem bidegreeProj_apply (i j : ℤ) (z : CubeSpace w (MvPolynomial (Mark w) ℚ))
    (ε : Fin w.length → Bool) (I : Finset (Mark w)) :
    bidegreeProj n w i j z ε I = if cubeDegree w ε + I.card - m = i then
      MvPolynomial.weightedHomogeneousComponent (fun _ => (2 : ℤ))
        (j - n * (writhe w + m - 2 * (I.card : ℤ)) - qShift w ε I) (z ε I) else 0 := by
  simp only [bidegreeProj, LinearMap.pi_apply]
  split_ifs <;> rfl

/-- The projection onto a bidegree takes its values in the piece of this bidegree. -/
theorem bidegreeProj_mem_cubePiece (i j : ℤ) (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) :
    bidegreeProj n w i j z ∈ cubePiece n w i j (-writhe w - m) := by
  rw [mem_cubePiece_iff]
  intro ε I
  rw [bidegreeProj_apply]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [if_pos h.1]
    exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _
  · rw [if_neg fun h' => h ⟨h', ?_⟩]
    have : (0 : ℤ) ≤ (I.card : ℤ) := Int.natCast_nonneg _
    omega

/-- The projection onto a bidegree is the identity on the piece of this bidegree. -/
theorem bidegreeProj_eq_self {i j p : ℤ} {z : CubeSpace w (MvPolynomial (Mark w) ℚ)}
    (hz : z ∈ cubePiece n w i j p) : bidegreeProj n w i j z = z := by
  rw [mem_cubePiece_iff] at hz
  funext ε I
  rw [bidegreeProj_apply]
  by_cases h : cubeDegree w ε + I.card - m = i ∧ p ≤ 2 * (I.card : ℤ) - writhe w - m
  · rw [if_pos h.1]
    exact MvPolynomial.weightedHomogeneousComponent_eq_self ((hz ε I).1 h)
  · rw [(hz ε I).2 h]
    split_ifs
    · rw [map_zero]
    · rfl

/-- The projection onto a bidegree vanishes on the pieces of the other bidegrees. -/
theorem bidegreeProj_eq_zero {i j i' j' p : ℤ} (h : ¬(i' = i ∧ j' = j))
    {z : CubeSpace w (MvPolynomial (Mark w) ℚ)} (hz : z ∈ cubePiece n w i' j' p) :
    bidegreeProj n w i j z = 0 := by
  rw [mem_cubePiece_iff] at hz
  funext ε I
  rw [bidegreeProj_apply]
  split_ifs with hi
  · by_cases h' : cubeDegree w ε + I.card - m = i' ∧ p ≤ 2 * (I.card : ℤ) - writhe w - m
    · refine MvPolynomial.IsWeightedHomogeneous.weightedHomogeneousComponent_ne _
        ((hz ε I).1 h') fun hne => h ⟨by omega, by omega⟩
    · rw [(hz ε I).2 h', map_zero]
      rfl
  · rfl

/-- An element of the cube with one nonzero coefficient, a homogeneous polynomial, lies in a
piece. -/
theorem single_mem_cubePiece (ε : Fin w.length → Bool) (I : Finset (Mark w))
    {f : MvPolynomial (Mark w) ℚ} {d : ℤ} (hf : HasDegree f d) :
    (Pi.single ε (Pi.single I f) : CubeSpace w (MvPolynomial (Mark w) ℚ)) ∈
      cubePiece n w (cubeDegree w ε + I.card - m)
        (d + n * (writhe w + m - 2 * (I.card : ℤ)) + qShift w ε I) (-writhe w - m) := by
  rw [mem_cubePiece_iff]
  intro ε' I'
  by_cases hε : ε' = ε
  · subst hε
    by_cases hI : I' = I
    · subst hI
      rw [Pi.single_eq_same, Pi.single_eq_same]
      exact ⟨fun _ => hf.congr (by ring), fun h => absurd ⟨rfl, by
        have : (0 : ℤ) ≤ (I'.card : ℤ) := Int.natCast_nonneg _
        omega⟩ h⟩
    · rw [Pi.single_eq_same, Pi.single_eq_of_ne hI]
      exact ⟨fun _ => HasDegree.zero _, fun _ => rfl⟩
  · rw [Pi.single_eq_of_ne hε]
    exact ⟨fun _ => HasDegree.zero _, fun _ => rfl⟩

/-- A linear endomorphism of the cube of resolutions that shifts the bidegrees of the pieces
commutes with the projections onto the bidegrees. -/
theorem bidegreeProj_comm
    (D : CubeSpace w (MvPolynomial (Mark w) ℚ) →ₗ[ℚ] CubeSpace w (MvPolynomial (Mark w) ℚ))
    (fi fj : ℤ → ℤ) (hfi : Function.Injective fi) (hfj : Function.Injective fj)
    (hD : ∀ (i j : ℤ) (z : CubeSpace w (MvPolynomial (Mark w) ℚ)),
      z ∈ cubePiece n w i j (-writhe w - m) → D z ∈ cubePiece n w (fi i) (fj j) (-writhe w - m))
    (i j : ℤ) (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) :
    bidegreeProj n w (fi i) (fj j) (D z) = D (bidegreeProj n w i j z) := by
  suffices h : bidegreeProj n w (fi i) (fj j) ∘ₗ D = D ∘ₗ bidegreeProj n w i j from
    LinearMap.congr_fun h z
  refine LinearMap.pi_ext' fun ε => LinearMap.pi_ext' fun I => LinearMap.ext fun f => ?_
  change bidegreeProj n w (fi i) (fj j) (D (Pi.single ε (Pi.single I f))) =
    D (bidegreeProj n w i j (Pi.single ε (Pi.single I f)))
  induction f using MvPolynomial.induction_on' with
  | monomial s r =>
    have hmem := single_mem_cubePiece n w ε I
      (MvPolynomial.isWeightedHomogeneous_monomial (fun _ => (2 : ℤ)) s r rfl)
    by_cases h : cubeDegree w ε + I.card - m = i ∧
        Finsupp.weight (fun _ => (2 : ℤ)) s + n * (writhe w + m - 2 * (I.card : ℤ)) +
          qShift w ε I = j
    · rw [h.1, h.2] at hmem
      rw [bidegreeProj_eq_self n w hmem, bidegreeProj_eq_self n w (hD i j _ hmem)]
    · rw [bidegreeProj_eq_zero n w h hmem, map_zero]
      exact bidegreeProj_eq_zero n w (fun h' => h ⟨hfi h'.1, hfj h'.2⟩) (hD _ _ _ hmem)
  | add p q hp hq =>
    rw [Pi.single_add, Pi.single_add, map_add, map_add, map_add, map_add, hp, hq]

/-- The projections onto the bidegrees commute with `d₊`, which is homogeneous of the bidegree
`(-1, 2 n + 2)`. -/
theorem bidegreeProj_dPlusPoly (i j : ℤ) (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) :
    bidegreeProj n w (i - 1) (j + 2 * n + 2) (dPlusPoly n w z) =
      dPlusPoly n w (bidegreeProj n w i j z) :=
  bidegreeProj_comm n w (dPlusPoly n w) (fun i => i - 1) (fun j => j + 2 * n + 2)
    (fun a b h => by simpa using h) (fun a b h => by simpa using h)
    (fun i j z hz => by
      have h := dPlusPoly_mem_cubePiece n w i j _ z hz
      rwa [cubePiece_eq_of_le n w _ _ _ (by omega)] at h) i j z

/-- The projections onto the bidegrees commute with `d₋ + d_v`, which is homogeneous of the
bidegree `(1, 0)`. -/
theorem bidegreeProj_dTotalPoly (i j : ℤ) (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) :
    bidegreeProj n w (i + 1) j (dTotalPoly n w z) = dTotalPoly n w (bidegreeProj n w i j z) :=
  bidegreeProj_comm n w (dTotalPoly n w) (fun i => i + 1) (fun j => j)
    (fun a b h => by simpa using h) (fun a b h => h)
    (fun i j z hz => dTotalPoly_mem_cubePiece n w i j _ z hz) i j z

/-- A boundary of Rasmussen's complex that lies in the piece of bidegree `(i, j)` is the
boundary of an element of the piece of bidegree `(i - 1, j)`. -/
theorem filtration_inf_range_le (i j p : ℤ) :
    filtration n w i j p ⊓ LinearMap.range (differential n w) ≤
      (filtration n w (i - 1) j (-writhe w - m)).map (differential n w) := by
  rintro x ⟨hx, y, rfl⟩
  obtain ⟨y₀, rfl⟩ := cycleClass_surjective n w y
  obtain ⟨z, hz, hzy⟩ := (mem_filtration_iff n w i j p _).mp hx
  rw [differential_cycleClass_eq] at hzy
  have h0 : cycleClass n w (z - ⟨dTotalPoly n w y₀, (dTotalPoly_stable n w).1 y₀ y₀.2⟩) = 0 := by
    rw [map_sub, hzy, sub_self]
  obtain ⟨u, hu⟩ := (cycleClass_eq_zero_iff n w _).mp h0
  have hu' : dPlusPoly n w u = (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) -
      dTotalPoly n w y₀ := hu
  have hy₁k : bidegreeProj n w (i - 1) j (y₀ : CubeSpace w (MvPolynomial (Mark w) ℚ)) ∈
      LinearMap.ker (dPlusPoly n w) := by
    rw [LinearMap.mem_ker, ← bidegreeProj_dPlusPoly, LinearMap.mem_ker.mp y₀.2, map_zero]
  refine ⟨cycleClass n w ⟨_, hy₁k⟩, (mem_filtration_iff n w _ _ _ _).mpr
    ⟨⟨_, hy₁k⟩, bidegreeProj_mem_cubePiece n w (i - 1) j _, rfl⟩, ?_⟩
  rw [differential_cycleClass_eq, differential_cycleClass_eq, ← hzy]
  refine eq_of_sub_eq_zero ?_
  rw [← map_sub, cycleClass_eq_zero_iff]
  refine ⟨-bidegreeProj n w (i + 1) (j - 2 * n - 2) u, ?_⟩
  have h1 := bidegreeProj_dPlusPoly n w (i + 1) (j - 2 * n - 2) u
  rw [show i + 1 - 1 = i by ring, show j - 2 * (n : ℤ) - 2 + 2 * n + 2 = j by ring, hu', map_sub,
    bidegreeProj_eq_self n w hz] at h1
  have h2 := bidegreeProj_dTotalPoly n w (i - 1) j (y₀ : CubeSpace w (MvPolynomial (Mark w) ℚ))
  rw [show i - 1 + 1 = i by ring] at h2
  rw [h2] at h1
  rw [map_neg, ← h1]
  change _ = dTotalPoly n w (bidegreeProj n w (i - 1) j y₀) - (z : CubeSpace w _)
  abel

/-- **Rasmussen's spectral sequence converges**, in every bidegree: the limit terms are the
graded pieces of the homology of the complex for the induced filtration. -/
theorem converges (i j : ℤ) :
    FilteredComplex.Converges (differential n w) (differential n w)
      (filtration n w (i - 1) j) (filtration n w i j) (filtration n w (i + 1) j) :=
  FilteredComplex.converges_of_bounded _ _ _ _ _ (differential_comp_differential n w)
    (fun _ => filtration_antitone n w (i - 1) j (by omega))
    (fun _ => filtration_antitone n w i j (by omega))
    (fun _ => filtration_antitone n w (i + 1) j (by omega))
    (fun p => by
      have h := filtration_le_comap_differential n w (i - 1) j p
      rwa [show i - 1 + 1 = i by ring] at h)
    (filtration_le_comap_differential n w i j)
    (p₀ := -writhe w - m) (p₁ := 2 * (((w.length + 1) * m : ℕ) : ℤ) - writhe w - m + 1)
    (fun p hp => filtration_eq_of_le n w (i - 1) j p hp)
    (filtration_eq_bot_of_lt n w (i + 1) j _ (by omega))
    (filtration_inf_range_le n w i j)

/-- The limit page of Rasmussen's spectral sequence is the homology of the complex, in every
bidegree: the filtration of a bidegree has finite length, so the homology is isomorphic to the
sum of the quotients of consecutive steps of its filtration, and these quotients are the limit
terms. -/
theorem directSum_pageInfty_equiv_homology (i j : ℤ) :
    Nonempty ((DirectSum ℤ fun p =>
        FilteredComplex.pageInfty (differential n w) (differential n w)
          (filtration n w (i - 1) j) (filtration n w i j) (filtration n w (i + 1) j) p) ≃ₗ[ℚ]
      homology n w i j) :=
  FilteredComplex.nonempty_directSum_pageInfty_equiv (differential n w) (differential n w)
    (filtration n w (i - 1) j) (filtration n w i j) (filtration n w (i + 1) j)
    (differential_comp_differential n w)
    (filtration_antitone n w (i - 1) j) (filtration_antitone n w i j)
    (filtration_antitone n w (i + 1) j)
    (p₀ := -writhe w - m) (p₁ := 2 * (((w.length + 1) * m : ℕ) : ℤ) - writhe w - m + 1)
    (fun p hp => filtration_eq_of_le n w (i - 1) j p hp)
    (fun p hp => filtration_eq_of_le n w i j p hp)
    (filtration_eq_bot_of_lt n w i j _ (by omega))
    (filtration_eq_bot_of_lt n w (i + 1) j _ (by omega))

end Rasmussen
end KhovanovRozansky
