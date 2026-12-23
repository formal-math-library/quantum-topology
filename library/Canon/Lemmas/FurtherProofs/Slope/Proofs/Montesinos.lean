import Canon.Lemmas.FurtherProofs.Slope.Proofs.MontesinosReduced
import Canon.Lemmas.FurtherProofs.Slope.Proofs.SemiAdequate

/-!
# Half of the slope conjectures for Montesinos knots

A Montesinos knot `M(e; r₁, …, rₖ)` with `k ≥ 3` has a reduced Montesinos diagram, in which the
number of negative tangles is read off the integer `s = e + Σ ⌊rᵢ⌋`.  If two tangles are positive,
or all have one sign, the diagram is `A`-adequate, and its all-`A` state surface realises the
lowest degrees of the coloured Jones polynomials; likewise for the highest degrees.  So the strong
slope conjecture holds for the lowest degrees unless `s = 1 - k`, and for the highest degrees
unless `s = -1`.  For three rational tangles it holds on at least one side of every knot, and on
both sides of the alternating ones.

The case that is left is that of the highest degrees of `M(-1; r₁, r₂, r₃)` with `0 < rᵢ < 1`: its
reduced diagram has one negative tangle and is not `B`-adequate.

## Main results

* `FurtherProofs.hasMinDegreeSurfaces_of_isMontesinosLink`,
  `FurtherProofs.hasMaxDegreeSurfaces_of_isMontesinosLink`: the two halves for `k ≥ 3` tangles.
* `FurtherProofs.slope_conjectures_montesinos_lowest`,
  `FurtherProofs.slope_conjectures_montesinos_highest`: the two halves for three tangles.
-/

noncomputable section

open scoped Manifold
open Diagram Filter

namespace FurtherProofs

/-! ### The adequate side -/

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Let `K` be a Montesinos knot `M(e; r₁, …, rₖ)` with `k ≥ 3`.  Unless `e + Σ ⌊rᵢ⌋ = 1 - k`, the
lowest degrees of its coloured Jones polynomials are realised by essential surfaces. -/
theorem hasMinDegreeSurfaces_of_isMontesinosLink {e : ℤ} {r : List ℚ}
    (hK : Knot.IsMontesinosLink e r K) (hr : 3 ≤ r.length)
    (hs : e + (r.map Int.floor).sum ≠ 1 - r.length) : Knot.HasMinDegreeSurfaces K := by
  obtain ⟨r', hf, hsum, hden, hsign⟩ := exists_slopes (e := e) hr hK.2.1
  have hlen : r'.length = r.length := by
    rw [← List.length_map (f := Int.fract), hf, List.length_map]
  obtain ⟨-, -, o, ho⟩ := isMontesinosLink_of_invariants_eq (e' := 0) hK
    (List.ne_nil_of_length_pos (by omega)) hden (by rw [hsum, Int.cast_zero, zero_add])
    (.inl (hf ▸ List.IsRotated.refl _))
  have hden' : ∀ x ∈ r', x.den ≠ 1 := fun x hx => by have := hden x hx; omega
  exact hasMinDegreeSurfaces_of_isAAdequate ho
    (isAAdequate_montesinosOfRat (by omega) hden'
      (hsign.imp_right (.imp_right (.imp_right fun h => h hs))))
    (by have := length_le_numCrossings_montesinosOfRat hden'; omega)

/-- The mirror image of the Montesinos link `M(e; r₁, …, rₖ)` is `M(-e; -r₁, …, -rₖ)`. -/
theorem isMontesinosLink_sphereMirror {e : ℤ} {r : List ℚ} (hK : Knot.IsMontesinosLink e r K) :
    Knot.IsMontesinosLink (-e) (r.map fun x => -x) K.sphereMirror := by
  obtain ⟨h0, hden, o, ho⟩ := hK
  refine ⟨by simpa using h0, fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [Rat.den_neg_eq_den]
    exact hden y hy
  · rw [← montesinosOfRat_mirror]
    refine ⟨_, Knot.isDiagramOfSphere_mirror_of_sphereMirror (o := o) ?_⟩
    rwa [LinkPoly.MortonCromwell.sphereMirror_sphereMirror_eq]

/-- Let `K` be a Montesinos knot `M(e; r₁, …, rₖ)` with `k ≥ 3`.  Unless `e + Σ ⌊rᵢ⌋ = -1`, the
highest degrees of its coloured Jones polynomials are realised by essential surfaces. -/
theorem hasMaxDegreeSurfaces_of_isMontesinosLink {e : ℤ} {r : List ℚ}
    (hK : Knot.IsMontesinosLink e r K) (hr : 3 ≤ r.length)
    (hs : e + (r.map Int.floor).sum ≠ -1) : Knot.HasMaxDegreeSurfaces K := by
  have hfloor : ((r.map fun x : ℚ => -x).map Int.floor).sum =
      -(r.map Int.floor).sum - r.length := by
    have hden := hK.2.1
    clear hK hr hs
    induction r with
    | nil => rfl
    | cons x r ih =>
      have hx : ⌊-x⌋ = -⌊x⌋ - 1 := by
        obtain ⟨h1, h2⟩ := fract_mem (hden x List.mem_cons_self)
        have h3 := Int.floor_add_fract x
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      simp only [List.map_cons, List.sum_cons, hx, List.length_cons,
        ih fun y hy => hden y (List.mem_cons_of_mem _ hy)]
      push_cast
      ring
  have h := (hasMinDegreeSurfaces_of_isMontesinosLink (isMontesinosLink_sphereMirror hK)
    (by rwa [List.length_map]) (by
      rw [hfloor, List.length_map]
      omega)).hasMaxDegreeSurfaces_sphereMirror
  rwa [LinkPoly.MortonCromwell.sphereMirror_sphereMirror_eq] at h

/-! ### Three rational tangles -/

/-- A Montesinos knot is a Montesinos link. -/
theorem isMontesinosLink_of {e : ℤ} {r : List ℚ} (hK : Knot.IsMontesinos K e r) :
    Knot.IsMontesinosLink e r K :=
  ⟨hK.1, fun x hx => by have := hK.2.1 x hx; have := x.den_pos; omega, hK.2.2⟩

/-- A surface of slope `s = a / b` and ratio `x`, spelled out. -/
theorem exists_surface_of_hasJonesSurface {s x : ℚ} (h : Knot.HasJonesSurface K s x) {a b : ℤ}
    (hab : IsCoprime a b) (hb : 0 < b) (hs : s = a / b) :
    ∃ (T : Knot.Tube K) (S : Set ↥T.exterior),
      Manifold3.IsEssentialSurface S ∧
      T.HasBoundarySlope (Manifold.sphereOrientation 3) S a b ∧
      (∀ y : ↥S, IsEmpty
        (↥(connectedComponent y) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ∧
      (AlgebraicTopology.eulerCharacteristic ↥S : ℚ) /
        ((Surface.numBoundaryComponents ↥S : ℚ) * b) = x := by
  obtain ⟨T, S, -, -, ⟨-, -, hS, -, hsl⟩, hsph, hx⟩ := h
  have hn : s.num = a := by
    rw [hs]; exact Rat.num_div_eq_of_coprime hb (Int.isCoprime_iff_nat_coprime.1 hab)
  have hd : (s.den : ℤ) = b := by
    rw [hs]; exact Rat.den_div_eq_of_coprime hb (Int.isCoprime_iff_nat_coprime.1 hab)
  rw [hn, hd] at hsl
  rw [hd] at hx
  exact ⟨T, S, hS, hsl, hsph, hx⟩

/-- The slope of such a surface is a boundary slope. -/
theorem exists_isBoundarySlope_of_hasJonesSurface {s x : ℚ} (h : Knot.HasJonesSurface K s x) :
    ∃ a b : ℤ, b ≠ 0 ∧ s = a / b ∧
      Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K a b := by
  have hs : s = (s.num : ℚ) / ((s.den : ℤ) : ℚ) := by exact_mod_cast s.num_div_den.symm
  have hd : (s.den : ℤ) ≠ 0 := by exact_mod_cast s.den_nz
  obtain ⟨T, S, hS, hsl, -, -⟩ := exists_surface_of_hasJonesSurface h (Rat.isCoprime_num_den s)
    (by exact_mod_cast s.den_pos) hs
  exact ⟨s.num, s.den, hd, hs, .inr hd, s.num, s.den, Rat.isCoprime_num_den s, mul_comm _ _,
    T, S, hS, hsl⟩

/-- **Half of the slope conjectures for Montesinos knots with three rational tangles: the lowest
degrees.**  Let `K` be the Montesinos knot `M(e; r₁, r₂, r₃)` with `e + ⌊r₁⌋ + ⌊r₂⌋ + ⌊r₃⌋ ≠ -2`.
For every diagram of `K` the lowest degrees of the coloured Jones polynomials are, for large `n`, a
quadratic quasi-polynomial; every Jones slope taken from them is a boundary slope of `K`, and is
the slope of an essential surface whose Euler characteristic gives a linear term. -/
theorem slope_conjectures_montesinos_lowest {e : ℤ} {r₁ r₂ r₃ : ℚ}
    (hK : Knot.IsMontesinos K e [r₁, r₂, r₃]) (hs : e + ⌊r₁⌋ + ⌊r₂⌋ + ⌊r₃⌋ ≠ -2)
    (D : PD) (o : D.Orientation) (hD : D.IsDiagramOfSphere o K) :
    ∃ Q : QuadraticQuasiPolynomial,
    (∀ᶠ n : ℕ in atTop,
      LinkPoly.minQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = Q.eval n) ∧
    (∀ n : ℕ, ∃ a b : ℤ, b ≠ 0 ∧ 4 * Q.a n = a / b ∧
      Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K a b) ∧
    ∀ (n : ℕ) (a b : ℤ), IsCoprime a b → 0 < b → 4 * Q.a n = a / b →
      ∃ (T : Knot.Tube K) (S : Set ↥T.exterior),
        Manifold3.IsEssentialSurface S ∧
        T.HasBoundarySlope (Manifold.sphereOrientation 3) S a b ∧
        (∀ x : ↥S, IsEmpty
          (↥(connectedComponent x) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ∧
        ∃ m : ℕ, -(AlgebraicTopology.eulerCharacteristic ↥S : ℚ) /
          ((Surface.numBoundaryComponents ↥S : ℚ) * b) =
            2 * Q.b m := by
  obtain ⟨Q, hQ, hS⟩ := hasMinDegreeSurfaces_of_isMontesinosLink (isMontesinosLink_of hK)
    (le_refl 3) (by simpa [← add_assoc] using hs) D o hD
  refine ⟨Q, hQ, fun n => exists_isBoundarySlope_of_hasJonesSurface (hS n),
    fun n a b hab hb hn => ?_⟩
  obtain ⟨T, S, h1, h2, h3, h4⟩ := exists_surface_of_hasJonesSurface (hS n) hab hb hn
  exact ⟨T, S, h1, h2, h3, n, by rw [neg_div, h4, neg_neg]⟩

/-- **Half of the slope conjectures for Montesinos knots with three rational tangles: the highest
degrees.**  Let `K` be the Montesinos knot `M(e; r₁, r₂, r₃)` with `e + ⌊r₁⌋ + ⌊r₂⌋ + ⌊r₃⌋ ≠ -1`.
For every diagram of `K` the highest degrees of the coloured Jones polynomials are, for large `n`, a
quadratic quasi-polynomial; every Jones slope taken from them is a boundary slope of `K`, and is
the slope of an essential surface whose Euler characteristic gives a linear term. -/
theorem slope_conjectures_montesinos_highest {e : ℤ} {r₁ r₂ r₃ : ℚ}
    (hK : Knot.IsMontesinos K e [r₁, r₂, r₃]) (hs : e + ⌊r₁⌋ + ⌊r₂⌋ + ⌊r₃⌋ ≠ -1)
    (D : PD) (o : D.Orientation) (hD : D.IsDiagramOfSphere o K) :
    ∃ P : QuadraticQuasiPolynomial,
    (∀ᶠ n : ℕ in atTop,
      LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = P.eval n) ∧
    (∀ n : ℕ, ∃ a b : ℤ, b ≠ 0 ∧ 4 * P.a n = a / b ∧
      Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K a b) ∧
    ∀ (n : ℕ) (a b : ℤ), IsCoprime a b → 0 < b → 4 * P.a n = a / b →
      ∃ (T : Knot.Tube K) (S : Set ↥T.exterior),
        Manifold3.IsEssentialSurface S ∧
        T.HasBoundarySlope (Manifold.sphereOrientation 3) S a b ∧
        (∀ x : ↥S, IsEmpty
          (↥(connectedComponent x) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ∧
        ∃ m : ℕ, (AlgebraicTopology.eulerCharacteristic ↥S : ℚ) /
          ((Surface.numBoundaryComponents ↥S : ℚ) * b) =
            2 * P.b m := by
  obtain ⟨P, hP, hS⟩ := hasMaxDegreeSurfaces_of_isMontesinosLink (isMontesinosLink_of hK)
    (le_refl 3) (by simpa [← add_assoc] using hs) D o hD
  refine ⟨P, hP, fun n => exists_isBoundarySlope_of_hasJonesSurface (hS n),
    fun n a b hab hb hn => ?_⟩
  obtain ⟨T, S, h1, h2, h3, h4⟩ := exists_surface_of_hasJonesSurface (hS n) hab hb hn
  exact ⟨T, S, h1, h2, h3, n, h4⟩

end FurtherProofs

end
