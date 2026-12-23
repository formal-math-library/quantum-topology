/-
A closed surface of genus two in the coordinates of two tori with holes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Ring

/-!
# Two tori with a hole

A closed surface of genus two is the union of two open parts, each a torus without a closed square,
which meet in a ring about the squares.  The coordinates of each part are the points of the plane
off the closed squares of side `1/4` about the Gaussian integers.

## Main definitions

* `FurtherProofs.PropertyP.holedPlane`: the domain of the coordinates.
* `FurtherProofs.PropertyP.IsHoledTorus I p`: the coordinates `p` of a torus with a hole.
* `FurtherProofs.PropertyP.IsDoubleTorus I up low`: the coordinates of the two parts.
-/

open scoped ContDiff Manifold

namespace FurtherProofs.PropertyP

/-- The plane without the closed squares of side `1/4` about the Gaussian integers. -/
def holedPlane : Set ℂ := {z | ∀ m n : ℤ, 1 / 8 < |z.re - m| ∨ 1 / 8 < |z.im - n|}

section Structure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {R : Type*} [TopologicalSpace R] [ChartedSpace H R]

/-- The map `p` identifies the holed plane modulo the Gaussian integers with an open part of the
surface `R`. -/
structure IsHoledTorus (p : ℂ → R) : Prop where
  isLocalDiffeomorphAt (z : ℂ) : z ∈ holedPlane → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) I ∞ p z
  eq_iff (z z' : ℂ) : z ∈ holedPlane → z' ∈ holedPlane →
    (p z = p z' ↔ ∃ m n : ℤ, z' = z + ⟨m, n⟩)

/-- The maps `up` and `low` are the coordinates of two tori with a hole which cover the surface `R`
and are glued along the ring about the holes. -/
structure IsDoubleTorus (up low : ℂ → R) : Prop where
  isHoledTorus_up : IsHoledTorus I up
  isHoledTorus_low : IsHoledTorus I low
  eq_iff (z z' : ℂ) : z ∈ holedPlane → z' ∈ holedPlane → (up z = low z' ↔
    ∃ w ∈ gluingRing, ∃ m n m' n' : ℤ, z = w + ⟨m, n⟩ ∧ z' = ringInversion w + ⟨m', n'⟩)
  exists_eq (x : R) : ∃ z ∈ holedPlane, up z = x ∨ low z = x

end Structure

/-! ### The holed plane and the ring -/

theorem isOpen_holedPlane : IsOpen holedPlane :=
  isOpen_sheet.preimage (Continuous.prodMk_right (0 : ℝ))

theorem add_mem_holedPlane {z : ℂ} (hz : z ∈ holedPlane) (m n : ℤ) :
    z + ⟨m, n⟩ ∈ holedPlane := by
  have h : ((0 : ℝ), z) + latticeVector 0 m n ∈ sheet := add_latticeVector_mem_sheet hz 0 m n
  exact h

theorem mem_holedPlane_of_add {z : ℂ} {m n : ℤ} (hz : z + ⟨m, n⟩ ∈ holedPlane) :
    z ∈ holedPlane := by
  have h := add_mem_holedPlane hz (-m) (-n)
  rwa [add_assoc, show (⟨m, n⟩ : ℂ) + ⟨(-m : ℤ), (-n : ℤ)⟩ = 0 by simp [Complex.ext_iff],
    add_zero] at h

/-- The ring lies in the holed plane. -/
theorem gluingRing_subset_holedPlane : gluingRing ⊆ holedPlane := fun _ hz =>
  mem_sheet_of_mem_gluingRing hz 0

theorem lt_max_of_mem_holedPlane {z : ℂ} (hz : z ∈ holedPlane) : 1 / 8 < max |z.re| |z.im| := by
  simpa using hz 0 0

/-- A point of the holed plane whose inverse lies in the holed plane is a point of the ring. -/
theorem mem_gluingRing_of_mem_holedPlane {z : ℂ} (hz : z ∈ holedPlane)
    (hz' : ringInversion z ∈ holedPlane) : z ∈ gluingRing := by
  have h1 := lt_max_of_mem_holedPlane hz
  have h2 := sq_max_le_normSq z
  have h3 : 0 < Complex.normSq z := by nlinarith
  have h4 := lt_max_of_mem_holedPlane hz'
  rw [max_ringInversion, inv_mul_eq_div, lt_div_iff₀ (by positivity)] at h4
  exact ⟨h1, by linarith⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {R : Type*} [TopologicalSpace R] [ChartedSpace H R]

theorem IsHoledTorus.add_eq {p : ℂ → R} (h : IsHoledTorus I p) {z : ℂ} (hz : z ∈ holedPlane)
    (m n : ℤ) : p (z + ⟨m, n⟩) = p z :=
  ((h.eq_iff z _ hz (add_mem_holedPlane hz m n)).2 ⟨m, n, rfl⟩).symm

/-- The gluing rule. -/
theorem IsDoubleTorus.up_eq {up low : ℂ → R} (h : IsDoubleTorus I up low) {w : ℂ}
    (hw : w ∈ gluingRing) : up w = low (ringInversion w) :=
  (h.eq_iff w _ (gluingRing_subset_holedPlane hw)
    (gluingRing_subset_holedPlane (ringInversion_mem hw))).2
      ⟨w, hw, 0, 0, 0, 0, by simp [Complex.ext_iff], by simp [Complex.ext_iff]⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {R' : Type*} [TopologicalSpace R'] [ChartedSpace H' R']

theorem IsHoledTorus.comp_diffeomorph {p : ℂ → R} (h : IsHoledTorus I p) (Φ : R ≃ₘ^∞⟮I, J⟯ R') :
    IsHoledTorus J (Φ ∘ p) :=
  ⟨fun z hz => (h.isLocalDiffeomorphAt z hz).comp J R' (Φ.isLocalDiffeomorph (p z)),
    fun z z' hz hz' => Φ.injective.eq_iff.trans (h.eq_iff z z' hz hz')⟩

/-- A diffeomorphism transports the coordinates of a double torus. -/
theorem IsDoubleTorus.comp_diffeomorph {up low : ℂ → R} (h : IsDoubleTorus I up low)
    (Φ : R ≃ₘ^∞⟮I, J⟯ R') : IsDoubleTorus J (Φ ∘ up) (Φ ∘ low) where
  isHoledTorus_up := h.isHoledTorus_up.comp_diffeomorph Φ
  isHoledTorus_low := h.isHoledTorus_low.comp_diffeomorph Φ
  eq_iff z z' hz hz' := Φ.injective.eq_iff.trans (h.eq_iff z z' hz hz')
  exists_eq x := by
    obtain ⟨z, hz, h1⟩ := h.exists_eq (Φ.symm x)
    exact ⟨z, hz, h1.imp (fun h => by simp [h]) fun h => by simp [h]⟩

end FurtherProofs.PropertyP
