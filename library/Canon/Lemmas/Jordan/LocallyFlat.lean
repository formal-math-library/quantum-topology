/-
Arcs and Jordan curves of the plane are locally flat.
-/
import Canon.Lemmas.Jordan.ArcFamilyStraightening
import Canon.Lemmas.TopManifold.FullDimensionClopen
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Curves of the plane are locally flat

Near each of its points that is not an end point, an arc or a Jordan curve of the plane is a line
in suitable coordinates.

## Main results

* `Jordan.IsArc.hasFlatChartAt`: arcs are locally flat off their end points.
* `Jordan.IsJordanCurve.hasFlatChartAt`: Jordan curves are locally flat.
-/

open Set Metric Topology
open TopManifold (HasFlatChartAt)

namespace Jordan

/-- A set that a homeomorphism of the plane carries, near a point, to the real axis is locally flat
there. -/
theorem hasFlatChartAt_of_im (Φ : ℂ ≃ₜ ℂ) {S U : Set ℂ} {z : ℂ} (hU : IsOpen U) (hz : z ∈ U)
    (h : ∀ w ∈ U, w ∈ S ↔ (Φ w).im = 0) : HasFlatChartAt 2 1 S z := by
  refine ⟨(Φ.trans Complex.orthonormalBasisOneI.repr.toHomeomorph).toOpenPartialHomeomorph.restrOpen
    U hU, ⟨trivial, hz⟩, TopManifold.image_source_inter_eq_of_mem_iff _ _ _ fun w hw => ?_⟩
  refine (h w hw.2).trans ⟨fun h0 i hi => ?_, fun h0 => ?_⟩
  · obtain rfl : i = 1 := by omega
    simpa using h0
  · simpa using h0 1 le_rfl

/-- **An arc of the plane is locally flat** off its end points. -/
theorem IsArc.hasFlatChartAt {A : Set ℂ} {p q z : ℂ} (hA : IsArc A p q) (hz : z ∈ A) (hp : z ≠ p)
    (hq : z ≠ q) : HasFlatChartAt 2 1 A z := by
  obtain ⟨Φ, -, u, v, -, -, -, hu, hv, hΦ⟩ := exists_homeomorph_straighten_arcs (k := 1)
    (fun _ => A) (fun _ => p) (fun _ => q) (fun _ => hA)
    fun i j h => (h (Subsingleton.elim i j)).elim
  have hmem : ∀ w, w ∈ A ↔ (Φ w).im = 0 ∧ (Φ w).re ∈ Icc (u 0) (v 0) := fun w => by
    rw [← Φ.injective.mem_set_image, hΦ 0]
    constructor
    · rintro ⟨x, hx, e⟩
      rw [← e]
      exact ⟨Complex.ofReal_im x, hx⟩
    · rintro ⟨h0, h1⟩
      exact ⟨_, h1, Complex.ext rfl h0.symm⟩
  have hne : ∀ {x : ℝ} {w : ℂ}, Φ w = x → z ≠ w → (Φ z).re ≠ x := fun hw h h' =>
    h (Φ.injective (by rw [hw]; exact Complex.ext h' ((hmem z).1 hz).1))
  have hre := ((hmem z).1 hz).2
  exact hasFlatChartAt_of_im Φ (U := Φ ⁻¹' {w | w.re ∈ Ioo (u 0) (v 0)})
    ((isOpen_Ioo.preimage Complex.continuous_re).preimage Φ.continuous)
    ⟨lt_of_le_of_ne hre.1 (hne (hu 0) hp).symm, lt_of_le_of_ne hre.2 (hne (hv 0) hq)⟩
    fun w hw => (hmem w).trans (and_iff_left (Ioo_subset_Icc_self hw))

/-- **A Jordan curve is locally flat.** -/
theorem IsJordanCurve.hasFlatChartAt {J : Set ℂ} {z : ℂ} (hJ : IsJordanCurve J) (hz : z ∈ J) :
    HasFlatChartAt 2 1 J z := by
  obtain ⟨p, hp, q, hq, hpz, hqz, hpq⟩ : ∃ p ∈ J, ∃ q ∈ J, z ≠ p ∧ z ≠ q ∧ p ≠ q := by
    obtain ⟨γ, -, hinj, rfl⟩ := hJ
    obtain ⟨ζ, rfl⟩ := hz
    have hne : ∀ x y : Circle, (x : ℂ) ≠ y → γ (ζ * x) ≠ γ (ζ * y) := fun x y h h' =>
      h (congrArg _ (mul_left_cancel (hinj h')))
    have h1 := hne 1 (Circle.exp (Real.pi / 2)) (by simp [Circle.coe_exp, Complex.ext_iff])
    have h2 := hne 1 (Circle.exp Real.pi) (by simp [Circle.coe_exp, Complex.ext_iff]; norm_num)
    have h3 := hne (Circle.exp (Real.pi / 2)) (Circle.exp Real.pi)
      (by simp [Circle.coe_exp, Complex.ext_iff])
    rw [mul_one] at h1 h2
    exact ⟨_, mem_range_self _, _, mem_range_self _, h1, h2, h3⟩
  obtain ⟨J₁, J₂, h₁, h₂, hJJ, hint⟩ := hJ.exists_arcs hp hq hpq
  have key : ∀ {A B : Set ℂ}, IsArc A p q → IsArc B p q → A ∪ B = J → A ∩ B = {p, q} → z ∈ A →
      HasFlatChartAt 2 1 J z := by
    intro A B hA hB hAB hint hzA
    have hzB : z ∉ B := fun h => by
      have : z ∈ ({p, q} : Set ℂ) := hint ▸ ⟨hzA, h⟩
      rcases this with h | h
      exacts [hpz h, hqz h]
    refine (hA.hasFlatChartAt hzA hpz hqz).of_inter_eq hB.isCompact.isClosed.isOpen_compl hzB ?_
    rw [← hAB, union_inter_distrib_right, inter_compl_self, union_empty]
  rw [← hJJ] at hz
  rcases hz with hz | hz
  · exact key h₁ h₂ hJJ hint hz
  · exact key h₂ h₁ ((union_comm _ _).trans hJJ) ((inter_comm _ _).trans hint) hz

end Jordan
