/-
The chart of a Heegaard surface at a crossing.
-/
import Canon.Bridge.Proofs.Kuperberg.SmoothCopy

/-!
# The horizontal plane of a crossing

At a crossing of a Heegaard diagram space is straightened so that the two circles run along the
first two axes.  The horizontal plane is then a chart of the Heegaard surface.

## Main results

* `Published3.Links.CodeDiagram.exists_crossingChart`: the chart.
-/

open Set Function Filter Topology Manifold3
open scoped Manifold ContDiff Real

namespace Published3.Links.CodeDiagram

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {H₁ H₂ : Set M}

/-- The straightening of space at a crossing gives a chart of the Heegaard surface in which the two
circles are the axes. -/
theorem exists_crossingChart (hX : Canon.HasPlaneCharts ↥(H₁ ∩ H₂)) {a b : Circle → M}
    {s t : Circle} {ε : ℤˣ} (h : IsHeegaardCrossing o H₁ H₂ a b s t ε) :
    ∃ (ψ : E3 → M) (c : OpenPartialHomeomorph ↥(H₁ ∩ H₂) ℂ),
      (ContMDiff (𝓡 3) I ∞ ψ ∧ Injective ψ ∧ (Manifold.Orientation.euclidean 3).Preserves o ψ ∧
        (∀ v, ψ v ∈ H₁ ↔ v 2 ≤ 0) ∧ ∀ v, ψ v ∈ H₂ ↔ 0 ≤ v 2) ∧
      (∀ z : ℂ, (c.symm z : M) = ψ !₂[z.re, z.im, 0]) ∧
      (∀ y : ↥(H₁ ∩ H₂), (y : M) = a s → y ∈ c.source ∧ c y = 0) ∧ a s = b t ∧
      (∀ y ∈ c.source, ((c y).im = 0 ↔ (y : M) ∈ range a) ∧ ((c y).re = 0 ↔ (y : M) ∈ range b)) ∧
      (∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ y : ↥(H₁ ∩ H₂), (y : M) = a (s * Circle.exp θ) → 0 < (c y).re) ∧
      ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ y : ↥(H₁ ∩ H₂), (y : M) = b (t * Circle.exp θ) →
        0 < ((ε : ℤ) : ℝ) * (c y).im := by
  obtain ⟨-, ha, hb, has, hbs, ψ, hψs, hψi, hψo, hψa, hψb, hψ₁, hψ₂, hψx, hψy⟩ := h
  let P : ℂ → E3 := fun z => !₂[z.re, z.im, 0]
  have hPc : Continuous P := by fun_prop
  have hPi : Injective P := fun z w h =>
    Complex.ext (by simpa [P] using congrArg (fun v : E3 => v 0) h)
      (by simpa [P] using congrArg (fun v : E3 => v 1) h)
  let G : ℂ → ↥(H₁ ∩ H₂) := fun z => ⟨ψ (P z), (hψ₁ _).2 (by simp [P]), (hψ₂ _).2 (by simp [P])⟩
  have hGc : Continuous G := (hψs.continuous.comp hPc).subtype_mk _
  have hGi : Injective G := fun a b h => hPi (hψi (congrArg Subtype.val h))
  have hGo : IsOpenEmbedding G :=
    .of_continuous_injective_isOpenMap hGc hGi fun O hO =>
      Canon.isOpen_image_of_planeCharts Canon.hasPlaneCharts_plane hX hO hGc.continuousOn hGi.injOn
  have hG0 : (G 0 : M) = a s := by
    show ψ (P 0) = _
    rw [show P 0 = 0 by ext k; fin_cases k <;> simp [P]]
    exact hψa
  have hre : ∀ y : ℝ, ψ !₂[y, 0, 0] = G y := fun y => by simp [G, P]
  have him : ∀ y : ℝ, ψ !₂[0, y, 0] = G ((y : ℂ) * Complex.I) := fun y => by simp [G, P]
  have hε : ((ε : ℤ) : ℝ) ≠ 0 := by rcases Int.units_eq_one_or ε with e | e <;> simp [e]
  obtain ⟨UA, hUAo, hUAm, hUA, hUA'⟩ := exists_axis_nhd (G := fun y : ℝ => (G y : M))
    (continuous_subtype_val.comp (hGc.comp Complex.continuous_ofReal))
    (fun a b h => Complex.ofReal_injective (hGi (Subtype.ext h))) ha (by simpa using hG0)
    one_ne_zero fun y => by simpa [hre] using hψx y
  obtain ⟨UB, hUBo, hUBm, hUB, hUB'⟩ := exists_axis_nhd
    (G := fun y : ℝ => (G ((y : ℂ) * Complex.I) : M))
    (continuous_subtype_val.comp (hGc.comp (Complex.continuous_ofReal.mul continuous_const)))
    (fun a b h => by simpa using congrArg Complex.im (hGi (Subtype.ext h))) hb
    (by simpa using hG0.trans (hψa.symm.trans hψb)) hε fun y => by simpa [him] using hψy y
  let c : OpenPartialHomeomorph ↥(H₁ ∩ H₂) ℂ := (hGo.toOpenPartialHomeomorph G).symm.restrOpen
    (Subtype.val ⁻¹' (UA ∩ UB)) ((hUAo.inter hUBo).preimage continuous_subtype_val)
  have hcs : ∀ y, y ∈ c.source ↔ y ∈ range G ∧ (y : M) ∈ UA ∧ (y : M) ∈ UB := fun y => by
    simp [c]
  have hcG : ∀ z, c (G z) = z := fun z => hGo.toOpenPartialHomeomorph_left_inv _
  have hval : ∀ (y : ↥(H₁ ∩ H₂)) z, (y : M) = G z → c y = z := fun y z h => by
    rw [Subtype.ext h, hcG]
  refine ⟨ψ, c, ⟨hψs, hψi, hψo, hψ₁, hψ₂⟩, fun z => rfl, fun y hy => ?_, hψa.symm.trans hψb,
    fun y hy => ?_, ?_, ?_⟩
  · refine ⟨(hcs y).2 ⟨⟨0, Subtype.ext (hG0.trans hy.symm)⟩, hy ▸ hUAm, ?_⟩,
      hval y 0 (hy.trans hG0.symm)⟩
    rw [hy, ← hψa, hψb]
    exact hUBm
  · obtain ⟨⟨z, rfl⟩, hA, hB⟩ := (hcs y).1 hy
    rw [hcG]
    refine ⟨⟨fun hz => ?_, fun hz => ?_⟩, fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨θ, -, -, hθ⟩ := hψx z.re
      refine ⟨s * Circle.exp θ, hθ.symm.trans ?_⟩
      rw [hre, show ((z.re : ℝ) : ℂ) = z from Complex.ext rfl (by simp [hz])]
    · obtain ⟨y, hy⟩ := hUA _ hA hz
      rw [← hGi (Subtype.ext hy)]
      exact Complex.ofReal_im y
    · obtain ⟨θ, -, -, hθ⟩ := hψy z.im
      refine ⟨t * Circle.exp θ, hθ.symm.trans ?_⟩
      rw [him, show ((z.im : ℝ) : ℂ) * Complex.I = z from Complex.ext (by simp [hz]) (by simp)]
    · obtain ⟨y, hy⟩ := hUB _ hB hz
      rw [← hGi (Subtype.ext hy)]
      simp
  · filter_upwards [hUA'] with θ hθ y hy
    obtain ⟨x, hx, hx'⟩ := hθ
    rw [hval y x (hy.trans hx'.symm)]
    simpa using hx
  · filter_upwards [hUB'] with θ hθ y hy
    obtain ⟨x, hx, hx'⟩ := hθ
    rw [hval y _ (hy.trans hx'.symm)]
    simpa using hx

end Published3.Links.CodeDiagram
