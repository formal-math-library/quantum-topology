/-
Parametrisations of a boundary torus by the plane.
-/
import Canon.BorderedFloer.ImmersedCurve.Proofs.Isotopy
import Canon.Lemmas.EulerStructure.TorusTransition

/-!
# Parametrisations of a boundary torus

Two parametrisations of the boundary of a bordered three-manifold by the plane modulo the lattice
that agree at the base point differ by a homeomorphism of the plane which moves the lattice
linearly.  It commutes with the lattice as soon as the two agree on the axes.  Then the
parametrisations are isotopic and have the same type D invariant.

## Main results

* `FurtherNotions.BorderedCurves.exists_homeomorph_comp_eq`: the change of parametrisation.
* `FurtherNotions.BorderedCurves.isCFD_iff_of_eqOn_axes`: parametrisations that agree on the axes have
  the same type D invariant.
-/

open scoped Manifold ContDiff
open Set Topology BorderedFloer

noncomputable section

namespace FurtherNotions.BorderedCurves

section Plane

variable {M : Type*} [TopologicalSpace M] {bd : Set M} {φ φ' : ℝ × ℝ → M}

/-- The fibres of a bordered structure, in the form of the lifting lemmas. -/
theorem apply_eq_iff' (hφ : IsBorderedStructure bd φ) (p q : ℝ × ℝ) :
    φ p = φ q ↔ ∃ k : ℤ × ℤ, q = p + ((k.1 : ℝ), (k.2 : ℝ)) := by
  rw [eq_comm, hφ.apply_eq_iff]
  exact ⟨fun ⟨i, j, h⟩ => ⟨(i, j), h⟩, fun ⟨k, h⟩ => ⟨k.1, k.2, h⟩⟩

/-- **Two parametrisations of the boundary by the plane** with one value at the origin differ by a
homeomorphism of the plane that fixes the origin and moves the lattice by translations. -/
theorem exists_homeomorph_comp_eq [T2Space M] (hφ : IsBorderedStructure bd φ)
    (hφ' : IsBorderedStructure bd φ') (h0 : φ 0 = φ' 0) :
    ∃ H : ℝ × ℝ ≃ₜ ℝ × ℝ, H 0 = 0 ∧ (∀ x, φ (H x) = φ' x) ∧
      ∀ q, ∃ q', ∀ x, H (x + latticePoint q) = H x + latticePoint q' := by
  have hr : range φ = range φ' := hφ.range_eq.trans hφ'.range_eq.symm
  obtain ⟨F, hF, hF0, hFφ⟩ := SmoothEulerStructure.exists_lift_torus hφ.continuous
    (apply_eq_iff' hφ) hφ'.continuous (fun p => hr ▸ mem_range_self p) 0 h0
  obtain ⟨G, hG, hG0, hGφ⟩ := SmoothEulerStructure.exists_lift_torus hφ'.continuous
    (apply_eq_iff' hφ') hφ.continuous (fun p => hr ▸ mem_range_self p) 0 h0.symm
  have hGF : G ∘ F = id := SmoothEulerStructure.lift_torus_unique (apply_eq_iff' hφ')
    (hG.comp hF) continuous_id (fun x => by simp [hGφ, hFφ]) (y₀ := 0) (by simp [hF0, hG0])
  have hFG : F ∘ G = id := SmoothEulerStructure.lift_torus_unique (apply_eq_iff' hφ)
    (hF.comp hG) continuous_id (fun x => by simp [hGφ, hFφ]) (y₀ := 0) (by simp [hF0, hG0])
  exact ⟨⟨⟨F, G, congrFun hGF, congrFun hFG⟩, hF, hG⟩, hF0, hFφ, fun q =>
    SmoothEulerStructure.lift_torus_add_int (apply_eq_iff' hφ') (apply_eq_iff' hφ) hF hFφ q⟩

/-- The change between parametrisations that agree on the axes commutes with the lattice. -/
theorem commute_of_eqOn_axes (hφ : IsBorderedStructure bd φ) {H : ℝ × ℝ ≃ₜ ℝ × ℝ} (hH0 : H 0 = 0)
    (hH : ∀ x, φ (H x) = φ' x)
    (hq : ∀ q, ∃ q', ∀ x, H (x + latticePoint q) = H x + latticePoint q')
    (hax : ∀ s, ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), φ' (axisPoint s t) = φ (axisPoint s t))
    (x : ℝ × ℝ) (q : ℤ × ℤ) : H (x + latticePoint q) = H x + latticePoint q := by
  -- the change fixes the axes
  have hc : ∀ s, Continuous (axisPoint s) := fun s => by
    unfold axisPoint
    split_ifs <;> fun_prop
  have h0 : ∀ s, axisPoint s 0 = 0 := fun s => by
    unfold axisPoint
    split_ifs <;> rfl
  have hfix : ∀ s, ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), H (axisPoint s t) = axisPoint s t := by
    intro s t ht
    have : PreconnectedSpace (Icc (-(1 / 2) : ℝ) (1 / 2)) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
    refine congrFun (SmoothEulerStructure.lift_torus_unique (apply_eq_iff' hφ)
      (Y := Icc (-(1 / 2) : ℝ) (1 / 2)) (F := fun t => H (axisPoint s t))
      (G := fun t => axisPoint s t)
      (H.continuous.comp ((hc s).comp continuous_subtype_val)) ((hc s).comp continuous_subtype_val)
      (fun t => (hH _).trans (hax s t t.2)) (y₀ := ⟨0, by norm_num⟩) ?_) ⟨t, ht⟩
    simp only [h0, hH0]
  choose A hA using hq
  have hadd : ∀ p q, A (p + q) = A p + A q := fun p q => PuncturedTorus.latticePoint_injective <| by
    have h := hA (p + q) 0
    rw [PuncturedTorus.latticePoint_add, ← add_assoc, hA q, hA p, add_assoc] at h
    rw [PuncturedTorus.latticePoint_add]
    exact (add_left_cancel h).symm
  let f : ℤ × ℤ →+ ℤ × ℤ := AddMonoidHom.mk' A hadd
  have hgen : f (1, 0) = (1, 0) ∧ f (0, 1) = (0, 1) := by
    have key : ∀ s, ∀ q : ℤ × ℤ, axisPoint s (1 / 2) = axisPoint s (-(1 / 2)) + latticePoint q →
        f q = q := fun s q e => PuncturedTorus.latticePoint_injective <| by
      have h := hA q (axisPoint s (-(1 / 2)))
      rw [← e, hfix s _ (by norm_num), hfix s _ (by norm_num), e] at h
      exact (add_left_cancel h).symm
    refine ⟨key 1 _ ?_, key 0 _ ?_⟩ <;> ext <;> simp [axisPoint, latticePoint] <;> norm_num
  have hf : f q = q := by
    have e : q = q.1 • ((1, 0) : ℤ × ℤ) + q.2 • ((0, 1) : ℤ × ℤ) := by ext <;> simp
    rw [e, map_add, map_zsmul, map_zsmul, hgen.1, hgen.2]
  rw [hA]
  exact congrArg (fun r => H x + latticePoint r) hf

variable [T2Space M]

/-- **Parametrisations that agree on the axes have the same type D invariant.** -/
theorem isCFD_iff_of_eqOn_axes (hφ : IsBorderedStructure bd φ) (hφ' : IsBorderedStructure bd φ')
    (hax : ∀ s, ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), φ' (axisPoint s t) = φ (axisPoint s t))
    {G : Type*} [Fintype G] [DecidableEq G] (N : TypeD G) : IsCFD bd φ' N ↔ IsCFD bd φ N := by
  have h0 : φ 0 = φ' 0 := (hax 0 0 (by norm_num)).symm
  obtain ⟨H, hH0, hH, hq⟩ := exists_homeomorph_comp_eq hφ hφ' h0
  have hcomm := commute_of_eqOn_axes hφ hH0 hH hq hax
  have hT : IsTorusChange H := ⟨hH0, 1, 0, 0, 1, by norm_num, fun x i j => by simp [hcomm]⟩
  have hrefl : IsTorusChange (Homeomorph.refl (ℝ × ℝ)) :=
    ⟨rfl, 1, 0, 0, 1, by norm_num, fun x i j => by simp⟩
  have e : ∀ q, H (latticePoint q) = Homeomorph.refl (ℝ × ℝ) (latticePoint q) := fun q => by
    simpa [hH0] using hcomm 0 q
  have hφH : φ' = φ ∘ H := funext fun x => (hH x).symm
  rw [hφH]
  exact ⟨fun h => isCFD_comp_torusChange hT hrefl e h,
    fun h => isCFD_comp_torusChange hrefl hT (fun q => (e q).symm) h⟩

end Plane

end FurtherNotions.BorderedCurves
