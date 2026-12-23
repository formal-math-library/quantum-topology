/-
Radial maps along a tube move curves by homotopies.
-/
import Canon.Lemmas.Knot.TubeRadial
import Canon.Lemmas.Knot.MeridianHomology

/-!
# A radial map moves curves by a homotopy

A map that is radial along a tube `T` of a link moves each point `T i (t, w)` along the ray of
`w` in its disc.  Sliding along these rays gives a homotopy, in the complement of the `i`-th
component, between a family of points of the image of `T i` off the component and its image
under the radial map.

## Main statements

* `Knot.Tube.IsRadial.exists_discCoord_eq_smul`: a radial map multiplies the disc coordinate of a
  point of the image of `T i` by a positive number and keeps its circle coordinate.
* `Knot.Tube.IsRadial.homotopic_comp`: for a continuous radial map `h` and a continuous family
  `c` of points of the image of `T i` off the `i`-th component, `h ∘ c` is homotopic to `c` in
  the complement of the component.
-/

open scoped Manifold unitInterval

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- A radial map multiplies the disc coordinate of a point of the image of a parametrization of
the tube by a positive number, and keeps its circle coordinate: the image `v'` of `v` is the
point with the circle coordinate of `v` and its own disc coordinate. -/
theorem IsRadial.exists_discCoord_eq_smul {T : Tube L} {h : M → M} (hh : T.IsRadial h)
    (i : Fin n) (v v' : Set.range (T i)) (hv : (v' : M) = h v) :
    ∃ ρ : ℝ, 0 < ρ ∧ T.discCoord i v' = ρ • T.discCoord i v ∧
      T.setDisc i (v, T.discCoord i v') = v' := by
  obtain ⟨⟨t, w⟩, rfl⟩ := (T.isOpenQuotientMap_rangeMap i).surjective v
  obtain ⟨ρ, hρ0, hρ⟩ := hh.1 i t w
  have hv' : v' = T.rangeMap i (t, ρ • w) := Subtype.ext (hv.trans hρ)
  refine ⟨ρ, hρ0, ?_, ?_⟩
  · rw [hv', discCoord_rangeMap, discCoord_rangeMap]
  · rw [hv', discCoord_rangeMap, setDisc_rangeMap]
    rfl

/-- **A radial map moves curves by a homotopy.**  Let `h` be a continuous map of the ambient
manifold that is radial along the tube `T`, and let `c` be a continuous family of points of the
image of `T i` off the `i`-th component, for instance a closed curve.  Then `h ∘ c` is homotopic
to `c` in the complement of the component. -/
theorem IsRadial.homotopic_comp {T : Tube L} {h : M → M} (hh : T.IsRadial h)
    (hc : Continuous h) (i : Fin n) {A : Type*} [TopologicalSpace A]
    (c c' : C(A, ↥(Set.range (L i))ᶜ)) (hmem : ∀ z, (c z : M) ∈ Set.range (T i))
    (hc' : ∀ z, (c' z : M) = h (c z)) : c'.Homotopic c := by
  -- the family and its image, as families of points of the image of `T i`
  let v : A → Set.range (T i) := fun z => ⟨c z, hmem z⟩
  let v' : A → Set.range (T i) := fun z => ⟨h (c z), (hh.apply_mem_range_iff i _).2 (hmem z)⟩
  have hv : Continuous v := (continuous_subtype_val.comp c.continuous).subtype_mk _
  have hv' : Continuous v' :=
    (hc.comp (continuous_subtype_val.comp c.continuous)).subtype_mk _
  have hw : Continuous fun z => T.discCoord i (v z) := (T.continuous_discCoord i).comp hv
  have hw' : Continuous fun z => T.discCoord i (v' z) := (T.continuous_discCoord i).comp hv'
  have key : ∀ z, ∃ ρ : ℝ, 0 < ρ ∧ T.discCoord i (v' z) = ρ • T.discCoord i (v z) ∧
      T.setDisc i (v z, T.discCoord i (v' z)) = v' z := fun z =>
    hh.exists_discCoord_eq_smul i (v z) (v' z) rfl
  have hne : ∀ z, T.discCoord i (v z) ≠ 0 := fun z => T.discCoord_ne_zero i (v z) (c z).2
  -- slide the disc coordinate along its ray
  let G : I × A → M := fun x => T.setDisc i
    (v x.2, (1 - (x.1 : ℝ)) • T.discCoord i (v x.2) + (x.1 : ℝ) • T.discCoord i (v' x.2))
  have hG : Continuous G := by
    refine (T.continuous_setDisc i).comp ((hv.comp continuous_snd).prodMk ?_)
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hw.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul (hw'.comp continuous_snd))
  have hGmem : ∀ x, G x ∈ (Set.range (L i))ᶜ := by
    intro x
    obtain ⟨ρ, hρ0, hρ, -⟩ := key x.2
    apply T.setDisc_notMem_range
    rw [hρ, smul_smul, ← add_smul]
    refine smul_ne_zero (ne_of_gt ?_) (hne x.2)
    rcases eq_or_lt_of_le x.1.2.1 with h0 | h0
    · rw [← h0]
      norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 x.1.2.2) (mul_pos h0 hρ0)
  refine ContinuousMap.Homotopic.symm ⟨{
    toFun := fun x => ⟨G x, hGmem x⟩
    continuous_toFun := hG.subtype_mk _
    map_zero_left := fun z => Subtype.ext ?_
    map_one_left := fun z => Subtype.ext ?_ }⟩
  · change T.setDisc i (v z, _) = c z
    rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
    exact T.setDisc_discCoord i (v z)
  · obtain ⟨ρ, -, -, h1⟩ := key z
    change T.setDisc i (v z, _) = c' z
    rw [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add, h1, hc' z]

end Knot.Tube
