/-
The cylinder over a three-manifold cut open along a fibre of a map to the circle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CyclicCover
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Visible

/-!
# Cut cylinders

Cut a closed three-manifold open along a fibre of a map `E` to the circle, and prolong both ends a
little: this is the part between two heights, a little more than `2 π` apart, of the covering on
which `E` has an angle.  The cylinder over it with two holes near the lower end and one near the
upper end is what a four-manifold contains before two of the holes are joined by a tube.

## Main definitions

* `FurtherProofs.PropertyP.IsStack.cutCylinder`: the cylinder with three holes.
* `FurtherProofs.PropertyP.IsStack.cutPlace`: the fibre over `-1` at a time before the holes.
* `FurtherProofs.PropertyP.IsCutVisible n α`: the fibres which are visible before a tube joins two
  holes.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {a b E : N → ℂ}

/-- A map to the circle as a continuous map to Mathlib's circle. -/
def IsCircleMap.toCircle (hE : IsCircleMap E) : C(N, Circle) where
  toFun y := ⟨E y, mem_sphere_zero_iff_norm.2 (hE.norm_eq_one y)⟩
  continuous_toFun := hE.contMDiff.continuous.subtype_mk _

namespace IsStack

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] (H : IsStack a b [(0, E)])
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (δ : ℝ)

include H in
omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- The map `E` to the circle. -/
theorem isCircleMap : IsCircleMap E := (H.hole _ List.mem_cons_self).2

/-- The covering on which `E` has an angle. -/
abbrev Cut : Type := CyclicCover H.isCircleMap.toCircle

/-- **The cylinder over the cut three-manifold with three holes**, at the time zero and the heights
`-2 δ`, `0` and `2 π - 2 δ`. -/
def cutCylinder : HoledCylinder where
  carrier := H.Cut
  frame := CyclicCover.liftFrame _ f
  isLocalFrameOn := CyclicCover.isLocalFrameOn_liftFrame hf
  left p := a p.proj
  right p := b p.proj
  contMDiff_left := H.left.contMDiff.comp CyclicCover.contMDiff_proj
  contMDiff_right := H.right.contMDiff.comp CyclicCover.contMDiff_proj
  left_ne_zero p h := by simpa [h] using H.left.norm_eq_one p.proj
  right_ne_zero p h := by simpa [h] using H.right.norm_eq_one p.proj
  region := ⟨{p | p.1 ∈ Ioo (-1) 1 ∧ p.2.height ∈ Ioo (-(3 * δ)) (2 * Real.pi - δ)},
    (isOpen_Ioo.preimage continuous_fst).inter
      (isOpen_Ioo.preimage (CyclicCover.continuous_height.comp continuous_snd))⟩
  hole p := stackHole [(0, E), (0, fun y => E y * Complex.exp (2 * δ * Complex.I))] (p.1, p.2.proj)
  contMDiffOn_hole := by
    refine (ContMDiff.comp (g := stackHole _) (f := fun p : ℝ × H.Cut => (p.1, p.2.proj))
      (contMDiff_stackHole ?_) (contMDiff_fst.prodMk
        (CyclicCover.contMDiff_proj.comp contMDiff_snd))).contMDiffOn
    refine List.forall_mem_cons.2 ⟨H.isCircleMap, List.forall_mem_singleton.2 ?_⟩
    simpa using H.isCircleMap.mul (IsCircleMap.exp (f := fun _ => 2 * δ) contMDiff_const)

/-- There is no hole before the time zero. -/
theorem mem_part_cutCylinder {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 0) {p : H.Cut}
    (hp : p.height ∈ Ioo (-(3 * δ)) (2 * Real.pi - δ)) : (t, p) ∈ (H.cutCylinder hf δ).part := by
  have h1 := H.isCircleMap.norm_eq_one p.proj
  have h2 : ‖Complex.exp (2 * δ * Complex.I)‖ = 1 := by
    simpa using Complex.norm_exp_ofReal_mul_I (2 * δ)
  refine ⟨⟨⟨ht.1, ht.2.trans one_pos⟩, hp⟩, fun h => ?_⟩
  obtain ⟨h, hh, h0⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h)
  rcases List.mem_pair.1 hh with rfl | rfl
  · exact ht.2.ne (eq_of_hole_eq_zero h1 h0)
  · exact ht.2.ne (eq_of_hole_eq_zero (by rw [norm_mul, h1, h2, mul_one]) h0)

/-- **The fibre over `-1`** in the cut cylinder, at a time before the holes. -/
def cutPlace {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 0) (hδ : δ ∈ Ioo 0 Real.pi) :
    Place (H.cutCylinder hf δ).piece where
  region := {x | ((H.cutCylinder hf δ).base x).1 < 0}
  toFun x := (CyclicCover.height ((H.cutCylinder hf δ).base x).2 - Real.pi : ℝ) +
    (((H.cutCylinder hf δ).base x).1 - t : ℝ) * Complex.I
  isOpen_region := isOpen_Iio.preimage (continuous_fst.comp HoledCylinder.contMDiff_base.continuous)
  smul_mem g x hx := by
    show ((H.cutCylinder hf δ).base (g • x)).1 < 0
    rwa [HoledCylinder.base_smul]
  apply_smul g x _ := by rw [HoledCylinder.base_smul]
  contMDiffOn := by
    have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ => ((z.2 - Real.pi : ℝ) : ℂ) + (z.1 - t : ℝ) * Complex.I :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_snd.sub contDiff_const)).add
        ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.sub contDiff_const)).mul contDiff_const)
    have h2 := HoledCylinder.contMDiff_base (C := H.cutCylinder hf δ)
    exact (h1.contMDiff.comp ((contMDiff_fst.comp h2).prodMk_space
      ((CyclicCover.contMDiff_height H.isCircleMap.contMDiff).comp
        (contMDiff_snd.comp h2)))).contMDiffOn
  isCompact := by
    have h1 : IsCompact (({t} : Set ℝ) ×ˢ {p : H.Cut | Real.pi ≤ p.height ∧ p.height ≤ Real.pi}) :=
      isCompact_singleton.prod (CyclicCover.isCompact_slab _ _)
    convert HoledCylinder.isCompact_preimage_base (C := H.cutCylinder hf δ) h1 ?_ using 1
    · ext x
      constructor
      · rintro ⟨-, hx⟩
        have h2 := congrArg Complex.re hx
        have h3 := congrArg Complex.im hx
        simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re,
          Complex.zero_im, mul_zero, mul_one, add_zero, zero_add] at h2 h3
        exact ⟨sub_eq_zero.1 h3, (sub_eq_zero.1 h2).ge, (sub_eq_zero.1 h2).le⟩
      · rintro ⟨h2, h3⟩
        have h4 : CyclicCover.height ((H.cutCylinder hf δ).base x).2 = Real.pi :=
          le_antisymm h3.2 h3.1
        have h5 : ((H.cutCylinder hf δ).base x).1 = t := h2
        exact ⟨h5.trans_lt ht.2, by simp [h4, h5]⟩
    · rintro ⟨s, p⟩ ⟨rfl, hp⟩
      exact H.mem_part_cutCylinder hf δ ht ⟨by linarith [hp.1, hδ.1, Real.pi_pos],
        by linarith [hp.2, hδ.2, Real.pi_pos]⟩

end IsStack

/-- **The fibre of `E` over `1` is visible in the cut three-manifold**: for every frame, every
complex structure for which the fibre is a complex curve, and all small `δ` the cut cylinder is
contained in a twisted space whose numbers with insertions at copies of the fibre, and further ones
which do not meet the cylinder, grow as fast as the complexity of the fibre allows. -/
def IsCutVisible (n : Counting) (α : ℝ) (N : Type) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] (a b E : N → ℂ) : Prop :=
  ∃ (_ : IsManifold (𝓡 3) ∞ N) (_ : T2Space N) (_ : CompactSpace N) (H : IsStack a b [(0, E)]),
    ∀ (f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y)
      (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (v : N → ℍ[ℝ]),
      IsNormalField f E v → ∃ r > 0, ∀ (δ : ℝ) (hδ : δ ∈ Ioo 0 Real.pi), δ < r →
        ∃ (X : TwistedSpace) (j : (H.cutCylinder hf δ).piece → X.toPiece)
          (hj : (H.cutCylinder hf δ).IsIn (fun p => v p.proj) X j) (l : List (Place X.toPiece)),
            X.IsConnected ∧ IsSeparated l ∧ (∀ p ∈ l, Disjoint p.zeros (range j)) ∧
              HasGrowth (α * complexity E / 2) fun k => n X ((List.range k).map (fun i =>
                (H.cutPlace hf δ (t := slotTime i - 1) ⟨by linarith [(slotTime_mem i).1],
                  by linarith [(slotTime_mem i).2]⟩ hδ).map hj.isPart) ++ l)

end FurtherProofs.PropertyP
