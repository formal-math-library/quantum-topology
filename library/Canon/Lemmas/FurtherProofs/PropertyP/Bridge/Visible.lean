/-
Fibres of maps to the circle which are visible in numbers of solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Growth
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Hole
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Words
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps

/-!
# Visible fibres

The cylinder over a closed three-manifold with holes along fibres of maps to the circle may be
contained in a four-manifold with torus ends.  A fibre is visible if some four-manifold which has a
hole there has many solutions with insertions at parallel copies of the fibre.  The complex
structure of the four-manifold may be prescribed on the cylinder, as long as the fibre is a complex
curve.

## Main definitions

* `FurtherProofs.PropertyP.Slab.map`: the image of a slab in a larger piece.
* `FurtherProofs.PropertyP.HoledCylinder.slab`: the part of the covering between two times.
* `FurtherProofs.PropertyP.IsStack a b L`, `FurtherProofs.PropertyP.IsStack.cylinder`: the
  cylinder with holes at the times and along the fibres in the list `L`.
* `FurtherProofs.PropertyP.IsStack.number`: numbers with insertions before the holes.
* `FurtherProofs.PropertyP.IsNormalField f E v`: complex structures for which the fibre of `E`
  over `1` is a complex curve, up to a homotopy.
* `FurtherProofs.PropertyP.IsVisible n α`: visible fibres.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

namespace Slab

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y : Piece G q} {f : X → Y}

/-- The image of a slab in a larger piece. -/
def map (S : Slab X) (hf : Piece.IsPart f) : Slab Y where
  region := f '' S.region
  time := Function.extend f S.time 0
  isOpen_region := hf.isOpenEmbedding.isOpenMap _ S.isOpen_region
  smul_mem g {y} := by
    rintro ⟨x, hx, rfl⟩
    exact ⟨g • x, S.smul_mem g hx, hf.map_smul g x⟩
  time_smul g {y} := by
    rintro ⟨x, hx, rfl⟩
    rw [← hf.map_smul, hf.injective.extend_apply, hf.injective.extend_apply, S.time_smul g hx]
  contMDiffOn_time := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 : Function.extend f S.time 0 ∘ f = S.time := funext fun x =>
      hf.injective.extend_apply _ _ x
    refine ((hf.isLocalDiffeomorph x).contMDiffAt_comp_iff.1 ?_).contMDiffWithinAt
    rw [h1]
    exact (S.contMDiffOn_time x hx).contMDiffAt (S.isOpen_region.mem_nhds hx)
  isCompact {a b} ha hb := by
    have h1 : {y | y ∈ f '' S.region ∧ Function.extend f S.time 0 y ∈ Icc a b} =
        f '' {x | x ∈ S.region ∧ S.time x ∈ Icc a b} := by
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        rw [hf.injective.extend_apply] at hy
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, by rwa [hf.injective.extend_apply]⟩
    rw [h1]
    exact (S.isCompact ha hb).image hf.contMDiff.continuous

/-- A map of a slab to the circle, on the image of the slab. -/
theorem IsAngle.map {S : Slab X} {E : X → ℂ} (hE : S.IsAngle E) (hf : Piece.IsPart f) :
    (S.map hf).IsAngle (Function.extend f E 0) where
  contMDiffOn := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 : Function.extend f E 0 ∘ f = E := funext fun x => hf.injective.extend_apply _ _ x
    refine ((hf.isLocalDiffeomorph x).contMDiffAt_comp_iff.1 ?_).contMDiffWithinAt
    rw [h1]
    exact (hE.contMDiffOn x hx).contMDiffAt (S.isOpen_region.mem_nhds hx)
  norm_eq_one := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hf.injective.extend_apply, hE.norm_eq_one x hx]
  apply_smul := by
    rintro g _ ⟨x, hx, rfl⟩
    rw [← hf.map_smul, hf.injective.extend_apply, hf.injective.extend_apply, hE.apply_smul g x hx]

end Slab

namespace HoledCylinder

variable (C : HoledCylinder) [CompactSpace C] {α β : ℝ} (hαβ : α < β)
  (h : ∀ t ∈ Ioo α β, ∀ y, (t, y) ∈ C.part)

include hαβ h in
/-- The part of the covering between two times, if there is no hole. -/
def slab : Slab C.piece where
  region := {x | (C.base x).1 ∈ Ioo α β}
  time x := ((C.base x).1 - α) / (β - α)
  isOpen_region := isOpen_Ioo.preimage (continuous_fst.comp contMDiff_base.continuous)
  smul_mem g x hx := by
    show (C.base (g • x)).1 ∈ Ioo α β
    rwa [base_smul]
  time_smul g x _ := by rw [base_smul]
  contMDiffOn_time := (((contDiff_id.sub contDiff_const).div_const (β - α)).contMDiff.comp
    (contMDiff_fst.comp contMDiff_base)).contMDiffOn
  isCompact {a b} ha hb := by
    have h0 : 0 < β - α := sub_pos.2 hαβ
    have hK := (isCompact_Icc (a := α + a * (β - α)) (b := α + b * (β - α))).prod
      (isCompact_univ (X := C))
    have h1 : ∀ t, (t - α) / (β - α) ∈ Icc a b ↔ t ∈ Icc (α + a * (β - α)) (α + b * (β - α)) :=
      fun t => by
        rw [mem_Icc, mem_Icc, le_div_iff₀ h0, div_le_iff₀ h0]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have h2 : Icc (α + a * (β - α)) (α + b * (β - α)) ⊆ Ioo α β := fun t ht =>
      ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    convert isCompact_preimage_base hK fun p hp => h p.1 (h2 hp.1) p.2 using 1
    ext x
    refine ⟨fun hx => ⟨(h1 _).1 hx.2, trivial⟩, fun hx => ⟨h2 hx.1, (h1 _).2 hx.1⟩⟩

/-- A map of the three-manifold to the circle is one of the slab. -/
theorem isAngle_slab {E : C → ℂ} (hE : IsCircleMap E) :
    (C.slab hαβ h).IsAngle fun x => E (C.base x).2 where
  contMDiffOn := (hE.contMDiff.comp (contMDiff_snd.comp contMDiff_base)).contMDiffOn
  norm_eq_one _ _ := hE.norm_eq_one _
  apply_smul g x _ := by rw [base_smul]

end HoledCylinder

section Stack

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {a b : N → ℂ} {L : List (ℝ × (N → ℂ))}

/-- The product over the list of functions which vanish at the given times along the fibres over
`1` of the given maps to the circle. -/
def stackHole (L : List (ℝ × (N → ℂ))) (p : ℝ × N) : ℂ :=
  (L.map fun h => (1 - (p.1 - h.1) : ℂ) - (1 + (p.1 - h.1)) * h.2 p.2).prod

/-- Two maps of a three-manifold to the circle and a list of holes in the later half of the
cylinder, along fibres of maps to the circle. -/
structure IsStack (a b : N → ℂ) (L : List (ℝ × (N → ℂ))) : Prop where
  left : IsCircleMap a
  right : IsCircleMap b
  hole : ∀ h ∈ L, h.1 ∈ Ico (0 : ℝ) 1 ∧ IsCircleMap h.2

/-- A function which vanishes along a fibre only does so at the given time. -/
theorem eq_of_hole_eq_zero {t c : ℝ} {z : ℂ} (hz : ‖z‖ = 1)
    (h : (1 - (t - c) : ℂ) - (1 + (t - c)) * z = 0) : t = c := by
  have h1 : ‖((1 - (t - c) : ℝ) : ℂ)‖ = ‖((1 + (t - c) : ℝ) : ℂ) * z‖ := by
    push_cast
    rw [sub_eq_zero.1 h]
  rw [norm_mul, hz, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs] at h1
  rcases abs_eq_abs.1 h1 with h2 | h2 <;> linarith

theorem contMDiff_stackHole (hL : ∀ h ∈ L, IsCircleMap h.2) :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (stackHole L) := by
  induction L with
  | nil => exact contMDiff_const
  | cons h L ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 hL
    have h3 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × N => ((p.1 : ℂ) - h.1) :=
      (Complex.ofRealCLM.contDiff.contMDiff.comp contMDiff_fst).sub contMDiff_const
    have h4 := contMDiffOn_complex_mul ((contMDiff_const (c := (1 : ℂ))).sub h3 |>.sub
      (contMDiffOn_univ.1 (contMDiffOn_complex_mul ((contMDiff_const (c := (1 : ℂ))).add
        h3).contMDiffOn (h1.contMDiff.comp contMDiff_snd).contMDiffOn))).contMDiffOn
      (ih h2).contMDiffOn (s := univ)
    exact contMDiffOn_univ.1 h4

namespace IsStack

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} (H : IsStack a b L)
  (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)

/-- **The cylinder over a closed framed three-manifold with holes** at the times and along the
fibres in the list. -/
def cylinder : HoledCylinder where
  carrier := N
  frame := f
  isLocalFrameOn := hf
  left := a
  right := b
  contMDiff_left := H.left.contMDiff
  contMDiff_right := H.right.contMDiff
  left_ne_zero y h := by simpa [h] using H.left.norm_eq_one y
  right_ne_zero y h := by simpa [h] using H.right.norm_eq_one y
  region := ⟨Ioo (-1) 1 ×ˢ univ, isOpen_Ioo.prod isOpen_univ⟩
  hole := stackHole L
  contMDiffOn_hole := (contMDiff_stackHole fun h hh => (H.hole h hh).2).contMDiffOn

instance : CompactSpace (H.cylinder hf) := inferInstanceAs (CompactSpace N)

/-- There is no hole before the time zero. -/
theorem mem_part {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 0) (y : N) : (t, y) ∈ (H.cylinder hf).part := by
  refine ⟨⟨⟨ht.1, ht.2.trans one_pos⟩, trivial⟩, fun h => ?_⟩
  obtain ⟨h, hh, h0⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h)
  have h1 := eq_of_hole_eq_zero ((H.hole h hh).2.norm_eq_one y) h0
  exact absurd (H.hole h hh).1.1 (not_le.2 (h1 ▸ ht.2))

/-- The part of the covering before the holes. -/
def slab : Slab (H.cylinder hf).piece :=
  (H.cylinder hf).slab (neg_one_lt_zero (R := ℝ)) fun _ ht y => H.mem_part hf ht y

variable {v : N → ℍ[ℝ]} {X : TwistedSpace} {j : (H.cylinder hf).piece → X.toPiece}

/-- A map of the three-manifold to the circle on the part of a twisted space before the holes. -/
def angle (hj : (H.cylinder hf).IsIn v X j) (E : {E : N → ℂ // IsCircleMap E}) :
    ((H.slab hf).map hj.isPart).angles :=
  ⟨_, ((H.cylinder hf).isAngle_slab _ _ E.2).map hj.isPart⟩

/-- **The number of a twisted space with insertions before the holes**, at fibres over `-1` of the
maps in the list `w`, and at the places in the list `l`. -/
def number (n : Counting) (hj : (H.cylinder hf).IsIn v X j) (l : List (Place X.toPiece))
    (w : List {E : N → ℂ // IsCircleMap E}) : ℤ :=
  n X (((H.slab hf).map hj.isPart).places 0 (w.map (H.angle hf hj)) ++ l)

end IsStack

end Stack

/-- A complex structure on the cylinder over a framed three-manifold, the same at all times.  It
turns the direction of the time to `v`, and this is the positive side of the fibre of `E` over
`1`. -/
structure IsNormalField {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y) (E : N → ℂ) (v : N → ℍ[ℝ]) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v
  mul_self (y : N) : v y * v y = -1
  pos (y : N) : E y = 1 → 0 < (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E y
    ((v y).imI • f 0 y + (v y).imJ • f 1 y + (v y).imK • f 2 y)).im

/-- **The fibre of `E` over `1` is visible** in the numbers `n` of solutions twisted by `a` and `b`:
for every frame and every complex structure for which the fibre is a complex curve, the cylinder
with a hole along the fibre is contained in a twisted space whose numbers with insertions at
parallel copies of the fibre, and further ones which do not meet the cylinder, grow as fast as the
complexity of the fibre allows. -/
def IsVisible (n : Counting) (α : ℝ) (N : Type) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] (a b E : N → ℂ) : Prop :=
  ∃ (_ : IsManifold (𝓡 3) ∞ N) (_ : T2Space N) (_ : CompactSpace N) (H : IsStack a b [(0, E)]),
    ∀ (f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y)
      (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (v : N → ℍ[ℝ]),
      IsNormalField f E v → ∃ (X : TwistedSpace) (j : (H.cylinder hf).piece → X.toPiece)
        (hj : (H.cylinder hf).IsIn v X j) (l : List (Place X.toPiece)), X.IsConnected ∧
          IsSeparated l ∧ (∀ p ∈ l, Disjoint p.zeros (range j)) ∧
            HasGrowth (α * complexity E / 2) fun k =>
              H.number hf n hj l (List.replicate k ⟨E, (H.hole _ List.mem_cons_self).2⟩)

end FurtherProofs.PropertyP
