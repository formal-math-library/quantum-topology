/-
Dots as morphisms.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Category
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Relations

/-!
# Dots as morphisms

The cylinder over a curve with one dot is a morphism; composition with it puts a dot on the
component of a point at the bottom or at the top of a surface.

## Main definitions

* `FurtherNotions.AnnularCobordism.DottedSurface.addDot`: one more dot on a surface.
* `FurtherNotions.AnnularCobordism.dottedCylinder`: the cylinder with one dot.

## Main results

* `FurtherNotions.AnnularCobordism.comp_dottedCylinder_left`,
  `FurtherNotions.AnnularCobordism.comp_dottedCylinder_right`: composition with it.
* `FurtherNotions.AnnularCobordism.comp_dottedCylinder_left_congr`,
  `FurtherNotions.AnnularCobordism.comp_dottedCylinder_right_congr`: dots slide at the ends.
-/

open Set TopologicalSpace Function Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

open DottedSurface

variable {M : Opens ℂ} {C D E : Curve M} {k : Type*} [CommRing k]

/-- The dotted surface with one more dot. -/
def DottedSurface.addDot (W : DottedSurface C D) (p : ℂ × ℝ)
    (hp : p ∈ W.carrier ∩ univ ×ˢ Ioo 0 1) : DottedSurface C D :=
  { W with
    dots := insert p W.dots
    finite_dots := W.finite_dots.insert p
    dots_subset := insert_subset hp W.dots_subset }

/-- A new dot may be put at any point of a component. -/
theorem cls_addDot_eq (W : DottedSurface C D) {p q : ℂ × ℝ}
    (hp : p ∈ W.carrier ∩ univ ×ˢ Ioo 0 1) (hq : q ∈ W.carrier ∩ univ ×ˢ Ioo 0 1)
    (hp' : p ∉ W.dots) (hq' : q ∉ W.dots) (h : JoinedIn W.carrier p q) :
    cls k (W.addDot p hp) = cls k (W.addDot q hq) :=
  cls_eq_of_joinedIn (W := W.addDot p hp) (W' := W.addDot q hq) rfl h hp' hq' rfl rfl

/-- The cylinder over a curve with a dot at the level `1 / 2`. -/
def dottedCylinder (C : Curve M) (z : ℂ) (hz : z ∈ C.carrier) : DottedSurface C C :=
  (cylinder C).addDot (z, 1 / 2) ⟨⟨hz, mem_univ _⟩, mem_univ _, by norm_num, by norm_num⟩

/-- Vertical segments. -/
theorem joinedIn_vertical {W : Set (ℂ × ℝ)} {z : ℂ} {s t : ℝ} (h : ∀ u ∈ uIcc s t, (z, u) ∈ W) :
    JoinedIn W (z, s) (z, t) := by
  have h1 : JoinedIn (uIcc s t) s t :=
    ((convex_uIcc s t).isPathConnected nonempty_uIcc).joinedIn s left_mem_uIcc t right_mem_uIcc
  refine (h1.map_continuousOn (f := fun u : ℝ => (z, u)) (by fun_prop)).mono ?_
  rintro _ ⟨u, hu, rfl⟩
  exact h u hu

/-- **A dot from below.**  Composition with a dotted cylinder puts a dot on the component of a
point at the bottom. -/
theorem comp_dottedCylinder_left (V : DottedSurface C D) {z : ℂ} (hz : z ∈ C.carrier) {p : ℂ × ℝ}
    (hp : p ∈ V.carrier ∩ univ ×ˢ Ioo 0 1) (hp' : p ∉ V.dots) (h : JoinedIn V.carrier (z, 0) p) :
    comp C C D (cls k (dottedCylinder C z hz)) (cls k V) = cls k (V.addDot p hp) := by
  obtain ⟨ε, hε, col⟩ := V.exists_collar
  have small : ∀ {a : ℝ}, 0 < a → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < a := fun ha =>
    nhdsWithin_le_nhds (Iio_mem_nhds ha)
  have a₁ := (V.finite_dots.eventually_all (l := 𝓝[>] (0 : ℝ)) (p := fun p c => c < p.2)).2
    fun p hp => small (V.dots_subset hp).2.2.1
  have a₂ : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c := self_mem_nhdsWithin
  obtain ⟨c, h1, h2, h3, h4⟩ :=
    ((small (half_pos hε)).and ((small one_pos).and (a₁.and a₂))).exists
  have hq : (z, c / 2) ∈ V.carrier ∩ univ ×ˢ Ioo 0 1 :=
    ⟨((col z _).1 (by linarith)).2 hz, mem_univ _, by constructor <;> linarith⟩
  have hq0 : (z, c / 2) ∉ V.dots := fun h => by linarith [h3 _ h]
  have hqc : (z, c / 2) ∈ (cylinder C).carrier ∩ univ ×ˢ Ioo 0 1 := ⟨⟨hz, mem_univ _⟩, hq.2⟩
  have e1 : cls k (dottedCylinder C z hz) = cls k ((cylinder C).addDot (z, c / 2) hqc) :=
    cls_addDot_eq _ _ _ (notMem_empty _) (notMem_empty _)
      (joinedIn_vertical fun _ _ => ⟨hz, mem_univ _⟩)
  have e2 : cls k (V.addDot p hp) = cls k (V.addDot (z, c / 2) hq) := by
    refine cls_addDot_eq _ _ _ hp' hq0 (h.symm.trans (joinedIn_vertical fun u hu => ?_))
    rw [uIcc_of_le (by linarith)] at hu
    exact ((col z u).1 (by linarith [hu.2])).2 hz
  rw [e1, e2, comp_cls]
  refine cls_stack_eq h4 h2 (half_pos hε)
    (fun z t ht => ?_) (fun z t _ => by simp [cylinder, addDot]) (fun z t _ => Iff.rfl)
    (fun z t ht => (col z t).1 (by linarith)) ?_ ?_ h3
  · simpa [cylinder, addDot] using ((col z t).1 (by linarith)).symm
  · simp [cylinder, addDot]
  · simpa [cylinder, addDot] using by linarith

/-- **A dot from above.**  Composition with a dotted cylinder puts a dot on the component of a
point at the top. -/
theorem comp_dottedCylinder_right (V : DottedSurface C D) {z : ℂ} (hz : z ∈ D.carrier) {p : ℂ × ℝ}
    (hp : p ∈ V.carrier ∩ univ ×ˢ Ioo 0 1) (hp' : p ∉ V.dots) (h : JoinedIn V.carrier (z, 1) p) :
    comp C D D (cls k V) (cls k (dottedCylinder D z hz)) = cls k (V.addDot p hp) := by
  obtain ⟨ε, hε, col⟩ := V.exists_collar
  have small : ∀ {a : ℝ}, 0 < a → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < a := fun ha =>
    nhdsWithin_le_nhds (Iio_mem_nhds ha)
  have a₁ := (V.finite_dots.eventually_all (l := 𝓝[>] (0 : ℝ)) (p := fun p c => c < 1 - p.2)).2
    fun p hp => small (sub_pos.2 (V.dots_subset hp).2.2.2)
  have a₂ : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c := self_mem_nhdsWithin
  obtain ⟨c, h1, h2, h3, h4⟩ :=
    ((small (half_pos hε)).and ((small one_pos).and (a₁.and a₂))).exists
  have hq : (z, 1 - c / 2) ∈ V.carrier ∩ univ ×ˢ Ioo 0 1 :=
    ⟨((col z _).2 (by linarith)).2 hz, mem_univ _, by constructor <;> linarith⟩
  have hq0 : (z, 1 - c / 2) ∉ V.dots := fun h => by linarith [h3 _ h]
  have hqc : (z, 1 - c / 2) ∈ (cylinder D).carrier ∩ univ ×ˢ Ioo 0 1 := ⟨⟨hz, mem_univ _⟩, hq.2⟩
  have e1 : cls k (dottedCylinder D z hz) = cls k ((cylinder D).addDot (z, 1 - c / 2) hqc) :=
    cls_addDot_eq _ _ _ (notMem_empty _) (notMem_empty _)
      (joinedIn_vertical fun _ _ => ⟨hz, mem_univ _⟩)
  have e2 : cls k (V.addDot p hp) = cls k (V.addDot (z, 1 - c / 2) hq) := by
    refine cls_addDot_eq _ _ _ hp' hq0 (h.symm.trans (joinedIn_vertical fun u hu => ?_))
    rw [uIcc_of_ge (by linarith)] at hu
    exact ((col z u).2 (by linarith [hu.1])).2 hz
  rw [e1, e2, comp_cls]
  refine cls_stack_eq (c := 1 - c) (by linarith) (by linarith) (half_pos hε)
    (fun z t ht => Iff.rfl) (fun z t ht => (col z t).2 (by linarith)) (fun z t ht => ?_)
    (fun z t _ => by simp [cylinder, addDot]) ?_ (fun p hp => by linarith [h3 p hp]) ?_
  · simpa [cylinder, addDot] using ((col z t).2 (by linarith)).symm
  · simp [cylinder, addDot]
  · simpa [cylinder, addDot] using by linarith

/-- **A dot slides at the bottom** of a surface from one point to another one of its component. -/
theorem comp_dottedCylinder_left_congr (V : DottedSurface C D) {z w : ℂ} (hz : z ∈ C.carrier)
    (hw : w ∈ C.carrier) (h : JoinedIn V.carrier (z, 0) (w, 0)) :
    comp C C D (cls k (dottedCylinder C z hz)) (cls k V) =
      comp C C D (cls k (dottedCylinder C w hw)) (cls k V) := by
  obtain ⟨ε, hε, col⟩ := V.exists_collar
  have small : ∀ {a : ℝ}, 0 < a → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < a := fun ha =>
    nhdsWithin_le_nhds (Iio_mem_nhds ha)
  have a₁ := (V.finite_dots.eventually_all (l := 𝓝[>] (0 : ℝ)) (p := fun p c => c < p.2)).2
    fun p hp => small (V.dots_subset hp).2.2.1
  have a₂ : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c := self_mem_nhdsWithin
  obtain ⟨c, h1, h2, h3, h4⟩ := ((small hε).and ((small one_pos).and (a₁.and a₂))).exists
  have hseg : JoinedIn V.carrier (z, 0) (z, c) := joinedIn_vertical fun u hu => by
    rw [uIcc_of_le h4.le] at hu
    exact ((col z u).1 (hu.2.trans_lt h1)).2 hz
  have hp : (z, c) ∈ V.carrier ∩ univ ×ˢ Ioo 0 1 := ⟨hseg.target_mem, mem_univ _, h4, h2⟩
  have hp' : (z, c) ∉ V.dots := fun hd => (h3 _ hd).false
  rw [comp_dottedCylinder_left V hz hp hp' hseg,
    comp_dottedCylinder_left V hw hp hp' (h.symm.trans hseg)]

/-- **A dot slides at the top** of a surface from one point to another one of its component. -/
theorem comp_dottedCylinder_right_congr (V : DottedSurface C D) {z w : ℂ} (hz : z ∈ D.carrier)
    (hw : w ∈ D.carrier) (h : JoinedIn V.carrier (z, 1) (w, 1)) :
    comp C D D (cls k V) (cls k (dottedCylinder D z hz)) =
      comp C D D (cls k V) (cls k (dottedCylinder D w hw)) := by
  obtain ⟨ε, hε, col⟩ := V.exists_collar
  have small : ∀ {a : ℝ}, 0 < a → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < a := fun ha =>
    nhdsWithin_le_nhds (Iio_mem_nhds ha)
  have a₁ := (V.finite_dots.eventually_all (l := 𝓝[>] (0 : ℝ)) (p := fun p c => c < 1 - p.2)).2
    fun p hp => small (sub_pos.2 (V.dots_subset hp).2.2.2)
  have a₂ : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c := self_mem_nhdsWithin
  obtain ⟨c, h1, h2, h3, h4⟩ := ((small hε).and ((small one_pos).and (a₁.and a₂))).exists
  have hseg : JoinedIn V.carrier (z, 1) (z, 1 - c) := joinedIn_vertical fun u hu => by
    rw [uIcc_of_ge (by linarith)] at hu
    exact ((col z u).2 (by linarith [hu.1])).2 hz
  have hp : (z, 1 - c) ∈ V.carrier ∩ univ ×ˢ Ioo 0 1 :=
    ⟨hseg.target_mem, mem_univ _, by linarith, by linarith⟩
  have hp' : (z, 1 - c) ∉ V.dots := fun hd => by linarith [h3 _ hd]
  rw [comp_dottedCylinder_right V hz hp hp' hseg,
    comp_dottedCylinder_right V hw hp hp' (h.symm.trans hseg)]

end FurtherNotions.AnnularCobordism
