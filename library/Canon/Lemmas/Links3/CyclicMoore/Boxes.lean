/-
The Moore space of the integers as the sphere made of a box.
-/
import Canon.Lemmas.BoxMap.WedgeSuspension
import Canon.Lemmas.Links3.CyclicMoore.Cells
import Canon.Lemmas.Topology.WedgeWellPointed

/-!
# Wedges of spheres as wedges of Moore spaces

For `m = 0` the Moore space of `ℤ / m` is the disc with its boundary collapsed, and so the sphere
of dimension two made of a box.  A finite wedge of these spaces is a wedge of spheres
`BoxMap.Wedge`.

## Main results

* `Published3.CyclicMoore.exists_homeomorph_wedge`: the homeomorphism of the wedges.
-/

open Metric Set Topology Function Canon.CubeBall
open scoped unitInterval

noncomputable section

namespace Published3.CyclicMoore

/-- The disc as a box. -/
def toBox : C(closedBall (0 : ℂ) 1, Fin 2 → I) :=
  ⟨fun z j => projIcc 0 1 zero_le_one ((cubeToDisc.symm z j + 1) / 2), by fun_prop⟩

theorem abs_symm_le (z : closedBall (0 : ℂ) 1) (j : Fin 2) : |cubeToDisc.symm z j| ≤ 1 := by
  refine (norm_le_pi_norm (cubeToDisc.symm (z : ℂ)) j).trans ?_
  rw [← norm_cubeToDisc, Homeomorph.apply_symm_apply]
  exact mem_closedBall_zero_iff.1 z.2

theorem coe_toBox (z : closedBall (0 : ℂ) 1) (j : Fin 2) :
    (toBox z j : ℝ) = (cubeToDisc.symm z j + 1) / 2 := by
  have h := abs_le.1 (abs_symm_le z j)
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one
    (⟨by linarith [h.1], by linarith [h.2]⟩ : (cubeToDisc.symm z j + 1) / 2 ∈ Icc (0 : ℝ) 1))

theorem toBox_injective : Injective toBox := fun u v h => by
  refine Subtype.ext (cubeToDisc.symm.injective (funext fun j => ?_))
  have hj := congrArg (fun p : Fin 2 → I => (p j : ℝ)) h
  simp only [coe_toBox] at hj
  linarith

theorem toBox_surjective : Surjective toBox := fun p => by
  have hp : ‖(fun j => 2 * (p j : ℝ) - 1 : Fin 2 → ℝ)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(p j).2.1, (p j).2.2]
  refine ⟨⟨cubeToDisc fun j => 2 * (p j : ℝ) - 1, ?_⟩, funext fun j => Subtype.ext ?_⟩
  · rw [mem_closedBall_zero_iff, norm_cubeToDisc]
    exact hp
  · rw [coe_toBox, Homeomorph.symm_apply_apply]
    ring

/-- The boundary of the disc is the boundary of the box. -/
theorem exists_toBox_iff (z : closedBall (0 : ℂ) 1) :
    (∃ j, toBox z j = 0 ∨ toBox z j = 1) ↔ ‖(z : ℂ)‖ = 1 := by
  have hz : ‖(z : ℂ)‖ = ‖cubeToDisc.symm (z : ℂ)‖ := by
    rw [← norm_cubeToDisc, Homeomorph.apply_symm_apply]
  have key : ∀ j, (toBox z j = 0 ∨ toBox z j = 1) ↔ |cubeToDisc.symm (z : ℂ) j| = 1 := fun j => by
    rw [Subtype.ext_iff, Subtype.ext_iff, coe_toBox, abs_eq zero_le_one, or_comm]
    change _ = (1 : ℝ) ∨ _ = (0 : ℝ) ↔ _
    constructor
    · rintro (h | h)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
  simp only [key, hz]
  constructor
  · rintro ⟨j, hj⟩
    exact le_antisymm (hz ▸ mem_closedBall_zero_iff.1 z.2)
      (hj.ge.trans (norm_le_pi_norm (cubeToDisc.symm (z : ℂ)) j))
  · intro h
    by_contra hne
    push Not at hne
    have : ‖cubeToDisc.symm (z : ℂ)‖ < 1 := (pi_norm_lt_iff one_pos).2 fun j =>
      lt_of_le_of_ne (abs_symm_le z j) (hne j)
    exact this.ne h

variable {J : Type} (j : J)

/-- The map of the disc with its boundary collapsed to a sphere of the wedge. -/
def toWedge : C(Space 0, BoxMap.Wedge J 2) :=
  ⟨Quotient.lift (fun z => BoxMap.Wedge.mk j (toBox z)) (by
      rintro u v (rfl | ⟨hu, hv, -⟩)
      · rfl
      · exact (BoxMap.Wedge.mk_eq_mk_iff _ _ _ _).2
          (Or.inr ⟨(exists_toBox_iff u).2 hu, (exists_toBox_iff v).2 hv⟩)),
    Continuous.quotient_lift (continuous_quot_mk.comp (continuous_inl.comp
      (continuous_sigmaMk.comp toBox.continuous))) _⟩

theorem toWedge_proj (z : closedBall (0 : ℂ) 1) :
    toWedge j (proj 0 z) = BoxMap.Wedge.mk j (toBox z) := rfl

theorem toWedge_eq_base_iff (x : Space 0) :
    toWedge j x = BoxMap.Wedge.base ↔ x = (cyclicMooreSpace 0).pt := by
  obtain ⟨z, rfl⟩ := proj_surjective 0 x
  rw [toWedge_proj, BoxMap.Wedge.mk_eq_base_iff, exists_toBox_iff]
  refine Iff.trans ?_ (proj_eq_iff 0 (u := z) (v := ⟨1, by simp⟩)).symm
  constructor
  · exact fun h => Or.inr ⟨h, norm_one, rfl⟩
  · rintro (rfl | h)
    · exact norm_one
    · exact h.1

theorem toWedge_eq_iff {i j : J} {x y : Space 0} (h : toWedge i x = toWedge j y) :
    (i = j ∧ x = y) ∨ (x = (cyclicMooreSpace 0).pt ∧ y = (cyclicMooreSpace 0).pt) := by
  by_cases hx : x = (cyclicMooreSpace 0).pt
  · exact Or.inr ⟨hx, (toWedge_eq_base_iff j y).1 (h ▸ (toWedge_eq_base_iff i x).2 hx)⟩
  · obtain ⟨u, rfl⟩ := proj_surjective 0 x
    obtain ⟨v, rfl⟩ := proj_surjective 0 y
    rw [← toWedge_eq_base_iff i, toWedge_proj, BoxMap.Wedge.mk_eq_base_iff] at hx
    rw [toWedge_proj, toWedge_proj, BoxMap.Wedge.mk_eq_mk_iff] at h
    rcases h with ⟨rfl, h⟩ | ⟨h, -⟩
    · exact Or.inl ⟨rfl, congrArg (proj 0) (toBox_injective h)⟩
    · exact absurd h hx

/-- A finite wedge of the Moore spaces for `m = 0` is a wedge of spheres made of boxes. -/
theorem exists_homeomorph_wedge (J : Type) [Finite J] :
    ∃ e : (PointedTopCat.iWedge fun _ : J => cyclicMooreSpace 0).right ≃ₜ BoxMap.Wedge J 2,
      e (PointedTopCat.iWedge fun _ : J => cyclicMooreSpace 0).pt = BoxMap.Wedge.base := by
  have : T2Space (BoxMap.Wedge J 2) :=
    T2Space.of_injective_continuous BoxMap.Wedge.coord_injective BoxMap.Wedge.continuous_coord
  let X : J → PointedTopCat.{0} := fun _ => cyclicMooreSpace 0
  have : CompactSpace (PUnit.{1} ⊕ Σ j, (X j).right) :=
    inferInstanceAs (CompactSpace (PUnit.{1} ⊕ Σ _ : J, Space 0))
  have : CompactSpace (PointedTopCat.iWedge X).right :=
    (PointedTopCat.isQuotientMap_wedgeProj X).surjective.compactSpace
      (PointedTopCat.wedgeProj X).continuous
  let g : PUnit.{1} ⊕ (Σ j, (X j).right) → BoxMap.Wedge J 2 :=
    Sum.elim (fun _ => BoxMap.Wedge.base) fun p => toWedge p.1 p.2
  have hg : Continuous g :=
    continuous_sum_dom.2 ⟨continuous_const, continuous_sigma fun j => (toWedge j).continuous⟩
  have hbase : ∀ a, g a = BoxMap.Wedge.base → a ∈ PointedTopCat.wedgeCollapsed X := by
    rintro (⟨⟩ | ⟨j, x⟩) h
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, (toWedge_eq_base_iff j x).1 h, rfl⟩
  let f : (PointedTopCat.iWedge X).right → BoxMap.Wedge J 2 :=
    Quot.lift g (by
      rintro _ _ ⟨rfl, j, rfl⟩
      exact ((toWedge_eq_base_iff j _).2 rfl).symm)
  have hf : Bijective f := by
    constructor
    · intro p q h
      obtain ⟨a, rfl⟩ := (PointedTopCat.isQuotientMap_wedgeProj X).surjective p
      obtain ⟨b, rfl⟩ := (PointedTopCat.isQuotientMap_wedgeProj X).surjective q
      have h' : g a = g b := h
      rw [PointedTopCat.wedgeProj_eq_iff]
      by_cases ha : g a = BoxMap.Wedge.base
      · exact Or.inr ⟨hbase a ha, hbase b (h' ▸ ha)⟩
      · refine Or.inl ?_
        rcases a with ⟨⟩ | ⟨i, x⟩
        · exact absurd rfl ha
        · rcases b with ⟨⟩ | ⟨j, y⟩
          · exact absurd h' ha
          · rcases toWedge_eq_iff h' with ⟨rfl, rfl⟩ | ⟨hx, -⟩
            · rfl
            · exact absurd ((toWedge_eq_base_iff i x).2 hx) ha
    · intro z
      induction z using BoxMap.Wedge.ind with
      | hmk j p =>
        obtain ⟨z, rfl⟩ := toBox_surjective p
        exact ⟨Quot.mk _ (Sum.inr ⟨j, proj 0 z⟩), rfl⟩
      | hbase => exact ⟨(PointedTopCat.iWedge X).pt, rfl⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    (continuous_quot_lift _ hg), rfl⟩

end Published3.CyclicMoore

end
