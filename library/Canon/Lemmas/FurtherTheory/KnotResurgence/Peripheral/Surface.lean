/-
The components of the truncation surface of an ideal triangulation.
-/
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.Collar
import Canon.Lemmas.SpineCalculus.CuspTorus

/-!
# The cusp tori as subsets

In an ideal triangulation the cusp tori are disjoint compact path-connected sets that make up the
truncation surface: the cusp of a truncation triangle is read off every point of it, and triangles
at glued vertices share a point of their glued sides.

## Main results

* `SpineCalculus.Peripheral.iUnion_cuspTorus`,
  `SpineCalculus.Peripheral.pairwise_disjoint_cuspTorus`.
* `SpineCalculus.Peripheral.isCompact_cuspTorus`,
  `SpineCalculus.Peripheral.isPathConnected_cuspTorus`.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra
open Finset Equiv Set Topology

namespace SpineCalculus.Peripheral

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (hI : ∀ t a, T.ideal t a)

include hI in
/-- The cusp tori make up the truncation surface. -/
theorem iUnion_cuspTorus : ⋃ h, T.cuspTorus h = T.truncationSurface := by
  ext y
  simp only [Set.mem_iUnion, mem_cuspTorus_iff]
  constructor
  · rintro ⟨h, t, p, a, hi, -, ha, rfl⟩
    exact ⟨t, a, p, hi, ha, rfl⟩
  · rintro ⟨t, a, p, -, ha, rfl⟩
    exact ⟨T.cuspAt t a, t, p, a, hI t a, rfl, ha, rfl⟩

/-- The cusps of two triangle points with one image agree. -/
theorem cuspAt_eq_of_surfaceMap_eq {p q : SurfacePoint T} (h : surfaceMap T p = surfaceMap T q) :
    T.cuspAt p.1.1 p.1.2 = T.cuspAt q.1.1 q.1.2 :=
  eq_of_surfaceMap_eq (fun p => T.cuspAt p.1.1 p.1.2)
    (fun f _ _ _ ha _ _ => Quot.sound ⟨f, rfl, ha, rfl⟩) h

include hI in
/-- A triangle lies in the torus of its cusp and in no other. -/
theorem surfaceMap_mem_cuspTorus_iff (p : SurfacePoint T) {h : T.Cusp} :
    surfaceMap T p ∈ T.cuspTorus h ↔ T.cuspAt p.1.1 p.1.2 = h := by
  rw [mem_cuspTorus_iff]
  constructor
  · rintro ⟨t, x, a, -, rfl, ha, hx⟩
    exact cuspAt_eq_of_surfaceMap_eq (q := ⟨(t, a), x.1, x.2.1, ha⟩)
      (hx.symm.trans (surfaceMap_apply (⟨(t, a), x.1, x.2.1, ha⟩ : SurfacePoint T)).symm)
  · rintro rfl
    exact ⟨p.1.1, ⟨p.2.1, trianglePoints_subset_truncated _ _ p.2.2⟩, p.1.2, hI _ _, rfl, p.2.2.2,
      (surfaceMap_apply p).symm⟩

include hI in
/-- A cusp torus is the image of the triangles at its cusp. -/
theorem cuspTorus_eq_image (h : T.Cusp) :
    T.cuspTorus h = surfaceMap T '' {p | T.cuspAt p.1.1 p.1.2 = h} := by
  refine Set.Subset.antisymm ?_
    (Set.image_subset_iff.2 fun p hp => (surfaceMap_mem_cuspTorus_iff hI p).2 hp)
  intro y hy
  obtain ⟨t, x, a, -, ha, hx, rfl⟩ := mem_cuspTorus_iff.1 hy
  exact ⟨⟨(t, a), x.1, x.2.1, hx⟩, ha, surfaceMap_apply _⟩

include hI in
/-- Cusp tori at different cusps are disjoint. -/
theorem pairwise_disjoint_cuspTorus :
    Pairwise fun h h' : T.Cusp => Disjoint (T.cuspTorus h) (T.cuspTorus h') := by
  intro h h' hne
  rw [Set.disjoint_left]
  intro y hy hy'
  rw [cuspTorus_eq_image hI] at hy
  obtain ⟨p, hp, rfl⟩ := hy
  exact hne (hp.symm.trans ((surfaceMap_mem_cuspTorus_iff hI p).1 hy'))

include hI in
/-- A cusp torus is compact. -/
theorem isCompact_cuspTorus (h : T.Cusp) : IsCompact (T.cuspTorus h) := by
  rw [cuspTorus_eq_image hI]
  refine (IsClosed.isCompact ?_).image (surfaceMap T).continuous
  rw [isClosed_sigma_iff]
  intro z
  by_cases hz : T.cuspAt z.1 z.2 = h
  · rw [show Sigma.mk z ⁻¹' {p : SurfacePoint T | T.cuspAt p.1.1 p.1.2 = h} = Set.univ from
      Set.eq_univ_of_forall fun _ => hz]
    exact isClosed_univ
  · rw [show Sigma.mk z ⁻¹' {p : SurfacePoint T | T.cuspAt p.1.1 p.1.2 = h} = ∅ from
      Set.eq_empty_of_forall_notMem fun _ hp => hz hp]
    exact isClosed_empty

include hI in
/-- A cusp torus is closed. -/
theorem isClosed_cuspTorus (h : T.Cusp) : IsClosed (T.cuspTorus h) :=
  have := t2Space T
  (isCompact_cuspTorus hI h).isClosed

/-- The middle of the side opposite to `b` of the triangle at `a`. -/
def sideMiddle (a b : Fin 4) : Fin 4 → ℝ :=
  fun c => if c = a then 2 / 3 else if c = b then 0 else 1 / 6

/-- The middle of a side lies in the triangle. -/
theorem sideMiddle_mem {a b : Fin 4} (h : b ≠ a) : sideMiddle a b ∈ trianglePoints a := by
  refine ⟨⟨fun c => ?_, ?_⟩, by simp [sideMiddle]⟩
  · simp only [sideMiddle]
    split_ifs <;> norm_num
  · fin_cases a <;> fin_cases b <;>
      simp [sideMiddle, Fin.sum_univ_four] at h ⊢ <;> norm_num

include hI in
/-- A cusp torus is path connected. -/
theorem isPathConnected_cuspTorus (h : T.Cusp) : IsPathConnected (T.cuspTorus h) := by
  obtain ⟨⟨t, a⟩, rfl⟩ := Quot.exists_rep h
  let A := T.cuspTorus (Quot.mk T.VertexStep (t, a))
  have htri : ∀ z : T.Tet × Fin 4, Quot.mk T.VertexStep z = Quot.mk T.VertexStep (t, a) →
      ∀ x y : trianglePoints z.2, JoinedIn A (surfaceMap T ⟨z, x⟩) (surfaceMap T ⟨z, y⟩) := by
    intro z hz x y
    have : PathConnectedSpace (trianglePoints z.2) := isPathConnected_iff_pathConnectedSpace.1
      ((convex_trianglePoints z.2).isPathConnected ⟨_, x.2⟩)
    obtain ⟨γ⟩ := PathConnectedSpace.joined x y
    refine ⟨γ.map ((surfaceMap T).continuous.comp continuous_sigmaMk), fun s => ?_⟩
    exact (surfaceMap_mem_cuspTorus_iff hI ⟨z, γ s⟩).2 hz
  have key : ∀ z z' : T.Tet × Fin 4, Relation.EqvGen T.VertexStep z z' →
      Quot.mk T.VertexStep z = Quot.mk T.VertexStep (t, a) → ∀ x y,
        JoinedIn A (surfaceMap T ⟨z, x⟩) (surfaceMap T ⟨z', y⟩) := by
    intro z z' hzz'
    induction hzz' with
    | rel z z' hs =>
      intro hz x y
      obtain ⟨t₁, a₁⟩ := z
      obtain ⟨f, ht, ha, rfl⟩ := id hs
      dsimp only at ht ha
      subst ht
      let x₀ : trianglePoints a₁ := ⟨_, sideMiddle_mem (Ne.symm ha)⟩
      let y₀ : trianglePoints (T.perm f a₁) :=
        ⟨x₀.1 ∘ (T.perm f).symm, by
          refine ⟨⟨fun c => x₀.2.1.1 _, ?_⟩, by simpa using x₀.2.2⟩
          rw [show (∑ c, (x₀.1 ∘ (T.perm f).symm) c) = _ from Equiv.sum_comp (T.perm f).symm x₀.1]
          exact x₀.2.1.2⟩
      have hmid := surfaceMap_glue f a₁ x₀ y₀ (by simp [x₀, sideMiddle, Ne.symm ha]) rfl
      refine (htri _ hz x x₀).trans ?_
      rw [hmid]
      exact htri _ ((Quot.sound hs).symm.trans hz) y₀ y
    | refl z => exact fun hz x y => htri z hz x y
    | symm z z' hs ih =>
      exact fun hz x y => (ih ((Quot.eqvGen_sound hs).trans hz) y x).symm
    | trans z z' z'' hs _ ih ih' =>
      intro hz x y
      obtain ⟨c, hc⟩ : ∃ c : Fin 4, c ≠ z'.2 := exists_ne _
      exact (ih hz x ⟨_, sideMiddle_mem hc⟩).trans
        (ih' ((Quot.eqvGen_sound hs).symm.trans hz) ⟨_, sideMiddle_mem hc⟩ y)
  obtain ⟨c, hc⟩ : ∃ c : Fin 4, c ≠ a := exists_ne _
  refine ⟨surfaceMap T ⟨(t, a), ⟨_, sideMiddle_mem hc⟩⟩,
    (surfaceMap_mem_cuspTorus_iff hI _).2 rfl, fun {y} hy => ?_⟩
  obtain ⟨p, hp, rfl⟩ := (cuspTorus_eq_image hI _).subset hy
  exact key (t, a) p.1 (Quot.eqvGen_exact hp.symm) rfl _ p.2

end SpineCalculus.Peripheral

end
