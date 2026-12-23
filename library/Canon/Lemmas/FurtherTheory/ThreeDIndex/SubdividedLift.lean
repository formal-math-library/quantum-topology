/-
Lifts of the tetrahedra made by a 2–3 move.
-/
import Canon.ThreeDIndex.Subordinate
import Canon.Lemmas.FurtherTheory.ThreeDIndex.BipyramidCorners
import Canon.Lemmas.SpineCalculus.Moves.TwoThreeForward

/-!
# Lifts after a 2–3 move

When a triangulation is subdivided by a 2–3 move, two lifts glued along the common triangle of the
bipyramid give lifts of the three new tetrahedra.  If the two old lifts have ideal vertices, named
by five points, then so have the new ones, with the points of their names.  The other tetrahedra
keep their lifts.

## Main results

* `FurtherTheory.exists_newLift`: the lifts of the new tetrahedra and their ideal vertices.
* `FurtherTheory.exists_oldLift`: the lifts of the other tetrahedra.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold
open Hyperbolic TuraevViro TuraevViro.GluedTetrahedra SpineCalculus
open TuraevViro.GluedTetrahedra.IndexExamples.Bipyramid

namespace FurtherTheory

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)}
  {hI : ∀ t a, T.ideal t a} (B : SpineCalculus.Bipyramid T)

/-- A point off the truncation triangles as a point of the truncated tetrahedron. -/
def closedPoint (x : puncturedTetrahedron) : IdealPiece :=
  ⟨x.1, x.2.1, fun a _ => (x.2.2 a).le⟩

/-- A lift of a kept tetrahedron after the move is one of it before the move. -/
theorem exists_oldLift (L' : (B.subdivide hI).Lift S) {t : {t : T.Tet // t ∉ Set.range B.tet}}
    (ht : L'.tet = .inl t) : ∃ L : T.Lift S, L.tet = t.1 ∧ L.map = L'.map := by
  refine ⟨⟨t.1, L'.map, fun x => ?_⟩, rfl, rfl⟩
  obtain ⟨s, f, hf⟩ := L'
  obtain rfl : s = .inl t := ht
  rw [hf]
  exact congrArg T.homeo (TwoThree.back_keep (B.patternMove hI) t (closedPoint x))

variable (hI) in
/-- The weights before the move of a point of a new tetrahedron off the truncation triangles. -/
def slidWeight (k : Fin 3) (x : puncturedTetrahedron) : {u // IsOldPoint u} :=
  ⟨unbend (TwoThree.newWeight (B.patternMove hI) k (closedPoint x)),
    isOldPoint_unbend (TwoThree.isNewPoint_newWeight _ k _)⟩

omit [ChartedSpace (EuclideanHalfSpace 3) M] in
variable (hI) in
/-- Slid points stay off the truncation triangles. -/
theorem slidWeight_lt (k : Fin 3) (x : puncturedTetrahedron) (i : Fin 5) :
    (slidWeight hI B k x).1 i < 2 / 3 := by
  refine unbend_lt_two_thirds (TwoThree.isNewPoint_newWeight _ k _) (fun i => ?_) i
  obtain rfl | ⟨a, rfl⟩ :=
    TwoThree.eq_missedNew_or_exists_newLabel (B.patternMove hI) k i
  · rw [TwoThree.newWeight_missed]
    norm_num
  · rw [TwoThree.newWeight_newLabel]
    exact x.2.2 a

variable (hI) in
/-- The point of an old tetrahedron with given slid weights. -/
def slidPiece (k : Fin 3) (j : Fin 2)
    (x : {x : puncturedTetrahedron // (slidWeight hI B k x).1 (missedOld j) = 0}) :
    puncturedTetrahedron :=
  ⟨(TwoThree.oldPiece (B.patternMove hI) j (slidWeight hI B k x.1) x.2).1,
    (TwoThree.oldPiece (B.patternMove hI) j (slidWeight hI B k x.1) x.2).2.1,
    fun _ => slidWeight_lt hI B k x.1 _⟩

omit [ChartedSpace (EuclideanHalfSpace 3) M] in
variable (hI) in
/-- The slid weights depend continuously on the point. -/
theorem continuous_slidWeight (k : Fin 3) : Continuous (slidWeight hI B k) := by
  refine (continuous_unbend.comp
    (((TwoThree.continuous_newWeight (B.patternMove hI) k).comp
      (continuous_subtype_val.subtype_mk _)).subtype_mk
      fun x => TwoThree.isNewPoint_newWeight _ k _)).subtype_mk _

/-- **The lifts of the new tetrahedra.** Two lifts glued along the common triangle, with ideal
vertices named by `w`, give a lift of each new tetrahedron, with the ideal vertices of its names;
translates of the old lifts give translates of the new one. -/
theorem exists_newLift (L : Fin 2 → T.Lift S) (hL : ∀ j, (L j).tet = B.tet j)
    (hglue : (L 0).IsGlued (B.vertex 0 0) (L 1)) {w : Fin 5 → OnePoint ℂ}
    (hw : ∀ j, (L j).HasIdealVertices fun a => w (B.label j a)) (k : Fin 3) :
    ∃ L' : (B.subdivide hI).Lift S, L'.tet = .inr k ∧
      L'.HasIdealVertices (fun a => w (Bipyramid.newName k a)) ∧
      ∀ x j (h : (slidWeight hI B k x).1 (missedOld j) = 0),
        L'.map x = (L j).map (slidPiece hI B k j ⟨x, h⟩) := by
  classical
  set m := B.patternMove hI
  set u := slidWeight hI B k
  have hor : ∀ x, (u x).1 (missedOld 0) = 0 ∨ (u x).1 (missedOld 1) = 0 := fun x =>
    (u x).2.2.2.symm
  -- the two pieces agree on the common triangle
  have hagree : ∀ x (h0 : (u x).1 (missedOld 0) = 0) (h1 : (u x).1 (missedOld 1) = 0),
      (L 1).map (slidPiece hI B k 1 ⟨x, h1⟩) = (L 0).map (slidPiece hI B k 0 ⟨x, h0⟩) := by
    intro x h0 h1
    have ha : m.oldLabel 0 (B.vertex 0 0) = 0 := B.label_vertex (by decide)
    refine hglue.2 _ _ ?_ (funext fun c => ?_)
    · show (u x).1 (m.oldLabel 0 (B.vertex 0 0)) = 0
      rw [ha]
      exact h1
    · rw [hL 0]
      obtain ⟨d, rfl⟩ := (T.gluingPerm (B.tet 0) (B.vertex 0 0)).surjective c
      show (u x).1 (m.oldLabel 1 _) = (u x).1 (m.oldLabel 0 _)
      rw [Equiv.symm_apply_apply, show B.tet 0 = m.oldTet 0 from rfl,
        TwoThree.oldLabel_gluingPerm m ha]
      split_ifs with hd
      · rw [hd, ha]
        exact h0.trans h1.symm
      · rfl
  let f : puncturedTetrahedron → Hyperbolic.UpperHalfSpace := fun x =>
    if h : (u x).1 (missedOld 0) = 0 then (L 0).map (slidPiece hI B k 0 ⟨x, h⟩)
    else (L 1).map (slidPiece hI B k 1 ⟨x, (hor x).resolve_left h⟩)
  have hf : ∀ x j (h : (u x).1 (missedOld j) = 0),
      f x = (L j).map (slidPiece hI B k j ⟨x, h⟩) := by
    intro x j h
    simp only [f]
    fin_cases j <;> split_ifs with h0
    · rfl
    · exact absurd h h0
    · exact (hagree x h0 h).symm
    · rfl
  have hcl : ∀ j, IsClosed {x | (u x).1 (missedOld j) = 0} := fun j => isClosed_eq
    ((continuous_apply _).comp (continuous_subtype_val.comp (continuous_slidWeight hI B k)))
    continuous_const
  have hcont : Continuous f := by
    have hu : (univ : Set puncturedTetrahedron) = ⋃ j, {x | (u x).1 (missedOld j) = 0} :=
      (eq_univ_of_forall fun x =>
        mem_iUnion.2 ((hor x).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩)).symm
    rw [← continuousOn_univ, hu]
    refine (locallyFinite_of_finite _).continuousOn_iUnion hcl fun j => ?_
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr ?_ fun x => (hf x.1 j x.2).symm
    refine (L j).map.continuous.comp (Continuous.subtype_mk ?_ _)
    exact continuous_pi fun a => (continuous_apply (m.oldLabel j a)).comp
      (continuous_subtype_val.comp ((continuous_slidWeight hI B k).comp continuous_subtype_val))
  have hproj : ∀ x, (S.proj (f x) : M) = (B.subdivide hI).homeo
      (Quot.mk _ ⟨.inr k, ⟨x.1, x.2.1, fun a _ => (x.2.2 a).le⟩⟩) := by
    intro x
    obtain ⟨j, h⟩ : ∃ j, (u x).1 (missedOld j) = 0 :=
      (hor x).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
    rw [hf x j h, (L j).proj_map]
    refine congrArg T.homeo (Eq.symm ?_)
    show TwoThree.back m (m.newTet k) (closedPoint x) = _
    refine ((TwoThree.back_newTet m k (closedPoint x)).trans
      (TwoThree.landOld_eq m (u x) j h)).trans ?_
    exact congrArg (Quot.mk _) (Sigma.subtype_ext (hL j).symm rfl)
  refine ⟨⟨.inr k, ⟨f, hcont⟩, hproj⟩, rfl, fun a y hy hya => ?_, fun x j h => hf x j h⟩
  -- the limit at the truncation triangle
  have hrest : ∀ b, y b ≤ 2 / 3 := fun b => by
    rcases eq_or_ne b a with rfl | hb
    · exact hya.le
    · have h := Finset.sum_le_sum_of_subset_of_nonneg (f := y) (Finset.subset_univ {a, b})
        fun c _ _ => hy.1 c
      rw [Finset.sum_pair hb.symm, hy.2, hya] at h
      linarith
  set py : IdealPiece := ⟨y, hy, fun b _ => hrest b⟩
  set uy : {u // IsOldPoint u} := ⟨unbend (TwoThree.newWeight m k py),
    isOldPoint_unbend (TwoThree.isNewPoint_newWeight _ k _)⟩
  have hi : uy.1 (m.newLabel k a) = 2 / 3 := unbend_eq_two_thirds
    (TwoThree.isNewPoint_newWeight _ k _) ((TwoThree.newWeight_newLabel m k py a).trans hya)
  set F : Filter puncturedTetrahedron := comap Subtype.val (𝓝 y)
  have hu : Tendsto u F (𝓝 uy) := by
    have hcl : Tendsto closedPoint F (𝓝 py) := tendsto_subtype_rng.2 tendsto_comap
    have hg : Continuous fun p : IdealPiece => (⟨unbend (TwoThree.newWeight m k p),
        isOldPoint_unbend (TwoThree.isNewPoint_newWeight _ k _)⟩ : {u // IsOldPoint u}) :=
      (continuous_unbend.comp ((TwoThree.continuous_newWeight m k).subtype_mk
        fun x => TwoThree.isNewPoint_newWeight _ k _)).subtype_mk _
    exact (hg.tendsto py).comp hcl
  intro U hU
  have key : ∀ j, ∀ᶠ x in F, (u x).1 (missedOld j) = 0 → f x ∈ U := by
    intro j
    by_cases hj : uy.1 (missedOld j) = 0
    swap
    · have := (((continuous_apply (missedOld j)).comp continuous_subtype_val).tendsto uy).comp hu
      exact (this.eventually_ne hj).mono fun x hx h => absurd h hx
    have hne : m.newLabel k a ≠ missedOld j := fun e => by
      rw [e, hj] at hi
      norm_num at hi
    obtain ⟨c, hc⟩ := (TwoThree.eq_missedOld_or_exists_oldLabel m j _).resolve_left hne
    set yj : Fin 4 → ℝ := (TwoThree.oldPiece m j uy hj).1
    have hlim := hw j c yj (TwoThree.oldPiece m j uy hj).2.1
      (show uy.1 (m.oldLabel j c) = 2 / 3 by rw [← hc]; exact hi)
    have hU' : U ∈ idealNhds (w (B.label j c)) := by
      rw [show B.label j c = m.newLabel k a from hc.symm]
      exact hU
    obtain ⟨V, hV, hVU⟩ := mem_comap.1 (hlim hU')
    have hpc : Continuous fun v : {u // IsOldPoint u} => fun b => v.1 (m.oldLabel j b) :=
      continuous_pi fun b => (continuous_apply _).comp continuous_subtype_val
    filter_upwards [((hpc.tendsto uy).comp hu).eventually hV] with x hx h
    rw [hf x j h]
    exact hVU hx
  show ∀ᶠ x in F, f x ∈ U
  filter_upwards [key 0, key 1] with x h0 h1
  exact (hor x).elim h0 h1

end FurtherTheory

end
