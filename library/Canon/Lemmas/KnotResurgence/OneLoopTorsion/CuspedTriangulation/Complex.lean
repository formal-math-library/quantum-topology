/-
A simplicial triangulation of the space of a gluing of truncated tetrahedra.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.CuspedTriangulation.Weights
import Canon.Lemmas.ThreeDIndex.Gluing
import Canon.Lemmas.Triangulation.Realization
import Canon.Torsion.Adjoint
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# A simplicial triangulation of a gluing of truncated tetrahedra

A flag is a tetrahedron with an ordering of its vertices; it carries a chamber, and the chamber is
a prism (`CuspedTriangulation.toCoords`).  A vertex of the subdivision is a label and a class of
flags under the exchanges that avoid the label, and the simplices are the chains of labels at one
flag.  The weights of a point do not depend on the flag whose chamber contains it, and they
determine the point, so they triangulate the space when all vertices are cut off.

* `CuspedTriangulation.cornerPoint`: the point with given coordinates in the chamber of a flag.
* `CuspedTriangulation.weightMap`: the weights of a point at the vertices.
* `cuspedTriangulation`: the triangulation.
* `CuspedTriangulation.mem_carrier_iff`: closed simplices by weights.
-/

noncomputable section

open Equiv Finset Set Topology

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

namespace CuspedTriangulation

/-- A flag: a tetrahedron and an ordering of its vertices. -/
abbrev Flag : Type := T.Tet × Perm (Fin 4)

/-- The flag across one side of a chamber. -/
def flagStep (a : Fin 4) (x : Flag T) : Flag T :=
  if a = 3 then ((T.neighbourSide x.1 (x.2 3)).1, T.gluingPerm x.1 (x.2 3) * x.2)
  else (x.1, x.2 * swap a (a + 1))

theorem flagStep_flagStep (a : Fin 4) (x : Flag T) : flagStep T a (flagStep T a x) = x := by
  by_cases ha : a = 3
  · subst ha
    simp only [flagStep, if_pos, Perm.mul_apply, T.gluingPerm_apply_self,
      T.neighbourSide_neighbourSide, T.gluingPerm_neighbourSide]
    refine Prod.ext rfl ?_
    ext i
    simp
  · simp [flagStep, ha, mul_assoc]

/-- The vertices of the subdivision: a label and the flags through it. -/
abbrev SubVertex : Type :=
  Σ l : Label, Quot fun x y : Flag T => ∃ a, Avoids a l ∧ flagStep T a x = y

/-- The vertex with a label at a flag. -/
def vertexOf (l : Label) (x : Flag T) : SubVertex T := ⟨l, Quot.mk _ x⟩

theorem vertexOf_flagStep {a : Fin 4} {l : Label} (ha : Avoids a l) (x : Flag T) :
    vertexOf T l (flagStep T a x) = vertexOf T l x :=
  congrArg (Sigma.mk l) (Quot.sound ⟨a, ha, rfl⟩).symm

instance : Finite (Flag T) := inferInstanceAs (Finite (T.Tet × Perm (Fin 4)))

instance : Finite (SubVertex T) := inferInstanceAs (Finite (Σ _ : Label, Quot _))

instance : Fintype (SubVertex T) := Fintype.ofFinite _

/-- The barycentric coordinates in its tetrahedron of a point of the chamber of an ordering. -/
theorem ofCoords_comp_mem (π : Perm (Fin 4)) {c : Coords} (hc : c ∈ prism) (I : Fin 4 → Prop) :
    ofCoords c ∘ π.symm ∈ truncatedTetrahedron I := by
  obtain ⟨⟨hn, hs⟩, ha, h0⟩ := ofCoords_mem hc
  exact ⟨⟨fun b => hn _, (Equiv.sum_comp π.symm (ofCoords c)).trans hs⟩,
    fun b _ => (ha (Fin.zero_le _)).trans h0⟩

/-- The point with given coordinates in the chamber of a flag. -/
def cornerPoint (x : Flag T) (c : prism) : M :=
  T.homeo (Quot.mk _ ⟨x.1, ⟨ofCoords c.1 ∘ x.2.symm, ofCoords_comp_mem x.2 c.2 _⟩⟩)

variable {T}

/-- Points of tetrahedra are equal in the space when their tetrahedra and coordinates are. -/
theorem homeo_mk_congr {t t' : T.Tet} (ht : t = t') {p : truncatedTetrahedron (T.ideal t)}
    {p' : truncatedTetrahedron (T.ideal t')} (hp : (p : Fin 4 → ℝ) = p') :
    T.homeo (Quot.mk _ ⟨t, p⟩) = T.homeo (Quot.mk _ ⟨t', p'⟩) := by
  subst ht
  rw [Subtype.ext hp]

/-- A point on a side is glued to its image in the neighbour. -/
theorem homeo_mk_glue {t t' : T.Tet} {a : Fin 4} {p : truncatedTetrahedron (T.ideal t)}
    {p' : truncatedTetrahedron (T.ideal t')} (ha : (p : Fin 4 → ℝ) a = 0)
    (ht : t' = (T.neighbourSide t a).1)
    (hp : (p' : Fin 4 → ℝ) = (p : Fin 4 → ℝ) ∘ (T.gluingPerm t a).symm) :
    T.homeo (Quot.mk _ ⟨t, p⟩) = T.homeo (Quot.mk _ ⟨t', p'⟩) := by
  obtain ⟨f, b, hf⟩ := T.exists_side_eq (t, a)
  obtain ⟨rfl, rfl⟩ : (T.side (f, b)).1 = t ∧ (T.side (f, b)).2 = a := by simp [hf]
  refine congrArg T.homeo ?_
  cases b
  · rw [T.neighbourSide_side_false] at ht
    rw [T.gluingPerm_side_false] at hp
    exact Quot.sound ⟨f, rfl, ha, ht, hp⟩
  · rw [T.neighbourSide_side_true] at ht
    rw [T.gluingPerm_side_true, symm_symm] at hp
    refine (Quot.sound ⟨f, ht, ?_, rfl, ?_⟩).symm
    · rw [show ((⟨t', p'⟩ : Σ t, truncatedTetrahedron (T.ideal t)).2 : Fin 4 → ℝ) = p' from rfl, hp,
        Function.comp_apply, T.perm_apex]
      exact ha
    · rw [show ((⟨t', p'⟩ : Σ t, truncatedTetrahedron (T.ideal t)).2 : Fin 4 → ℝ) = p' from rfl, hp]
      funext i
      simp

variable (T)

/-- An exchange that fixes the coordinates fixes the point. -/
theorem cornerPoint_flagStep {a : Fin 4} {c : prism} (ha : Fixes a c.1) (x : Flag T) :
    cornerPoint T (flagStep T a x) c = cornerPoint T x c := by
  have h := ofCoords_eq_succ c.2 a ha
  by_cases ha3 : a = 3
  · subst ha3
    rw [if_pos rfl] at h
    exact (homeo_mk_glue (a := x.2 3) (by simpa using h) rfl
      (by funext i; simp [flagStep, Perm.mul_def])).symm
  · rw [if_neg ha3] at h
    refine homeo_mk_congr (by simp [flagStep, ha3]) ?_
    funext i
    simp only [Function.comp_apply]
    rw [show (flagStep T a x).2.symm i = swap a (a + 1) (x.2.symm i) by
      simp [flagStep, ha3, Perm.mul_def]]
    rcases eq_or_ne (x.2.symm i) a with e | e
    · rw [e, swap_apply_left, h]
    rcases eq_or_ne (x.2.symm i) (a + 1) with e' | e'
    · rw [e', swap_apply_right, h]
    · rw [swap_apply_of_ne_of_ne e e']

open Classical in
/-- The weights at the vertices of a point given by a flag and coordinates. -/
def chart (x : Flag T) (c : Coords) (v : SubVertex T) : ℝ :=
  if vertexOf T v.1 x = v then weight c v.1 else 0

theorem chart_vertexOf (x : Flag T) (c : Coords) (l : Label) :
    chart T x c (vertexOf T l x) = weight c l :=
  if_pos rfl

theorem chart_flagStep {a : Fin 4} {c : Coords} (hc : c ∈ prism) (ha : Fixes a c) (x : Flag T) :
    chart T (flagStep T a x) c = chart T x c := by
  funext v
  by_cases hv : Avoids a v.1
  · simp only [chart]
    rw [vertexOf_flagStep T hv x]
  · simp [chart, weight_eq_zero hc a ha _ hv]

theorem chart_nonneg (x : Flag T) {c : Coords} (hc : c ∈ prism) (v : SubVertex T) :
    0 ≤ chart T x c v := by
  unfold chart
  split_ifs
  exacts [(weight_spec hc).1 _, le_rfl]

open Classical in
theorem sum_ite_vertexOf (x : Flag T) (w : Label → ℝ) :
    ∑ v, (if vertexOf T v.1 x = v then w v.1 else 0) = ∑ l, w l := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_nbij' (fun v => v.1) (fun l => vertexOf T l x) (by simp)
    (fun l _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) (fun v hv => ?_) (fun l _ => rfl)
    fun v _ => rfl
  exact (Finset.mem_filter.1 hv).2

/-- Equal weights come from equal points. -/
theorem cornerPoint_eq_of_chart_eq {x x' : Flag T} {c c' : prism}
    (h : chart T x c.1 = chart T x' c'.1) : cornerPoint T x c = cornerPoint T x' c' := by
  classical
  have h1 : ∀ l, weight c.1 l ≤ weight c'.1 l ∧ (weight c.1 l ≠ 0 →
      vertexOf T l x' = vertexOf T l x) := fun l => by
    have := congrFun h (vertexOf T l x)
    rw [chart_vertexOf] at this
    simp only [chart] at this
    split_ifs at this with hv
    · exact ⟨this.le, fun _ => hv⟩
    · exact ⟨this ▸ (weight_spec c'.2).1 l, fun h => absurd this h⟩
  have h2 : ∀ l, weight c'.1 l ≤ weight c.1 l := fun l => by
    have := congrFun h (vertexOf T l x')
    rw [chart_vertexOf] at this
    rw [← this]
    simp only [chart]
    split_ifs
    exacts [le_rfl, (weight_spec c.2).1 l]
  have hw : weight c.1 = weight c'.1 := funext fun l => le_antisymm (h1 l).1 (h2 l)
  obtain ⟨-, -, hq, hs, -⟩ := weight_spec c.2
  obtain ⟨-, -, hq', hs', -⟩ := weight_spec c'.2
  obtain rfl : c = c' := Subtype.ext (Prod.ext (by rw [← hq, hw, hq']) (by rw [← hs, hw, hs']))
  obtain ⟨l, hl, hmax⟩ := exists_greatest c.2
  have hqv : Quot.mk (fun y z : Flag T => ∃ a, Avoids a l ∧ flagStep T a y = z) x = Quot.mk _ x' :=
    eq_of_heq (Sigma.mk.inj ((h1 l).2 hl).symm).2
  have key : ∀ y z : Flag T, Relation.EqvGen
      (fun y z : Flag T => ∃ a, Avoids a l ∧ flagStep T a y = z) y z →
      cornerPoint T y c = cornerPoint T z c := by
    intro y z hyz
    induction hyz with
    | rel y z hyz =>
      obtain ⟨a, ha, rfl⟩ := hyz
      exact (cornerPoint_flagStep T
        (fixes_of_avoids c.2 a fun l' hl' => Avoids.mono (hmax l' hl') ha) y).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact key x x' (Quot.eqvGen_exact hqv)

/-- Short words in the exchanges of consecutive positions. -/
def sortWords : List (List (Fin 4)) :=
  [[], [0]].flatMap fun u => [[], [1], [1, 0]].flatMap fun v =>
    [[], [2], [2, 1], [2, 1, 0]].map fun w => u ++ v ++ w

theorem exists_sortWord (σ : Perm (Fin 4)) : ∃ w ∈ sortWords,
    (w.map fun a => swap a (a + 1)).prod = σ ∧ ∀ a ∈ w, a ≠ 3 ∧ ∃ i, i ≤ a ∧ a < σ i :=
  (by decide +kernel : ∀ σ : Perm (Fin 4), ∃ w ∈ sortWords,
    (w.map fun a => swap a (a + 1)).prod = σ ∧ ∀ a ∈ w, a ≠ 3 ∧ ∃ i, i ≤ a ∧ a < σ i) σ

/-- The weights of a point of a tetrahedron, read in the chamber of an ordering. -/
theorem chart_toCoords_eq (t : T.Tet) {p : Fin 4 → ℝ} {π π' : Perm (Fin 4)}
    (h : p ∘ π ∈ chamber) (h' : p ∘ π' ∈ chamber) :
    chart T (t, π) (toCoords (p ∘ π)) = chart T (t, π') (toCoords (p ∘ π')) := by
  have hy : p ∘ π' = p ∘ π := Tuple.unique_antitone h'.2.1 h.2.1
  rw [hy]
  obtain ⟨w, -, hw, hmove⟩ := exists_sortWord (π⁻¹ * π')
  have hfix : ∀ a ∈ w, a ≠ 3 ∧ Fixes a (toCoords (p ∘ π)) := fun a ha => by
    obtain ⟨ha3, i, hi, hi'⟩ := hmove a ha
    refine ⟨ha3, fixes_toCoords h a ?_⟩
    rw [if_neg ha3]
    have e : (p ∘ π) ((π⁻¹ * π') i) = (p ∘ π) i := by
      have := congrFun hy i
      simpa using this
    have ha1 : a ≤ a + 1 := (by decide : ∀ a : Fin 4, a ≠ 3 → a ≤ a + 1) a ha3
    have ha2 : a + 1 ≤ (π⁻¹ * π') i :=
      (by decide : ∀ a b : Fin 4, a < b → a + 1 ≤ b) a _ hi'
    have := h.2.1 hi
    have := h.2.1 ha1
    have := h.2.1 ha2
    linarith
  have hπ : π' = π * (w.map fun a => swap a (a + 1)).prod := by rw [hw, mul_inv_cancel_left]
  rw [hπ]
  clear hπ hw hmove
  induction w generalizing π with
  | nil => simp
  | cons a w ih =>
    obtain ⟨ha3, ha⟩ := hfix a (by simp)
    have e : p ∘ (π * swap a (a + 1) : Perm (Fin 4)) = p ∘ π := by
      have := ofCoords_eq_succ (toCoords_mem h) a ha
      rw [ofCoords_toCoords h, if_neg ha3] at this
      funext i
      simp only [Function.comp_apply, Perm.mul_apply] at this ⊢
      rcases eq_or_ne i a with rfl | hia
      · rw [swap_apply_left, this]
      rcases eq_or_ne i (a + 1) with rfl | hia'
      · rw [swap_apply_right, this]
      · rw [swap_apply_of_ne_of_ne hia hia']
    have hstep := chart_flagStep T (toCoords_mem h) ha (t, π)
    rw [flagStep, if_neg ha3] at hstep
    rw [← hstep, List.map_cons, List.prod_cons, ← mul_assoc]
    have := ih (π := π * swap a (a + 1)) (by rw [e]; exact h) (by rw [e]; exact hy)
      fun b hb => by rw [e]; exact hfix b (List.mem_cons_of_mem _ hb)
    rwa [e] at this

/-- An ordering in whose chamber a point lies. -/
def sortPerm (p : Fin 4 → ℝ) : Perm (Fin 4) := Tuple.sort fun i => -p i

theorem comp_sortPerm_mem {I : Fin 4 → Prop} (hI : ∀ a, I a) {p : Fin 4 → ℝ}
    (hp : p ∈ truncatedTetrahedron I) : p ∘ sortPerm p ∈ chamber :=
  ⟨⟨fun _ => hp.1.1 _, (Equiv.sum_comp (sortPerm p) p).trans hp.1.2⟩,
    fun _ _ h => neg_le_neg_iff.1 (Tuple.monotone_sort (fun j => -p j) h), hp.2 _ (hI _)⟩

variable (hI : ∀ t a, T.ideal t a)

/-- The weights of a point of a truncated tetrahedron. -/
def pieceWeight (p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)) : SubVertex T → ℝ :=
  chart T (p.1, sortPerm p.2) (toCoords ((p.2 : Fin 4 → ℝ) ∘ sortPerm p.2))

include hI in
theorem pieceWeight_eq (p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)) {π : Perm (Fin 4)}
    (h : (p.2 : Fin 4 → ℝ) ∘ π ∈ chamber) :
    pieceWeight T p = chart T (p.1, π) (toCoords ((p.2 : Fin 4 → ℝ) ∘ π)) :=
  chart_toCoords_eq T p.1 (comp_sortPerm_mem (hI p.1) p.2.2) h

include hI in
theorem pieceWeight_glue {p q : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)}
    (h : GlueStep T.side T.perm T.ideal p q) : pieceWeight T p = pieceWeight T q := by
  obtain ⟨f, hp, hpa, hq, hy⟩ := h
  set a := (T.side (f, false)).2
  set σ := sortPerm p.2
  have hσ := comp_sortPerm_mem (hI p.1) p.2.2
  set π := σ * swap (σ⁻¹ a) 3
  have e : (p.2 : Fin 4 → ℝ) ∘ π = (p.2 : Fin 4 → ℝ) ∘ σ := by
    have h3 : (p.2 : Fin 4 → ℝ) (σ 3) = 0 := by
      refine le_antisymm ?_ (p.2.2.1.1 _)
      have := hσ.2.1 (Fin.le_last (σ⁻¹ a))
      rw [Function.comp_apply, Function.comp_apply, show σ (σ⁻¹ a) = a by simp, hpa] at this
      exact this
    funext i
    simp only [π, Function.comp_apply, Perm.mul_apply]
    rcases eq_or_ne i (σ⁻¹ a) with rfl | hi
    · rw [swap_apply_left, h3]; simpa using hpa.symm
    rcases eq_or_ne i 3 with rfl | hi'
    · rw [swap_apply_right, h3]; simpa using hpa
    · rw [swap_apply_of_ne_of_ne hi hi']
  have hπ : (p.2 : Fin 4 → ℝ) ∘ π ∈ chamber := e ▸ hσ
  have hπ3 : π 3 = a := by simp [π]
  have hfix : Fixes 3 (toCoords ((p.2 : Fin 4 → ℝ) ∘ π)) :=
    fixes_toCoords hπ 3 (by simp [hπ3, hpa])
  have hstep : flagStep T 3 (p.1, π) = (q.1, T.perm f * π) := by
    simp only [flagStep, if_pos, hπ3, hp, a, T.neighbourSide_side_false, T.gluingPerm_side_false]
    rw [hq]
  have eq' : (q.2 : Fin 4 → ℝ) ∘ (T.perm f * π : Perm (Fin 4)) = (p.2 : Fin 4 → ℝ) ∘ π := by
    rw [hy]
    funext i
    simp
  rw [pieceWeight_eq T hI p hπ, pieceWeight_eq T hI q (π := T.perm f * π) (by rw [eq']; exact hπ),
    eq', ← hstep, chart_flagStep T (toCoords_mem hπ) hfix]

/-- The weights of a point at the vertices of the subdivision. -/
def weightMap (y : M) : SubVertex T → ℝ :=
  Quot.lift (pieceWeight T) (fun _ _ h => pieceWeight_glue T hI h) (T.homeo.symm y)

theorem weightMap_cornerPoint (x : Flag T) (c : prism) :
    weightMap T hI (cornerPoint T x c) = chart T x c.1 := by
  unfold weightMap cornerPoint
  erw [Homeomorph.symm_apply_apply]
  have e : (ofCoords c.1 ∘ x.2.symm) ∘ x.2 = ofCoords c.1 := by funext i; simp
  show pieceWeight T ⟨x.1, ⟨ofCoords c.1 ∘ x.2.symm, ofCoords_comp_mem x.2 c.2 _⟩⟩ = _
  rw [pieceWeight_eq T hI _ (π := x.2) (by rw [e]; exact ofCoords_mem c.2), e,
    toCoords_ofCoords c.2]

include hI in
theorem exists_cornerPoint (y : M) : ∃ x c, cornerPoint T x c = y := by
  obtain ⟨⟨t, p⟩, hp⟩ := Quot.exists_rep (T.homeo.symm y)
  have h := comp_sortPerm_mem (hI t) p.2
  refine ⟨(t, sortPerm p), ⟨_, toCoords_mem h⟩, ?_⟩
  rw [← T.homeo.apply_symm_apply y, ← hp]
  refine homeo_mk_congr rfl ?_
  funext i
  show ofCoords (toCoords _) ((sortPerm (p : Fin 4 → ℝ)).symm i) = _
  rw [ofCoords_toCoords h]
  simp

theorem weightMap_injective : Function.Injective (weightMap T hI) := by
  intro y y' h
  obtain ⟨x, c, rfl⟩ := exists_cornerPoint T hI y
  obtain ⟨x', c', rfl⟩ := exists_cornerPoint T hI y'
  rw [weightMap_cornerPoint, weightMap_cornerPoint] at h
  exact cornerPoint_eq_of_chart_eq T h

theorem continuous_weightMap : Continuous (weightMap T hI) := by
  refine (continuous_quot_lift _ ?_).comp T.homeo.symm.continuous
  refine continuous_sigma fun t => ?_
  let P : Perm (Fin 4) → Set (truncatedTetrahedron (T.ideal t)) := fun π =>
    {p | Antitone ((p : Fin 4 → ℝ) ∘ π)}
  have hclosed : ∀ π, IsClosed (P π) := fun π => by
    simp only [P, Antitone, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le ((continuous_apply _).comp continuous_subtype_val)
        ((continuous_apply _).comp continuous_subtype_val)
  refine (locallyFinite_of_finite P).continuous ?_ hclosed fun π => ?_
  · exact Set.eq_univ_of_forall fun p => Set.mem_iUnion.2
      ⟨sortPerm p, (comp_sortPerm_mem (hI t) p.2).2.1⟩
  have hch : ∀ p ∈ P π, (p : Fin 4 → ℝ) ∘ π ∈ chamber := fun p hp =>
    ⟨⟨fun i => p.2.1.1 _, (Equiv.sum_comp π (p : Fin 4 → ℝ)).trans p.2.1.2⟩, hp,
      p.2.2 _ (hI t _)⟩
  refine ContinuousOn.congr (f := fun p : truncatedTetrahedron (T.ideal t) =>
    chart T (t, π) (toCoords ((p : Fin 4 → ℝ) ∘ π))) ?_
    fun p hp => pieceWeight_eq T hI ⟨t, p⟩ (hch p hp)
  have hcoord : ContinuousOn (fun p : truncatedTetrahedron (T.ideal t) =>
      toCoords ((p : Fin 4 → ℝ) ∘ π)) (P π) := by
    have hd1 : ∀ p ∈ P π, 1 - (p : Fin 4 → ℝ) (π 0) ≠ 0 := fun p hp =>
      (chamber_first_lt_one (hch p hp)).ne'
    have hd2 : ∀ p ∈ P π, (2 : ℝ) / 3 -
        leastHead ((p : Fin 4 → ℝ) (π 1) / (1 - (p : Fin 4 → ℝ) (π 0))) ≠ 0 := fun p hp => by
      obtain ⟨h0, h1⟩ := meanPoint_zero_mem (toCoords_mem (hch p hp)).1
      rw [(toCoords_mean (hch p hp)).1] at h0 h1
      have := leastHead_le h0 h1
      simp only [Function.comp_apply] at this
      linarith
    have hd3 : ∀ p ∈ P π, 1 + (p : Fin 4 → ℝ) (π 1) / (1 - (p : Fin 4 → ℝ) (π 0)) ≠ 0 := fun p hp =>
      (add_pos_of_pos_of_nonneg one_pos
        (div_nonneg (p.2.1.1 _) (chamber_first_lt_one (hch p hp)).le)).ne'
    have hc : ∀ i, ContinuousOn (fun p : truncatedTetrahedron (T.ideal t) =>
        (p : Fin 4 → ℝ) (π i)) (P π) := fun i =>
      ((continuous_apply (π i)).comp continuous_subtype_val).continuousOn
    have h0 : ContinuousOn (fun p : truncatedTetrahedron (T.ideal t) =>
        1 - (p : Fin 4 → ℝ) (π 0)) (P π) := continuousOn_const.sub (hc 0)
    have hl : ContinuousOn (fun p : truncatedTetrahedron (T.ideal t) =>
        leastHead ((p : Fin 4 → ℝ) (π 1) / (1 - (p : Fin 4 → ℝ) (π 0)))) (P π) :=
      ((hc 1).div h0 hd1).div (continuousOn_const.add ((hc 1).div h0 hd1)) hd3
    refine ContinuousOn.prodMk (continuousOn_pi.2 fun k => ?_)
      (((hc 0).sub hl).div (continuousOn_const.sub hl) hd2)
    fin_cases k
    · exact ((hc 1).sub (hc 2)).div h0 hd1
    · exact (continuousOn_const.mul ((hc 2).sub (hc 3))).div h0 hd1
    · exact (continuousOn_const.mul (hc 3)).div h0 hd1
  refine continuousOn_pi.2 fun v => ?_
  unfold chart
  split_ifs
  · exact (continuous_weight v.1).comp_continuousOn hcoord
  · exact continuousOn_const

theorem exists_enumeration : ∃ e : SubVertex T ≃ Fin (Fintype.card (SubVertex T)),
    Monotone fun i => rank (e.symm i).1 := by
  let g := Fintype.equivFin (SubVertex T)
  refine ⟨g.trans (Tuple.sort fun i => rank (g.symm i).1).symm, ?_⟩
  simpa [Function.comp_def] using Tuple.monotone_sort fun i => rank (g.symm i).1

/-- A numbering of the vertices in which ranks grow. -/
def numbering : SubVertex T ≃ Fin (Fintype.card (SubVertex T)) := (exists_enumeration T).choose

/-- A vertex of smaller rank comes first. -/
theorem numbering_lt {v w : SubVertex T} (h : rank v.1 < rank w.1) :
    numbering T v < numbering T w := by
  by_contra h'
  have := (exists_enumeration T).choose_spec (not_lt.1 h')
  simp only [numbering] at this
  rw [symm_apply_apply, symm_apply_apply] at this
  exact absurd h (not_lt.2 this)

/-- The sets of vertices at one flag with comparable labels. -/
def faceSets : Set (Finset (Fin (Fintype.card (SubVertex T)))) :=
  {s | s.Nonempty ∧ ∃ x : Flag T, ∀ i ∈ s,
    (numbering T).symm i = vertexOf T ((numbering T).symm i).1 x ∧
      ∀ j ∈ s, Comparable ((numbering T).symm i).1 ((numbering T).symm j).1}

/-- The weights of a point, numbered. -/
def numberedWeight (y : M) : Fin (Fintype.card (SubVertex T)) → ℝ :=
  fun i => weightMap T hI y ((numbering T).symm i)

theorem weightMap_mem (y : M) :
    weightMap T hI y ∈ stdSimplex ℝ (SubVertex T) ∧ ∃ x : Flag T, ∀ v, weightMap T hI y v ≠ 0 →
      v = vertexOf T v.1 x ∧ ∀ w, weightMap T hI y w ≠ 0 → Comparable v.1 w.1 := by
  classical
  obtain ⟨x, c, rfl⟩ := exists_cornerPoint T hI y
  rw [weightMap_cornerPoint]
  refine ⟨⟨chart_nonneg T x c.2, ?_⟩, x, fun v hv => ?_⟩
  · simp only [chart]
    rw [sum_ite_vertexOf]
    exact (weight_spec c.2).2.1
  simp only [chart] at hv ⊢
  split_ifs at hv with h
  · refine ⟨h.symm, fun w hw => ?_⟩
    split_ifs at hw
    · exact (weight_spec c.2).2.2.2.2 _ _ hv hw
    · exact absurd rfl hw
  · exact absurd rfl hv

theorem numberedWeight_mem (y : M) : numberedWeight T hI y ∈
    ⋃ s ∈ faceSets T, AbstractSimplicialComplex.closedFace s := by
  classical
  obtain ⟨⟨h0, h1⟩, x, hx⟩ := weightMap_mem T hI y
  have hsum : ∑ i, numberedWeight T hI y i = 1 := (Equiv.sum_comp (numbering T).symm _).trans h1
  refine Set.mem_iUnion₂.2 ⟨({i | numberedWeight T hI y i ≠ 0} : Finset _),
    ⟨?_, x, fun i hi => ?_⟩, ⟨fun i => h0 _, hsum⟩, fun i hi => by simpa using hi⟩
  · by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    rw [Finset.sum_eq_zero fun i _ => not_not.1 (h (Finset.mem_univ i))] at hsum
    exact zero_ne_one hsum
  · obtain ⟨e, hc⟩ := hx _ (Finset.mem_filter.1 hi).2
    exact ⟨e, fun j hj => hc _ (Finset.mem_filter.1 hj).2⟩

theorem exists_numberedWeight_eq {c : Fin (Fintype.card (SubVertex T)) → ℝ}
    (hc : c ∈ ⋃ s ∈ faceSets T, AbstractSimplicialComplex.closedFace s) :
    ∃ y, numberedWeight T hI y = c := by
  classical
  obtain ⟨s, ⟨-, x, hx⟩, ⟨h0, h1⟩, hout⟩ := Set.mem_iUnion₂.1 hc
  set w : Label → ℝ := fun l => c (numbering T (vertexOf T l x))
  have hs : ∀ i, c i ≠ 0 → i ∈ s := fun i hi => by_contra fun h => hi (hout i h)
  have hch : ∀ l l', w l ≠ 0 → w l' ≠ 0 → Comparable l l' := fun l l' hl hl' => by
    simpa [vertexOf] using (hx _ (hs _ hl)).2 _ (hs _ hl')
  have key : (fun v => if vertexOf T v.1 x = v then w v.1 else 0) = c ∘ numbering T := by
    funext v
    by_cases h : vertexOf T v.1 x = v
    · simp [w, h]
    · rw [if_neg h]
      by_contra hne
      have := (hx _ (hs _ (Ne.symm hne))).1
      simp only [symm_apply_apply] at this
      exact h this.symm
  have hw1 : ∑ l, w l = 1 := by
    rw [← sum_ite_vertexOf T x w, key]
    exact (Equiv.sum_comp (numbering T) c).trans h1
  obtain ⟨hmem, hwe⟩ := weight_eq (fun l => h0 _) hw1 hch
  refine ⟨cornerPoint T x ⟨_, hmem⟩, ?_⟩
  funext i
  rw [numberedWeight, weightMap_cornerPoint]
  simp only [chart, hwe]
  simpa using congrFun key ((numbering T).symm i)

theorem compactSpace (T : GluedTetrahedra M) : CompactSpace M := by
  have hc : ∀ t, CompactSpace (truncatedTetrahedron (T.ideal t)) := fun t =>
    isCompact_iff_compactSpace.1 <| (isCompact_stdSimplex ℝ (Fin 4)).inter_right
      (show IsClosed {p : Fin 4 → ℝ | ∀ a, T.ideal t a → p a ≤ 2 / 3} by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun a => isClosed_iInter fun _ =>
          isClosed_le (continuous_apply a) continuous_const)
  have : CompactSpace (Σ t, ↥(truncatedTetrahedron (T.ideal t))) :=
    @instCompactSpaceSigmaOfFinite _ _ _ _ hc
  have : CompactSpace (GluedSpace T.side T.perm T.ideal) := Quot.compactSpace
  exact T.homeo.compactSpace

theorem vertexSet_mem_faceSets (v : SubVertex T) : {numbering T v} ∈ faceSets T := by
  obtain ⟨l, q⟩ := v
  obtain ⟨x, rfl⟩ := Quot.exists_rep q
  refine ⟨Finset.singleton_nonempty _, x, fun i hi => ?_⟩
  rw [Finset.mem_singleton] at hi
  subst hi
  have key : ∀ w, w = vertexOf T l x → w = vertexOf T w.1 x := by rintro _ rfl; rfl
  refine ⟨key _ ((numbering T).symm_apply_apply _), fun j hj => ?_⟩
  rw [Finset.mem_singleton] at hj
  subst hj
  exact Or.inl ⟨fun _ => id, id⟩

/-- The realisation as the space. -/
def realizationHomeomorph :
    ↥(⋃ s ∈ faceSets T, AbstractSimplicialComplex.closedFace s) ≃ₜ M :=
  haveI := compactSpace T
  let g : M → ↥(⋃ s ∈ faceSets T, AbstractSimplicialComplex.closedFace s) :=
    fun y => ⟨numberedWeight T hI y, numberedWeight_mem T hI y⟩
  have hinj : Function.Injective g := fun y y' h => weightMap_injective T hI <| funext fun v => by
    simpa [g, numberedWeight] using congrFun (congrArg Subtype.val h) (numbering T v)
  have hsurj : Function.Surjective g := fun c =>
    (exists_numberedWeight_eq T hI c.2).imp fun _ h => Subtype.ext h
  have hcont : Continuous (Equiv.ofBijective g ⟨hinj, hsurj⟩) :=
    (continuous_pi fun _ => (continuous_apply _).comp (continuous_weightMap T hI)).subtype_mk _
  hcont.homeoOfEquivCompactToT2.symm

end CuspedTriangulation

open CuspedTriangulation in
/-- The triangulation of a gluing of tetrahedra truncated at all vertices by the subdivided
prisms of its chambers. -/
@[implicit_reducible]
def cuspedTriangulation (hI : ∀ t a, T.ideal t a) : TriangulationB M where
  numVertices := Fintype.card (SubVertex T)
  faces := faceSets T
  nonempty_of_mem _ h := h.1
  down_closed _ h _ hts ht :=
    ⟨ht, h.2.imp fun _ hx i hi => ⟨(hx i (hts hi)).1, fun j hj => (hx i (hts hi)).2 j (hts hj)⟩⟩
  singleton_mem i := by simpa using vertexSet_mem_faceSets T ((numbering T).symm i)
  toHomeomorph := realizationHomeomorph T hI

namespace CuspedTriangulation

variable (hI : ∀ t a, T.ideal t a)

/-- The coordinates of a point in the triangulation are its numbered weights. -/
theorem coe_toHomeomorph_symm (y : M) :
    Subtype.val ((T.cuspedTriangulation hI).toHomeomorph.symm y) = numberedWeight T hI y :=
  rfl

/-- A closed simplex holds the points whose weights live on its vertices. -/
theorem mem_carrier_iff {s : Finset (Fin (T.cuspedTriangulation hI).numVertices)}
    {y : M} : y ∈ (T.cuspedTriangulation hI).carrier s ↔
      ∀ v, weightMap T hI y v ≠ 0 → numbering T v ∈ s := by
  constructor
  · rintro ⟨p, hp, rfl⟩ v hv
    by_contra h
    have := hp.2 _ h
    refine hv ?_
    have e := coe_toHomeomorph_symm T hI ((T.cuspedTriangulation hI).toHomeomorph p)
    rw [Homeomorph.symm_apply_apply] at e
    rw [e] at this
    simpa [numberedWeight] using this
  · intro h
    refine ⟨⟨numberedWeight T hI y, numberedWeight_mem T hI y⟩, ⟨?_, fun i hi => ?_⟩, ?_⟩
    · obtain ⟨⟨h0, h1⟩, -⟩ := weightMap_mem T hI y
      exact ⟨fun i => h0 _, (Equiv.sum_comp (numbering T).symm _).trans h1⟩
    · by_contra hne
      have hm := h _ hne
      rw [show numbering T ((numbering T).symm i) = i from (numbering T).apply_symm_apply i] at hm
      exact hi hm
    · exact ((T.cuspedTriangulation hI).toHomeomorph.symm_apply_eq.1
        (Subtype.ext (coe_toHomeomorph_symm T hI y))).symm

open Classical in
/-- The vertices of the triangulation by their weights. -/
theorem weightMap_vertex (v w : SubVertex T) :
    weightMap T hI ((T.cuspedTriangulation hI).vertex (numbering T v)) w =
      if w = v then 1 else 0 := by
  have key := coe_toHomeomorph_symm T hI ((T.cuspedTriangulation hI).vertex (numbering T v))
  simp only [TriangulationB.vertex, Homeomorph.symm_apply_apply] at key
  have := (congrFun key (numbering T w)).symm.trans
    (AbstractSimplicialComplex.vertex_apply (T.cuspedTriangulation hI).complex (numbering T v)
      (numbering T w))
  have e : numberedWeight T hI ((T.cuspedTriangulation hI).vertex (numbering T v))
      (numbering T w) = weightMap T hI ((T.cuspedTriangulation hI).vertex (numbering T v)) w := by
    simp [numberedWeight]
  refine e.symm.trans (this.trans ?_)
  by_cases h : w = v
  · exact (if_pos (congrArg (numbering T) h)).trans (if_pos h).symm
  · exact (if_neg fun h' => h ((numbering T).injective h')).trans (if_neg h).symm

end CuspedTriangulation

end TuraevViro.GluedTetrahedra
