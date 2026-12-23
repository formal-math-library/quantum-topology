/-
The two matched families of elements of a Khovanov functor at a bigon.
-/
import Canon.Khovanov.BurnsideFunctor
import Canon.Lemmas.Khovanov.BigonDiagram
import Canon.Lemmas.Khovanov.BigonMatching
import Canon.Lemmas.Khovanov.BurnsideExists
import Canon.Lemmas.Khovanov.CubeRelabel
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Khovanov.MergeSplit

/-!
# The matched families of a Khovanov functor at a bigon

Let the cube of circles of a planar diagram code `D` have a bigon at the crossings `a`, `b`
(`KhovanovB.ReidemeisterII.IsBigon`): in the states that resolve `a` by `1` and `b` by `0` the
points of a set `W` form a small circle.  Let `F` be a lax functor on the cube of `D` with values
in the Burnside category, with bijections `e` from its values at the vertices to sets of
labellings, which has the Khovanov differential along the edges.

The elements of `F` over the vertices that do not resolve `a` by `0` and `b` by `1` fall into two
families.

* `KhovanovB.BurnsideBigon.counitFamily`: the elements over the states with `b` resolved by `0`
  whose small circle, if `a` is resolved by `1`, is labelled `x`.  No element of the
  correspondence of an edge leads out of this family, and the correspondences of the edges at `a`
  restrict to bijections on it: they match a generator over a state with `a` and `b` resolved
  by `0` with the generator in which the small circle is split off and labelled `x`.
* `KhovanovB.BurnsideBigon.unitFamily`: the elements over the states with `a` resolved by `1`
  whose small circle, if `b` is resolved by `0`, is labelled `1`.  No element of the
  correspondence of an edge leads into this family from outside, and the correspondences of the
  edges at `b` restrict to bijections on it: they match a generator over a state with `a` and
  `b` resolved by `1` with the generator in which the small circle is added and labelled `1`.

The two families are disjoint, and what they leave are the elements over the states with `a`
resolved by `0` and `b` by `1`.  These are the statements on which the cancellation of the two
families in the realisation of a spatial refinement of `F` rests: it proves the invariance of
the Khovanov spectrum under the second Reidemeister move.

## Main results

* `KhovanovB.BurnsideBigon.target_mem_counitFamily`,
  `KhovanovB.BurnsideBigon.source_mem_unitFamily`: the closure properties, on the edges.
* `KhovanovB.BurnsideBigon.existsUnique_target_mem_counitFamily`,
  `KhovanovB.BurnsideBigon.existsUnique_source_mem_counitFamily`,
  `KhovanovB.BurnsideBigon.existsUnique_target_mem_unitFamily`,
  `KhovanovB.BurnsideBigon.existsUnique_source_mem_unitFamily`: the bijections along the edges
  at `a` and at `b`.
* `KhovanovB.BurnsideBigon.compl_counitFamily_union_unitFamily`: the elements that remain.
-/

namespace KhovanovB

namespace BurnsideBigon

open CategoryTheory Diagram Function ReidemeisterII CubeCommutes

variable {D : PD} {P : ∀ s : D.State, (D.Circle s → Bool) → Prop}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
    Burnside.FiniteSet.{0}}
  (e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃ {l : D.Circle s → Bool // P s l})
  (a b : D.Crossing) (W : Set D.Edge)

/-- The elements of `F` over the states that resolve `b` by `0` whose labelling, when `a` is
resolved by `1`, gives the label `x` (`true`) to the circles through the points of `W`. -/
def counitFamily (v : Burnside.Cube D.numCrossings) : Set (F.obj ⟨v⟩).carrier :=
  {x | v.vertex b = false ∧
    (v.vertex a = true → ∀ w ∈ W, (e v.vertex x).1 (D.circleOf v.vertex w) = true)}

/-- The elements of `F` over the states that resolve `a` by `1` whose labelling, when `b` is
resolved by `0`, gives the label `1` (`false`) to the circles through the points of `W`. -/
def unitFamily (v : Burnside.Cube D.numCrossings) : Set (F.obj ⟨v⟩).carrier :=
  {x | v.vertex a = true ∧
    (v.vertex b = false → ∀ w ∈ W, (e v.vertex x).1 (D.circleOf v.vertex w) = false)}

variable {e a b W} {A B : D.Edge}

/-- The two families have no element in common. -/
theorem disjoint_counitFamily_unitFamily
    (hB : IsBigon D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) a b W A B)
    (v : Burnside.Cube D.numCrossings) :
    Disjoint (counitFamily e a b W v) (unitFamily e a b W v) := by
  rw [Set.disjoint_left]
  rintro x ⟨hb, h1⟩ ⟨ha, h0⟩
  obtain ⟨w, hw⟩ := hB.nonempty
  have h := h1 ha w hw
  rw [h0 hb w hw] at h
  exact Bool.noConfusion h

/-- The elements outside the two families are those over the states that resolve `a` by `0`
and `b` by `1`. -/
theorem compl_counitFamily_union_unitFamily
    (hB : IsBigon D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) a b W A B)
    (v : Burnside.Cube D.numCrossings) :
    (counitFamily e a b W v ∪ unitFamily e a b W v)ᶜ =
      {_x | v.vertex a = false ∧ v.vertex b = true} := by
  ext x
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, counitFamily, unitFamily]
  constructor
  · intro h
    cases ha : v.vertex a <;> cases hb : v.vertex b
    · exact absurd (Or.inl ⟨hb, fun h1 => absurd (ha.symm.trans h1) (by decide)⟩) h
    · exact ⟨rfl, rfl⟩
    · exfalso
      obtain ⟨w₀, hw₀⟩ := hB.nonempty
      have hconst : ∀ w ∈ W, (e v.vertex x).1 (D.circleOf v.vertex w) =
          (e v.vertex x).1 (D.circleOf v.vertex w₀) := fun w hw => by
        rw [(hB.small v.vertex ha hb w₀ hw₀ w).2 hw]
      cases hl : (e v.vertex x).1 (D.circleOf v.vertex w₀)
      · exact h (Or.inr ⟨ha, fun _ w hw => (hconst w hw).trans hl⟩)
      · exact h (Or.inl ⟨hb, fun _ w hw => (hconst w hw).trans hl⟩)
    · exact absurd (Or.inr ⟨ha, fun h1 => absurd (hb.symm.trans h1) (by decide)⟩) h
  · rintro ⟨ha, hb⟩ (⟨hb', -⟩ | ⟨ha', -⟩)
    · exact absurd (hb.symm.trans hb') (by decide)
    · exact absurd (ha.symm.trans ha') (by decide)

/-- The sign of an edge of the cube is not zero. -/
theorem edgeSign_ne_zero {n : ℕ} (s : Fin n → Bool) (c : Fin n) :
    CubeCommutes.edgeSign s c ≠ 0 := by
  intro h0
  have h1 := CubeRelabel.edgeSign_mul_self s c
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

section Edges

variable
  (hedge : ∀ (s : D.State) (c : D.Crossing), s c = false →
    ∀ (f : (⟨⟨update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
      (x : (F.obj ⟨⟨update s c true⟩⟩).carrier) (y : (F.obj ⟨⟨s⟩⟩).carrier),
      Nat.card {t : (F.map f).carrier // (F.map f).source t = x ∧ (F.map f).target t = y} =
        if incidence D ⟨s, (e s y).1⟩ ⟨update s c true, (e _ x).1⟩ = 0 then 0 else 1)

include hedge

/-- An element of the correspondence of an edge witnesses a nonzero incidence number of the cube
of circles between the generators of its target and of its source. -/
theorem incidence_ne_zero_of_edge (hD : D.IsPlanar) {s : D.State} {c : D.Crossing}
    (hc : s c = false)
    (f : (⟨⟨update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
    (t : (F.map f).carrier) :
    PlanarCube.incidence D ⟨s, (e s ((F.map f).target t)).1⟩
      ⟨update s c true, (e _ ((F.map f).source t)).1⟩ ≠ 0 := by
  have h := incidence_ne_zero_of_edges hedge hc rfl f t
  rwa [incidence_eq_planarCube hD] at h

/-- A generator over the lower end of an edge which has a nonzero incidence number with the
generator of an element `x` of `F` over the upper end is the generator of the target of an
element of the correspondence of the edge with source `x`. -/
theorem exists_source_eq_of_incidence_ne_zero (hD : D.IsPlanar)
    (hP : ∀ x y : EnhancedState D, incidence D x y ≠ 0 →
      (P x.state x.label ↔ P y.state y.label))
    {s : D.State} {c : D.Crossing} (hc : s c = false)
    (f : (⟨⟨update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
    (x : (F.obj ⟨⟨update s c true⟩⟩).carrier) (l : D.Circle s → Bool)
    (h : PlanarCube.incidence D ⟨s, l⟩ ⟨update s c true, (e _ x).1⟩ ≠ 0) :
    ∃ t : (F.map f).carrier, (F.map f).source t = x ∧ (e s ((F.map f).target t)).1 = l := by
  have h' : incidence D ⟨s, l⟩ ⟨update s c true, (e _ x).1⟩ ≠ 0 := by
    rwa [incidence_eq_planarCube hD]
  have hl : P s l := (hP _ _ h').2 (e _ x).2
  have hcard := hedge s c hc f x ((e s).symm ⟨l, hl⟩)
  rw [Equiv.apply_symm_apply, if_neg h'] at hcard
  have hne : Nonempty {t : (F.map f).carrier //
      (F.map f).source t = x ∧ (F.map f).target t = (e s).symm ⟨l, hl⟩} := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    rw [Nat.card_of_isEmpty] at hcard
    exact absurd hcard (by decide)
  obtain ⟨t, h1, h2⟩ := hne
  exact ⟨t, h1, by rw [h2, Equiv.apply_symm_apply]⟩

/-- A generator over the upper end of an edge which has a nonzero incidence number with the
generator of an element `y` of `F` over the lower end is the generator of the source of an
element of the correspondence of the edge with target `y`. -/
theorem exists_target_eq_of_incidence_ne_zero (hD : D.IsPlanar)
    (hP : ∀ x y : EnhancedState D, incidence D x y ≠ 0 →
      (P x.state x.label ↔ P y.state y.label))
    {s : D.State} {c : D.Crossing} (hc : s c = false)
    (f : (⟨⟨update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
    (y : (F.obj ⟨⟨s⟩⟩).carrier) (l : D.Circle (update s c true) → Bool)
    (h : PlanarCube.incidence D ⟨s, (e s y).1⟩ ⟨update s c true, l⟩ ≠ 0) :
    ∃ t : (F.map f).carrier, (F.map f).target t = y ∧ (e _ ((F.map f).source t)).1 = l := by
  have h' : incidence D ⟨s, (e s y).1⟩ ⟨update s c true, l⟩ ≠ 0 := by
    rwa [incidence_eq_planarCube hD]
  have hl : P (update s c true) l := (hP _ _ h').1 (e s y).2
  have hcard := hedge s c hc f ((e _).symm ⟨l, hl⟩) y
  rw [Equiv.apply_symm_apply, if_neg h'] at hcard
  have hne : Nonempty {t : (F.map f).carrier //
      (F.map f).source t = (e _).symm ⟨l, hl⟩ ∧ (F.map f).target t = y} := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    rw [Nat.card_of_isEmpty] at hcard
    exact absurd hcard (by decide)
  obtain ⟨t, h1, h2⟩ := hne
  exact ⟨t, h2, by rw [h1, Equiv.apply_symm_apply]⟩

/-- The labels of the small circle of a bigon are the same at the two ends of an element of the
correspondence of an edge at a crossing other than those of the bigon. -/
theorem label_source_eq_label_target (hD : D.IsPlanar)
    (hB : IsBigon D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) a b W A B)
    {s : D.State} {c : D.Crossing} (hc : s c = false) (hca : c ≠ a) (hcb : c ≠ b)
    (hsa : s a = true) (hsb : s b = false)
    (f : (⟨⟨update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
    (t : (F.map f).carrier) {w : D.Edge} (hw : w ∈ W) :
    (e _ ((F.map f).source t)).1 (D.circleOf (update s c true) w) =
      (e s ((F.map f).target t)).1 (D.circleOf s w) := by
  have hI := CubeFace.isCubeIncidence_cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
  have h0 := incidence_ne_zero_of_edge hedge hD hc f t
  have hag : Agree D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      (⟨s, (e s ((F.map f).target t)).1⟩ : Gen D.Circle)
      ⟨update s c true, (e _ ((F.map f).source t)).1⟩ c := by
    by_contra hag
    exact h0 (hI.of_not_agree _ _ c hc rfl hag)
  obtain ⟨hp, hq⟩ := hB.pq_other c hca hcb
  exact hag w (fun h => hp ((hB.small s hsa hsb w hw _).1 h))
    fun h => hq ((hB.small s hsa hsb w hw _).1 h)

/-- **The first family is closed forwards.**  An element of the correspondence of an edge whose
source lies in the family of the counit has its target in this family. -/
theorem target_mem_counitFamily (hD : D.IsPlanar)
    (hB : IsBigon D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) a b W A B)
    {s : D.State} {c : D.Crossing} (hc : s c = false)
    (f : (⟨⟨update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
    (t : (F.map f).carrier)
    (ht : (F.map f).source t ∈ counitFamily e a b W ⟨update s c true⟩) :
    (F.map f).target t ∈ counitFamily e a b W ⟨s⟩ := by
  obtain ⟨hb, hW⟩ := ht
  have hcb : c ≠ b := by
    rintro rfl
    rw [show (⟨update s c true⟩ : Burnside.Cube D.numCrossings).vertex c = true from
      update_self ..] at hb
    exact Bool.noConfusion hb
  have hsb : s b = false := by
    have h1 : update s c true b = false := hb
    rwa [update_of_ne (Ne.symm hcb)] at h1
  refine ⟨hsb, fun hsa w hw => ?_⟩
  have hsa' : s a = true := hsa
  have hca : c ≠ a := by
    rintro rfl
    rw [hc] at hsa'
    exact Bool.noConfusion hsa'
  rw [← label_source_eq_label_target hedge hD hB hc hca hcb hsa' hsb f t hw]
  exact hW (show update s c true a = true by rw [update_of_ne (Ne.symm hca), hsa']) w hw

/-- **The second family is closed backwards.**  An element of the correspondence of an edge
whose target lies in the family of the unit has its source in this family. -/
theorem source_mem_unitFamily (hD : D.IsPlanar)
    (hB : IsBigon D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) a b W A B)
    {s : D.State} {c : D.Crossing} (hc : s c = false)
    (f : (⟨⟨update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
    (t : (F.map f).carrier) (ht : (F.map f).target t ∈ unitFamily e a b W ⟨s⟩) :
    (F.map f).source t ∈ unitFamily e a b W ⟨update s c true⟩ := by
  obtain ⟨ha, hW⟩ := ht
  have hsa : s a = true := ha
  have hca : c ≠ a := by
    rintro rfl
    rw [hc] at hsa
    exact Bool.noConfusion hsa
  refine ⟨show update s c true a = true by rw [update_of_ne (Ne.symm hca), hsa],
    fun hub w hw => ?_⟩
  have hub' : update s c true b = false := hub
  have hcb : c ≠ b := by
    rintro rfl
    rw [update_self] at hub'
    exact Bool.noConfusion hub'
  have hsb : s b = false := by rwa [update_of_ne (Ne.symm hcb)] at hub'
  show (e _ ((F.map f).source t)).1 (D.circleOf (update s c true) w) = false
  rw [label_source_eq_label_target hedge hD hB hc hca hcb hsa hsb f t hw]
  exact hW hsb w hw

/-- **The edges at `a` match the first family, from above.**  Over an edge of the cube at the
crossing `a`, every element of the family of the counit over the upper vertex is the source of
exactly one element of the correspondence whose target lies in the family. -/
theorem existsUnique_target_mem_counitFamily (hD : D.IsPlanar)
    (hB : IsBigon D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) a b W A B)
    (hP : ∀ x y : EnhancedState D, incidence D x y ≠ 0 →
      (P x.state x.label ↔ P y.state y.label))
    {s : D.State} (hs : s a = false)
    (f : (⟨⟨update s a true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
    (x : (F.obj ⟨⟨update s a true⟩⟩).carrier)
    (hx : x ∈ counitFamily e a b W ⟨update s a true⟩) :
    ∃! t : (F.map f).carrier, (F.map f).source t = x ∧
      (F.map f).target t ∈ counitFamily e a b W ⟨s⟩ := by
  have hI := CubeFace.isCubeIncidence_cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
  have hMS := isMergeSplit_of_isPlanar hD
  have hU := isUnital_mulCoeff_comulCoeff
  obtain ⟨hub, hW⟩ := hx
  have hub' : update s a true b = false := hub
  have hsb : s b = false := by rwa [update_of_ne hB.ne.symm] at hub'
  have hSa : update s a true a = true := update_self ..
  obtain ⟨T, hT⟩ := exists_counitLift_left hB
    (S := ⟨update s a true, (e _ x).1⟩) hSa hub' (hW hSa)
  have hT1 : T.1 = s := by
    rw [hT.2.2.1]
    show update (update s a true) a false = s
    rw [update_idem, update_eq_self_iff.2 hs.symm]
  obtain ⟨l, rfl⟩ := exists_eq_mk T hT1
  have hinc : PlanarCube.incidence D ⟨s, l⟩ ⟨update s a true, (e _ x).1⟩ ≠ 0 := by
    have h1 := (CubeFace.inc_counitLift hB hMS hI hU (T := ⟨s, l⟩) hs hT).1 rfl
    exact fun h0 => edgeSign_ne_zero s a (h1.symm.trans h0)
  obtain ⟨t, ht1, ht2⟩ := exists_source_eq_of_incidence_ne_zero hedge hD hP hs f x l hinc
  refine ⟨t, ⟨ht1, hsb, fun h => absurd (hs.symm.trans h) (by decide)⟩, ?_⟩
  rintro t' ⟨ht1', -⟩
  refine eq_of_edges hedge hs rfl f (ht1'.trans ht1.symm) ?_
  have h0 := incidence_ne_zero_of_edge hedge hD hs f t'
  rw [ht1'] at h0
  have hTT : (⟨s, (e s ((F.map f).target t')).1⟩ : Gen D.Circle) = ⟨s, l⟩ := by
    by_contra hne
    exact h0 ((CubeFace.inc_counitLift hB hMS hI hU hs hT).2 hne)
  exact (e s).injective (Subtype.ext ((mk_eq_mk_iff.1 hTT).trans ht2.symm))

/-- **The edges at `a` match the first family, from below.**  Over an edge of the cube at the
crossing `a`, every element of the family of the counit over the lower vertex is the target of
exactly one element of the correspondence whose source lies in the family. -/
theorem existsUnique_source_mem_counitFamily (hD : D.IsPlanar)
    (hB : IsBigon D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) a b W A B)
    (hP : ∀ x y : EnhancedState D, incidence D x y ≠ 0 →
      (P x.state x.label ↔ P y.state y.label))
    {s : D.State} (hs : s a = false)
    (f : (⟨⟨update s a true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
    (y : (F.obj ⟨⟨s⟩⟩).carrier) (hy : y ∈ counitFamily e a b W ⟨s⟩) :
    ∃! t : (F.map f).carrier, (F.map f).target t = y ∧
      (F.map f).source t ∈ counitFamily e a b W ⟨update s a true⟩ := by
  have hI := CubeFace.isCubeIncidence_cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
  have hMS := isMergeSplit_of_isPlanar hD
  have hU := isUnital_mulCoeff_comulCoeff
  have hsb : s b = false := hy.1
  have hSa : update s a true a = true := update_self ..
  have hSb : update s a true b = false := by rw [update_of_ne hB.ne.symm, hsb]
  obtain ⟨S, hS⟩ := exists_counitLift_right hB (T := ⟨s, (e s y).1⟩) hs hsb
  have hS1 : S.1 = update s a true := by
    have h1 : s = update S.1 a false := hS.2.2.1
    rw [h1, update_idem, update_eq_self_iff.2 hS.1.symm]
  obtain ⟨l, rfl⟩ := exists_eq_mk S hS1
  have hinc : PlanarCube.incidence D ⟨s, (e s y).1⟩ ⟨update s a true, l⟩ ≠ 0 := by
    have h1 := (CubeFace.inc_counitLift hB hMS hI hU (T := ⟨s, (e s y).1⟩) hs hS).1 rfl
    exact fun h0 => edgeSign_ne_zero s a (h1.symm.trans h0)
  obtain ⟨t, ht1, ht2⟩ := exists_target_eq_of_incidence_ne_zero hedge hD hP hs f y l hinc
  have hmem : (F.map f).source t ∈ counitFamily e a b W ⟨update s a true⟩ := by
    refine ⟨hSb, fun _ w hw => ?_⟩
    show (e _ ((F.map f).source t)).1 (D.circleOf (update s a true) w) = true
    rw [ht2]
    exact hS.2.2.2.1 w hw
  refine ⟨t, ⟨ht1, hmem⟩, ?_⟩
  rintro t' ⟨ht1', hub, hW'⟩
  refine eq_of_edges hedge hs rfl f ?_ (ht1'.trans ht1.symm)
  obtain ⟨T', hT'⟩ := exists_counitLift_left hB
    (S := ⟨update s a true, (e _ ((F.map f).source t')).1⟩) hSa hub (hW' hSa)
  have h0 := incidence_ne_zero_of_edge hedge hD hs f t'
  rw [ht1'] at h0
  have hTT : (⟨s, (e s y).1⟩ : Gen D.Circle) = T' := by
    by_contra hne
    exact h0 ((CubeFace.inc_counitLift hB hMS hI hU hs hT').2 hne)
  subst hTT
  have hSS := CounitLift.unique_right hB hT' hS
  exact (e _).injective (Subtype.ext ((mk_eq_mk_iff.1 hSS).trans ht2.symm))

/-- **The edges at `b` match the second family, from above.**  Over an edge of the cube at the
crossing `b`, every element of the family of the unit over the upper vertex is the source of
exactly one element of the correspondence whose target lies in the family. -/
theorem existsUnique_target_mem_unitFamily (hD : D.IsPlanar)
    (hB : IsBigon D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) a b W A B)
    (hP : ∀ x y : EnhancedState D, incidence D x y ≠ 0 →
      (P x.state x.label ↔ P y.state y.label))
    {s : D.State} (hs : s b = false)
    (f : (⟨⟨update s b true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
    (x : (F.obj ⟨⟨update s b true⟩⟩).carrier)
    (hx : x ∈ unitFamily e a b W ⟨update s b true⟩) :
    ∃! t : (F.map f).carrier, (F.map f).source t = x ∧
      (F.map f).target t ∈ unitFamily e a b W ⟨s⟩ := by
  have hI := CubeFace.isCubeIncidence_cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
  have hMS := isMergeSplit_of_isPlanar hD
  have hU := isUnital_mulCoeff_comulCoeff
  have hua : update s b true a = true := hx.1
  have hsa : s a = true := by rwa [update_of_ne hB.ne] at hua
  have hTb : update s b true b = true := update_self ..
  obtain ⟨S, hS⟩ := exists_unitLift_right hB
    (T := ⟨update s b true, (e _ x).1⟩) hua hTb
  have hS1 : S.1 = s := by
    have h1 : update s b true = update S.1 b true := hS.2.2.1
    exact (eq_of_update_eq h1 (hs.trans hS.2.1.symm)).symm
  obtain ⟨l, rfl⟩ := exists_eq_mk S hS1
  have hinc : PlanarCube.incidence D ⟨s, l⟩ ⟨update s b true, (e _ x).1⟩ ≠ 0 := by
    have h1 := (CubeFace.inc_unitLift hB hMS hI hU
      (T' := ⟨update s b true, (e _ x).1⟩) hTb hS).1 rfl
    exact fun h0 => edgeSign_ne_zero s b (h1.symm.trans h0)
  obtain ⟨t, ht1, ht2⟩ := exists_source_eq_of_incidence_ne_zero hedge hD hP hs f x l hinc
  have hmem : (F.map f).target t ∈ unitFamily e a b W ⟨s⟩ := by
    refine ⟨hsa, fun _ w hw => ?_⟩
    show (e s ((F.map f).target t)).1 (D.circleOf s w) = false
    rw [ht2]
    exact hS.2.2.2.1 w hw
  refine ⟨t, ⟨ht1, hmem⟩, ?_⟩
  rintro t' ⟨ht1', -, hW'⟩
  refine eq_of_edges hedge hs rfl f (ht1'.trans ht1.symm) ?_
  obtain ⟨T', hT'⟩ := exists_unitLift_left hB
    (S := ⟨s, (e s ((F.map f).target t')).1⟩) hsa hs (hW' hs)
  have h0 := incidence_ne_zero_of_edge hedge hD hs f t'
  rw [ht1'] at h0
  have hTT : (⟨update s b true, (e _ x).1⟩ : Gen D.Circle) = T' := by
    by_contra hne
    exact h0 ((CubeFace.inc_unitLift hB hMS hI hU hTb hT').2 hne)
  subst hTT
  have hSS := UnitLift.unique_right hB hT' hS
  exact (e s).injective (Subtype.ext ((mk_eq_mk_iff.1 hSS).trans ht2.symm))

/-- **The edges at `b` match the second family, from below.**  Over an edge of the cube at the
crossing `b`, every element of the family of the unit over the lower vertex is the target of
exactly one element of the correspondence whose source lies in the family. -/
theorem existsUnique_source_mem_unitFamily (hD : D.IsPlanar)
    (hB : IsBigon D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) a b W A B)
    (hP : ∀ x y : EnhancedState D, incidence D x y ≠ 0 →
      (P x.state x.label ↔ P y.state y.label))
    {s : D.State} (hs : s b = false)
    (f : (⟨⟨update s b true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
    (y : (F.obj ⟨⟨s⟩⟩).carrier) (hy : y ∈ unitFamily e a b W ⟨s⟩) :
    ∃! t : (F.map f).carrier, (F.map f).target t = y ∧
      (F.map f).source t ∈ unitFamily e a b W ⟨update s b true⟩ := by
  have hI := CubeFace.isCubeIncidence_cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
  have hMS := isMergeSplit_of_isPlanar hD
  have hU := isUnital_mulCoeff_comulCoeff
  obtain ⟨hsa, hW⟩ := hy
  have hsa' : s a = true := hsa
  have hTb : update s b true b = true := update_self ..
  obtain ⟨T, hT⟩ := exists_unitLift_left hB (S := ⟨s, (e s y).1⟩) hsa' hs (hW hs)
  obtain ⟨l, rfl⟩ := exists_eq_mk T hT.2.2.1
  have hinc : PlanarCube.incidence D ⟨s, (e s y).1⟩ ⟨update s b true, l⟩ ≠ 0 := by
    have h1 := (CubeFace.inc_unitLift hB hMS hI hU (T' := ⟨update s b true, l⟩) hTb hT).1 rfl
    exact fun h0 => edgeSign_ne_zero s b (h1.symm.trans h0)
  obtain ⟨t, ht1, ht2⟩ := exists_target_eq_of_incidence_ne_zero hedge hD hP hs f y l hinc
  have hmem : (F.map f).source t ∈ unitFamily e a b W ⟨update s b true⟩ :=
    ⟨show update s b true a = true by rw [update_of_ne hB.ne, hsa'],
      fun h => absurd (hTb.symm.trans h) (by decide)⟩
  refine ⟨t, ⟨ht1, hmem⟩, ?_⟩
  rintro t' ⟨ht1', -⟩
  refine eq_of_edges hedge hs rfl f ?_ (ht1'.trans ht1.symm)
  have h0 := incidence_ne_zero_of_edge hedge hD hs f t'
  rw [ht1'] at h0
  have hTT : (⟨update s b true, (e _ ((F.map f).source t')).1⟩ : Gen D.Circle) =
      ⟨update s b true, l⟩ := by
    by_contra hne
    exact h0 ((CubeFace.inc_unitLift hB hMS hI hU hTb hT).2 hne)
  exact (e _).injective (Subtype.ext ((mk_eq_mk_iff.1 hTT).trans ht2.symm))

end Edges

end BurnsideBigon

end KhovanovB
