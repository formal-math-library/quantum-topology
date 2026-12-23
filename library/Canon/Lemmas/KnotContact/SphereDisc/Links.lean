/-
Regular data of links in the cotangent bundle of the sphere.
-/
import Canon.KnotContact.ConormalDGA.Links
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.KnotContact.SphereDisc.Structures

/-!
# Regular structures for links

For an almost complex structure that is lifted from the cotangent bundle of the sphere, the data of
a link are regular exactly if the chords are nondegenerate and every disc there is regular.

## Main definitions

* `KnotContact.Links.SphereDisc L j`: the discs in the cotangent bundle of the sphere for a link.

## Main results

* `KnotContact.Links.isRegularStructure_iff_sphereDisc`: regular data.
* `KnotContact.Links.isRegularStructure_lineLift_iff`: regular data for a given almost complex
  structure of the cotangent bundle of the sphere.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact.Links

open Compactness

variable {n : ℕ} {L : SpaceLink n} {j J : Phase → Phase →L[ℝ] Phase}

/-- The frames of the conormal cones of the components of a link.  At a point of one of them those
of the others are zero. -/
def coneFrame (L : SpaceLink n) (x : Phase) : (Fin 3 → ℝ) →L[ℝ] Phase :=
  ∑ i, KnotContact.coneFrame (L.component i) x

theorem eventually_mem_range {y : Space} {i : Fin n} (hy : y ∈ range (L i)) :
    ∀ᶠ y' in 𝓝 y, ∀ l, y' ∈ range (L l) → l = i := by
  refine eventually_all.2 fun l => ?_
  by_cases hl : l = i
  · exact .of_forall fun _ _ => hl
  · filter_upwards [(L.isCompact_range l).isClosed.isOpen_compl.mem_nhds fun h =>
      (L.pairwise_disjoint_range hl).le_bot ⟨h, hy⟩] with y' h h' using (h h').elim

theorem coneFrame_eq {x : Phase} {i : Fin n} (hx : x.1 ∈ range (L i)) :
    coneFrame L x = KnotContact.coneFrame (L.component i) x := by
  refine Finset.sum_eq_single i (fun l _ hl => if_neg ?_) (by simp)
  rintro ⟨-, s, hs, -⟩
  exact hl ((eventually_mem_range hx).self_of_nhds l ⟨s, hs⟩)

/-- The unit conormal lift of a link, and the frames of its cone. -/
theorem isConormalFrame_coneFrame (L : SpaceLink n) :
    IsConormalFrame (coneFrame L) (⋃ i, unitConormal (L.component i)) := by
  intro y hy
  obtain ⟨i, hi⟩ := mem_iUnion.1 hy
  obtain ⟨s, hs, -⟩ := id hi
  refine ⟨L.component i, fun c _ => coneFrame_eq ⟨s, hs⟩, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (continuous_fst.continuousAt.eventually (eventually_mem_range (i := i) ⟨s, hs⟩))] with y' hy' h1
  obtain ⟨l, hl⟩ := mem_iUnion.1 hy'
  obtain ⟨t, ht, -⟩ := id hl
  exact h1 l ⟨t, ht⟩ ▸ hl

/-- A holomorphic disc in the cotangent bundle of the sphere, for the almost complex structure `j`,
with one positive puncture, at infinity.  The boundary lifts to a continuous map to the unit
conormal lift of the link, and at the punctures the disc tends to double points, exponentially. -/
structure SphereDisc (L : SpaceLink n) (j : Phase → Phase →L[ℝ] Phase) where
  /-- The number of negative punctures. -/
  arity : ℕ
  /-- The negative punctures. -/
  puncture : Fin arity → ℝ
  /-- The map. -/
  toFun : ℂ → Phase
  /-- The lift of its boundary values. -/
  lift : ℝ → Phase
  /-- The chord over the double point at the positive puncture. -/
  positive : Chord L
  /-- The chords over the double points at the negative punctures. -/
  negative : Fin arity → Chord L
  /-- They are a disc. -/
  isSphereDisc : IsSphereDisc (⋃ i, unitConormal (L.component i)) j puncture toFun lift
    (fun e => (e.elim positive negative).start) fun e => (e.elim positive negative).length

/-- A regular disc: its linearised equation is onto. -/
def SphereDisc.IsRegular (D : SphereDisc L j) : Prop :=
  IsSphereRegular (fun s => sheetTangent (coneFrame L) (D.lift s)) j D.puncture D.toFun

namespace Disc

variable (D : Disc L J)

/-- The chord at an end; `none` is infinity. -/
def chord (e : Option (Fin D.arity)) : Chord L :=
  e.elim D.positive D.negative

theorem isConicalDisc : IsConicalDisc J (coneFrame L) D.puncture D.toFun
    (fun e => (D.chord e).start) fun e => (D.chord e).length where
  cylindrical := D.cylindrical
  isDisc :=
    { strictMono := D.puncture_strictMono
      contDiffOn := D.contDiffOn
      fibre_ne_zero := D.fibre_ne_zero
      holomorphic := D.holomorphic
      boundary := fun s hs => (D.boundary s hs).elim fun _ h => h.1
      asymptotic_top := D.asymptotic_positive
      asymptotic := D.asymptotic_negative }
  boundary s hs := by
    obtain ⟨i, hi⟩ := D.boundary s hs
    obtain ⟨-, t, ht, -⟩ := id hi
    refine ⟨L.component i, coneFrame_eq ⟨t, ht⟩, ?_⟩
    have hm {t : ℝ} (ht : ∀ i, t ≠ D.puncture i) : (t : ℂ) ∈ puncturedHalf D.puncture :=
      ⟨by simp, fun i h => ht i (Complex.ofReal_injective h)⟩
    have h1 : ∀ᶠ t in 𝓝 s, ∀ i, t ≠ D.puncture i := eventually_all.2 fun i =>
      isOpen_ne.mem_nhds (hs i)
    have h2 : Tendsto (fun t : ℝ => (D.toFun t).1) (𝓝 s) (𝓝 (D.toFun s).1) :=
      (continuous_fst.tendsto _).comp ((D.contDiffOn.continuousOn _ (hm hs)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨Complex.continuous_ofReal.tendsto s, h1.mono fun t ht => hm ht⟩))
    filter_upwards [h1, h2.eventually (eventually_mem_range (i := i) ⟨t, ht⟩)] with t' ht' h3
    obtain ⟨l, hl⟩ := D.boundary t' ht'
    obtain ⟨-, t'', h4, -⟩ := id hl
    exact h3 l ⟨t'', h4⟩ ▸ hl
  norm_start e := by
    obtain ⟨-, -, h, -⟩ := (D.chord e).start_mem
    exact h
  length_pos e := (D.chord e).length_pos

theorem isRegular_iff : D.IsRegular ↔ ((conicalTarget J (coneFrame L)).problem D.puncture D.toFun
    (D.positive.radial J)).IsRegular := by
  have h1 : D.boundaryFrame = (conicalTarget J (coneFrame L)).boundaryFrame D.toFun := by
    ext1 s
    exact (ContinuousLinearMap.comp_finsetSum _ _).symm
  have h2 : D.sections = ((conicalTarget J (coneFrame L)).problem D.puncture D.toFun
      (D.positive.radial J)).sections := congrArg (discSections D.puncture · _) h1
  rw [Disc.IsRegular, h2]
  rfl

end Disc

/-- **Regular data** of a link, by the discs in the cotangent bundle of the sphere. -/
theorem isRegularStructure_iff_sphereDisc (hJ : IsCylindrical J) (hl : IsLifted J)
    (hs : IsStandardFar J {x | ⟪x.1, x.2⟫ = 0}) :
    IsRegularStructure L J ↔
      HasNondegenerateChords L ∧ ∀ D : SphereDisc L (sphereStructure J), D.IsRegular := by
  have hL := isConormalFrame_coneFrame L
  refine ⟨fun h => ⟨h.nondegenerate, fun D => ?_⟩,
    fun h => ⟨h.1, fun D => D.isRegular_iff.2 ?_, hJ, .inr ⟨hl, hs⟩⟩⟩
  · obtain ⟨U, hU, hu, hb⟩ := D.isSphereDisc.exists_isConicalDisc hL hJ hl
    refine (hU.isRegular_iff_unitCovector hL hl hu fun s hs =>
      ⟨D.isSphereDisc.lift_mem s hs, hb s hs⟩).1 ?_
    exact (Disc.isRegular_iff (L := L) (J := J)
      { D with
        toFun := U
        puncture_strictMono := D.isSphereDisc.strictMono
        contDiffOn := hU.isDisc.contDiffOn
        fibre_ne_zero := hU.isDisc.fibre_ne_zero
        holomorphic := hU.isDisc.holomorphic
        boundary := fun s hs => by
          obtain ⟨c, hc, h1⟩ := hb s hs
          obtain ⟨i, hi⟩ := mem_iUnion.1 (D.isSphereDisc.lift_mem s hs)
          exact ⟨i, h1 ▸ scaleFibre_mem_conormalCone hi hc⟩
        asymptotic_positive := hU.isDisc.asymptotic_top
        asymptotic_negative := hU.isDisc.asymptotic
        cylindrical := hJ }).1 (h.regular _)
  · have h0 (s : ℝ) (hs : ∀ i, s ≠ D.puncture i) := (D.boundary s hs).elim fun _ h => h.1
    have hb (s : ℝ) (hs : ∀ i, s ≠ D.puncture i) :
        unitCovector (D.toFun s) ∈ ⋃ i, unitConormal (L.component i) :=
      (D.boundary s hs).elim fun i h => mem_iUnion.2 ⟨i, unitCovector_mem_unitConormal h⟩
    refine (D.isConicalDisc.isRegular_iff_unitCovector hL hl (fun _ _ => rfl) fun s hs =>
      ⟨hb s hs, _, norm_pos_iff.2 (h0 s hs), (scaleFibre_unitCovector (h0 s hs)).symm⟩).2 (h.2
        { D with
          toFun := fun z => orientedLine (D.toFun z)
          lift := fun s => unitCovector (D.toFun s)
          isSphereDisc := D.isConicalDisc.isSphereDisc hl hb
            (fun e => mem_iUnion.2 ⟨_, (D.chord e).start_mem⟩)
            fun e => mem_iUnion.2 ⟨_, (D.chord e).finish_mem⟩ })

/-- **Regular data** of a link for an almost complex structure of the cotangent bundle of the sphere
that is compatible with the symplectic form, and that of the round sphere far away. -/
theorem isRegularStructure_lineLift_iff (hj : IsSphereStructure j) (hr : IsRoundFar j) :
    IsRegularStructure L (lineLift j) ↔
      HasNondegenerateChords L ∧ ∀ D : SphereDisc L j, D.IsRegular := by
  have hJ := contDiffOn_sphereStructure hj.isCylindrical_lineLift
  have h1 (l) (hl : l ∈ cotangentSphere) (v) (hv : v ∈ lineTangent l) :=
    hj.sphereStructure_lineLift hl hv
  rw [isRegularStructure_iff_sphereDisc hj.isCylindrical_lineLift (isLifted_lineLift j)
    hr.isStandardFar]
  refine and_congr_right fun _ => ⟨fun h D => ?_, fun h D => ?_⟩
  · exact (isSphereRegular_congr hJ hj.contDiffOn h1 D.isSphereDisc.contDiffOn
      D.isSphereDisc.mem).1 (h { D with
        isSphereDisc := D.isSphereDisc.congr fun l hl v hv => (h1 l hl v hv).symm })
  · exact (isSphereRegular_congr hJ hj.contDiffOn h1 D.isSphereDisc.contDiffOn
      D.isSphereDisc.mem).2 (h { D with isSphereDisc := D.isSphereDisc.congr h1 })

end KnotContact.Links

end
