/-
The diagram without balls and without surface has the class of the empty foam as its value.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.Basic
import Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.EmptyClass
import Canon.Lemmas.Lasagna.Cutting.Diagram
import Canon.Lemmas.Lasagna.EmptyLink
import Canon.Lemmas.Lasagna.TwoHandle.KhR.EmptyUnit

/-!
# The value of the empty diagram

Put into the left one of two balls without surface, the diagram without balls and without surface
leaves a single ball, which can be moved to the middle, so this diagram gives a unit of the product
of classes of the empty link.  For a reading of a lasagna algebra that product is the product of
foams side by side, whose unit is the class of the empty foam.

## Main results

* `FurtherTheory.TreeChart.eq_of_isEmptyClass`: the class of the empty foam is unique.
* `FurtherTheory.TreeChart.isSplitProduct_of_isEmptyClass`: it is a unit.
* `FurtherTheory.TreeChart.exists_isStraightSplit_unit`: so is the value of the empty diagram.
* `FurtherTheory.TreeChart.eval_of_isEmptyClass`: **they agree.**
-/

open Set Function Filter Metric Knot GlFoam FoamCat Lasagna
open scoped ContDiff Topology Manifold DirectSum

noncomputable section

namespace FurtherTheory.TreeChart

variable {N : ℕ} {k : Type} [CommRing k]

section foams

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

open KhovanovStudies.LasagnaAlgebra in
/-- Over the empty diagram every class of the empty foam is the chosen one. -/
theorem eq_emptyUnit_of_isEmptyClass {y : KhR N k Witness.emptyDiagram} (hy : IsEmptyClass N k y) :
    y = emptyUnit N k := by
  obtain ⟨i, j, r, F, c, hF, hc, rfl⟩ := hy
  obtain rfl : i = 0 := by
    rw [← r.2]
    simp [DrawnDiagram.stateDegree]
  obtain rfl : r = emptyState := Subtype.ext ((EmptyMovie.state_facts _).2 _)
  obtain rfl : F = emptyStateFoam := Witness.eq_of_numTriangles_eq_zero _ _ hF
    (emptyFoamInto_spec (N := N) (Crossingless.emptyDiagram_resolution _)).1
  by_cases hj : j = 0
  · subst hj
    exact congrArg _ (congrArg _ (Subtype.ext hc : c = emptyCycle N k))
  · have h0 : c.1 = 0 := (Submodule.mem_bot k).1 ((emptyChains N k).2 j hj ▸ c.2.1)
    have : Subsingleton k := by
      by_contra h
      have := not_subsingleton_iff_nontrivial.1 h
      refine emptyUnit_ne_zero N k ?_
      rw [emptyUnit, show emptyCycle N k = (0 : k) • emptyCycle N k from
        Subtype.ext (hc.symm.trans (h0.trans (zero_smul k _).symm)), classOf_smul, zero_smul]
    have := Module.subsingleton k (KhR N k Witness.emptyDiagram)
    exact Subsingleton.elim _ _

/-- Over a diagram without segments the class of the empty foam is unique. -/
theorem eq_of_isEmptyClass {D : DrawnDiagram} (hD : D.numEdges = 0) {y y' : KhR N k D}
    (hy : IsEmptyClass N k y) (hy' : IsEmptyClass N k y') : y = y' := by
  obtain rfl := EmptyMovie.diagram_eq_empty D hD
  rw [eq_emptyUnit_of_isEmptyClass hy, eq_emptyUnit_of_isEmptyClass hy']

open KhovanovStudies.LasagnaAlgebra in
/-- Over a diagram without segments the class of the empty foam has bidegree `(0, 0)` and is a
right unit. -/
theorem isSplitProduct_of_isEmptyClass {D : DrawnDiagram} (hD : D.numEdges = 0) {y : KhR N k D}
    (hy : IsEmptyClass N k y) :
    y ∈ KhR.part N k D (0, 0) ∧ ∀ p, ∀ x ∈ KhR.part N k D p, IsSplitProduct N k x y x := by
  obtain rfl := EmptyMovie.diagram_eq_empty D hD
  obtain rfl := eq_emptyUnit_of_isEmptyClass hy
  refine ⟨emptyUnit_mem_part N k, fun p x hx => ?_⟩
  have hs : IsSideBySide Witness.emptyDiagram Witness.emptyDiagram Witness.emptyDiagram :=
    isSideBySide_empty fun e => e.elim0
  have hu : Witness.emptyDiagram.IsUncoloured := fun e => e.elim0
  have h := FurtherProofs.SplitProduct.isSplitProduct_splitMul N k hs hu hu hu hx
    (emptyUnit_mem_part N k)
  obtain ⟨a, rfl⟩ := exists_eq_smul_emptyUnit N k x
  rwa [map_smul, LinearMap.smul_apply, splitMul_emptyUnit hu hs] at h

end foams

/-- **The empty diagram is a unit**: put into the left one of two balls without surface it leaves
the identity. -/
theorem exists_isStraightSplit_unit (A : Theory.{0} k N) {p : ℤ × ℤ}
    (x : A.space emptySphereLink p) :
    ∃ (E : Lasagna.Diagram (fun _ : Bool => emptySphereLink) emptySphereLink) (d : Bool → ℤ × ℤ)
      (v : ∀ b, A.space emptySphereLink (d b)), IsStraightSplit E ∧
      DirectSum.of (fun q => A.space emptySphereLink q) (d false) (v false) = A.unitClass ∧
      DirectSum.of (fun q => A.space emptySphereLink q) (d true) (v true) =
        DirectSum.of (fun q => A.space emptySphereLink q) p x ∧
      DirectSum.of (fun q => A.space emptySphereLink q) (E.surface.degree N d)
        (A.evaluate E d v) = DirectSum.of (fun q => A.space emptySphereLink q) p x := by
  let _ := optionOrder Unit
  let a := Ball.affine (-sideCentre) (1 / 4) (by norm_num)
  let b := Ball.affine sideCentre (1 / 4) (by norm_num)
  have ha : a.image ⊆ Metric.ball 0 1 := affine_subset_ball (by rw [norm_neg, norm_sideCentre])
  have hb : b.image ⊆ Metric.ball 0 1 := affine_subset_ball norm_sideCentre.le
  let E₀ : Lasagna.Diagram (fun i : Option Unit => i.elim emptySphereLink fun _ => emptySphereLink)
      emptySphereLink :=
    Diagram.ofBalls (fun i => by cases i <;> rfl) (fun i => i.elim a fun _ => b)
      (fun i j hij => by
        rcases i with - | ⟨⟩ <;> rcases j with - | ⟨⟩
        · exact absurd rfl hij
        · exact disjoint_affine
        · exact disjoint_affine.symm
        · exact absurd rfl hij)
      fun i => by
        rcases i with - | ⟨⟩
        · exact ha
        · exact hb
  let E : Lasagna.Diagram (fun _ : Bool => emptySphereLink) emptySphereLink :=
    Diagram.ofBalls (fun _ => rfl) (fun i => bif i then b else a)
      (fun i j hij => by
        rcases i <;> rcases j
        · exact absurd rfl hij
        · exact disjoint_affine
        · exact disjoint_affine.symm
        · exact absurd rfl hij)
      fun i => by
        rcases i
        · exact ha
        · exact hb
  let D : Lasagna.Diagram (fun _ : Unit => emptySphereLink) emptySphereLink :=
    Diagram.ofBalls (fun _ => rfl) (fun _ => b) (fun i j hij => absurd (Subsingleton.elim i j) hij)
      fun _ => hb
  let D' : Lasagna.Diagram (fun _ : Unit => emptySphereLink) emptySphereLink :=
    Diagram.ofBalls (fun _ => rfl) (fun _ => Ball.affine 0 (1 / 4) (by norm_num))
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
      fun _ => affine_subset_ball (by norm_num)
  have hrad : D'.IsRadial := ⟨1 / 4, by norm_num, by norm_num, fun q _ => zero_add _,
    by simp [D', Diagram.ofBalls, Surface.empty],
    by simp [D', Diagram.ofBalls, Surface.empty, OrientedFramedLink.empty]⟩
  obtain ⟨f, hfb, hfo, hfs, hfc⟩ := exists_recentre
  -- the right ball is moved to the middle
  have h₁ := (A.of_evaluate_eq_of_isCarriedTo D D' (f := f) (e := Equiv.refl _)
    (g := fun _ => Diffeomorph.refl _ _ ∞)
    ⟨by simp [D, D', Diagram.ofBalls, Surface.empty],
      by simp [D, D', Diagram.ofBalls, Surface.empty],
      by simp [D, D', Diagram.ofBalls, Surface.empty],
      fun _ => (image_image f _ _).trans
        (image_congr fun q hq => (hfc q hq).trans (zero_add _).symm),
      fun _ q => (hfc q (sphere_subset_closedBall q.2)).trans (zero_add _).symm,
      fun _ => Manifold.Orientation.preserves_diffeomorph_refl _,
      fun _ => SphereLink.isMappedTo_refl _⟩
    hfo hfb hfs (d := fun _ => p) (d' := fun _ => p) (v := fun _ => x) (v' := fun _ => x)
    fun i => congrArg _ (A.transport_refl' _ _ _ _ _).symm).symm.trans
    (A.evaluate_radial' D' hrad p x)
  rw [koszulSign_refl, Units.val_one, one_smul] at h₁
  -- the left ball is filled
  have h₂ := A.of_evaluate_eq_of_insertion_outer Diagram.noBalls E₀ D
    ⟨fun e => e.elim, fun _ _ _ => rfl,
      by simp [D, E₀, Diagram.ofBalls, Surface.empty, Diagram.noBalls],
      by simp [D, E₀, Diagram.ofBalls, Surface.empty, Diagram.noBalls],
      by simp [D, E₀, Diagram.ofBalls, Surface.empty, Diagram.noBalls]⟩ (fun _ => p) fun _ => x
  refine ⟨E, fun i => bif i then p else Diagram.noBalls.surface.degree N fun e : Empty => e.elim,
    fun i => match i with
      | false => A.evaluate Diagram.noBalls (fun e : Empty => e.elim) fun e => e.elim
      | true => x, ⟨fun i q _ => ?_, ?_⟩, rfl, rfl, ?_⟩
  · rcases i
    · show -sideCentre + (1 / 4 : ℝ) • q = _
      simp [sideCentre, splitCentre, PiLp.single_neg]
    · show sideCentre + (1 / 4 : ℝ) • q = _
      simp [sideCentre, splitCentre]
  · simp [E, Diagram.ofBalls, Surface.empty]
  · refine Eq.trans ?_ (h₂.symm.trans h₁)
    let e : Option Unit ≃ Bool := ⟨Option.isSome, fun i => bif i then some () else none,
      fun i => by rcases i with - | ⟨⟩ <;> rfl, fun i => by cases i <;> rfl⟩
    refine (A.of_evaluate_eq_of_isCarriedTo E₀ E (f := Diffeomorph.refl _ _ ∞) (e := e)
      (g := fun _ => Diffeomorph.refl _ _ ∞)
      ⟨by simp [E, E₀, Diagram.ofBalls, Surface.empty],
        by simp [E, E₀, Diagram.ofBalls, Surface.empty],
        by simp [E, E₀, Diagram.ofBalls, Surface.empty],
        fun i => ?_, fun i q => ?_, fun _ => Manifold.Orientation.preserves_diffeomorph_refl _,
        fun i => ?_⟩ (Manifold.Orientation.preserves_diffeomorph_refl _)
      (by simp [Diffeomorph.coe_refl]) (fun _ _ => rfl)
      (d := fun i => i.elim (Diagram.noBalls.surface.degree N fun e : Empty => e.elim) fun _ => p)
      (v := fun i => match i with
        | none => A.evaluate Diagram.noBalls (fun e : Empty => e.elim) fun e => e.elim
        | some _ => x) fun i => ?_).trans ?_
    · rcases i with - | ⟨⟩ <;> exact image_id _
    · rcases i with - | ⟨⟩ <;> rfl
    · rcases i with - | ⟨⟩ <;> exact SphereLink.isMappedTo_refl _
    · rcases i with - | ⟨⟩ <;> exact congrArg _ (A.transport_refl' _ _ _ _ _).symm
    · have he : StrictMono e := fun i j hij => by
        rcases i with - | ⟨⟩ <;> rcases j with - | ⟨⟩
        · exact absurd hij (lt_irrefl _)
        · exact Bool.false_lt_true
        · exact absurd hij (not_lt_bot (α := WithBot Unit))
        · exact absurd hij (lt_irrefl _)
      rw [koszulSign_of_strictMono he, Units.val_one, one_smul]
      exact congrArg _ (congrArg _ (funext fun i => by cases i <;> rfl))

variable {A : Theory.{0} k N}
  {e : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link →
    ∀ p : ℤ × ℤ, A.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p)}

/-- Elements that agree among all bidegrees are read as the same class. -/
theorem coe_eq_of_of_eq {X : DrawnLink} {K : SphereLink} (hK : IsVerticalLink K X.link)
    {p q : ℤ × ℤ} {x : A.space K p} {y : A.space K q}
    (h : DirectSum.of (fun p => A.space K p) p x = DirectSum.of (fun p => A.space K p) q y) :
    (e X K hK p x).1 = (e X K hK q y).1 := by
  classical
  by_cases hpq : p = q
  · subst hpq
    rw [DirectSum.of_injective (β := fun p => A.space K p) p h]
  · obtain rfl : x = 0 := by
      simpa [DirectSum.of_eq_of_ne _ _ _ hpq] using congrArg (· p) h
    obtain rfl : y = 0 := by
      simpa [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hpq)] using (congrArg (· q) h).symm
    simp

/-- **The diagram without balls and without surface has the class of the empty foam as its
value.** -/
theorem eval_of_isEmptyClass (hA : IsReading A e) {Y : DrawnLink} (hY : Y.numComponents = 0)
    {L : Fin 0 → SphereLink} {T : SphereLink} (hT : IsVerticalLink T Y.link)
    (D : Lasagna.Diagram L T) (hD : D.surface.carrier = ∅) (d : Fin 0 → ℤ × ℤ)
    (v : ∀ i, A.space (L i) (d i)) {y : KhR N k Y.diagram} (hy : IsEmptyClass N k y) :
    (e Y T hT _ (A.evaluate D d v)).1 = y := by
  have hYc : Y.link.carrier = ∅ := iUnion_eq_empty.2 fun i => absurd i.isLt (by omega)
  have hYd : Y.diagram.numEdges = 0 := by
    rw [(EmptyMovie.facts_of_carrier_eq_empty Y hYc).2]
  obtain ⟨hy₀, hunit⟩ := isSplitProduct_of_isEmptyClass hYd hy
  obtain rfl : T = emptySphereLink := (OrientedFramedLink.eq_empty_iff_carrier_eq_empty T).2 <| by
    have h := D.crosses_standard'.1
    rw [hD, empty_inter] at h
    exact image_eq_empty.1 h.symm
  obtain ⟨q, hq⟩ : ∃ q, framedDegree N Y q = (0, 0) :=
    ⟨(0, 0 - ((N : ℤ) - 1) * ∑ c, Y.diagram.crossingSign c), by simp [framedDegree]⟩
  obtain ⟨w, hw⟩ := (e Y _ hT q).surjective ⟨y, hq.symm ▸ hy₀⟩
  obtain ⟨E, d', v', hE, hf, ht, hv⟩ := exists_isStraightSplit_unit A w
  have hu : DirectSum.of (fun p => A.space emptySphereLink p) _ (A.evaluate D d v) =
      A.unitClass := by
    let r := Equiv.equivOfIsEmpty (Fin 0) Empty
    obtain rfl : L = fun i => (r i).elim := funext fun i => i.elim0
    obtain rfl : d = fun i => (r i).elim := funext fun i => i.elim0
    obtain rfl : v = fun i => (r i).elim := funext fun i => i.elim0
    exact (A.evaluate_isotopic' (Diagram.noBalls.reindex r) D
      (Diagram.isIsotopicRel_of_carrier_eq_empty (fun i => i.elim0) rfl hD) _ _).trans
      (A.of_evaluate_reindex Diagram.noBalls r (fun i => i.elim0) (fun e : Empty => e.elim)
        fun e => e.elim)
  have hside : IsSplitUnion Y Y Y := by
    refine ⟨by simp [hYc], by simp [hYc], (union_self _).symm, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    rw [(EmptyMovie.facts_of_carrier_eq_empty Y hYc).2]
    exact KhovanovStudies.LasagnaAlgebra.isSideBySide_empty fun e => e.elim0
  have h₁ := hA.split Y Y Y (fun _ => emptySphereLink) emptySphereLink hT hT hT E hside hE d' v'
    (e Y _ hT _ (v' false)).1 (by
      rw [coe_eq_of_of_eq hT ht, hw]
      exact hunit _ _ (e Y _ hT _ (v' false)).2)
  rw [coe_eq_of_of_eq hT (hu.trans hf.symm), ← h₁, coe_eq_of_of_eq hT hv, hw]

end FurtherTheory.TreeChart

end
