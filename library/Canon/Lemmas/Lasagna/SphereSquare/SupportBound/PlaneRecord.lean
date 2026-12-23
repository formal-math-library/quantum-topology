/-
Plane records of framed links: a closed braid with a downward field and the record of its frame.
-/
import Canon.Lemmas.BarNatan.CodeRecord
import Canon.Lemmas.BarNatan.PlaneRecord
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Braid.ClosedBraidDiagram
import Canon.Lemmas.Braid.UprightTwist
import Canon.Lemmas.Diagram.BlackboardWrithe
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.FramedTwist
import Canon.Lemmas.Knot.PushoffOther
import Canon.Lemmas.Lasagna.SphereSquare.NormalForm

/-!
# Plane records of framed links

By Alexander's theorem a framed link is isotopic to a closed braid with the vertical field, and
turning the field half a turn about the velocity makes it point down.  The code of the diagram of
the closed braid has a plane record, whose writhe is the total linking number of the framed link
with its push-off: both are `4π⁻¹` times a sum of linking integrals.

## Main results

* `Knot.FramedLink.IsotopicB.eventually_sum_linkingIntegral_pushoff_eq`: the total linking with
  the push-off is an invariant of framed isotopy.
* `Diagram.PlaneDiagram.IsProjectionOf.eventually_sum_linkingIntegral_add_vertical`: for the
  vertical field it is the writhe of the diagram.
* `Lasagna.SphereSquare.exists_isPlaneRecord_isotopicB`: the plane record of a framed link.
-/

open scoped Manifold ContDiff Topology
open Filter Set

noncomputable section

/-- The total linking with the push-off is the same for isotopic framed links. -/
theorem Knot.FramedLink.IsotopicB.eventually_sum_linkingIntegral_pushoff_eq {n : ℕ}
    {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : K.IsotopicB K') :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∑ i, ∑ j, Knot.linkingIntegral (K.toFun i) (K.pushoff j ε) =
        ∑ i, ∑ j, Knot.linkingIntegral (K'.toFun i) (K'.pushoff j ε) := by
  have hev : ∀ i j, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Knot.linkingIntegral (K.toFun i) (K.pushoff j ε) =
        Knot.linkingIntegral (K'.toFun i) (K'.pushoff j ε) := fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · obtain ⟨δ, hδ, hd⟩ := h.exists_pos_forall_linkingIntegral_pushoff_eq
      filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε using hd ε hε.1 hε.2 i
    · filter_upwards [K.toLink.eventually_linkingIntegral_pushOff_of_ne
          (v := K.framing) (fun l => ⟨K.contDiff_framing l, K.periodic_framing l⟩) K.not_tangent
          hij,
        K'.toLink.eventually_linkingIntegral_pushOff_of_ne (v := K'.framing)
          (fun l => ⟨K'.contDiff_framing l, K'.periodic_framing l⟩) K'.not_tangent hij]
        with ε a b
      exact a.trans ((h.toLink.linkingIntegral_eq hij).trans b.symm)
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => hev i j] with ε hε
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hε i j

/-- The total linking of a link over a plane diagram with its vertical push-off is the writhe of
the diagram. -/
theorem Diagram.PlaneDiagram.IsProjectionOf.eventually_sum_linkingIntegral_add_vertical {n : ℕ}
    {D : Diagram.PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsProjectionOf L) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∑ i, ∑ j, Knot.linkingIntegral (L i) (fun t => L j t + ε • Diagram.vertical) =
        4 * Real.pi * (D.writhe : ℝ) := by
  have hev : ∀ i j, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Knot.linkingIntegral (L i) (fun t => L j t + ε • Diagram.vertical) =
        4 * Real.pi * ((∑ᶠ p ∈ D.overCrossings i j, D.localWrithe p : ℤ) : ℝ) :=
      fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · obtain ⟨δ, hδ, hd⟩ := hD.exists_pos_linkingIntegral_self_add_vertical i
      filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε using hd ε hε.1 hε.2
    · filter_upwards [L.eventually_linkingIntegral_pushOff_of_ne
        (v := fun _ _ => Diagram.vertical) (fun _ => ⟨contDiff_const, fun _ => rfl⟩)
        hD.vertical_ne_smul_deriv hij] with ε hε
      rw [hε, hD.linkingIntegral_eq_over hij, D.overCrossings_of_ne hij]
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => hev i j] with ε hε
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hε i j,
    D.writhe_eq_sum_overCrossings, Fintype.sum_prod_type]
  push_cast
  simp only [Finset.mul_sum]

/-- The downward vertical field is nowhere tangent to a link over a plane diagram. -/
theorem Diagram.PlaneDiagram.IsProjectionOf.neg_vertical_ne_smul_deriv {n : ℕ}
    {D : Diagram.PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsProjectionOf L)
    (i : Fin n) (t c : ℝ) : -Diagram.vertical ≠ c • deriv (L i) t := fun h =>
  hD.vertical_ne_smul_deriv i t (-c) (by rw [neg_smul, ← h, neg_neg])

/-- Over a plane diagram the upward and the downward vertical fields give isotopic framed links:
the field is turned through the horizontal normal. -/
theorem Diagram.PlaneDiagram.IsProjectionOf.blackboard_isotopic_neg_vertical {n : ℕ}
    {D : Diagram.PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsProjectionOf L) :
    (Knot.FramedLink.blackboard L Diagram.vertical hD.vertical_ne_smul_deriv).IsotopicB
      (Knot.FramedLink.blackboard L (-Diagram.vertical) hD.neg_vertical_ne_smul_deriv) := by
  refine Knot.FramedLink.isotopic_of_framing_family _ _ (fun _ _ => rfl)
    (fun u i t => Real.sin (Real.pi * u) • Diagram.leftNormal (deriv (L i) t) +
      Real.cos (Real.pi * u) • Diagram.vertical) ?_ ?_ ?_ ?_ ?_
  · intro i
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Diagram.leftNormal (deriv (L i) p.2) :=
      (Diagram.contDiff_leftNormal (contDiff_infty_iff_deriv.1 (L.contDiff i)).2).comp
        contDiff_snd
    exact ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)).smul h2).add
      ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)).smul contDiff_const)
  · intro u _ i t
    simp only [Diagram.periodic_deriv_link L i t]
  · intro u _ i t c
    refine Diagram.leftNormal_combination_ne (hD.deriv_horizontal i t) ?_ c
    by_contra h
    push Not at h
    simpa [h.1, h.2] using Real.sin_sq_add_cos_sq (Real.pi * u)
  · intro i t
    simp
  · intro i t
    simp

/-- The writhe of the code of a record is the number of its positive crossings less that of its
negative ones. -/
private theorem writhe_toCode (D : BarNatan.OrientedTangleDiagram []) :
    D.toCode.1.writhe D.toCode.2 = (D.numPositive : ℤ) - D.numNegative := by
  have h : ∑ c, D.sign c = (D.numPositive : ℤ) - D.numNegative := by
    simp only [BarNatan.OrientedTangleDiagram.numPositive,
      BarNatan.OrientedTangleDiagram.numNegative, Finset.card_filter, Nat.cast_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold BarNatan.OrientedTangleDiagram.sign
    split_ifs <;> simp_all
  rw [← h]
  refine Finset.sum_congr rfl fun c _ => ?_
  have ho : D.toCode.1.oddOver c = D.oddOver c := by
    change (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == D.oddOver c) = D.oddOver c
    cases D.oddOver c <;> rfl
  unfold Diagram.PD.sign BarNatan.OrientedTangleDiagram.sign
  rw [ho]
  rfl

/-- A frame of the code of a record gives a plane record with the same code and link. -/
private theorem exists_isPlaneRecord_of_frame {T : BarNatan.OrientedTangleDiagram []}
    {X : Σ P : Diagram.PD, P.Orientation} (hX : T.toCode = X) (F : Knot.Frame X) :
    ∃ (D : BarNatan.OrientedTangleDiagram [])
      (F' : Knot.Frame D.toCode) (e : Fin F'.n ≃ Fin F.n),
      D.toCode = X ∧ D.IsPlaneRecord F' ∧ ∀ i t, F'.link i t = F.link (e i) t := by
  subst hX
  exact ⟨T.ofFrame F, T.frameOfFrame F, Equiv.refl _, rfl,
    BarNatan.OrientedTangleDiagram.isPlaneRecord_ofFrame T F, fun _ _ => rfl⟩

namespace Lasagna.SphereSquare

/-- **The plane record of a framed link.**  A framed link with framing number `w` is isotopic, up
to the numbering of the components, to the link of the frame of a plane record with the field
pointing down; the code of the record is a diagram of the link and its writhe is `w`. -/
theorem exists_isPlaneRecord_isotopicB {n : ℕ}
    (Lf : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) {w : ℤ}
    (hw : HasFramingNumber Lf w) :
    ∃ (D : BarNatan.OrientedTangleDiagram []) (F : Knot.Frame D.toCode) (σ : Fin F.n ≃ Fin n)
      (G : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n),
      D.IsPlaneRecord F ∧
      (∀ i t, G.toFun (σ i) t = F.link i t ∧
        G.framing (σ i) t = -EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∧
      Lf.IsotopicB G ∧ D.toCode.1.IsDiagramOf D.toCode.2 Lf.toLink ∧
      (D.numPositive : ℤ) - D.numNegative = w := by
  obtain ⟨L₁, h01, hbr⟩ := Lf.toLink.exists_isotopic_braided
  obtain ⟨K₁, rfl, hiso₁⟩ := Lf.exists_isotopic_of_link_isotopic h01
  have hbr₁ : Braid.IsBraided K₁.toLink := hbr
  obtain ⟨k, hk⟩ := K₁.exists_isotopic_twist (Braid.upright K₁.toLink hbr₁) fun _ _ => rfl
  obtain ⟨K₂, h₂, hiso₂⟩ := hbr₁.exists_upright_isotopic_twist k
  obtain ⟨N, wd, C, hC, ⟨f, hf⟩, hiso₃⟩ := h₂.exists_isClosedBraid_upright_isotopic
  have hiso : Lf.IsotopicB (Braid.upright C hC) :=
    hiso₁.trans (hk.trans (hiso₂.symm.trans hiso₃))
  have hP := hf.isProjectionOf_planeDiagram
  generalize hf.planeDiagram = P at hP
  obtain ⟨Q, o, comp, par, hm⟩ := Diagram.PD.exists_presents P
  obtain ⟨T, hT⟩ := BarNatan.OrientedTangleDiagram.exists_toCode_eq Q o
  obtain ⟨D, F, e, hD, hrec, hlink⟩ := exists_isPlaneRecord_of_frame hT
    ⟨n, C, P, hP, comp, par, hm, (Finite.equivFinOfCardEq hm.2.2.2.2.2.2.symm).symm⟩
  refine ⟨D, F, e, Knot.FramedLink.blackboard C (-Diagram.vertical)
      hP.neg_vertical_ne_smul_deriv, hrec, fun i t => ⟨(hlink i t).symm, rfl⟩,
    hiso.trans hP.blackboard_isotopic_neg_vertical, ?_, ?_⟩
  · rw [hD]
    exact ⟨P, ⟨comp, par, hm⟩, C, hiso.toLink, hP⟩
  have hwr : D.toCode.1.writhe D.toCode.2 = P.writhe := by
    rw [hD]
    exact Diagram.PD.Presents.writhe_eq ⟨comp, par, hm⟩
  rw [← writhe_toCode, hwr]
  obtain ⟨ε, h1, h2, h3⟩ := (hw.and (hiso.eventually_sum_linkingIntegral_pushoff_eq.and
    hP.eventually_sum_linkingIntegral_add_vertical)).exists
  have h4 := h1.symm.trans (h2.trans h3)
  exact_mod_cast (mul_left_cancel₀ (by positivity : (4 * Real.pi : ℝ) ≠ 0) h4).symm

end Lasagna.SphereSquare

end
