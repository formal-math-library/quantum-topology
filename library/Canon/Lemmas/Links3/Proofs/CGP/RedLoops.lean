/-
Loops added to a closed graph along a framed link.
-/
import Canon.Bridge.Proofs.Export.CGP.UnionPicture
import Canon.Bridge.Proofs.Surgery.VectorFramed
import Canon.DGGPR.Proofs.ClosedInvariant.TradeBands
import Canon.Lemmas.Export.CGP.WithLoops
import Canon.Lemmas.Links3.Proofs.RibbonGraph.DiagramImage
import Canon.Lyubashenko.Proofs.Bichrome.SurgeryLaws

/-!
# Graphs with red loops

The proofs of the surgery formula for bichrome graphs add loops of one colour to a closed graph
along a framed link.  The result is the union of the graph and the framed link, up to isotopy: the
vectors of the framing lie in the bands of the proofs and are normal to the official ones, so the
bands differ by a quarter turn.

## Main results

* `Published3.Links.exists_isPictureOf_redLoops`: graphs of space.
* `Published3.Links.isUnionWithLink_spaceGraph`: unions in the cube are unions in space.
* `Published3.Links.exists_isPictureOf_redLoops_of_isWithLoops`: graphs of the cube.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open Canon.RibbonValue (redLoops)
open Canon.Skein.RibbonLevel (ClosedGraph)
open RibbonSkein.OtherBridge (IsPictureOf frame3 isPositiveFrame_frame3_euclidean_iff)
open scoped Manifold ContDiff Real

noncomputable section

namespace Published3.Links

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {n : ℕ}
  {L : Knot.FramedLink E3 n} {A U : InManifold C (Manifold.Orientation.euclidean 3)}

/-- A positive frame stays positive when its first vector is divided by a positive number, and its
last vector is multiplied by one and changed by a multiple of the first. -/
private theorem isPositiveFrame_combine {p q a v W N N' : E3} {c x y : ℝ} (w : ℝ) (hc : 0 < c)
    (ha : a = c • v) (hN : N' = N) (hx : 0 < x) (hy : 0 < y)
    (h : Canon.IsPositiveFrame ((Manifold.Orientation.euclidean 3).toFun p)
      (frame3 (x := p) a W N')) :
    Canon.IsPositiveFrame ((Manifold.Orientation.euclidean 3).toFun q)
      (frame3 (x := q) (x • v) W (y • N + w • v)) := by
  subst ha hN
  have h := (isPositiveFrame_frame3_euclidean_iff _ _ _ _).1 h
  refine (isPositiveFrame_frame3_euclidean_iff _ _ _ _).2 ?_
  refine lt_of_lt_of_eq (mul_pos (mul_pos (div_pos hx hc) hy) h) ?_
  simp
  field_simp
  ring

/-- **Red loops.** Let a closed graph `G` of the proofs have the picture `A`.  The union of `A` and
a framed link, all components coloured `ρ`, is a picture of a closed graph isotopic to `G` with
red loops along the framed link. -/
theorem exists_isPictureOf_redLoops {G : ClosedGraph C} {ρ : C} (hA : IsPictureOf G A)
    (hU : Export.IsUnionWithLink A L (fun _ => ρ) U) :
    ∃ (hd : Disjoint L.toPeriodOneFramed.toFramedLink.image G.1.image) (G' : ClosedGraph C),
      IsPictureOf G' U ∧ G'.IsIsotopic (redLoops ρ G L.toPeriodOneFramed hd) := by
  set K := L.toPeriodOneFramed
  have hdK : Disjoint K.toLink.image G.1.image := by
    refine disjoint_left.2 fun x hx hG => ?_
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact hU.1 i (2 * π * t) ((InManifold.support_eq_carrier A).symm ▸ hA.carrier_eq ▸ hG)
  choose ν hν hhom hbent hpos using fun i => DGGPR.Spanning.exists_framing_bent (K.smooth i)
    (K.periodic i) (K.deriv_ne_zero i) (K.isFraming i) (c := fun _ => 0) contDiff_const
    (fun _ => ⟨le_rfl, zero_le_one⟩) 0 (fun _ h => (lt_irrefl _ h).elim)
  clear hbent
  let K' : Canon.SpatialFramedLink := ⟨K.toLink, ν, hν⟩
  have hd : Disjoint K.toFramedLink.image G.1.image := K.toFramedLink_image_eq ▸ hdK
  have hd' : Disjoint K'.toFramedLink.image G.1.image := K'.toFramedLink_image_eq ▸ hdK
  have hder (i t) : deriv (K.curve i) t = (2 * π) • deriv (L.toFun i) (2 * π * t) :=
    Knot.Link.deriv_curve_comp_const_mul (L.toFun i) (2 * π) t
  have hvel (i t) : (Canon.curveVelocity (𝓡 3) (K.curve i) t : E3) =
      (2 * π) • deriv (L.toFun i) (2 * π * t) := by
    rw [← hder, ← fderiv_apply_one_eq_deriv]
    exact congrArg (fun f : ℝ →L[ℝ] E3 => f 1) mfderiv_eq_fderiv
  have ht (t : ℝ) : 2 * π * (t / (2 * π)) = t := by field_simp
  have hsmul (x : ℝ) (v : E3) : x • v = (x / (2 * π)) • (2 * π) • v := by
    rw [smul_smul, div_mul_cancel₀ _ Real.two_pi_pos.ne']
  refine ⟨hd, redLoops ρ G K' hd', Export.UnionPicture.isPictureOf_withLoops hd' hA hU.2.1 hU.2.2
    ?_ ?_, (Canon.RibbonValue.withLoops_isIsotopic_of_framings G K ν hν hhom _ hd hd').symm⟩
  · rintro _ ⟨i, t, x, hx, y, hy, w, rfl⟩
    refine ⟨i, t / (2 * π), x / (2 * π), by positivity, congrArg (L.toFun i) (ht t).symm, ?_, rfl,
      isPositiveFrame_combine w Real.two_pi_pos ((hder i _).trans (by rw [ht]))
        (congrArg (L.framing i) (ht t)) hx hy (hpos i (t / (2 * π)))⟩
    exact (hsmul x _).trans (congrArg ((x / (2 * π)) • ·) ((hvel i _).trans (by rw [ht])).symm)
  · intro i t r hr
    refine ⟨L.framing i (2 * π * t), i, 2 * π * t, r * (2 * π), by positivity, 1, one_pos, 0, ?_⟩
    refine sigma_tangent_ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · exact (congrArg (r • ·) (hvel i t)).trans (smul_smul _ _ _)
    · rw [one_smul, zero_smul, add_zero]

/-- The loops of a union miss the graph. -/
private theorem notMem_support_of_isWithLoops {D Λ : Diagram (∅ : Boundary C) ∅} {c : Fin n → C}
    {κ : Fin n → Fin Λ.graph.ribbons} (h : Export.IsWithLoops D L c Λ κ) (i : Fin n) (t : ℝ) :
    Export.spaceCoords (L.toFun i t) ∉ D.support := by
  obtain ⟨hann, -, -, hp⟩ := h.2.1 i
  obtain ⟨s, hs, hst⟩ := (Λ.annular_periodic _ hann).1.exists_mem_Ico₀ one_pos (t / (2 * π))
  rw [show Export.spaceCoords (L.toFun i t) = Λ.strand (κ i) s by
    rw [← hst, (hp _).1, mul_div_cancel₀ t Real.two_pi_pos.ne']]
  rintro (hG | hG)
  · obtain ⟨r, u, hu, he⟩ := mem_iUnion.1 hG
    have hz : (D.strand r u, ((1 : ℝ) * outward (D.graph.dir r)) • deriv (D.strand r) u,
        (1 : ℝ) • D.framing r u + (0 : ℝ) • deriv (D.strand r) u, D.colouring.ribbon r) ∈
          D.figure.1 :=
      ⟨r, u, hu, 1, one_pos, 1, one_pos, 0, rfl⟩
    rw [← h.2.2] at hz
    exact hz.2 i s he
  · obtain ⟨k, q, hq, he⟩ := mem_iUnion.1 hG
    have hw : (unitSquare.domRestrict (D.plaque k), Arrow.mk (D.colouring.coupon k)) ∈
        D.figure.2 := ⟨k, rfl⟩
    rw [← h.2.2] at hw
    obtain ⟨k', hk'⟩ := hw
    obtain ⟨e, top, hleg, -⟩ := Λ.strand_plaque (κ i) k' s q (Ico_subset_Icc_self hs) hq
      (he.symm.trans (congrFun (congrArg Prod.fst hk') ⟨q, hq⟩).symm)
    exact Λ.graph.annular_not_leg _ _ _ _ hann hleg

/-- The union of a closed ribbon diagram of the cube and a framed link is their union in space. -/
theorem isUnionWithLink_spaceGraph {D Λ : Diagram (∅ : Boundary C) ∅} {c : Fin n → C}
    {κ : Fin n → Fin Λ.graph.ribbons} (h : Export.IsWithLoops D L c Λ κ) :
    Export.IsUnionWithLink (spaceGraph D) L c (spaceGraph Λ) := by
  have hback (x : E3) : Skein.ofCoords3 (Export.spaceCoords x) = x := by
    ext k
    fin_cases k <;> rfl
  have hd (p v : ℝ × ℝ × ℝ) : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) Skein.ofCoords3 p v : E3) =
      Skein.ofCoords3 v := by
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  have hv (i : Fin n) (s : ℝ) : Skein.ofCoords3 (deriv (fun s => Export.spaceCoords
      (L.toFun i (2 * π * s))) s) = (2 * π) • deriv (L.toFun i) (2 * π * s) := by
    rw [(Export.component_spec L i).2.2, map_smul, hback]
  have hfig := h.figure_eq_union
  refine ⟨fun i t ht => ?_, ?_, ?_⟩
  · rw [spaceGraph, InManifold.Drawing.support_graph] at ht
    obtain ⟨p, hp, hpt⟩ := ht
    refine notMem_support_of_isWithLoops h i t ?_
    rw [← hpt]
    exact hp
  · exact congrArg (fun F : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C) =>
      {w : (unitSquare → E3) × Arrow C | ∃ w₀ ∈ F, w.2 = w₀.2 ∧
        IsSameCoupon (Skein.ofCoords3 ∘ w₀.1) w.1}) (congrArg Prod.snd hfig :)
  · change (Figure.image (𝓡 3) Skein.ofCoords3 Λ.figure).1 =
      (Figure.image (𝓡 3) Skein.ofCoords3 D.figure).1 ∪ _
    rw [hfig]
    refine (image_union _ _ _).trans (congrArg₂ (· ∪ ·) rfl (Set.ext fun z => ⟨?_, ?_⟩))
    · rintro ⟨_, hz, rfl⟩
      obtain ⟨i, s, -, a, ha, b, hb, e, rfl⟩ := mem_iUnion.1 hz
      refine ⟨i, 2 * π * s, a * (2 * π), by positivity, b, hb, e * (2 * π), ?_⟩
      refine sigma_tangent_ext (hback _) (Prod.ext ?_ (Prod.ext ?_ rfl))
      · refine (hd _ _).trans ((map_smul Skein.ofCoords3 _ _).trans ?_)
        rw [hv, smul_smul, mul_one]
      · refine (hd _ _).trans ((map_add Skein.ofCoords3 _ _).trans ?_)
        rw [map_smul, map_smul, hback, hv, smul_smul]
    · rintro ⟨i, t, x, hx, y, hy, w, rfl⟩
      obtain ⟨s, k, hs, rfl⟩ : ∃ (s : ℝ) (k : ℤ), s ∈ Icc (0 : ℝ) 1 ∧
          t = 2 * π * s + k * (2 * π) :=
        ⟨Int.fract (t / (2 * π)), ⌊t / (2 * π)⌋, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by
          rw [Int.fract]
          field_simp
          ring⟩
      have hp := L.toLink.periodic i |>.int_mul k
      have hder : deriv (L.toFun i) (2 * π * s + k * (2 * π)) = deriv (L.toFun i) (2 * π * s) := by
        rw [← deriv_comp_add_const]
        exact congrArg (fun f => deriv f (2 * π * s)) (funext hp)
      refine ⟨_, mem_iUnion.2 ⟨i, s, hs, x / (2 * π), by positivity, y, hy, w / (2 * π), rfl⟩,
        sigma_tangent_ext ((hback _).trans (hp _).symm) (Prod.ext ?_ (Prod.ext ?_ rfl))⟩
      · refine (hd _ _).trans ((map_smul Skein.ofCoords3 _ _).trans ?_)
        rw [hv, smul_smul, mul_one, div_mul_cancel₀ _ Real.two_pi_pos.ne', hder]
      · refine (hd _ _).trans ((map_add Skein.ofCoords3 _ _).trans ?_)
        rw [map_smul, map_smul, hback, hv, smul_smul, div_mul_cancel₀ _ Real.two_pi_pos.ne', hder,
          (L.periodic_framing i).int_mul k]

/-- **Red loops in the cube.** Let a closed graph `G` of the proofs have the closed ribbon diagram
`D` of the cube as its picture.  The union of `D` and a framed link, all components coloured `ρ`,
is a picture of a closed graph isotopic to `G` with red loops along the framed link. -/
theorem exists_isPictureOf_redLoops_of_isWithLoops {D Λ : Diagram (∅ : Boundary C) ∅}
    {κ : Fin n → Fin Λ.graph.ribbons} {G : ClosedGraph C} {ρ : C}
    (hG : IsPictureOf G (spaceGraph D)) (h : Export.IsWithLoops D L (fun _ => ρ) Λ κ) :
    ∃ (hd : Disjoint L.toPeriodOneFramed.toFramedLink.image G.1.image) (G' : ClosedGraph C),
      IsPictureOf G' (spaceGraph Λ) ∧
        G'.IsIsotopic (redLoops ρ G L.toPeriodOneFramed hd) :=
  exists_isPictureOf_redLoops hG (isUnionWithLink_spaceGraph h)

end Published3.Links

end
