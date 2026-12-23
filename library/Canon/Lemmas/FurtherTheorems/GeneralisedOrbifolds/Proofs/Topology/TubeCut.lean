/-
Cutting a bordism of surfaces along the boundary of a tube.
-/
import Canon.Lemmas.Bordism.MorseModels
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Topology.SolidTorus
import Canon.Lemmas.FieldTheoryResults.RTDefect.EmbeddedPieces

/-!
# Cutting along the boundary of a tube

Surgery along a tube changes a bordism by one solid torus: the bordism before and the bordism after
the surgery are gluings of two solid tori with one and the same complement.

## Main results

* `BordismB.IsTubeSurgery.exists_isGluing`: the common complement of the two solid tori.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold FieldTheoryResults.RTDefect

noncomputable section

namespace BordismB

/-- The radius `1 + arctan s / π` of the standard collar of the unit circle. -/
def collarRadius (s : ℝ) : ℝ := 1 + Real.arctan s / Real.pi

/-- The radius is positive. -/
theorem collarRadius_pos (s : ℝ) : 0 < collarRadius s := by
  have h := Real.neg_pi_div_two_lt_arctan s
  have h2 : -1 < Real.arctan s / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]
    linarith [Real.pi_pos]
  unfold collarRadius
  linarith

/-- The derivative of the radius. -/
theorem hasDerivAt_collarRadius (s : ℝ) :
    HasDerivAt collarRadius (1 / (1 + s ^ 2) / Real.pi) s :=
  ((Real.hasDerivAt_arctan s).div_const Real.pi).const_add 1

/-- The standard collar of the unit circle of the plane is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_collarRadius_mul (p : ℝ × Circle) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × Circle => (collarRadius q.1 : ℂ) * (q.2 : ℂ)) p := by
  obtain ⟨s, w⟩ := p
  obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = w := ⟨_, Circle.exp_arg w⟩
  have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
      (Prod.map (id : ℝ → ℝ) Circle.exp) (s, θ) :=
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph s)
      (isLocalDiffeomorph_circleExp θ)
  refine isLocalDiffeomorphAt_of_comp_right (w := (s, θ)) (j := Prod.map (id : ℝ → ℝ) Circle.exp)
    h1 ?_
  have hd := (hasDerivAt_collarRadius s).hasFDerivAt.comp (s, θ)
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (s, θ)))
  have h2 := (hasFDerivAt_polar 1 (collarRadius s, θ)).comp (s, θ)
    (hd.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (s, θ))))
  have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ => polar 1 (collarRadius q.1, q.2) :=
    (contDiff_polar 1).comp ((contDiff_const.add
      ((Real.contDiff_arctan.comp contDiff_fst).div_const _)).prodMk contDiff_snd)
  have e : (fun q : ℝ × Circle => (collarRadius q.1 : ℂ) * (q.2 : ℂ)) ∘
      Prod.map (id : ℝ → ℝ) Circle.exp = fun q => polar 1 (collarRadius q.1, q.2) := by
    funext q
    simp [polar]
  rw [e, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  refine isLocalDiffeomorphAt_of_hasFDerivAt_bijective (Eventually.of_forall fun y => h3.contDiffAt)
    h2 ((bijective_polarFDeriv one_ne_zero (collarRadius_pos s).ne').comp ?_)
  have hc : (1 / (1 + s ^ 2) / Real.pi) ≠ 0 := by positivity
  show Bijective fun v : ℝ × ℝ => (v.1 * (1 / (1 + s ^ 2) / Real.pi), v.2)
  exact ⟨fun a b h => Prod.ext (mul_right_cancel₀ hc (Prod.mk.inj h).1) (Prod.mk.inj h).2,
    fun b => ⟨(b.1 / (1 / (1 + s ^ 2) / Real.pi), b.2), Prod.ext (div_mul_cancel₀ _ hc) rfl⟩⟩

variable {T : ClosedOrientedManifold 2}
  (e : T.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ circle.carrier × Circle)

/-- The standard bicollar of the boundary of the solid torus `‖x‖ ≤ 1` of `S¹ × ℂ`, read in the
coordinates `e`. -/
def tubeCollar (p : ℝ × T.carrier) : Circle × ℂ :=
  ((e p.2).2, (collarRadius p.1 : ℂ) * ((show Circle from (e p.2).1) : ℂ))

/-- In the middle the standard bicollar is the torus of pairs of units. -/
theorem tubeCollar_zero {s : ℝ} (hs : s = 0) (y : T.carrier) :
    tubeCollar e (-s, y) = ((e y).2, ((show Circle from (e y).1) : ℂ)) := by
  simp [tubeCollar, collarRadius, hs]

/-- The standard bicollar is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_tubeCollar (p : ℝ × T.carrier) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (tubeCollar e) p := by
  have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) ∞
      (Prod.map (id : ℝ → ℝ) e) p :=
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _)
      (e.isLocalDiffeomorph _)
  have h2 := (Diffeomorph.prodAssoc 𝓘(ℝ, ℝ) (𝓡 1) (𝓡 1) ℝ Circle Circle ∞).symm.isLocalDiffeomorph
    (Prod.map (id : ℝ → ℝ) e p)
  have h3 : IsLocalDiffeomorphAt ((𝓘(ℝ, ℝ).prod (𝓡 1)).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod (𝓡 1)) ∞
      (Prod.map (fun q : ℝ × Circle => (collarRadius q.1 : ℂ) * (q.2 : ℂ)) (id : Circle → Circle))
      ((Diffeomorph.prodAssoc 𝓘(ℝ, ℝ) (𝓡 1) (𝓡 1) ℝ Circle Circle ∞).symm
        (Prod.map (id : ℝ → ℝ) e p)) :=
    IsLocalDiffeomorphAt.prodMap (isLocalDiffeomorphAt_collarRadius_mul _)
      ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph _)
  exact ((h1.comp _ _ h2).comp _ _ h3).comp _ _
    ((Diffeomorph.prodComm 𝓘(ℝ, ℂ) (𝓡 1) ℂ Circle ∞).isLocalDiffeomorph _)

/-- The point of `S¹ × ℂ` at a point of the solid torus `D² × S¹`. -/
def tubePoint (ι : disc.carrier → ℂ) (w : CircleBordism.carrier disc) : Circle × ℂ :=
  ((CircleBordism.toProd disc w).2, ι (CircleBordism.toProd disc w).1)

section TubePoint

variable {ι : disc.carrier → ℂ} (hι : IsStandardDisc disc ι)
include hι

/-- The inclusion of the solid torus is smooth. -/
theorem contMDiff_tubePoint :
    ContMDiff (𝓡∂ (2 + 1)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (tubePoint ι) :=
  (contMDiff_snd.comp (CircleBordism.toProd disc).contMDiff).prodMk
    (hι.1.2.1.comp (contMDiff_fst.comp (CircleBordism.toProd disc).contMDiff))

/-- The inclusion of the solid torus is injective. -/
theorem injective_tubePoint : Injective (tubePoint ι) := fun a b h => by
  obtain ⟨h2, h1⟩ := Prod.mk.inj h
  exact (CircleBordism.toProd disc).injective (Prod.ext (hι.1.1 h1) h2)

/-- The solid torus is the part `‖x‖ ≤ 1` of `S¹ × ℂ`. -/
theorem range_tubePoint : range (tubePoint ι) = {p | ‖p.2‖ ≤ 1} := by
  ext ⟨z, x⟩
  constructor
  · rintro ⟨w, h⟩
    have : x ∈ range ι := ⟨_, congrArg Prod.snd h⟩
    rw [hι.2.1] at this
    exact mem_closedBall_zero_iff.1 this
  · intro h
    obtain ⟨d, rfl⟩ : x ∈ range ι := by
      rw [hι.2.1]
      exact mem_closedBall_zero_iff.2 h
    refine ⟨(CircleBordism.toProd disc).symm (d, z), ?_⟩
    rw [tubePoint, Diffeomorph.apply_symm_apply]

/-- The inclusion of the solid torus preserves the orientation. -/
theorem preserves_tubePoint : (CircleBordism.orientation disc).Preserves
    (Surface.circleOrientation.prod PlanarDomain.planeOrientation) (tubePoint ι) := by
  intro w
  have hd : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, ℂ) ι := hι.1.2.1.mdifferentiable (by simp)
  have h1 : (disc.orientation.prod Surface.circleOrientation).PreservesAt
      (PlanarDomain.planeOrientation.prod Surface.circleOrientation)
      (Prod.map ι (id : Circle → Circle)) (CircleBordism.toProd disc w) :=
    Orientation.PreservesAt.prodMap (hι.1.2.2.2 _) (Surface.circleOrientation.preservesAt_id _)
      (hd _) mdifferentiableAt_id
  have h2 : (PlanarDomain.planeOrientation.prod Surface.circleOrientation).PreservesAt
      (Surface.circleOrientation.prod PlanarDomain.planeOrientation) Prod.swap
      (Prod.map ι (id : Circle → Circle) (CircleBordism.toProd disc w)) :=
    Orientation.preserves_prod_swap_of_even _ _ (by simp) _
  have h3 := Orientation.PreservesAt.comp (x := CircleBordism.toProd disc w) h2 h1
    ((Diffeomorph.prodComm 𝓘(ℝ, ℂ) (𝓡 1) ℂ Circle ∞).mdifferentiable (by simp) _)
    ((hd _).prodMap mdifferentiableAt_id)
  exact Orientation.PreservesAt.comp (x := w) h3 (CircleBordism.preserves_toProd disc w)
    (((Diffeomorph.prodComm 𝓘(ℝ, ℂ) (𝓡 1) ℂ Circle ∞).mdifferentiable (by simp) _).comp _
      ((hd _).prodMap mdifferentiableAt_id))
    ((CircleBordism.toProd disc).mdifferentiable (by simp) w)

/-- Inside, the inclusion of the solid torus is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_tubePoint {w : CircleBordism.carrier disc}
    (hw : ‖(tubePoint ι w).2‖ < 1) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (tubePoint ι) w := by
  have h1 : IsLocalDiffeomorphAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ ι (CircleBordism.toProd disc w).1 :=
    IsPlanarEmbedding.isLocalDiffeomorphAt (W := disc) hι.1 (V := Metric.ball 0 1)
      Metric.isOpen_ball (by rw [hι.2.1]; exact Metric.ball_subset_closedBall)
      (mem_ball_zero_iff.2 hw)
  have h2 : IsLocalDiffeomorphAt ((𝓡∂ 2).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod (𝓡 1)) ∞
      (Prod.map ι (id : Circle → Circle)) (CircleBordism.toProd disc w) :=
    IsLocalDiffeomorphAt.prodMap h1 ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph _)
  exact (((CircleBordism.toProd disc).isLocalDiffeomorph w).comp _ _ h2).comp _ _
    ((Diffeomorph.prodComm 𝓘(ℝ, ℂ) (𝓡 1) ℂ Circle ∞).isLocalDiffeomorph _)

end TubePoint

section Collar

variable {ι : disc.carrier → ℂ} (hι : IsStandardDisc disc ι) {T : ClosedOrientedManifold 2}
  (e : T.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ circle.carrier × Circle)
  (he : T.orientation.Preserves (circle.orientation.prod Surface.circleOrientation) e)
include hι

/-- The collar of the boundary of the solid torus is the standard one. -/
theorem tubePoint_outCollar (p : EuclideanHalfSpace 1 × T.carrier) :
    tubePoint ι ((solidTorus e he).outCollar p) = tubeCollar e (-(p.1.1 0), p.2) := by
  have h := toProd_outCollar_prodCircleBordism disc emptyTimesCircle (fun x => isEmptyElim x) e he
    p.1 p.2
  refine Prod.ext (congrArg Prod.snd h)
    ((congrArg (fun q : disc.carrier × Circle => ι q.1) h).trans ((hι.2.2 _).trans ?_))
  rw [tubeCollar, collarRadius, Real.arctan_neg, neg_div, ← sub_eq_add_neg]

/-- Off its boundary the solid torus is the part `‖x‖ < 1` of `S¹ × ℂ`. -/
theorem norm_tubePoint_lt {w : (solidTorus e he).carrier}
    (hw : w ∉ (solidTorus e he).outCollar '' {p | p.1.1 0 = 0}) : ‖(tubePoint ι w).2‖ < 1 := by
  have hle : ‖(tubePoint ι w).2‖ ≤ 1 := (range_tubePoint hι).le (mem_range_self w)
  refine hle.lt_of_ne fun h => hw ?_
  let u : circle.carrier := (⟨(tubePoint ι w).2, mem_sphere_zero_iff_norm.2 h⟩ : Circle)
  refine ⟨(halfLineMk 0, e.symm (u, (tubePoint ι w).1)), halfLineCoord_mk_of_nonneg le_rfl,
    injective_tubePoint hι ((tubePoint_outCollar hι e he _).trans
      ((tubeCollar_zero e (halfLineCoord_mk_of_nonneg le_rfl) _).trans ?_))⟩
  show ((e (e.symm (u, _))).2, _) = _
  rw [e.apply_symm_apply]

end Collar

namespace IsTubeSurgery

section Tubes

variable {S S' : ClosedOrientedManifold 2} {V V' : BordismB S S'} {τ : Circle × ℂ → V.carrier}
  {σ : Circle × ℂ → V'.carrier} {ψ : V.carrier → V'.carrier} (h : IsTubeSurgery V V' τ σ ψ)
  {T : ClosedOrientedManifold 2}
  (e : T.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ circle.carrier × Circle)
  (he : T.orientation.Preserves (circle.orientation.prod Surface.circleOrientation) e)
include h

/-- The new tube with the direction of its circle reversed is a local diffeomorphism. -/
theorem isLocalDiffeomorph_turned : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ (2 + 1)) ∞
    fun p : Circle × ℂ => σ (p.1⁻¹, p.2) := fun p => by
  let c : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle := ⟨Equiv.inv Circle, contMDiff_inv _ _, contMDiff_inv _ _⟩
  have h1 : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (Prod.map c (id : ℂ → ℂ)) p :=
    IsLocalDiffeomorphAt.prodMap (c.isLocalDiffeomorph _)
      ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph _)
  exact h1.comp _ _ (h.isLocalDiffeomorph_newTube _)

/-- On the boundary of a tube the gluing map reads the coordinates after a quarter turn. -/
theorem map_tubeCollar (p : ℝ × T.carrier) : ψ (τ (tubeCollar e p)) =
    σ ((tubeCollar (e.trans quarterTurn) p).1⁻¹, (tubeCollar (e.trans quarterTurn) p).2) := by
  refine (h.map_tube (e p.2).2 (e p.2).1 _ (collarRadius_pos p.1)).trans (congrArg σ ?_)
  exact Prod.ext (inv_inv (G := Circle) (e p.2).1).symm rfl

/-- The boundary of the tube misses the core. -/
theorem tubeCollar_ne (p : ℝ × T.carrier) (z : Circle) : τ (tubeCollar e p) ≠ τ (z, 0) := by
  intro hz
  have h0 := congrArg Prod.snd (h.injective_tube hz)
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (collarRadius_pos p.1).ne')
    (Circle.coe_ne_zero (e p.2).1) h0

/-- The gluing map carries the collar of the one solid torus to that of the other. -/
theorem turned_outCollar {ι : disc.carrier → ℂ} (hι : IsStandardDisc disc ι)
    (p : EuclideanHalfSpace 1 × T.carrier) :
    σ ((tubePoint ι ((turnedSolidTorus e he).outCollar p)).1⁻¹,
      (tubePoint ι ((turnedSolidTorus e he).outCollar p)).2) =
    ψ (τ (tubePoint ι ((solidTorus e he).outCollar p))) :=
  (congrArg (fun p : Circle × ℂ => σ (p.1⁻¹, p.2))
    (tubePoint_outCollar hι (e.trans quarterTurn) _ p)).trans
    ((h.map_tubeCollar e _).symm.trans
      (congrArg (fun a => ψ (τ a)) (tubePoint_outCollar hι e he p)).symm)

include he in
/-- The new tube with the direction of its circle reversed preserves the orientation. -/
theorem preserves_turned : (Surface.circleOrientation.prod PlanarDomain.planeOrientation).Preserves
    V'.orientation fun p : Circle × ℂ => σ (p.1⁻¹, p.2) := by
  obtain ⟨ι, hι⟩ := disc_spec
  have hdι := (contMDiff_tubePoint hι).mdifferentiable (by simp)
  have hdτ : MDifferentiable ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ (2 + 1)) τ :=
    h.isLocalDiffeomorph_tube.contMDiff.mdifferentiable (by simp)
  have hdσ := h.isLocalDiffeomorph_turned.contMDiff.mdifferentiable (by simp)
  set p : EuclideanHalfSpace 1 × T.carrier := (halfLineMk 0, e.symm ((1 : Circle), (1 : Circle)))
  have hdN := (solidTorus e he).isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (by simp) p
  have hdN' :=
    (turnedSolidTorus e he).isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (by simp) p
  have hx : ∀ z, τ (tubePoint ι ((solidTorus e he).outCollar p)) ≠ τ (z, 0) := fun z => by
    rw [tubePoint_outCollar hι]
    exact h.tubeCollar_ne e _ z
  have hdψ := (h.isLocalDiffeomorphAt_map _ hx).mdifferentiableAt (by simp)
  have h1 := Orientation.PreservesAt.comp (x := p)
    (preserves_tubePoint hι ((turnedSolidTorus e he).outCollar p)).neg
    ((turnedSolidTorus e he).reverses_outCollar p) (hdι _) hdN'
  have h2 := Orientation.PreservesAt.comp (x := p)
    (preserves_tubePoint hι ((solidTorus e he).outCollar p)).neg
    ((solidTorus e he).reverses_outCollar p) (hdι _) hdN
  have h3 := Orientation.PreservesAt.comp (x := p) (h.preserves_tube _).neg h2 (hdτ _)
    ((hdι _).comp p hdN)
  have h4 := Orientation.PreservesAt.comp (x := p) (h.preservesAt_map _ hx).neg h3 hdψ
    ((hdτ _).comp p ((hdι _).comp p hdN))
  have e1 : ψ ∘ τ ∘ tubePoint ι ∘ (solidTorus e he).outCollar =
      (fun p : Circle × ℂ => σ (p.1⁻¹, p.2)) ∘ tubePoint ι ∘ (turnedSolidTorus e he).outCollar :=
    funext fun q => (h.turned_outCollar e he hι q).symm
  have h5 := Orientation.PreservesAt.of_comp_right h1 (e1 ▸ h4) (hdσ _) ((hdι _).comp p hdN')
  have h6 := Orientation.preservesAt_neg_neg_iff.1 h5
  exact fun x => h6.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    isPreconnected_univ (fun x _ => h.isLocalDiffeomorph_turned x) (mem_univ _) (mem_univ x)

/-- The solid torus is an embedded region of `V`. -/
theorem exists_isEmbeddedRegion {ι : disc.carrier → ℂ} (hι : IsStandardDisc disc ι) :
    ∃ δ, IsEmbeddedRegion V (solidTorus e he) (τ ∘ tubePoint ι) (τ ∘ tubeCollar e) δ := by
  have hd : MDifferentiable ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ (2 + 1)) τ :=
    h.isLocalDiffeomorph_tube.contMDiff.mdifferentiable (by simp)
  refine exists_isEmbeddedRegion_of_germ
    (h.isLocalDiffeomorph_tube.contMDiff.comp (contMDiff_tubePoint hι))
    (h.injective_tube.comp (injective_tubePoint hι)) (fun w hw => ⟨?_, ?_⟩)
    (fun y => (isLocalDiffeomorphAt_tubeCollar e _).comp _ _ (h.isLocalDiffeomorph_tube _))
    ⟨1, one_pos, fun p _ => congrArg τ (tubePoint_outCollar hι e he p)⟩ ?_
  · exact (isLocalDiffeomorphAt_tubePoint hι (norm_tubePoint_lt hι e he hw)).comp _ _
      (h.isLocalDiffeomorph_tube _)
  · exact Orientation.PreservesAt.comp (x := w) (h.preserves_tube _) (preserves_tubePoint hι w)
      (hd _) ((contMDiff_tubePoint hι).mdifferentiable (by simp) w)
  · rintro y ⟨w, hw⟩
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      ((IsLocalDiffeomorphAt.isInteriorPoint_iff (n := ∞) (by simp)
        (h.isLocalDiffeomorph_tube (tubePoint ι w))).1 BoundarylessManifold.isInteriorPoint) ?_
    rw [show τ (tubePoint ι w) = V.boundaryMap (Sum.inr y) from hw]
    show _ ∈ (𝓡∂ (2 + 1)).boundary V.carrier
    rw [← V.range_boundaryMap]
    exact mem_range_self _

end Tubes

/-- **Surgery changes a solid torus.**  A bordism from the empty surface and the bordism after
surgery along a tube are gluings of two solid tori with one complement. -/
theorem exists_isGluing {T R : ClosedOrientedManifold 2}
    {V V' : BordismB (ClosedOrientedManifold.empty 2) R} {τ : Circle × ℂ → V.carrier}
    {σ : Circle × ℂ → V'.carrier} {ψ : V.carrier → V'.carrier} (h : IsTubeSurgery V V' τ σ ψ)
    (e : T.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ circle.carrier × Circle)
    (he : T.orientation.Preserves (circle.orientation.prod Surface.circleOrientation) e) :
    ∃ C : BordismB T R, (∃ j₁ j₂, IsGluing (solidTorus e he) C V j₁ j₂) ∧
      ∃ j₁ j₂, IsGluing (turnedSolidTorus e he) C V' j₁ j₂ := by
  obtain ⟨ι, hι⟩ := disc_spec
  obtain ⟨δ, hreg⟩ := h.exists_isEmbeddedRegion e he hι
  obtain ⟨C, j₂, g, -, hr₂, ε, hε, hc₂⟩ :=
    hreg.exists_complement ⟨1, one_pos, fun p => isEmptyElim p.2⟩
  have hmem : ∀ (z : Circle) (a : ℂ), ‖a‖ ≤ 1 → ∃ w, tubePoint ι w = (z, a) := fun z a ha =>
    (range_tubePoint hι).ge (show ((z, a) : Circle × ℂ) ∈ {p : Circle × ℂ | ‖p.2‖ ≤ 1} from ha)
  have hle : ∀ w, ‖(tubePoint ι w).2‖ ≤ 1 := fun w => (range_tubePoint hι).le (mem_range_self w)
  have hnorm : ∀ (w) (z : Circle), ‖(‖(tubePoint ι w).2‖ : ℂ) * z‖ ≤ 1 := fun w z => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]
    exact hle w
  have hoff : ∀ w z, j₂ w ≠ τ (z, 0) := fun w z hw => by
    rcases hr₂.le (mem_range_self w) with hn | ⟨p, -, hp⟩
    · obtain ⟨w', hw'⟩ := hmem z 0 (by simp)
      exact hn ⟨w', (congrArg τ hw').trans hw.symm⟩
    · exact h.tubeCollar_ne e p z (hp.trans hw)
  have hf : Injective fun p : Circle × ℂ => σ (p.1⁻¹, p.2) := fun a b hab =>
    Prod.ext (inv_injective (Prod.mk.inj (h.injective_newTube hab)).1)
      (Prod.mk.inj (h.injective_newTube hab)).2
  have hpolar : ∀ a : ℂ, a ≠ 0 → ∃ u : Circle, a = (‖a‖ : ℂ) * u := fun a _ =>
    ⟨Circle.exp a.arg, by rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]⟩
  refine ⟨C, ⟨_, _, g⟩, (fun p : Circle × ℂ => σ (p.1⁻¹, p.2)) ∘ tubePoint ι, ψ ∘ j₂, IsGluing.mk
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact (h.isLocalDiffeomorph_turned.contMDiff.comp (contMDiff_tubePoint hι)).continuous
  · exact continuous_iff_continuousAt.2 fun w =>
      ((h.isLocalDiffeomorphAt_map _ (hoff w)).contMDiffAt.continuousAt).comp
        g.continuous_right.continuousAt
  · exact hf.comp (injective_tubePoint hι)
  · exact fun a b hab => g.injective_right (h.injOn_map (hoff a) (hoff b) hab)
  · refine eq_univ_of_forall fun y => ?_
    by_cases hy : ∃ z, y = σ (z, 0)
    · obtain ⟨z, rfl⟩ := hy
      obtain ⟨w, hw⟩ := hmem z⁻¹ 0 (by simp)
      exact Or.inl ⟨w, (congrArg (fun p : Circle × ℂ => σ (p.1⁻¹, p.2)) hw).trans
        (congrArg σ (Prod.ext (inv_inv z) rfl))⟩
    · obtain ⟨x, hx, rfl⟩ := h.image_map.ge (show y ∈ {x | ∀ z, x ≠ σ (z, 0)} from
        fun z hz => hy ⟨z, hz⟩)
      rcases g.range_union.ge (mem_univ x) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · have ha : (tubePoint ι w).2 ≠ 0 := fun h0 => hx _ (congrArg τ (Prod.ext rfl h0))
        obtain ⟨u, hu⟩ := hpolar _ ha
        obtain ⟨w', hw'⟩ := hmem u⁻¹ _ (hnorm w (tubePoint ι w).1)
        have e1 : ((tubePoint ι w).1, (‖(tubePoint ι w).2‖ : ℂ) * (u : ℂ)) = tubePoint ι w :=
          Prod.ext rfl hu.symm
        have e2 : σ (u⁻¹⁻¹, (‖(tubePoint ι w).2‖ : ℂ) * ((tubePoint ι w).1 : ℂ)) =
            ψ (τ (tubePoint ι w)) := by
          rw [inv_inv, ← h.map_tube _ u _ (norm_pos_iff.2 ha), e1]
        exact Or.inl ⟨w', (congrArg (fun p : Circle × ℂ => σ (p.1⁻¹, p.2)) hw').trans e2⟩
      · exact Or.inr ⟨w, rfl⟩
  · intro w₁ w₂
    constructor
    · intro hw
      have ha : (tubePoint ι w₁).2 ≠ 0 := fun h0 =>
        h.image_map.le ⟨j₂ w₂, hoff w₂, rfl⟩ _ (hw.symm.trans (congrArg σ (Prod.ext rfl h0)))
      obtain ⟨u, hu⟩ := hpolar _ ha
      obtain ⟨w', hw'⟩ := hmem u _ (hnorm w₁ (tubePoint ι w₁).1⁻¹)
      have e1 : ψ (τ (tubePoint ι w')) = ψ (j₂ w₂) := by
        rw [hw', h.map_tube _ _ _ (norm_pos_iff.2 ha), ← hu]
        exact hw
      have e2 : τ (tubePoint ι w') = j₂ w₂ := h.injOn_map (fun z hz => by
        have := congrArg Prod.snd (h.injective_tube hz)
        rw [hw'] at this
        simp [ha] at this) (hoff w₂) e1
      obtain ⟨y, h1, h2⟩ := (g.eq_iff w' w₂).1 e2
      refine ⟨y, (hf.comp (injective_tubePoint hι)) ?_, h2⟩
      refine hw.trans ((congrArg ψ e2).symm.trans ?_)
      rw [h1]
      exact (h.turned_outCollar e he hι _).symm
    · rintro ⟨y, rfl, rfl⟩
      exact (h.turned_outCollar e he hι _).trans (congrArg ψ ((g.eq_iff _ _).2 ⟨y, rfl, rfl⟩))
  · exact fun w hw => (isLocalDiffeomorphAt_tubePoint hι
      (norm_tubePoint_lt hι (e.trans quarterTurn) _ hw)).comp _ _ (h.isLocalDiffeomorph_turned _)
  · exact fun w _ => Orientation.PreservesAt.comp (x := w) (h.preserves_turned e he _)
      (preserves_tubePoint hι w)
      (h.isLocalDiffeomorph_turned.contMDiff.mdifferentiable (by simp) _)
      ((contMDiff_tubePoint hι).mdifferentiable (by simp) w)
  · exact fun w hw => (g.isLocalDiffeomorphAt_right w hw).comp _ _
      (h.isLocalDiffeomorphAt_map _ (hoff w))
  · exact fun w hw => Orientation.PreservesAt.comp (x := w) (h.preservesAt_map _ (hoff w))
      (g.preservesAt_right w hw)
      ((h.isLocalDiffeomorphAt_map _ (hoff w)).mdifferentiableAt (by simp))
      ((g.isLocalDiffeomorphAt_right w hw).mdifferentiableAt (by simp))
  · intro y
    have hb : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
        (fun p => ψ (τ (tubeCollar e p))) ((0 : ℝ), y) :=
      ((isLocalDiffeomorphAt_tubeCollar e _).comp _ _ (h.isLocalDiffeomorph_tube _)).comp _ _
        (h.isLocalDiffeomorphAt_map _ (h.tubeCollar_ne e _))
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq hb ?_
    filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds
      (show ((0 : ℝ), y) ∈ Prod.fst ⁻¹' Iio ε from hε)] with p hp
    unfold bicollar
    have hc : ∀ {s : ℝ}, 0 ≤ s → (halfLineMk s).1 0 = s := fun hs => halfLineCoord_mk_of_nonneg hs
    split_ifs with h0
    · refine .trans ?_ (h.turned_outCollar e he hι _).symm
      rw [tubePoint_outCollar hι, hc (neg_nonneg.2 h0), neg_neg]
    · exact congrArg ψ ((hc₂ (halfLineMk p.1, p.2) ((hc (not_le.1 h0).le).trans_lt hp)).trans
        (by rw [hc (not_le.1 h0).le]; rfl)).symm
  · exact ⟨1, one_pos, fun p => isEmptyElim p.2⟩
  · obtain ⟨ε₁, hε₁, h1⟩ := g.exists_outCollar
    obtain ⟨ε₂, hε₂, h2⟩ := h.map_outCollar
    exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun p hp =>
      (congrArg ψ (h1 p (hp.trans_le (min_le_left _ _)))).trans
        (h2 p (hp.trans_le (min_le_right _ _)))⟩

end IsTubeSurgery

end BordismB
