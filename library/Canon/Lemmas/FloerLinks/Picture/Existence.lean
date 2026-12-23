/-
Drawn links: every link with a regular projection is drawn, every link has a picture.
-/
import Canon.FoamCategories.Lasagna.LinkKhR
import Canon.Lemmas.Diagram.ExistsRegular
import Canon.Lemmas.Knot.Cobordism.IsotopyTrack
import Canon.Lemmas.Knot.Cobordism.PathTrack
import Canon.Lemmas.Knot.Reparametrization
import Canon.Lemmas.FloerLinks.Picture.Chart
import Canon.Lemmas.FloerLinks.Picture.Drawable

/-!
# Every link has a picture

A tight polygon of a link with a regular projection is drawn as a diagram of segments.  The
displacement of its shadow onto the projection is Lipschitz with a constant below one, hence ends
a plane isotopy, which places the diagram on the projection of the link itself.  Every link is
isotopic to one with a regular projection, and the track of an isotopy gives the picture.

## Main results

* `FloerLinks.Picture.IsTight.draws`: a tight polygon with such a chart is drawn on the link.
* `FloerLinks.Picture.exists_drawnLink_of_isProjectionOf`: a link with a regular projection is
  the link of a drawn link.
* `FloerLinks.Picture.nonempty_linkPicture`: every link has a picture.
-/

open Set FoamCat

open Diagram (SameParam polygonPoint polygonLoop polygonAngle)

open scoped Manifold NNReal

noncomputable section

namespace FloerLinks.Picture

/-- Taking pairs of coordinates does not lengthen. -/
theorem norm_toPlane_le (x : EuclideanSpace ℝ (Fin 2)) : ‖toPlane x‖ ≤ ‖x‖ :=
  max_le (PiLp.norm_apply_le x 0) (PiLp.norm_apply_le x 1)

/-- A vector of the plane is at most twice as long as the larger of its coordinates. -/
theorem norm_le_two_mul_norm_toPlane (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ≤ 2 * ‖toPlane x‖ := by
  have h0 : |x 0| ≤ ‖toPlane x‖ := le_max_left |x 0| |x 1|
  have h1 : |x 1| ≤ ‖toPlane x‖ := le_max_right |x 0| |x 1|
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]

variable {k N : ℕ} {γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
  {v : Fin k → Fin (N + 1) → EuclideanSpace ℝ (Fin 3)} {m M δ ε ρ c : ℝ}

/-- An isotopy of the plane carries the shadows of a tight polygon to those of the curves, at the
same parameters. -/
theorem IsTight.exists_chart (T : IsTight γ v m M δ ε ρ c) :
    ∃ ψ : PlaneIsotopy, ∀ i θ,
      ψ.toFun 1 (toPlane (polygonShadows v i θ)) =
        toPlane (shadowCurves γ i θ) := by
  obtain ⟨ψ, hψ⟩ := exists_planeIsotopy_extension
    (fun a : Fin k × ℝ => toPlane (polygonShadows v a.1 a.2))
    (fun a => toPlane (shadowCurves γ a.1 a.2)) (K := 1 / 2) (by norm_num) fun a b => by
      simp only [← map_sub]
      push_cast
      linarith [(norm_toPlane_le _).trans (T.displacement_le a.1 b.1 a.2 b.2),
        norm_le_two_mul_norm_toPlane (polygonShadows v a.1 a.2 -
          polygonShadows v b.1 b.2)]
  exact ⟨ψ, fun i θ => hψ (i, θ)⟩

/-- Two crossing edges meet in one point only. -/
theorem IsTight.eq_of_lineMap_eq (T : IsTight γ v m M δ ε ρ c)
    {p q : (Σ _j : Fin k, Fin (N + 1)) × ℝ} (h : IsOverlap (m := fun _ => N) v p q) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hst : polygonShadows v p.1.1 (angleOf (p.1, s)) =
      polygonShadows v q.1.1 (angleOf (q.1, t))) :
    s = p.2 ∧ t = q.2 ∧ polygonLoop (v q.1.1) (angleOf q) = γ q.1.1 (angleOf q) := by
  have hd := T.isDoublePair_of_overlap h
  have hX : polygonShadows v p.1.1 (angleOf p) =
      polygonShadows v q.1.1 (angleOf q) := by
    rw [T.shadow_eq_of_double hd, T.shadow_eq_of_double hd.symm]
    exact hd.1
  rw [shadow_angleOf p.1 hs, shadow_angleOf q.1 ht] at hst
  rw [show angleOf p = angleOf (p.1, p.2) from rfl, show angleOf q = angleOf (q.1, q.2) from rfl,
    shadow_angleOf p.1 ⟨h.1.1, h.1.2.le⟩, shadow_angleOf q.1 ⟨h.2.1.1, h.2.1.2.le⟩] at hX
  have h0 : (s - p.2) • edgeVector v p.1 + (q.2 - t) • edgeVector v q.1 = 0 := by
    linear_combination (norm := module) hst - hX
  have h1 := T.frame_edges h (s - p.2) (q.2 - t)
  rw [h0, norm_zero] at h1
  have h2 : |s - p.2| + |q.2 - t| ≤ 0 := nonpos_of_mul_nonpos_right h1
    (mul_pos (by linarith [T.eps_le, T.eps_pos]) (step_pos N))
  refine ⟨?_, ?_, T.exact_of_double _ _ _ _ hd.symm⟩
  · linarith [le_abs_self (s - p.2), neg_abs_le (s - p.2), abs_nonneg (q.2 - t)]
  · linarith [le_abs_self (q.2 - t), neg_abs_le (q.2 - t), abs_nonneg (s - p.2)]

/-- The drawing of a tight polygon of the reparametrised link is drawn on the link by every
chart, isotopic to the identity, that carries the shadows of the polygon to those of the link. -/
theorem IsTight.draws {n N : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {P : Diagram.PlaneDiagram n} (hP : P.IsProjectionOf L) {τ : Fin n → ℝ → ℝ}
    (hτc : ∀ i, Continuous (τ i)) (hτm : ∀ i, StrictMono (τ i))
    (hτp : ∀ i t, τ i (t + 2 * Real.pi) = τ i t + 2 * Real.pi)
    {v : Fin n → Fin (N + 1) → EuclideanSpace ℝ (Fin 3)} {m M δ ε ρ c : ℝ}
    (T : IsTight (fun i t => L i (τ i t)) v m M δ ε ρ c) (ψ : PlaneIsotopy)
    (hψ : ∀ i θ, ψ.toFun 1 (toPlane (polygonShadows v i θ)) =
      planeProj (L i (τ i θ))) :
    Draws T.isDrawable.drawing L (ψ.toFun 1) := by
  classical
  have hv := T.isDrawable
  have hτz : ∀ i t (z : ℤ), τ i (t + z * (2 * Real.pi)) = τ i t + z * (2 * Real.pi) := by
    intro i t z
    have hp : Function.Periodic (fun x => τ i x - x) (2 * Real.pi) := fun x => by
      simp only [hτp]
      ring
    have h1 := hp.int_mul z t
    linarith
  set E : Fin hv.drawing.numEdges → Σ _j : Fin n, Fin (N + 1) :=
    fun e => IsDrawable.edgeAt (fun _ : Fin n => N) e
  have hline : ∀ e, ∀ s ∈ Icc (0 : ℝ) 1,
      AffineMap.lineMap (hv.drawing.tail e) (hv.drawing.head e) s =
        toPlane (polygonShadows v (E e).1 (angleOf (E e, s))) := by
    intro e s hs
    rw [← polygonShadow_polygonPoint (E e) hs, shadow_polygonPoint]
    rfl
  refine ⟨⟨ψ, fun _ => rfl⟩, ⟨P, hP⟩, fun e => (E e).1,
    fun e s => τ (E e).1 (angleOf (E e, s)), fun e => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [angleOf_eq]
    exact ((hτc _).comp (by fun_prop)).continuousOn
  · refine StrictMono.strictMonoOn (fun a b hab => hτm _ ?_) _
    simp only [angleOf_eq]
    nlinarith [step_pos N]
  · intro s hs
    rw [hline e s hs, hψ]
  · intro e e' he
    have hnext : E e' = nextEdge (m := fun _ => N) (E e) := hv.shadowStart_injective he
    obtain ⟨z, hz⟩ := exists_angleOf_next (E e) 0
    rw [← hnext, add_zero] at hz
    show L (E e').1 (τ (E e').1 (angleOf (E e', 0))) = L (E e).1 (τ (E e).1 (angleOf (E e, 1)))
    rw [show (E e').1 = (E e).1 by rw [hnext]; rfl, hz, hτz]
    exact (L.periodic _).int_mul z _
  · intro i θ
    obtain ⟨x, hx⟩ : ∃ x, τ i x = θ := by
      obtain ⟨z, hz1, hz2⟩ : ∃ z : ℤ, τ i (z * (2 * Real.pi)) ≤ θ ∧
          θ ≤ τ i ((z + 1 : ℤ) * (2 * Real.pi)) := by
        have h0 := fun w : ℤ => hτz i 0 w
        simp only [zero_add] at h0
        refine ⟨⌊(θ - τ i 0) / (2 * Real.pi)⌋, ?_, ?_⟩
        · have := (le_div_iff₀ Real.two_pi_pos).1
            (Int.floor_le ((θ - τ i 0) / (2 * Real.pi)))
          linarith [h0 ⌊(θ - τ i 0) / (2 * Real.pi)⌋]
        · have := (div_lt_iff₀ Real.two_pi_pos).1
            (Int.lt_floor_add_one ((θ - τ i 0) / (2 * Real.pi)))
          rw [h0]
          push_cast at this ⊢
          linarith
      exact ((intermediate_value_Icc (by push_cast; linarith [Real.two_pi_pos])
        (hτc i).continuousOn) ⟨hz1, hz2⟩).imp fun _ h => h.2
    set t := x * ((N : ℝ) + 1) / (2 * Real.pi)
    set p := Diagram.polygonPosition (fun _ : Fin n => N) i t with hp
    obtain ⟨e, he⟩ := (IsDrawable.edgeAt (fun _ : Fin n => N)).surjective p.1
    have hmem := (Diagram.polygonPosition_mem (m := fun _ : Fin n => N) i t).2
    refine ⟨e, p.2, ⟨hmem.1, hmem.2.le⟩, ?_⟩
    have hsame : SameParam i p.1.1 (polygonAngle N t) (angleOf p) :=
      (Diagram.sameParam_polygonAngle_iff (m := fun _ : Fin n => N)).2
        (Diagram.polygonPosition_polygonPlace (m := fun _ : Fin n => N) (p := p) hmem).symm
    rw [Diagram.polygonAngle_mul_div] at hsame
    obtain ⟨hi, z, hz⟩ := hsame
    show L i θ = L (E e).1 (τ (E e).1 (angleOf (E e, p.2)))
    rw [show E e = p.1 from he, show angleOf (p.1, p.2) = x + ((-z : ℤ) : ℝ) * (2 * Real.pi) by
      show angleOf p = _
      push_cast
      linarith, ← hi, hτz, hx]
    exact ((L.periodic i).int_mul (-z) θ).symm
  · intro cr s hs t ht heq
    obtain ⟨s₀, t₀, hov, hz⟩ := hv.crossing_spec cr
    set a := E (hv.drawing.overEdge cr)
    set b := E (hv.drawing.underEdge cr)
    rw [hline _ s hs, hline _ t ht] at heq
    have hd := T.isDoublePair_of_overlap (p := (a, s₀)) (q := (b, t₀)) hov
    have ha := T.exact_of_double _ _ _ _ hd
    obtain ⟨rfl, rfl, hb⟩ := T.eq_of_lineMap_eq (p := (a, s₀)) (q := (b, t₀)) hov hs ht
      (toPlane_injective heq)
    simp only at ha hb
    change polygonPoint (m := fun _ => N) v (b, t) 2 < polygonPoint (m := fun _ => N) v (a, s) 2
      at hz
    rw [polygonPoint_eq_polygonLoop b ht, polygonPoint_eq_polygonLoop a hs, ha, hb] at hz
    exact hz

/-- After a shift of the parameters all fine enough samplings of a link with a regular projection
give tight polygons, with `ε ≤ 1` and the same constants. -/
theorem exists_shift_forall_isTight {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {P : Diagram.PlaneDiagram n} (hP : P.IsProjectionOf L) :
    ∃ (c₀ m M δ ε ρ c : ℝ) (N₀ : ℕ), ε ≤ 1 ∧ ∀ N, N₀ ≤ N →
      IsTight (fun i t => L i (t + c₀)) (tightVertices (fun i t => L i (t + c₀)) N)
        m M δ ε ρ c := by
  classical
  have hf : IsGeneric (P.toFun) :=
    ⟨fun i => (P.contDiff' i).of_le (by exact_mod_cast le_top), P.periodic', P.deriv_ne_zero',
      fun i j s t h => P.transversal' i j s t h.1 h.2, P.no_triple'⟩
  obtain ⟨c₀, hc₀⟩ := exists_shift (countable_doubleParams hf)
  set γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun i t => L i (t + c₀)
  have hshadow : shadowCurves γ = fun i t => P.toFun i (t + c₀) := by
    funext i t
    exact (hP.1 i (t + c₀)).symm
  obtain ⟨m, M, δ, ε, ρ, c, N₀, hε, -, h⟩ := exists_forall_isTight (γ := γ)
    (hshadow ▸ hf.comp_add c₀)
    (fun i => ((L.contDiff i).of_le (by exact_mod_cast le_top)).comp
      (contDiff_id.add contDiff_const))
    (fun i t => by
      show L i (t + 2 * Real.pi + c₀) = L i (t + c₀)
      rw [add_right_comm]
      exact L.periodic i _)
    (fun i j s t h => by
      obtain ⟨e, z, hz⟩ := L.injective h
      exact ⟨e, z, by linarith⟩) one_pos
  refine ⟨c₀, m, M, δ, ε, ρ, c, N₀, hε, fun N hN => h N hN fun i j s t h z he => ?_⟩
  rw [hshadow] at h
  refine hc₀ (s + c₀) ⟨i, j, t + c₀, h.1, fun ⟨e, l, hl⟩ => h.2 ⟨e, l, by linarith⟩⟩ N z ?_
  rw [add_sub_cancel_right, he]

/-- **Drawn links.**  A link with a regular projection is the link of a drawn link. -/
theorem exists_drawnLink_of_isProjectionOf {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {P : Diagram.PlaneDiagram n} (hP : P.IsProjectionOf L) :
    ∃ (D : GlFoam.DrawnDiagram) (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
      D.IsUncoloured ∧ CrossingsApart D ∧ Draws D L h := by
  obtain ⟨c₀, m, M, δ, ε, ρ, c, N₀, -, hT⟩ := exists_shift_forall_isTight hP
  have T := hT N₀ le_rfl
  obtain ⟨ψ, hψ⟩ := T.exists_chart
  exact ⟨_, _, T.isDrawable.drawing_uncoloured, T.isDrawable.drawing_apart,
    T.draws hP (τ := fun _ t => t + c₀) (fun _ => by fun_prop)
      (fun _ => fun a b hab => by simpa using hab) (fun _ t => by ring) ψ hψ⟩

/-- **Every link has a picture.** -/
theorem nonempty_linkPicture {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    Nonempty (LinkPicture L) := by
  obtain ⟨L', hiso, himm, htrans, htriple⟩ :=
    Knot.RegularProjection.exists_isotopic_vertProj_regular L
  obtain ⟨D, h, hD, hA, hdraw⟩ := exists_drawnLink_of_isProjectionOf
    (Diagram.PlaneDiagram.isProjectionOf_ofLink L' himm htrans htriple)
  obtain ⟨Φ, hΦ, ε, hε, h0, h1⟩ := hiso.exists_isIsotopyPath
  let φ : Knot.Link.Isotopy L L' :=
    { toFun := Φ
      contMDiff' := fun i => Knot.Link.contMDiff_prod_iff_contDiff.2 (hΦ i)
      start' := ⟨ε, hε, h0⟩
      finish' := ⟨ε, hε, fun t ht => by rw [h1 t ht, h1 1 (by linarith)]⟩
      isReparametrization' := by
        rw [h1 1 (by linarith)]
        exact Knot.Link.IsReparametrization.refl L' }
  exact ⟨⟨⟨D, hD, hA, n, L', h, hdraw⟩, φ.track (Equiv.refl _) (fun _ _ => rfl), L, L', φ,
    φ.isTrackOf_track _ _⟩⟩

end FloerLinks.Picture
