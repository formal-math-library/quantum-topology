/-
Separated links drawn side by side.
-/
import Canon.Lemmas.FloerLinks.SameLink.Joined
import Canon.Lemmas.Knot.Beside.Frame
import Canon.Lemmas.FurtherProofs.SplitProduct.Drawings.Beside
import Canon.Lemmas.FurtherProofs.SplitProduct.Drawings.Glue

/-!
# Drawings of separated links side by side

Two drawn links separated by a vertical plane, in either order, whose diagrams lie on the two
sides of the axis, have a drawing of their union that is theirs side by side.

* `FurtherProofs.SplitProduct.besideDiagram`: two diagrams side by side.
* `FurtherProofs.SplitProduct.exists_isBeside`: the drawing of the union.
-/

open GlFoam FoamCat Set Diagram
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SplitProduct

variable {D D' : DrawnDiagram}

/-- The quadrilateral of a crossing stays in a half plane of the diagram. -/
private theorem quad_subset {H : Set (ℝ × ℝ)} (hH : Convex ℝ H) (hD : ∀ e, D.tail e ∈ H)
    (c : Fin D.numCrossings) :
    convexHull ℝ ({D.tail (D.overEdge c), D.head (D.overEdge c), D.tail (D.underEdge c),
      D.head (D.underEdge c)} : Set (ℝ × ℝ)) ⊆ H := by
  have hh : ∀ e, D.head e ∈ H := fun e => by
    obtain ⟨e', he', -⟩ := D.existsUnique_next e
    exact he' ▸ hD e'
  refine convexHull_min ?_ hH
  simp [insert_subset_iff, hD, hh]

private theorem not_both {A B : Set (ℝ × ℝ)} (hA : A ⊆ {p | p.1 < 0}) (hB : B ⊆ {p | 0 < p.1})
    {p : ℝ × ℝ} (h : p ∈ A) (h' : p ∈ B) : False :=
  lt_asymm (show p.1 < 0 from hA h) (hB h')

private theorem ne_of_sides {p q : ℝ × ℝ} (hp : p.1 < 0) (hq : 0 < q.1) : p ≠ q :=
  fun h => lt_asymm hp (h ▸ hq)

private theorem convex_neg : Convex ℝ {p : ℝ × ℝ | p.1 < 0} :=
  convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear 0

private theorem convex_pos : Convex ℝ {p : ℝ × ℝ | 0 < p.1} :=
  convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear 0

/-- Two diagrams on the two sides of the axis as one, the first numbered first. -/
def besideDiagram (D D' : DrawnDiagram) (hD : ∀ e, (D.tail e).1 < 0)
    (hD' : ∀ e, 0 < (D'.tail e).1) : DrawnDiagram :=
  let f := (finSumFinEquiv (m := D.numEdges) (n := D'.numEdges))
  let T : Fin D.numEdges ⊕ Fin D'.numEdges → ℝ × ℝ := Sum.elim D.tail D'.tail
  let H : Fin D.numEdges ⊕ Fin D'.numEdges → ℝ × ℝ := Sum.elim D.head D'.head
  have hh : ∀ e, (D.head e).1 < 0 := fun e => by
    obtain ⟨e', he', -⟩ := D.existsUnique_next e
    exact he' ▸ hD e'
  have hh' : ∀ e, 0 < (D'.head e).1 := fun e => by
    obtain ⟨e', he', -⟩ := D'.existsUnique_next e
    exact he' ▸ hD' e'
  have hs : ∀ e, segment ℝ (D.tail e) (D.head e) ⊆ {p | p.1 < 0} := fun e =>
    convex_neg.segment_subset (hD e) (hh e)
  have hs' : ∀ e, segment ℝ (D'.tail e) (D'.head e) ⊆ {p | 0 < p.1} := fun e =>
    convex_pos.segment_subset (hD' e) (hh' e)
  let X : Fin (D.numCrossings + D'.numCrossings) → Fin D.numCrossings ⊕ Fin D'.numCrossings :=
    finSumFinEquiv.symm
  { numEdges := D.numEdges + D'.numEdges
    tail := fun e => T (f.symm e)
    head := fun e => H (f.symm e)
    colour := fun e => Sum.elim D.colour D'.colour (f.symm e)
    colour_pos := fun e => by rcases f.symm e with e | e <;> simp [D.colour_pos, D'.colour_pos]
    tail_ne_head := fun e => by
      rcases he : f.symm e with e | e <;> simp [T, H, D.tail_ne_head, D'.tail_ne_head]
    existsUnique_next := fun e => by
      rw [f.symm.existsUnique_congr (q := fun y => T y = H (f.symm e)) (by simp)]
      rcases f.symm e with e | e
      · obtain ⟨a, ha, hu⟩ := D.existsUnique_next e
        refine ⟨.inl a, ha, fun y hy => ?_⟩
        rcases y with y | y
        · exact congrArg _ (hu y hy)
        · exact absurd hy.symm (ne_of_sides (hh e) (hD' y))
      · obtain ⟨a, ha, hu⟩ := D'.existsUnique_next e
        refine ⟨.inr a, ha, fun y hy => ?_⟩
        rcases y with y | y
        · exact absurd hy (ne_of_sides (hD y) (hh' e))
        · exact congrArg _ (hu y hy)
    existsUnique_prev := fun e => by
      rw [f.symm.existsUnique_congr (q := fun y => H y = T (f.symm e)) (by simp)]
      rcases f.symm e with e | e
      · obtain ⟨a, ha, hu⟩ := D.existsUnique_prev e
        refine ⟨.inl a, ha, fun y hy => ?_⟩
        rcases y with y | y
        · exact congrArg _ (hu y hy)
        · exact absurd hy.symm (ne_of_sides (hD e) (hh' y))
      · obtain ⟨a, ha, hu⟩ := D'.existsUnique_prev e
        refine ⟨.inr a, ha, fun y hy => ?_⟩
        rcases y with y | y
        · exact absurd hy (ne_of_sides (hh y) (hD' e))
        · exact congrArg _ (hu y hy)
    colour_next := fun e e' h => by
      revert h
      rcases f.symm e with e | e <;> rcases f.symm e' with e' | e' <;> intro h
      · exact D.colour_next e e' h
      · exact absurd h.symm (ne_of_sides (hh e) (hD' e'))
      · exact absurd h (ne_of_sides (hD e') (hh' e))
      · exact D'.colour_next e e' h
    numCrossings := D.numCrossings + D'.numCrossings
    overEdge := fun c => f (Sum.map D.overEdge D'.overEdge (X c))
    underEdge := fun c => f (Sum.map D.underEdge D'.underEdge (X c))
    crossing_injective := by
      have hX : Function.Injective X := finSumFinEquiv.symm.injective
      refine Function.Injective.of_comp_iff f.symm.injective _ |>.1 ?_
      refine Eq.subst (motive := Function.Injective) (funext fun c => ?_)
        ((D.crossing_injective.sumMap D'.crossing_injective).comp
          ((Equiv.sumSumSumComm _ _ _ _).injective.comp (hX.sumMap hX)))
      rcases c with c | c <;>
        simp only [Function.comp_apply, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr,
          Equiv.symm_apply_apply] <;>
        rcases X c with a | a <;> rfl
    crosses := fun c => by
      simp only [Equiv.symm_apply_apply]
      rcases X c with c | c
      exacts [D.crosses c, D'.crosses c]
    meet := fun e e' hne hc => by
      replace hc : ∀ x : Fin D.numCrossings ⊕ Fin D'.numCrossings,
          ¬(Sum.map D.overEdge D'.overEdge x = f.symm e ∧
              Sum.map D.underEdge D'.underEdge x = f.symm e') ∧
            ¬(Sum.map D.overEdge D'.overEdge x = f.symm e' ∧
              Sum.map D.underEdge D'.underEdge x = f.symm e) := fun x => by
        simpa [X, ← f.eq_symm_apply] using hc (finSumFinEquiv x)
      replace hne : f.symm e ≠ f.symm e' := f.symm.injective.ne hne
      revert hc hne
      rcases f.symm e with e | e <;> rcases f.symm e' with e' | e' <;> intro hc hne
      · exact D.meet e e' (by simpa using hne) fun c => by simpa using hc (.inl c)
      · exact fun p hp => (not_both (hs e) (hs' e') hp.1 hp.2).elim
      · exact fun p hp => (not_both (hs e') (hs' e) hp.2 hp.1).elim
      · exact D'.meet e e' (by simpa using hne) fun c => by simpa using hc (.inr c)
    quad_edge := fun c e h h' => by
      simp only [Equiv.symm_apply_apply]
      replace h : f.symm e ≠ Sum.map D.overEdge D'.overEdge (X c) := fun he =>
        h (f.symm_apply_eq.1 he)
      replace h' : f.symm e ≠ Sum.map D.underEdge D'.underEdge (X c) := fun he =>
        h' (f.symm_apply_eq.1 he)
      revert h h'
      rcases X c with c | c <;> rcases f.symm e with e | e <;> intro h h'
      · exact D.quad_edge c e (by simpa using h) (by simpa using h')
      · exact fun p hp => (not_both (quad_subset convex_neg hD c) (hs' e) hp.1 hp.2).elim
      · exact fun p hp => (not_both (hs e) (quad_subset convex_pos hD' c) hp.2 hp.1).elim
      · exact D'.quad_edge c e (by simpa using h) (by simpa using h')
    quad_quad := fun c c' h => by
      simp only [Equiv.symm_apply_apply]
      replace h : X c ≠ X c' := finSumFinEquiv.symm.injective.ne h
      revert h
      rcases X c with c | c <;> rcases X c' with c' | c' <;> intro h
      · exact D.quad_quad c c' (by simpa using h)
      · exact fun p hp =>
          (not_both (quad_subset convex_neg hD c) (quad_subset convex_pos hD' c') hp.1 hp.2).elim
      · exact fun p hp =>
          (not_both (quad_subset convex_neg hD c') (quad_subset convex_pos hD' c) hp.2 hp.1).elim
      · exact D'.quad_quad c c' (by simpa using h) }

theorem isSideBySide_besideDiagram (D D' : DrawnDiagram) (hD : ∀ e, (D.tail e).1 < 0)
    (hD' : ∀ e, 0 < (D'.tail e).1) : IsSideBySide D D' (besideDiagram D D' hD hD') := by
  refine ⟨hD, hD', rfl, finSumFinEquiv, fun x => ?_, fun x c hc => ?_⟩
  · show Sum.elim D.tail D'.tail (finSumFinEquiv.symm (finSumFinEquiv x)) = _ ∧
      Sum.elim D.head D'.head (finSumFinEquiv.symm (finSumFinEquiv x)) = _
    rw [Equiv.symm_apply_apply]
    exact ⟨rfl, rfl⟩
  · have : c = finSumFinEquiv x := Fin.ext <| hc.trans <| by cases x <;> simp [joinedNumber]
    subst this
    show finSumFinEquiv (Sum.map D.overEdge D'.overEdge (finSumFinEquiv.symm (finSumFinEquiv x))) =
        _ ∧
      finSumFinEquiv (Sum.map D.underEdge D'.underEdge (finSumFinEquiv.symm (finSumFinEquiv x))) =
        _
    rw [Equiv.symm_apply_apply]
    exact ⟨rfl, rfl⟩

/-- The half turn of the plane is the end of an isotopy. -/
theorem exists_planeIsotopy_neg :
    ∃ ψ : PlaneIsotopy, ∀ p, ψ.toFun 1 p = Homeomorph.neg (ℝ × ℝ) p := by
  let R : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p =>
    (Real.cos t * p.1 - Real.sin t * p.2, Real.sin t * p.1 + Real.cos t * p.2)
  have hR : ∀ t p, R (-t) (R t p) = p := fun t p => by
    have := Real.sin_sq_add_cos_sq t
    refine Prod.ext ?_ ?_ <;> simp only [R, Real.cos_neg, Real.sin_neg]
    · linear_combination p.1 * this
    · linear_combination p.2 * this
  refine ⟨⟨fun t =>
    { toFun := R (Real.pi * t)
      invFun := R (-(Real.pi * t))
      left_inv := hR _
      right_inv := fun p => by simpa using hR (-(Real.pi * t)) p
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop },
    show Continuous fun q : ℝ × (ℝ × ℝ) => R (Real.pi * q.1) q.2 by fun_prop, fun p => ?_⟩,
    fun p => ?_⟩
  · show R (Real.pi * 0) p = p
    simp [R]
  · show R (Real.pi * 1) p = -p
    ext <;> simp [R]

variable {X Y : DrawnLink}

/-- **Separated links drawn side by side**, in either order of the two. -/
theorem exists_isBeside
    (hsep : ∃ c : ℝ, ((∀ x ∈ X.link.carrier, x 0 < c) ∧ ∀ x ∈ Y.link.carrier, c < x 0) ∨
      ((∀ x ∈ Y.link.carrier, x 0 < c) ∧ ∀ x ∈ X.link.carrier, c < x 0))
    (hd : ∀ i j s t, X.link i s ≠ Y.link j t)
    (hX : ∀ e, (X.diagram.tail e).1 < 0) (hY : ∀ e, 0 < (Y.diagram.tail e).1) :
    ∃ a : FloerLinks.SameLink.Drawing (X.link.append Y.link hd),
      IsBeside X Y a.toDrawnLink := by
  obtain ⟨c, hc⟩ := hsep
  obtain ⟨hψ, ⟨P, hP⟩, comp, u, hu, hjoin, hall, hover⟩ := X.draws
  obtain ⟨hψ', ⟨P', hP'⟩, comp', u', hu', hjoin', hall', hover'⟩ := Y.draws
  have hmemX : ∀ i t, X.link i t ∈ X.link.carrier := fun i t => mem_iUnion.2 ⟨i, t, rfl⟩
  have hmemY : ∀ i t, Y.link i t ∈ Y.link.carrier := fun i t => mem_iUnion.2 ⟨i, t, rfl⟩
  have happ : P.Apart P' := fun i j s t e => by
    rw [hP.1, hP'.1] at e
    have h0 : X.link i s 0 = Y.link j t 0 := by
      simpa [vertProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e
    rcases hc with ⟨h, h'⟩ | ⟨h, h'⟩
    · linarith [h _ (hmemX i s), h' _ (hmemY j t)]
    · linarith [h _ (hmemY j t), h' _ (hmemX i s)]
  set K := diagramSupport X.diagram
  set K' := diagramSupport Y.diagram
  have hK : IsCompact K := isCompact_iUnion fun e => by
    rw [segment_eq_image_lineMap]; exact isCompact_Icc.image (by fun_prop)
  have hK' : IsCompact K' := isCompact_iUnion fun e => by
    rw [segment_eq_image_lineMap]; exact isCompact_Icc.image (by fun_prop)
  have hneg : ∀ p ∈ K, p.1 < 0 := fun p hp => support_subset_of_tail convex_neg hX hp
  have hpos : ∀ p ∈ K', 0 < p.1 := fun p hp => support_subset_of_tail convex_pos hY hp
  have himX : ∀ p ∈ K, ∃ x ∈ X.link.carrier, x 0 = (X.chart p).1 := fun p hp => by
    obtain ⟨e, he⟩ := mem_iUnion.1 hp
    rw [segment_eq_image_lineMap] at he
    obtain ⟨s, hs, rfl⟩ := he
    exact ⟨_, hmemX _ _, congrArg Prod.fst ((hu e).2.2 s hs)⟩
  have himY : ∀ p ∈ K', ∃ x ∈ Y.link.carrier, x 0 = (Y.chart p).1 := fun p hp => by
    obtain ⟨e, he⟩ := mem_iUnion.1 hp
    rw [segment_eq_image_lineMap] at he
    obtain ⟨s, hs, rfl⟩ := he
    exact ⟨_, hmemY _ _, congrArg Prod.fst ((hu' e).2.2 s hs)⟩
  obtain ⟨h, hiso, hhX, hhY⟩ : ∃ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
      (∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = h x) ∧ EqOn h X.chart K ∧ EqOn h Y.chart K' := by
    rcases hc with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · refine exists_isotopic_eqOn_both _ _ hψ hψ' hK hK' (c := c) hneg hpos (fun p hp => ?_)
        fun p hp => ?_
      · obtain ⟨x, hx, e⟩ := himX p hp; exact e ▸ hl x hx
      · obtain ⟨x, hx, e⟩ := himY p hp; exact e ▸ hr x hx
    · obtain ⟨ρ, hρ⟩ := exists_planeIsotopy_neg
      obtain ⟨ψ, hψ1⟩ := hψ
      obtain ⟨ψ', hψ1'⟩ := hψ'
      have hρ' : ∀ p, ρ.toFun 1 p = -p := hρ
      obtain ⟨h, ⟨φ, hφ⟩, h1, h2⟩ := exists_isotopic_eqOn_both _ _
        ⟨PlaneBends.transIsotopy ρ ψ', fun p => rfl⟩ ⟨PlaneBends.transIsotopy ρ ψ, fun p => rfl⟩
        hK'.neg hK.neg (c := c) (fun p hp => by simpa using hpos (-p) hp)
        (fun p hp => by simpa using hneg (-p) hp) (fun p hp => by
          rw [PlaneBends.transIsotopy_one, hρ', hψ1']
          obtain ⟨x, hx, e⟩ := himY (-p) hp; exact e ▸ hl x hx) fun p hp => by
          rw [PlaneBends.transIsotopy_one, hρ', hψ1]
          obtain ⟨x, hx, e⟩ := himX (-p) hp; exact e ▸ hr x hx
      refine ⟨(ρ.toFun 1).trans h, ⟨PlaneBends.transIsotopy ρ φ, fun p => by
        rw [PlaneBends.transIsotopy_one, hφ]; rfl⟩, fun p hp => ?_, fun p hp => ?_⟩
      · show h (ρ.toFun 1 p) = _
        rw [hρ', h2 (show -p ∈ -K by simpa using hp), PlaneBends.transIsotopy_one, hρ', hψ1,
          neg_neg]
      · show h (ρ.toFun 1 p) = _
        rw [hρ', h1 (show -p ∈ -K' by simpa using hp), PlaneBends.transIsotopy_one, hρ', hψ1',
          neg_neg]
  let D'' := besideDiagram X.diagram Y.diagram hX hY
  let F : Fin D''.numEdges → Fin X.diagram.numEdges ⊕ Fin Y.diagram.numEdges := finSumFinEquiv.symm
  let C : Fin X.diagram.numEdges ⊕ Fin Y.diagram.numEdges →
      Fin (X.numComponents + Y.numComponents) :=
    Sum.elim (fun a => Fin.castAdd _ (comp a)) fun b => Fin.natAdd _ (comp' b)
  refine ⟨⟨D'', h, ?_, ?_, hiso, ⟨_, PlaneDiagram.isProjectionOf_beside (h := happ) hP hP' hd⟩,
    fun e => C (F e),
    fun e => Sum.elim u u' (F e), fun e => ?_, fun e e' he => ?_, fun i θ => ?_,
    fun x s hs s' hs' he => ?_⟩, ⟨Knot.Link.carrier_append _ _ hd,
      isSideBySide_besideDiagram _ _ hX hY, hhX, hhY⟩⟩
  · intro e
    show Sum.elim X.diagram.colour Y.diagram.colour (F e) = 1
    rcases F e with e | e
    exacts [X.uncoloured e, Y.uncoloured e]
  · intro e e' he
    have hpl : ∀ e, Sum.elim X.diagram.IsPlain Y.diagram.IsPlain (F e) → D''.IsPlain e := by
      intro e he c
      have hF : ∀ y, finSumFinEquiv y = e → y = F e := fun y hy => by rw [← hy]; simp [F]
      constructor <;> intro h <;> replace h := (hF _ h).symm <;> rw [h] at he <;> revert he <;>
        rcases finSumFinEquiv.symm c with c | c <;> intro he <;>
        first | exact (he c).1 rfl | exact (he c).2 rfl
    refine Or.imp (hpl e) (hpl e') ?_
    change Sum.elim _ _ (F e') = Sum.elim _ _ (F e) at he
    revert he
    rcases F e with e | e <;> rcases F e' with e' | e' <;> intro he
    · exact X.apart e e' he
    · obtain ⟨a, ha, -⟩ := X.diagram.existsUnique_next e
      exact absurd (ha.trans he.symm) (ne_of_sides (hX a) (hY e'))
    · obtain ⟨a, ha, -⟩ := Y.diagram.existsUnique_next e
      exact absurd (ha.trans he.symm).symm (ne_of_sides (hX e') (hY a))
    · exact Y.apart e e' he
  · show ContinuousOn (Sum.elim u u' (F e)) _ ∧ StrictMonoOn (Sum.elim u u' (F e)) _ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, planeProj (X.link.append Y.link hd (C (F e)) (Sum.elim u u' (F e) s)) =
        h (AffineMap.lineMap (Sum.elim _ _ (F e)) (Sum.elim _ _ (F e)) s)
    rcases F e with e | e <;> simp only [C, Sum.elim_inl, Sum.elim_inr, Knot.Link.append_castAdd,
      Knot.Link.append_natAdd]
    · refine ⟨(hu e).1, (hu e).2.1, fun s hs => ?_⟩
      rw [(hu e).2.2 s hs, hhX (mem_iUnion.2 ⟨e, by
        rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ hs⟩)]
    · refine ⟨(hu' e).1, (hu' e).2.1, fun s hs => ?_⟩
      rw [(hu' e).2.2 s hs, hhY (mem_iUnion.2 ⟨e, by
        rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ hs⟩)]
  · change Sum.elim _ _ (F e') = Sum.elim _ _ (F e) at he
    show X.link.append Y.link hd (C (F e')) (Sum.elim u u' (F e') 0) =
      X.link.append Y.link hd (C (F e)) (Sum.elim u u' (F e) 1)
    revert he
    rcases F e with e | e <;> rcases F e' with e' | e' <;> intro he <;>
      simp only [C, Sum.elim_inl, Sum.elim_inr, Knot.Link.append_castAdd, Knot.Link.append_natAdd]
    · exact hjoin e e' he
    · obtain ⟨a, ha, -⟩ := X.diagram.existsUnique_next e
      exact absurd (ha.trans he.symm) (ne_of_sides (hX a) (hY e'))
    · obtain ⟨a, ha, -⟩ := Y.diagram.existsUnique_next e
      exact absurd (ha.trans he.symm).symm (ne_of_sides (hX e') (hY a))
    · exact hjoin' e e' he
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · obtain ⟨e, s, hs, he⟩ := hall i θ
      refine ⟨finSumFinEquiv (.inl e), s, hs, ?_⟩
      simpa [F, C] using he
    · obtain ⟨e, s, hs, he⟩ := hall' i θ
      refine ⟨finSumFinEquiv (.inr e), s, hs, ?_⟩
      simpa [F, C] using he
  · simp only [D'', besideDiagram, F, C, Equiv.symm_apply_apply] at he ⊢
    revert he
    rcases finSumFinEquiv.symm x with x | x <;> intro he <;>
      simp only [Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, Knot.Link.append_castAdd,
        Knot.Link.append_natAdd] at he ⊢
    exacts [hover x s hs s' hs' he, hover' x s hs s' hs' he]

end FurtherProofs.SplitProduct

end
