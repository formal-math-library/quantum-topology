/-
A redrawing draws the link under a placement.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.CollarTwist
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Lifts
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Redrawing
import Canon.Lemmas.FloerLinks.MoveStep.Placement.TightChains

/-!
# Drawings of redrawn diagrams

When a homeomorphism of the plane carries the arcs of a redrawing along those of a diagram and its
other segments along those outside, the redrawing draws what the diagram draws.

## Main definitions and results

* `FloerLinks.MovePlacement.IsPlacement`: what such a homeomorphism does near and outside the
  collar.
* `FloerLinks.MovePlacement.draws_redrawing`: the redrawing draws the link.
-/

noncomputable section

open Real Set GlFoam FoamCat
open scoped Manifold ContDiff

namespace FloerLinks.MovePlacement

/-- The map fixes the points beyond `R₂`; it takes a point at radius `σ` of the `i`-th connector,
and one of the segment `f i` that crosses the collar, to the point at radius `st σ` of this
segment. -/
structure IsPlacement (c : ℝ × ℝ) (r R R₂ : ℝ) {n a : ℕ} (f : Fin n → Fin a × Bool) (K : ℕ)
    (v : ℕ → ℕ → ℝ × ℝ) (α : Fin a × Bool → ℝ → ℝ) (H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (st : ℝ → ℝ) : Prop where
  radii : 0 < r ∧ r < R ∧ R < R₂
  continuous : Continuous st
  strictMono : StrictMono st
  start : st r = R
  outer : ∀ σ, R₂ ≤ σ → st σ = σ
  fix : ∀ x, R₂ ≤ ‖planeVector c x‖ → H x = x
  bijective : Function.Bijective f
  connector : ∀ i : Fin n, ∀ s < K, ∀ x ∈ segment ℝ (v i (s + 1)) (v i s),
    H x = polarPoint c (st ‖planeVector c x‖) (α (f i) (st ‖planeVector c x‖))
  stub : ∀ i : Fin n, ∀ σ ∈ Icc R R₂,
    H (polarPoint c σ (α (f i) σ)) = polarPoint c (st σ) (α (f i) (st σ))

/-- A parameter read in the direction given by a side. -/
def orient (b : Bool) (s : ℝ) : ℝ := if b then s else 1 - s

theorem orient_mem {b : Bool} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : orient b s ∈ Icc (0 : ℝ) 1 := by
  cases b
  · exact ⟨by simp [orient]; exact hs.2, by simp [orient]; exact hs.1⟩
  · exact hs

theorem orient_orient (b : Bool) (s : ℝ) : orient b (orient b s) = s := by
  cases b <;> simp [orient]

theorem strictMonoOn_orient {b : Bool} {τ : ℝ → ℝ} (hτ : StrictMonoOn τ (Icc 0 1)) :
    StrictMonoOn (fun s => orient b (τ (orient b s))) (Icc 0 1) := by
  intro s hs t ht hst
  cases b
  · simp only [orient, Bool.false_eq_true, if_false]
    have := hτ (show 1 - t ∈ Icc (0 : ℝ) 1 from ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (show 1 - s ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hs.2], by linarith [hs.1]⟩) (by linarith)
    linarith
  · exact hτ hs ht hst

theorem edgePoint_stub {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {a : ℕ} {L : Fin a → ℕ}
    {g : Fin a → ℕ → Fin D.numEdges} (h : IsArcIndex D U L g) (x : Fin a × Bool) (s : ℝ) :
    edgePoint D (h.stub x) s = AffineMap.lineMap (h.rimPoint x) (h.farEnd x) (orient x.2 s) := by
  obtain ⟨i, _ | _⟩ := x
  · simp only [orient, Bool.false_eq_true, if_false, AffineMap.lineMap_apply_one_sub]
    rw [edgePoint, h.head_stub_false]
    rfl
  · simp only [orient, if_true]
    rw [edgePoint, h.tail_stub_true]
    rfl

variable {D S E : DrawnDiagram} {c : ℝ × ℝ} {r R R₂ : ℝ} {a m n K : ℕ} {L LS : Fin a → ℕ}
  {g : Fin a → ℕ → Fin D.numEdges} {gS : Fin a → ℕ → Fin S.numEdges}
  {h : IsArcIndex D (roundDisc c R) L g} {α : Fin a × Bool → ℝ → ℝ}
  {f : Fin n → Fin a × Bool} {φ ψ : ℕ → ℝ} {v : ℕ → ℕ → ℝ × ℝ} {ρ : ℕ → ℝ} {β : ℕ → ℝ → ℝ}
  {H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {st : ℝ → ℝ} {σ : Fin a → ℝ → ℝ}

open IsChainSystem in
/-- **The redrawing draws the link.**  The placement must carry the arcs of the tangle along the
arcs of the diagram, the crossings to crossings with over branch on over branch. -/
theorem draws_redrawing (hD : FitsDisc D (roundDisc c R) m) (hcol : IsCollar D c R R₂ h α)
    (hS : IsArcIndex S (roundDisc c r) LS gS) (hc : IsConnectors c r R n φ ψ K v ρ β)
    (hE : IsRedrawing E D S c R r m K (fun i => (f i).2) v)
    (hP : IsPlacement c r R R₂ f K v α H st)
    (hσ : ∀ i, ContinuousOn (σ i) (Icc 0 1) ∧ StrictMonoOn (σ i) (Icc 0 1) ∧ σ i 0 = 0 ∧
      σ i 1 = 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        H ((hS.chain i).path t) = (h.chain i).path (σ i t))
    (hmatch : ∀ (x : Fin S.numCrossings) i k s j l t, Runs hS.chain i k s → Runs hS.chain j l t →
      gS i k = S.overEdge x → gS j l = S.underEdge x →
      edgePoint S (S.overEdge x) s = edgePoint S (S.underEdge x) t →
      ∃ y k' s' l' t', Runs h.chain i k' s' ∧ Runs h.chain j l' t' ∧
        g i k' = D.overEdge y ∧ g j l' = D.underEdge y ∧
        edgePoint D (D.overEdge y) s' = edgePoint D (D.underEdge y) t' ∧
        (h.chain i).time k' s' = σ i ((hS.chain i).time k s) ∧
        (h.chain j).time l' t' = σ j ((hS.chain j).time l t))
    (hiso : ∃ φ : PlaneIsotopy, ∀ x, φ.toFun 1 x = H x) {N : ℕ}
    {Lk : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) N}
    {χ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hdraw : Draws D Lk χ) :
    Draws E Lk (H.trans χ) := by
  classical
  obtain ⟨⟨ψ₀, hψ₀⟩, hproj, comp, u, hu, hjoin, hall, hover⟩ := hdraw
  refine ⟨?_, hproj, ?_⟩
  · obtain ⟨φ₀, hφ₀⟩ := hiso
    refine ⟨⟨fun t => (φ₀.toFun t).trans (ψ₀.toFun t), ψ₀.2.1.comp (continuous_fst.prodMk φ₀.2.1),
      fun x => ?_⟩, fun x => ?_⟩
    · show ψ₀.toFun 0 (φ₀.toFun 0 x) = x
      exact (ψ₀.2.2 _).trans (φ₀.2.2 x)
    · show ψ₀.toFun 1 (φ₀.toFun 1 x) = χ (H x)
      rw [hφ₀, hψ₀]
  obtain ⟨hr, hrR, hRR⟩ := hP.radii
  have hR : 0 < R := hr.trans hrR
  have hu' : ∀ e, ContinuousOn (u e) (Icc 0 1) ∧ StrictMonoOn (u e) (Icc 0 1) :=
    fun e => ⟨(hu e).1, (hu e).2.1⟩
  choose I w hwc hwm hw using fun i =>
    exists_chainLift hu' hjoin (h.chain i)
  have hRR₂ : R ≤ R₂ := hRR.le
  -- radii
  have hst : ∀ ρ ∈ Icc r R₂, R ≤ st ρ ∧ st ρ ≤ R₂ := fun ρ hρ =>
    ⟨hP.start ▸ hP.strictMono.monotone hρ.1,
      (hP.strictMono.monotone hρ.2).trans_eq (hP.outer R₂ le_rfl)⟩
  have hinD : ∀ {d}, InDisc D (roundDisc c R) d → ∀ {y}, y ∈ segment ℝ (D.tail d) (D.head d) →
      ‖planeVector c y‖ ≤ R := fun {d} hd {y} hy =>
    (mem_roundDisc_iff hR.le).1 ((strictConvex_roundDisc c R).convex.segment_subset hd.1 hd.2 hy)
  have houtD : ∀ {d}, ¬InDisc D (roundDisc c R) d → ∀ {y}, y ∈ segment ℝ (D.tail d) (D.head d) →
      R ≤ ‖planeVector c y‖ := fun {d} hd {y} hy => not_lt.1 fun hlt =>
    notMem_interior_of_not_inDisc hD hd hy ((mem_interior_roundDisc_iff hR).2 hlt)
  have hpt : ∀ (G : DrawnDiagram) e, ∀ s ∈ Icc (0 : ℝ) 1,
      edgePoint G e s ∈ segment ℝ (G.tail e) (G.head e) := fun G e s hs =>
    segmentPoint_mem G e hs
  have hstub : ∀ x : Fin a × Bool, ∀ y ∈ segment ℝ (h.rimPoint x) (h.farEnd x),
      ‖planeVector c y‖ ≤ R₂ → ‖planeVector c y‖ ∈ Icc R R₂ ∧
        y = polarPoint c ‖planeVector c y‖ (α x ‖planeVector c y‖) := by
    intro x y hy hle
    obtain ⟨ρ, hρ, rfl⟩ := (hcol.mem_iff x y).1 ⟨hy, hle⟩
    rw [norm_planeVector_polarPoint c (hR.le.trans hρ.1)]
    exact ⟨hρ, rfl⟩
  have hstubH : ∀ x : Fin a × Bool, ∀ ρ ∈ Icc R R₂,
      H (polarPoint c ρ (α x ρ)) = polarPoint c (st ρ) (α x (st ρ)) := by
    intro x ρ hρ
    obtain ⟨i, rfl⟩ := hP.bijective.2 x
    exact hP.stub i ρ hρ
  -- where two lifts agree
  have hunique : ∀ {d d' : Fin D.numEdges} {τ τ' : ℝ}, τ ∈ Icc (0 : ℝ) 1 → τ' ∈ Icc (0 : ℝ) 1 →
      edgePoint D d τ = edgePoint D d' τ' →
      (R < ‖planeVector c (edgePoint D d τ)‖ ∧ ‖planeVector c (edgePoint D d τ)‖ ≤ R₂ ∨
        ∃ e, edgePoint D d τ = D.tail e ∨ edgePoint D d τ = D.head e) →
      Lk (comp d) (u d τ) = Lk (comp d') (u d' τ') := by
    intro d d' τ τ' hτ hτ' e hy
    by_cases hdd : d = d'
    · subst hdd
      rw [segmentPoint_injective D d e]
    rcases hy with ⟨hlo, hhi⟩ | hv
    · exfalso
      have key : ∀ d'' τ'', τ'' ∈ Icc (0 : ℝ) 1 → edgePoint D d'' τ'' = edgePoint D d τ →
          ∃ x, h.stub x = d'' ∧ edgePoint D d τ = polarPoint c ‖planeVector c (edgePoint D d τ)‖
            (α x ‖planeVector c (edgePoint D d τ)‖) := by
        intro d'' τ'' hτ'' e''
        have hy : edgePoint D d τ ∈ segment ℝ (D.tail d'') (D.head d'') :=
          e'' ▸ hpt D d'' τ'' hτ''
        obtain ⟨x, rfl⟩ := hcol.outer d'' (fun hin => (hinD hin hy).not_gt hlo) _ hy hhi
        rw [h.segment_stub] at hy
        exact ⟨x, rfl, (hstub x _ hy hhi).2⟩
      obtain ⟨x, rfl, ex⟩ := key d τ hτ rfl
      obtain ⟨x', rfl, ex'⟩ := key d' τ' hτ' e.symm
      exact hcol.ne x x' (fun q => hdd (congrArg h.stub q)) _ ⟨hlo.le, hhi⟩ (ex.symm.trans ex')
    · have hτ0 := eq_end_of_vertex hv hτ rfl
      have hτ0' := eq_end_of_vertex hv hτ' e.symm
      rcases endpoint_cases hτ0 hτ0' e with ⟨rfl, rfl⟩ | ⟨h', rfl, rfl⟩ | ⟨h', rfl, rfl⟩
      exacts [rfl, (hjoin d d' h').symm, hjoin d' d h']
  -- moving points along the segments of the collar
  have hradial : ∀ (x : Fin a × Bool) (A B : ℝ × ℝ),
      StrictMonoOn (fun s : ℝ => ‖planeVector c (AffineMap.lineMap A B s)‖) (Icc 0 1) →
      (∀ X ∈ segment ℝ A B, r ≤ ‖planeVector c X‖ ∧
        (‖planeVector c X‖ ≤ R₂ → H X = polarPoint c (st ‖planeVector c X‖)
          (α x (st ‖planeVector c X‖))) ∧
        (R₂ < ‖planeVector c X‖ → X ∈ segment ℝ (h.rimPoint x) (h.farEnd x))) →
      ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc 0 1) ∧ StrictMonoOn τ (Icc 0 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
        τ s ∈ Icc (0 : ℝ) 1 ∧
          AffineMap.lineMap (h.rimPoint x) (h.farEnd x) (τ s) = H (AffineMap.lineMap A B s) := by
    intro x A B hA hX
    have hPQ : h.rimPoint x ≠ h.farEnd x := fun e => h.farEnd_notMem x (e ▸ h.rimPoint_mem x)
    have hd := hcol.dot_nonneg hR x
    have hmono := norm_lineMap_strictMono (c := c) hd hPQ
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap A B s ∈ segment ℝ A B := fun s hs =>
      segment_eq_image_lineMap ℝ A B ▸ mem_image_of_mem _ hs
    have hseg : ∀ X ∈ segment ℝ (h.rimPoint x) (h.farEnd x), ∃ τ ∈ Icc (0 : ℝ) 1,
        AffineMap.lineMap (h.rimPoint x) (h.farEnd x) τ = X := fun X hX => by
      rwa [segment_eq_image_lineMap] at hX
    obtain ⟨τ, hτc, hτm, hτ⟩ := exists_radialReparam hd hPQ hP.continuous hP.strictMono hA
      fun s hs => by
        obtain ⟨hge, -, hfar⟩ := hX _ (hmem s hs)
        rw [hcol.norm_rimPoint hR x]
        rcases le_or_gt ‖planeVector c (AffineMap.lineMap A B s)‖ R₂ with hle | hgt
        · obtain ⟨hlo, hhi⟩ := hst _ ⟨hge, hle⟩
          exact ⟨hlo, hhi.trans (hcol.farEnd_lt x).le⟩
        · obtain ⟨τ, hτ, e⟩ := hseg _ (hfar hgt)
          rw [hP.outer _ hgt.le]
          refine ⟨hRR₂.trans hgt.le, ?_⟩
          rw [← e]
          simpa using hmono.monotoneOn hτ ⟨zero_le_one, le_rfl⟩ hτ.2
    refine ⟨τ, hτc, hτm, fun s hs => ⟨(hτ s hs).1, ?_⟩⟩
    obtain ⟨hge, hnear, hfar⟩ := hX _ (hmem s hs)
    obtain ⟨τ₀, hτ₀, e, en⟩ : ∃ τ₀ ∈ Icc (0 : ℝ) 1,
        AffineMap.lineMap (h.rimPoint x) (h.farEnd x) τ₀ = H (AffineMap.lineMap A B s) ∧
        ‖planeVector c (H (AffineMap.lineMap A B s))‖ =
          st ‖planeVector c (AffineMap.lineMap A B s)‖ := by
      rcases le_or_gt ‖planeVector c (AffineMap.lineMap A B s)‖ R₂ with hle | hgt
      · obtain ⟨hlo, hhi⟩ := hst _ ⟨hge, hle⟩
        obtain ⟨hy, -⟩ := (hcol.mem_iff x (H (AffineMap.lineMap A B s))).2
          ⟨_, ⟨hlo, hhi⟩, hnear hle⟩
        obtain ⟨τ₀, hτ₀, e⟩ := hseg _ hy
        refine ⟨τ₀, hτ₀, e, ?_⟩
        rw [hnear hle, norm_planeVector_polarPoint c (hR.le.trans hlo)]
      · obtain ⟨τ₀, hτ₀, e⟩ := hseg _ (hfar hgt)
        exact ⟨τ₀, hτ₀, by rw [e, hP.fix _ hgt.le], by rw [hP.fix _ hgt.le, hP.outer _ hgt.le]⟩
    obtain rfl : τ s = τ₀ := by
      refine hmono.injOn (hτ s hs).1 hτ₀ ?_
      show ‖planeVector c _‖ = ‖planeVector c _‖
      rw [(hτ s hs).2, e, en]
    exact e
  -- the kinds of segments
  have hinner : ∀ {e}, InDisc E (roundDisc c r) e → ∃ i, ∃ k < LS i,
      S.tail (gS i k) = E.tail e ∧ S.head (gS i k) = E.head e := by
    intro e he
    have : (E.tail e, E.head e) ∈ {x | ∃ e, InDisc E (roundDisc c r) e ∧
        x = (E.tail e, E.head e)} := ⟨e, he, rfl⟩
    rw [← hE.inside.1] at this
    obtain ⟨d, hd, e₀⟩ := this
    obtain ⟨i, k, hk, rfl⟩ := hS.cover d hd
    exact ⟨i, k, hk, (Prod.mk.inj e₀).1.symm, (Prod.mk.inj e₀).2.symm⟩
  have houter : ∀ {e}, ¬InDisc E (roundDisc c r) e →
      (∃ d, ¬InDisc D (roundDisc c R) d ∧ D.tail d = E.tail e ∧ D.head d = E.head e) ∨
        ∃ i : Fin n, ∃ s < K, (connectorEnds v (f i).2 i s).1 = E.tail e ∧
          (connectorEnds v (f i).2 i s).2 = E.head e := by
    intro e he
    have : (E.tail e, E.head e) ∈ {x | ∃ e, ¬InDisc E (roundDisc c r) e ∧
        x = (E.tail e, E.head e)} := ⟨e, he, rfl⟩
    rw [hE.outside] at this
    rcases this with ⟨d, hd, e₀⟩ | ⟨i, s, hs, e₀⟩
    exacts [.inl ⟨d, hd, (Prod.mk.inj e₀).1.symm, (Prod.mk.inj e₀).2.symm⟩,
      .inr ⟨i, s, hs, (congrArg Prod.fst e₀).symm, (congrArg Prod.snd e₀).symm⟩]
  have hconnNorm : ∀ (i : Fin n), ∀ s < K, ∀ X ∈ segment ℝ (v i (s + 1)) (v i s),
      r ≤ ‖planeVector c X‖ ∧ ‖planeVector c X‖ ≤ R := by
    intro i s hs X hX
    obtain ⟨ρ', hρ', rfl⟩ := (hc.mem_segment_iff i i.isLt.le s hs X).1 hX
    rw [norm_planeVector_polarPoint c (hr.le.trans ((hc.radius_bounds hs).1.trans hρ'.1))]
    exact ⟨(hc.radius_bounds hs).1.trans hρ'.1, hρ'.2.trans (hc.radius_bounds hs.le).2⟩
  have hnotConn : ∀ d, ¬InDisc D (roundDisc c R) d → ∀ (i : Fin n) (s : ℕ), s < K →
      ¬((connectorEnds v (f i).2 i s).1 = D.tail d ∧
        (connectorEnds v (f i).2 i s).2 = D.head d) := by
    intro d hd i s hs hq
    have hlt : ‖planeVector c (v i (s + 1))‖ < R := by
      rw [hc.norm_vertex i (s + 1) hs]
      exact (hc.radius_lt s hs).trans_le (hc.radius_bounds hs.le).2
    refine hlt.not_ge (houtD hd ?_)
    rcases hb : (f i).2 <;>
      simp only [connectorEnds, hb, Bool.false_eq_true, if_false, if_true] at hq
    exacts [hq.2 ▸ right_mem_segment ℝ _ _, hq.1 ▸ left_mem_segment ℝ _ _]
  have hedge : ∀ (G : DrawnDiagram) e (F : DrawnDiagram) e', G.tail e = F.tail e' →
      G.head e = F.head e' → ∀ s, edgePoint G e s = edgePoint F e' s :=
    fun G e F e' ht hh s => by rw [edgePoint, edgePoint, ht, hh]
  have hσmem : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, σ i t ∈ Icc (0 : ℝ) 1 := fun i t ht =>
    ⟨(hσ i).2.2.1.symm.trans_le ((hσ i).2.1.monotoneOn ⟨le_rfl, zero_le_one⟩ ht ht.1),
      ((hσ i).2.1.monotoneOn ht ⟨zero_le_one, le_rfl⟩ ht.2).trans_eq (hσ i).2.2.2.1⟩
  have hSrun : ∀ i k, k < LS i → ∀ s ∈ Icc (0 : ℝ) 1,
      s ∈ Icc ((hS.chain i).lo k) ((hS.chain i).hi k) := fun i k hk s hs =>
    ((hS.runs_iff (i := i)).2 ⟨hk, hs⟩).2
  -- a lift for each segment
  have hex : ∀ e : Fin E.numEdges, ∃ (i' : Fin N) (u₁ : ℝ → ℝ),
      ContinuousOn u₁ (Icc 0 1) ∧ StrictMonoOn u₁ (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∃ d, ∃ τ ∈ Icc (0 : ℝ) 1, edgePoint D d τ = H (edgePoint E e s) ∧
        Lk i' (u₁ s) = Lk (comp d) (u d τ) ∧
        ∀ d₀, ¬InDisc D (roundDisc c R) d₀ → D.tail d₀ = E.tail e → D.head d₀ = E.head e →
          d = d₀) ∧
      ∀ i, ∀ k < LS i, InDisc E (roundDisc c r) e → S.tail (gS i k) = E.tail e →
        i' = I i ∧ ∀ s, u₁ s = w i (σ i ((hS.chain i).time k s)) := by
    intro e
    by_cases he : InDisc E (roundDisc c r) e
    · obtain ⟨i, k, hk, ht, hh⟩ := hinner he
      have htime : ∀ s ∈ Icc (0 : ℝ) 1, (hS.chain i).time k s ∈ Icc (0 : ℝ) 1 := fun s hs =>
        (hS.chain i).time_mem hk (hSrun i k hk s hs)
      refine ⟨I i, fun s => w i (σ i ((hS.chain i).time k s)), ?_, fun s hs t ht hst => ?_,
        fun s hs => ?_, fun j l hl _ hjl => ?_⟩
      · refine (hwc i).comp (((hσ i).1).comp ?_ htime) fun s hs => hσmem i _ (htime s hs)
        unfold EdgeChain.time
        fun_prop
      · exact hwm i (hσmem i _ (htime s hs)) (hσmem i _ (htime t ht))
          ((hσ i).2.1 (htime s hs) (htime t ht) ((hS.chain i).time_lt hk hst))
      · obtain ⟨j, hj, τ, hτ, ej⟩ :=
          (h.chain i).exists_time (hσmem i _ (htime s hs))
        obtain ⟨hlo, -, hhi⟩ := (h.chain i).lo_lt_hi hj
        refine ⟨(h.chain i).edge j, τ, ⟨hlo.trans hτ.1, hτ.2.trans hhi⟩, ?_, ?_, fun d₀ hd₀ ht₀ _ => ?_⟩
        · rw [← hedge S (gS i k) E e ht hh s]
          refine ((h.chain i).path_time hj hτ).symm.trans ?_
          rw [ej, ← (hσ i).2.2.2.2 _ (htime s hs)]
          exact congrArg H ((hS.chain i).path_time hk (hSrun i k hk s hs))
        · simp only [← ej]
          exact hw i j hj τ hτ
        · refine absurd ((mem_roundDisc_iff hr.le).1 he.1) (not_le.2 (hrR.trans_le ?_))
          exact ht₀ ▸ houtD hd₀ (left_mem_segment ℝ _ _)
      · obtain ⟨rfl, rfl⟩ := hS.inj i j k hk l hl (S.tail_injective (ht.trans hjl.symm))
        exact ⟨rfl, fun s => rfl⟩
    have hmk : ∀ (x : Fin a × Bool) (A B : ℝ × ℝ) (τ : ℝ → ℝ),
        (ContinuousOn τ (Icc 0 1) ∧ StrictMonoOn τ (Icc 0 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
          τ s ∈ Icc (0 : ℝ) 1 ∧
            AffineMap.lineMap (h.rimPoint x) (h.farEnd x) (τ s) = H (AffineMap.lineMap A B s)) →
        (∀ s, edgePoint E e s = AffineMap.lineMap A B (orient x.2 s)) →
        (∀ d₀, ¬InDisc D (roundDisc c R) d₀ → D.tail d₀ = E.tail e → D.head d₀ = E.head e →
          h.stub x = d₀) →
        ∃ (i' : Fin N) (u₁ : ℝ → ℝ), ContinuousOn u₁ (Icc 0 1) ∧ StrictMonoOn u₁ (Icc 0 1) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, ∃ d, ∃ τ ∈ Icc (0 : ℝ) 1,
            edgePoint D d τ = H (edgePoint E e s) ∧ Lk i' (u₁ s) = Lk (comp d) (u d τ) ∧
            ∀ d₀, ¬InDisc D (roundDisc c R) d₀ → D.tail d₀ = E.tail e → D.head d₀ = E.head e →
              d = d₀) ∧
          ∀ i, ∀ k < LS i, InDisc E (roundDisc c r) e → S.tail (gS i k) = E.tail e →
            i' = I i ∧ ∀ s, u₁ s = w i (σ i ((hS.chain i).time k s)) := by
      rintro x A B τ ⟨hτc, hτm, hτ⟩ hAB hd₀
      have horient : Continuous (orient x.2) := by
        unfold orient; split_ifs <;> fun_prop
      have hmem : ∀ s ∈ Icc (0 : ℝ) 1, orient x.2 (τ (orient x.2 s)) ∈ Icc (0 : ℝ) 1 :=
        fun s hs => orient_mem (hτ _ (orient_mem hs)).1
      refine ⟨comp (h.stub x), fun s => u (h.stub x) (orient x.2 (τ (orient x.2 s))), ?_,
        fun s hs t ht hst => (hu' _).2 (hmem s hs) (hmem t ht) (strictMonoOn_orient hτm hs ht hst),
        fun s hs => ⟨_, _, hmem s hs, ?_, rfl, hd₀⟩, fun i k _ hin => absurd hin he⟩
      · exact (hu' _).1.comp (horient.comp_continuousOn
          (hτc.comp horient.continuousOn fun s hs => orient_mem hs)) hmem
      · rw [edgePoint_stub, orient_orient, (hτ _ (orient_mem hs)).2, hAB]
    rcases houter he with ⟨d, hd, ht, hh⟩ | ⟨i, s₀, hs₀, ht, hh⟩
    · have hd₀ : ∀ d₀, D.tail d₀ = E.tail e → d = d₀ := fun d₀ h₀ =>
        D.tail_injective (ht.trans h₀.symm)
      by_cases hx : ∃ x, h.stub x = d
      · obtain ⟨x, rfl⟩ := hx
        have hPQ : h.rimPoint x ≠ h.farEnd x := fun q =>
          h.farEnd_notMem x (q ▸ h.rimPoint_mem x)
        obtain ⟨τ, hτ⟩ := hradial x (h.rimPoint x) (h.farEnd x)
          (norm_lineMap_strictMono (hcol.dot_nonneg hR x) hPQ) fun X hX =>
            ⟨hrR.le.trans (houtD hd (by rw [h.segment_stub]; exact hX)), fun hle => by
              obtain ⟨hmem, e₀⟩ := hstub x X hX hle
              conv_lhs => rw [e₀]
              exact hstubH x _ hmem, fun _ => hX⟩
        exact hmk x _ _ τ hτ
          (fun s => (hedge E e D _ ht.symm hh.symm s).trans (edgePoint_stub h x s))
          fun d₀ _ h₀ _ => hd₀ d₀ h₀
      · refine ⟨comp d, u d, (hu' d).1, (hu' d).2, fun s hs => ⟨d, s, hs, ?_, rfl,
          fun d₀ _ h₀ _ => hd₀ d₀ h₀⟩, fun i k _ hin => absurd hin he⟩
        rw [hedge D d E e ht hh s]
        refine (hP.fix _ (le_of_not_ge fun hle => hx ?_)).symm
        exact hcol.outer d hd _ ((hedge D d E e ht hh s) ▸ hpt D d s hs) hle
    · obtain ⟨τ, hτ⟩ := hradial (f i) (v i (s₀ + 1)) (v i s₀)
        (hc.norm_strictMonoOn hr i.isLt.le hs₀) fun X hX =>
          ⟨(hconnNorm i s₀ hs₀ X hX).1, fun _ => hP.connector i s₀ hs₀ X hX,
            fun hgt => absurd ((hconnNorm i s₀ hs₀ X hX).2.trans hRR₂) (not_le.2 hgt)⟩
      refine hmk (f i) _ _ τ hτ (fun s => ?_) fun d₀ hn h₀ h₀' =>
        absurd ⟨ht.trans h₀.symm, hh.trans h₀'.symm⟩ (hnotConn d₀ hn i s₀ hs₀)
      rw [edgePoint, ← ht, ← hh]
      rcases hb : (f i).2 <;>
        simp only [connectorEnds, orient, Bool.false_eq_true, if_false, if_true,
          AffineMap.lineMap_apply_one_sub]
  choose comp' u₁ hc₁ hm₁ hlift hin₁ using hex
  have hrimVertex : ∀ x, ∃ d, h.rimPoint x = D.tail d ∨ h.rimPoint x = D.head d := by
    rintro ⟨j, _ | _⟩
    exacts [⟨g j 0, .inl rfl⟩, ⟨g j (L j - 1), .inr rfl⟩]
  -- a point at radius `R` or further out in the collar is a vertex or no crossing
  have hnorm : ∀ {ρ : ℝ} {x : Fin a × Bool}, ρ ∈ Icc R R₂ →
      R < ‖planeVector c (polarPoint c ρ (α x ρ))‖ ∧
          ‖planeVector c (polarPoint c ρ (α x ρ))‖ ≤ R₂ ∨
        ∃ d, polarPoint c ρ (α x ρ) = D.tail d ∨ polarPoint c ρ (α x ρ) = D.head d := by
    intro ρ x hρ
    rw [norm_planeVector_polarPoint c (hR.le.trans hρ.1)]
    rcases eq_or_lt_of_le hρ.1 with rfl | hlt
    · rw [← hcol.rimPoint_eq]
      exact .inr (hrimVertex x)
    · exact .inl ⟨hlt, hρ.2⟩
  -- the images of vertices outside the tangle are no crossings
  have hvertex : ∀ e, ¬InDisc E (roundDisc c r) e → ∀ X, (X = E.tail e ∨ X = E.head e) →
      R < ‖planeVector c (H X)‖ ∧ ‖planeVector c (H X)‖ ≤ R₂ ∨
        ∃ d, H X = D.tail d ∨ H X = D.head d := by
    intro e he X hX
    rcases houter he with ⟨d, hd, ht, hh⟩ | ⟨i, s, hs, ht, hh⟩
    · have hXd : X = D.tail d ∨ X = D.head d := by rwa [ht, hh]
      have hmem : X ∈ segment ℝ (D.tail d) (D.head d) := segment_pair_subset hXd
      by_cases hle : ‖planeVector c X‖ ≤ R₂
      · obtain ⟨x, rfl⟩ := hcol.outer d hd X hmem hle
        rw [h.segment_stub] at hmem
        obtain ⟨hρ, e₀⟩ := hstub x X hmem hle
        rw [(congrArg H e₀).trans (hstubH x _ hρ)]
        exact hnorm (hst _ ⟨hrR.le.trans hρ.1, hρ.2⟩)
      · exact .inr ⟨d, by rwa [hP.fix X (not_le.1 hle).le]⟩
    · have hmem : X ∈ segment ℝ (v i (s + 1)) (v i s) := by
        rw [← (show segment ℝ (connectorEnds v (f i).2 i s).1 (connectorEnds v (f i).2 i s).2 =
          segment ℝ (v i (s + 1)) (v i s) by
            rcases hb : (f i).2
            · exact segment_symm ℝ _ _
            · rfl), ht, hh]
        exact segment_pair_subset hX
      rw [hP.connector i s hs X hmem]
      exact hnorm (hst _ ⟨(hconnNorm i s hs X hmem).1, (hconnNorm i s hs X hmem).2.trans hRR₂⟩)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨comp', u₁, fun e => ⟨hc₁ e, hm₁ e, fun s hs => ?_⟩, fun e e' hnext => ?_,
    fun i θ => ?_, fun x s hs s' hs' hx => ?_⟩
  · obtain ⟨d, τ, hτ, e₁, e₂, -⟩ := hlift e s hs
    rw [e₂, (hu d).2.2 τ hτ]
    exact congrArg χ e₁
  · -- consecutive segments
    by_cases hboth : InDisc E (roundDisc c r) e ∧ InDisc E (roundDisc c r) e'
    · obtain ⟨i, k, hk, ht, hh⟩ := hinner hboth.1
      obtain ⟨j, l, hl, ht', -⟩ := hinner hboth.2
      have hst' : S.tail (gS j l) = S.head (gS i k) := ht'.trans (hnext.trans hh.symm)
      obtain ⟨rfl, rfl⟩ : j = i ∧ l = k + 1 := by
        rcases Nat.lt_or_ge (k + 1) (LS i) with hlt | hge
        · exact hS.inj j i l hl (k + 1) hlt (S.tail_injective (hst'.trans (hS.next i k hlt).symm))
        · rcases l with _ | l'
          · obtain rfl : k = LS i - 1 := by omega
            exact absurd hst'.symm (hS.ends_ne i j)
          · obtain ⟨rfl, rfl⟩ := hS.inj j i l' (by omega) k hk
              (S.head_injective ((hS.next j l' hl).symm.trans hst'))
            omega
      obtain ⟨hI, hu₀⟩ := hin₁ e j k hk hboth.1 ht
      obtain ⟨hI', hu₁⟩ := hin₁ e' j (k + 1) hl hboth.2 ht'
      rw [hI, hI', hu₀, hu₁, ((hS.chain j).time_next hl).1]
    · obtain ⟨d, τ, hτ, e₁, e₂, -⟩ := hlift e' 0 h01
      obtain ⟨d', τ', hτ', e₁', e₂', -⟩ := hlift e 1 h11
      rw [show edgePoint E e' 0 = E.tail e' from AffineMap.lineMap_apply_zero _ _] at e₁
      rw [show edgePoint E e 1 = E.head e from AffineMap.lineMap_apply_one _ _] at e₁'
      rw [e₂, e₂']
      refine hunique hτ hτ' (e₁.trans ((congrArg H hnext).trans e₁'.symm)) ?_
      rw [e₁]
      rcases not_and_or.1 hboth with hn | hn
      exacts [hvertex e hn _ (.inr hnext), hvertex e' hn _ (.inl rfl)]
  · -- every point of the link is met
    obtain ⟨d, s, hs, hd⟩ := hall i θ
    by_cases hin : InDisc D (roundDisc c R) d
    · obtain ⟨j, k, hk, rfl⟩ := h.cover d hin
      have hsk : s ∈ Icc ((h.chain j).lo k) ((h.chain j).hi k) :=
        ((h.runs_iff (i := j)).2 ⟨hk, hs⟩).2
      have ht := (h.chain j).time_mem hk hsk
      obtain ⟨t₀, ht₀, et⟩ := intermediate_value_Icc zero_le_one (hσ j).1
        (show (h.chain j).time k s ∈ Icc (σ j 0) (σ j 1) by
          rw [(hσ j).2.2.1, (hσ j).2.2.2.1]; exact ht)
      obtain ⟨k', hk', s₁, hs₁, ek'⟩ := (hS.chain j).exists_time ht₀
      have hs₁' : s₁ ∈ Icc (0 : ℝ) 1 := ((hS.runs_iff (i := j)).1 ⟨hk', hs₁⟩).2
      have : (S.tail (gS j k'), S.head (gS j k')) ∈ {x | ∃ e, InDisc E (roundDisc c r) e ∧
          x = (E.tail e, E.head e)} := hE.inside.1 ▸ ⟨_, hS.inDisc j k' hk', rfl⟩
      obtain ⟨e, he, ee⟩ := this
      obtain ⟨hI, hu₀⟩ := hin₁ e j k' hk' he (Prod.mk.inj ee).1
      refine ⟨e, s₁, hs₁', ?_⟩
      rw [hI, hu₀, ek', et, hw j k hk s hsk, hd]
      rfl
    set y := edgePoint D d s with hy
    have hyd : y ∈ segment ℝ (D.tail d) (D.head d) := hpt D d s hs
    have hofE : ∀ e, ∀ s₁ ∈ Icc (0 : ℝ) 1, H (edgePoint E e s₁) = y →
        ((R < ‖planeVector c y‖ ∧ ‖planeVector c y‖ ≤ R₂ ∨ ∃ d', y = D.tail d' ∨ y = D.head d') ∨
          D.tail d = E.tail e ∧ D.head d = E.head e ∧ s₁ = s) →
        ∃ e, ∃ s₁ ∈ Icc (0 : ℝ) 1, Lk i θ = Lk (comp' e) (u₁ e s₁) := by
      intro e s₁ hs₁ hH hcase
      obtain ⟨d', τ, hτ, e₁, e₂, hd'⟩ := hlift e s₁ hs₁
      refine ⟨e, s₁, hs₁, ?_⟩
      rw [hd, e₂]
      rcases hcase with hrange | ⟨ht, hh, rfl⟩
      · exact hunique hs hτ (hH.symm.trans e₁.symm) hrange
      · obtain rfl := hd' d hin ht hh
        rw [segmentPoint_injective D d' (e₁.trans hH)]
    obtain ⟨e, ht, hh⟩ : ∃ e, D.tail d = E.tail e ∧ D.head d = E.head e := by
      have : (D.tail d, D.head d) ∈ {x | ∃ e, ¬InDisc E (roundDisc c r) e ∧
          x = (E.tail e, E.head e)} := hE.outside ▸ .inl ⟨d, hin, rfl⟩
      obtain ⟨e, -, ee⟩ := this
      exact ⟨e, Prod.mk.inj ee⟩
    by_cases hgt : R₂ < ‖planeVector c y‖
    · refine hofE e s hs ?_ (.inr ⟨ht, hh, rfl⟩)
      rw [← hedge D d E e ht hh s]
      exact hP.fix y hgt.le
    push Not at hgt
    obtain ⟨x, rfl⟩ := hcol.outer d hin y hyd hgt
    rw [h.segment_stub] at hyd
    obtain ⟨hρ, hyp⟩ := hstub x y hyd hgt
    have hyv : R < ‖planeVector c y‖ ∧ ‖planeVector c y‖ ≤ R₂ ∨
        ∃ d', y = D.tail d' ∨ y = D.head d' := by
      rw [hyp]
      exact hnorm hρ
    -- the point comes from a connector or from the segment
    obtain ⟨ρ', hρ', eρ⟩ := intermediate_value_Icc (hrR.le.trans hRR₂) hP.continuous.continuousOn
      (show ‖planeVector c y‖ ∈ Icc (st r) (st R₂) by
        rw [hP.start, hP.outer R₂ le_rfl]; exact hρ)
    rcases le_total ρ' R with hR' | hR'
    · obtain ⟨i', rfl⟩ := hP.bijective.2 x
      obtain ⟨s₀, hs₀, hX⟩ := hc.exists_mem i'.isLt.le ⟨hρ'.1, hR'⟩
      have : connectorEnds v (f i').2 i' s₀ ∈ {x | ∃ e, ¬InDisc E (roundDisc c r) e ∧
          x = (E.tail e, E.head e)} := hE.outside ▸ .inr ⟨i', s₀, hs₀, rfl⟩
      obtain ⟨e', -, ee⟩ := this
      have hX' : polarPoint c ρ' (β i' ρ') ∈ segment ℝ (E.tail e') (E.head e') := by
        rw [show E.tail e' = (connectorEnds v (f i').2 i' s₀).1 from (congrArg Prod.fst ee).symm,
          show E.head e' = (connectorEnds v (f i').2 i' s₀).2 from (congrArg Prod.snd ee).symm]
        rcases hb : (f i').2
        · exact segment_symm ℝ (v i' s₀) (v i' (s₀ + 1)) ▸ hX
        · exact hX
      rw [segment_eq_image_lineMap] at hX'
      obtain ⟨s₁, hs₁, e₁⟩ := hX'
      refine hofE e' s₁ hs₁ ?_ (.inl hyv)
      rw [edgePoint, e₁, hP.connector i' s₀ hs₀ _ hX,
        norm_planeVector_polarPoint c (hr.le.trans hρ'.1), eρ, ← hyp]
    · have hX := ((hcol.mem_iff x (polarPoint c ρ' (α x ρ'))).2 ⟨ρ', ⟨hR', hρ'.2⟩, rfl⟩).1
      rw [← h.segment_stub, ht, hh, segment_eq_image_lineMap] at hX
      obtain ⟨s₁, hs₁, e₁⟩ := hX
      refine hofE e s₁ hs₁ ?_ (.inl hyv)
      rw [edgePoint, e₁, hstubH x ρ' ⟨hR', hρ'.2⟩, eρ, ← hyp]
  · -- crossings
    obtain ⟨d, τ, hτ, e₁, e₂, hd⟩ := hlift (E.overEdge x) s hs
    obtain ⟨d', τ', hτ', e₁', e₂', hd'⟩ := hlift (E.underEdge x) s' hs'
    by_cases hlt : (x : ℕ) < m
    · obtain ⟨a₁, a₂, a₃, a₄⟩ := hE.corner x ⟨x, hlt.trans_le hD.1⟩ rfl hlt
      obtain ⟨hno, hnu⟩ := not_inDisc_of_outer (strictConvex_roundDisc c R).convex
        ⟨c, lt_mem_interior (by simp; positivity)⟩ hD (c := ⟨x, hlt.trans_le hD.1⟩) hlt
      obtain rfl := hd _ hno a₁.symm a₂.symm
      obtain rfl := hd' _ hnu a₃.symm a₄.symm
      rw [e₂, e₂']
      exact hover _ τ hτ τ' hτ' (e₁.trans ((congrArg H hx).trans e₁'.symm))
    · obtain ⟨hin, hin'⟩ := hE.fits.2.2.2 x (not_lt.1 hlt)
      obtain ⟨-, hcard, hcr⟩ := hE.inside
      have hxlt := x.isLt
      obtain ⟨a₁, a₂, a₃, a₄⟩ := hcr ⟨x - m, by omega⟩ x (Nat.zero_le _) (by simp; omega)
      obtain ⟨i, k, hk, t₁, -⟩ := hinner hin
      obtain ⟨j, l, hl, t₂, -⟩ := hinner hin'
      have hgo : gS i k = S.overEdge ⟨x - m, by omega⟩ := S.tail_injective (t₁.trans a₁.symm)
      have hgu : gS j l = S.underEdge ⟨x - m, by omega⟩ := S.tail_injective (t₂.trans a₃.symm)
      obtain ⟨y, k', s₁, l', t', hr₁, hr₂, ho, hu₀, hyx, eo, eu⟩ :=
        hmatch _ i k s j l s' ((hS.runs_iff).2 ⟨hk, hs⟩) ((hS.runs_iff).2 ⟨hl, hs'⟩) hgo hgu (by
          rw [hedge S _ E (E.overEdge x) a₁ a₂, hedge S _ E (E.underEdge x) a₃ a₄]
          exact hx)
      obtain ⟨hI, hu₁⟩ := hin₁ _ i k hk hin t₁
      obtain ⟨hI', hu₁'⟩ := hin₁ _ j l hl hin' t₂
      rw [hI, hI', hu₁, hu₁', ← eo, ← eu, hw i k' hr₁.1 s₁ hr₁.2, hw j l' hr₂.1 t' hr₂.2]
      show Lk (comp (g j l')) (u (g j l') t') 2 < Lk (comp (g i k')) (u (g i k') s₁) 2
      rw [ho, hu₀]
      obtain ⟨hlo, -, hhi⟩ := (h.chain i).lo_lt_hi hr₁.1
      obtain ⟨hlo', -, hhi'⟩ := (h.chain j).lo_lt_hi hr₂.1
      exact hover y s₁ ⟨hlo.trans hr₁.2.1, hr₁.2.2.trans hhi⟩ t'
        ⟨hlo'.trans hr₂.2.1, hr₂.2.2.trans hhi'⟩ hyx

end FloerLinks.MovePlacement

end
