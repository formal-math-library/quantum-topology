/-
Regular runs of twin families of links.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Regular
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.TwinChange

/-!
# Regular runs of twin families

While the shadow stays regular one diagram draws the first links along homeomorphisms of the plane,
and the same diagram switched at the pair draws the twins along the same homeomorphisms, as the
marked double points keep their crossings.  The maps of both runs are the identity of the isotopy
that does not move.

## Main results

* `FurtherProofs.LasagnaBraid.exists_twinMotion`: one motion draws both links at all times.
* `FurtherProofs.LasagnaBraid.exists_twinStep`: a twin drawing goes along a regular isotopy.
* `FurtherProofs.LasagnaBraid.isTwinPiece_of_regular`: **regular runs are twin pieces.**
-/

noncomputable section

open Set GlFoam FoamCat FoamCat.DrawingCode Knot CategoryTheory
open FloerLinks FloerLinks.Sweep FloerLinks.LocalMaps FloerLinks.TraceMatching
open scoped Manifold ContDiff

namespace FurtherProofs.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ}
  {L L' K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- A motion that does not change a diagram carries the dots: a free point of a component goes
where the motion takes it. -/
theorem carriesDots_of_motion {D : DrawnDiagram} {h g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {hu : D.IsUncoloured}
    {hA : CrossingsApart D} {hd : Draws D L h} {hd' : Draws D L' (h.trans g)} {ψ : Fin n → ℝ → ℝ}
    (hψ : ∀ i s, g (planeProj (L i s)) = planeProj (L' i (ψ i s))) {F : GradedChainMap N D D 0}
    (hF : IsTracingMap PlaneIsotopy.refl (Equiv.refl _) F) :
    CarriesDots N (⟨D, h, hu, hA, hd⟩ : SameLink.Drawing L)
      (⟨D, h.trans g, hu, hA, hd'⟩ : SameLink.Drawing L') F := by
  refine carriesDots_of_forall_exists fun i => ?_
  obtain ⟨θ, e, he, -, z, hz, hzx⟩ :=
    exists_free_place (⟨D, h, hu, hA, hd⟩ : SameLink.Drawing L) i
  refine ⟨θ, ψ i θ, .inl e, .inl e, ⟨e, he, .refl _, z, hz, hzx⟩, ⟨e, he, .refl _, z, hz, ?_⟩,
    isCarried_of_isTracingMap hF (fun j => j.elim0)
      fun _ => ⟨isThinPiece_of_isPlain hu he, isThinPiece_of_isPlain hu he, (image_id' _).subset⟩⟩
  show JoinedIn (h.trans g '' freeSupport D) (g (h z)) (planeProj (L' i (ψ i θ)))
  rw [← hψ, show ⇑(h.trans g) = g ∘ h from rfl, image_comp]
  exact hzx.map g.continuous

/-- A map of the isotopy that does not move is the map of a movie along a motion of one diagram. -/
theorem isMovieMap_of_motion (f : Link.Isotopy L L') {D : DrawnDiagram}
    {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {G : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {hu : D.IsUncoloured}
    {hA : CrossingsApart D} {hd : Draws D L h} {hd' : Draws D L' (h.trans (G 1))}
    (hG : Continuous fun p : ℝ × (ℝ × ℝ) => G p.1 p.2) (hG0 : ∀ x, G 0 x = x)
    (hdraw : ∀ t ∈ Icc (0 : ℝ) 1, Draws D (f.toFun t) (h.trans (G t)))
    {F : GradedChainMap N D D 0} (hF : IsTracingMap PlaneIsotopy.refl (Equiv.refl _) F)
    (S : LinkCobordism L L') (hS : S.IsTrackOf f) :
    IsMovieMap N k (⟨D, h, hu, hA, hd⟩ : SameLink.Drawing L).toDrawnLink
      (⟨D, h.trans (G 1), hu, hA, hd'⟩ : SameLink.Drawing L').toDrawnLink S
      (F.homologyMap k) := by
  let a₀ : SameLink.Drawing L := ⟨D, h, hu, hA, hd⟩
  let b₀ : SameLink.Drawing L' := ⟨D, h.trans (G 1), hu, hA, hd'⟩
  have hT : (f.track (Equiv.refl _) fun _ _ => rfl).IsTrackOf f := f.isTrackOf_track _ _
  refine Ball.isMovieMap_of_isotopicB (IsMovieMap.event (X := a₀.toDrawnLink)
    (Y := b₀.toDrawnLink) (S := f.track (Equiv.refl _) fun _ _ => rfl)
    (Or.inl ⟨PlaneIsotopy.refl, Equiv.refl _, F, f.toFun, fun t => h.trans (G t),
      hF.isIsotopyMap, rfl, ⟨fun i => f.contDiff_apply i, fun t _ x => Iff.rfl⟩,
      hG.comp (continuous_fst.prodMk (h.continuous.comp continuous_snd)),
      hdraw, fun x _ => hG0 (h x), fun x _ => rfl⟩)
    (LinkCobordism.SameFrames.refl _).isotopicB) ?_
  exact Ball.isotopicB_of_isIsotopic (Lasagna.GlTwo.isIsotopic_self f) hS hT

/-- One motion of the plane takes a diagram along twin isotopies with regular shadow on which the
pair moves continuously, and the marked crossings keep over their double points. -/
theorem exists_twinMotion {f : Link.Isotopy L L'} {g : Link.Isotopy K K'}
    (hf₀ : f.toFun 0 = L) (hf₁ : f.toFun 1 = L') (hg₀ : g.toFun 0 = K) (hg₁ : g.toFun 1 = K')
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf (f.toFun t))
    {A : Fin 2 → Fin n} {μ : Fin 2 → ℝ → ℝ} (hμ : ∀ e, ContinuousOn (μ e) (Icc 0 1))
    (htwin : ∀ t ∈ Icc (0 : ℝ) 1, IsTwinAt (f.toFun t) (g.toFun t) fun e => (A e, μ e t))
    (a : SameLink.Drawing L) {x y : Fin a.diagram.numCrossings}
    (ha : IsTwinDrawing a K (fun e => (A e, μ e 0)) x y) :
    ∃ (G : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (ψ : Fin n → ℝ → ℝ),
      Continuous (fun p : ℝ × (ℝ × ℝ) => G p.1 p.2) ∧ (∀ p, G 0 p = p) ∧
      (∀ i s, G 1 (planeProj (L i s)) = planeProj (L' i (ψ i s))) ∧
      (∀ i s, G 1 (planeProj (K i s)) = planeProj (K' i (ψ i s))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Draws a.diagram (f.toFun t) (a.chart.trans (G t)) ∧
        Draws (switchAt a.diagram {x, y}) (g.toFun t) (a.chart.trans (G t))) ∧
      (∀ p, Placement.IsCrossPoint a.diagram x p →
        a.chart.trans (G 1) p = planeProj (L' (A 0) (μ 0 1))) ∧
      ∀ p, Placement.IsCrossPoint a.diagram y p →
        a.chart.trans (G 1) p = planeProj (L' (A 1) (μ 1 1)) := by
  obtain ⟨D, h, hu, hap, hd⟩ := a
  have hsm : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => f.toFun p.1 i p.2 := fun i => f.contDiff_apply i
  obtain ⟨G, φ, hG, hG0, hφ, hφc, hφ0, hGF⟩ := PlanarStep.exists_planeMotion hsm hreg
  have hd₀ : Draws D (f.toFun 0) h := hf₀.symm ▸ hd
  have hdraws : ∀ t ∈ Icc (0 : ℝ) 1, Draws D (f.toFun t) (h.trans (G t)) := fun t ht =>
    PlanarStep.draws_motion hd₀ (fun i => (hsm i).continuous) hreg hG hG0 hφ hφc hφ0 hGF ht
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  choose q hq using fun c : Fin D.numCrossings => Placement.exists_crossPoint (D := D) c
  -- a mark moving along the link moves continuously over the plane
  have hproj : ∀ e, ContinuousOn (fun t => planeProj (f.toFun t (A e) (μ e t))) (Icc 0 1) :=
    fun e => (show Continuous planeProj by unfold planeProj; fun_prop).comp_continuousOn
      ((hsm (A e)).continuous.comp_continuousOn (continuousOn_id.prodMk (hμ e)))
  -- the marks keep their crossings
  have hkeep : ∀ (e : Fin 2) (z : Fin D.numCrossings),
      h (q z) = planeProj (L (A e) (μ e 0)) → ∀ t ∈ Icc (0 : ℝ) 1, ∀ p,
        Placement.IsCrossPoint D z p → h.trans (G t) p = planeProj (f.toFun t (A e) (μ e t)) := by
    intro e z hz t ht p hp
    rw [Placement.crossPoint_unique hp (hq z).1]
    exact (eq_of_forall_exists_eq isPreconnected_Icc (hproj e)
      (c := fun c t => G t (h (q c)))
      (fun c => (hG.comp (continuous_id.prodMk continuous_const)).continuousOn)
      (fun t _ c c' he => Placement.crossPoint_injective (hq c).1
        (((G t).injective.comp h.injective) he ▸ (hq c').1))
      (fun t ht => by
        obtain ⟨hx, w, hw, hne, hxw⟩ := (htwin t ht).double e
        obtain ⟨c, hc⟩ := Placement.exists_crossPoint_of_double (hdraws t ht) hx hw hne.symm
          hxw.symm
        exact ⟨c, by rw [← Placement.crossPoint_unique hc (hq c).1]; exact
          ((h.trans (G t)).apply_symm_apply _).symm⟩)
      h01 (by rw [hG0, hf₀]; exact hz.symm) ht).symm
  have hx := hkeep 0 x (ha.1 _ (hq x).1)
  have hy := hkeep 1 y (ha.2.1 _ (hq y).1)
  have hsf : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i s,
      planeProj (g.toFun t i s) = planeProj (f.toFun t i s) := fun t ht => (htwin t ht).shadow
  refine ⟨G, φ 1, hG, hG0, fun i s => ?_, fun i s => ?_, fun t ht => ⟨hdraws t ht, ?_⟩,
    fun p hp => (hx 1 h11 p hp).trans (by rw [hf₁]),
    fun p hp => (hy 1 h11 p hp).trans (by rw [hf₁])⟩
  · have := hGF 1 h11 i s
    rwa [hf₀, hf₁] at this
  · have := hGF 1 h11 i s
    rwa [← hsf 0 h01, ← hsf 1 h11, hg₀, hg₁] at this
  · exact (isTwinDrawing_of_marks (htwin t ht)
      (⟨D, h.trans (G t), hu, hap, hdraws t ht⟩ : SameLink.Drawing (f.toFun t)) (hx t ht)
      (hy t ht)).2.2

/-- **A twin drawing goes along** twin isotopies with regular shadow on which the pair moves
continuously. -/
theorem exists_twinStep (hN : 2 ≤ N) {f : Link.Isotopy L L'} {g : Link.Isotopy K K'}
    (hf₀ : f.toFun 0 = L) (hf₁ : f.toFun 1 = L') (hg₀ : g.toFun 0 = K) (hg₁ : g.toFun 1 = K')
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf (f.toFun t))
    {A : Fin 2 → Fin n} {μ : Fin 2 → ℝ → ℝ} (hμ : ∀ e, ContinuousOn (μ e) (Icc 0 1))
    (htwin : ∀ t ∈ Icc (0 : ℝ) 1, IsTwinAt (f.toFun t) (g.toFun t) fun e => (A e, μ e t))
    {a : SameLink.Drawing L} {x y : Fin a.diagram.numCrossings}
    (ha : IsTwinDrawing a K (fun e => (A e, μ e 0)) x y) :
    ∃ (b : SameLink.Drawing L') (x' y' : Fin b.diagram.numCrossings)
      (hb : IsTwinDrawing b K' (fun e => (A e, μ e 1)) x' y')
      (F : GradedChainMap N a.diagram b.diagram 0)
      (G : GradedChainMap N (switchAt a.diagram {x, y}) (switchAt b.diagram {x', y'}) 0),
      IsPairCarried N a.diagram b.diagram x y x' y' F G ∧
      IsPowerNormal 0 F ∧ IsPowerNormal 0 G ∧ CarriesDots N a b F ∧
      CarriesDots N (switchedDrawing a {x, y} ha.2.2) (switchedDrawing b {x', y'} hb.2.2) G ∧
      (∀ S : LinkCobordism L L', S.IsTrackOf f →
        IsMovieMap N k a.toDrawnLink b.toDrawnLink S (F.homologyMap k)) ∧
      ∀ S : LinkCobordism K K', S.IsTrackOf g →
        IsMovieMap N k (switchedDrawing a {x, y} ha.2.2).toDrawnLink
          (switchedDrawing b {x', y'} hb.2.2).toDrawnLink S (G.homologyMap k) :=
  (exists_twinMotion hf₀ hf₁ hg₀ hg₁ hreg hμ htwin a ha).elim fun G hG => hG.elim fun ψ p =>
  (exists_isotopyMap_refl (N := N) a.uncoloured).elim fun F hF =>
  (exists_isotopyMap_refl (N := N) (isUncoloured_switchAt a.uncoloured {x, y})).elim fun F' hF' =>
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  ⟨⟨a.diagram, a.chart.trans (G 1), a.uncoloured, a.apart, hf₁ ▸ (p.2.2.2.2.1 1 h11).1⟩, x, y,
    ⟨p.2.2.2.2.2.1, p.2.2.2.2.2.2,
      hg₁.subst (motive := fun K => Draws (switchAt a.diagram {x, y}) K (a.chart.trans (G 1)))
        (p.2.2.2.2.1 1 h11).2⟩, F, F',
    .isotopy hF.1 hF'.1, isPowerNormal_of_isTracingMap hN hF.1,
    isPowerNormal_of_isTracingMap hN hF'.1,
    carriesDots_of_motion (g := G 1) (ψ := ψ) p.2.2.1 hF.1,
    carriesDots_of_motion (D := switchAt a.diagram {x, y}) (g := G 1) (ψ := ψ) p.2.2.2.1 hF'.1,
    isMovieMap_of_motion f p.1 p.2.1 (fun t ht => (p.2.2.2.2.1 t ht).1) hF.1,
    isMovieMap_of_motion g p.1 p.2.1 (fun t ht => (p.2.2.2.2.1 t ht).2) hF'.1⟩

/-- Maps of movies of isotopic isotopies are the same. -/
theorem isMovieMap_of_isIsotopic {f f' : Link.Isotopy L L'} (h : f.IsIsotopic f')
    {a : SameLink.Drawing L} {b : SameLink.Drawing L'} {F : GradedChainMap N a.diagram b.diagram 0}
    (hF : ∀ S : LinkCobordism L L', S.IsTrackOf f →
      IsMovieMap N k a.toDrawnLink b.toDrawnLink S (F.homologyMap k))
    (S : LinkCobordism L L') (hS : S.IsTrackOf f') :
    IsMovieMap N k a.toDrawnLink b.toDrawnLink S (F.homologyMap k) :=
  Ball.isMovieMap_of_isotopicB (hF _ (f.isTrackOf_track (Equiv.refl _) fun _ _ => rfl))
    (Ball.isotopicB_of_isIsotopic h (f.isTrackOf_track _ _) hS).symm

/-- A piece of a family followed by the constant isotopy is isotopic to it. -/
theorem isIsotopic_alongTo_refl {Q : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hQ : Link.IsLinkFamily Q) (s t : ℝ) :
    ((Link.Isotopy.alongTo hQ (rfl : Q s = Q s) (rfl : Q t = Q t)).trans
      (Link.Isotopy.refl (Q t))).IsIsotopic
        (Link.Isotopy.alongTo hQ (rfl : Q s = Q s) (rfl : Q t = Q t)) :=
  Link.Isotopy.along_self hQ t ▸ Link.Isotopy.isIsotopic_along_trans hQ s t t

/-- **Regular runs are twin pieces.** -/
theorem isTwinPiece_of_regular (hN : 2 ≤ N) {Q R : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hQ : Link.IsLinkFamily Q) (hR : Link.IsLinkFamily R) {s t : ℝ} (hst : s ≤ t)
    (hreg : ∀ u ∈ Icc s t, ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf (Q u))
    {A : Fin 2 → Fin n} {μ : Fin 2 → ℝ → ℝ} (hμ : ∀ e, ContinuousOn (μ e) (Icc s t))
    (htwin : ∀ u ∈ Icc s t, IsTwinAt (Q u) (R u) fun e => (A e, μ e u)) :
    IsTwinPiece N k (Link.Isotopy.alongTo hQ (rfl : Q s = Q s) (rfl : Q t = Q t))
      (Link.Isotopy.alongTo hR (rfl : R s = R s) (rfl : R t = R t))
      (fun e => (A e, μ e s)) fun e => (A e, μ e t) := by
  let w : ℝ → ℝ := fun v => s + Link.Isotopy.profile v • (t - s)
  have hw : ∀ v, w v ∈ Icc s t := fun v => by
    obtain ⟨h₀, h₁⟩ := Link.Isotopy.profile_mem_Icc v
    simp only [w, smul_eq_mul, mem_Icc]
    constructor <;> nlinarith
  have hwc : ContinuousOn w (Icc 0 1) := (continuous_const.add
    (Link.Isotopy.contDiff_profile.continuous.smul continuous_const)).continuousOn
  have hw0 : w 0 = s := by simp [w, Link.Isotopy.profile_of_le]
  have hw1 : w 1 = t := by simp [w, Link.Isotopy.profile_of_ge (t := 1) (by norm_num)]
  intro a c x y x'' y'' ha hc
  refine (exists_twinStep (k := k) hN (f := Link.Isotopy.alongTo hQ rfl rfl)
    (g := Link.Isotopy.alongTo hR rfl rfl) (congrArg Q hw0) (congrArg Q hw1) (congrArg R hw0)
    (congrArg R hw1) (fun v _ => hreg _ (hw v)) (μ := fun e v => μ e (w v))
    (fun e => (hμ e).comp hwc fun v _ => hw v) (fun v _ => htwin _ (hw v)) (a := a) (x := x)
    (y := y) (by rw [hw0]; exact ha)).elim fun b hb => hb.elim fun x' hb => hb.elim fun y' hb =>
      hb.elim fun hb' hb => hb.elim fun F hF => hF.elim fun G p => ?_
  have hbt : IsTwinDrawing b (R t) (fun e => (A e, μ e t)) x' y' := by
    have := hb'
    rwa [hw1] at this
  exact (isTwinPiece_refl (k := k) hN (htwin t ⟨hst, le_rfl⟩) b c x' y' x'' y'' hbt hc).elim
    fun F' hF' => hF'.elim fun G' q =>
    (exists_compose_piece p.2.1 q.2.1 p.2.2.2.1 q.2.2.2.1 p.2.2.2.2.2.1 q.2.2.2.2.2.1).elim
      fun H u => (exists_compose_piece (a := switchedDrawing a {x, y} ha.2.2)
        (b := switchedDrawing b {x', y'} hbt.2.2) (c := switchedDrawing c {x'', y''} hc.2.2)
        p.2.2.1 q.2.2.1 p.2.2.2.2.1 q.2.2.2.2.1 p.2.2.2.2.2.2 q.2.2.2.2.2.2).elim fun H' u' =>
      ⟨H, H', .comp p.1 q.1 u.1 u'.1, u.2.1, u'.2.1, u.2.2.1, u'.2.2.1,
        isMovieMap_of_isIsotopic (isIsotopic_alongTo_refl hQ s t) u.2.2.2,
        isMovieMap_of_isIsotopic (isIsotopic_alongTo_refl hR s t) u'.2.2.2⟩

end FurtherProofs.LasagnaBraid

end
