/-
Changes of twin drawings.
-/
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.CarriesDots
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.TwinDrawing

/-!
# Changes of twin drawings

Any two twin drawings at one time differ by twin maps made of isotopies of the plane, the
comparisons of the two drawings and of the two switched ones, and twin pieces compose.

## Main results

* `FurtherProofs.LasagnaBraid.exists_twinChange`: twin comparisons.
* `FurtherProofs.LasagnaBraid.isTwinPiece_refl`: **twin drawings at one time differ by twin
  maps.**
* `FurtherProofs.LasagnaBraid.IsTwinPiece.trans`: **twin pieces compose.**
-/

noncomputable section

open Set GlFoam FoamCat FoamCat.DrawingCode Knot CategoryTheory
open FloerLinks FloerLinks.Sweep FloerLinks.LocalMaps FloerLinks.TraceMatching
open scoped Manifold

namespace FurtherProofs.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ} {L L' L'' K K' K'' : Link (𝓡 3)
  (EuclideanSpace ℝ (Fin 3)) n}

/-- Two composable chain maps of degree zero compose to one of degree zero. -/
theorem exists_compose_zero {D D' D'' : DrawnDiagram} (F : GradedChainMap N D D' 0)
    (G : GradedChainMap N D' D'' 0) :
    ∃ H : GradedChainMap N D D'' 0, FoamKom.IsHomotopic (FoamKom.compose F G) H ∧
      FoamKom.homMk (X := (⟨D⟩ : FoamKom N)) (Y := ⟨D''⟩) H =
        FoamKom.homMk (X := (⟨D⟩ : FoamKom N)) (Y := ⟨D'⟩) F ≫
          FoamKom.homMk (X := (⟨D'⟩ : FoamKom N)) (Y := ⟨D''⟩) G := by
  refine ⟨⟨(FoamKom.compose F G).toFun, (FoamKom.compose F G).comm,
    fun i j z hz => by simpa using (FoamKom.compose F G).shifts i j z hz⟩,
    FoamKom.isHomotopic_of_eq (add_zero 0) fun _ => rfl, ?_⟩
  exact FoamKom.homMk_eq_iff.2 (FoamKom.isHomotopic_of_eq (add_zero 0).symm fun _ => rfl)

/-- **Twin comparisons.**  Twin drawings reached by isotopies along which the link rests have
twin maps that are the comparisons. -/
theorem exists_twinChange {M : Fin 2 → Fin n × ℝ}
    (hK : ∀ i s, planeProj (K i s) = planeProj (L i s))
    {a b : SameLink.Drawing L} (hab : Relation.ReflTransGen (SameLink.Drawing.Step N) a b)
    {x y : Fin a.diagram.numCrossings} (ha : IsTwinDrawing a K M x y) :
    ∃ (x' y' : Fin b.diagram.numCrossings) (hb : IsTwinDrawing b K M x' y')
      (F : GradedChainMap N a.diagram b.diagram 0)
      (G : GradedChainMap N (switchAt a.diagram {x, y}) (switchAt b.diagram {x', y'}) 0),
      IsPairCarried N a.diagram b.diagram x y x' y' F G ∧
        IsComparison (periodOne a) (periodOne b) (FoamKom.homMk F) ∧
        IsComparison (periodOne (switchedDrawing a {x, y} ha.2.2))
          (periodOne (switchedDrawing b {x', y'} hb.2.2)) (FoamKom.homMk G) := by
  induction hab with
  | refl =>
    obtain ⟨F, hF, hFid⟩ := exists_isTracingMap_id (N := N) a.uncoloured
    obtain ⟨G, hG, hGid⟩ :=
      exists_isTracingMap_id (N := N) (isUncoloured_switchAt a.uncoloured {x, y})
    exact ⟨x, y, ha, F, G, .isotopy hF hG, hFid.symm ▸ .refl _, hGid.symm ▸ .refl _⟩
  | @tail b c _ hs ih =>
    obtain ⟨x', y', hb, F, G, hFG, hF, hG⟩ := ih
    obtain ⟨ψ, σ, F₂, H, hF₂, hH, hdraw, h₀, h₁⟩ := hs
    obtain ⟨hc, G₂, hG₂, hG₂'⟩ := exists_switchedStep hK hF₂ hH hdraw h₀ h₁ hb
    have hF₂' : IsComparison (periodOne b) (periodOne c) (FoamKom.homMk F₂) :=
      .step H hF₂ hH (fun t ht => draws_ofPeriodOne_iff.2 (hdraw t ht)) h₀ h₁
    obtain ⟨F₃, hF₃, eF⟩ := exists_compose_zero F F₂
    obtain ⟨G₃, hG₃, eG⟩ := exists_compose_zero G G₂
    exact ⟨σ x', σ y', hc, F₃, G₃, .comp hFG (.isotopy hF₂ hG₂) hF₃ hG₃,
      eF.symm ▸ hF.trans hF₂', eG.symm ▸ hG.trans hG₂'⟩

/-- A drawing is in general position. -/
theorem isGeneric_toPeriodOne (a : SameLink.Drawing L) : L.toPeriodOne.IsGeneric :=
  (MovieUnique.placed a.toDrawnLink).drawing.generic

/-- A comparison has power zero. -/
theorem isPowerNormal_of_isComparison (hN : 2 ≤ N) {a b : SameLink.Drawing L}
    {F : GradedChainMap N a.diagram b.diagram 0}
    (hF : IsComparison (periodOne a) (periodOne b) (FoamKom.homMk F)) : IsPowerNormal 0 F := by
  obtain ⟨F', e, p, hp, hn, hb⟩ := hasComparisonPowers hN (isGeneric_toPeriodOne a) hF
  have h := (FoamKom.homMk_eq_iff.1 e).symm
  exact ⟨p, hp, hn.of_isHomotopic b.uncoloured h, fun hd => (hb hd).of_isHomotopic h⟩

/-- A comparison is the map of every track of the constant isotopy. -/
theorem isMovieMap_refl_of_isComparison {a b : SameLink.Drawing L}
    {F : GradedChainMap N a.diagram b.diagram 0}
    (hF : IsComparison (periodOne a) (periodOne b) (FoamKom.homMk F)) (S : LinkCobordism L L)
    (hS : S.IsTrackOf (Link.Isotopy.refl L)) :
    IsMovieMap N k a.toDrawnLink b.toDrawnLink S (F.homologyMap k) :=
  Ball.isMovieMap_of_isotopicB (isMovieMap_of_isComparison (L := L) hF)
    (Ball.isotopicB_of_isIsotopic (Lasagna.GlTwo.isIsotopic_self _) hS
      (Lasagna.GlTwo.isTrackOf_cylinder L))

/-- A point of a component that is no double point, with a piece placed there. -/
theorem exists_free_place (a : SameLink.Drawing L) (i : Fin n) :
    ∃ (θ : ℝ) (e : Fin a.diagram.numEdges), a.diagram.IsPlain e ∧
      ¬ IsDouble L (L i θ) ∧ ∃ z ∈ segment ℝ (a.diagram.tail e) (a.diagram.head e),
        JoinedIn (a.chart '' freeSupport a.diagram) (a.chart z) (planeProj (L i θ)) := by
  obtain ⟨comp, u, H⟩ := exists_isTracing a.draws
  obtain ⟨e₀, -, -, -⟩ := H.cover i 0
  obtain ⟨δ, hδ, hfree, -⟩ := exists_radius_place a (Fin.elim0 : Fin 0 → _) (.inl e₀) i 0
    fun y => y.elim0
  have hnd : ¬ IsDouble L (L i (δ / 2)) :=
    hfree _ (by rw [sub_zero, abs_of_pos (half_pos hδ)]; linarith) (half_pos hδ).ne'
  obtain ⟨z, hz, hzx⟩ := (planeProj_mem_image_freeSupport a).2 hnd
  obtain ⟨e, he, y, hy, hyz⟩ := exists_isPlain_joinedIn a.apart hz
  exact ⟨_, e, he, hnd, y, hy, hzx ▸ hyz.map a.chart.continuous⟩

/-- A comparison carries the dots along the components. -/
theorem carriesDots_of_isComparison {a b : SameLink.Drawing L}
    {F : GradedChainMap N a.diagram b.diagram 0}
    (hF : IsComparison (periodOne a) (periodOne b) (FoamKom.homMk F)) :
    CarriesDots N a b F := by
  refine carriesDots_of_forall_exists fun i => ?_
  obtain ⟨θ, e, he, hnd, z, hz, hzx⟩ := exists_free_place a i
  obtain ⟨w, hw, hwx⟩ := (planeProj_mem_image_freeSupport b).2 hnd
  obtain ⟨e', he', y, hy, hyw⟩ := exists_isPlain_joinedIn b.apart hw
  have hyx : JoinedIn (b.chart '' freeSupport b.diagram) (b.chart y) (planeProj (L i θ)) :=
    hwx ▸ hyw.map b.chart.continuous
  refine ⟨θ, θ, .inl e, .inl e', ⟨e, he, .refl _, z, hz, hzx⟩, ⟨e', he', .refl _, y, hy, hyx⟩,
    isCarried_of_isComparison hF (fun j => j.elim0) fun _ => ⟨he, he', z, hz, y, hy, hzx.trans ?_⟩⟩
  show JoinedIn (a.chart '' freeSupport a.diagram) (planeProj (L i θ)) (b.chart y)
  rw [image_freeSupport_eq a.draws b.draws]
  exact hyx.symm

/-- **Twin drawings at one time differ by twin maps.** -/
theorem isTwinPiece_refl (hN : 2 ≤ N) {M : Fin 2 → Fin n × ℝ} (h : IsTwinAt L K M) :
    IsTwinPiece N k (Link.Isotopy.refl L) (Link.Isotopy.refl K) M M := by
  intro a b x y x' y' ha hb
  obtain ⟨u, v, hc, F, G, hFG, hF, hG⟩ :=
    exists_twinChange (N := N) h.shadow (SameLink.isJoined N a b).1 ha
  have hone : ∀ (z z' : Fin b.diagram.numCrossings) (w : ℝ × ℝ),
      (∀ p, Placement.IsCrossPoint b.diagram z p → b.chart p = w) →
      (∀ p, Placement.IsCrossPoint b.diagram z' p → b.chart p = w) → z = z' :=
    fun z z' w hz hz' => by
    obtain ⟨p, hp, -⟩ := Placement.exists_crossPoint z
    obtain ⟨q, hq, -⟩ := Placement.exists_crossPoint z'
    exact Placement.crossPoint_injective hp
      (b.chart.injective ((hz' q hq).trans (hz p hp).symm) ▸ hq)
  obtain rfl := hone u x' _ hc.1 hb.1
  obtain rfl := hone v y' _ hc.2.1 hb.2.1
  let a' := switchedDrawing a {x, y} ha.2.2
  let b' := switchedDrawing b {u, v} hc.2.2
  exact ⟨F, G, hFG, isPowerNormal_of_isComparison (a := a) (b := b) hN hF,
    isPowerNormal_of_isComparison (a := a') (b := b') hN hG,
    carriesDots_of_isComparison (a := a) (b := b) hF,
    carriesDots_of_isComparison (a := a') (b := b') hG,
    isMovieMap_refl_of_isComparison (a := a) (b := b) hF,
    isMovieMap_refl_of_isComparison (a := a') (b := b') hG⟩

/-- A map of degree zero, given in an equal degree. -/
theorem exists_degree_zero {D D' : DrawnDiagram} {d : ℤ} (e : d = 0) (F : GradedChainMap N D D' d)
    (P : ∀ d', GradedChainMap N D D' d' → Prop) (hP : P d F) :
    ∃ H : GradedChainMap N D D' 0, FoamKom.IsHomotopic F H ∧ P 0 H := by
  subst e
  exact ⟨F, .refl F, hP⟩

/-- Maps of power zero that carry the dots and are maps of the tracks compose. -/
theorem exists_compose_piece {a : SameLink.Drawing L} {b : SameLink.Drawing L'}
    {c : SameLink.Drawing L''} {f : Link.Isotopy L L'} {f' : Link.Isotopy L' L''}
    {F : GradedChainMap N a.diagram b.diagram 0} {F' : GradedChainMap N b.diagram c.diagram 0}
    (hp : IsPowerNormal 0 F) (hp' : IsPowerNormal 0 F') (hd : CarriesDots N a b F)
    (hd' : CarriesDots N b c F')
    (hm : ∀ S : LinkCobordism L L', S.IsTrackOf f →
      IsMovieMap N k a.toDrawnLink b.toDrawnLink S (F.homologyMap k))
    (hm' : ∀ S : LinkCobordism L' L'', S.IsTrackOf f' →
      IsMovieMap N k b.toDrawnLink c.toDrawnLink S (F'.homologyMap k)) :
    ∃ H : GradedChainMap N a.diagram c.diagram 0,
      FoamKom.IsHomotopic (FoamKom.compose F F') H ∧ IsPowerNormal 0 H ∧ CarriesDots N a c H ∧
        ∀ S : LinkCobordism L L'', S.IsTrackOf (f.trans f') →
          IsMovieMap N k a.toDrawnLink c.toDrawnLink S (H.homologyMap k) :=
  exists_degree_zero (add_zero 0) (FoamKom.compose F F') (fun _ H => IsPowerNormal 0 H ∧
      CarriesDots N a c H ∧ ∀ S : LinkCobordism L L'', S.IsTrackOf (f.trans f') →
        IsMovieMap N k a.toDrawnLink c.toDrawnLink S (H.homologyMap k))
    ⟨(compose_isMovieMap hp hp' hm hm').1, hd.compose hd', (compose_isMovieMap hp hp' hm hm').2⟩

/-- **Twin pieces compose.** -/
theorem IsTwinPiece.trans {f : Link.Isotopy L L'} {f' : Link.Isotopy L' L''}
    {g : Link.Isotopy K K'} {g' : Link.Isotopy K' K''} {M M' M'' : Fin 2 → Fin n × ℝ}
    (h' : IsTwinAt L' K' M') (hreg : ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf L')
    (h₁ : IsTwinPiece N k f g M M') (h₂ : IsTwinPiece N k f' g' M' M'') :
    IsTwinPiece N k (f.trans f') (g.trans g') M M'' := by
  obtain ⟨P, hP⟩ := hreg
  obtain ⟨D, h, hu, hA, hd⟩ := Picture.exists_drawnLink_of_isProjectionOf hP
  obtain ⟨x', y', hb⟩ := exists_isTwinDrawing h' (⟨D, h, hu, hA, hd⟩ : SameLink.Drawing L')
  intro a c x y x'' y'' ha hc
  exact (h₁ a _ x y x' y' ha hb).elim fun F hF => hF.elim fun G p =>
    (h₂ _ c x' y' x'' y'' hb hc).elim fun F' hF' => hF'.elim fun G' q =>
    (exists_compose_piece p.2.1 q.2.1 p.2.2.2.1 q.2.2.2.1 p.2.2.2.2.2.1 q.2.2.2.2.2.1).elim
      fun H u => (exists_compose_piece (a := switchedDrawing a {x, y} ha.2.2)
        (b := switchedDrawing _ {x', y'} hb.2.2) (c := switchedDrawing c {x'', y''} hc.2.2)
        p.2.2.1 q.2.2.1 p.2.2.2.2.1 q.2.2.2.2.1 p.2.2.2.2.2.2 q.2.2.2.2.2.2).elim fun H' u' =>
      ⟨H, H', .comp p.1 q.1 u.1 u'.1, u.2.1, u'.2.1, u.2.2.1, u'.2.2.1, u.2.2.2, u'.2.2.2⟩

end FurtherProofs.LasagnaBraid

end
