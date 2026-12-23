/-
One movie map for a sweep and the opposite sweep from the windows of their two contacts.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Geometry.Proofs.Life
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Shell.Proofs.PairData
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Shell
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.SweepOutside
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.SweptIsotopy

/-!
# A sweep and the opposite sweep have one movie map

A fine sweep of a pair that runs alike has the pair between its two contacts only.  So it is an
outer stretch, a window round the birth, the life of the pair, a window round the death and an
outer stretch.  The outer stretches and the common piece after the death have one map for the two
sweeps, and so has the part from the birth to the death once the maps of a birth and of a death
joined by twin maps are homotopic.

## Main result

* `KhovanovStudies.LasagnaBraid.exists_oneMap_of_windows`: **one map for the two sweeps.**
-/

noncomputable section

open Set GlFoam FoamCat FoamCat.DrawingCode Knot
open FloerLinks FloerLinks.Sweep FloerLinks.LocalMaps
open Lasagna.CableBraid FurtherProofs.LasagnaBraid
open scoped Manifold

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ}
  {L L' L'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- Isotopic isotopies have the same maps. -/
theorem isMovieMap_congr {f f' : Link.Isotopy L L'} (h : f.IsIsotopic f')
    {a : SameLink.Drawing L} {b : SameLink.Drawing L'}
    {φ : KhR N k a.diagram →ₗ[k] KhR N k b.diagram}
    (hφ : ∀ S : LinkCobordism L L', S.IsTrackOf f →
      IsMovieMap N k a.toDrawnLink b.toDrawnLink S φ)
    (S : LinkCobordism L L') (hS : S.IsTrackOf f') :
    IsMovieMap N k a.toDrawnLink b.toDrawnLink S φ :=
  Ball.isMovieMap_of_isotopicB (hφ _ (f.isTrackOf_track (Equiv.refl _) fun _ _ => rfl))
    (Ball.isotopicB_of_isIsotopic h (f.isTrackOf_track _ _) hS).symm

set_option maxHeartbeats 800000 in
-- the homology of the diagrams is compared through the instances of the coefficients
/-- The maps of two isotopies compose to a map of their composite. -/
theorem isMovieMap_trans {f : Link.Isotopy L L'} {g : Link.Isotopy L' L''}
    {a : SameLink.Drawing L} {b : SameLink.Drawing L'} {c : SameLink.Drawing L''}
    {φ : KhR N k a.diagram →ₗ[k] KhR N k b.diagram}
    {ψ : KhR N k b.diagram →ₗ[k] KhR N k c.diagram}
    (hφ : ∀ S : LinkCobordism L L', S.IsTrackOf f →
      IsMovieMap N k a.toDrawnLink b.toDrawnLink S φ)
    (hψ : ∀ S : LinkCobordism L' L'', S.IsTrackOf g →
      IsMovieMap N k b.toDrawnLink c.toDrawnLink S ψ)
    (S : LinkCobordism L L'') (hS : S.IsTrackOf (f.trans g)) :
    IsMovieMap N k a.toDrawnLink c.toDrawnLink S (ψ.comp φ) :=
  Ball.isMovieMap_of_isotopicB
    (Ball.isMovieMap_stack (X := a.toDrawnLink) (Y := b.toDrawnLink) (Z := c.toDrawnLink)
      (hφ _ (f.isTrackOf_track (Equiv.refl _) fun _ _ => rfl))
      (hψ _ (g.isTrackOf_track (Equiv.refl _) fun _ _ => rfl)))
    (Ball.isotopicB_of_isIsotopic (Lasagna.GlTwo.isIsotopic_self _) hS
      (Lasagna.GlTwo.isTrackOf_stack (f.isTrackOf_track _ _) (g.isTrackOf_track _ _)))

set_option maxHeartbeats 800000 in
-- the homology of the diagrams is compared through the instances of the coefficients
/-- The maps of three adjacent pieces of a family compose to a map of the whole. -/
theorem isMovieMap_threePieces {Q : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hQ : Link.IsLinkFamily Q) {r s t u : ℝ}
    {a : SameLink.Drawing (Q r)} {b : SameLink.Drawing (Q s)} {c : SameLink.Drawing (Q t)}
    {e : SameLink.Drawing (Q u)} {α : KhR N k a.diagram →ₗ[k] KhR N k b.diagram}
    {β : KhR N k b.diagram →ₗ[k] KhR N k c.diagram}
    {δ : KhR N k c.diagram →ₗ[k] KhR N k e.diagram}
    (hα : ∀ S : LinkCobordism (Q r) (Q s),
      S.IsTrackOf (Link.Isotopy.alongTo hQ (rfl : Q r = Q r) (rfl : Q s = Q s)) →
        IsMovieMap N k a.toDrawnLink b.toDrawnLink S α)
    (hβ : ∀ S : LinkCobordism (Q s) (Q t),
      S.IsTrackOf (Link.Isotopy.alongTo hQ (rfl : Q s = Q s) (rfl : Q t = Q t)) →
        IsMovieMap N k b.toDrawnLink c.toDrawnLink S β)
    (hδ : ∀ S : LinkCobordism (Q t) (Q u),
      S.IsTrackOf (Link.Isotopy.alongTo hQ (rfl : Q t = Q t) (rfl : Q u = Q u)) →
        IsMovieMap N k c.toDrawnLink e.toDrawnLink S δ)
    (S : LinkCobordism (Q r) (Q u))
    (hS : S.IsTrackOf (Link.Isotopy.alongTo hQ (rfl : Q r = Q r) (rfl : Q u = Q u))) :
    IsMovieMap N k a.toDrawnLink e.toDrawnLink S (δ ∘ₗ β ∘ₗ α) :=
  isMovieMap_congr (Link.Isotopy.isIsotopic_along_trans hQ r t u) (isMovieMap_trans
    (isMovieMap_congr (Link.Isotopy.isIsotopic_along_trans hQ r s t) (isMovieMap_trans hα hβ)) hδ)
    S hS

set_option maxHeartbeats 800000 in
-- the homology of the diagrams is compared through the instances of the coefficients
/-- The maps of five pieces of a family compose to a map of the whole: two round a first time,
one between and two round a second time. -/
theorem isMovieMap_fivePieces {Q : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hQ : Link.IsLinkFamily Q) {s t s' t' : ℝ} {L₁ L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {f₁ : Link.Isotopy (Q s) L₁} {f₂ : Link.Isotopy L₁ (Q t)} {f₃ : Link.Isotopy (Q s') L₂}
    {f₄ : Link.Isotopy L₂ (Q t')}
    (hf : (f₁.trans f₂).IsIsotopic
      (Link.Isotopy.alongTo hQ (rfl : Q s = Q s) (rfl : Q t = Q t)))
    (hf' : (f₃.trans f₄).IsIsotopic
      (Link.Isotopy.alongTo hQ (rfl : Q s' = Q s') (rfl : Q t' = Q t')))
    {a : SameLink.Drawing (Q s)} {b : SameLink.Drawing L₁} {e : SameLink.Drawing (Q t)}
    {a' : SameLink.Drawing (Q s')} {b' : SameLink.Drawing L₂} {c : SameLink.Drawing (Q t')}
    {α : KhR N k a.diagram →ₗ[k] KhR N k b.diagram}
    {β : KhR N k b.diagram →ₗ[k] KhR N k e.diagram}
    {δ : KhR N k e.diagram →ₗ[k] KhR N k a'.diagram}
    {ε : KhR N k a'.diagram →ₗ[k] KhR N k b'.diagram}
    {φ : KhR N k b'.diagram →ₗ[k] KhR N k c.diagram}
    (hα : ∀ S : LinkCobordism (Q s) L₁, S.IsTrackOf f₁ →
      IsMovieMap N k a.toDrawnLink b.toDrawnLink S α)
    (hβ : ∀ S : LinkCobordism L₁ (Q t), S.IsTrackOf f₂ →
      IsMovieMap N k b.toDrawnLink e.toDrawnLink S β)
    (hδ : ∀ S : LinkCobordism (Q t) (Q s'),
      S.IsTrackOf (Link.Isotopy.alongTo hQ (rfl : Q t = Q t) (rfl : Q s' = Q s')) →
        IsMovieMap N k e.toDrawnLink a'.toDrawnLink S δ)
    (hε : ∀ S : LinkCobordism (Q s') L₂, S.IsTrackOf f₃ →
      IsMovieMap N k a'.toDrawnLink b'.toDrawnLink S ε)
    (hφ : ∀ S : LinkCobordism L₂ (Q t'), S.IsTrackOf f₄ →
      IsMovieMap N k b'.toDrawnLink c.toDrawnLink S φ)
    (S : LinkCobordism (Q s) (Q t'))
    (hS : S.IsTrackOf (Link.Isotopy.alongTo hQ (rfl : Q s = Q s) (rfl : Q t' = Q t'))) :
    IsMovieMap N k a.toDrawnLink c.toDrawnLink S (φ ∘ₗ ε ∘ₗ δ ∘ₗ β ∘ₗ α) := by
  have h := isMovieMap_congr (Link.Isotopy.isIsotopic_along_trans hQ s s' t') (isMovieMap_trans
    (isMovieMap_congr (Link.Isotopy.isIsotopic_along_trans hQ s t s') (isMovieMap_trans
      (isMovieMap_congr hf (isMovieMap_trans hα hβ)) hδ))
    (isMovieMap_congr hf' (isMovieMap_trans hε hφ))) S hS
  rwa [LinearMap.comp_assoc] at h

variable {m : ℕ} {W : Winding m} {X : Exchange W n} {S : X.Sweep} {η σ γ d : ℝ}

/-- Outside the contacts there is neither a contact nor a passage. -/
theorem notMem_eventTimes_of_one_lt (h : S.IsFine η σ γ d) {u : ℝ}
    (hu : 1 < |S.profile.level u|) : u ∉ eventTimes h := fun hmem =>
  (mem_eventTimes.1 hmem).elim (fun ⟨_, _, hp⟩ => hu.not_ge hp.1) hu.ne'

/-- There are the two contacts, and outside them the level has absolute value above one. -/
theorem exists_outer_contacts (S : X.Sweep) : ∃ ub ud, 0 < ub ∧ ub < ud ∧ ud < 1 ∧
    S.profile.level ub = 1 ∧ S.profile.level ud = -1 ∧
    (∀ u ∈ Ioo ub ud, |S.profile.level u| < 1) ∧
    (∀ u ∈ Ico 0 ub, 1 < |S.profile.level u|) ∧ ∀ u ∈ Ioc ud 1, 1 < |S.profile.level u| := by
  obtain ⟨ub, ud, h0, hlt, h1, eb, ed, -, hin⟩ := S.profile.exists_contacts
  have hanti := S.profile.strictAntiOn_level
  refine ⟨ub, ud, h0, hlt, h1, eb, ed, fun u hu => (hin u).2 hu, fun u hu => ?_, fun u hu => ?_⟩
  · have h := hanti ⟨hu.1, hu.2.le.trans (hlt.trans h1).le⟩ ⟨h0.le, (hlt.trans h1).le⟩ hu.2
    exact lt_abs.2 (Or.inl (eb ▸ h))
  · have h := hanti ⟨(h0.trans hlt).le, h1.le⟩ ⟨((h0.trans hlt).trans hu.1).le, hu.2⟩ hu.1
    rw [ed] at h
    exact lt_abs.2 (Or.inr (by linarith))

/-- The links of the two sweeps at a time outside the contacts have one drawing. -/
theorem exists_drawing_of_one_lt (h : S.IsFine η σ γ d) {u : ℝ}
    (hu : 1 < |S.profile.level u|) : ∃ a : SameLink.Drawing (sweepLink h u),
      Draws a.diagram (sweepLink (S.isFine_opposite h) u) a.chart := by
  obtain ⟨P, hP⟩ := exists_isProjectionOf_sweepLink h (notMem_eventTimes_of_one_lt h hu)
  obtain ⟨D, c, hD, hA, hd⟩ := Picture.exists_drawnLink_of_isProjectionOf hP
  refine ⟨⟨D, c, hD, hA, hd⟩, draws_of_sameOrder (L := sweepLink h u)
    (fun i s => planeProj_curve_opposite S u i s) (fun i s j t hij hlt => ?_) hd⟩
  show (S.opposite.winding u).curve i s 2 < (S.opposite.winding u).curve j t 2
  rw [curve_two, curve_two]
  refine height_lt_opposite h hu hij ?_
  rwa [← curve_two, ← curve_two]

/-- A map of the opposite family is one of its isotopy read between other names of the ends. -/
theorem isMovieMap_alongTo {R : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hR : Link.IsLinkFamily R) {s t : ℝ} (e₀ : R s = L) (e₁ : R t = L')
    {a : SameLink.Drawing L} {b : SameLink.Drawing L'}
    {φ : KhR N k a.diagram →ₗ[k] KhR N k b.diagram}
    (hφ : ∀ (ha : Draws a.diagram (R s) a.chart) (hb : Draws b.diagram (R t) b.chart),
      ∀ C : LinkCobordism (R s) (R t),
        C.IsTrackOf (Link.Isotopy.alongTo hR (rfl : R s = R s) (rfl : R t = R t)) →
          IsMovieMap N k
            (⟨a.diagram, a.chart, a.uncoloured, a.apart, ha⟩ : SameLink.Drawing (R s)).toDrawnLink
            (⟨b.diagram, b.chart, b.uncoloured, b.apart, hb⟩ : SameLink.Drawing (R t)).toDrawnLink
            C φ)
    (C : LinkCobordism L L') (hC : C.IsTrackOf (Link.Isotopy.alongTo hR e₀ e₁)) :
    IsMovieMap N k a.toDrawnLink b.toDrawnLink C φ := by
  subst e₀ e₁
  exact hφ a.draws b.draws C hC

variable
    (halg : ∀ {L₀ L₁ L₂ L₃ R₀ R₁ R₂ R₃ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
      (a : SameLink.Drawing L₀) (ha : Draws a.diagram R₀ a.chart) (b : SameLink.Drawing L₁)
      (x y : Fin b.diagram.numCrossings) (hb : Draws (switchAt b.diagram {x, y}) R₁ b.chart)
      (U : Set (ℝ × ℝ)) (F : GradedChainMap N a.diagram b.diagram 0)
      (G : GradedChainMap N a.diagram (switchAt b.diagram {x, y}) 0)
      (a' : SameLink.Drawing L₂) (x' y' : Fin a'.diagram.numCrossings)
      (ha' : Draws (switchAt a'.diagram {x', y'}) R₂ a'.chart) (b' : SameLink.Drawing L₃)
      (hb' : Draws b'.diagram R₃ b'.chart) (U' : Set (ℝ × ℝ))
      (F' : GradedChainMap N a'.diagram b'.diagram 0)
      (G' : GradedChainMap N (switchAt a'.diagram {x', y'}) b'.diagram 0)
      (hi lo : Fin n) (forth : Bool)
      (H : GradedChainMap N b.diagram a'.diagram 0)
      (H' : GradedChainMap N (switchAt b.diagram {x, y}) (switchAt a'.diagram {x', y'}) 0),
      IsBirthData N a ha b x y hb U F G hi lo forth →
      IsDeathData N a' x' y' ha' b' hb' U' F' G' hi lo (!forth) → hi ≠ lo →
      IsPairCarried N b.diagram a'.diagram x y x' y' H H' →
      IsPowerNormal 0 H → IsPowerNormal 0 H' → CarriesDots N b a' H →
      CarriesDots N (switchedDrawing b {x, y} hb) (switchedDrawing a' {x', y'} ha') H' →
      FoamKom.IsHomotopic (FoamKom.compose (FoamKom.compose F H) F')
        (FoamKom.compose (FoamKom.compose G H') G'))

set_option maxHeartbeats 1600000 in
-- the homology of the diagrams is compared through the instances of the coefficients
include halg in
/-- **From before the birth to after the death** two families with windows round both and a twin
piece between have one map. -/
theorem exists_oneMap_between {Q R : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hQ : Link.IsLinkFamily Q) (hR : Link.IsLinkFamily R) {s t s' t' : ℝ}
    {M M' : Fin 2 → Fin n × ℝ} {hi lo : Fin n} {forth : Bool} (hne : hi ≠ lo)
    (hbirth : IsBirthWindow N k (Link.Isotopy.alongTo hQ (rfl : Q s = Q s) (rfl : Q t = Q t))
      (Link.Isotopy.alongTo hR (rfl : R s = R s) (rfl : R t = R t)) M hi lo forth)
    (hlife : IsTwinPiece N k (Link.Isotopy.alongTo hQ (rfl : Q t = Q t) (rfl : Q s' = Q s'))
      (Link.Isotopy.alongTo hR (rfl : R t = R t) (rfl : R s' = R s')) M M')
    (hdeath : IsDeathWindow N k
      (Link.Isotopy.alongTo hQ (rfl : Q s' = Q s') (rfl : Q t' = Q t'))
      (Link.Isotopy.alongTo hR (rfl : R s' = R s') (rfl : R t' = R t')) M' hi lo (!forth))
    (htwin : IsTwinAt (Q t) (R t) M)
    (hreg : ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf (Q t))
    (c : SameLink.Drawing (Q t')) (hc : Draws c.diagram (R t') c.chart) :
    ∃ (a : SameLink.Drawing (Q s)) (ha : Draws a.diagram (R s) a.chart)
      (ψ : KhR N k a.diagram →ₗ[k] KhR N k c.diagram),
      (∀ C : LinkCobordism (Q s) (Q t'),
        C.IsTrackOf (Link.Isotopy.alongTo hQ (rfl : Q s = Q s) (rfl : Q t' = Q t')) →
          IsMovieMap N k a.toDrawnLink c.toDrawnLink C ψ) ∧
      ∀ C : LinkCobordism (R s) (R t'),
        C.IsTrackOf (Link.Isotopy.alongTo hR (rfl : R s = R s) (rfl : R t' = R t')) →
          IsMovieMap N k
            (⟨a.diagram, a.chart, a.uncoloured, a.apart, ha⟩ : SameLink.Drawing (R s)).toDrawnLink
            (⟨c.diagram, c.chart, c.uncoloured, c.apart, hc⟩ : SameLink.Drawing (R t')).toDrawnLink
            C ψ := by
  obtain ⟨L₁, R₁, M₁, f₁, g₁, f₂, g₂, ⟨a, ha, b, x, y, hb, U, F, G, hbd, hF, hG⟩, hpiece,
    hf, hg⟩ := hbirth
  obtain ⟨L₂, R₂, f₃, g₃, f₄, g₄, ⟨a', x', y', ha', b', hb', U', F', G', hdd, hF', hG'⟩, hcommon,
    hf', hg'⟩ := hdeath
  obtain ⟨φ, hφ, hφ'⟩ := hcommon b' c hb' hc
  -- the twin maps from the birth to the death
  obtain ⟨P, hP⟩ := hreg
  obtain ⟨D, j, hD, hA, hd⟩ := Picture.exists_drawnLink_of_isProjectionOf hP
  obtain ⟨u, v, huv⟩ := exists_isTwinDrawing htwin (⟨D, j, hD, hA, hd⟩ : SameLink.Drawing (Q t))
  obtain ⟨H₁, H₁', hc₁, hp₁, hp₁', hd₁, hd₁', hm₁, hm₁'⟩ := hpiece b _ x y u v hb huv
  obtain ⟨H₂, H₂', hc₂, hp₂, hp₂', hd₂, hd₂', hm₂, hm₂'⟩ := hlife _ a' u v x' y' huv ha'
  obtain ⟨H, hH, hp, hdots, -⟩ := exists_compose_piece hp₁ hp₂ hd₁ hd₂ hm₁ hm₂
  obtain ⟨H', hH', hp', hdots', -⟩ := exists_compose_piece
    (a := switchedDrawing b {x, y} hb.2.2) (b := switchedDrawing _ {u, v} huv.2.2)
    (c := switchedDrawing a' {x', y'} ha'.2.2) hp₁' hp₂' hd₁' hd₂' hm₁' hm₂'
  have hone := FoamKom.homologyMap_eq_of_isHomotopic (k := k)
    (halg a ha b x y hb.2.2 U F G a' x' y' ha'.2.2 b' hb' U' F' G' hi lo forth H H' hbd hdd hne
      (.comp hc₁ hc₂ hH hH') hp hp' hdots hdots')
  simp only [FoamKom.homologyMap_compose, ← FoamKom.homologyMap_eq_of_isHomotopic hH,
    ← FoamKom.homologyMap_eq_of_isHomotopic hH', LinearMap.comp_assoc] at hone
  exact ⟨a, ha, _, isMovieMap_fivePieces hQ hf hf' hF hm₁ hm₂ hF' hφ,
    fun C hC => by
      rw [congrArg φ.comp hone]
      exact isMovieMap_fivePieces hR hg hg' hG hm₁' hm₂' hG' hφ' C hC⟩

variable (N k) in
set_option maxHeartbeats 1600000 in
-- the homology of the diagrams is compared through the instances of the coefficients
include halg in
/-- **One map for a sweep and the opposite sweep**, given the windows round the contacts and the
homotopy of the maps of a birth and of a death joined by twin maps. -/
theorem exists_oneMap_of_windows (hN : 2 ≤ N) (h : S.IsFine η σ γ d)
    (hdir : X.dir X.fst = X.dir X.snd)
    (hwin : ∃ (hi lo : Fin n) (forth : Bool), hi ≠ lo ∧ ∀ u : ℝ,
      (S.profile.level u = 1 → ∃ δ > 0, ∀ s t, u - δ < s → s < u → u < t → t < u + δ →
        IsBirthWindow N k
          (Link.Isotopy.alongTo (isLinkFamily_sweepLink h)
            (rfl : sweepLink h s = sweepLink h s) (rfl : sweepLink h t = sweepLink h t))
          (Link.Isotopy.alongTo (isLinkFamily_sweepLink (S.isFine_opposite h))
            (rfl : sweepLink (S.isFine_opposite h) s = sweepLink (S.isFine_opposite h) s)
            (rfl : sweepLink (S.isFine_opposite h) t = sweepLink (S.isFine_opposite h) t))
          (fun e => (X.fst, pairEnd S e t)) hi lo forth) ∧
      (S.profile.level u = -1 → ∃ δ > 0, ∀ s t, u - δ < s → s < u → u < t → t < u + δ →
        IsDeathWindow N k
          (Link.Isotopy.alongTo (isLinkFamily_sweepLink h)
            (rfl : sweepLink h s = sweepLink h s) (rfl : sweepLink h t = sweepLink h t))
          (Link.Isotopy.alongTo (isLinkFamily_sweepLink (S.isFine_opposite h))
            (rfl : sweepLink (S.isFine_opposite h) s = sweepLink (S.isFine_opposite h) s)
            (rfl : sweepLink (S.isFine_opposite h) t = sweepLink (S.isFine_opposite h) t))
          (fun e => (X.fst, pairEnd S e s)) hi lo (!forth))) :
    ∃ (L₀ L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (f g : Link.Isotopy L₀ L₁)
      (a : SameLink.Drawing L₀) (b : SameLink.Drawing L₁)
      (φ : KhR N k a.diagram →ₗ[k] KhR N k b.diagram),
      IsSweptBy S f ∧ IsSweptBy S.opposite g ∧
      ∀ C : LinkCobordism L₀ L₁, C.IsTrackOf f ∨ C.IsTrackOf g →
        IsMovieMap N k a.toDrawnLink b.toDrawnLink C φ := by
  have h' := S.isFine_opposite h
  obtain ⟨ub, ud, hub, hbd, hud, eb, ed, hin, hlo, hhi⟩ := exists_outer_contacts S
  obtain ⟨hi, lo, forth, hne, hw⟩ := hwin
  obtain ⟨δ, hδ, hbirth⟩ := (hw ub).1 eb
  obtain ⟨δ', hδ', hdeath⟩ := (hw ud).2 ed
  -- the times round the contacts
  obtain ⟨s, hs, hsu⟩ := exists_between (max_lt hub (sub_lt_self ub hδ))
  obtain ⟨t, ht, hte⟩ := ((Ioo_infinite (lt_min hbd (lt_add_of_pos_right ub hδ))).sdiff
    (eventTimes h).finite_toSet).nonempty
  obtain ⟨htd, htb⟩ := lt_min_iff.1 ht.2
  obtain ⟨s', hs', hse⟩ := ((Ioo_infinite (max_lt htd (sub_lt_self ud hδ'))).sdiff
    (eventTimes h).finite_toSet).nonempty
  obtain ⟨hts', hs'd⟩ := max_lt_iff.1 hs'.1
  obtain ⟨t', htu, ht'⟩ := exists_between (lt_min hud (lt_add_of_pos_right ud hδ'))
  obtain ⟨hs0, hsb⟩ := max_lt_iff.1 hs
  obtain ⟨ht'1, ht'd⟩ := lt_min_iff.1 ht'
  have hlev : ∀ u ∈ Icc t s', |S.profile.level u| < 1 := fun u hu =>
    hin u ⟨ht.1.trans_le hu.1, hu.2.trans_lt hs'.2⟩
  have hlev₀ : ∀ u ∈ Icc 0 s, 1 < |S.profile.level u| := fun u hu =>
    hlo u ⟨hu.1, hu.2.trans_lt hsu⟩
  have hlev₁ : ∀ u ∈ Icc t' 1, 1 < |S.profile.level u| := fun u hu =>
    hhi u ⟨htu.trans_le hu.1, hu.2⟩
  have hpass : ∀ u ∉ (↑(eventTimes h) : Set ℝ), ∀ j υ, ¬ S.IsPassage η u j υ :=
    fun u hu j υ hp => hu (Finset.mem_coe.2 (mem_eventTimes.2 (Or.inl ⟨j, υ, hp⟩)))
  obtain ⟨a₀, ha₀⟩ := exists_drawing_of_one_lt h (hlev₀ 0 ⟨le_rfl, hs0.le⟩)
  obtain ⟨c, hc⟩ := exists_drawing_of_one_lt h (hlev₁ t' ⟨le_rfl, ht'1.le⟩)
  obtain ⟨c₁, hc₁⟩ := exists_drawing_of_one_lt h (hlev₁ 1 ⟨ht'1.le, le_rfl⟩)
  obtain ⟨a, ha, ψ, hψ, hψ'⟩ := exists_oneMap_between halg (isLinkFamily_sweepLink h)
    (isLinkFamily_sweepLink h') hne (hbirth s t hsb hsu ht.1 htb)
    (isTwinPiece_life (k := k) hN h h' hdir hts'.le hlev (hpass t hte) (hpass s' hse))
    (hdeath s' t' hs'd hs'.2 htu ht'd)
    (isTwinAt_winding h h' (hlev t ⟨le_rfl, hts'.le⟩) (hpass t hte))
    (exists_isProjectionOf_sweepLink h (mt Finset.mem_coe.2 hte)) c hc
  obtain ⟨Φ₀, -, -, -, hΦ₀, hΦ₀'⟩ := exists_sweepOutsideStep (k := k) hN h h' hs0.le
    (fun u hu => notMem_eventTimes_of_one_lt h (hlev₀ u hu)) hlev₀ a₀ a ha₀ ha
  obtain ⟨Φ₁, -, -, -, hΦ₁, hΦ₁'⟩ := exists_sweepOutsideStep (k := k) hN h h' ht'1.le
    (fun u hu => notMem_eventTimes_of_one_lt h (hlev₁ u hu)) hlev₁ c c₁ hc hc₁
  obtain ⟨f, g, hfS, hgS, hfi, hgi⟩ := exists_sweptIsotopies h
  exact ⟨_, _, f, g, a₀, c₁, _, hfS, hgS, fun C hC => hC.elim
    (isMovieMap_congr hfi (isMovieMap_threePieces (isLinkFamily_sweepLink h) hΦ₀ hψ hΦ₁) C)
    (isMovieMap_congr hgi (isMovieMap_alongTo (isLinkFamily_sweepLink h')
      (sweepLink_opposite_ends h).1 (sweepLink_opposite_ends h).2
      fun _ _ => isMovieMap_threePieces (isLinkFamily_sweepLink h') hΦ₀' hψ' hΦ₁') C)⟩

end KhovanovStudies.LasagnaBraid

end
