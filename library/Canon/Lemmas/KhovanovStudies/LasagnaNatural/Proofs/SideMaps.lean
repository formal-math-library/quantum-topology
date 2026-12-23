/-
Every cobordism acts on the right factor of split products.
-/
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.FloerLinks.EventValues.Proofs.Traced
import Canon.Lemmas.FurtherProofs.SplitProduct.Drawings.Proofs.TracedBeside
import Canon.Lemmas.FurtherProofs.SplitProduct.Proofs.Movies.Induction
import Canon.Lemmas.FurtherProofs.SplitProduct.SideExists

/-!
# Cobordisms on the right factor

The two inputs of the induction along movies hold: a chain map of the right diagram extends to a
join as the identity tensored with it, and a family of links of regular projection that traces a
cobordism can be turned round, component by component, until it starts with the link that is
drawn.

## Main results

* `KhovanovStudies.LasagnaNatural.draws_of_isSliceAt`: one diagram is drawn on the slices at one
  time.
* `KhovanovStudies.LasagnaNatural.hasTracedBeside`: traced cobordisms act on the right factor.
* `KhovanovStudies.LasagnaNatural.hasSideMaps`: so do chain maps.
* `KhovanovStudies.LasagnaNatural.commutes`: **every cobordism acts on the right factor.**
-/

open Set GlFoam FoamCat Knot FloerLinks FurtherProofs.SplitProduct
open scoped Manifold ContDiff

noncomputable section

namespace KhovanovStudies.LasagnaNatural

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- A diagram drawn on one slice of a cobordism is drawn on every slice at the same time whose
projection is regular. -/
theorem draws_of_isSliceAt {K₀ K₁ : Canon.Link} {T : Canon.LinkCobordism K₀ K₁} {t₀ : ℝ}
    {n m : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : T.IsSliceAt t₀ L.toPeriodOne) (hL' : T.IsSliceAt t₀ L'.toPeriodOne)
    {D : DrawnDiagram} {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hD : Draws D L h)
    (hP : ∃ P : Diagram.PlaneDiagram m, P.IsProjectionOf L') : Draws D L' h := by
  obtain ⟨hψ, -, comp, u, hu, hjoin, hall, hover⟩ := hD
  have himg : L.carrier = L'.carrier := by
    rw [← Link.image_toPeriodOne L, ← Link.image_toPeriodOne L']
    exact hL.1.symm.trans hL'.1
  -- at a common point the two slices run the same way
  have hdir : ∀ i j r t, L' j t = L i r →
      ∃ c : ℝ, 0 < c ∧ deriv (L' j) t = c • deriv (L i) r := by
    intro i j r t he
    have hp : (2 * Real.pi) ≠ 0 := by positivity
    obtain ⟨c, hc, hd⟩ := Canon.LinkCobordism.IsSliceAt.exists_pos_smul hL hL' (i := i) (j := j)
      (r := r / (2 * Real.pi)) (s := t / (2 * Real.pi))
      (show L' j (2 * Real.pi * (t / (2 * Real.pi))) =
        L i (2 * Real.pi * (r / (2 * Real.pi))) by
          rw [mul_div_cancel₀ t hp, mul_div_cancel₀ r hp]; exact he)
    change deriv (fun x => L' j (2 * Real.pi * x)) _ =
      c • deriv (fun x => L i (2 * Real.pi * x)) _ at hd
    rw [Link.deriv_curve_comp_const_mul, Link.deriv_curve_comp_const_mul,
      mul_div_cancel₀ r hp, mul_div_cancel₀ t hp, smul_comm c] at hd
    exact ⟨c, hc, smul_right_injective _ hp hd⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hlift : ∀ e, ∃ (j : Fin m) (φ : ℝ → ℝ), Continuous φ ∧
      StrictMonoOn (fun s => φ (u e s)) (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, L' j (φ (u e s)) = L (comp e) (u e s) := by
    intro e
    obtain ⟨j, φ, hφ, hval, hmono⟩ := L'.exists_monotone_lift_Icc (α := L (comp e))
      (L.contDiff _) ((hu e).2.1 h0 h1 zero_lt_one).le
      (fun t _ => himg ▸ mem_iUnion.2 ⟨comp e, t, rfl⟩) false
      (fun t _ j r he => by simpa using hdir (comp e) j t r he)
    have hmem : MapsTo (u e) (Icc (0 : ℝ) 1) (Icc (u e 0) (u e 1)) := fun s hs =>
      ⟨(hu e).2.1.monotoneOn h0 hs hs.1, (hu e).2.1.monotoneOn hs h1 hs.2⟩
    exact ⟨j, φ, hφ, StrictMonoOn.comp (by simpa using hmono) (hu e).2.1 hmem,
      fun s hs => (hval _ (hmem hs)).symm⟩
  choose J φ hφc hφm hpt using hlift
  refine ⟨hψ, hP, J, fun e s => φ e (u e s), fun e =>
    ⟨(hφc e).comp_continuousOn (hu e).1, hφm e, fun s hs => ?_⟩, fun e e' he => ?_, fun j θ => ?_,
    fun c s hs s' hs' he => ?_⟩
  · rw [hpt e s hs]
    exact (hu e).2.2 s hs
  · rw [hpt e' 0 h0, hpt e 1 h1]
    exact hjoin e e' he
  · obtain ⟨i, r, hir⟩ := mem_iUnion.1 (himg ▸ mem_iUnion.2 ⟨j, θ, rfl⟩ : L' j θ ∈ L.carrier)
    obtain ⟨e, s, hs, he⟩ := hall i r
    exact ⟨e, s, hs, by rw [hpt e s hs, ← he, hir]⟩
  · rw [hpt _ s hs, hpt _ s' hs']
    exact hover c s hs s' hs' he

variable {N : ℕ} {k : Type} [CommRing k]

/-- **Cobordisms traced by links of regular projection act on the right factor.** -/
theorem hasTracedBeside (hone : Ball.HasOneMovieMap N k) : HasTracedBeside N k := by
  intro A A' R Φ htr hreg
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨r, hr⟩ : ∃ r : Fin A.numComponents → Bool,
      R.toSlab.IsSliceAt 0 ((Φ 0).toPeriodOne.reverseComponents r) :=
    EventValues.exists_isSliceAt_reverseComponents htr h0
  have hr' : R.toSlab.IsSliceAt 0 ((Φ 0).reorient r).toPeriodOne := by
    rw [Link.toPeriodOne_reorient]
    exact hr
  have hflip : ∀ i, ContDiff ℝ ∞ (Link.flip (r i)) := fun i => by
    cases r i
    · exact contDiff_id
    · exact contDiff_neg
  have htr' : IsTracedBy A A' R fun t => (Φ t).reorient r :=
    ⟨fun i => (htr.1 i).comp (contDiff_fst.prodMk ((hflip i).comp contDiff_snd)),
      fun t ht x => (htr.2 t ht x).trans (by rw [Link.carrier_reorient])⟩
  have hreg' : ∀ t ∈ Icc (0 : ℝ) 1, ∃ P : Diagram.PlaneDiagram A.numComponents,
      P.IsProjectionOf ((Φ t).reorient r) := fun t ht =>
    (hreg t ht).elim fun P hP => ⟨_, hP.reorient r⟩
  exact commutes_of_traced hone htr' hreg'
    (draws_of_isSliceAt R.toSlab.slice_zero hr' A.draws (hreg' 0 h0))

/-- **Chain maps act on the right factor of joins and of split products.** -/
theorem hasSideMaps (N : ℕ) (k : Type) [CommRing k] : HasSideMaps N k := by
  intro D D₁ D₂ E₁ E₂ B B' d F
  exact ⟨B.exists_rightChainMap B' F, fun _ hG hs hs' x y =>
    B.homologyMap_rightChainMap B' F k hG.1 hG.2 hs hs' x y⟩

/-- **Every cobordism acts on the right factor beside far still links.** -/
theorem commutes (hone : Ball.HasOneMovieMap N k) {A B : DrawnLink}
    (R : LinkCobordism A.link B.link) : Commutes N k A B R :=
  commutes_of_hasOneMovieMap hone (hasTracedBeside hone) (hasSideMaps N k) R

end KhovanovStudies.LasagnaNatural

end
