/-
Regular data on orbifolds with ends which a group of automorphisms keeps.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CommutingTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Detected
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Regular

/-!
# Regular data which a group of automorphisms keeps

Groups of automorphisms act freely on the classes of critical connections of the slices at the ends
of a four-dimensional orbifold.  There are regular data which commute with all automorphisms of the
bundle whose slices are in these groups, and two such data are joined by a regular path.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isRegularTo_commutingData`: **regular
  data**.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isAmple_commutingData`: paths.
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type}
  {N : κ → SliceDatum (𝓡 3)} {ε : κ → ℝ} (W : F.Ends N ε)
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} (hG : ∀ k, (N k).IsSymmetryGroup (G k))
include hG

/-- The static automorphisms, with slice terms at the ends which they keep. -/
private theorem exists_isSymmetry [∀ k, ConnectedSpace (N k).Slice]
    (hs : ∀ k, IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) (N k).Slice))ᶜ)
    (hN : ∀ k, (N k).term.IsRegular) : ∃ (b : W.staticSymmetries G → M → FormSpace)
    (_ : ∀ V, F.IsTurn F V.1 (b V)) (c : W.staticSymmetries G → ∀ k, (N k).Slice → _)
    (hc : ∀ V k, (N k).bundle.IsTurn (N k).bundle (W.sliceHom k V.1) (c V k)),
    (∀ R ≥ 1, W.IsSymmetry (fun V : W.staticSymmetries G => V.1) hc R) ∧
      ∀ k, Nonempty (N k).CriticalClass → ∃ 𝓣 : Set (SliceTerm (N k).bundle), 𝓣.Countable ∧
        (∀ S ∈ 𝓣, ∀ V, (hc V k).Keeps S.toFun) ∧ ∀ a, (N k).bundle.IsConnection a →
          (∀ ψ, (N k).bundle.IsTest ψ → (N k).bundle.covForm a ψ = 0 → ψ = 0) →
          (∀ V, (N k).bundle.IsGaugeEquivalent ((hc V k).carry a) a → (hc V k).IsInner) →
            SliceTerm.DetectsAt 𝓣 a := by
  choose b hb using fun V : W.staticSymmetries G => exists_isTurn V.2
  choose c hc using fun (V : W.staticSymmetries G) k =>
    (N k).bundle.exists_isTurn ((hG k).le_automorphisms (sliceHom_mem V.2 k))
  refine ⟨b, hb, c, hc, fun R hR => ⟨by linarith, fun V k p hp => V.2.2 k p.1 (ε k) p.2
    (hR.trans hp.le) (W.sign_mul_self k).ge, fun V k => (hG k).isFreeSymmetry (hc V k)
      (sliceHom_mem V.2 k)⟩, fun k hk => ?_⟩
  have := (N k).term.finite_criticalClass (hN k)
  obtain ⟨𝓣, h𝓣, h1, h2⟩ := (hG k).isDetected (hs k) (Subgroup.map_le_iff_le_comap.2
    fun V (hV : V ∈ W.staticSymmetries G) => sliceHom_mem hV k)
  refine ⟨𝓣, h𝓣, fun S hS V => h1 S hS _ ⟨_, V.2, rfl⟩ _ _, fun a ha h0 h3 => h2 a ha h0 ?_⟩
  rintro _ ⟨V, hV, rfl⟩ c' h h4
  exact h3 ⟨V, hV⟩ ((hc ⟨V, hV⟩ k).carry_eq h ha ▸ h4)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- Families which the static automorphisms keep. -/
private theorem mem_commutingData {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {P : Family F Λ} {l : Λ} {b : W.staticSymmetries G → M → FormSpace}
    {h : ∀ V, F.IsTurn F V.1 (b V)} (hP : ∀ V, (h V).Keeps (P.term l)) (g : T.Stretch) :
    (g, P.term l) ∈ F.commutingData (W.symmetries G) := fun _ hU _ hc =>
  have ⟨_, hv, V, hV, hUV⟩ :=
    exists_mem_staticSymmetries (fun k => (hG k).innerAutomorphisms_le) hU
  hc.keeps_of_conj (h ⟨V, hV⟩) hv hUV (fun _ hA => Family.term_gaugeTransform hA hv) (hP ⟨V, hV⟩)

variable [SigmaCompactSpace M] [Finite κ] [∀ k, ConnectedSpace (N k).Slice]
  (hs : ∀ k, IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) (N k).Slice))ᶜ)
  (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
  (hN : ∀ k, (N k).term.IsRegular)
include hs hM hN

/-- **Regular data which a group of automorphisms keeps**, with terms as late on the ends as one
likes. -/
theorem exists_isRegularTo_commutingData : ∃ R₀ > 0, ∀ R ≥ R₀, ∃ P : Family F Unit,
    P.metric () = 1 ∧ P.IsWithin {x | R ≤ W.time x} ∧ P.IsSlicedAfter W 0 R ∧ P.IsCylindrical W ∧
      (∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 1) ∧
        (1, P.term ()) ∈ F.commutingData (W.symmetries G) := by
  obtain ⟨b, h, c, hc, hW, h𝓣⟩ := W.exists_isSymmetry hG hs hN
  have (k : κ) := (N k).term.finite_criticalClass (hN k)
  have h1 := hW 1 le_rfl
  refine ⟨2, two_pos, fun R hR => ?_⟩
  by_cases hx : ∀ k, Nonempty (N k).CriticalClass
  · obtain ⟨P, h0, hPw, hPs, hPc, hr, hk⟩ := h1.exists_isRegularTo h hM hN
      (fun k => h𝓣 k (hx k)) (one_lt_two.trans_le hR)
    exact ⟨P, h0, hPw, hPs, hPc, hr, W.mem_commutingData hG hk 1⟩
  -- no connection has limits
  obtain ⟨k, hk⟩ := not_forall.1 hx
  have hR0 : 0 < R := two_pos.trans_le hR
  obtain ⟨Q, hQR, hQl, hQ, hQ', hQw, -⟩ := W.exists_isLate_isSmoothTerm hR0
  obtain ⟨D, hD⟩ := W.exists_isDetecting (𝓣 := fun _ => ∅) (fun _ => countable_empty) (R + 1)
  obtain ⟨P, w, hP, h0, hPw, hPs, hPc, hr⟩ := exists_isRegularTo_late hM hN hR0 hQR hQl hQ hQ' hD
    fun _ _ x => (hk ⟨x k⟩).elim
  refine ⟨P, h0, hPw, hPs, hPc, hr, W.mem_commutingData hG (h := h) (fun V A hA x => ?_) 1⟩
  have h2 : (h V).Keeps Q.toFun := h1.keeps_of_isWeightedTerm h
    (fun A x hx => Q.eq_zero fun h => (hQR x h).not_gt (by linarith)) fun k =>
      (hQw k).elim fun φ hφ => ⟨_, φ, .inr (h1.isFreeSymmetry V k).keeps, hφ⟩
  rw [hP, hP, Pi.add_apply, Pi.add_apply, map_add, h2 A hA x,
    h1.keeps_perturbation_of_isDetecting h (by linarith) hD (fun _ _ h => h.elim) w V A hA x]

/-- **The data which a group of automorphisms keeps are ample.** -/
theorem isAmple_commutingData : ∃ R₀ > 0, ∀ R ≥ R₀, ∀ 𝒟, W.IsContinuationClass 𝒟 R →
    ∀ Q : Perturbation F, Q.IsPathClosed 𝒟 → (1, Q.toFun) ∈ F.commutingData (W.symmetries G) →
      W.IsAmple Q (𝒟 ∩ F.commutingData (W.symmetries G)) := by
  obtain ⟨b, h, c, hc, hW, h𝓣⟩ := W.exists_isSymmetry hG hs hN
  have (k : κ) := (N k).term.finite_criticalClass (hN k)
  refine ⟨1, one_pos, fun R hR 𝒟 h𝒟 Q hQ hQ' => ⟨hQ.inter_commutingData hQ', fun {Λ _ _ _ P} hP
    {U V} hU hUc hV hUV {m} hm hr => ?_⟩⟩
  by_cases hx : ∀ k, Nonempty (N k).CriticalClass
  · obtain ⟨P', h1, h2⟩ := ((hW R hR).isAmple h𝒟 hQ (fun V => hQ' _ V.2.1 _ (h V)) hM hN
      fun k => h𝓣 k (hx k)).exists_isRegularTo ⟨hP.toIsOver, fun l => ⟨(hP.mem l).1,
        fun V => (hP.mem l).2 _ V.2.1 _ (h V)⟩⟩ hU hUc hV hUV hm hr
    exact ⟨P', ⟨h1.toIsOver, fun l => ⟨(h1.mem l).1, W.mem_commutingData hG (h1.mem l).2 _⟩⟩, h2⟩
  · obtain ⟨k, hk⟩ := not_forall.1 hx
    exact ⟨P, hP, ⟨∅, empty_subset _, isCompact_empty, fun _ _ => ⟨rfl, rfl⟩⟩,
      fun x => (hk ⟨x k⟩).elim⟩

end FurtherProofs.Orbifold.QuaternionBundle.Ends
