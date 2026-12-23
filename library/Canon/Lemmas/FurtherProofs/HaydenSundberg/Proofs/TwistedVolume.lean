/-
Volumes of twisted knots.
-/
import Canon.Bridge.Proofs.Hyperbolic.Filling.Slopes
import Canon.Bridge.Proofs.Hyperbolic.FillingVolumes
import Canon.Bridge.Proofs.Hyperbolic.Knot
import Canon.Bridge.Proofs.Hyperbolic.MarkedTruncation
import Canon.Hyperbolic.DehnSurgery.Proofs.VolumeDecreases
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.RingExterior
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.TwistTubes

/-!
# Volumes of twisted knots

Let the complement of a knot and of the circles of sites in the 3-sphere be hyperbolic of finite
volume.  The twisted knots with many turns at each circle are hyperbolic, of smaller volume, and the
volumes tend to that of the complement.  So there are infinitely many types among them.

## Main results

* `FurtherProofs.HaydenSundberg.eventually_isHyperbolic_twistedLink`
* `FurtherProofs.HaydenSundberg.volume_twistedLink_lt`
* `FurtherProofs.HaydenSundberg.exists_strictMono_not_unorientedEquivalent`
-/

noncomputable section

open Set Metric Topology Function Filter
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FurtherProofs.HaydenSundberg

open Hyperbolic

/-- Fillings along slopes outside finite sets are hyperbolic of nearly the same volume. -/
theorem exists_finset_volume_near {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {k : ℕ} (B : Manifold3.BoundaryTori M k)
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (S : CompleteStructure ((𝓡∂ 3).interior M))
    (hvol : S.volume < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Fin k → Finset (ℤ × ℤ), ∀ (J : Set (Fin k)) (d : Fin k → ℤ × ℤ),
      (∀ i ∈ J, IsCoprime (d i).1 (d i).2 ∧ d i ∉ E i) → ∀ (X : Type*) [TopologicalSpace X],
        Manifold3.IsDehnFilling M (fun i : J => range (B.torus i))
          (fun i : J => B.curve i (d i).1 (d i).2) X →
        ∀ {Y : Type*} [TopologicalSpace Y], (Y ≃ₜ ↥(TopManifold.boundary 3 X)ᶜ) →
          Nonempty (CompleteStructure Y) ∧ ∀ S' : CompleteStructure Y,
            S'.volume < ⊤ ∧ |S'.volume.toReal - S.volume.toReal| < ε := by
  obtain ⟨c, g, a, b, M₀, e, H, hlift, hm, hl, hslope⟩ := S.exists_markedTruncation B hor hvol
  obtain ⟨E, hE⟩ := CompleteStructure.exists_finset_filling H hlift hε
  refine ⟨E, fun J d hd X _ hX Y _ φ => ?_⟩
  obtain ⟨d', N, _, -, hd', hN, ⟨ψ⟩⟩ := CompleteStructure.exists_filling_homeomorph_boundaryTori B c
    H hm hl IsEmbedding.subtypeVal Subtype.range_coe hslope J d (fun i hi => (hd i hi).1) X hX
  exact hE d' (fun i pq hi => (hd' i pq hi).2 ▸ (hd i (hd' i pq hi).1).2) N hN (φ.trans ψ)

/-- Filling tori decreases the volume. -/
theorem volume_lt_of_curves {M X : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] {k : ℕ}
    {B : Manifold3.BoundaryTori M k} {J : Set (Fin k)} (hJ : J.Nonempty) {c : J → Circle → M}
    (hX : Manifold3.IsDehnFilling M (fun i : J => range (B.torus i)) c X)
    (S : CompleteStructure ((𝓡∂ 3).interior M)) (hS : S.volume < ⊤)
    (S' : CompleteStructure ((𝓡∂ 3).interior X)) (hS' : S'.volume < ⊤) : S'.volume < S.volume := by
  have := hJ.to_subtype
  refine volume_lt_of_isDehnFilling_proved _ (fun i => ⟨?_, ?_⟩) c hX S hS S' hS'
  · rw [← TopManifold.boundary_eq_modelBoundary]
    exact hX.2.1 i
  · exact ⟨(B.isEmbedding i).toHomeomorph.symm⟩

variable {r : ℕ} {κ : Fin r → ℂ × ℝ → SphereThree} {K : Knot.Link (𝓡 3) SphereThree 1}
  (hκ : IsTwistSites (𝓡 3) κ) (hK : Disjoint K.carrier (twistCircles κ))
  (S : CompleteStructure (ringLink hκ hK).complement) (hS : S.volume < ⊤) {α : Type*} {l : Filter α}
  {n : α → Fin r → ℤ} (hn : ∀ i, Tendsto (fun k => |n k i|) l atTop)
include hS hn

/-- **Twisted knots are hyperbolic.**  If the complement of the knot and the circles is hyperbolic,
then the twisted knots with many turns at each circle are hyperbolic of nearly the same volume. -/
theorem eventually_isHyperbolic_twistedLink {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in l, (twistedLink hκ hK (n k)).IsHyperbolic ∧
      |(Hyperbolic.volume (twistedLink hκ hK (n k)).complement).toReal - S.volume.toReal| < ε := by
  obtain ⟨T⟩ := Knot.Tube.nonempty_sphere K
  obtain ⟨R, hR, s, h⟩ := exists_isTwistTubes_squeeze hκ T hK
  obtain ⟨cs, hM, B, hor, hB⟩ := h.exists_boundaryTori hK
  have := h.compactSpace_twistExterior
  obtain ⟨e⟩ := h.nonempty_homeomorph_interior hK
  obtain ⟨E, hE⟩ := exists_finset_volume_near.{0, 0, 0} B hor (S.transport e.symm) hS hε
  -- the slopes leave the exceptional sets
  have hev : ∀ᶠ k in l, ∀ i : Fin r, (1, n k i) ∉ E i.succ := eventually_all.2 fun i => by
    obtain ⟨C, hC⟩ := ((E i.succ).finite_toSet.image fun x : ℤ × ℤ => |x.2|).bddAbove
    filter_upwards [(hn i).eventually_gt_atTop C] with k hk hmem
    exact hk.not_ge (hC ⟨_, hmem, rfl⟩)
  filter_upwards [hev] with k hk
  let d : Fin (r + 1) → ℤ × ℤ := Fin.cases (0, 0) fun i => (1, n k i)
  have hd : ∀ i ∈ ({0}ᶜ : Set (Fin (r + 1))), IsCoprime (d i).1 (d i).2 ∧ d i ∉ E i :=
    Fin.cases (fun h => absurd rfl h) fun i _ => ⟨isCoprime_one_left, hk i⟩
  obtain ⟨φ⟩ := h.nonempty_homeomorph_compl_boundary_twistedExterior hK (n k)
  obtain ⟨⟨S'⟩, hS'⟩ := hE {0}ᶜ d hd _ (h.isDehnFilling_curve hB fun i => rfl) φ
  obtain ⟨hfin, habs⟩ := hS' S'
  have hv := S'.hasHyperbolicVolume hfin
  refine ⟨Knot.Link.isHyperbolic_of_hasHyperbolicVolume hv, ?_⟩
  rwa [toReal_volume_of_hasHyperbolicVolume Knot.Link.isOrientableManifold_complement hv]

omit hn in
/-- **Twisting decreases the volume.**  If the complement of the knot and the circles is hyperbolic,
then the twisted knots that are hyperbolic have smaller volume. -/
theorem volume_twistedLink_lt [NeZero r] (n : Fin r → ℤ) (hn : (twistedLink hκ hK n).IsHyperbolic) :
    Hyperbolic.volume (twistedLink hκ hK n).complement < S.volume := by
  obtain ⟨T⟩ := Knot.Tube.nonempty_sphere K
  obtain ⟨R, hR, s, h⟩ := exists_isTwistTubes_squeeze hκ T hK
  obtain ⟨cs, hM, B, hor, hB⟩ := h.exists_boundaryTori hK
  have := h.compactSpace_twistExterior
  obtain ⟨e⟩ := h.nonempty_homeomorph_interior hK
  have ha := (h.twistedTube hK n).exists_linkExteriorAtlas
  rw [h.exterior_twistedTube hK] at ha
  obtain ⟨cs', hM', -⟩ := ha
  obtain ⟨φ⟩ := h.nonempty_homeomorph_compl_boundary_twistedExterior hK n
  rw [TopManifold.boundary_eq_modelBoundary, ModelWithCorners.compl_boundary] at φ
  obtain ⟨S', -, hS'⟩ := hn
  refine (iInf_le _ S').trans_lt ?_
  exact volume_lt_of_curves (J := {0}ᶜ) ⟨Fin.last r, fun h0 => NeZero.ne r (congrArg Fin.val h0)⟩
    (h.isDehnFilling_curve hB (d := Fin.cases (0, 0) fun i => (1, n i)) fun i => rfl)
    (S.transport e.symm) hS (S'.transport φ.symm) hS'

omit hS hn in
/-- Knots that are equivalent without orientation have complements of the same volume. -/
theorem volume_eq_of_unorientedEquivalent {L L' : Knot.Link (𝓡 3) SphereThree 1}
    (h : L.UnorientedEquivalent L') :
    Hyperbolic.volume L.complement = Hyperbolic.volume L'.complement := by
  obtain ⟨σ, ε, hiso⟩ := h
  obtain ⟨e⟩ := hiso.nonempty_homeomorph_complement
  refine (CompleteStructure.iInf_volume_congr (Homeomorph.setCongr ?_)).trans
    (CompleteStructure.iInf_volume_congr e)
  ext z
  simp [Knot.Link.complement, Knot.Link.carrier_reindex, Knot.Link.carrier_reorient]

omit hn in
/-- **Infinitely many types.**  If the complement of the knot and the circles is hyperbolic, then a
sequence of twisted knots with more and more turns at each circle has a subsequence of knots of
pairwise different types. -/
theorem exists_strictMono_not_unorientedEquivalent [NeZero r] {n : ℕ → Fin r → ℤ}
    (hn : ∀ i, Tendsto (fun k => |n k i|) atTop atTop) {P : ℕ → Prop} (hP : ∀ᶠ k in atTop, P k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k, P (φ k)) ∧ Pairwise fun a b =>
      ¬(twistedLink hκ hK (n (φ a))).UnorientedEquivalent (twistedLink hκ hK (n (φ b))) := by
  let w : ℕ → ℝ := fun k => (Hyperbolic.volume (twistedLink hκ hK (n k)).complement).toReal
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hP.and (eventually_isHyperbolic_twistedLink hκ hK S hS hn one_pos))
  have hlt : ∀ k ≥ N, w k < S.volume.toReal := fun k hk =>
    have h := volume_twistedLink_lt hκ hK S hS (n k) (hN k hk).2.1
    (ENNReal.toReal_lt_toReal h.ne_top hS.ne).2 h
  -- a subsequence with increasing volumes
  obtain ⟨g, hg | hg⟩ := exists_increasing_or_nonincreasing_subseq (· < ·) fun k => w (N + k)
  · refine ⟨fun k => N + g k, fun a b hab => Nat.add_lt_add_left (g.strictMono hab) N,
      fun k => (hN _ (Nat.le_add_right _ _)).1, fun a b hab h => ?_⟩
    have he : w (N + g a) = w (N + g b) :=
      congrArg ENNReal.toReal (volume_eq_of_unorientedEquivalent h)
    rcases hab.lt_or_gt with hab | hab
    · exact (hg a b hab).ne he
    · exact (hg b a hab).ne he.symm
  · exfalso
    have h0 := hlt (N + g 0) (Nat.le_add_right _ _)
    obtain ⟨N', hN'⟩ := eventually_atTop.1
      (eventually_isHyperbolic_twistedLink hκ hK S hS hn (sub_pos.2 h0))
    have h1 := (hN' (N + g (N' + 1)) ((Nat.le_succ N').trans
      ((g.strictMono.le_apply).trans (Nat.le_add_left _ _)))).2
    have h2 := hg 0 (N' + 1) (Nat.succ_pos _)
    linarith [(abs_lt.1 h1).1]

end FurtherProofs.HaydenSundberg

end
