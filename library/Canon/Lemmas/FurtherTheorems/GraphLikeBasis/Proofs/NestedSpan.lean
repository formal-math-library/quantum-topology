/-
Vectors of nested tangles at one banded point, and their images with a loop round the hole.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.CrossedTangles
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorLollipops
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorSides
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorStates
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.GatedIdempotents
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.HoleLinks
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.LollipopStrands
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.NestedKnots
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.StripStates

/-!
# Nested tangles and loops round a hole

At one banded point the vectors of tangles which join the first strand to the last one, the second
to the last but one, and so on, span the lattice of the surface.  A loop round the hole of a cut
cylinder closes such a tangle to circles, and the result belongs to the lattice of the surface with
the hole.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.nestedStates`: the vectors of nested tangles.

## Main results

* `FurtherTheorems.GraphLikeBasis.span_nestedStates`: they span the lattice.
* `FurtherTheorems.GraphLikeBasis.exists_upperState_eq`: they come from the lattice of the surface with
  the hole.
-/

noncomputable section

open BordismB hiding cylinder
open CategoryTheory Function GilmerMasbaum Metric FurtherNotions.PointAction Polynomial Set
open Canon (PlanarMatching TLCat)
open Canon.BHMVPlanar (petalRow)
open Canon.PlanarMatching (petalSize)
open Canon.Skein (IsPlanarTangle)
open Canon.Skein.LineKink (Space)
open Canon.TL (basis diagram petalBand)
open FurtherNotions.QuantumAction (cylinder)
open WRT (BandedPoints PointFilling PointStateSpace cableRow integralRing)
open WRT.PointStateSpace (connectedLattice)
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphLikeBasis

/-- The vectors of the connected manifolds with nested tangles: the first strand is joined to the
last one, the second to the last but one, and so on. -/
def nestedStates (p : ℕ) (A : ℂˣ) {S : ExtendedSurface} (P : BandedPoints S) :
    Set (PointStateSpace p A P) :=
  {v | ∃ F : PointFilling P, ConnectedSpace F.2.1.toBordismB.carrier ∧
    (∀ r, FillingJoins F r r.rev) ∧ PointStateSpace.mk p A F = v}

variable {S T : ExtendedSurface} {P : BandedPoints S} (hP : P.count = 1) {i : Fin P.count}

include hP in
/-- **The nested tangles span the lattice** at one banded point. -/
theorem span_nestedStates {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    Submodule.span (integralRing p A) (nestedStates p A P) = connectedLattice p A P := by
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨F, hF, -, rfl⟩
    exact ⟨F, hF, rfl⟩
  · rintro _ ⟨F, hF, rfl⟩
    obtain ⟨F', n, hF', h, hr⟩ := exists_nested hp hA hP F hF
    obtain ⟨k, hk⟩ := (isOfFinOrder_iff_pow_eq_one.2 ⟨2 * p, by omega, Units.ext
      (by simpa using hA.pow_eq_one)⟩ : IsOfFinOrder A).mem_powers_iff_mem_zpowers.2 ⟨n, rfl⟩
    have hn : ((A ^ n : ℂˣ) : ℂ) = (A : ℂ) ^ k := (congrArg Units.val hk.symm).trans (by simp)
    rw [h, hn]
    exact Submodule.smul_mem _ (⟨_, pow_mem (WRT.coe_mem_integralRing (by omega) hA) k⟩ :
      integralRing p A) (Submodule.subset_span ⟨F', hF', hr, rfl⟩)

include hP in
/-- The strands at the only banded point, numbered from either side. -/
theorem exists_cable_rev (i : Fin P.count) (r : Fin P.strandCount) :
    ∃ s : Fin (P.colour i), P.cable r 0 = P.interval i (Skein.cableCentre _ s) ∧
      P.cable r.rev 0 = P.interval i (Skein.cableCentre _ s.rev) := by
  have : Subsingleton (Fin P.count) := by rw [hP]; infer_instance
  have hval : ∀ s : Fin (P.colour i), (finSigmaFinEquiv ⟨i, s⟩ : ℕ) = s := fun s => by
    have : IsEmpty (Fin (i : ℕ)) := by rw [show (i : ℕ) = 0 by omega]; infer_instance
    simp [finSigmaFinEquiv_apply]
  have h0 : ∀ s : Fin (P.colour i), P.cable (finSigmaFinEquiv ⟨i, s⟩) 0 =
      P.interval i (Skein.cableCentre _ s) := fun s => by
    rw [cable_finSigmaFinEquiv, Skein.cableStrand, zero_div, add_zero]
  obtain ⟨⟨l, s⟩, rfl⟩ := finSigmaFinEquiv.surjective r
  obtain rfl := Subsingleton.elim i l
  refine ⟨s, h0 s, (congrArg (P.cable · 0) (Fin.ext ?_)).trans (h0 s.rev)⟩
  have hc : P.strandCount = P.colour i := Fintype.sum_subsingleton _ i
  exact (Fin.val_rev _).trans ((congrArg₂ (fun a b => a - (b + 1)) hc (hval s)).trans
    ((Fin.val_rev s).symm.trans (hval s.rev).symm))

section Door

variable {D : ExtendedBordismB S T} {C : ExtendedBordismB T S}
  {l₁ : D.toBordismB.carrier → (cylinder S).toBordismB.carrier}
  {l₂ : C.toBordismB.carrier → (cylinder S).toBordismB.carrier}
  (hDC : D.IsGluing C (cylinder S) l₁ l₂)
  {Φ : Space → (cylinder S).toBordismB.carrier} {τ : ℝ → ℝ} {d : ℝ}
  (hΦ : IsDoorChart P i (range l₁) (range l₂) Φ τ d) (hd : d ≤ 1 / 20)
  (hτ : ∀ v ∈ Icc (-22 : ℝ) 22, τ (v - 7) = stripLevel v)

include hP hDC hΦ hd hτ in
/-- **Nested tangles with a loop round the hole.**  The vector of a nested tangle comes, up to the
values of the diagrams, from an element of the lattice of the surface with the hole. -/
theorem exists_upperState_eq {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (hodd : Odd p) {δ : ℂ}
    (hδ : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (hδ0 : δ ≠ 0)
    [ConnectedSpace S.surface.carrier] [ConnectedSpace T.surface.carrier]
    [ConnectedSpace D.toBordismB.carrier] {disc : ℂ → S.surface.carrier}
    (hdisc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ disc) (hdisci : Injective disc)
    (hΦdisc : ∀ q, (cylinderDiffeomorph S.surface (Φ q)).2 ∈ disc '' ball 0 1) {e : ℕ}
    (he : e + e + 2 ≤ p) {U : ∀ b, PlanarMatching (petalSize ![b]) (e + e) → ℕ →
      Set C.toBordismB.carrier}
    (hU : ∀ b R k, IsThrough (BandedPoints.empty T) (P.recolour (update P.colour i (e + e)))
      C.toBordismB (U b R k))
    (hUΦ : ∀ b R k, ∀ u ∈ U b R k, ∃ q : Space, (cylinderDiffeomorph S.surface (l₂ u)).2 =
      (cylinderDiffeomorph S.surface (Φ q)).2)
    (hdoor : ∀ {a c k : ℕ} {T₁ : Set (ℝ × ℝ)} {W : Set D.toBordismB.carrier}
      {M : PlanarMatching c (petalSize ![a])} (hW : IsLowerLollipop P i P.colour l₁ l₂ a c T₁ W),
      IsPlanarTangle (cableRow (3 / 2) c) (petalRow ![a]) (-2) (-(4 / 5)) T₁ M k →
      IsDoorMap (V := fun c => RawSpace p A (P.recolour (update P.colour i c)))
        (upperState hp hA hU) (stripState P i hp hA δ e) A a (δ ^ k • diagram δ M)
        (throughMap hp hA (hW.isThrough hDC)))
    {w : PointStateSpace p A (P.recolour (update P.colour i (e + e)))}
    (hw : w ∈ nestedStates p A _) :
    ∃ y, toState p A _ y ∈ connectedLattice p A (BandedPoints.empty T) ∧
      ∀ b q g, IsRowPolynomial A δ (e + b) q → upperState hp hA hU b q g y =
        ((1 - (A : ℂ) ^ 2)⁻¹ ^ e * q.eval δ * (basis δ _ _).repr
          (eqToHom (of_petalSize δ e) ≫ petalBand δ ![e] ![b] ≫ g) (PlanarMatching.id _)) • w := by
  obtain ⟨F, hF, hFr, rfl⟩ := hw
  obtain ⟨T₁, hT₁⟩ := exists_lowerTangles
  obtain ⟨h1, h2, h3, h4⟩ := hT₁ e (e + e)
    ((PlanarMatching.id (e + e)).cast rfl (petalSize_single e))
  obtain ⟨W, hW⟩ := exists_isLowerLollipop (c := P.colour) hP hDC hΦ hd hτ
    (fun z hz => (tangle_level_mem h1 hz).1) h4 h3
  have hWr : ∀ r : Fin (P.recolour (update P.colour i (e + e))).strandCount,
      D.toBordismB.inCollar (Manifold.halfLineMk 0,
          (P.recolour (update P.colour i (e + e))).cable r.rev 0) ∈
        connectedComponentIn W (D.toBordismB.inCollar (Manifold.halfLineMk 0,
          (P.recolour (update P.colour i (e + e))).cable r 0)) := fun r => by
    obtain ⟨s, hs, hs'⟩ := exists_cable_rev (P := P.recolour (update P.colour i (e + e))) hP i r
    rw [hs, hs']
    have key : ∀ {n : ℕ} (hn : n = e + e) (s : Fin n), D.toBordismB.inCollar
        (Manifold.halfLineMk 0, P.interval i (Skein.cableCentre n s.rev)) ∈
          connectedComponentIn W (D.toBordismB.inCollar
            (Manifold.halfLineMk 0, P.interval i (Skein.cableCentre n s))) := by
      rintro _ rfl s
      have h := id_cast_partner (petalSize_single e)
      exact hW.mem_connectedComponentIn hDC h1 (h (.inl s)) ((h (.inl s.rev)).trans
        (congrArg Sum.inr (Fin.ext (by simp [← petalSize_single]))))
    exact key (update_self ..) s
  have hline : ∀ t ∈ Icc (-1 : ℝ) 1, P.interval i t ∈ disc '' ball 0 1 := fun t ht =>
    (hΦ.line t ht 0).2 ▸ hΦdisc _
  have hoff : ∀ x ∈ disc '' ball 0 1, x ∉ disc '' sphere 0 1 := by
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', h⟩
    rw [hdisci h] at hz'
    exact sphere_disjoint_ball.notMem_of_mem_left hz' hz
  have hWd : ∀ w ∈ W, (cylinderDiffeomorph S.surface (l₁ w)).2 ∉ disc '' sphere 0 1 := by
    intro w hw
    obtain ⟨N, M, b, a, hp, hV⟩ := hW.isDrawnTangle.exists_picture (i := i) hP
    obtain ⟨z, hz, hz'⟩ := hV.subset (mem_image_of_mem _ hw)
    have hz1 := hp.subset_window hz
    refine hoff _ ?_
    rw [← hz', (pictureChart_coords stripLevel_spec.1 i hz1.2).2]
    exact hline _ (window_arg_mem hz1.1)
  obtain ⟨y, hy, hyU⟩ := exists_knotVector hp hA (P := P.recolour (update P.colour i (e + e))) hP
    (i := i) (e := e) (by simp [BandedPoints.recolour]; omega)
    (by simp [BandedPoints.recolour]; omega) hDC (hW.isThrough hDC) hWr hdisc hdisci hline
    hWd F hFr
  refine ⟨y, hy, fun b q g hq => ?_⟩
  have h5 := hdoor hW h1 b q g hq (rawMk p A F)
  have h6 : ∀ R k, toState p A _ (throughMap hp hA (hU b R k) y) = (1 - (A : ℂ) ^ 2)⁻¹ ^ e •
      toState p A _ (throughMap hp hA (hU b R k)
        (throughMap hp hA (hW.isThrough hDC) (rawMk p A F))) := fun R k =>
    hyU (hU b R k) fun u hu => by
      obtain ⟨q, hq⟩ := hUΦ b R k u hu
      exact hq ▸ hoff _ (hΦdisc q)
  have h7 : upperState hp hA hU b q g y = (1 - (A : ℂ) ^ 2)⁻¹ ^ e •
      upperState hp hA hU b q g (throughMap hp hA (hW.isThrough hDC) (rawMk p A F)) := by
    simp only [upperState, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
      map_smul, h6, Finset.smul_sum, smul_comm ((1 - (A : ℂ) ^ 2)⁻¹ ^ e)]
  have h8 := fun g' => LinearMap.congr_fun (toState_comp_stripMap i P.colour hp hA hδ hδ0 hodd g')
    (rawMk p A F)
  rw [h7, h5, pow_zero, one_smul, diagram_id_cast, mul_smul, mul_smul]
  exact congrArg (fun x => _ • _ • x) (h8 _)

end Door

end FurtherTheorems.GraphLikeBasis

end
