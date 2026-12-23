/-
Vectors at a coloured point from a basis of a surface with one more handle.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.BundleIdempotents
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.CrossedTangles
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorSystem
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.GatedIdempotents
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.LollipopStrands
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.LoopVectors
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.NestedKnots
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.OnePointBasis

/-!
# The lattice at a coloured point

The cylinder over a surface with one coloured point is cut round a hole below the point.  If the
lattice of the cut surface is spanned by the images of vectors at the colours of the point under the
maps of new loops round the hole, then the vectors at each colour span the lattice of the surface
with the coloured point.

## Main results

* `FurtherTheorems.GraphLikeBasis.span_range_toState_eq`
-/

noncomputable section

open BordismB hiding cylinder
open CategoryTheory Function GilmerMasbaum FurtherNotions.PointAction Set Submodule
open TemperleyLiebB hiding TLCat
open Canon (PlanarMatching TLCat)
open Canon.BHMVPlanar (petalRow)
open Canon.PlanarMatching (loopCount petalSize)
open Canon.Skein (IsPlanarTangle)
open Canon.Skein.LineKink (Space)
open Canon.TL (basis diagram)
open FurtherNotions.QuantumAction (cylinder)
open TemperleyLiebB.Diagram (toMatching)
open WRT (BandedPoints PointFilling PointStateSpace cableRow integralRing)
open WRT.PointStateSpace (connectedLattice)
open scoped Polynomial

namespace FurtherTheorems.GraphLikeBasis

/-- The Jones-Wenzl idempotent of a cable over the outer legs of a petal with `n` inner strands. -/
def gatedIdempotent (δ : ℂ) {c : ℕ} (n : ℕ) (D : Diagram c c) :
    TLCat.of δ (c + c) ⟶ TLCat.of δ (petalSize ![c + n]) :=
  (∑ E, (TL.basis ℂ δ (c + c)).repr (jonesWenzl ℂ δ (c + c)) E • diagram δ (toMatching E)) ≫
    diagram δ (gatedMatching c n (toMatching D))

/-- The idempotent as a sum of the diagrams of lollipops. -/
theorem sum_comp_gatedMatching (δ : ℂ) {c : ℕ} (n : ℕ) (D : Diagram c c)
    {R : Diagram (c + c) (c + c) ≃ Diagram (c + c) (c + c)}
    (hR : ∀ E, (TL.basis ℂ δ (c + c)).repr (jonesWenzl ℂ δ (c + c)) (R E) =
      (TL.basis ℂ δ (c + c)).repr (jonesWenzl ℂ δ (c + c)) E) :
    ∑ E, (TL.basis ℂ δ (c + c)).repr (jonesWenzl ℂ δ (c + c)) E •
      (δ ^ loopCount (toMatching (R E)) (gatedMatching c n (toMatching D)) •
        diagram δ ((toMatching (R E)).comp (gatedMatching c n (toMatching D)))) =
      gatedIdempotent δ n D := by
  refine Eq.trans ?_ (congrArg (· ≫ _) (R.sum_comp _))
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [hR, Linear.smul_comp, diagram_comp]

/-- The strands of a single banded point are those of its cable. -/
theorem exists_cable_eq {S : ExtendedSurface} {P : BandedPoints S} (hP : P.count = 1)
    {i : Fin P.count} {m : ℕ} (hi : P.colour i = m) (r : Fin P.strandCount) :
    ∃ s : Fin m, P.cable r 0 = P.interval i (Skein.cableCentre m s) ∧
      P.cable r.rev 0 = P.interval i (Skein.cableCentre m s.rev) := by
  subst hi
  have hcable : ∀ s : Fin (P.colour i), P.cable (finSigmaFinEquiv ⟨i, s⟩) 0 =
      P.interval i (Skein.cableCentre _ s) := fun s =>
    (cable_finSigmaFinEquiv i s 0).trans (by simp [Skein.cableStrand, Skein.cableCentre])
  obtain ⟨⟨l, s⟩, rfl⟩ := finSigmaFinEquiv.surjective r
  obtain rfl : l = i := Fin.ext (by omega)
  refine ⟨s, hcable s, (congrArg (P.cable · 0) (Fin.ext ?_)).trans (hcable s.rev)⟩
  have : IsEmpty (Fin (l : ℕ)) := by
    rw [show (l : ℕ) = 0 by omega]
    infer_instance
  have hc : P.strandCount = P.colour l :=
    Fintype.sum_eq_single l fun l' h => (h (Fin.ext (by omega))).elim
  refine (Fin.val_rev _).trans ((congrArg (· - _) hc).trans ?_)
  simp [finSigmaFinEquiv_apply, Fin.val_rev]

open scoped Manifold ContDiff

/-- **The lattice at a coloured point.** -/
theorem span_range_toState_eq {p m : ℕ} (hpm : p = 2 * m + 1) [Fact p.Prime] (hm : 2 ≤ m) {A : ℂˣ}
    (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {S T : ExtendedSurface} [ConnectedSpace S.surface.carrier] [ConnectedSpace T.surface.carrier]
    {P : BandedPoints S} (hP : P.count = 1) {i : Fin P.count}
    {D : ExtendedBordismB S T} {C : ExtendedBordismB T S}
    {l₁ : D.toBordismB.carrier → (cylinder S).toBordismB.carrier}
    {l₂ : C.toBordismB.carrier → (cylinder S).toBordismB.carrier}
    (hDC : D.IsGluing C (cylinder S) l₁ l₂) {Φ : Space → (cylinder S).toBordismB.carrier}
    {τ : ℝ → ℝ} {d : ℝ} (hΦ : IsDoorChart P i (range l₁) (range l₂) Φ τ d) (hd : d ≤ 1 / 20)
    (hτ : ∀ v ∈ Icc (-22 : ℝ) 22, τ (v - 7) = stripLevel v)
    [ConnectedSpace D.toBordismB.carrier] [ConnectedSpace C.toBordismB.carrier]
    {disc : ℂ → S.surface.carrier} (hdisc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ disc)
    (hdi : Function.Injective disc)
    (hdΦ : ∀ q, (cylinderDiffeomorph S.surface (Φ q)).2 ∈ disc '' Metric.ball 0 1)
    {R : ∀ c : Fin m, Diagram (c + c : ℕ) (c + c) ≃ Diagram (c + c : ℕ) (c + c)}
    (hR : ∀ c E, jwCoeff A _ (R c E) = jwCoeff A _ E)
    {Z : ∀ c : Fin m, Diagram (c + c : ℕ) (c + c) → Diagram (c : ℕ) c → ℕ → Set (ℝ × ℝ)}
    {W : ∀ c : Fin m, Diagram (c + c : ℕ) (c + c) → Diagram (c : ℕ) c → ℕ →
      Set D.toBordismB.carrier}
    (hW : ∀ (c : Fin m) E F n,
      IsLowerLollipop P i P.colour l₁ l₂ (c + n) (c + c) (Z c E F n) (W c E F n))
    (hZ : ∀ (c : Fin m) E F n, IsPlanarTangle (cableRow (3 / 2) (c + c)) (petalRow ![c + n]) (-2)
      (-(4 / 5)) (Z c E F n) ((toMatching (R c E)).comp (gatedMatching c n (toMatching F)))
      (loopCount (toMatching (R c E)) (gatedMatching c n (toMatching F))))
    {κ : Type*} {b : κ → PointStateSpace p A (BandedPoints.empty T)}
    (hb : span (integralRing p A) (range b) = connectedLattice p A _)
    {I : Fin m → Type*} (f : ∀ c : Fin m, I c → Fin (m - c) → κ) (hf : ∀ k, ∃ c σ j, f c σ j = k)
    {x : ∀ c : Fin m, I c → RawSpace p A (P.recolour (update P.colour i (c + c)))}
    (hbx : ∀ (c : Fin m) σ (j : Fin (m - c)), b (f c σ j) = toState p A _
      (loopMap (jwCoeff A c) (fun F n => ∑ E, jwCoeff A (c + c) E •
        throughMap hp hA ((hW c E F n).isThrough hDC)) A c j (x c σ))) (e : Fin m) :
    span (integralRing p A) (range fun σ => toState p A _ (x e σ)) =
      connectedLattice p A (P.recolour (update P.colour i (e + e))) := by
  subst hpm
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 := ⟨_, rfl⟩
  have hprime := Fact.out (p := (2 * m + 1).Prime)
  have hp2 : 2 * m + 1 ≠ 2 := by omega
  have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
  have hΔ : ∀ l : ℕ, l + 1 < 2 * m + 1 → (Polynomial.Chebyshev.S ℂ l).eval δ ≠ 0 := fun l hl =>
    (isUnit_chebyshevS hprime hodd hA hδ hl).ne_zero
  have hδ0 : δ ≠ 0 := by simpa using hΔ 1 (by omega)
  have hjw : ∀ {c : ℕ} E, jwCoeff A c E = (TL.basis ℂ δ c).repr (jonesWenzl ℂ δ c) E := by
    subst hδ
    exact fun _ => rfl
  obtain ⟨N, hN₁, hN₂, hN₃⟩ := hΦ.exists_maps hDC P.colour hP hd hτ hp2 hp hA hδ hδ0 (e : ℕ)
  refine span_range_eq_of_isDoorMap (N := N) (S := stripState i P.colour hp hA (e + e)) hA
    (WRT.coe_mem_integralRing hp2 hA) hδ surjective_toState ?_ ?_ hb ?_ f hf
    (r := fun c => jwCoeff A c) (x₀ := Diagram.id (e : ℕ)) ?_ (x := x)
    (t := fun c F n => ∑ E, jwCoeff A (c + c) E •
      (toState (2 * m + 1) A _ ∘ₗ throughMap hp hA ((hW c E F n).isThrough hDC)))
    (Y := fun c F n => gatedIdempotent δ n F) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (G := {w | ∃ F : PointFilling (P.recolour (update P.colour i (e + e))),
      ConnectedSpace F.2.1.toBordismB.carrier ∧ (∀ r, FillingJoins F r r.rev) ∧
        PointStateSpace.mk (2 * m + 1) A F = w}) ?_ ?_
  · exact fun c hc => LinearMap.ext fun g =>
      toState_comp_stripMap_of_lt i P.colour hp hA hδ hδ0 hodd hc g
  · exact fun g x =>
      LinearMap.congr_fun (toState_comp_stripMap i P.colour hp hA hδ hδ0 hodd g) x
  · rw [← top_le_iff, ← span_connectedLattice_eq_top hprime (by omega) hA (BandedPoints.empty T)
      fun i => i.elim0, span_le, ← hb]
    exact span_subset_span _ _ _
  · exact (hjw _).trans (eps_jonesWenzl δ _)
  · intro c F n
    have h := IsDoorMap.sum (s := Finset.univ) (fun E _ => hN₁ (hZ c E F n) (hW c E F n))
      (jwCoeff A (c + c))
    simp only [hjw] at hR h ⊢
    rwa [sum_comp_gatedMatching δ n F (hR c)] at h
  · intro c hc F n g
    rw [gatedIdempotent, Category.assoc]
    exact sum_jonesWenzl_comp_eq_zero (fun l hl => hΔ l (by omega)) (by omega) _
  · intro F hF g
    rw [gatedIdempotent, sum_jonesWenzl_comp_gatedMatching (fun l hl => hΔ l (by omega))
      fun h => hF (toMatching.injective (h.trans Diagram.toMatching_id.symm)), Limits.zero_comp]
  · intro g
    rw [gatedIdempotent, Diagram.toMatching_id, diagram_gatedMatching_id, Category.assoc,
      sum_jonesWenzl_comp (fun l hl => hΔ l (by omega)), map_smul, Finsupp.smul_apply,
      repr_sum_jonesWenzl_id, smul_eq_mul, mul_one]
  · intro c σ j
    rw [hbx]
    simp only [loopMap, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul,
      map_sum]
  · intro a
    obtain ⟨T', hT'⟩ := exists_lowerTangles
    refine exists_isDoorMap (V := fun c => RawSpace (2 * m + 1) A
      (P.recolour (update P.colour i c))) fun M => ?_
    obtain ⟨W', hW'⟩ := exists_isLowerLollipop (c := P.colour) hP hDC hΦ hd hτ
      (fun z hz => (snd_mem_of_isPlanarTangle (hT' a _ M).1 hz).1) (hT' a _ M).2.2.2
      (hT' a _ M).2.2.1
    have h := hN₁ (hT' a _ M).1 hW'
    rw [pow_zero, one_smul] at h
    exact ⟨_, h⟩
  · intro q hq y hy
    rw [← diagram_id_cast δ (petalSize_single (e : ℕ)).symm]
    exact hN₂ _ _ q hq y hy
  · refine le_antisymm (span_mono fun w ⟨F, hF, _, h⟩ => ⟨F, hF, h⟩) (span_le.2 ?_)
    rintro _ ⟨F, hF, rfl⟩
    obtain ⟨F', n, hF', h, hr⟩ := exists_nested (P := P.recolour (update P.colour i (e + e)))
      hp hA hP F hF
    rw [h]
    have hn : ((A ^ n : ℂˣ) : ℂ) ∈ integralRing (2 * m + 1) A := by
      have h1 : A ^ (2 * (2 * m + 1)) = 1 := Units.ext (by simpa using hA.pow_eq_one)
      rw [zpow_eq_zpow_emod' n h1, ← Int.toNat_of_nonneg (Int.emod_nonneg n (by omega)),
        zpow_natCast, Units.val_pow_eq_pow_val]
      exact pow_mem (WRT.coe_mem_integralRing hp2 hA) _
    exact smul_mem _ (⟨_, hn⟩ : integralRing (2 * m + 1) A) (subset_span ⟨F', hF', hr, rfl⟩)
  · rintro _ ⟨F, hF, hr, rfl⟩
    obtain ⟨T', hT'⟩ := exists_lowerTangles
    set M := (PlanarMatching.id (e + e : ℕ)).cast rfl (petalSize_single e)
    obtain ⟨W', hW'⟩ := exists_isLowerLollipop (c := P.colour) hP hDC hΦ hd hτ
      (fun z hz => (snd_mem_of_isPlanarTangle (hT' e _ M).1 hz).1) (hT' e _ M).2.2.2
      (hT' e _ M).2.2.1
    have key := exists_knotVector (P := P.recolour (update P.colour i (e + e)))
      (e := (e : ℕ)) hp hA (i := i) hP ?_ ?_ hDC (hW'.isThrough hDC) (fun r => ?_) hdisc hdi ?_ ?_ F
      hr
    · obtain ⟨y, hy, hy'⟩ := key
      refine ⟨_, hy, fun b q g hq => ?_⟩
      have h := hN₁ (hT' e _ M).1 hW' b q g hq (rawMk _ A F)
      rw [pow_zero, one_smul, diagram_id_cast] at h
      refine (hN₃ disc hdi hdΦ _ _ _ (fun U hU => hy' hU) b q g).trans ((congrArg _ h).trans ?_)
      have h' := LinearMap.congr_fun (toState_comp_stripMap i P.colour hp hA hδ hδ0 hodd
        (eqToHom (of_petalSize δ (e : ℕ)) ≫ Canon.TL.petalBand δ ![(e : ℕ)] ![b] ≫ g)) (rawMk _ A F)
      refine (congrArg (fun v => _ • _ • v) h').trans ?_
      rw [LinearMap.smul_apply, smul_smul, smul_smul]
      rfl
    · exact (update_self ..).trans (two_mul _).symm
    · exact (congrArg (· + 2) (update_self ..)).trans_le (by omega)
    · obtain ⟨s, h1, h2⟩ := exists_cable_eq (P := P.recolour (update P.colour i (e + e))) hP
        (i := i) (update_self ..) r
      rw [h1, h2]
      exact hW'.mem_connectedComponentIn hDC (hT' e _ M).1
        (id_cast_partner (petalSize_single (e : ℕ)) (.inl s))
        ((id_cast_partner (petalSize_single (e : ℕ)) (.inl s.rev)).trans
          (congrArg Sum.inr (Fin.cast_rev s _)))
    · exact fun t ht => (hΦ.line t ht 0).2 ▸ hdΦ _
    · intro w hw ⟨x, hx, hx'⟩
      obtain ⟨q, hq⟩ := hΦ.exists_snd_eq hP hW'.isDrawnTangle (mem_image_of_mem l₁ hw)
      obtain ⟨x', hx₁, hx₁'⟩ := hdΦ q
      obtain rfl := hdi (hx'.trans (hq.symm.trans hx₁'.symm))
      exact (mem_ball_zero_iff.1 hx₁).ne (mem_sphere_zero_iff_norm.1 hx)

end FurtherTheorems.GraphLikeBasis

end
