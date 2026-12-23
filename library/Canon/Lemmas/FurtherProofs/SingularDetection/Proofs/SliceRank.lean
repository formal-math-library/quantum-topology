/-
The rank of the homology of slices which present a knot with its meridian.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.HopfSlice
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Proofs.CrossingRank
import Canon.Lemmas.FurtherProofs.SingularDetection.ArcLinks
import Canon.Lemmas.FurtherProofs.SingularDetection.ClosureHopfMap
import Canon.Lemmas.FurtherProofs.SingularDetection.Disks
import Canon.Lemmas.FurtherProofs.SingularDetection.Excision
import Canon.Lemmas.FurtherProofs.SingularDetection.Hopf
import Canon.Lemmas.FurtherProofs.SingularDetection.HopfMapExcision
import Canon.Lemmas.FurtherProofs.SingularDetection.HopfMapSphere
import Canon.Lemmas.FurtherProofs.SingularDetection.Proofs.PositiveGenus
import Canon.Lemmas.FurtherProofs.SingularDetection.TorusCrossing
import Canon.Lemmas.FurtherProofs.SingularDetection.TorusMap
import Canon.Lemmas.FurtherProofs.SingularForms.Transport
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Proofs.OrientedFrame

/-!
# Slices which present a knot with its meridian

An excision along two tori turns the closure of a knot and the 3-sphere with the Hopf link into the
3-sphere with the knot and its meridian.  So the homology of a slice which presents the knot with
its meridian and an arc between them has at least the rank of a part of the instanton homology of
the closure.  For a knot of positive genus this is at least two.

## Main results

* `FurtherProofs.SingularDetection.exists_finrank_le_rank`
* `FurtherProofs.SingularDetection.two_le_rank_homology`
-/

open scoped Manifold ContDiff
open Set Module InstantonFloer.Admissible SingularInstanton
open FarTopology.Excision

noncomputable section

namespace FurtherProofs.SingularDetection

open InstantonKnot hiding FloerSlice
open Orbifold (FloerSlice)

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

private theorem isHopfMap {X : TwistedLink} {ψ : X.Y → ℂ × ℂ} (h : X.IsHopfMap ψ) :
    Orbifold.IsHopfMap (𝓡 3) ψ :=
  ⟨h.contMDiff, h.ne_zero, fun hx => h.surjective_fst _ hx, fun hx => h.surjective_snd _ hx⟩

/-- **The homology of the closure of a knot** passes through that of the slices which present the
knot with its meridian and an arc. -/
theorem exists_finrank_le_rank {T : Knot.Tube K}
    {F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {δ : ℝ}
    {θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ} (h : IsSeifertMap T F δ θ)
    {a : FloerData (seifertClosure h).orientation (closureCurve T)} (d : OrientationData a)
    {B : FloerSlice} (hB : B.bundle.Presents (FurtherTheory.fibreDisk T 0 Real.pi).arcLink) :
    ∃ p : ℂ, (p = 2 ∨ p = -2) ∧
      finrank ℂ ↥(End.maxGenEigenspace d.muPoint p) ≤ Module.rank ℤ B.homology := by
  by_contra hcon
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  have hw := isLinkLocus_closureCurve T
  -- the excision and the maps to the torus
  obtain ⟨k, l, E, hk, hl, hE, hE0, hE1⟩ := h.exists_torusExcision hw
  obtain ⟨ψ₁, hψ₁, hψ₁c⟩ := exists_isHopfMap_greatDisk
  obtain ⟨ψ₂, hψ₂, hψ₂c⟩ := h.exists_isHopfMap hw
  obtain ⟨f, hf, hψf, hfz, hfL⟩ := hψ₂.exists_torusMap rfl
  have hψs := hψ₁.sum hψf
  obtain ⟨ψ', hψ', -, hψ'y⟩ := E.exists_isHopfMap hψs fun i q => by
    fin_cases i
    · exact (congrArg _ (hE0 q)).trans (hψ₁c k hk q)
    · exact (congrArg _ (hE1 q)).trans
        (congrArg (fun z : Circle × Circle => ((z.1 : ℂ), (z.2 : ℂ))) (hfz _ _ (hψ₂c l hl q)))
  obtain ⟨S, _, _, _, g, o, Ψ, hS, hg, hΨ, hΨy⟩ := E.symm.exists_isCrossing
  -- the slices
  have := connectedSpace_knotClosure (seifertClosure h)
  let M : Marked := .ofClosure (seifertClosure h).closure h.isOddCurve_closureCurve.meetsOddly
    (isCircleMap_cappedDual (seifertClosure h))
  obtain ⟨ε, hε⟩ := allLaws.exists_isParity (A := M) d
  let A : InstantonKnot.FloerSlice :=
    .ofData (A := M) d hε (SurgeryFrame.nonempty_orientedFrame _)
  obtain ⟨N, hN, hNs, hNr, -, hN1⟩ := Orbifold.exists_hopfSlice
  obtain ⟨H, _, hHN, -, hH1⟩ := N.exists_floerSlice_of_presents hN hNs hNr
  obtain ⟨q, χ, η, hχ, hη, hχη⟩ := H.exists_pairing (hH1.trans hN1)
  have hH : H.bundle.Presents greatDisk.arcLink :=
    (congrArg (fun K : Orbifold.SliceDatum (𝓡 3) => K.bundle.Presents greatDisk.arcLink) hHN).mpr hN
  obtain ⟨a₁, m₁, hH, ha₁⟩ := FloerSlice.exists_isHopf_of_presents hH hψ₁
  obtain ⟨b, n, hB, hb⟩ := FloerSlice.exists_isHopf_of_presents hB hψ'
  -- the torus
  have : CompactSpace S := g.symm.compactSpace
  have : T2Space S := g.symm.t2Space
  have : Nonempty S := ⟨g.symm 1⟩
  have hu : (fun p : (S ⊕ S) × ℝ => p.1.elim (fun s => E.symm.collar 1 (g s, p.2))
      fun s => E.symm.collar 0 (g s, p.2)) = fun p => p.1.elim
        (fun s => .inr (closureCollar T l (g s, p.2))) fun s => .inl (hopfCollar k (g s, p.2)) := by
    funext p
    obtain ⟨s | s, x⟩ := p
    exacts [hE1 _, hE0 _]
  have hcurve (s : S) : closureCollar T l (g s, 0) ∈ closureCurve T ↔ g s = (1, 1) := by
    have h1 := Set.ext_iff.1 (E.isCollarPair'.1 1).2.2.2.2 (g s, 0)
    rw [mem_preimage, hE1, hE] at h1
    exact Iff.trans ⟨fun h => .inr ⟨_, h, rfl⟩, fun h => h.elim (fun ⟨_, _, h⟩ => nomatch h)
      fun ⟨_, h, e⟩ => Sum.inr_injective e ▸ h⟩ (h1.trans (by simp))
  have hodd : Odd {s | closureCollar T l (g s, 0) ∈ closureCurve T}.ncard := by
    rw [show {s | closureCollar T l (g s, 0) ∈ closureCurve T} = {g.symm (1, 1)} from
      Set.ext fun s => (hcurve s).trans g.toEquiv.eq_symm_apply.symm, ncard_singleton]
    exact odd_one
  have hrange : range (fun p : S ⊕ S => (p.elim (fun s => .inr (closureCollar T l (g s, 0)))
      fun s => .inl (hopfCollar k (g s, 0)) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ _)) =
        coreTori E.collar' := by
    rw [← range_elim_eq E.collar' g.toEquiv]
    simp only [hE0, hE1]
    rfl
  exact hcon (Orbifold.exists_finrank_le_rank_of_isCrossing (A := A)
    (Y₁ := greatDisk.arcLink.toTwistedLink.Y) hS
    (u := fun p => closureCollar T l (g p.1, p.2)) (u₁ := fun p => hopfCollar k (g p.1, p.2))
    (hu ▸ hΨ) hodd hf hfL (isHopfMap hψ₁) (isHopfMap hψs) (p := g)
    (fun s x => hfz _ _ (hψ₂c l hl _)) (fun s x => hψ₁c k hk _) hψ'.contMDiff.continuous
    (fun y hy => by
      have hy : y ∉ coreTori E.collar' := hrange ▸ hy
      exact (congrArg ψ' (hΨy y hy)).trans ((hψ'y _ (E.mapsTo_uncut hy)).trans
        (congrArg _ (E.cut_uncut y hy))))
    hH ha₁ hB hb hχ hη hχη)

/-- **Knots of positive genus.**  The homology of the slices which present the knot with its
meridian and an arc has rank at least two. -/
theorem two_le_rank_homology (hK : 0 < Knot.genus K) {t : ℝ} {v : TangentSpace (𝓡 3) (K 0 t)}
    (D : MeridianDisk K 0 t v) {N : FloerSlice} (hN : N.bundle.Presents D.arcLink) :
    2 ≤ Module.rank ℤ N.homology := by
  obtain ⟨k, F, τ, P, φ, J, T, ψ, hX, hT, ho, hF, hS, hg, hFg, hψ, rfl⟩ :=
    exists_isSurfaceExterior_of_knot K
  -- the disk of the tube
  obtain ⟨Φ, hΦ, hc, hd⟩ := MeridianDisk.exists_diffeomorph_link (.refl _) D
    ((FurtherTheory.fibreDisk T 0 Real.pi).map ψ ψ.contMDiff ψ.injective fun x =>
      (ψ.mfderivToContinuousLinearEquiv (by simp) x).injective)
  have hs (x) : ψ.symm (ψ x) = x := ψ.symm_apply_apply x
  obtain ⟨hl, ha⟩ := image_arcLink (Φ := Φ.trans ψ.symm) (D := D)
    (D' := FurtherTheory.fibreDisk T 0 Real.pi)
    (fun j s => (congrArg ψ.symm (hc j s)).trans (hs _))
    (hd.imp (fun h w hw => (congrArg ψ.symm (h w hw)).trans (hs _))
      fun h w hw => (congrArg ψ.symm (h w hw)).trans (hs _))
  have ho' : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (Φ.trans ψ.symm) := hψ.diffeomorph_symm.comp (g := Φ) hΦ
    (ψ.symm.mdifferentiable (by simp)) (Φ.mdifferentiable (by simp))
  -- the closure
  have h := isSeifertMap_surfaceAngle T hX hT ho hF
  have := connectedSpace_knotClosure (seifertClosure h)
  obtain ⟨a, ⟨d⟩⟩ := allLaws.exists_data (.ofClosure (seifertClosure h).closure
    h.isOddCurve_closureCurve.meetsOddly (isCircleMap_cappedDual (seifertClosure h)))
  obtain ⟨p, hp, h1⟩ := exists_finrank_le_rank h d (hN.map ho' hl ha)
  exact le_trans (by exact_mod_cast
    two_le_finrank_maxGenEigenspace allLaws hX hT ho hF hS hg hFg hK d hp) h1

end FurtherProofs.SingularDetection
