/-
The solution of a gluing problem from the fixed point of the oriented gluing map.
-/
import Canon.Lemmas.Kleinian.Gluing.FixedPointMatch
import Canon.Lemmas.Kleinian.Gluing.MirrorFixedPoint
import Canon.Lemmas.Kleinian.Gluing.OrientedSymmetry
import Canon.Lemmas.Kleinian.Gluing.SymmetricSolution

/-!
# From the oriented fixed point to a solution

Let a setting of the gluing map be the oriented data of gluing data, with gluing homeomorphisms
that come from the original discs.  The symmetry of the oriented data is then a mirror symmetry of
the setting, so the unique glued family is symmetric: on the rest of the sphere it intertwines the
reversing elements with reversing isometries, and its deformations solve the gluing problem of
the original data, each isotopic to the identity.

## Main results

* `Kleinian.Gluing.GluingData.IsValid.exists_mirrorMap`: the symmetry of the setting.
* `Kleinian.Gluing.GluingData.IsValid.exists_solution_of_fixed`: the solution.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint ComplexConjugate
open MeasurableRiemann Kleinian.Deformation Kleinian.Teichmueller Kleinian.Skinning
open Kleinian.Uniformisation (conjSphere conjSphere_conjSphere)

namespace Kleinian.Gluing.GluingData

variable {I J : Type*} {𝒢 : GluingData I J}

/-- The isometry of a group in two normalisations is antiholomorphic at infinity. -/
theorem exists_reversing_matrix {R : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hR : R ∉ orientationPreserving) (n n' : SL(2, ℂ)) :
    ∃ A : SL(2, ℂ), ∀ u, moebiusAtInfinity A (conjSphere (moebiusAtInfinity n u)) =
      moebiusAtInfinity n' (sphereMap R u) := by
  obtain ⟨A, hA | hA⟩ :=
    exists_moebius_eq_or_eq_mul_reflection (moebius n' * R * (moebius n)⁻¹)
  · have hp : ∀ m : SL(2, ℂ), moebius m ∈ orientationPreserving := fun m => ⟨m, rfl⟩
    refine absurd ?_ hR
    have h : moebius n' * R * (moebius n)⁻¹ ∈ orientationPreserving := hA ▸ hp A
    rwa [orientationPreserving.mul_mem_cancel_right (inv_mem (hp n)),
      orientationPreserving.mul_mem_cancel_left (hp n')] at h
  refine ⟨A, fun u => ?_⟩
  rw [conjSphere_eq_map, ← sphereMap_reflection, ← sphereMap_moebius A, ← sphereMap_mul, ← hA,
    ← sphereMap_moebius n, ← sphereMap_mul, inv_mul_cancel_right, sphereMap_mul, sphereMap_moebius]

/-- **The mirror symmetry of the setting.**  It moves each group by the symmetry of the oriented
data. -/
theorem IsValid.exists_mirrorMap (hv : 𝒢.IsValid) (Φ : J → OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hΦ : ∀ j h h', h ∈ 𝒢.stab j → h' ∈ 𝒢.stab (𝒢.τ j) → 𝒢.Carries j h h' →
      ∀ x, Φ j (sphereMap h x) = sphereMap h' (Φ j x))
    {S : Setup 𝒢.OrientedPieces 𝒢.OrientedDiscs} {n : 𝒢.OrientedPieces → SL(2, ℂ)}
    (hN : S.IsNormalisation (𝒢.oriented hv) n (𝒢.orientedGlue hv Φ)) :
    ∃ M : S.MirrorMap, M.IsSymmetry ∧ M.σ = 𝒢.pieceMirror ∧ ∀ x u,
      sphereMoebius (M.move x) (conjSphere (moebiusAtInfinity (n x) u)) =
        moebiusAtInfinity (n (𝒢.pieceMirror x)) (sphereMap (𝒢.pieceSymmetry x) u) := by
  obtain ⟨s, hs⟩ := hv.exists_discElements
  have hsΦ : ∀ j u, Φ j (sphereMap (s j) u) = sphereMap (s (𝒢.τ j)) (Φ j u) :=
    fun j => hΦ j _ _ (hs j).1 (hs _).1 (hs j).2.1
  have hs' := fun j => And.intro (hs j).1 (hs j).2.2
  choose A hA using fun x => exists_reversing_matrix (𝒢.pieceSymmetry_notMem x) (n x)
    (n (𝒢.pieceMirror x))
  choose B hB using fun y => ((mem_oriented_G hv).1 (discSymmetry_mul_inv_mem hv hs' y)).2
  set ℋ := 𝒢.oriented hv
  let M : S.MirrorMap :=
    { σ := 𝒢.pieceMirror
      π := 𝒢.discMirror
      move := fun x => (A x : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
      adjust := fun y => ((n (ℋ.piece (𝒢.discMirror y)) * B y *
        (n (ℋ.piece (𝒢.discMirror y)))⁻¹ : SL(2, ℂ)) :
          Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) }
  have hmove : ∀ x u, sphereMoebius (M.move x) (conjSphere (moebiusAtInfinity (n x) u)) =
      moebiusAtInfinity (n (𝒢.pieceMirror x)) (sphereMap (𝒢.pieceSymmetry x) u) := fun x u =>
    (sphereMoebius_mk (A x) _).trans (hA x u)
  set c := fun (y : 𝒢.OrientedDiscs) (u : OnePoint ℂ) =>
    sphereMoebius (S.chart y) (moebiusAtInfinity (n (ℋ.piece y)) u) with hc
  have hflip : ∀ y u, sphereMoebius (M.flip y) (conjSphere (c y u)) =
      c (𝒢.discMirror y) (sphereMap (𝒢.discSymmetry s y) u) := fun y u => by
    simp only [hc, Setup.MirrorMap.flip, map_mul sphereMoebius, Equiv.Perm.mul_apply, hN.piece_eq]
    rw [sphereMoebius_conjMoebius, map_inv, Equiv.Perm.coe_inv, Equiv.symm_apply_apply, hmove]
    congr 1
    simp only [M, sphereMoebius_mk]
    rw [show 𝒢.pieceMirror (ℋ.piece y) = ℋ.piece (𝒢.discMirror y) from
      (𝒢.orientedPiece_discMirror y).symm, moebiusAtInfinity_mul, moebiusAtInfinity_mul,
      moebiusAtInfinity_inv_apply]
    congr 1
    rw [← sphereMap_moebius (B y), hB, sphereMap_mul]
    exact congrArg _ (sphereMap_inv_apply _ u)
  refine ⟨M,
    { σ_σ := 𝒢.pieceMirror_pieceMirror
      π_surjective := fun y => ⟨_, 𝒢.discMirror_discMirror y⟩
      carries := fun x => ⟨fun b => ?_, fun u => ?_⟩
      piece_π := fun y => by
        rw [hN.piece_eq, hN.piece_eq]
        exact 𝒢.orientedPiece_discMirror y
      τ_π := fun y => by
        rw [hN.τ_eq, hN.τ_eq]
        exact 𝒢.τ_discMirror hv y
      adjust_mem := fun y => by
        rw [hN.piece_eq, hN.mem_group, hB]
        exact discSymmetry_mul_inv_mem hv hs' y
      disc_π := fun y => by
        rw [← hN.disc_eq, ← hN.disc_eq, image_image]
        simp only [M]
        rw [← image_discSymmetry hv (fun j => (hs j).1) y, image_image]
        exact image_congr fun u _ => (hflip y u).symm
      glue_π := fun y w hw => ?_ }, rfl, hmove⟩
  · -- the groups
    set R := 𝒢.pieceSymmetry x
    have key : ∀ g : SL(2, ℂ), (∀ u, sphereMoebius b (conjSphere u) = conjSphere (sphereMoebius
        (((n x) * g * (n x)⁻¹ : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) u)) →
        (M.move x * b * (M.move x)⁻¹ ∈ (S.frame (𝒢.pieceMirror x)).group ↔
          moebius g ∈ ℋ.G x) := fun g hg => by
      obtain ⟨g', hg'⟩ : R * moebius g * R⁻¹ ∈ orientationPreserving :=
        conj_mem_orientationPreserving_iff.2 ⟨g, rfl⟩
      have e : M.move x * b * (M.move x)⁻¹ =
          ((n (𝒢.pieceMirror x) * g' * (n (𝒢.pieceMirror x))⁻¹ : SL(2, ℂ)) :
          Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := sphereMoebius_injective <|
        Equiv.ext fun w => by
          obtain ⟨v, rfl⟩ : ∃ v, moebiusAtInfinity (n (𝒢.pieceMirror x)) (sphereMap R v) = w :=
            ⟨sphereMap R⁻¹ (moebiusAtInfinity (n (𝒢.pieceMirror x))⁻¹ w), by
              rw [sphereMap_apply_inv, ← moebiusAtInfinity_mul, mul_inv_cancel,
                moebiusAtInfinity_one]⟩
          rw [← hmove, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, map_inv,
            Equiv.Perm.coe_inv, Equiv.symm_apply_apply, hg, sphereMoebius_mk ((n x) * g * (n x)⁻¹),
            moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply, hmove,
            hmove, sphereMoebius_mk, moebiusAtInfinity_mul, moebiusAtInfinity_mul,
            moebiusAtInfinity_inv_apply, ← sphereMap_moebius g', hg', sphereMap_mul, sphereMap_mul,
            sphereMap_inv_apply, sphereMap_moebius]
      rw [e, hN.mem_group, hg', 𝒢.pieceSymmetry_conj_mem_iff hv]
    have hout : ∀ a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
        (((n x) * ((n x)⁻¹ * a.out * (n x)) * (n x)⁻¹ : SL(2, ℂ)) :
          Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = a := fun a => by
      rw [show (n x) * ((n x)⁻¹ * a.out * (n x)) * (n x)⁻¹ = a.out by group]
      exact QuotientGroup.out_eq' a
    constructor
    · intro h
      have hb : ∀ u, sphereMoebius b (conjSphere u) =
          conjSphere (sphereMoebius (conjMoebius b) u) := fun u => by
        conv_rhs => rw [← conjSphere_conjSphere u, sphereMoebius_conjMoebius,
          conjSphere_conjSphere]
      refine Frame.mem_conjugatedGroup.2 ⟨_, ?_, hb⟩
      rw [← hout (conjMoebius b), hN.mem_group]
      exact (key _ (by rwa [hout])).1 h
    · intro h
      obtain ⟨a, ha, hab⟩ := Frame.mem_conjugatedGroup.1 h
      refine (key ((n x)⁻¹ * a.out * (n x)) (by rwa [hout])).2 ?_
      rwa [← hN.mem_group, hout]
  · -- the invariant sets
    show _ ↔ conjSphere u ∈ (S.frame x).boundary
    obtain ⟨v, hv'⟩ := (moebiusHomeomorph (n x)).surjective (conjSphere u)
    change moebiusAtInfinity (n x) v = conjSphere u at hv'
    rw [← hv', hN.mem_boundary]
    conv_lhs => rw [← conjSphere_conjSphere u, ← hv']
    rw [hmove, hN.mem_boundary, 𝒢.pieceSymmetry_mem_compl_domain_iff hv]
  · -- the gluing maps
    obtain ⟨v, hv', e⟩ := (hN.disc_eq y).symm.subset (mem_image_of_mem _ hw)
    have eg := hN.glue_eq y v
    change c y v = _ at e
    change (S.glue y).onePointCongr (c y v) = c (ℋ.τ y) (𝒢.orientedGlue hv Φ y v) at eg
    rw [← e, hflip, show ((S.glue y w : ℂ) : OnePoint ℂ) =
      c (ℋ.τ y) (𝒢.orientedGlue hv Φ y v) by rw [← eg, e, onePointCongr_coe], hN.τ_eq, hflip,
      ← orientedGlue_discSymmetry hv Φ hsΦ y v]
    simp only [M, hc]
    rw [hN.glue_eq, 𝒢.τ_discMirror hv]

/-- Membership in a group of the oriented data that is an original one. -/
theorem mem_oriented_G_inl (hv : 𝒢.IsValid) {i : I} {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : g ∈ 𝒢.G i) (hgo : g ∈ orientationPreserving) : g ∈ (𝒢.oriented hv).G (.inl i) :=
  (mem_oriented_G hv).2 ⟨by simpa [pieceMove, pieceBase] using hg, hgo⟩

/-- **The solution from the oriented fixed point.**  If the unique family glued from an equivalent
one is given in a setting of the oriented data, the original gluing problem has a solution whose
homeomorphisms are isotopic to the identity through homeomorphisms that conjugate the preserving
elements into Möbius transformations. -/
theorem IsValid.exists_solution_of_fixed (hv : 𝒢.IsValid) (hat : 𝒢.IsAtoroidal)
    (Φ Θ : J → OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hΦ : ∀ j h h', h ∈ 𝒢.stab j → h' ∈ 𝒢.stab (𝒢.τ j) → 𝒢.Carries j h h' →
      ∀ x, Φ j (sphereMap h x) = sphereMap h' (Φ j x))
    (hΘ : ∀ j, EqOn (Θ j) (𝒢.f j) (𝒢.U j))
    (hΦΘ : ∀ j, EqOn (Φ j) (Θ j) (frontier (𝒢.U j)))
    {S : Setup 𝒢.OrientedPieces 𝒢.OrientedDiscs} (hS : S.IsValid)
    {n : 𝒢.OrientedPieces → SL(2, ℂ)}
    (hN : S.IsNormalisation (𝒢.oriented hv) n (𝒢.orientedGlue hv Φ))
    {x z : ∀ i, Teichmueller.Deformation (S.frame i)} (hxz : ∀ i, x i ≈ z i)
    (hg : S.IsGlued x z)
    (huniq : ∀ x' z' : ∀ i, Teichmueller.Deformation (S.frame i),
      (∀ i, x' i ≈ z' i) → S.IsGlued x' z' → ∀ i, x' i ≈ x i) :
    ∃ sol : 𝒢.Solution, ∀ i, ∃ Ψ : ℝ → OnePoint ℂ ≃ₜ OnePoint ℂ,
      (∀ u, Continuous fun t => Ψ t u) ∧ Ψ 0 = Homeomorph.refl _ ∧ Ψ 1 = sol.ψ i ∧
      ∀ t, ∀ g ∈ 𝒢.G i, g ∈ orientationPreserving →
        ∃ B : SL(2, ℂ), ∀ u, Ψ t (sphereMap g u) = moebiusAtInfinity B (Ψ t u) := by
  obtain ⟨M, hM, hMσ, hmove⟩ := hv.exists_mirrorMap Φ hΦ hN
  set ψ : I → OnePoint ℂ ≃ₜ OnePoint ℂ := fun i => conjugatedMap (n (.inl i)) (z (.inl i)).map
  have hgrp : ∀ i (g : SL(2, ℂ)), moebius g ∈ 𝒢.G i →
      ((n (.inl i) * g * (n (.inl i))⁻¹ : SL(2, ℂ)) :
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ (S.frame (.inl i)).group := fun i g hg =>
    (hN.mem_group _ g).2 (mem_oriented_G_inl hv hg ⟨g, rfl⟩)
  have hpos : ∀ i, ∀ g ∈ 𝒢.G i, g ∈ orientationPreserving →
      ∃ B : SL(2, ℂ), ∀ u, ψ i (sphereMap g u) = moebiusAtInfinity B (ψ i u) := by
    rintro i _ hgi ⟨g, rfl⟩
    obtain ⟨b, hb⟩ := (z (.inl i)).exists_conjugates _ (hgrp i g hgi)
    obtain ⟨B, hB⟩ := exists_conjugatedMap_eq hb
    exact ⟨B, fun u => by rw [sphereMap_moebius, hB]⟩
  have hdom : ∀ i, (𝒢.oriented hv).domain (.inl i) = 𝒢.domain i := fun i => by
    rw [oriented_domain]
    simp [pieceMove, pieceBase, show sphereMap 1 = id from funext sphereMap_one]
  have hrev : ∀ i, ∀ g ∈ 𝒢.G i, g ∉ orientationPreserving →
      ∃ B : SL(2, ℂ), ∀ u ∈ (𝒢.domain i)ᶜ,
        ψ i (sphereMap g u) = moebiusAtInfinity B ((ψ i u).map conj) := by
    intro i g hgi hgo
    have hi : ¬𝒢.G i ≤ orientationPreserving := fun h => hgo (h hgi)
    refine exists_reversing_of_one (ψ i) (hpos i) (𝒢.reverser_mem hi) (𝒢.reverser_notMem i) ?_
      hgi hgo
    have hσ : M.σ (.inl i) = .inl i := by simp [hMσ, pieceMirror, hi]
    have hσ' : 𝒢.pieceMirror (.inl i) = .inl i := by simp [pieceMirror, hi]
    have hR : 𝒢.pieceSymmetry (.inl i) = 𝒢.reverser i := by
      simp [pieceSymmetry, hσ', pieceMove, pieceElement, pieceBase, hi]
    obtain ⟨c, hc⟩ := hM.exists_conj_of_unique hS hxz hg huniq (.inl i)
    rw [hσ] at hc
    refine ⟨(n (.inl i))⁻¹ * c.out *
      Matrix.SpecialLinearGroup.map (starRingEnd ℂ) (n (.inl i)), fun u hu => ?_⟩
    have hu' : moebiusAtInfinity (n (.inl i)) u ∈ (S.frame (.inl i)).boundary :=
      (hN.mem_boundary _ u).2 (by rwa [hdom])
    have hru : moebiusAtInfinity (n (.inl i)) (sphereMap (𝒢.reverser i) u) ∈
        (S.frame (.inl i)).boundary :=
      (hN.mem_boundary _ _).2
        (by rw [hdom]; exact sphereMap_mem_compl_domain (𝒢.reverser_mem hi) hu)
    have e := hc _ hu'
    rw [hmove, hσ', hR, hxz _ hru, hxz _ hu'] at e
    simp only [ψ, conjugatedMap_apply]
    rw [e, moebiusAtInfinity_mul, moebiusAtInfinity_mul, ← sphereMoebius_eq_out]
    congr 2
    rw [← conjSphere_eq_map, ← conjSphere_moebiusAtInfinity_map, ← moebiusAtInfinity_mul,
      mul_inv_cancel, moebiusAtInfinity_one]
  have hU : ∀ j, (𝒢.oriented hv).U (.inl j) = 𝒢.U j := fun j => by
    simp [GluingData.oriented, discMove, discBase, show sphereMap 1 = id from funext sphereMap_one]
  have hglue : ∀ j u, 𝒢.orientedGlue hv Φ (.inl j) u = Φ j u := fun j u => by
    rw [orientedGlue_apply, show (𝒢.oriented hv).τ (.inl j) = .inl (𝒢.τ j) from rfl]
    simp [discMove, discBase, sphereMap_one]
  obtain ⟨sol, hsol⟩ := hv.exists_solution_of_symmetric hat ψ hpos hrev (fun j => Θ j)
    (fun j => (Θ j).continuous.continuousOn) hΘ fun j => by
      have h := hS.exists_moebius_match hxz hg (j := .inl j) (n (.inl (𝒢.piece j)))
        (n (.inl (𝒢.piece (𝒢.τ j)))) (hv.isJordanDisc j) (U' := 𝒢.U (𝒢.τ j))
        (by rw [← hU j]; exact hN.disc_eq (.inl j))
        (by rw [hN.τ_eq, ← hU (𝒢.τ j)]; exact hN.disc_eq (.inl (𝒢.τ j))) (Θ j)
        (fun u hu => by rw [hN.τ_eq, ← hΦΘ j hu, ← hglue]; exact hN.glue_eq (.inl j) u)
      rw [hN.τ_eq, hN.piece_eq, hN.piece_eq] at h
      exact h
  refine ⟨sol, fun i => ?_⟩
  obtain ⟨Ψ, hc, h0, h1, hB⟩ := (z (.inl i)).exists_sphere_isotopy (n (.inl i)) (𝒢.G i)
    (hgrp i)
  exact ⟨Ψ, hc, h0, by rw [h1, hsol], hB⟩

end Kleinian.Gluing.GluingData
