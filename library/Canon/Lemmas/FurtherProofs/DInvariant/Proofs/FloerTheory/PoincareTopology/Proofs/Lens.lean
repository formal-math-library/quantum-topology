import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.PoincareFilling.Proofs.ZeroFramed
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.PoincareTopology.Proofs.Tube
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.SurgeryChain.KnotStep
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.SlamDunk.HasMeridian
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.SlamDunk.MeridianHopf
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.SlamDunk.Step
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.TorusKnotSurgery.SumUnknot

/-!
# The lens space in the triangle of the Poincaré sphere

The surgery on the key chain with coefficients `4/5`, `3`, `∞` is a surgery on a Hopf link, and
the slam dunk turns it into `7/4` surgery on the unknot.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.PoincareTopology.isOrientedDehnSurgery_greatCircle_of_keyChain`:
  the slam dunk.
* `FurtherProofs.DInvariant.FloerTheory.PoincareTopology.nonempty_homeomorph_lensSpace_keyChain`: it
  is the lens space of order seven with parameter four. -/

open scoped Manifold ContDiff

open Set Metric Manifold3 FurtherProofs.DInvariant.Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.PoincareTopology

open FurtherProofs.DInvariant

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ in
/-- Three turns in coordinate planes exchange the circles of the complex Hopf link. -/
theorem isotopicB_swap_complexHopf :
    Kirby.complexHopf.IsotopicB (Kirby.complexHopf.reindex (Equiv.swap 0 1)) := by
  let R := fun (i j : Fin 4) (h : i ≠ j) (φ : ℝ) => InnerProductGeometry.coordRotation i j h φ
  let A := (Kirby.complexHopf.rotate (R 0 2 (by decide) (Real.pi / 2))).rotate
    (R 1 3 (by decide) (Real.pi / 2))
  have hA : Kirby.complexHopf.IsotopicB A :=
    (Kirby.complexHopf.isotopic_rotate_coordRotation _ _).trans
      (Knot.Link.isotopic_rotate_coordRotation _ _ _)
  refine hA.trans ?_
  have e : A.rotate (R 0 1 (by decide) Real.pi) =
      Kirby.complexHopf.reindex (Equiv.swap 0 1) := by
    refine Knot.Link.ext fun i t => Subtype.ext ?_
    fin_cases i <;> ext k <;> fin_cases k <;>
      simp [A, R, Knot.Link.coe_rotate_apply, InnerProductGeometry.coordRotation_apply,
        Kirby.coe_complexHopf_zero, Kirby.coe_complexHopf_one]
  exact e ▸ Knot.Link.isotopic_rotate_coordRotation A _ _

/-- The first two components of the key chain form the complex Hopf link. -/
theorem complexHopf_eq_sublink_keyChain :
    Kirby.complexHopf = KeyChain.link.sublink Fin.castSuccEmb := by
  refine Knot.Link.ext fun i t => ?_
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · refine Subtype.ext ?_
    rw [Kirby.coe_complexHopf_zero]
    change _ = ((KeyChain.tubeFun 0 (t, 0) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4))
    simp only [KeyChain.tubeFun, KeyChain.discPoint, KeyChain.centre, KeyChain.squash_zero]
    simp [KeyChain.coe_coSphereCoord, KeyChain.coordFun, Manifold.swapPairs_apply]
  · refine Subtype.ext ?_
    rw [Kirby.coe_complexHopf_one]
    change _ = ((KeyChain.tubeFun 1 (t, 0) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4))
    simp only [KeyChain.tubeFun, KeyChain.discPoint, KeyChain.centre, KeyChain.squash_zero]
    simp [KeyChain.coe_sphereCoord, KeyChain.coordFun]

/-- The tubes of a sublink of a zero-framed tube are zero-framed. -/
theorem isZeroFramed_sublink {n m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Knot.Tube L}
    (hT : T.IsZeroFramed) (f : Fin m ↪ Fin n) : (T.sublink f).IsZeroFramed := by
  rw [Knot.Tube.isZeroFramed_iff_sphereLinkingNumber_corePair] at hT ⊢
  intro i
  rw [show (T.sublink f).corePair i = T.corePair (f i) from Knot.Link.ext fun _ _ => rfl]
  exact hT (f i)

/-- **The slam dunk on the key chain.**  With the third coefficient infinite and the second an
integer `a`, the key chain is `(a c - d) / c` surgery on the great circle. -/
theorem isOrientedDehnSurgery_greatCircle_of_keyChain {L : Type} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] [IsManifold (𝓡 3) ∞ L]
    {oL : Manifold.Orientation (𝓡 3) L} {a c d : ℤ} (hcd : IsCoprime (a * c - d) c)
    (hL : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) KeyChain.tube ![c, a, 1] ![d, 1, 0]
      oL) :
    IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0)
      (fun _ => a * c - d) (fun _ => c) oL := by
  have := hL.1
  have hTk := hL.2.1
  let S : BordismB.ClosedOrientedManifold 3 :=
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 }
  set T₀ := Knot.SphereTube.tube 0
  have hT₀ : T₀.IsZeroFramed := (Knot.SphereTube.tube_isZeroFramed_iff 0).2 rfl
  have hT₀o := Knot.SphereTube.preservesOrientation_tube 0
  obtain ⟨N, hN⟩ := exists_closed_isOrientedDehnSurgery S T₀ hT₀o (p := fun _ => a * c - d)
    (q := fun _ => c) fun _ => hcd
  have h3 : ∀ _ : Fin 1, (0 : ℝ) ≤ 3 := fun _ => by norm_num
  set U := T₀.squash (fun _ => 3) h3 with hU
  obtain ⟨T₁, hT₁, h₁⟩ := hN.exists_of_isZeroFramed_slamDunk hT₀ 0 (a := a) (c := c) (d := d)
    rfl rfl (L' := U.meridianPair 0) (Fin.forall_fin_one.2 fun t => rfl) fun t => by
      change U.meridianPair 0 1 t = _
      rw [Knot.Tube.meridianPair_one, hU, Knot.Tube.squash_apply,
        Knot.Tube.radialShrink_three_exp]
  have hHopf : (U.meridianPair 0).IsotopicB (Kirby.complexHopf.reindex (Equiv.swap 0 1)) :=
    ((Knot.Tube.isotopicB_meridianPair_of_preservesOrientation T₀ U hT₀o
      (Knot.Tube.squash_preservesOrientation hT₀o _ h3) 0).trans
      (Knot.SphereTube.isotopic_meridianPair_complexHopf 0)).trans
      isotopicB_swap_complexHopf
  obtain ⟨T₂, hT₂, h₂⟩ := h₁.exists_of_isotopicB hT₁ hHopf
  have h₂' := SurgeryChain.isOrientedDehnSurgery_sublink_perm h₂ (Equiv.swap 0 1)
  have hlink : (Kirby.complexHopf.reindex (Equiv.swap 0 1)).sublink (Equiv.swap 0 1).toEmbedding =
      KeyChain.link.sublink Fin.castSuccEmb := by
    rw [← complexHopf_eq_sublink_keyChain]
    refine Knot.Link.ext fun i t => ?_
    revert i
    exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  obtain ⟨T₃, hT₃, h₃⟩ := h₂'.exists_of_isotopicB
    (isZeroFramed_sublink hT₂ (Equiv.swap 0 1).toEmbedding) (by rw [hlink]; exact .refl _)
  have h₄ := h₃.of_isZeroFramed_sphere hT₃
    (isZeroFramed_sublink PoincareFilling.isZeroFramed_keyChain_tube Fin.castSuccEmb)
    fun j => hTk j.castSucc
  obtain ⟨g, hg⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 h₄
  obtain ⟨K, V, hV, hVg⟩ := hg.exists_pushedTube (T := KeyChain.tube) (b := Fin.last 2) hTk
    Fin.castSucc_ne_last
  obtain ⟨g₂, hg₂⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1
    (isOrientedDehnSurgery_one_zero N.orientation V hV)
  have hfull : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) KeyChain.tube ![c, a, 1]
      ![d, 1, 0] N.orientation := by
    convert (hg.snoc (T := KeyChain.tube) hTk (fun _ _ => rfl) (hVg 0)
      hg₂).isOrientedDehnSurgery using 1 <;> funext i <;> fin_cases i <;> rfl
  obtain ⟨φ, hφ⟩ := hfull.exists_diffeomorph hL
  exact isOrientedDehnSurgery_of_diffeomorph hN φ hφ

/-- **The lens space on the key chain.**  Surgery on the key chain with coefficients `4/5`, `3`,
`∞` gives the lens space of order seven with parameter four. -/
theorem nonempty_homeomorph_lensSpace_keyChain {L : Type} [TopologicalSpace L]
    [CompactSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] [IsManifold (𝓡 3) ∞ L]
    {oL : Manifold.Orientation (𝓡 3) L}
    (hL : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) KeyChain.tube ![4, 3, 1] ![5, 1, 0]
      oL) :
    Nonempty (LensSpace 7 4 ≃ₜ L) ∧ firstHomologyOrder L = 7 := by
  have := hL.1
  set T₀ := Knot.SphereTube.tube 0
  have hT₀ : T₀.IsZeroFramed := (Knot.SphereTube.tube_isZeroFramed_iff 0).2 rfl
  have hN : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T₀ (fun _ => 7) (fun _ => 4)
      oL := by
    simpa using isOrientedDehnSurgery_greatCircle_of_keyChain
      (Int.isCoprime_iff_gcd_eq_one.2 (by decide)) hL
  refine ⟨?_, ?_⟩
  · have hlens : ∀ {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1},
        Knot.SphereTube.greatCircle = K → ∃ T : Knot.Tube K, T.IsZeroFramed ∧
          IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![7] ![4] oL := by
      rintro _ rfl
      refine ⟨T₀, hT₀, ?_⟩
      convert hN using 1 <;> funext i <;> fin_cases i <;> rfl
    obtain ⟨T, hT, hs⟩ := hlens Knot.SphereTube.greatCircle_eq_unknot_toSphere
    obtain ⟨f⟩ :=
      (TorusKnotSurgery.nonempty_homeomorph_lensSpace_and_card_of_unknot (by norm_num) hs hT).1
    exact ⟨f.symm⟩
  · rw [hN.firstHomologyOrder_eq_natAbs_det, Matrix.det_fin_one, surgeryRelationMatrix_apply]
    simp [Knot.Link.linkingMatrix,
      (Knot.Tube.isZeroFramed_iff_sphereLinkingNumber_corePair T₀).1 hT₀ 0]

end FurtherProofs.DInvariant.FloerTheory.PoincareTopology

end
