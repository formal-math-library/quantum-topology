/-
A knot off a link of the 3-sphere and off further knots, with given linking numbers.
-/
import Canon.Lemmas.Knot.SpherePlaneRotation
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.CGP.Torsion.PhaseExists.ExteriorKnot
import Canon.Lemmas.Skein.SphereRotation

/-!
# A knot with given linking numbers

Off a link of `ℝ³` there is a knot that has given linking numbers with the components of the link.
A small translation moves it off finitely many further curves without a change of these numbers.

## Main results

* `FurtherProofs.IntegralGamma.exists_snoc_sphereLinkingNumber`: a link of the 3-sphere with a
  component appended that has given linking numbers with the others and misses given knots.
-/

noncomputable section

open Knot Metric Set
open scoped Manifold ContDiff EuclideanSpace

namespace FurtherProofs.RationalSurgery.IntegralGamma

@[reducible] private def E3 := EuclideanSpace ℝ (Fin 3)

@[reducible] private def S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A link of `ℝ³` has a knot off it, and off finitely many further curves, that has given linking
numbers with its components: a small translation moves the knot off the further curves. -/
theorem exists_knot_curveLinkingNumber_eq {n k : ℕ} (L : Link (𝓡 3) E3 n) (c : Fin n → ℤ)
    {a : Fin k → ℝ → E3} (ha : ∀ j, ContDiff ℝ 1 (a j)) :
    ∃ K : Link (𝓡 3) E3 1, (∀ i s t, K 0 s ≠ L i t) ∧ (∀ j s t, K 0 s ≠ a j t) ∧
      ∀ i, curveLinkingNumber (K 0) (L i) = c i := by
  obtain ⟨T⟩ := Tube.nonempty L
  obtain ⟨K, -, hKT, hlk⟩ := CGP.ExteriorCharge.exists_knot_linking T one_pos one_lt_two
    (C := .ofContDiff Fin.elim0 (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
      fun i => i.elim0) (fun _ _ i => i.elim0) c
  have hK : ∀ i s t, K 0 s ≠ L i t := fun i s t h =>
    hKT i (t, 0) s (by simp) ((T.core i t).trans h.symm)
  -- short translations keep the knot off the link
  obtain ⟨δ, hδ, hthick⟩ := K.isCompact_carrier.exists_thickening_subset_open
    L.complement.isOpen fun x hx => by
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
      rw [Subsingleton.elim i 0]
      exact (L.mem_complement _).2 fun i t => (hK i s t).symm
  have hoff : ∀ w : E3, ‖w‖ < δ → ∀ i s t, K 0 s + w ≠ L i t := fun w hw i s t h =>
    (L.mem_complement _).1 (hthick (mem_thickening_iff.2
      ⟨K 0 s, mem_iUnion.2 ⟨0, s, rfl⟩, by simpa [dist_eq_norm] using hw⟩)) i t h.symm
  -- few translations move the knot onto a point of the curves
  have hdim : dimH (⋃ j, range fun q : ℝ × ℝ => a j q.1 - K 0 q.2) < Module.finrank ℝ E3 := by
    refine (dimH_iUnion _).trans_lt ((iSup_le fun j => (((ha j).comp contDiff_fst).sub
      (((K.contDiff 0).of_le ENat.LEInfty.out).comp contDiff_snd)).dimH_range_le).trans_lt ?_)
    simp
    norm_num
  obtain ⟨v, hv, hvδ⟩ := (dense_compl_of_dimH_lt_finrank hdim).exists_mem_open isOpen_ball
    ⟨0, mem_ball_self hδ⟩
  rw [mem_ball_zero_iff] at hvδ
  refine ⟨.ofContDiff (fun _ t => K 0 t + v) (fun _ => (K.contDiff 0).add contDiff_const)
    (fun _ t => congrArg (· + v) (K.periodic 0 t)) (fun _ t => by
      rw [deriv_add_const]
      exact K.deriv_ne_zero 0 t) (fun i j s t h => ⟨Subsingleton.elim _ _,
        (K.injective (add_right_cancel h)).2⟩), hoff v hvδ, fun j s t h => ?_, fun i => ?_⟩
  · exact hv (mem_iUnion.2 ⟨j, (t, s), sub_eq_iff_eq_add'.2 h.symm⟩)
  · have h := linkingIntegral_eq_of_contDiff_family
      (g₁ := fun r t => K 0 t + Real.smoothTransition r • v) (g₂ := fun _ => L i)
      ((((K.contDiff 0).of_le ENat.LEInfty.out).comp contDiff_snd).add
        ((Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const))
      (((L.contDiff i).of_le ENat.LEInfty.out).comp contDiff_snd)
      (fun r t => congrArg (· + _) (K.periodic 0 t)) (fun _ => L.periodic i)
      (fun r => hoff _ ((norm_smul_le _ _).trans_lt ((mul_le_of_le_one_left (norm_nonneg v) (by
        rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg r)]
        exact Real.smoothTransition.le_one r)).trans_lt hvδ)) i) 1 0
    simp only [Real.smoothTransition.one, Real.smoothTransition.zero, one_smul, zero_smul,
      add_zero] at h
    exact (congrArg (fun x => round (x / (4 * Real.pi))) h).trans (hlk i)

/-- **A component with given linking numbers.**  A link of the 3-sphere and finitely many knots,
which may meet each other, have a further knot off all of them that has given linking numbers with
the components of the link. -/
theorem exists_snoc_sphereLinkingNumber {n k : ℕ} (L : Link (𝓡 3) S3 n) (c : Fin n → ℤ)
    (A : Fin k → Link (𝓡 3) S3 1) :
    ∃ K : Link (𝓡 3) S3 (n + 1), (∀ i t, K i.castSucc t = L i t) ∧
      (∀ i, K.sphereLinkingNumber (Fin.last n) i.castSucc = c i) ∧
      ∀ j s t, K (Fin.last n) s ≠ A j 0 t := by
  -- a rotation puts the pole off all curves
  obtain ⟨p, hp, -, hoff⟩ := GeneralPosition.exists_mem_sphere_notMem_range (F := ℝ)
    (G := Sum.elim (fun i t => (L i t : EuclideanSpace ℝ (Fin 4))) fun j t => (A j 0 t : _))
    (by
      rintro (i | j)
      exacts [(L.contDiff_coe_sphere i).of_le (by simp),
        ((A j).contDiff_coe_sphere 0).of_le (by simp)])
    (by simp) (x := EuclideanSpace.single 0 1) (by simp) one_pos
  obtain ⟨R, hR0, hR1, hRs⟩ := Skein.exists_rotation_path_pole ⟨p, by simpa using hp⟩
  have hpole : ∀ {m : ℕ} (M : Link (𝓡 3) S3 m), (∀ i t, (M i t : EuclideanSpace ℝ (Fin 4)) ≠ p) →
      ∀ i t, M.rotate (R 1) i t ≠ spherePole := fun M hM i t h =>
    hM i t ((R 1).injective ((congrArg Subtype.val h).trans hR1.symm))
  obtain ⟨L₀, hL₀, -⟩ := (L.rotate (R 1)).exists_toSphere_eq
    (hpole L fun i t h => hoff (.inl i) ⟨t, h⟩)
  choose A₀ hA₀ _ using fun j => ((A j).rotate (R 1)).exists_toSphere_eq
    (hpole (A j) fun i t h => hoff (.inr j) ⟨t, by rwa [Subsingleton.elim i 0] at h⟩)
  obtain ⟨K₀, hK, hKA, hlk⟩ := exists_knot_curveLinkingNumber_eq L₀ c
    (a := fun j => A₀ j 0) fun j => ((A₀ j).contDiff 0).of_le ENat.LEInfty.out
  let M : Link (𝓡 3) E3 (n + 1) := .ofContDiff (Fin.snoc (α := fun _ => ℝ → E3) L₀ (K₀ 0))
    (Fin.lastCases (by simpa using K₀.contDiff 0) fun i => by simpa using L₀.contDiff i)
    (Fin.lastCases (by simpa using K₀.periodic 0) fun i => by simpa using L₀.periodic i)
    (Fin.lastCases (by simpa using K₀.deriv_ne_zero 0) fun i => by simpa using L₀.deriv_ne_zero i)
    (fun i j s t h => by
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
      · exact ⟨rfl, (K₀.injective h).2⟩
      · exact absurd h (hK _ _ _)
      · exact absurd h.symm (hK _ _ _)
      · exact ⟨congrArg _ (L₀.injective h).1, (L₀.injective h).2⟩)
  have hM : ∀ i, M i.castSucc = L₀ i := fun i => Fin.snoc_castSucc (α := fun _ => ℝ → E3) _ _ _
  have hMl : M (Fin.last n) = K₀ 0 := Fin.snoc_last (α := fun _ => ℝ → E3) _ _
  refine ⟨M.toSphere.rotate (R 1).symm, fun i t => ?_, fun i => ?_, fun j s t h => ?_⟩
  · apply Subtype.ext
    rw [Link.coe_rotate_apply, LinearIsometryEquiv.symm_apply_eq, Link.toSphere_apply, hM,
      ← Link.toSphere_apply, hL₀, Link.coe_rotate_apply]
  · have hiso := Link.isotopic_rotate_of_path (M.toSphere.rotate (R 1).symm) hR0 hRs
    rw [Link.rotate_symm_rotate] at hiso
    rw [Link.sphereLinkingNumber_eq_of_isotopic_toSphere hiso,
      Link.linkingNumber_of_ne _ (Fin.castSucc_lt_last i).ne', hM, hMl]
    exact hlk i
  · refine hKA j s t (stereoInv_injective ?_)
    have h1 := congrArg Subtype.val h
    rw [Link.coe_rotate_apply, LinearIsometryEquiv.symm_apply_eq, Link.toSphere_apply, hMl,
      ← Link.coe_rotate_apply, ← hA₀, Link.toSphere_apply] at h1
    exact Subtype.ext h1

end FurtherProofs.RationalSurgery.IntegralGamma

end
