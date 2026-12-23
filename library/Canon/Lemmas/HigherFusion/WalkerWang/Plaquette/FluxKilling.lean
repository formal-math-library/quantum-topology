/-
The plaquette term of a modular theory kills flux.
-/
import Canon.HigherFusion.WalkerWang.SMatrix
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.Semions
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.SurfacePatch
import Canon.Lemmas.HigherFusion.WalkerWang.Plaquette.Projection
import Canon.Lemmas.HigherFusion.WalkerWang.Plaquette.VacuumLoop
import Canon.Lemmas.LatticeConjectures.Modular.KirbyColour
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.CurveSteps
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.SignTheories

/-!
# Flux killing

The plaquette term is `D⁻² ∑ s, d_s W^s`, with `W^s` the string with label `s` round the
plaquette and `W^1` the identity on the configurations admissible there.  A flux `x` through the
plaquette is a vector on which every `W^s` is the value of a loop `s` linked with a strand `x`.
If the braiding is nondegenerate the term kills every flux but the trivial one.  For semions such
vectors exist.

## Main definitions

* `HigherFusion.WalkerWang.loopTerm`: the string `W^s` of a plaquette.
* `HigherFusion.WalkerWang.HasFlux`: a flux through a plaquette.

## Main results

* `HigherFusion.WalkerWang.loopTerm_one`: the string with the vacuum label is the identity.
* `HigherFusion.WalkerWang.plaquetteTerm_apply_of_hasFlux`: flux killing.
* `HigherFusion.WalkerWang.hopfChar_eq_normalizedSMatrix`: the value of linked loops is a ratio of
  entries of the S-matrix.
* `HigherFusion.WalkerWang.exists_hasFlux_semion`: semion flux exists.
-/

namespace HigherFusion.WalkerWang

open CombinatorialMapB LatticeConjectures LatticeConjectures.SignModel FusionTheory Quantum.Lattice
open LatticeConjectures.Doubling (entries)

set_option synthInstance.maxSize 2000

variable {M : Type} [Fintype M] [DecidableEq M] {S : HalfSpaceLattice} {T : FusionTheory M}
  {B : T.Braiding} {P : Plaquette}

open scoped Classical in
/-- The string with label `s` round a plaquette: the string of the patch between configurations
admissible at the nodes of the loop. -/
noncomputable def loopTerm (S : HalfSpaceLattice) (T : FusionTheory M) (B : T.Braiding)
    (P : Plaquette) (s : M) : VolumeOp (localDim T) (plaquetteSites S P) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) <| Matrix.of fun c' c =>
    if (∀ i, IsAdmissibleAt S T c' (visit S P i).node) ∧
        ∀ i, IsAdmissibleAt S T c (visit S P i).node then
      entries ((plaquetteLoop S P).loopOp T (mirrorBraiding B) (patchBranching S P) () s)
        (patchConfig S T P c') (patchConfig S T P c)
    else 0

/-- A flux `x` through a plaquette: every string round it is a loop linked with a strand `x`. -/
def HasFlux (S : HalfSpaceLattice) (T : FusionTheory M) (B : T.Braiding) (P : Plaquette) (x : M)
    (ψ : EuclideanSpace ℂ (∀ y : plaquetteSites S P, Fin (localDim T y))) : Prop :=
  ∀ s, loopTerm S T B P s ψ = hopfChar B x s • ψ

/-- The plaquette term is the weighted sum of the strings. -/
theorem plaquetteTerm_eq_sum_loopTerm (P : Plaquette) :
    plaquetteTerm S T B P = ((∑ s : M, T.qdim s * T.qdim s : ℝ) : ℂ)⁻¹ •
      ∑ s : M, (T.qdim s : ℂ) • loopTerm S T B P s := by
  classical
  refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm ?_
  refine Matrix.ext fun c' c => ?_
  rw [plaquetteTerm_entries]
  simp only [map_smul, map_sum, loopTerm, StarAlgEquiv.symm_apply_apply, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.of_apply, smul_eq_mul, mul_ite, mul_zero]
  by_cases h : (∀ i, IsAdmissibleAt S T c' (visit S P i).node) ∧
      ∀ i, IsAdmissibleAt S T c (visit S P i).node
  · simp only [if_pos h, entries, PlaquetteCurves.plaquetteOp, map_smul, map_sum,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  · simp only [if_neg h, Finset.sum_const_zero, mul_zero]

/-- The image in the patch of a configuration admissible on the loop is admissible there. -/
theorem isAdmissibleAt_patchConfig (P : Plaquette)
    {c : ∀ x : plaquetteSites S P, Fin (localDim T x)} (i : Fin (loopLength S P))
    (hc : IsAdmissibleAt S T c (visit S P i).node) :
    T.IsAdmissibleAt (Patch.prism (visitOri S P)) (patchBranching S P).1 (patchConfig S T P c)
      (false, i) := by
  classical
  intro r hr hroot
  obtain ⟨j, hj, huniq⟩ := exists_root_slot (S := S) P i
  obtain rfl := huniq r hr hroot
  obtain ⟨s, hs, hs'⟩ := (isAdmissibleAt_iff_stateLabels P c i hj).1 hc
  refine ⟨s, hs', ?_⟩
  change Option.elim (patchConfig S T P c (Sum.inr (false, i))) _ _
  rw [patchConfig_vertex P c i hs]
  by_cases h : 1 < Fintype.card (T.V s.1 s.2.1 s.2.2.1)
  · rw [dif_pos h]
    rfl
  · rw [dif_neg h]
    have := Fintype.card_pos_iff.2 ⟨s.2.2.2⟩
    simp only [Option.elim]
    omega

open scoped Classical in
/-- **The string with the vacuum label is the identity** on the configurations admissible at the
nodes of the loop. -/
theorem loopTerm_one (P : Plaquette) :
    loopTerm S T B P T.one = Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun c =>
      if ∀ i, IsAdmissibleAt S T c (visit S P i).node then (1 : ℂ) else 0) := by
  refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm ?_
  rw [loopTerm, StarAlgEquiv.symm_apply_apply, StarAlgEquiv.symm_apply_apply]
  refine Matrix.ext fun c' c => ?_
  rw [Matrix.of_apply, loopOp_one_plaquetteLoop, Matrix.diagonal_apply]
  simp only [entries, StarAlgEquiv.symm_apply_apply, Matrix.diagonal_apply]
  by_cases h : (∀ i, IsAdmissibleAt S T c' (visit S P i).node) ∧
      ∀ i, IsAdmissibleAt S T c (visit S P i).node
  · rw [if_pos h]
    by_cases hcc : c' = c
    · subst hcc
      rw [if_pos rfl, if_pos rfl, if_pos h.1, if_pos]
      rintro ⟨v, i⟩ hv
      obtain rfl : v = false := (plaquetteVertices_plaquetteLoop P (v, i)).1 hv
      exact isAdmissibleAt_patchConfig P i (h.1 i)
    · rw [if_neg hcc, if_neg fun he => hcc (patchConfig_injOn P h.1 h.2 he)]
  · rw [if_neg h]
    split_ifs with hcc hc
    · exact absurd ⟨hc, hcc ▸ hc⟩ h
    all_goals rfl

/-- **Flux killing**: for a nondegenerate braiding the plaquette term keeps the trivial flux and
kills every other. -/
theorem plaquetteTerm_apply_of_hasFlux (hB : B.IsNondegenerate) {x : M}
    {ψ : EuclideanSpace ℂ (∀ y : plaquetteSites S P, Fin (localDim T y))}
    (h : HasFlux S T B P x ψ) :
    plaquetteTerm S T B P ψ = if x = T.one then ψ else 0 := by
  rw [plaquetteTerm_eq_sum_loopTerm]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, h _, smul_smul,
    ← Finset.sum_smul]
  rw [sum_qdim_mul_hopfChar B hB]
  split_ifs with hx
  · rw [inv_mul_cancel₀, one_smul]
    exact_mod_cast (Finset.sum_pos (fun s _ => mul_pos (T.qdim_pos s) (T.qdim_pos s))
      ⟨T.one, Finset.mem_univ _⟩).ne'
  · rw [mul_zero, zero_smul]

/-- The value of a loop linked with a strand, as a ratio of S-matrix entries. -/
theorem hopfChar_eq_normalizedSMatrix (B : T.Braiding) (x s : M) :
    hopfChar B x s = ((Real.sqrt (∑ a, T.qdim a * T.qdim a) / T.qdim x : ℝ) : ℂ) *
      normalizedSMatrix B x s := by
  have hD : ((Real.sqrt (∑ a, T.qdim a * T.qdim a) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2
      (Finset.sum_pos (fun a _ => mul_pos (T.qdim_pos a) (T.qdim_pos a))
        ⟨T.one, Finset.mem_univ _⟩))
  rw [hopfChar, normalizedSMatrix, Complex.ofReal_div, div_mul_eq_mul_div, ← mul_assoc,
    mul_inv_cancel₀ hD, one_mul, div_eq_inv_mul]
  simp only [monodromyPhase, mul_div_assoc]

/-- The values of linked semion loops. -/
theorem hopfChar_semion (s : ℤˣ) :
    hopfChar (signBraiding true) (-1) s = if s = -1 then -1 else 1 := by
  rw [hopfChar, Fintype.sum_eq_single (-1 * s) fun c hc => by
    rw [card_V_sign, if_neg (Ne.symm hc)]; simp]
  simp only [card_V_sign, qdim_signTheory, monodromyPhase, topologicalSpin_signBraiding]
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    simp [signPhase, semionPhase, div_eq_mul_inv]

/-- What the plaquette term takes away from a configuration admissible on the loop has semion
flux. -/
theorem hasFlux_semion (S : HalfSpaceLattice) (P : Plaquette)
    {c : ∀ y : plaquetteSites S P, Fin (localDim (signTheory true) y)}
    (hc : ∀ i, IsAdmissibleAt S (signTheory true) c (visit S P i).node) :
    HasFlux S (signTheory true) (signBraiding true) P (-1)
      (EuclideanSpace.single c 1 -
        plaquetteTerm S (signTheory true) (signBraiding true) P (EuclideanSpace.single c 1)) := by
  classical
  set A := loopTerm S (signTheory true) (signBraiding true) P 1 with hA
  set W := loopTerm S (signTheory true) (signBraiding true) P (-1)
  set Pr := plaquetteTerm S (signTheory true) (signBraiding true) P with hPr
  have hP : Pr = (2 : ℂ)⁻¹ • (A + W) := by
    rw [hPr, plaquetteTerm_eq_sum_loopTerm]
    simp only [qdim_signTheory, mul_one, Complex.ofReal_one, one_smul]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_units_int,
      show (Finset.univ : Finset ℤˣ) = {1, -1} by decide, Finset.sum_pair (by decide)]
    norm_num
    rfl
  have hidem : ∀ v, Pr (Pr v) = Pr v := fun v =>
    DFunLike.congr_fun (isStarProjection_plaquetteTerm S (signTheory true) (signBraiding true) P).1 v
  have hcols : ∀ v : EuclideanSpace ℂ (∀ y : plaquetteSites S P, Fin (localDim (signTheory true) y)),
      (∀ a, ¬(∀ i, IsAdmissibleAt S (signTheory true) a (visit S P i).node) → v a = 0) →
        A v = v := fun v hv => by
    rw [hA, show (1 : ℤˣ) = (signTheory true).one from rfl, loopTerm_one]
    refine PiLp.ext fun a => ?_
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
    split_ifs with ha
    · exact one_mul _
    · rw [zero_mul, show v.ofLp a = 0 from hv a ha]
  have hAc : A (EuclideanSpace.single c 1) = EuclideanSpace.single c 1 :=
    hcols _ fun a ha => by
      rw [PiLp.single_apply, if_neg]
      rintro rfl
      exact ha hc
  have hAP : A (Pr (EuclideanSpace.single c 1)) = Pr (EuclideanSpace.single c 1) :=
    hcols _ fun a ha => by
      refine (entry_eq_symm_apply _ _ _).trans ?_
      rw [hPr, plaquetteTerm_entries, if_neg fun h => ha h.1]
  have hWv : ∀ v, W v = (2 : ℂ) • Pr v - A v := fun v => by
    rw [hP, smul_apply, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, add_apply]
    abel
  intro s
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [hopfChar_semion, if_neg (by decide), one_smul]
    change A _ = _
    rw [map_sub, hAc, hAP]
  · rw [hopfChar_semion, if_pos rfl]
    change W _ = _
    rw [map_sub W, hWv, hWv, hidem, hAc, hAP]
    module

/-- **Semion flux exists** through the square of the boundary plane, and its term kills it. -/
theorem exists_hasFlux_semion :
    ∃ ψ, HasFlux exampleLattice (signTheory true) (signBraiding true) ((0, 0, 0), 2) (-1) ψ ∧
      ψ ≠ 0 := by
  have hc : IsClosedAround (fun _ => 1) fun _ => 1 := by decide +kernel
  have hc' : IsClosedAround (fun _ => -1) fun _ => 1 := by decide +kernel
  refine ⟨_, hasFlux_semion exampleLattice _ fun i => isAdmissibleAt_around hc i, fun h => ?_⟩
  have h₂ := surface_plaquetteOp.2.1
  beta_reduce at h₂
  have h' := congrArg (fun v => v.ofLp
    (semionConfig (aroundSquare (fun _ => -1) fun _ => 1) (plaquetteSites exampleLattice
      ((0, 0, 0), 2)))) h
  simp only [PiLp.sub_apply, PiLp.zero_apply] at h'
  rw [plaquetteTerm_semion_entry (fun _ => 1) (fun _ => -1) (fun _ => 1) hc hc',
    h₂, PiLp.single_apply, if_neg] at h'
  · norm_num [map_ofNat] at h'
  intro e
  have he := congrArg (fun c => flowLabel exampleLattice (signTheory true) c
    (endEdge (visit exampleLattice ((0, 0, 0), 2) (Fin.cast loopLength_surface.symm 0)).node
      (visit exampleLattice ((0, 0, 0), 2) (Fin.cast loopLength_surface.symm 0)).forth)) e
  simp only [(flowLabel_around hc _).1, (flowLabel_around hc' _).1] at he
  exact absurd he (by decide)

end HigherFusion.WalkerWang
