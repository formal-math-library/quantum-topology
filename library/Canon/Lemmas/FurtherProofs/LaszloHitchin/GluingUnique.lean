/-
A word of loops glues one irreducible bundle.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Bracket
import Canon.Lemmas.FurtherProofs.LaszloLoops.Gluings
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Line.VectorFunctions
import Canon.Lemmas.FurtherProofs.LaszloRoute.Modifications
import Canon.Lemmas.FurtherProofs.LaszloTransport.Markings
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Heisenberg.Endomorphism

/-!
# Bundles made by words with one loop

Two irreducible flat bundles that are made from one bundle by words with the same loop are
isomorphic: the quotient of the matrices of the modifications has no poles and unitary multipliers
on both sides, so that it is constant by the maximum principle.

## Main results

* `LaszloHitchin.exists_eq_const`: functions of invariant length on the conjugate curve.
* `LaszloHitchin.exists_eq_mul_of_isModificationData`,
  `LaszloHitchin.exists_eq_mul_of_isGluingData`: two modifications by words with one loop.
* `LaszloHitchin.toModuli_eq_of_isModificationData`, `LaszloHitchin.toModuli_eq_of_glues`: the class
  of the bundle.
-/

open Complex Set Filter Topology FlatConnection
open UpperHalfPlane (upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge FurtherTheory.Faithful QuantumRep.SUn LaszloRoute
open FurtherProofs.LaszloSection
open scoped MatrixGroups UpperHalfPlane

noncomputable section

namespace LaszloHitchin

variable {g N : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- **The maximum principle on the conjugate curve**: a vector of functions that are holomorphic off
the orbit of the marked point, whose length is invariant and which extends over the marked point, is
constant. -/
theorem exists_eq_const (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) {J : Type*} [Fintype J]
    {m : ℂ → J → ℂ} {b : ℂ → J → ℂ}
    (hm : ∀ j, IsHolomorphicOffOrbit (mirrorMarking h) fun z => m z j)
    (hn : ∀ (x : Fin g × Fin 2) (z : ℍ), (z : ℂ) ∉ markedOrbit (mirrorMarking h) →
      ∑ j, ‖m ((markedGenerator (mirrorMarking h) x • z : ℍ) : ℂ) j‖ ^ 2 = ∑ j, ‖m z j‖ ^ 2)
    (hb : ContinuousAt b 0) (hmb : ∀ᶠ s in 𝓝[≠] (0 : ℂ), m (I + s) = b s) :
    ∃ c : J → ℂ, (∀ z : ℂ, 0 < z.im → z ∉ markedOrbit (mirrorMarking h) → m z = c) ∧
      ∀ᶠ s in 𝓝 0, b s = c := by
  have hι := isProperCocompact_mirrorHom hg hh
  have hS := offMarked_mirrorHom hg hh
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hd : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (mirrorHom h γ) z ≠ I) →
      ∀ j, DifferentiableAt ℂ (fun w => m w j) z := fun z hz hz' j => by
    have h1 : DifferentiableOn ℂ (fun w => m w j) (offMarked (mirrorHom h)) := hS ▸ hm j
    exact h1.differentiableAt ((isOpen_offMarked hι).mem_nhds ⟨hz, hz'⟩)
  have hF : ∀ γ, ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (mirrorHom h γ) z ≠ I) →
      ∑ j, ‖m (moebius (mirrorHom h γ) z) j‖ ^ 2 = ∑ j, ‖m z j‖ ^ 2 := fun γ z hz hz' => by
    obtain ⟨y, rfl⟩ := LaszloVacuum.surjective_toSurfaceGroup γ
    have h1 : z ∈ offMarked (mirrorHom h) := ⟨hz, hz'⟩
    rw [hS] at h1
    rw [LaszloVacuum.mirrorHom_toSurfaceGroup hg hh]
    have h2 := LaszloTransport.apply_smul_eq_smul (h := mirrorMarking h) (G := ℝˣ) 1
      (F := fun z => ∑ j, ‖m z j‖ ^ 2) (fun x z hz => (hn x z hz).trans (one_smul _ _).symm) y
      ⟨z, hz⟩ h1.2
    rw [← moebius_coe] at h2
    exact h2.trans (one_smul _ _)
  obtain ⟨c, hc, hc'⟩ := LaszloRigidity.exists_eq_const_off_orbit hι hI hd hF hb hmb
  refine ⟨c, fun z hz hz' => ?_, hc'⟩
  have h1 : z ∈ offMarked (mirrorHom h) := hS ▸ ⟨hz, hz'⟩
  exact hc z h1.1 h1.2

/-- The length of a matrix as a trace. -/
theorem sum_norm_sq_eq_trace (M : Matrix (Fin N) (Fin N) ℂ) :
    ((∑ p : Fin N × Fin N, ‖M p.1 p.2‖ ^ 2 : ℝ) : ℂ) = (star M * M).trace := by
  rw [← inner_toVec, inner_self_eq_norm_sq_to_K]
  exact (congrArg ofReal (EuclideanSpace.norm_sq_eq (toVec M)).symm).trans (ofReal_pow _ _)

/-- The products with unitary matrices preserve the length. -/
theorem sum_norm_sq_mul_mul {U V : Matrix (Fin N) (Fin N) ℂ} (hU : star U * U = 1)
    (hV : V * star V = 1) (M : Matrix (Fin N) (Fin N) ℂ) :
    ∑ p : Fin N × Fin N, ‖(U * M * V) p.1 p.2‖ ^ 2 = ∑ p : Fin N × Fin N, ‖M p.1 p.2‖ ^ 2 := by
  refine Complex.ofReal_injective ?_
  rw [sum_norm_sq_eq_trace, sum_norm_sq_eq_trace, star_mul, star_mul, mul_assoc, mul_assoc U,
    mul_assoc (star M), ← mul_assoc (star U), hU, one_mul, Matrix.trace_mul_comm, mul_assoc,
    mul_assoc M, hV, mul_one]

variable {d : ZMod N} {ρ ρ' : IrreducibleRep g N d} {w w' : List (RootFactor N)} {r r' : ℝ}
  {U : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ} {A B A' B' : ℂ → Matrix (Fin N) (Fin N) ℂ}
  {u : Matrix (Fin N) (Fin N) ℂ}

/-- The homomorphisms of determinant one between irreducible representations are unitary. -/
theorem mem_specialUnitaryGroup_of_intertwines (hu : u.det = 1)
    (h : ∀ x, values (tuple ρ') x * u = u * values (tuple ρ) x) :
    u ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
  have hR : ∀ (ρ : IrreducibleRep g N d) x,
      star (values (tuple ρ) x) * values (tuple ρ) x = 1 := fun ρ x => star_mul_self_special _
  have hR' : ∀ (ρ : IrreducibleRep g N d) x,
      values (tuple ρ) x * star (values (tuple ρ) x) = 1 := fun ρ x => mul_eq_one_comm.1 (hR ρ x)
  obtain ⟨μ, hμ⟩ := exists_eq_smul_one (isIrreducible_tuple ρ) (Y := star u * u) fun x => by
    change values (tuple ρ) x * (star u * u) = star u * u * values (tuple ρ) x
    have h1 : values (tuple ρ) x * star u = star u * values (tuple ρ') x := by
      have h2 := congrArg star (h x)
      rw [star_mul, star_mul] at h2
      rw [← mul_one (_ * star u), ← hR ρ' x, mul_assoc, ← mul_assoc (star u), h2, ← mul_assoc,
        ← mul_assoc, hR', one_mul]
    rw [← mul_assoc, h1, mul_assoc, h x, mul_assoc]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 ρ.2.1.ne'
  set t : ℝ := (∑ p : Fin N × Fin N, ‖u p.1 p.2‖ ^ 2) / N with ht
  have hμt : μ = t := by
    have h1 := sum_norm_sq_eq_trace u
    rw [hμ, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at h1
    rw [ht, ofReal_div, h1, ofReal_natCast, mul_div_cancel_right₀ _ hN]
  have h1 : t ^ N = 1 := by
    have h2 := congrArg Matrix.det hμ
    rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, hu, star_one,
      one_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, hμt] at h2
    exact_mod_cast h2.symm
  have h2 : t = 1 := (pow_eq_one_iff_of_nonneg (by positivity) ρ.2.1.ne').1 h1
  rw [hμt, h2, ofReal_one, one_smul] at hμ
  exact Matrix.mem_specialUnitaryGroup_iff.2 ⟨Matrix.mem_unitaryGroup_iff'.2 hμ, hu⟩

/-- **Two modifications of one bundle by words with one loop** differ by a unitary matrix, if the
new bundles are irreducible. -/
theorem exists_eq_mul_of_isModificationData (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hr : 0 < r)
    (hr' : 0 < r') (hw : ∀ s, s ≠ 0 → loopMatrix w s = loopMatrix w' s)
    (hAB : IsModificationData (mirrorMarking h) U (values (tuple ρ)) w r A B)
    (hAB' : IsModificationData (mirrorMarking h) U (values (tuple ρ')) w' r' A' B') :
    ∃ u ∈ Matrix.specialUnitaryGroup (Fin N) ℂ,
      (∀ x, values (tuple ρ') x * u = u * values (tuple ρ) x) ∧
      (∀ z : ℂ, 0 < z.im → z ∉ markedOrbit (mirrorMarking h) → A' z = u * A z) ∧
      ∀ᶠ s in 𝓝 0, B' s = u * B s := by
  have hadj : ∀ {A : Matrix (Fin N) (Fin N) ℂ}, A.det = 1 →
      A.adjugate * A = 1 ∧ A * A.adjugate = 1 := fun h => by
    rw [Matrix.adjugate_mul, Matrix.mul_adjugate, h, one_smul]
    exact ⟨rfl, rfl⟩
  have hdm : ∀ {S : Set ℂ} {A A' : ℂ → Matrix (Fin N) (Fin N) ℂ},
      (∀ i j, DifferentiableOn ℂ (fun z => A z i j) S) →
      (∀ i j, DifferentiableOn ℂ (fun z => A' z i j) S) →
        ∀ p : Fin N × Fin N, DifferentiableOn ℂ (fun z => (A' z * (A z).adjugate) p.1 p.2) S :=
    fun hA hA' p => by
      simp only [Matrix.mul_apply]
      exact DifferentiableOn.fun_sum fun k _ =>
        (hA' p.1 k).fun_mul (LaszloLoops.differentiableOn_adjugate hA k p.2)
  have hR : ∀ (ρ : IrreducibleRep g N d) x, star (values (tuple ρ) x) * values (tuple ρ) x = 1 :=
    fun ρ x => star_mul_self_special _
  obtain ⟨X, _, _, P, _, _, _, hP⟩ := LaszloLoops.exists_isUniformisation_mirrorMarking hg hh
  have hO := hP.eventually_notMem_markedOrbit
  have hm : ∀ (x : Fin g × Fin 2) {z : ℍ}, (z : ℂ) ∉ markedOrbit (mirrorMarking h) →
      ((markedGenerator (mirrorMarking h) x • z : ℍ) : ℂ) ∉ markedOrbit (mirrorMarking h) :=
    fun x z hz hm =>
      hz ((LaszloLoops.smul_mem_markedOrbit_iff _ (PresentedGroup.of (some x)) z).1 hm)
  have h1 : ∀ (x : Fin g × Fin 2) (z : ℍ), (z : ℂ) ∉ markedOrbit (mirrorMarking h) →
      ∑ p : Fin N × Fin N, ‖(A' ((markedGenerator (mirrorMarking h) x • z : ℍ) : ℂ) *
        (A ((markedGenerator (mirrorMarking h) x • z : ℍ) : ℂ)).adjugate) p.1 p.2‖ ^ 2 =
          ∑ p : Fin N × Fin N, ‖(A' z * (A z).adjugate) p.1 p.2‖ ^ 2 := fun x z hz => by
    have h3 : (A ((markedGenerator (mirrorMarking h) x • z : ℍ) : ℂ)).adjugate =
        U x * ((A z).adjugate * star (values (tuple ρ) x)) := by
      refine left_inv_eq_right_inv (hadj (hAB.det_eq_one _ (hm x hz))).1 ?_
      rw [← mul_assoc, hAB.map_generator x z hz, mul_assoc, ← mul_assoc (A z),
        (hadj (hAB.det_eq_one z hz)).2, one_mul, mul_eq_one_comm.1 (hR ρ x)]
    rw [h3, ← mul_assoc, hAB'.map_generator x z hz, mul_assoc, ← mul_assoc (A' z), ← mul_assoc]
    exact sum_norm_sq_mul_mul (hR ρ' x) (by rw [star_star, hR]) _
  obtain ⟨c, hc, hc'⟩ := exists_eq_const hg hh
    (m := fun z (p : Fin N × Fin N) => (A' z * (A z).adjugate) p.1 p.2)
    (b := fun s p => (B' s * (B s).adjugate) p.1 p.2)
    (hdm hAB.isHolomorphicOffOrbit hAB'.isHolomorphicOffOrbit) h1
    (continuousAt_pi.2 fun p => ((hdm (S := Metric.ball 0 (min r r'))
      (fun i j => (hAB.differentiableOn_disc i j).mono (Metric.ball_subset_ball (min_le_left _ _)))
      (fun i j => (hAB'.differentiableOn_disc i j).mono (Metric.ball_subset_ball
        (min_le_right _ _))) p).differentiableAt
          (Metric.ball_mem_nhds 0 (lt_min hr hr'))).continuousAt) (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr),
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr')] with s hs0 hsr hsr'
      funext p
      rw [hAB.eq_mul s hsr hs0, hAB'.eq_mul s hsr' hs0, Matrix.adjugate_mul_distrib, ← hw s hs0,
        mul_assoc, ← mul_assoc (loopMatrix w s), (hadj (LaszloLoops.det_loopMatrix w s)).2,
        one_mul])
  set u : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => c (i, j) with hu
  have h2 : ∀ z : ℂ, 0 < z.im → z ∉ markedOrbit (mirrorMarking h) → A' z = u * A z :=
    fun z hz hz' => by
      have h3 : A' z * (A z).adjugate = u := Matrix.ext fun i j => congrFun (hc z hz hz') (i, j)
      rw [← h3, mul_assoc, (hadj (hAB.det_eq_one ⟨z, hz⟩ hz')).1, mul_one]
  obtain ⟨s, hs, hs'⟩ := hO.exists
  have hdet := hAB.det_eq_one ⟨I + s, hs⟩ hs'
  have h3 : ∀ x, values (tuple ρ') x * u = u * values (tuple ρ) x := fun x => by
    have h4 := congrArg (· * U x) (h2 _ (markedGenerator (mirrorMarking h) x •
      (⟨I + s, hs⟩ : ℍ)).im_pos (hm x hs'))
    beta_reduce at h4
    rw [mul_assoc, hAB.map_generator x _ hs', hAB'.map_generator x _ hs', h2 _ hs hs', ← mul_assoc,
      ← mul_assoc] at h4
    have h5 := congrArg (· * (A (I + s)).adjugate) h4
    simpa only [mul_assoc, (hadj hdet).2, mul_one] using h5
  refine ⟨u, mem_specialUnitaryGroup_of_intertwines ?_ h3, h3, h2, ?_⟩
  · have h4 := congrArg Matrix.det (h2 _ hs hs')
    rwa [Matrix.det_mul, hdet, mul_one, hAB'.det_eq_one ⟨I + s, hs⟩ hs', eq_comm] at h4
  · filter_upwards [hc', Metric.ball_mem_nhds 0 hr] with s hs hsr
    have h4 : B' s * (B s).adjugate = u := Matrix.ext fun i j => congrFun hs (i, j)
    rw [← h4, mul_assoc, (hadj (hAB.det_disc s hsr)).1, mul_one]

/-- **The class of the new bundle** depends on the loop of the word only. -/
theorem toModuli_eq_of_isModificationData (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hr : 0 < r)
    (hr' : 0 < r') (hw : ∀ s, s ≠ 0 → loopMatrix w s = loopMatrix w' s)
    (hAB : IsModificationData (mirrorMarking h) U (values (tuple ρ)) w r A B)
    (hAB' : IsModificationData (mirrorMarking h) U (values (tuple ρ')) w' r' A' B') :
    ρ.toModuli = ρ'.toModuli := by
  obtain ⟨u, hu, h1, -⟩ := exists_eq_mul_of_isModificationData hg hh hr hr' hw hAB hAB'
  refine toModuli_eq_iff_tuple.2 ⟨⟨u, hu⟩, funext fun x => ?_⟩
  exact mul_inv_eq_iff_eq_mul.2 (Subtype.ext (h1 x).symm)

section Gluing

variable {ρ ρ' : IrreducibleRep g N 0}

/-- **Two gluings of irreducible bundles by words with one loop** differ by a unitary matrix. -/
theorem exists_eq_mul_of_isGluingData (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hr : 0 < r)
    (hr' : 0 < r') (hw : ∀ s, s ≠ 0 → loopMatrix w s = loopMatrix w' s)
    (hAB : IsGluingData (mirrorMarking h) (Rep.value ρ.1) w r A B)
    (hAB' : IsGluingData (mirrorMarking h) (Rep.value ρ'.1) w' r' A' B') :
    ∃ u ∈ Matrix.specialUnitaryGroup (Fin N) ℂ, (∀ x, Rep.value ρ'.1 x * u = u * Rep.value ρ.1 x) ∧
      (∀ z : ℂ, 0 < z.im → z ∉ markedOrbit (mirrorMarking h) → A' z = u * A z) ∧
      ∀ᶠ s in 𝓝 0, B' s = u * B s :=
  exists_eq_mul_of_isModificationData hg hh hr hr' hw (isModificationData_one.2 hAB)
    (isModificationData_one.2 hAB')

/-- **The class of the bundle** depends on the loop of the word only. -/
theorem toModuli_eq_of_glues (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hw : ∀ s, s ≠ 0 → loopMatrix w s = loopMatrix w' s) (hρ : Glues h ρ.1 w)
    (hρ' : Glues h ρ'.1 w') : ρ.toModuli = ρ'.toModuli := by
  obtain ⟨r, hr, A, B, hAB⟩ := LaszloLoops.exists_isGluingData hg hh hρ
  obtain ⟨r', hr', A', B', hAB'⟩ := LaszloLoops.exists_isGluingData hg hh hρ'
  exact toModuli_eq_of_isModificationData hg hh hr hr' hw (isModificationData_one.2 hAB)
    (isModificationData_one.2 hAB')

end Gluing

end LaszloHitchin

end
