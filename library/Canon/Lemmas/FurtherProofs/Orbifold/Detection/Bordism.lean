/-
Cylinder functions on the ends of a bordism of orbifolds detect all obstructions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.EarlyTimes
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.EndAdjoint
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.EndContinuation
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Instantons
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.SolutionLines

/-!
# Detection over bordisms of orbifolds

Some ends of a connected four-orbifold have the same slice.  The equation of anti-self-duality has
perturbations of the slices on the ends as its terms.  Vary the perturbation of the common slice by
cylinder functions which vanish near the critical connections.  An obstruction at a solution with
limits which is orthogonal to all these variations is zero: its restrictions to the slices vanish at
one time on one end, so they vanish on this end, and everywhere by unique continuation.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.eq_zero_of_isObstruction`: detection.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory TopologicalSpace
open InstantonFloer.Closed (CylinderData OrientedFrame Form)
open FurtherProofs.InstantonKnot (headForm)
open FurtherProofs.InstantonKnot.QuaternionBundle (conjForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

open OrbifoldSpace RegularPart

variable {N₀ : SliceDatum (𝓡 3)} [ConnectedSpace N₀.Slice]
  {U : Opens (RegularPart (𝓡 3) N₀.Slice)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {A₀ : Form U} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ κ₁ : Type*} [Fintype κ] [Finite κ₁]
  {N₁ : κ₁ → SliceDatum (𝓡 3)} [∀ k, ConnectedSpace (N₁ k).Slice] {ε : κ → ℝ} {ε₁ : κ₁ → ℝ}
  {W : F.Ends (Sum.elim (fun _ : κ => N₀) N₁) (Sum.elim ε ε₁)} {φ : ℝ → ℝ} {P : Perturbation F}
  {A ψ : M → FormSpace}

/-- Detection in a gauge without component in the direction of the time on the ends. -/
private theorem eq_zero_of_isObstruction_zero [Nonempty κ] (h : N₀.bundle.IsPart e A₀)
    (hS : N₀.term.IsRegular) (hS' : N₀.term.IsOblique) (hN₁ : ∀ k, (N₁ k).term.IsRegular)
    (hε : Function.Injective ε) (hφ : IsEndCutoff φ)
    (hP : W.HasTerms φ (fun k => (Sum.elim (fun _ : κ => N₀) N₁ k).term) P)
    {x : ∀ k, (Sum.elim (fun _ : κ => N₀) N₁ k).CriticalClass} (hx : A ∈ W.withLimits x)
    (hA : F.IsSolution P.toFun A)
    (hA0 : ∀ k t y, 1 / 4 ≤ Sum.elim ε ε₁ k * t → A ((W.endAt k).map (t, y)) 0 = 0)
    (hψ : P.IsObstruction A ψ)
    (h0 : ∀ (D : CylinderData U) (R : SliceTerm N₀.bundle) (Q : Perturbation F),
      N₀.term.IsDirection R →
      (∀ b, N₀.bundle.IsConnection b → R.function b = D.eval e (A₀ + onPart U b)) →
      W.HasTerms φ (Sum.rec (fun _ => R) fun _ => 0) Q →
        ∫ y, ⟪ψ y, Q.toFun A y⟫ ∂T.volume = 0) : ψ = 0 := by
  have := Fintype.ofFinite κ₁
  have hN : ∀ k, (Sum.elim (fun _ : κ => N₀) N₁ k).term.IsRegular := Sum.rec (fun _ => hS) hN₁
  have hc : ∀ k, ConnectedSpace (Sum.elim (fun _ : κ => N₀) N₁ k).Slice :=
    Sum.rec (fun _ => ‹ConnectedSpace N₀.Slice›) ‹∀ k, ConnectedSpace (N₁ k).Slice›
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  have hP' (k) : ∃ R, (W.toEnd k).IsSliceTermAfter P.toFun R := ⟨1, fun B hB t y ht =>
    (hP.isWeightedTerm k B hB t (one_pos.trans ht) y).trans
      ((congrArg (· • _) (hφ.eq_one _ ht.le)).trans (one_smul ℝ _))⟩
  have : Nonempty ((W.endAt (.inl k₀)).toEnd (W.sign_mul_self _)).toEnd.Slice :=
    inferInstanceAs (Nonempty N₀.Slice)
  have hψ0 := apply_zero_eq_zero hN hx hA hP' hψ fun V hV hne =>
    W.isEndSystem.exists_lt_of_isClopen (.inl k₀) 0 hV hne
  have hφ0 (t : ℝ) (ht : t ≤ 1 / 4) : φ t = 0 := hφ.eq_zero t (ht.trans (by norm_num))
  choose a ha using fun k => exists_isPathAt_of_isConnection hA.isConnection (hA0 k)
  choose w hw using fun k => exists_isPathAt_of_values (W := W) (k := k) hψ.isSmooth hψ.re_eq_zero
    fun t y _ => hψ0 _
  choose b hb using fun k => (ha k).exists_isEndLine (hN k) hφ.eq_one hA (hP.isWeightedTerm k) hx
  obtain ⟨Γ, hΓ, hΓS, hΓc⟩ := hS.exists_finite_isCritical
  have hPs : W.IsSymmetricAfter P (1 / 2) := hP.isSymmetricAfter fun t ht => hφ.eq_zero t ht.le
  have hH : N₀.term.IsHiddenOnEnds e A₀ φ ε (fun k => a (.inl k)) (fun k => w (.inl k))
      (fun k => b (.inl k)) (Γ ∪ range fun k => b (.inl k)) := by
    have h1 (k : κ) {t : ℝ} (ht : 1 / 4 < ε k * t) := (ha (.inl k)).hasDerivAt (hw _)
      hA.isConnection hPs one_half_pos (O := {t | 1 / 4 < ε k * t})
        (fun B hB t (ht : 1 / 4 < ε k * t) =>
          hP.isWeightedTerm (.inl k) B hB t (lt_trans (by norm_num) ht)) (fun _ ht => ht) hψ
          (isOpen_lt continuous_const (continuous_const_mul _))
            (hφ.contDiff.comp (contDiff_const.mul contDiff_id)) ht
    refine ⟨hφ, fun k => W.sign_mul_self (.inl k), hε, fun k => hb (.inl k),
      fun k => (hw (.inl k)).isConnectionPath, fun k t y ht => (h1 k ht).2 y,
      fun k t ht => (h1 k ht).1, fun k R => (hw (.inl k)).exists_integral_le hψ.memLp R,
      fun k t ht f hf hf' hf0 => (hb (.inl k)).eq_zero_of_covForm hS hφ.abs_le
        (W.sign_mul_self (.inl k)) ht hf hf' hf0, hΓ.union (finite_range _),
      fun k => .inr (mem_range_self k), ?_, fun D hD => ?_⟩
    · rintro γ (hγ | ⟨k, rfl⟩)
      exacts [hΓS γ hγ, (hb (.inl k)).isCritical]
    obtain ⟨R, ⟨hR, -⟩, hRD⟩ := h.exists_sliceTerm D
    have hR' := SliceTerm.isDirection_of_function_eq_zero hΓ hΓc hR fun γ hγ => by
      obtain ⟨η, hη, h2⟩ := hD γ (.inl hγ)
      exact ⟨η, hη, fun b hb hbγ => (hRD b hb).trans (h2 b hb hbγ)⟩
    obtain ⟨Q, hQ, -⟩ := W.exists_hasTerms hφ.contDiff (δ := 1 / 2) (r := 1) (by norm_num)
      (fun t ht => hφ.eq_zero t ht.le) (fun t ht => hφ.eq_one t ht.le)
        (Sum.rec (fun _ => R) fun _ => 0)
    have h2 := hQ.integral_inner hA.isConnection hψ.isSmooth ha hw hφ0 (Sum.rec (fun k => by
      obtain ⟨r, hr, h3⟩ := hR'.exists_toFun_eq_zero
      obtain ⟨R₁, hR₁⟩ := (hb (.inl k)).exists_norm_sub_le r hr
      exact ⟨R₁, fun t ht => smul_eq_zero_of_right _ (h3 _ _ (hb (.inl k)).isCritical
        ((ha (.inl k)).isConnectionPath.isConnection t) (hR₁ t ht))⟩)
          fun k => ⟨0, fun t _ => smul_eq_zero_of_right _ rfl⟩)
    rw [h0 D R Q hR' hRD hQ, Fintype.sum_sum_type] at h2
    refine (Finset.sum_congr rfl fun k _ => integral_congr_ae (.of_forall fun t =>
      SliceTerm.deriv_eval_eq hRD ((ha (.inl k)).isConnectionPath.isConnection t)
        (((hw (.inl k)).isConnectionPath.isConnection t).const_smul _))).trans
          ((add_zero _).symm.trans ((congrArg _ ?_).trans h2.symm))
    refine (Finset.sum_eq_zero fun k _ => integral_eq_zero_of_ae (.of_forall fun t =>
      integral_eq_zero_of_ae (.of_forall fun y => ?_))).symm
    exact inner_zero_left _
  obtain ⟨t₀, ht₀, hwt⟩ := hH.exists_eq_zero h (k := k₀) hS'
  have h1 := SliceTerm.eqOn_zero_of_adjoint (S := N₀.term) (φ := fun t => φ (ε k₀ * t))
    ((convex_Ioi (1 / 4 : ℝ)).linear_preimage (LinearMap.mul ℝ ℝ (ε k₀))).ordConnected
      (ha (.inl k₀)).isConnectionPath (hw (.inl k₀)).isConnectionPath (fun t _ => hφ.abs_le _)
        (fun t ht x => hH.hasDerivAt k₀ t x ht) (lt_trans (by norm_num) ht₀) hwt
  have h2 : ε k₀ * ε k₀ = 1 := W.sign_mul_self (.inl k₀)
  refine hPs.eq_zero_of_forall_exists hN hx hA hP' hψ one_half_pos fun V hV hne =>
    ⟨.inl k₀, ε k₀ * (3 / 4) - 1 / 4, ε k₀ * (3 / 4) + 1 / 4, by linarith, fun t ht => ?_⟩
  have h3 : 1 / 4 < ε k₀ * t := by
    rcases mul_self_eq_one_iff.1 h2 with h3 | h3 <;> rw [h3] at ht ⊢ <;> linarith [ht.1, ht.2]
  refine ⟨lt_trans (by norm_num) h3, fun y => ⟨hV.eq_univ hne ▸ mem_univ _, ?_⟩⟩
  rw [(hw (.inl k₀)).apply_map t y h3.le, h1 t h3]
  exact map_zero (headForm 3 ℍ[ℝ])

/-- **Detection on the ends of a bordism.**  Let the ends `k : κ` have the same slice, with a
regular and oblique perturbation, and let the term of the equation be `φ` times the perturbations of
the slices on the ends and zero off them.  Then the cylinder functions on the common slice which
vanish near the critical connections detect all obstructions. -/
theorem eq_zero_of_isObstruction [Nonempty κ] (h : N₀.bundle.IsPart e A₀)
    (hS : N₀.term.IsRegular) (hS' : N₀.term.IsOblique) (hN₁ : ∀ k, (N₁ k).term.IsRegular)
    (hε : Function.Injective ε) (hφ : IsEndCutoff φ)
    (hP : W.HasTerms φ (fun k => (Sum.elim (fun _ : κ => N₀) N₁ k).term) P)
    {x : ∀ k, (Sum.elim (fun _ : κ => N₀) N₁ k).CriticalClass} (hx : A ∈ W.withLimits x)
    (hA : F.IsSolution P.toFun A) (hψ : P.IsObstruction A ψ)
    (h0 : ∀ (D : CylinderData U) (R : SliceTerm N₀.bundle) (Q : Perturbation F),
      N₀.term.IsDirection R →
      (∀ b, N₀.bundle.IsConnection b → R.function b = D.eval e (A₀ + onPart U b)) →
      W.HasTerms φ (Sum.rec (fun _ => R) fun _ => 0) Q →
        ∫ y, ⟪ψ y, Q.toFun A y⟫ ∂T.volume = 0) : ψ = 0 := by
  obtain ⟨g, hg, hg0⟩ := W.exists_gaugeTransform_zero hA.isConnection
  obtain ⟨A₁, R₁, h1, h2, h3⟩ := hx
  exact QuaternionBundle.eq_zero_of_conjForm hg (eq_zero_of_isObstruction_zero h hS hS' hN₁ hε hφ hP
    ⟨A₁, R₁, h1, h2.of_isGaugeEquivalent ⟨g, hg, rfl⟩, h3⟩
    (Perturbation.isSolution_gaugeTransform hA hg) hg0 (hψ.conjForm hA.isConnection hg)
    fun D R Q hR hRD hQ => (integral_congr_ae (.of_forall fun y =>
      Perturbation.inner_conjForm_toFun hA.isConnection hg y)).trans (h0 D R Q hR hRD hQ))

end FurtherProofs.Orbifold.QuaternionBundle.Ends
