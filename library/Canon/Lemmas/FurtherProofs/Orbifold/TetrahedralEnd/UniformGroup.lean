/-
The automorphisms of the bundle over quotients by three signs are a uniform group.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SimplyConnected
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Automorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.HiddenGroup
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.MovedLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Squares
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.UniformGroups
import Canon.Lemmas.FurtherProofs.Orbifold.TetrahedralEnd.Involution

/-!
# Automorphisms of the bundle over quotients by three signs

Up to gauge transformations the automorphisms of a bundle commute.  Over the quotient of a simply
connected manifold by three signs they join all flat connections.  So those which keep the class of
one flat connection keep all classes, and they are finitely many.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsEightfold.finite_automorphisms`: the automorphisms
  which keep the reference connection.
* `FurtherProofs.Orbifold.SliceDatum.isUniformGroup_of_isEightfold`: they are a uniform group.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- Only finitely many isometries of the quaternions commute with the conjugations by `i` and by
`j`. -/
private theorem finite_setOf_signTurn :
    {C : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] | ∀ a b q, C (signTurn a b q) = signTurn a b (C q)}.Finite := by
  let δ (k : Fin 4) : Fin 4 → ℝ := Pi.single k 1
  obtain ⟨e, he⟩ : ∃ e : Fin 4 → ℍ[ℝ], ∀ k, (e k).re = δ k 0 ∧ (e k).imI = δ k 1 ∧
      (e k).imJ = δ k 2 ∧ (e k).imK = δ k 3 :=
    ⟨fun k => ⟨_, _, _, _⟩, fun k => ⟨rfl, rfl, rfl, rfl⟩⟩
  have h0 (k : Fin 4) : ‖e k‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def']
    fin_cases k <;> simp [he, δ]
  have h1 (k : Fin 4) (a b : ℤˣ) : signTurn a b (e k) = e k ∨ signTurn a b (e k) = -e k := by
    obtain rfl | rfl := Int.units_eq_one_or a <;> obtain rfl | rfl := Int.units_eq_one_or b <;>
      fin_cases k <;> first
        | (left; ext <;> simp [he, δ, signTurn_apply]; done)
        | (right; ext <;> simp [he, δ, signTurn_apply])
  refine Set.Finite.of_injOn (f := fun C k => C (e k))
    (t := pi univ fun k => ({(e k)⁻¹, -(e k)⁻¹} : Set ℍ[ℝ])) (fun C hC k _ => ?_)
      (fun C _ C' _ h => ?_) (Set.Finite.pi fun k => Set.toFinite _)
  · have h2 : e k ≠ 0 := norm_ne_zero_iff.1 (by simp [h0])
    have h3 := eq_coe_re_of_signTurn (q := C (e k) * e k) fun a b => by
      rw [signTurn_map_mul, ← hC]
      obtain h3 | h3 := h1 k a b <;> simp [h3]
    have h4 := congrArg norm h3
    rw [norm_mul, LinearIsometryEquiv.norm_map, h0, one_mul, Quaternion.norm_coe] at h4
    rw [← eq_mul_inv_iff_mul_eq₀ h2] at h3
    obtain h5 | h5 := eq_or_eq_neg_of_abs_eq h4.symm
    · exact .inl (h3.trans (by simp [h5]))
    · exact .inr (h3.trans (by simp [h5]))
  · refine LinearIsometryEquiv.ext fun q => ?_
    have h2 : q = q.re • e 0 + q.imI • e 1 + q.imJ • e 2 + q.imK • e 3 := by ext <;> simp [he, δ]
    have h3 (k : Fin 4) : C (e k) = C' (e k) := congrFun h k
    rw [h2]
    simp only [map_add, map_smul, h3]

namespace QuaternionBundle.IsEightfold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {m : ℤˣ × ℤˣ × ℤˣ → Move I X} {t : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {v w : Cover I X}
  (h : F.IsEightfold m t v w)
include h

/-- At the vertex the automorphisms commute with the conjugations by `i` and by `j`. -/
private theorem signTurn_apply {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : U ∈ F.automorphisms) (a b : ℤˣ)
    (q : ℍ[ℝ]) : t (lift (proj v)) ((U (proj v)).symm ((t (lift (proj v))).symm (signTurn a b q))) =
      signTurn a b (t (lift (proj v)) ((U (proj v)).symm ((t (lift (proj v))).symm q))) := by
  obtain ⟨c, hc⟩ := hU
  obtain ⟨e, W, C, c', he⟩ := hc.exists_lift (x := proj v) trivial
  set l : Cover I X := lift (proj v)
  have h1 : ∀ᶠ y in 𝓝 l, y ∈ e.source ∧ e y = y := by
    filter_upwards [e.open_source.mem_nhds he.lift_mem_source,
      he.toIsLift.eventuallyEq_id he.derivMatrix_eq] with y h1 h2
    exact ⟨h1, h2⟩
  have h2 : move (m (1, a, b)) l = l := by
    obtain ⟨g, hg⟩ := h.exists_move (y := v) (z := l) (proj_lift _).symm
    rw [← hg, ← h.move_mul, mul_comm, h.move_mul, h.move_left]
  let D (z : Cover I X) (q : ℍ[ℝ]) : ℍ[ℝ] := t z ((W z).symm ((t (e z)).symm q))
  have h3 (q : ℍ[ℝ]) : ContinuousAt (D · q) l :=
    h.continuousAt (he.isBundleMap.isSmoothAt_comp he.lift_mem_source (h.isParallelAt q _).1)
  have h4 := eq_of_eventually_regular (f := fun z => D (move (m (1, a, b)) z) (signTurn a b q))
    (g := fun z => signTurn a b (D z q)) (u := l) (ContinuousAt.comp (f := move (m (1, a, b)))
      (g := (D · (signTurn a b q))) (by
        rw [h2]
        exact h3 _) (h.continuous_move _).continuousAt)
    ((signTurn a b).continuous.continuousAt.comp (h3 q)) ?_
  · have h5 : W l = U (proj v) :=
      (he.apply_eq he.lift_mem_source (mem_insert _ _)).1.trans (congrArg U (proj_lift _))
    have h6 : e l = l := he.apply_lift
    simpa only [D, h2, h6, h5] using h4
  · filter_upwards [h1, ((h.continuous_move (1, a, b)).tendsto' l l h2).eventually h1]
      with z ⟨hz, hez⟩ ⟨hμ, heμ⟩ hr
    have h5 := proj_move (m (1, a, b)) (h.subset_source _ (mem_univ z))
    have h6 := (he.apply_eq hμ
      (.inr (lift_mem_regular_iff.1 (h5 ▸ lift_mem_regular_iff.2 hr)))).1
    rw [h5, ← (he.apply_eq hz (.inr hr)).1] at h6
    have h7 : (t (move (m (1, a, b)) z)).symm (signTurn a b q) = (t z).symm q :=
      (LinearIsometryEquiv.symm_apply_eq _).2 (by
        rw [h.turn_move _ _ hr, LinearIsometryEquiv.apply_symm_apply])
    simp only [D, heμ, hez, h6, h7]
    exact h.turn_move _ _ hr

/-- **Automorphisms which keep the reference connection** are finitely many. -/
theorem finite_automorphisms : {U | ∃ b, ∃ hU : F.IsTurn F U b, hU.carry 0 = 0}.Finite := by
  have := h.simplyConnectedSpace
  have : ConnectedSpace X := (isOpenQuotientMap_proj I X).surjective.connectedSpace continuous_proj
  let l : Cover I X := lift (proj v)
  have h1 : MapsTo (fun U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] =>
      (t l).symm.trans ((U (proj v)).symm.trans (t l)))
      {U | ∃ b, ∃ hU : F.IsTurn F U b, hU.carry 0 = 0}
      {C | ∀ a b q, C (signTurn a b q) = signTurn a b (C q)} :=
    fun U ⟨b, hU, _⟩ c d q => h.signTurn_apply ⟨b, hU.isBundleMap⟩ c d q
  refine Set.Finite.of_injOn h1 (fun U ⟨b, hU, hU0⟩ V ⟨c, hV, hV0⟩ hUV => ?_)
    finite_setOf_signTurn
  have h2 (q : ℍ[ℝ]) : U (proj v) ((V (proj v)).symm q) = q := by
    have h2 := congrArg (fun C : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => (t l).symm (C (t l q))) hUV
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply] at h2
    rw [← h2, LinearIsometryEquiv.apply_symm_apply]
  have h3 : hV.symm.carry 0 = 0 := funext fun x => by
    have h3 := hV.norm_carry_sub (hV.symm.carry 0) 0 x
    rw [hV.carry_symm_carry, hV0, sub_self, norm_zero] at h3
    exact sub_eq_zero.1 (norm_eq_zero.1 h3.symm)
  obtain ⟨d, hd, hd0⟩ := hU.exists_mul hV.symm
  have h4 := (hd.isBundleMap.isClopen_eq_refl isConnection_zero
    (congrFun ((hd0 0).trans ((congrArg _ hU0).trans h3)))).eq_univ
      ⟨proj v, LinearIsometryEquiv.ext h2⟩
  funext x
  have h5 : U x * (V x).symm = .refl ℝ ℍ[ℝ] := h4.ge (mem_univ x)
  exact mul_inv_eq_one.1 h5

end QuaternionBundle.IsEightfold

/-- Up to gauge transformations automorphisms commute. -/
private theorem commutator_mem_innerAutomorphisms {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
    {U V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : U ∈ F.automorphisms) (hV : V ∈ F.automorphisms) :
    V * U * (U * V)⁻¹ ∈ F.innerAutomorphisms := by
  have h1 := mul_mem (mul_mem (F.mul_self_mem_innerAutomorphisms (mul_mem hV hU))
    (QuaternionBundle.conj_mem_innerAutomorphisms (inv_mem hU)
      (inv_mem (F.mul_self_mem_innerAutomorphisms hV))))
        (inv_mem (F.mul_self_mem_innerAutomorphisms hU))
  convert h1 using 1
  group

namespace SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {m : ℤˣ × ℤˣ × ℤˣ → Move J N.Slice}
  {t : Cover J N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {v w : Cover J N.Slice}
  (h : N.bundle.IsEightfold m t v w) (hN : N.term = 0)
include h hN

/-- Automorphisms which keep one class of flat connections keep all of them. -/
private theorem isGaugeEquivalent_carry {u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {c A B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hu : N.bundle.IsTurn N.bundle u c)
    (hA : N.term.IsCritical A) (hB : N.term.IsCritical B)
    (he : N.bundle.IsGaugeEquivalent (hu.carry A) A) :
    N.bundle.IsGaugeEquivalent (hu.carry B) B := by
  rw [hN, SliceTerm.isCritical_zero_iff] at hA hB
  obtain ⟨V, hV, b, hb, hbA⟩ := h.exists_carry_eq hA.1 hA.2 hB.1 hB.2
  obtain ⟨d, hd, hdA⟩ := hu.exists_mul hb
  obtain ⟨k, hk, hkA⟩ := hb.exists_mul hu
  obtain ⟨v, hv, hvV⟩ := commutator_mem_innerAutomorphisms ⟨c, hu.isBundleMap⟩ hV
  have h1 : N.bundle.IsGaugeEquivalent (hk.carry A) (hd.carry A) :=
    hk.isGaugeEquivalent_of_conj hd hv (fun x q => by
      rw [← hvV]
      exact congrArg (V x * u x) ((u x * V x).symm_apply_apply q).symm) hA.1
  have h2 : N.bundle.IsGaugeEquivalent (hb.carry (hu.carry A)) (hb.carry A) :=
    hb.isGaugeEquivalent_carry.2 he
  rw [hkA, hdA, hbA] at h1
  rw [hbA] at h2
  exact h1.trans h2

/-- **The automorphisms are a uniform group.** -/
theorem isUniformGroup_of_isEightfold : N.IsUniformGroup N.bundle.automorphisms where
  le_automorphisms := le_rfl
  innerAutomorphisms_le := N.bundle.innerAutomorphisms_le
  keeps _ _ A _ x := by
    rw [hN]
    exact (map_zero _).symm
  isGaugeEquivalent_carry hu _ := isGaugeEquivalent_carry h hN hu
  exists_finite := by
    refine ⟨_, h.finite_automorphisms, fun u hu c hc A hA he => ?_⟩
    have h0 : N.term.IsCritical 0 := by
      rw [hN, SliceTerm.isCritical_zero_iff]
      exact ⟨QuaternionBundle.isConnection_zero, h.curvature_zero⟩
    obtain ⟨g, hg, hg0⟩ := isGaugeEquivalent_carry h hN hc hA h0 he
    obtain ⟨K, hK, hKg⟩ := N.bundle.exists_mem_innerAutomorphisms hg
    obtain ⟨b, hb⟩ := N.bundle.exists_isTurn (N.bundle.innerAutomorphisms_le hK)
    obtain ⟨d, hd, hd0⟩ := hc.exists_mul hb
    refine ⟨u * K, ⟨d, hd, (hd0 0).trans ?_⟩, ?_⟩
    · refine (hb.gaugeTransform_eq_carry hg (fun x q => (LinearIsometryEquiv.symm_apply_eq _).2 ?_)
        (hc.isConnection_carry.2 QuaternionBundle.isConnection_zero)).symm.trans hg0
      rw [hKg]
      simp [mul_assoc, QuaternionBundle.ne_zero_of_mem_gaugeGroup hg x]
    · rw [mul_inv_rev, ← mul_assoc]
      exact QuaternionBundle.conj_mem_innerAutomorphisms hu (inv_mem hK)

end SliceDatum

end FurtherProofs.Orbifold
