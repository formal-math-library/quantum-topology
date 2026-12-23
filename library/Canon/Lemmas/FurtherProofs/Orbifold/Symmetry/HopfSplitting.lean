/-
The signs of the square roots of a Hopf map split its bundle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExistsBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Exchange
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Twisted
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Splitting

/-!
# The splitting of the bundle of a Hopf map

The signs of the two square roots of a Hopf map act on the fibres of its bundle.  The actions of the
single signs are commuting automorphisms of order two.  Each of them is conjugation with sections
near a point exactly when one of the two functions is not zero there.

## Main definition

* `FurtherProofs.Orbifold.signAction U a b`: the action of two signs.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsHopfBy.isSplitting`: the two automorphisms.
* `FurtherProofs.Orbifold.QuaternionBundle.IsHopfBy.exists_mem_innerOver_left_iff` and
  `FurtherProofs.Orbifold.QuaternionBundle.IsHopfBy.exists_mem_innerOver_right_iff`: where they
  are inner.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ}

theorem signTurn_mul (a b c d : ℤˣ) : signTurn a b * signTurn c d = signTurn (a * c) (b * d) :=
  LinearIsometryEquiv.ext fun p => signTurn_signTurn a b c d p

theorem signTurn_inv (a b : ℤˣ) : (signTurn a b)⁻¹ = signTurn a b :=
  inv_eq_of_mul_eq_one_left (by
    rw [signTurn_mul, Int.units_mul_self, Int.units_mul_self, signTurn_one]
    rfl)

section

variable {X : Type*} (U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (a b c d : ℤˣ)

/-- The action of two signs on the fibres which `U` identifies with the quaternions. -/
def signAction (x : X) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := U x * signTurn a b * (U x)⁻¹

theorem signAction_apply (x : X) (p : ℍ[ℝ]) : signAction U a b x (U x p) = U x (signTurn a b p) :=
  congrArg (fun p => U x (signTurn a b p)) ((U x).symm_apply_apply p)

theorem signAction_mul : signAction U a b * signAction U c d = signAction U (a * c) (b * d) := by
  funext x
  rw [Pi.mul_apply, signAction, signAction, signAction, ← signTurn_mul]
  group

/-- The two signs are exchanged when `i` and `j` are. -/
theorem signAction_exchangeTurn :
    signAction (fun x => exchangeTurn.trans (U x)) a b = signAction U b a :=
  funext fun x => LinearIsometryEquiv.ext fun q => by
    obtain ⟨p, rfl⟩ := (exchangeTurn.trans (U x)).surjective q
    exact (signAction_apply (fun x => exchangeTurn.trans (U x)) a b x p).trans
      ((congrArg (U x) (signTurn_exchangeTurn p b a).symm).trans (signAction_apply U b a x _).symm)

end

namespace QuaternionBundle.IsHopfBy

section

variable [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
  {T : MetricFrame I X n} {F : QuaternionBundle T} {ψ : X → ℂ × ℂ} {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  (h : F.IsHopfBy ψ U)
include h

/-- **The signs act by automorphisms.** -/
theorem signAction_mem_automorphisms (a b : ℤˣ) : signAction U a b ∈ F.automorphisms := by
  refine exists_isBundleMap_one (fun x p q => ?_) fun x => ?_
  · obtain ⟨p, rfl⟩ := (U x).surjective p
    obtain ⟨q, rfl⟩ := (U x).surjective q
    rw [← h.map_mul, signAction_apply, signAction_apply, signAction_apply, signTurn_map_mul,
      h.map_mul]
  obtain ⟨W, r, V, hW, hr, hV, hVU⟩ := h.exists_frame x
  refine ⟨W, hr.isOpen, fun y => V y * signTurn a b * (V y)⁻¹, ⟨contMDiff_id.contMDiffOn,
    contMDiff_id.contMDiffOn, hW, rfl, fun _ => mem_univ _, fun _ => rfl, fun _ => Iff.rfl⟩,
    InstantonKnot.MetricBundle.isCovered_of_forall fun φ y hy hφ => ?_, fun {y} hy hyr => ?_⟩
  · set e := stdOrthonormalBasis ℝ ℍ[ℝ]
    have h1 (i) : F.cover.IsSmoothAt
        (fun z => ⟪V z (e i), φ z⟫ • V z ((signTurn a b).symm (e i))) y :=
      InstantonKnot.MetricBundle.IsSmoothAt.smul
        (F.cover.isParallelPairing_inner.isSmoothAt (hV (e i) y hy) hφ) (hV _ y hy)
    refine ContMDiffAt.congr_of_eventuallyEq (contMDiffAt_finsetSum (t := Finset.univ)
      fun i _ => h1 i) (.of_forall fun z => ?_)
    have h2 : V z ((signTurn a b).symm ((V z).symm (φ z))) =
        ∑ i, ⟪V z (e i), φ z⟫ • V z ((signTurn a b).symm (e i)) := by
      conv_lhs => rw [← e.sum_repr' ((V z).symm (φ z)), map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, ← (V z).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    exact (congrArg (F.cover.turn _ z) h2).trans (map_sum _ _ _)
  · have h1 : V y = U (proj y) * signTurn (rootSign (r y).1) (rootSign (r y).2) := hVU y hy hyr
    rw [h1, signAction, mul_inv_rev, signTurn_inv, mul_assoc (U (proj y)), signTurn_mul,
      ← mul_assoc, mul_assoc (U (proj y)), signTurn_mul, mul_comm (rootSign (r y).1),
      mul_comm (rootSign (r y).2), mul_assoc a, mul_assoc b, Int.units_mul_self,
      Int.units_mul_self, mul_one, mul_one]

/-- **The actions of the single signs** split the bundle. -/
theorem isSplitting : F.IsSplitting (signAction U (-1) 1) (signAction U 1 (-1)) := by
  have h1 : signAction U 1 1 = 1 := funext fun x => by
    have h2 : signTurn 1 1 = 1 := signTurn_one
    rw [signAction, h2, mul_one, mul_inv_cancel, Pi.one_apply]
  have h2 {a b c d : ℤˣ} {x : X} (h3 : signAction U a b x = signAction U c d x) :
      a = c ∧ b = d := by
    have h4 : signTurn a b = signTurn c d := mul_left_cancel (mul_right_cancel h3)
    obtain ⟨k, hk⟩ : ∃ k : ℍ[ℝ], k.imI = 1 ∧ k.imJ = 1 := ⟨⟨0, 1, 1, 0⟩, rfl, rfl⟩
    have h5 := congrArg (fun f : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => ((f k).imI, (f k).imJ)) h4
    simpa [signTurn_apply, hk, and_comm, Units.ext_iff] using h5
  exact {
    mem_left := h.signAction_mem_automorphisms _ _
    mem_right := h.signAction_mem_automorphisms _ _
    mul_self_left := by rw [signAction_mul]; exact h1
    mul_self_right := by rw [signAction_mul]; exact h1
    mul_comm := by rw [signAction_mul, signAction_mul, mul_comm (-1), mul_comm 1 (-1 : ℤˣ)]
    ne_left := fun x hx => absurd (h2 (hx.trans (congrFun h1 x).symm)).1 (by decide)
    ne_right := fun x hx => absurd (h2 (hx.trans (congrFun h1 x).symm)).2 (by decide)
    ne := fun x hx => absurd (h2 hx).1 (by decide) }

private theorem exists_mem_innerOver (hψ : Continuous ψ) {x : X} (hx : (ψ x).2 ≠ 0) :
    ∃ O ∈ 𝓝 x, signAction U (-1) 1 ∈ F.innerOver O := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (ψ x).2 two_pos
  obtain ⟨k, hk⟩ : ∃ k : ℍ[ℝ], k.re = 0 ∧ k.imI = 1 ∧ k.imJ = 0 ∧ k.imK = 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  have hk1 : ‖k‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [hk])
  set ρ : X → ℂ := fun y => c * ((ψ y).2 / (ψ x).2) ^ (2⁻¹ : ℂ)
  set N : Set X := {y | (ψ y).2 / (ψ x).2 ∈ Complex.slitPlane}
  set v : X → ℍ[ℝ] := fun y => U y (signTurn 1 (rootSign (ρ y)) k)
  have hρ (y : X) : ρ y ^ 2 = (ψ y).2 := by
    rw [mul_pow, hc, Complex.cpow_ofNat_inv_pow, mul_div_cancel₀ _ hx]
  have hN : IsOpen N := Complex.isOpen_slitPlane.preimage (hψ.snd.div_const _)
  have key {y : X} (hy : y ∈ N) : ∃ g : Cover I X → ℍ[ℝ], F.cover.IsSmoothAt g (lift y) ∧
      ∀ᶠ z in 𝓝 (lift y), z ∈ insert (lift y) regular → g z = v (proj z) := by
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (ψ y).1 two_pos
    obtain ⟨W, r, V, hW, hr, hV, hVU, hrd⟩ :=
      h.exists_frame_of_sq_eq (c := (d, ρ y)) (Prod.ext hd (hρ y))
    have h1 : ContinuousAt ρ (proj (lift y : Cover I X)) := by
      rw [proj_lift]
      exact continuousAt_const.mul
        ((hψ.snd.div_const (ψ x).2).continuousAt.cpow continuousAt_const hy)
    have h2 : ρ y ≠ 0 := fun h2 => Complex.slitPlane_ne_zero hy (by rw [← hρ, h2]; simp)
    have h3 := ((hr.contMDiffOn.continuousOn.continuousAt (hr.isOpen.mem_nhds hW)).snd.add
      (h1.comp continuous_proj.continuousAt)).eventually_ne (y := 0)
        (by simp [hrd, h2, proj_lift])
    refine ⟨fun z => V z k, hV k _ hW, ?_⟩
    filter_upwards [hr.isOpen.mem_nhds hW, h3] with z hz h3 hzr
    have h4 : (r z).2 ^ 2 = ρ (proj z) ^ 2 := by rw [hρ, ← hr.sq_eq hz]
    have h5 : (r z).2 = ρ (proj z) := (sq_eq_sq_iff_eq_or_eq_neg.1 h4).resolve_right fun h5 =>
      h3 (by simp [h5])
    rw [hVU z hz hzr, h5]
    exact congrArg (U (proj z)) (by ext <;> simp [signTurn_apply, hk])
  have hv {y : X} (hy : y ∈ N) : F.IsContinuousAt v y := by
    obtain ⟨g, hg, h1⟩ := key hy
    refine hg.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with z hz hzr
      exact congrArg (F.cover.turn _ z) (hz (.inr hzr)).symm
    · exact congrArg (F.cover.turn _ _) (h1.self_of_nhds (.inl rfl)).symm
  refine ⟨N, hN.mem_nhds (by simp [N, hx]), h.signAction_mem_automorphisms _ _, v,
    fun y hy => ⟨?_, ?_, fun q => ?_⟩⟩
  · obtain ⟨g, hg, h1⟩ := key hy
    refine MetricBundle.contMDiffAt_read_of_regular (T.cover.mem_source_index _) ?_ hg ?_
    · rw [proj_lift]
      exact (hN.eventually_mem hy).mono fun z => hv
    · filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with z hz hzr
      exact congrArg (F.cover.turn _ z) (hz (.inr hzr)).symm
  · rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, hk1]
  · have h0 : v y ≠ 0 := norm_ne_zero_iff.1 (by
      rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, hk1]; exact one_ne_zero)
    obtain ⟨p, rfl⟩ := (U y).surjective q
    rw [eq_mul_inv_iff_mul_eq₀ h0, signAction_apply, ← h.map_mul, ← h.map_mul]
    exact congrArg (U y) (by ext <;> simp <;> simp [signTurn_apply, hk, mul_comm])

end

variable [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [OrbifoldSpace I M] {T : MetricFrame I M n} {F : QuaternionBundle T} {ψ : M → ℂ × ℂ}
  {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : F.IsHopfBy ψ U) (hψ : IsHopfMap I ψ) (h' : IsHopfSpace I ψ)
include h hψ h'

/-- **The first automorphism** is inner exactly off the zeros of the second function. -/
theorem exists_mem_innerOver_left_iff {x : M} :
    (∃ O ∈ 𝓝 x, signAction U (-1) 1 ∈ F.innerOver O) ↔ (ψ x).2 ≠ 0 := by
  refine ⟨?_, h.exists_mem_innerOver hψ.contMDiff.continuous⟩
  rintro ⟨O, hO, -, v, hv⟩ hx
  obtain ⟨h1, h2, h3⟩ := hv x (mem_of_mem_nhds hO)
  have h4 := h.signTurn_symm_apply hψ h' (a := 1) (b := -1) (.inl rfl) (.inr hx) h1
  obtain ⟨p, hp⟩ := (U x).surjective (v x)
  rw [← hp, LinearIsometryEquiv.symm_apply_apply] at h4
  have h0 : v x ≠ 0 := norm_ne_zero_iff.1 (by rw [h2]; exact one_ne_zero)
  obtain ⟨k, hk⟩ : ∃ k : ℍ[ℝ], k.re = 0 ∧ k.imI = 0 ∧ k.imJ = 1 ∧ k.imK = 0 :=
    ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
  have h5 := h3 (U x k)
  rw [eq_mul_inv_iff_mul_eq₀ h0, signAction_apply, ← hp, ← h.map_mul, ← h.map_mul] at h5
  have h6 := (U x).injective h5
  rw [Quaternion.ext_iff] at h4 h6
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at h6
  obtain ⟨h7, h8⟩ : p.imI = 0 ∧ p.imK = 0 := by simpa [signTurn_apply, neg_eq_self] using h4
  obtain ⟨h9, h10⟩ : p.imJ = 0 ∧ p.re = 0 := by
    simpa [signTurn_apply, hk, self_eq_neg, neg_eq_self] using h6
  exact h0 (by rw [← hp, Quaternion.ext (a := p) (b := 0) h10 h7 h9 h8, map_zero])

/-- **The second automorphism** is inner exactly off the zeros of the first function. -/
theorem exists_mem_innerOver_right_iff {x : M} :
    (∃ O ∈ 𝓝 x, signAction U 1 (-1) ∈ F.innerOver O) ↔ (ψ x).1 ≠ 0 := by
  rw [← signAction_exchangeTurn]
  exact h.swap.exists_mem_innerOver_left_iff hψ.swap h'.swap

end QuaternionBundle.IsHopfBy

end FurtherProofs.Orbifold

end
