/-
Conical charts of the moduli space from slices.
-/
import Canon.Lemmas.FurtherProofs.LaszloCone.MomentForm
import Canon.Lemmas.FurtherProofs.LaszloCone.QuadraticChart
import Canon.Lemmas.FurtherProofs.LaszloCone.QuadraticCone
import Canon.Lemmas.FurtherProofs.LaszloCone.TupleChart

/-!
# Conical charts from slices

A slice at a representation in `SU(n)` has quadratic coordinates: its members with the same value at
the relator are those over the zeros of the quadratic moments of the infinitesimal stabiliser.  When
the two-form of the harmonic velocities is nondegenerate, and the cone of the velocities with
trivial infinitesimal stabiliser and zero moment is connected and not empty, this cone gives a
conical chart of the moduli space.

## Main definitions

* `LaszloCone.IsQuadraticSlice`: slices with quadratic coordinates.

## Main results

* `LaszloCone.IsSlice.exists_isQuadraticSlice`: they exist.
* `LaszloCone.hasConeChart_of_isSlice`: conical charts.
-/

open Filter Topology Matrix Set Metric FlatConnection FurtherTheory.Faithful QuantumRep.SUn
open scoped ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace LaszloCone

variable {g n : ℕ} {d : ZMod n} {a : Tuple g n}

/-- An element of the Lie algebra is fixed by a tuple when its exponentials fix the tuple. -/
theorem suAd_eq_iff_conjTuple {b : Tuple g n} {X : suAlgebra n} :
    (∀ x, suAd n (b x) X = X) ↔ ∀ t : ℝ, conjTuple (suExp (t • X)) b = b := by
  constructor
  · refine fun h t => funext fun x => mul_inv_eq_iff_eq_mul.2 ?_
    have h1 := suExp_suAd (b x) (t • X)
    rw [map_smul, h, eq_mul_inv_iff_mul_eq] at h1
    exact h1
  · intro h x
    have h1 : HasDerivAt (fun t => expConj X.1 t (b x).1) (X.1 * (b x).1 - (b x).1 * X.1) 0 := by
      have h2 := hasDerivAt_expConj X.1 (b x).1 0
      rwa [expConj_zero] at h2
    have h2 : (fun t => expConj X.1 t (b x).1) = fun _ => (b x).1 := funext fun t => by
      have h3 := congrArg Subtype.val (congrFun (h t) x)
      have h4 : star (NormedSpace.exp (t • X.1)) = NormedSpace.exp (-(t • X.1)) := by
        rw [NormedSpace.star_exp, star_smul, star_trivial, X.2.1, smul_neg]
      rw [expConj, ← h4]
      exact h3
    rw [h2] at h1
    have h3 : X.1 * (b x).1 = (b x).1 * X.1 := sub_eq_zero.1 (h1.unique (hasDerivAt_const _ _))
    exact Subtype.ext (by rw [coe_suAd, ← h3, mul_assoc, su_mul_star, mul_one])

/-- Conjugation preserves irreducible tuples. -/
theorem isIrreducible_conjTuple {b : Tuple g n} (hb : IsIrreducible b)
    (k : specialUnitaryGroup (Fin n) ℂ) : IsIrreducible (conjTuple k b) := by
  refine (isIrreducible_iff hb.1 _).2 fun X hX => ?_
  have h1 := (isIrreducible_iff hb.1 _).1 hb (suAd n k⁻¹ X) fun x => by
    have h2 := congrArg (suAd n k⁻¹) (hX x)
    simp only [conjTuple, map_mul, Module.End.mul_apply] at h2
    rwa [Representation.inv_self_apply] at h2
  simpa using congrArg (suAd n k) h1

/-- The action of the stabiliser is compatible with scaling. -/
theorem harmonicAd_smul (k : stabiliser a) (s : ℝ) (w : Harmonic a) :
    harmonicAd k (s • w) = s • harmonicAd k w := map_smul (harmonicAd k) s w

/-- **A slice with quadratic coordinates**: a family of tuples over a ball of harmonic velocities,
equivariant under the stabiliser, whose members keep the value at the relator at the zeros of the
moments. -/
structure IsQuadraticSlice (r : ℝ) (τ : Harmonic a → Tuple g n) : Prop where
  pos : 0 < r
  apply_zero : τ 0 = a
  contDiffAt : ∀ v ∈ ball (0 : Harmonic a) r, ∀ x, ContDiffAt ℝ ∞ (fun w => (τ w x).1) v
  lift_eq_iff : ∀ v ∈ ball (0 : Harmonic a) r, FreeGroup.lift (τ v) (FreeGroup.mk (surfaceWord g)) =
    FreeGroup.lift a (FreeGroup.mk (surfaceWord g)) ↔
      ∀ X : LinearMap.ker (orbitMap a), cupForm a (harmonicBracket X v).1 v.1 = 0
  equivariant : ∀ v ∈ ball (0 : Harmonic a) r, ∀ k, τ (harmonicAd k v) = conjTuple k.1 (τ v)
  eq_of_conj : ∀ v ∈ ball (0 : Harmonic a) r, ∀ w ∈ ball (0 : Harmonic a) r, ∀ k,
    conjTuple k (τ v) = τ w → ∃ hk : k ∈ stabiliser a, w = harmonicAd ⟨k, hk⟩ v
  exists_conj : ∃ p : Tuple g n → suAlgebra n × Harmonic a,
    (p =O[𝓝 a] fun b => values b - values a) ∧
      ∀ᶠ b in 𝓝 a, FreeGroup.lift b (FreeGroup.mk (surfaceWord g)) =
        FreeGroup.lift a (FreeGroup.mk (surfaceWord g)) →
          conjTuple (suExp (p b).1) (τ (p b).2) = b

variable {σ : Harmonic a → Fin g × Fin 2 → suAlgebra n} {m : Harmonic a → suAlgebra n}

/-- **Slices have quadratic coordinates** when the two-form is nondegenerate. -/
theorem IsSlice.exists_isQuadraticSlice (h : IsSlice a σ m) {z : ℂ}
    (hz : (FreeGroup.lift a (FreeGroup.mk (surfaceWord g))).1 = z • 1)
    (hnd : ∀ u : Harmonic a, (∀ v : Harmonic a, cupForm a u.1 v.1 = 0) → u = 0) :
    ∃ r τ, IsQuadraticSlice (a := a) r τ := by
  obtain ⟨Ω, hΩs, halt, hΩ0, hΩi, hΩm⟩ := h.exists_momentForm hz
  obtain ⟨r₀, hr₀, hball⟩ := eventually_nhds_iff_ball.1 (hΩs.and (hΩi.and hΩm))
  obtain ⟨Ψ, hΨs, hΨ0, hΨd, hΨ⟩ := exists_quadraticChart hr₀ (fun w hw => (hball w hw).1)
    (fun w _ => halt w) fun u hu => hnd u fun v => by rw [← hΩ0, hu]; rfl
  obtain ⟨log, hl1, hl2, -, -⟩ := exists_suLog n
  obtain ⟨V, hV, hVc⟩ := (eventually_prod_self_iff (r := fun w w' : Harmonic a => ∀ k,
    conjTuple k (moved a (σ w)) = moved a (σ w') →
      ∃ hk : k ∈ stabiliser a, w' = harmonicAd ⟨k, hk⟩ w)).1 h.eq_of_conj
  have hΨd' : HasFDerivAt Ψ (ContinuousLinearEquiv.refl ℝ (Harmonic a) : _ →L[ℝ] Harmonic a) 0 :=
    hΨd
  let R := hΨs.contDiffAt.toOpenPartialHomeomorph Ψ hΨd' (by simp)
  have hR0 : 0 ∈ R.source := hΨs.contDiffAt.mem_toOpenPartialHomeomorph_source hΨd' (by simp)
  have hΨt : Tendsto Ψ (𝓝 0) (𝓝 0) := hΨs.continuous.tendsto' _ _ hΨ0
  have hmt : Tendsto m (𝓝 0) (𝓝 0) := by
    have h1 := h.contDiffAt.self_of_nhds.2.continuousAt.tendsto
    rwa [h.moment_zero] at h1
  obtain ⟨r, hr, hF⟩ := eventually_nhds_iff_ball.1 ((hΨt.eventually (h.contDiffAt.and
    (h.relator.and (h.equivariant.and hV)))).and (hΨ.and ((R.open_source.eventually_mem hR0).and
      ((hmt.comp hΨt).eventually hl2))))
  have hk : ∀ v ∈ ball (0 : Harmonic a) r, ∀ k : stabiliser a, harmonicAd k v ∈ ball 0 r :=
    fun v hv k => by simpa using hv
  have hΨk : ∀ v ∈ ball (0 : Harmonic a) r, ∀ k, Ψ (harmonicAd k v) = harmonicAd k (Ψ v) :=
    fun v hv k => (hF v hv).2.1.1 (harmonicAd k) fun w hw => (hball w hw).2.1 k
  refine ⟨r, fun v => moved a (σ (Ψ v)), hr, ?_, fun v hv x => ?_, fun v hv => ?_,
    fun v hv k => ?_, fun v hv w hw k hkv => ?_, ?_⟩
  · rw [hΨ0, h.apply_zero, moved_zero]
  · exact (contDiff_moved a x).contDiffAt.comp v ((hF v hv).1.1.1.comp v hΨs.contDiffAt)
  · obtain ⟨⟨-, ⟨h1, h2⟩, -⟩, ⟨-, h3⟩, -, h4⟩ := hF v hv
    have h5 : ∀ X : LinearMap.ker (orbitMap a), suForm n (m (Ψ v)) X.1 =
        cupForm a (harmonicBracket X v).1 v.1 / 2 := fun X => by
      rw [← hΩ0]
      exact h3 (fun w => suForm n (m w) X.1) (harmonicBracket X) (by simp [h.moment_zero])
        fun w hw => (hball w hw).2.2 X
    rw [h2, mul_eq_right]
    constructor
    · intro h6 X
      have h7 : m (Ψ v) = 0 := h4.symm.trans
        ((congrArg (fun k : specialUnitaryGroup (Fin n) ℂ => log k.1) h6).trans hl1)
      have h8 := h5 X
      rw [h7, map_zero, LinearMap.zero_apply] at h8
      linarith
    · intro h6
      have h7 := h5 ⟨m (Ψ v), h1⟩
      rw [h6, zero_div] at h7
      rw [eq_zero_of_suForm_self h7, suExp_zero]
  · show moved a (σ (Ψ (harmonicAd k v))) = _
    rw [hΨk v hv, ((hF v hv).1.2.2.1 k).1, moved_suAd]
  · obtain ⟨h1, h2⟩ := hVc _ (hF v hv).1.2.2.2 _ (hF w hw).1.2.2.2 k hkv
    rw [← hΨk v hv] at h2
    exact ⟨h1, R.injOn (hF w hw).2.2.1 (hF _ (hk v hv _)).2.2.1 h2⟩
  · obtain ⟨p, hp, hp'⟩ := h.exists_conj
    have hR : R 0 = 0 := hΨ0
    have hR0' : 0 ∈ R.target := hR ▸ R.map_source hR0
    have hRs : R.symm 0 = 0 := by rw [← hR, R.left_inv hR0, hR]
    have hpt : Tendsto (fun b => (p b).2) (𝓝 a) (𝓝 0) := (continuous_snd.tendsto' 0 0 rfl).comp
      (hp.trans_tendsto ((continuous_values.sub continuous_const).tendsto' _ _ (sub_self _)))
    have h1 : (fun v => R.symm v) =O[𝓝 0] fun v => v := by
      have h2 := (R.hasFDerivAt_symm (f' := ContinuousLinearEquiv.refl ℝ _) hR0'
        (hRs.symm ▸ hΨd')).isBigO_sub
      simpa [hRs] using h2
    refine ⟨fun b => ((p b).1, R.symm (p b).2), (Asymptotics.IsBigO.prod_left
      (Asymptotics.isBigO_fst_prod.trans hp) ((h1.comp_tendsto hpt).trans
        (Asymptotics.isBigO_snd_prod.trans hp))), ?_⟩
    filter_upwards [hp', hpt.eventually (R.open_target.mem_nhds hR0')] with b h2 h3 h4
    show conjTuple (suExp (p b).1) (moved a (σ (R (R.symm (p b).2)))) = b
    rw [R.right_inv h3, h2 h4]

/-- A harmonic velocity with zero bracket is fixed by the exponentials. -/
theorem harmonicAd_stabiliserExp {X : LinearMap.ker (orbitMap a)} {v : Harmonic a}
    (h : harmonicBracket X v = 0) (t : ℝ) : harmonicAd (stabiliserExp X t) v = v := by
  refine Subtype.ext (funext fun x => Subtype.ext ?_)
  have h1 : Commute X.1.1 (v.1 x).1 := sub_eq_zero.1
    (congrArg Subtype.val (congrFun (congrArg Subtype.val h) x))
  have h2 := (h1.smul_left t).exp_left
  refine (suUnit_stabiliserExp X t _).trans ?_
  rw [expConj, h2.eq, mul_assoc, exp_mul_exp_neg, mul_one]

namespace IsQuadraticSlice

variable {r : ℝ} {τ : Harmonic a → Tuple g n}

/-- The infinitesimal stabiliser of a member of a quadratic slice. -/
theorem suAd_eq_iff (h : IsQuadraticSlice r τ) {v : Harmonic a} (hv : v ∈ ball 0 r)
    {X : suAlgebra n} : (∀ x, suAd n (τ v x) X = X) ↔
      ∃ hX : orbitMap a X = 0, harmonicBracket ⟨X, hX⟩ v = 0 := by
  rw [suAd_eq_iff_conjTuple]
  constructor
  · intro h1
    choose h2 h3 using fun t => h.eq_of_conj v hv v hv _ (h1 t)
    have hX : orbitMap a X = 0 := funext fun x =>
      sub_eq_zero.2 (suAd_eq_iff_conjTuple.2 h2 x).symm
    refine ⟨hX, (hasDerivAt_harmonicAd ⟨X, hX⟩ v).unique ?_⟩
    have h4 : (fun t => harmonicAd (stabiliserExp ⟨X, hX⟩ t) v) = fun _ => v :=
      funext fun t => (h3 t).symm
    rw [h4]
    exact hasDerivAt_const _ _
  · rintro ⟨hX, h1⟩ t
    have h2 := h.equivariant v hv (stabiliserExp ⟨X, hX⟩ t)
    rw [harmonicAd_stabiliserExp h1] at h2
    exact h2.symm

/-- The irreducible members of a quadratic slice. -/
theorem isIrreducible_iff (h : IsQuadraticSlice r τ) (hn : 0 < n) {v : Harmonic a}
    (hv : v ∈ ball 0 r) : IsIrreducible (τ v) ↔
      ∀ X : LinearMap.ker (orbitMap a), harmonicBracket X v = 0 → X = 0 := by
  rw [FurtherTheory.Faithful.isIrreducible_iff hn]
  simp only [h.suAd_eq_iff hv]
  exact ⟨fun h1 X hX => Subtype.ext (h1 X.1 ⟨X.2, hX⟩), fun h1 X ⟨hX, h2⟩ =>
    congrArg Subtype.val (h1 ⟨X, hX⟩ h2)⟩

/-- The members of a quadratic slice that are conjugate to irreducible tuples with the same value at
the relator lie over the cone. -/
theorem mem_cone (h : IsQuadraticSlice r τ) (hn : 0 < n) {z : ℂ}
    (hz : (FreeGroup.lift a (FreeGroup.mk (surfaceWord g))).1 = z • 1) {v : Harmonic a}
    (hv : v ∈ ball 0 r) {k : specialUnitaryGroup (Fin n) ℂ}
    (hr : FreeGroup.lift (conjTuple k (τ v)) (FreeGroup.mk (surfaceWord g)) =
      FreeGroup.lift a (FreeGroup.mk (surfaceWord g)))
    (hirr : IsIrreducible (conjTuple k (τ v))) : v ∈ cone a := by
  have hk : conjTuple k⁻¹ (conjTuple k (τ v)) = τ v := by
    rw [← conjTuple_mul, inv_mul_cancel, conjTuple_one]
  refine fun X => ⟨(h.lift_eq_iff v hv).1 ?_ X, (h.isIrreducible_iff hn hv).1
    (hk ▸ isIrreducible_conjTuple hirr k⁻¹) X⟩
  rw [← hk, lift_conjTuple, hr, mul_inv_eq_iff_eq_mul]
  exact Subtype.ext (by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, hz, mul_smul_comm, smul_mul_assoc, mul_one, one_mul])

end IsQuadraticSlice

/-- The two-form on the harmonic velocities, for which the infinitesimal stabiliser is skew. -/
theorem IsSlice.exists_cupForm (h : IsSlice a σ m) {z : ℂ}
    (hz : (FreeGroup.lift a (FreeGroup.mk (surfaceWord g))).1 = z • 1) :
    ∃ Ω : Harmonic a →L[ℝ] Harmonic a →L[ℝ] ℝ, (∀ u v, Ω u v = cupForm a u.1 v.1) ∧
      (∀ u v, Ω u v = -Ω v u) ∧
        ∀ X u v, Ω (harmonicBracket X u) v = -Ω u (harmonicBracket X v) := by
  obtain ⟨Ω, -, halt, hΩ0, hΩi, -⟩ := h.exists_momentForm hz
  refine ⟨Ω 0, hΩ0, halt 0, fun X u v => eq_neg_of_add_eq_zero_left ?_⟩
  have h0 : ∀ w, harmonicAd (stabiliserExp X 0) w = w := fun w =>
    Subtype.ext (funext fun x => by
      show suAd n (suExp ((0 : ℝ) • X.1)) (w.1 x) = w.1 x
      rw [zero_smul, suExp_zero, map_one, Module.End.one_apply])
  have h1 := ((Ω 0).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_harmonicAd X u)).clm_apply
    (hasDerivAt_harmonicAd X v)
  have h2 : (fun t => Ω 0 (harmonicAd (stabiliserExp X t) u) (harmonicAd (stabiliserExp X t) v)) =
      fun _ => Ω 0 u v := funext fun t => by
    have h3 := hΩi.self_of_nhds (stabiliserExp X t) u v
    rwa [map_zero] at h3
  have h3 := h1.unique ((hasDerivAt_const (0 : ℝ) (Ω 0 u v)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => congrFun h2 t))
  simpa [h0] using h3

variable (a) in
/-- The action of the infinitesimal stabiliser is linear. -/
theorem exists_bracketMap : ∃ B : LinearMap.ker (orbitMap a) →L[ℝ] Harmonic a →L[ℝ] Harmonic a,
    ∀ X, B X = harmonicBracket X :=
  ⟨LinearMap.toContinuousLinearMap
    { toFun := harmonicBracket
      map_add' := fun X Y => ContinuousLinearMap.ext fun v => Subtype.ext (funext fun x =>
        Subtype.ext (by
          show (X.1.1 + Y.1.1) * (v.1 x).1 - (v.1 x).1 * (X.1.1 + Y.1.1) =
            X.1.1 * (v.1 x).1 - (v.1 x).1 * X.1.1 + (Y.1.1 * (v.1 x).1 - (v.1 x).1 * Y.1.1)
          noncomm_ring))
      map_smul' := fun c X => ContinuousLinearMap.ext fun v => Subtype.ext (funext fun x =>
        Subtype.ext (by
          show (c • X.1.1) * (v.1 x).1 - (v.1 x).1 * (c • X.1.1) =
            c • (X.1.1 * (v.1 x).1 - (v.1 x).1 * X.1.1)
          rw [smul_mul_assoc, mul_smul_comm, smul_sub])) }, fun _ => rfl⟩

/-- **A slice gives a conical chart of tuples** when the two-form of the harmonic velocities is
nondegenerate and their cone is connected and not empty. -/
theorem IsSlice.exists_isTupleChart (h : IsSlice a σ m) (hn : 0 < n) {z : ℂ}
    (hz : (FreeGroup.lift a (FreeGroup.mk (surfaceWord g))).1 = z • 1)
    (hnd : ∀ u : Harmonic a, (∀ v : Harmonic a, cupForm a u.1 v.1 = 0) → u = 0)
    (hK : IsPreconnected (cone a)) (hK' : (cone a).Nonempty) :
    ∃ r τ, IsTupleChart a (cone a) r τ := by
  obtain ⟨Ω, hΩ, halt, hskew⟩ := h.exists_cupForm hz
  obtain ⟨r, τ, hτ⟩ := h.exists_isQuadraticSlice hz hnd
  have hcl : ∀ v ∈ closure (cone a), ∀ X : LinearMap.ker (orbitMap a),
      cupForm a (harmonicBracket X v).1 v.1 = 0 := fun v hv X => by
    have h1 : IsClosed {w | Ω (harmonicBracket X w) w = 0} := isClosed_eq
      ((Ω.continuous.comp (harmonicBracket X).continuous).clm_apply continuous_id) continuous_const
    exact (hΩ _ _).symm.trans (closure_minimal (fun w hw => (hΩ _ _).trans (hw X).1) h1 hv)
  have hS : Tip.SmoothCone (cone a) := by
    obtain ⟨B, hB⟩ := exists_bracketMap a
    have h1 : cone a = {w | ∀ X, Ω (B X w) w = 0 ∧ (B X w = 0 → X = 0)} := by
      simp only [cone, hΩ, hB]
    rw [h1] at hK ⊢
    have h2 := @smoothCone_moment (Harmonic a) _ _ _ (LinearMap.ker (orbitMap a)) _ _ _
    exact @h2 Ω B halt (fun u hu => hnd u fun v => by rw [← hΩ, hu, _root_.zero_apply])
      (fun X u v => by rw [hB, hskew]) hK
  refine ⟨r, τ, hS, hK', hτ.pos, fun v hv => ?_, fun v hv => (hτ.lift_eq_iff v hv.2).2 (hcl v hv.1),
    fun v hv => ?_, hτ.apply_zero, fun N hN => ?_, fun v hv w hw k hk s hs => ?_⟩
  · refine contDiffAt_pi.2 fun x => contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ?_
    exact (LinearMap.toContinuousLinearMap
      (Matrix.entryLinearMap ℝ ℂ i j)).contDiff.contDiffAt.comp v (hτ.contDiffAt v hv x)
  · rw [hτ.isIrreducible_iff hn hv.2]
    exact ⟨fun h1 X => ⟨hcl v hv.1 X, h1 X⟩, fun h1 X => (h1 X).2⟩
  · obtain ⟨p, hp, hp'⟩ := hτ.exists_conj
    have h1 : Tendsto (fun b => (p b).2) (𝓝 a) (𝓝 0) := (continuous_snd.tendsto' 0 0 rfl).comp
      (hp.trans_tendsto ((continuous_values.sub continuous_const).tendsto' _ _ (sub_self _)))
    filter_upwards [hp', h1 (inter_mem hN (ball_mem_nhds 0 hτ.pos))] with b hb hv hr hirr
    have h2 := hb hr
    exact ⟨(p b).2, ⟨hv.1, hτ.mem_cone hn hz hv.2 (h2.symm ▸ hr) (h2.symm ▸ hirr)⟩, _, h2⟩
  · obtain ⟨hk', h1⟩ := hτ.eq_of_conj v hv.2 w hw.2 k hk
    have h2 : s • v ∈ ball (0 : Harmonic a) r := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg v) hs.2).trans_lt (mem_ball_zero_iff.1 hv.2)
    exact ⟨k, by rw [h1, ← harmonicAd_smul, hτ.equivariant _ h2]⟩

/-- **A slice gives a conical chart of the moduli space** when the two-form of the harmonic
velocities is nondegenerate and their cone is connected and not empty. -/
theorem hasConeChart_of_isSlice (hn : 0 < n)
    (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d))
    {σ : Harmonic (fun x => ρ.1 (some x)) → Fin g × Fin 2 → suAlgebra n}
    {m : Harmonic (fun x => ρ.1 (some x)) → suAlgebra n} (h : IsSlice (fun x => ρ.1 (some x)) σ m)
    (hnd : ∀ u : Harmonic (fun x => ρ.1 (some x)),
      (∀ v : Harmonic (fun x => ρ.1 (some x)), cupForm (fun x => ρ.1 (some x)) u.1 v.1 = 0) → u = 0)
    (hK : IsPreconnected (cone fun x => ρ.1 (some x)))
    (hK' : (cone fun x => ρ.1 (some x)).Nonempty) :
    Tip.HasConeChart (Quotient.mk'' : _ → SpecialUnitaryModuli g n d) IsSmoothCurve
      (irreducibleModuli g n d) (Quotient.mk'' ρ) := by
  obtain ⟨r, τ, hτ⟩ := h.exists_isTupleChart hn (congrArg Subtype.val (lift_variety ρ)) hnd hK hK'
  exact hτ.hasConeChart ρ

end LaszloCone

end
