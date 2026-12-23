/-
Detection of the cokernel in a collar, for families of equations of anti-self-duality.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Collar.NeckDetection
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Continuation
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.GaugeRange
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.StretchedTerms

/-!
# Detection in a collar for families

In a family of equations of anti-self-duality let the equation for one parameter have two slice
terms on an end, a secondary one in a collar and another one later.  Let a form be orthogonal to the
range of the linearised equation at a solution in general position, and to further slice terms in
the collar, which detect the obstructions there.  Then the form is zero far out on this end.  If the
equation has unique continuation from the ends where this is true, then the form is zero.

## Main results

* `FurtherProofs.Orbifold.Family.ae_eq_zero_of_collar`: the form is zero on the end.
* `FurtherProofs.Orbifold.Family.eq_zero_of_forall_end`: unique continuation.
-/

open scoped Manifold ContDiff NNReal Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (ImaginaryForm toForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- Weights at other times. -/
theorem IsCollarWeight.comp_add {φ b : ℝ → ℝ} {α β γ δ : ℝ} (h : IsCollarWeight φ b α β γ δ)
    (c : ℝ) : IsCollarWeight (fun t => φ (t + c)) (fun t => b (t + c)) (α - c) (β - c) (γ - c)
      (δ - c) where
  contDiff := h.contDiff.comp (contDiff_id.add contDiff_const)
  lt := sub_lt_sub_right h.lt c
  eq_zero t ht := h.eq_zero _ fun h1 => ht ⟨sub_lt_iff_lt_add.2 h1.1, lt_sub_iff_add_lt.2 h1.2⟩
  strictMonoOn s hs t ht hst := h.strictMonoOn
    ⟨sub_le_iff_le_add.1 hs.1, le_sub_iff_add_le.1 hs.2⟩
      ⟨sub_le_iff_le_add.1 ht.1, le_sub_iff_add_le.1 ht.2⟩ (add_lt_add_left hst c)
  apply_le t ht := by
    rw [sub_add_cancel]
    exact h.apply_le _ ⟨sub_le_iff_le_add.1 ht.1, le_sub_iff_add_le.1 ht.2⟩
  strictAntiOn s hs t ht hst := h.strictAntiOn
    ⟨sub_le_iff_le_add.1 hs.1, le_sub_iff_add_le.1 hs.2⟩
      ⟨sub_le_iff_le_add.1 ht.1, le_sub_iff_add_le.1 ht.2⟩ (add_lt_add_left hst c)
  early_eq_zero t ht := h.early_eq_zero _ (lt_sub_iff_add_lt.1 ht)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- **General position** at other times. -/
theorem QuaternionBundle.IsGeneralInCollar.comp_add {N : Type*} [TopologicalSpace N]
    [OrbifoldSpace I N] [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3}
    {F : QuaternionBundle T} {P Q : SliceTerm F} {ε α β : ℝ}
    {a a' : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : F.IsGeneralInCollar P Q ε α β a)
    (hε : ε * ε = 1) (hαβ : α < β) {c : ℝ}
    (ha : ∀ t, ε * t ∈ Ico (α - c) (β - c) → a' t = a (t + ε * c)) :
    F.IsGeneralInCollar P Q ε (α - c) (β - c) a' := by
  have key {p : (N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) → Prop} {t : ℝ}
      (ht : ε * t ∈ Ioo (α - c) (β - c))
      (h1 : ε * (t + ε * c) ∈ Ioo α β → ∃ᶠ s in 𝓝 (t + ε * c), p (a s)) :
      ∃ᶠ s in 𝓝 t, p (a' s) := by
    have h2 : ε * (t + ε * c) = ε * t + c := by rw [mul_add, ← mul_assoc, hε, one_mul]
    have h3 : Tendsto (· - ε * c) (𝓝 (t + ε * c)) (𝓝 t) :=
      Continuous.tendsto' (by fun_prop) _ _ (add_sub_cancel_right _ _)
    have h4 := h3.frequently (p := fun s => p (a (s + ε * c)))
      ((h1 ⟨by linarith [ht.1], by linarith [ht.2]⟩).mono fun s hs => by simpa using hs)
    refine (h4.and_eventually ((continuous_const_mul ε).continuousAt.eventually_mem
      (isOpen_Ioo.mem_nhds ht))).mono fun s hs => ?_
    rw [ha s (Ioo_subset_Ico_self hs.2)]
    exact hs.1
  have h1 : a' (ε * (α - c)) = a (ε * α) := by
    rw [ha _ (by
      rw [← mul_assoc, hε, one_mul]
      exact ⟨le_rfl, sub_lt_sub_right hαβ c⟩), mul_sub, sub_add_cancel]
  exact ⟨fun t ht => key (p := fun b => F.starCurvature b ∉ Submodule.span ℝ {P.toFun b}) ht
    (h.frequently_starCurvature _), fun t ht => key (p := fun b =>
      Q.toFun b ∉ Submodule.span ℝ {P.toFun b, F.starCurvature b}) ht (h.frequently_toFun _), by
        rw [h1]
        exact h.exists_covExtDeriv_ne_zero⟩

variable {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : M → FormSpace}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {k : κ} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {φ b : ℝ → ℝ} {α β γ δ R : ℝ}
  {S S' : SliceTerm (N k).bundle} {𝓣 : Set (SliceTerm (N k).bundle)}

omit [Finite κ] in
/-- **Orthogonal forms** for the metric of the parameter of the solution. -/
private theorem Family.exists_sliceDeriv_eq_zero {P : Family F Λ} {l : Λ}
    {c : Λ → (M → FormSpace) → Φ} (hz : (P.problem c).IsSolution (l, A))
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hL : (P.problem c).IsLinearization (l, A) L) {C : ℝ≥0}
    (hC : (F.stretch (P.metric l)).imaginaryForms.IsEmbedded C)
    {p : Lp (ImaginaryForm 4) 2 (T.stretch (P.metric l)).volume}
    (hp : ∀ K, ∫ x, ⟪p x, (L (0, K)).1 x⟫ ∂(T.stretch (P.metric l)).volume = 0) :
    ∃ (Q : Perturbation (F.stretch (P.metric l)))
      (hA : (F.stretch (P.metric l)).IsSolution Q.toFun ((P.metric l).components A))
      (hb : ∃ K, ∀ x, ‖(P.metric l).components A x‖ ≤ K),
      Q.toFun = (P.rebase l).term l ∧ ∀ K, ⟪p, Q.sliceDeriv hA.isConnection hb hC 0 K⟫ = 0 := by
  obtain ⟨e, v, L', hv, hL', hz', hL''⟩ := exists_rebase hz hL
  obtain ⟨Q, -, hQ, -, -⟩ := (P.rebase l).exists_perturbation l
  have hA := hz'.isField
  refine ⟨Q, isSolution_of_metric_eq_one (P.rebase_metric_self l) hQ hz', hA.2, hQ, fun K => ?_⟩
  obtain ⟨K, rfl⟩ := e.surjective K
  rw [← linearization_apply_zero (P.rebase_metric_self l) hQ hA.1 hL'' hA.2 hC, hL', L2.inner_def]
  refine (integral_congr_ae ?_).trans (hp K)
  filter_upwards [hv (L (0, K)).1] with x hx
  rw [hx]

variable {P : Family F Λ} {l : Λ} {c : Λ → (M → FormSpace) → Φ}
  (hz : (P.problem c).IsSolution (l, A))
  {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
  (hL : (P.problem c).IsLinearization (l, A) L) {κ₀ : Set κ}
  (hP : (P.metric l, P.term l) ∈ W.continuationData R κ₀)
  {p : Lp (ImaginaryForm 4) 2 (T.stretch (P.metric l)).volume}
  (hp : ∀ K, ∫ x, ⟪p x, (L (0, K)).1 x⟫ ∂(T.stretch (P.metric l)).volume = 0)
include hz hL hP hp

/-- **Unique continuation for families**: a form which is orthogonal to the range of the linearised
equation is zero if it vanishes far out on the ends in `κ₀`. -/
theorem Family.eq_zero_of_forall_end (h : ∀ k ∈ κ₀, ∀ᵐ x ∂(T.stretch (P.metric l)).volume,
    x ∈ (W.endAt k).map.target → R < W.time x → p x = 0) : p = 0 := by
  have hR := (QuaternionBundle.Ends.pos_of_mem_continuationData hP).le
  obtain ⟨⟨r, -, hrR, h1⟩, Z, hZ, hc, hPZ⟩ := hP
  have h1 (x : M) (hx : R < W.time x) : (P.metric l).toFun x = 1 := h1 x (hrR.trans hx)
  have hend := (W.stretch hR h1).isEndSystem
  obtain ⟨_, hS₀⟩ := hend.exists_isSobolevPiece_univ
  have hC := (F.stretch (P.metric l)).imaginaryForms.isEmbedded hS₀
  obtain ⟨_, hR'⟩ := hend.exists_isCurvatureBound fun k =>
    ((W.stretch hR h1).toEnd k).isSliceBundle_imaginaryValues
  obtain ⟨Q, hA, hb, hQ, hpK⟩ := exists_sliceDeriv_eq_zero hz hL hC hp
  have hQZ : (F.stretch (P.metric l)).DependsOn Z Q.toFun := hQ ▸ hPZ.stretch
  obtain ⟨g, hg⟩ := hQZ.exists_isSolutionAlong hA.isConnection hC hend.isExhaustion hR' hb hpK
  refine Lp.eq_zero_iff_ae_eq_zero.2 (hc (P.metric l) R _ _ hg ?_)
  filter_upwards [eventually_all.2 fun k => eventually_all.2 (h k)] with x hx ⟨hr, k, hk, hxk⟩
  exact hx k hk hxk hr

/-- **Detection in a collar for families.** -/
theorem Family.ae_eq_zero_of_collar (hM : ∀ U : Set M, IsClopen U → U.Nonempty →
      ∃ y ∈ U, 0 < W.time y)
    (hs : ∀ Q : Perturbation F, Q.toFun = P.term l →
      Q.IsSymmetricOn {x | x ∈ (W.endAt k).map.target ∧ R < W.time x})
    (hφ : IsCollarWeight φ b α β γ δ) (hα : R < α)
    (hS : ∀ B, F.IsConnection B → ∀ t, R < ε k * t → ∀ y, P.term l B ((W.endAt k).map (t, y)) =
      liftForm ((φ (ε k * t) • S + b (ε k * t) • S').toFun ((W.toEnd k).slice B t) y))
    (hi : ∀ t, ε k * t ∈ Icc α δ → ∀ f, (N k).bundle.IsTest f →
      (N k).bundle.covForm ((W.toEnd k).slice A t) f = 0 → f = 0)
    (hg : (N k).bundle.IsGeneralInCollar S S' (ε k) α β ((W.toEnd k).slice A))
    (h𝓣 : SliceTerm.DetectsInCollar 𝓣)
    (h0 : ∀ S ∈ 𝓣, ∃ q : M → FormSpace, F.values.IsSmooth q ∧ HasCompactSupport q ∧
      (∀ x, q x ≠ 0 → x ∈ (W.endAt k).map.target ∧ R < W.time x) ∧ (∀ t, R < ε k * t → ∀ y,
        q ((W.endAt k).map (t, y)) = b (ε k * t) • liftForm (S.toFun ((W.toEnd k).slice A t) y)) ∧
          ∫ x, ⟪toForm (p x), q x⟫ ∂(T.stretch (P.metric l)).volume = 0) :
    ∀ᵐ x ∂(T.stretch (P.metric l)).volume,
      x ∈ (W.endAt k).map.target → R < W.time x → p x = 0 := by
  have hR := (QuaternionBundle.Ends.pos_of_mem_continuationData hP).le
  obtain ⟨⟨r, -, hrR, h1⟩, Z, hZ, hc, hPZ⟩ := hP
  have h1 (x : M) (hx : R < W.time x) : (P.metric l).toFun x = 1 := h1 x (hrR.trans hx)
  let W' := W.stretch hR h1
  have hW' : (W'.endAt k).map.target = {x | x ∈ (W.endAt k).map.target ∧ R < W.time x} :=
    W.target_stretch hR h1 k
  have ht {t : ℝ} : ε k * (t + ε k * R) = ε k * t + R := by
    rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
  have hend := W'.isEndSystem
  obtain ⟨_, hS₀⟩ := hend.exists_isSobolevPiece_univ
  have hC := (F.stretch (P.metric l)).imaginaryForms.isEmbedded hS₀
  obtain ⟨_, hR'⟩ := hend.exists_isCurvatureBound fun k =>
    (W'.toEnd k).isSliceBundle_imaginaryValues
  obtain ⟨Q, hA, hb, hQ, hpK⟩ := exists_sliceDeriv_eq_zero hz hL hC hp
  have hsl {t : ℝ} (ht : 0 < ε k * t) (B : M → FormSpace) :
      (W'.toEnd k).slice ((P.metric l).components B) t = (W.toEnd k).slice B (t + ε k * R) :=
    W.slice_stretch hR h1 B ht
  have hpos {t : ℝ} (h : ε k * t ∈ Icc (α - R) (δ - R)) : 0 < ε k * t := by linarith [h.1]
  have hsym : Q.IsSymmetricOn (W'.endAt k).map.target := by
    obtain ⟨Q', -, hQ', -, -⟩ := P.exists_perturbation l
    rw [hW']
    refine ((hs Q' hQ').stretch P.isCompact_core (fun _ => P.metric_eq_one l) fun x hx =>
      h1 x hx.2).congr fun B _ => ?_
    rw [hQ]
    exact (congrFun hQ' _).symm
  refine ((W'.toEnd k).ae_eq_zero_of_collar (fun x y hy hxy => hZ.stretch hR h1 hy hxy)
    (hQ ▸ hPZ.stretch) hend.isExhaustion hR' (fun U hU hne => hend.volume_eq_top hU (by
      obtain ⟨y, hy, h⟩ := W.isEndSystem.exists_lt hU (hM U hU hne) R
      exact ⟨y, hy, sub_pos.2 h⟩)) hA hb hC hpK hsym (hφ.comp_add R) (sub_pos.2 hα)
      (S := S) (S' := S') (fun B hB t ht' y => by
        have hB' : F.IsConnection ((P.metric l).inv.components B) := by
          rwa [← F.isConnection_components (P.metric l), (P.metric l).components_components_inv]
        have h2 := hS _ hB' (t + ε k * R) (by rw [ht]; exact lt_add_of_pos_left R ht') y
        rw [ht, ← hsl ht', (P.metric l).components_components_inv] at h2
        exact (congrFun (congrFun hQ B) _).trans h2) (fun t h f hf hr h2 => hi (t + ε k * R) (by
          rw [ht]
          exact ⟨sub_le_iff_le_add.1 h.1, le_sub_iff_add_le.1 h.2⟩) f ⟨hf, .of_compactSpace _, hr⟩
            (by rwa [← hsl (hpos h)])) (hg.comp_add (W.sign_mul_self k) hφ.lt fun t h =>
          hsl (hpos (Ico_subset_Icc_self ⟨h.1, h.2.trans_le (sub_le_sub_right hφ.le R)⟩)) A) h𝓣
      fun S hS => by
        obtain ⟨q, hq, hqc, hq0, hqS, h2⟩ := h0 S hS
        refine ⟨q, hq, hqc, fun x hx => by_contra fun h => hx (hW'.superset (hq0 x h)),
          fun t ht' y => ?_, h2⟩
        have h3 := hqS (t + ε k * R) (by rw [ht]; exact lt_add_of_pos_left R ht') y
        rw [ht, ← hsl ht'] at h3
        exact h3).mono fun x hx hxk hr => hx (hW'.superset ⟨hxk, hr⟩)

end FurtherProofs.Orbifold
