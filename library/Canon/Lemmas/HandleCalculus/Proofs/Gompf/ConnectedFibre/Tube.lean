/-
Two parts of a fibre joined by a tube.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.ConnectedFibre.Chord
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.ConnectedFibre.Model
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.ConnectedFibre.NormalForm
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.ConnectedFibre.PairChart
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.ConnectedFibre.Replace
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# A tube between two parts of a zero set

Two parts of a regular zero set in a connected manifold are joined by a chord of a chart, and the
functions are changed near the chord such that a tube along it joins the two parts.

## Main results

* `HandleCalculus.Gompf.exists_chord_chart`: the chord.
* `HandleCalculus.Gompf.exists_chord_tube`: the tube.
-/

open Set Metric Function Filter Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace HandleCalculus.Gompf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {j k : ℕ} {f : Fin j → M → ℝ}

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- In a chart the functions are a smooth map. -/
theorem contDiff_comp_chart (h : IsRegularZeroSet I k f) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {e : W → M} (he : IsLocalDiffeomorph 𝓘(ℝ, W) I ∞ e) :
    ContDiff ℝ ∞ fun w => WithLp.toLp 2 fun l => f l (e w) :=
  contDiff_euclidean.2 fun l => ((h.contMDiff l).comp he.contMDiff).contDiff

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- In a chart the functions are a submersion at their common zeros. -/
theorem surjective_fderiv_comp_chart (h : IsRegularZeroSet I k f) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {e : W → M} (he : IsLocalDiffeomorph 𝓘(ℝ, W) I ∞ e)
    {w : W} (hw : e w ∈ zeroSet f) :
    Surjective (fderiv ℝ (fun w => WithLp.toLp 2 fun l => f l (e w)) w) := fun v => by
  obtain ⟨τ, hτ⟩ := h.surjective _ hw v
  obtain ⟨u, rfl⟩ := ((he w).mfderivToContinuousLinearEquiv (by simp)).surjective τ
  refine ⟨u, ?_⟩
  ext l
  have h1 := mfderiv_comp w ((h.contMDiff l).mdifferentiableAt (by simp))
    ((he w).contMDiffAt.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h1
  have h2 : fderiv ℝ (fun w => f l (e w)) w u = v l := (congr($h1 u)).trans (hτ l)
  rw [← h2]
  have h3 := (PiLp.proj 2 (fun _ : Fin j => ℝ) l).hasFDerivAt.comp w
    ((contDiff_comp_chart h he).differentiable (by simp) w).hasFDerivAt
  exact (congr($(h3.fderiv) u)).symm

/-- **The chord.**  Two parts of a regular zero set in a connected manifold are joined by the chord
`[-1, 1] × 0` of a chart, which meets the zero set only in its ends and is not tangent to it. -/
theorem exists_chord_chart [ConnectedSpace M] (h : IsRegularZeroSet I k f) (hE : 2 < finrank ℝ E)
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hW : finrank ℝ W + 1 = finrank ℝ E) {A B : Set M} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ∪ B = zeroSet f) (hd : Disjoint A B) (hAn : A.Nonempty) (hBn : B.Nonempty) :
    ∃ e : ℝ × W → M, IsLocalDiffeomorph 𝓘(ℝ, ℝ × W) I ∞ e ∧ Injective e ∧ e (-1, 0) ∈ A ∧
      e (1, 0) ∈ B ∧ (∀ u ∈ Ioo (-1 : ℝ) 1, e (u, 0) ∉ zeroSet f) ∧
      ∀ ε : ℝ, ε ^ 2 = 1 →
        fderiv ℝ (fun w => WithLp.toLp 2 fun l => f l (e w)) (ε, 0) (1, 0) ≠ 0 := by
  let V := EuclideanSpace ℝ (Fin (finrank ℝ E))
  obtain ⟨a₁, ha₁⟩ := hAn
  obtain ⟨b₁, hb₁⟩ := hBn
  obtain ⟨c, hc, hci, ⟨a₂, rfl⟩, ⟨b₂, rfl⟩⟩ := exists_chart_pair (I := I) (V := V) hE
    toEuclidean.symm (hd.ne_of_mem ha₁ hb₁)
  have hcc : Continuous c := hc.contMDiff.continuous
  obtain ⟨z, a, b, r, ha, hb, haz, hbz, hz⟩ := exists_touching_ball (hA.preimage hcc)
    (hB.preimage hcc) ⟨a₂, ha₁⟩ ⟨b₂, hb₁⟩
  have hab : a ≠ b := fun h => hd.ne_of_mem ha hb (congrArg c h)
  have hzero : ∀ x, c x ∈ zeroSet f ↔ x ∈ c ⁻¹' A ∨ x ∈ c ⁻¹' B := fun x => by
    rw [← hAB]
    rfl
  -- the coordinates in which the chord is `[-1, 1] × 0`
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : (ℝ × W) ≃L[ℝ] V, Λ (1, 0) = (1 / 2 : ℝ) • (b - a) := by
    let e : (ℝ × W) ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_prod, finrank_self, add_comm, hW, finrank_euclideanSpace_fin])
    obtain ⟨B, hB⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ)
      (x := e (1, 0)) (y := (1 / 2 : ℝ) • (b - a)) (by simp) (by simp [sub_eq_zero, hab.symm])
    exact ⟨e.trans B, hB⟩
  let m : V := (1 / 2 : ℝ) • (a + b)
  let ℓ : (ℝ × W) ≃ₘ⟮𝓘(ℝ, ℝ × W), 𝓘(ℝ, V)⟯ V :=
    { toEquiv := Λ.toEquiv.trans (Equiv.addRight m)
      contMDiff_toFun := (Λ.contDiff.add contDiff_const).contMDiff
      contMDiff_invFun := (Λ.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff }
  have hℓ : ∀ u : ℝ, ℓ (u, 0) = ((1 - u) / 2) • a + ((1 + u) / 2) • b := fun u => by
    have h1 : ℓ (u, 0) = Λ (u, 0) + m := rfl
    have h2 : ((u, 0) : ℝ × W) = u • (1, 0) := by simp
    rw [h1, h2, map_smul, hΛ]
    module
  have hℓ0 : ℓ (-1, 0) = a := by
    rw [hℓ]
    norm_num
  have hℓ1 : ℓ (1, 0) = b := by
    rw [hℓ]
    norm_num
  let F : V → EuclideanSpace ℝ (Fin j) := fun x => WithLp.toLp 2 fun l => f l (c x)
  have hF : ContDiff ℝ ∞ F := contDiff_comp_chart h hc
  have hFz : ∀ x, F x = 0 ↔ c x ∈ zeroSet f := fun x =>
    ⟨fun h0 l => congr($h0 l), fun h0 => by ext l; exact h0 l⟩
  have hFne : ∀ x ∈ ball z r, F x ≠ 0 := fun x hx h0 =>
    ((hzero x).1 ((hFz x).1 h0)).elim (hz x hx).1 (hz x hx).2
  have hstrict : ∀ x, HasStrictFDerivAt F (fderiv ℝ F x) x := fun x =>
    hF.contDiffAt.hasStrictFDerivAt (by simp)
  have hza := (hzero a).2 (Or.inl ha)
  have hzb := (hzero b).2 (Or.inr hb)
  have hcha : fderiv ℝ F a (b - a) ≠ 0 := apply_sub_ne_zero_of_ball (hstrict a)
    (surjective_fderiv_comp_chart h hc hza) ((hFz a).2 hza) haz hbz hab hFne
  have hchb : fderiv ℝ F b (b - a) ≠ 0 := fun h0 => apply_sub_ne_zero_of_ball (hstrict b)
    (surjective_fderiv_comp_chart h hc hzb) ((hFz b).2 hzb) hbz haz hab.symm hFne (by
      rw [← neg_sub, map_neg, h0, neg_zero])
  have hder : ∀ w, fderiv ℝ (fun w => WithLp.toLp 2 fun l => f l ((c ∘ ℓ) w)) w (1, 0) =
      (1 / 2 : ℝ) • fderiv ℝ F (ℓ w) (b - a) := fun w => by
    have h1 : HasFDerivAt ℓ (Λ : ℝ × W →L[ℝ] V) w := Λ.hasFDerivAt.add_const m
    have h2 := (hF.differentiable (by simp) (ℓ w)).hasFDerivAt.comp w h1
    rw [← map_smul, ← hΛ]
    exact congr($(h2.fderiv) (1, 0))
  refine ⟨c ∘ ℓ, fun w => IsLocalDiffeomorphAt.comp I M (ℓ.isLocalDiffeomorph w) (hc _),
    hci.comp ℓ.injective, by rwa [comp_apply, hℓ0], by rwa [comp_apply, hℓ1], fun u hu h0 => ?_,
    fun ε hε => ?_⟩
  · have h1 : ℓ (u, 0) ∈ ball z r := openSegment_subset_ball_of_ne (mem_closedBall.2 haz.le)
      (mem_closedBall.2 hbz.le) hab ⟨(1 - u) / 2, (1 + u) / 2, by linarith [hu.2], by
        linarith [hu.1], by ring, (hℓ u).symm⟩
    exact hFne _ h1 ((hFz _).2 h0)
  · rw [hder]
    refine smul_ne_zero (by norm_num) ?_
    rcases mul_self_eq_one_iff.1 ((pow_two ε).symm.trans hε) with rfl | rfl
    · rwa [hℓ1]
    · rwa [hℓ0]

/-- The coordinates along a chord: the chord, the directions of the zero set and the others. -/
abbrev ChordModel (k i : ℕ) := ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin i))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The tube.**  The functions are changed near the chord such that a tube joins the two parts of
the zero set between which it runs. -/
theorem exists_chord_tube {i : ℕ} {f : Fin (i + 1) → M → ℝ} (hk : k ≠ 0)
    (h : IsRegularZeroSet I k f)
    {e : ChordModel k i → M} (he : IsLocalDiffeomorph 𝓘(ℝ, ChordModel k i) I ∞ e)
    (hei : Injective e) (h0 : ∀ ε : ℝ, ε ^ 2 = 1 → e (ε, 0) ∈ zeroSet f)
    (hmid : ∀ u ∈ Ioo (-1 : ℝ) 1, e (u, 0) ∉ zeroSet f)
    (ht : ∀ ε : ℝ, ε ^ 2 = 1 →
      fderiv ℝ (fun w => WithLp.toLp 2 fun l => f l (e w)) (ε, 0) (1, 0) ≠ 0) :
    ∃ (f' : Fin (i + 1) → M → ℝ) (Φ : ChordModel k i → M) (U : Set (ChordModel k i)) (η ρ r : ℝ),
      IsRegularZeroSet I k f' ∧ IsOpen U ∧
      (∀ w ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ChordModel k i) I ∞ Φ w) ∧ InjOn Φ U ∧
      (∀ u, Φ (u, 0) = e (u, 0)) ∧ 0 < η ∧ 0 < r ∧ r < ρ ∧
      closedBall 0 (1 + η) ×ˢ closedBall 0 ρ ⊆ U ∧
      (∀ x ∉ Φ '' (closedBall 0 (1 + η) ×ˢ closedBall 0 ρ), ∀ l, f' l x = f l x) ∧
      ∀ w ∈ closedBall 0 (1 + η) ×ˢ closedBall 0 ρ,
        (Φ w ∈ zeroSet f ↔ w.1 ^ 2 = 1 ∧ w.2.2 = 0) ∧
        (Φ w ∈ zeroSet f' ↔ w.1 ^ 2 + tubeProfile r ‖w.2.1‖ = 1 ∧ w.2.2 = 0) := by
  let F : ChordModel k i → EuclideanSpace ℝ (Fin (i + 1)) := fun w =>
    WithLp.toLp 2 fun l => f l (e w)
  have hFz : ∀ w, F w = 0 ↔ e w ∈ zeroSet f := fun w =>
    ⟨fun h0 l => congr($h0 l), fun h0 => by ext l; exact h0 l⟩
  obtain ⟨R, A, q, hR, hfix, hbij, hA, hq, hAq, hqe, δ, hδ, hqa⟩ := exists_normalForm hk
    (V := EuclideanSpace ℝ (Fin i)) (by simp) (contDiff_comp_chart h he)
    (fun u hu h1 => hmid u hu ((hFz _).1 h1)) (fun ε hε => (hFz _).2 (h0 ε hε))
    (fun ε hε => surjective_fderiv_comp_chart h he (h0 ε hε)) ht
  -- a neighbourhood of the chord in which `R` is a diffeomorphism onto its image
  let U₁ : Set (ChordModel k i) :=
    {w | IsLocalDiffeomorphAt 𝓘(ℝ, ChordModel k i) 𝓘(ℝ, ChordModel k i) ∞ R w}
  have hloc : ∀ u : ℝ, (u, 0) ∈ U₁ := fun u =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun w => hR.contMDiff w)
      (by rw [mfderiv_eq_fderiv]; exact hbij u)
  have hU₁ : IsOpen U₁ := isOpen_iff_mem_nhds.2 fun w ⟨Ψ, hw, hΨ⟩ =>
    mem_of_superset (Ψ.open_source.mem_nhds hw) fun x hx => ⟨Ψ, hx, hΨ⟩
  let C : Set (ChordModel k i) := Icc (-1 : ℝ) 1 ×ˢ {0}
  have hC : IsCompact C := isCompact_Icc.prod isCompact_singleton
  obtain ⟨U₂, hU₂, hCU, hinj⟩ : ∃ t, IsOpen t ∧ C ⊆ t ∧ InjOn R t := by
    refine InjOn.exists_isOpen_superset ?_ hC (fun w _ => hR.continuous.continuousAt) ?_
    · rintro ⟨u, x⟩ ⟨-, rfl⟩ ⟨v, y⟩ ⟨-, rfl⟩ huv
      rwa [hfix, hfix] at huv
    · rintro ⟨u, x⟩ ⟨-, rfl⟩
      obtain ⟨Ψ, hw, hΨ⟩ := hloc u
      exact ⟨Ψ.source, Ψ.open_source.mem_nhds hw, Ψ.toPartialEquiv.injOn.congr hΨ.symm⟩
  obtain ⟨η, ρ, r, q', hη, hr, hρ, hK, hq', hout, hin⟩ := exists_tube_model hq hqe (fun u hu => by
      rw [hqa u ((abs_lt.2 hu).trans (by linarith))]
      nlinarith [hu.1, hu.2]) (hU₂.inter hU₁) fun u hu => ⟨hCU ⟨hu, rfl⟩, hloc u⟩
  have hΦ : ∀ w ∈ U₂ ∩ U₁, IsLocalDiffeomorphAt 𝓘(ℝ, ChordModel k i) I ∞ (e ∘ R) w := fun w hw =>
    IsLocalDiffeomorphAt.comp I M hw.2 (he _)
  have hΦi : InjOn (e ∘ R) (U₂ ∩ U₁) := (hei.comp_injOn hinj).mono inter_subset_left
  have hFR : ∀ w, e (R w) ∈ zeroSet f ↔ q w = 0 := fun w => by
    rw [← hFz, show F (R w) = A w (q w) from hAq w]
    exact (A w).map_eq_zero_iff
  let P : EuclideanSpace ℝ (Fin (i + 1)) ≃L[ℝ] (Fin (i + 1) → ℝ) := EuclideanSpace.equiv _ ℝ
  let g : ChordModel k i → Fin (i + 1) → ℝ := fun w => P (A w (q' w))
  have hg : ContDiff ℝ ∞ g := P.contDiff.comp (hA.clm_apply hq')
  have hg0 : ∀ w, g w = 0 ↔ q' w = 0 := fun w =>
    P.map_eq_zero_iff.trans (A w).map_eq_zero_iff
  obtain ⟨f', hf', hf'in, hf'out⟩ := h.exists_replace (hU₂.inter hU₁) hΦ hΦi
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) hK hg
    (fun w _ hwK l => by
      have h1 := hAq w
      rw [← hout w hwK] at h1
      exact congr($h1 l).symm)
    fun w hw hw0 => by
      have hq0 := (hg0 w).1 hw0
      have h1 := (hA.differentiable (by simp) w).hasFDerivAt.clm_apply
        (hq'.differentiable (by simp) w).hasFDerivAt
      rw [hq0, map_zero, add_zero] at h1
      have h2 := P.hasFDerivAt.comp w h1
      rw [show fderiv ℝ g w = _ from h2.fderiv]
      exact P.surjective.comp ((A w).surjective.comp ((hin w hw).2.2 hq0))
  refine ⟨f', e ∘ R, U₂ ∩ U₁, η, ρ, r, hf', hU₂.inter hU₁, hΦ, hΦi, fun u => congrArg e (hfix u),
    hη, hr, hρ, hK, hf'out, fun w hw => ⟨(hFR w).trans (hin w hw).1, ?_⟩⟩
  rw [← (hin w hw).2.1, ← hg0]
  exact ⟨fun h1 => funext fun l => (hf'in w (hK hw) l).symm.trans (h1 l),
    fun h1 l => (hf'in w (hK hw) l).trans (congrFun h1 l)⟩

end HandleCalculus.Gompf
