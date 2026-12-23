/-
The crossings of the thickened circles of the handles of a presentation field.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Box
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.Crossing
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.Frontier
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.NodeField
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.Orbits

/-!
# Crossings in the handles and in the shell

Backwards the orbits from the circle of radius `5/8` in a handle, thickened by a tenth, meet each
larger first radius up to one once, with second radius at most a quarter, and the orbits from
points of the sphere clear of the discs meet each radius down to `ρ` once, keeping clear of them.

## Main definitions

* `HandleCalculus.Presentation.coreRadius`, `ballRadius`: the radii passed through;
* `HandleCalculus.Presentation.startSide`: the thickened circle.

## Main results

* `HandleCalculus.Presentation.Data.IsNodeField.exists_coreCrossing`, `exists_shellCrossing`.
-/

noncomputable section

open Set Metric Filter Function Canon
open scoped Manifold ContDiff Topology
open Kirby (secondCoord hollowBall)
open HandleCalculus.HollowModel (hollowFun mem_hollowBall_iff)

namespace HandleCalculus.Presentation

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The first radius: one up to the parameter `1/2`, down to `5/8` from the parameter one. -/
def coreRadius (u : ℝ) : ℝ := 1 - 3 / 8 * Real.smoothTransition (2 * u - 1)

/-- The radius: `ρ` up to the parameter zero, up to one from the parameter `1/2`. -/
def ballRadius (ρ u : ℝ) : ℝ := ρ + (1 - ρ) * Real.smoothTransition (2 * u)

theorem coreRadius_mem (u : ℝ) : coreRadius u ∈ Icc (5 / 8) 1 := by
  have h0 := Real.smoothTransition.nonneg (2 * u - 1)
  have h1 := Real.smoothTransition.le_one (2 * u - 1)
  unfold coreRadius
  constructor <;> linarith

theorem contDiff_coreRadius : ContDiff ℝ ∞ coreRadius :=
  contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)))

theorem coreRadius_zero : coreRadius 0 = 1 := by
  simp [coreRadius, Real.smoothTransition.zero_of_nonpos]

theorem coreRadius_one : coreRadius 1 = 5 / 8 := by
  rw [coreRadius, Real.smoothTransition.one_of_one_le (by norm_num)]; norm_num

theorem ballRadius_mem {ρ : ℝ} (hρ : ρ ≤ 1) (u : ℝ) : ballRadius ρ u ∈ Icc ρ 1 := by
  have h0 := Real.smoothTransition.nonneg (2 * u)
  have h1 := Real.smoothTransition.le_one (2 * u)
  unfold ballRadius
  constructor <;> nlinarith

theorem contDiff_ballRadius (ρ : ℝ) : ContDiff ℝ ∞ (ballRadius ρ) :=
  contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul contDiff_id)))

theorem ballRadius_zero (ρ : ℝ) : ballRadius ρ 0 = ρ := by
  simp [ballRadius, Real.smoothTransition.zero_of_nonpos]

theorem ballRadius_one (ρ : ℝ) : ballRadius ρ 1 = 1 := by
  rw [ballRadius, Real.smoothTransition.one_of_one_le (by norm_num)]; ring

/-- The circle of radius `5/8` thickened by a tenth. -/
def startSide (z : ℝ × ℂ) : ℂ × ℂ :=
  ((5 / 8 : ℝ) • (Circle.exp z.1 : ℂ), (1 / 10 : ℝ) • Cerf.squash z.2)

theorem norm_startSide (z : ℝ × ℂ) :
    ‖(startSide z).1‖ = 5 / 8 ∧ ‖(startSide z).2‖ ≤ 1 / 10 := by
  have := Cerf.norm_squash_lt_one z.2
  simp only [startSide, norm_smul, Circle.norm_coe]
  norm_num
  linarith

theorem startSide_mem (z : ℝ × ℂ) : startSide z ∈ bidisc :=
  ⟨mem_closedBall_zero_iff.2 (by linarith [(norm_startSide z).1]),
    mem_closedBall_zero_iff.2 (by linarith [(norm_startSide z).2])⟩

theorem contDiff_startSide : ContDiff ℝ ∞ startSide := by
  have h1 : ContDiff ℝ ∞ fun z : ℝ × ℂ => (Circle.exp z.1 : ℂ) := by
    simp only [Circle.coe_exp]
    exact ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp
  exact (h1.const_smul (5 / 8 : ℝ)).prodMk
    ((Cerf.contDiff_squash.comp contDiff_snd).const_smul (1 / 10 : ℝ))

/-- The thickened circle is immersed. -/
theorem injective_fderiv_startSide (z : ℝ × ℂ) : Injective (fderiv ℝ startSide z) := by
  set K : ℂ × ℂ → ℝ × ℂ := fun q =>
    (((8 / 5 : ℝ) • q.1 * (Circle.exp (-z.1) : ℂ)).im, Cerf.unsquash ((10 : ℝ) • q.2))
  have hK : DifferentiableAt ℝ K (startSide z) := by
    refine DifferentiableAt.prodMk (Complex.imCLM.differentiableAt.comp _
      ((differentiableAt_fst.const_smul (8 / 5 : ℝ)).mul (differentiableAt_const _))) ?_
    refine DifferentiableAt.comp (g := Cerf.unsquash) _ ?_
      ((differentiableAt_snd (𝕜 := ℝ) (p := startSide z)).const_smul (10 : ℝ))
    refine (Cerf.contDiffAt_unsquash ?_).differentiableAt (by simp)
    rw [startSide, smul_smul]
    norm_num
    exact Cerf.norm_squash_lt_one _
  have e : K ∘ startSide = fun q => (Real.sin (q.1 - z.1), q.2) := funext fun q => by
    refine Prod.ext ?_ ?_
    · show ((8 / 5 : ℝ) • (5 / 8 : ℝ) • (Circle.exp q.1 : ℂ) * (Circle.exp (-z.1) : ℂ)).im = _
      rw [smul_smul, show (8 / 5 : ℝ) * (5 / 8) = 1 by norm_num, one_smul, ← Circle.coe_mul,
        ← Circle.exp_add, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sub_eq_add_neg]
    · show Cerf.unsquash ((10 : ℝ) • ((1 / 10 : ℝ) • Cerf.squash q.2)) = q.2
      rw [smul_smul]
      norm_num
  have hd : HasFDerivAt (fun q : ℝ × ℂ => (Real.sin (q.1 - z.1), q.2))
      (ContinuousLinearMap.id ℝ (ℝ × ℂ)) z := by
    have h2 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).sub_const z.1).sin.prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
    simpa [ContinuousLinearMap.fst_prod_snd] using h2
  have h3 := (hK.hasFDerivAt.comp z
    (contDiff_startSide.differentiable (by simp) z).hasFDerivAt).unique (e ▸ hd)
  intro u v huv
  have h4 : ∀ x, fderiv ℝ K (startSide z) (fderiv ℝ startSide z x) = x := fun x =>
    DFunLike.congr_fun h3 x
  exact ((h4 u).symm.trans (congrArg (fderiv ℝ K (startSide z)) huv)).trans (h4 v)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- The inverse of a map carries immersed points to immersed points. -/
theorem injective_fderiv_inv_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → M} {K U : Set E} {e : M → E}
    (hf : IsInverseNhds 4 f K U e) {P : F → M} {z : F} {q : E} (hq : q ∈ U) (hPz : P z = f q)
    (hP : MDifferentiableAt 𝓘(ℝ, F) (𝓡 4) P z)
    (hinj : Injective (mfderiv 𝓘(ℝ, F) (𝓡 4) P z)) : Injective (fderiv ℝ (e ∘ P) z) := by
  have he : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E) e (P z) := hPz ▸ hf.mdifferentiableAt_inv hq
  rw [← mfderiv_eq_fderiv, mfderiv_comp z he hP]
  have key : Injective (mfderiv (𝓡 4) 𝓘(ℝ, E) e (P z)) := by
    rw [hPz]
    intro a b hab
    obtain ⟨a', rfl⟩ := (hf.bijective_mfderiv q hq).2 a
    obtain ⟨b', rfl⟩ := (hf.bijective_mfderiv q hq).2 b
    rw [show a' = b' from (hf.mfderiv_inv_apply hq a').symm.trans
      (hab.trans (hf.mfderiv_inv_apply hq b'))]
  exact key.comp hinj

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- A map carries immersed points of its neighbourhood to immersed points. -/
theorem injective_mfderiv_comp_inverse {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → M} {K U : Set E} {e : M → E}
    (hf : IsInverseNhds 4 f K U e) {P : F → E} {z : F} (hq : P z ∈ U)
    (hP : DifferentiableAt ℝ P z) (hinj : Injective (fderiv ℝ P z)) :
    Injective (mfderiv 𝓘(ℝ, F) (𝓡 4) (f ∘ P) z) := by
  rw [mfderiv_comp z (hf.mdifferentiableAt hq) hP.mdifferentiableAt, mfderiv_eq_fderiv]
  exact (hf.bijective_mfderiv _ hq).1.comp hinj

namespace Data.IsNodeField

variable {o : Manifold.Orientation (𝓡 4) M} {m k : ℕ}
  {t : Fin m → Circle × closedBall (0 : ℂ) 1 → S3} {c : Fin k → ℂ} {ε : ℝ}
  {D : Data M o t c ε} {f : M → ℝ} {X : M → E4} {φ : ℝ → M → M} {h : M → ℝ} {μ ν ρ : ℝ}
  (H : D.IsNodeField f X φ h μ ν ρ)

omit [T2Space M] in
private theorem tendsto_backwards :
    Tendsto (fun s : ℝ => -s) (𝓝[>] 0) (𝓝[<] 0) :=
  tendsto_nhdsWithin_iff.2
    ⟨tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (continuous_neg (G := ℝ)).tendsto 0),
      eventually_nhdsWithin_of_forall fun s (hs : 0 < s) => neg_neg_of_pos hs⟩

include H

/-- Backwards the orbits from the thickened circle of a handle meet each first radius up to one in
a smooth immersed family, with second radius at most a quarter. -/
theorem exists_coreCrossing (j : Fin m) :
    ∃ A : ℝ × ℝ × ℂ → ℂ × ℂ, ContDiff ℝ ∞ A ∧
      (∀ z, ‖(A z).1‖ = coreRadius z.1 ∧ ‖(A z).2‖ ≤ 1 / 4 ∧
        (coreRadius z.1 = 5 / 8 → A z = startSide z.2) ∧
        ∃ s, φ s (D.η j (A z)) = D.η j (startSide z.2)) ∧
      (∀ u p p', A (u, p) = A (u, p') ↔ startSide p = startSide p') ∧
      ∀ u p, Injective (fderiv ℝ (fun p => A (u, p)) p) := by
  set hη := D.ηinv_spec j
  set S : Set M := D.η j '' {q ∈ bidisc | 1 / 2 ≤ ‖q.1‖ ∧ ‖q.2‖ ≤ 1 / 4}
  set F : M → ℝ := fun x => -D.coreFun j x
  have hX := H.isPseudoGradient.contMDiff_field
  have hFU : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) 1 F (D.η j '' D.handleNhds j) :=
    (D.contMDiffOn_coreFun j).neg
  set O : Set M := {x ∈ D.η j '' D.handleNhds j | 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) F x (X x)}
  have hO : IsOpen O := (continuousOn_rate hX hη.isOpen_image hFU).isOpen_inter_preimage
    hη.isOpen_image isOpen_Ioi
  have hFeq : ∀ x, differential (𝓡 4) 𝓘(ℝ, ℝ) F x (X x) =
      -differential (𝓡 4) 𝓘(ℝ, ℝ) (D.coreFun j) x (X x) := fun x =>
    DFunLike.congr_fun (mfderiv_neg (f := D.coreFun j) (x := x)) (X x)
  have hSO : S ⊆ O := by
    rintro _ ⟨q, ⟨hq, h1, h2⟩, rfl⟩
    exact ⟨mem_image_of_mem _ (hη.subset hq),
      (hFeq _).symm ▸ neg_pos.2 (H.core_neg j q hq h1 (by linarith))⟩
  have hF' : ∀ x ∈ S, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ F x := by
    rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
    exact ((((contDiff_fst (E := ℂ) (F := ℂ)).norm_sq ℝ).sub contDiff_const).neg).contMDiff
      |>.contMDiffAt.comp (D.η j q) (hη.contMDiffAt_inv q hq)
  have hS : IsCompact S := by
    refine IsCompact.image_of_continuousOn ?_
      (hη.contMDiffOn.continuousOn.mono fun q hq => hη.subset hq.1)
    exact ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)).inter_right
      ((isClosed_le continuous_const continuous_fst.norm).inter
        (isClosed_le continuous_snd.norm continuous_const))
  have hcoord : ∀ q ∈ bidisc, D.ηinv j (D.η j q) = q := fun q hq => hη.leftInvOn (hη.subset hq)
  have hinv : ∀ x ∈ S, 0 < F x → ∀ᶠ s in 𝓝[>] (0 : ℝ), φ (-s) x ∈ S := by
    rintro _ ⟨q, ⟨hq, h1, h2⟩, rfl⟩ hpos
    simp only [F, coreFun, hcoord q hq] at hpos
    have hlt : ‖q.1‖ < 1 := by nlinarith [norm_nonneg q.1]
    have hmem := mem_image_of_mem (D.η j) (hη.subset hq)
    have hmd : ∀ {G : M → ℝ}, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) 1 G (D.η j '' D.handleNhds j) →
        MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) G (φ 0 (D.η j q)) := fun hG => by
      rw [H.isFlow.map_zero]
      exact ((hG _ hmem).contMDiffAt (hη.isOpen_image.mem_nhds hmem)).mdifferentiableAt one_ne_zero
    have hcore := tendsto_backwards.eventually (eventually_lt_of_rate_neg H.isFlow
      (hmd (D.contMDiffOn_coreFun j))
      (by rw [H.isFlow.map_zero]; exact H.core_neg j q hq h1 (by linarith))).2
    have hc : Tendsto (fun s => D.ηinv j (φ (-s) (D.η j q))) (𝓝[>] 0) (𝓝 q) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have h0 := ((hη.contMDiffAt_inv q hq).continuousAt.tendsto).comp
        (show Tendsto (fun s => φ (-s) (D.η j q)) (𝓝 0) (𝓝 (D.η j q)) by
          simpa [H.isFlow.map_zero] using (continuous_backwards H.isFlow (D.η j q)).tendsto 0)
      rwa [hcoord q hq] at h0
    have hU : ∀ᶠ s in 𝓝[>] (0 : ℝ), φ (-s) (D.η j q) ∈ D.η j '' D.handleNhds j :=
      ((continuous_backwards H.isFlow (D.η j q)).continuousAt.eventually_mem
        (hη.isOpen_image.mem_nhds (by rwa [neg_zero, H.isFlow.map_zero]))).filter_mono
        nhdsWithin_le_nhds
    have hside : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖(D.ηinv j (φ (-s) (D.η j q))).2‖ ≤ 1 / 4 := by
      rcases h2.lt_or_eq with hlt' | heq
      · exact (((continuous_snd.norm.tendsto q).comp hc).eventually
          (eventually_le_nhds hlt'))
      · filter_upwards [tendsto_backwards.eventually (eventually_lt_of_rate_pos H.isFlow
          (hmd (D.contMDiffOn_sideFun j))
          (by rw [H.isFlow.map_zero]; exact H.side_pos j q hq heq.ge)).2] with s hs
        simp only [H.isFlow.map_zero, sideFun, hcoord q hq, heq] at hs
        nlinarith [norm_nonneg (D.ηinv j (φ (-s) (D.η j q))).2]
    filter_upwards [hcore, hside, hU, ((continuous_fst.norm.tendsto q).comp hc).eventually
      (eventually_le_nhds hlt)] with s hs hb ⟨y, hy, hye⟩ ha
    simp only [H.isFlow.map_zero, coreFun, hcoord q hq] at hs
    simp only [comp_apply, ← hye, hη.leftInvOn hy] at hs hb ha
    have : 1 / 2 ≤ ‖y.1‖ := by nlinarith [norm_nonneg y.1]
    exact ⟨y, ⟨⟨mem_closedBall_zero_iff.2 ha, mem_closedBall_zero_iff.2 (by linarith)⟩, this, hb⟩,
      hye⟩
  set Q : ℝ × ℝ × ℂ → M := fun z => D.η j (startSide z.2)
  have hQ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓡 4) ∞ Q := fun z =>
    (hη.contMDiffAt _ (startSide_mem z.2)).comp z
      (contDiff_startSide.comp contDiff_snd).contMDiff.contMDiffAt
  have hQS : ∀ z, Q z ∈ S := fun z => mem_image_of_mem _ ⟨startSide_mem z.2,
    by linarith [(norm_startSide z.2).1], by linarith [(norm_startSide z.2).2]⟩
  have hQv : ∀ z, F (Q z) = 1 - (5 / 8) ^ 2 := fun z => by
    simp only [F, Q, coreFun, hcoord _ (startSide_mem z.2), (norm_startSide z.2).1, neg_sub]
  obtain ⟨P', hP', hPz', hPiff', hPd'⟩ := exists_crossingFamily hX H.isFlow hO
    (hFU.mono fun x hx => hx.1) (fun x hx => hx.2) hS hSO hF' hinv (Q := fun _ : Unit => Q)
    (fun _ => hQ) (fun _ => hQS) (fun _ => hQv)
    (R := fun u => 1 - coreRadius u ^ 2) (contDiff_const.sub (contDiff_coreRadius.pow 2))
    (fun u => by nlinarith [(coreRadius_mem u).1, (coreRadius_mem u).2])
    (fun u => by nlinarith [(coreRadius_mem u).1, (coreRadius_mem u).2])
  have hP := hP' ()
  have hPz := hPz' ()
  have hPiff := hPiff' () ()
  have hPd := hPd' ()
  clear hP' hPz' hPiff' hPd'
  generalize P' () = P at hP hPz hPiff hPd
  have hA : ∀ z, D.ηinv j (P z) ∈ bidisc ∧ D.η j (D.ηinv j (P z)) = P z ∧
      ‖(D.ηinv j (P z)).2‖ ≤ 1 / 4 ∧ ‖(D.ηinv j (P z)).1‖ = coreRadius z.1 := fun z => by
    obtain ⟨⟨y, ⟨hy, -, hy2⟩, hye⟩, hval, -⟩ := hPz z
    simp only [F, coreFun, ← hye, hcoord y hy] at hval
    rw [← hye, hcoord y hy]
    exact ⟨hy, rfl, hy2, by nlinarith [norm_nonneg y.1, (coreRadius_mem z.1).1]⟩
  refine ⟨fun z => D.ηinv j (P z), ?_, fun z => ⟨(hA z).2.2.2, (hA z).2.2.1, fun hr => ?_, ?_⟩,
    fun u p p' => ?_, fun u p => ?_⟩
  · refine contMDiff_iff_contDiff.1 fun z => ?_
    have := hη.contMDiffAt_inv _ (hA z).1
    rw [(hA z).2.1] at this
    exact this.comp z (hP z)
  · show D.ηinv j (P z) = _
    rw [(hPz z).2.2.1 (by simp [hr])]
    exact hcoord _ (startSide_mem z.2)
  · obtain ⟨s, hs⟩ := (hPz z).2.2.2
    exact ⟨s, by rw [(hA z).2.1]; exact hs⟩
  · constructor
    · intro e
      have e' : P (u, p) = P (u, p') := by
        rw [← (hA (u, p)).2.1, ← (hA (u, p')).2.1]
        exact congrArg (D.η j) e
      exact (D.copy.handle_eq (startSide_mem p) (startSide_mem p') ((hPiff u p p').1 e')).2
    · intro e
      exact congrArg (D.ηinv j) ((hPiff u p p').2 (congrArg (D.η j) e))
  · refine injective_fderiv_inv_comp hη (hη.subset (hA (u, p)).1) (hA (u, p)).2.1.symm
      ((hP.comp (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiable (by simp) p) ?_
    exact hPd u p (injective_mfderiv_comp_inverse hη (hη.subset (startSide_mem p))
      (contDiff_startSide.differentiable (by simp) p) (injective_fderiv_startSide p))

/-- Backwards the orbits from a family of points of the sphere clear of the bumps meet each radius
down to `ρ` in a smooth family as immersed as the first, which keeps the distance `√σ` from the
centres. -/
theorem exists_shellCrossing {σ : ℝ} (hνσ : ν ≤ σ)
    (hpos : ∀ q ∈ hollowBall (range c) ε, ρ ≤ ‖q‖ → ∀ l, ‖secondCoord q - c l‖ ^ 2 = σ →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (D.ballFun (some l)) (D.g q) (X (D.g q)))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*}
    {Q : ι → ℝ × E → M} (hQ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × E) (𝓡 4) ∞ (Q i))
    (hQS : ∀ i z, ∃ q ∈ hollowBall (range c) ε, ‖q‖ = 1 ∧
      (∀ l, σ ≤ ‖secondCoord q - c l‖ ^ 2) ∧ D.g q = Q i z) :
    ∃ B : ι → ℝ × E → E4, (∀ i, ContDiff ℝ ∞ (B i)) ∧
      (∀ i z, B i z ∈ hollowBall (range c) ε ∧ ‖B i z‖ = ballRadius ρ z.1 ∧
        (∀ l, σ ≤ ‖secondCoord (B i z) - c l‖ ^ 2) ∧
        (ballRadius ρ z.1 = 1 → D.g (B i z) = Q i z) ∧ ∃ s, φ s (D.g (B i z)) = Q i z) ∧
      (∀ i i' u p p', B i (u, p) = B i' (u, p') ↔ Q i (u, p) = Q i' (u, p')) ∧
      ∀ i u p, Injective (mfderiv 𝓘(ℝ, E) (𝓡 4) (fun p => Q i (u, p)) p) →
        Injective (fderiv ℝ (fun p => B i (u, p)) p) := by
  set hg := D.ginv_spec
  set S : Set M := D.g ''
    {q ∈ hollowBall (range c) ε | ρ ≤ ‖q‖ ∧ ∀ l, σ ≤ ‖secondCoord q - c l‖ ^ 2}
  set F := D.ballFun none
  have hX := H.isPseudoGradient.contMDiff_field
  have hρ1 : ρ ≤ 1 := H.isCutData.lt_one.le
  have hρ0 : 0 < ρ := H.isCutData.pos
  have hεσ : ε ^ 2 < σ := (H.isCutData.sq_lt.trans H.isCutData.lt).trans_le hνσ
  set O : Set M := {x ∈ D.g '' D.ballNhds | 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) F x (X x)}
  have hO : IsOpen O := (continuousOn_rate hX hg.isOpen_image
    (D.contMDiffOn_ballFun none)).isOpen_inter_preimage hg.isOpen_image isOpen_Ioi
  have hSO : S ⊆ O := by
    rintro _ ⟨q, ⟨hq, hr, hc⟩, rfl⟩
    exact ⟨mem_image_of_mem _ (hg.subset hq),
      H.shell_pos q hq hr fun l => hνσ.trans (hc l)⟩
  have hF' : ∀ x ∈ S, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ F x := by
    rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
    exact (HollowModel.contDiff_hollowFun none).contMDiff.contMDiffAt.comp (D.g q)
      (hg.contMDiffAt_inv q hq)
  have hS : IsCompact S := by
    refine IsCompact.image_of_continuousOn ?_
      (hg.contMDiffOn.continuousOn.mono fun q hq => hg.subset hq.1)
    refine (Kirby.isCompact_hollowBall (range c) ε).inter_right ?_
    refine (isClosed_le continuous_const continuous_norm).inter ?_
    show IsClosed {q : E4 | ∀ l, σ ≤ ‖secondCoord q - c l‖ ^ 2}
    rw [ofPred_forall]
    exact isClosed_iInter fun l => isClosed_le continuous_const
      ((Kirby.Straightening.continuous_secondCoord'.sub continuous_const).norm.pow 2)
  have hcoord : ∀ q ∈ hollowBall (range c) ε, D.ginv (D.g q) = q := fun q hq =>
    hg.leftInvOn (hg.subset hq)
  have hinv : ∀ x ∈ S, ρ ^ 2 - 1 < F x → ∀ᶠ s in 𝓝[>] (0 : ℝ), φ (-s) x ∈ S := by
    rintro _ ⟨q, ⟨hq, hr, hc⟩, rfl⟩ hgt
    have hlt : ρ < ‖q‖ := by
      simp only [F, ballFun, hcoord q hq, hollowFun] at hgt
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg q) (by linarith)
    have hmem := mem_image_of_mem D.g (hg.subset hq)
    have hmd : ∀ a, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (D.ballFun a) (φ 0 (D.g q)) := fun a => by
      rw [H.isFlow.map_zero]
      exact ((D.contMDiffOn_ballFun a _ hmem).contMDiffAt
        (hg.isOpen_image.mem_nhds hmem)).mdifferentiableAt one_ne_zero
    have hrad := tendsto_backwards.eventually (eventually_lt_of_rate_pos H.isFlow (hmd none)
      (by rw [H.isFlow.map_zero]; exact H.shell_pos q hq hr fun l => hνσ.trans (hc l))).2
    have hback : Tendsto (fun s => φ (-s) (D.g q)) (𝓝[>] 0) (𝓝 (D.g q)) :=
      tendsto_nhdsWithin_of_tendsto_nhds <| by
        simpa [H.isFlow.map_zero] using (continuous_backwards H.isFlow (D.g q)).tendsto 0
    have hcen : ∀ l, ∀ᶠ s in 𝓝[>] (0 : ℝ),
        σ ≤ ‖secondCoord (D.ginv (φ (-s) (D.g q))) - c l‖ ^ 2 := fun l => by
      rcases (hc l).eq_or_lt with e | e
      · filter_upwards [tendsto_backwards.eventually (eventually_lt_of_rate_pos H.isFlow
          (hmd (some l))
          (by rw [H.isFlow.map_zero]; exact hpos q hq hr l e.symm)).2] with s hs
        simp only [ballFun, H.isFlow.map_zero, hcoord q hq, hollowFun] at hs
        linarith
      · have hev : ∀ᶠ p in 𝓝 q, σ ≤ ‖secondCoord p - c l‖ ^ 2 :=
          (((Kirby.Straightening.continuous_secondCoord'.sub continuous_const).norm.pow 2).tendsto
            q).eventually (eventually_ge_nhds e)
        filter_upwards [hback.eventually (D.eventually_ginv (hg.subset hq) hev)] with s hs
          using hs.1
    filter_upwards [hrad, eventually_all.2 hcen, hback.eventually (D.eventually_ginv
      (hg.subset hq) ((continuous_norm.tendsto q).eventually (eventually_ge_nhds hlt)))]
      with s h1 h2 h3
    refine ⟨D.ginv (φ (-s) (D.g q)), ⟨(mem_hollowBall_iff D.config.2.1).2 ?_, h3.1, h2⟩, h3.2⟩
    rintro (_ | l)
    · simp only [ballFun, H.isFlow.map_zero, hcoord q hq] at h1
      exact h1.le.trans ((mem_hollowBall_iff D.config.2.1).1 hq none)
    · simp only [hollowFun]
      linarith [h2 l]
  have hQS' : ∀ i z, Q i z ∈ S ∧ F (Q i z) = 0 := fun i z => by
    obtain ⟨q, hq, hn, hc, e⟩ := hQS i z
    refine ⟨⟨q, ⟨hq, hρ1.trans hn.ge, hc⟩, e⟩, ?_⟩
    simp only [F, ballFun, ← e, hcoord q hq, hollowFun, hn, one_pow, sub_self]
  obtain ⟨P, hP, hPz, hPiff, hPd⟩ := exists_crossingFamily hX H.isFlow hO
    ((D.contMDiffOn_ballFun none).mono fun x hx => hx.1) (fun x hx => hx.2) hS hSO hF' hinv
    hQ (fun i z => (hQS' i z).1) (fun i z => (hQS' i z).2)
    (R := fun u => ballRadius ρ u ^ 2 - 1) (((contDiff_ballRadius ρ).pow 2).sub contDiff_const)
    (fun u => by nlinarith [(ballRadius_mem hρ1 u).1])
    (fun u => by nlinarith [(ballRadius_mem hρ1 u).1, (ballRadius_mem hρ1 u).2])
  have hB : ∀ i z, D.ginv (P i z) ∈ hollowBall (range c) ε ∧ D.g (D.ginv (P i z)) = P i z ∧
      (∀ l, σ ≤ ‖secondCoord (D.ginv (P i z)) - c l‖ ^ 2) ∧
      ‖D.ginv (P i z)‖ = ballRadius ρ z.1 := fun i z => by
    obtain ⟨⟨y, ⟨hy, -, hy2⟩, hye⟩, hval, -⟩ := hPz i z
    simp only [ballFun, ← hye, hcoord y hy, hollowFun] at hval
    rw [← hye, hcoord y hy]
    exact ⟨hy, rfl, hy2, by nlinarith [norm_nonneg y, (ballRadius_mem hρ1 z.1).1]⟩
  refine ⟨fun i z => D.ginv (P i z), fun i => ?_, fun i z => ⟨(hB i z).1, (hB i z).2.2.2,
    (hB i z).2.2.1, fun hr => ?_, ?_⟩, fun i i' u p p' => ?_, fun i u p hinj => ?_⟩
  · refine contMDiff_iff_contDiff.1 fun z => ?_
    have := hg.contMDiffAt_inv _ (hB i z).1
    rw [(hB i z).2.1] at this
    exact this.comp z (hP i z)
  · rw [(hB i z).2.1]
    exact (hPz i z).2.2.1 (by simp [hr])
  · obtain ⟨s, hs⟩ := (hPz i z).2.2.2
    exact ⟨s, by rw [(hB i z).2.1]; exact hs⟩
  · refine ⟨fun e => (hPiff i i' u p p').1 ?_,
      fun e => congrArg D.ginv ((hPiff i i' u p p').2 e)⟩
    rw [← (hB i (u, p)).2.1, ← (hB i' (u, p')).2.1]
    exact congrArg D.g e
  · exact injective_fderiv_inv_comp hg (hg.subset (hB i (u, p)).1) (hB i (u, p)).2.1.symm
      (((hP i).comp (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiable (by simp) p)
      (hPd i u p hinj)

end Data.IsNodeField

end HandleCalculus.Presentation

end
