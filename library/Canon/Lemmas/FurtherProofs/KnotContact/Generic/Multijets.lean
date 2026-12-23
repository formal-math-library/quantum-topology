/-
General position of the jets of a family of knots at several parameters.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.RegularParameters
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.WaveJets
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Jets of a family of knots at several parameters

Trigonometric polynomials move the jets of a family of knots at up to three points in all
directions.  So for almost all of them a condition on these jets and on a moving point is met
transversely.

## Main results

* `KnotContact.contDiff_jet`: the jets of a smooth family of curves are smooth.
* `KnotContact.ae_surjective_jets`: almost all changes of a family are in general position.
-/

open Set Filter Topology MeasureTheory Function
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

/-- The jets of a smooth family of curves are smooth. -/
theorem contDiff_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : E × ℝ → Space}
    (hγ : ContDiff ℝ ∞ γ) : ContDiff ℝ ∞ fun x : E × ℝ => jet (fun r => γ (x.1, r)) x.2 := by
  have h : ∀ {γ : E × ℝ → Space}, ContDiff ℝ ∞ γ →
      ContDiff ℝ ∞ fun x : E × ℝ => deriv (fun r => γ (x.1, r)) x.2 := fun hγ =>
    ContDiff.fderiv_apply (f := fun (x : E × ℝ) r => _) (hγ.comp (contDiff_fst.fst.prodMk
      contDiff_snd)) contDiff_snd (contDiff_const (c := (1 : ℝ))) (by simp)
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact hγ
  · exact h hγ
  · exact h (h hγ)

/-- Jets are additive. -/
theorem jet_add {γ δ : ℝ → Space} (hγ : ContDiff ℝ ∞ γ) (hδ : ContDiff ℝ ∞ δ) (s : ℝ) :
    jet (fun r => γ r + δ r) s = jet γ s + jet δ s := by
  have h : ∀ {γ δ : ℝ → Space}, ContDiff ℝ ∞ γ → ContDiff ℝ ∞ δ →
      deriv (fun r => γ r + δ r) = fun r => deriv γ r + deriv δ r := fun hγ hδ =>
    funext fun r => deriv_fun_add (hγ.differentiable (by simp) r) (hδ.differentiable (by simp) r)
  funext i
  fin_cases i
  · rfl
  · exact congrFun (h hγ hδ) s
  · show deriv (deriv fun r => γ r + δ r) s = _
    rw [h hγ hδ]
    exact congrFun (h (hγ.iterate_deriv 1) (hδ.iterate_deriv 1)) s

/-- Jets are homogeneous. -/
theorem jet_smul {γ : ℝ → Space} (b s : ℝ) : jet (fun r => b • γ r) s = b • jet γ s := by
  have h : ∀ {γ : ℝ → Space}, deriv (fun r => b • γ r) = fun r => b • deriv γ r := fun {γ} =>
    funext fun r => deriv_fun_const_smul_field b γ
  funext i
  fin_cases i
  · rfl
  · exact congrFun h s
  · show deriv (deriv fun r => b • γ r) s = _
    rw [h]
    exact congrFun h s

/-- Jets at up to three parameters are prescribed by trigonometric polynomials. -/
theorem exists_jet_wave_eq_of_le {n : ℕ} (hn : n ≤ 3) {x : Fin n → ℝ}
    (hx : ∀ i j, i ≠ j → ∀ k : ℤ, x i - x j ≠ k * (2 * Real.pi)) (v : Fin n → Fin 3 → Space) :
    ∃ c, ∀ i, jet (wave c) (x i) = v i := by
  induction hn using Nat.decreasingInduction with
  | self => exact exists_jet_wave_eq hx v
  | of_succ n _ ih =>
    obtain ⟨y, hy⟩ := (Set.Countable.dense_compl ℝ (Set.countable_range fun p : Fin n × ℤ =>
      x p.1 + p.2 * (2 * Real.pi))).nonempty
    have hy : ∀ i, ∀ k : ℤ, x i + k * (2 * Real.pi) ≠ y := fun i k h => hy ⟨(i, k), h⟩
    obtain ⟨c, hc⟩ := ih (x := Fin.cons y x) (fun i j => by
      refine Fin.cases (Fin.cases (fun h => absurd rfl h) (fun j _ k h => ?_) j)
        (fun i => Fin.cases (fun _ k h => ?_) (fun j h => ?_) j) i
      · simp only [Fin.cons_zero, Fin.cons_succ] at h
        exact hy j k (by linarith)
      · simp only [Fin.cons_zero, Fin.cons_succ] at h
        exact hy i (-k) (by push_cast; linarith)
      · simpa only [Fin.cons_succ] using hx i j fun h' => h (congrArg Fin.succ h')) (Fin.cons 0 v)
    exact ⟨c, fun i => by simpa using hc i.succ⟩

/-- A family of curves changed by trigonometric polynomials. -/
def changedFamily (F : ℝ → ℝ → Space) (β : ℝ → ℝ)
    (y : ((Fin 9 → Fin 3 → ℂ) × ℝ) × ℝ) : Space :=
  F y.1.2 y.2 + β y.1.2 • wave y.1.1 y.2

section Change

variable {F : ℝ → ℝ → Space} {P : ℝ → Space} {β : ℝ → ℝ}

theorem contDiff_changedFamily (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 x.2)
    (hβ : ContDiff ℝ ∞ β) : ContDiff ℝ ∞ (changedFamily F β) :=
  (hF.comp (contDiff_fst.snd.prodMk contDiff_snd)).add ((hβ.comp contDiff_fst.snd).smul
    (contDiff_wave.comp (contDiff_fst.fst.prodMk contDiff_snd)))

theorem changedFamily_periodic (hper : ∀ t, Periodic (F t) (2 * Real.pi)) (e) :
    Periodic (fun s => changedFamily F β (e, s)) (2 * Real.pi) := fun s => by
  simp [changedFamily, hper e.2 s, wave_periodic e.1 s]

/-- The jets of a changed family in the coefficients. -/
theorem jet_changedFamily (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 x.2) (hβ : ContDiff ℝ ∞ β)
    (c d : Fin 9 → Fin 3 → ℂ) (r t s : ℝ) :
    jet (fun s => changedFamily F β ((c + r • d, t), s)) s =
      jet (fun s => changedFamily F β ((c, t), s)) s + r • β t • jet (wave d) s := by
  have h1 : (fun s => changedFamily F β ((c + r • d, t), s)) =
      fun s => changedFamily F β ((c, t), s) + (r * β t) • wave d s := by
    funext s
    simp [changedFamily, wave_add, wave_smul, smul_add, smul_smul, mul_comm, add_assoc]
  have h2 : ContDiff ℝ ∞ fun s => changedFamily F β ((c, t), s) :=
    (contDiff_changedFamily hF hβ).comp (contDiff_const.prodMk contDiff_id)
  have h3 : ContDiff ℝ ∞ (wave d) := contDiff_wave.comp (contDiff_const.prodMk contDiff_id)
  rw [h1, jet_add h2 (h3.const_smul _), jet_smul, mul_smul]

variable {W : Type*} {n : ℕ} {τ : W → ℝ} {x : Fin n → W → ℝ}

/-- The jets of a changed family at several parameters, with a moving point. -/
def changedJets (F : ℝ → ℝ → Space) (P : ℝ → Space) (β : ℝ → ℝ) (τ : W → ℝ) (x : Fin n → W → ℝ)
    (z : ((Fin 9 → Fin 3 → ℂ) × Space) × W) : (Fin n → Fin 3 → Space) × Space × W :=
  ((fun i => jet (fun r => changedFamily F β ((z.1.1, τ z.2), r)) (x i z.2)),
    P (τ z.2) + β (τ z.2) • z.1.2, z.2)

variable [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem contDiff_changedJets (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 x.2)
    (hP : ContDiff ℝ ∞ P) (hβ : ContDiff ℝ ∞ β) (hτ : ContDiff ℝ ∞ τ)
    (hx : ∀ i, ContDiff ℝ ∞ (x i)) : ContDiff ℝ ∞ (changedJets F P β τ x) := by
  have hτ' : ContDiff ℝ ∞ fun z : ((Fin 9 → Fin 3 → ℂ) × Space) × W => τ z.2 :=
    hτ.comp contDiff_snd
  exact (contDiff_pi.2 fun i => (contDiff_jet (contDiff_changedFamily hF hβ)).comp
    ((contDiff_fst.fst.prodMk hτ').prodMk ((hx i).comp contDiff_snd))).prodMk
      (((hP.comp hτ').add ((hβ.comp hτ').smul contDiff_fst.snd)).prodMk contDiff_snd)

/-- The jets of a family at different points are moved in all directions. -/
theorem surjective_fderiv_changedJets (hn : n ≤ 3)
    (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 x.2) (hper : ∀ t, Periodic (F t) (2 * Real.pi))
    (hP : ContDiff ℝ ∞ P) (hβ : ContDiff ℝ ∞ β) (hτ : ContDiff ℝ ∞ τ)
    (hx : ∀ i, ContDiff ℝ ∞ (x i)) {z : ((Fin 9 → Fin 3 → ℂ) × Space) × W} (hz : β (τ z.2) ≠ 0)
    (hinj : Injective fun i => (changedJets F P β τ x z).1 i 0) :
    Surjective (fderiv ℝ (changedJets F P β τ x) z) := by
  intro ⟨v, q, w⟩
  have hA : HasFDerivAt (changedJets F P β τ x) (fderiv ℝ (changedJets F P β τ x) z) z :=
    ((contDiff_changedJets hF hP hβ hτ hx).differentiable (by simp) z).hasFDerivAt
  set A := fderiv ℝ (changedJets F P β τ x) z
  have h1 : ∀ c : (Fin 9 → Fin 3 → ℂ) × Space, A (c, 0) =
      ((fun i => β (τ z.2) • jet (wave c.1) (x i z.2)), β (τ z.2) • c.2, 0) := fun c => by
    set B : (Fin n → Fin 3 → Space) × Space × W :=
      ((fun i => β (τ z.2) • jet (wave c.1) (x i z.2)), β (τ z.2) • c.2, 0)
    have h1 : HasDerivAt (fun r : ℝ => (z.1 + r • c, z.2)) (c, 0) 0 := by
      simpa using HasDerivAt.prodMk (((hasDerivAt_id (0 : ℝ)).smul_const c).const_add z.1)
        (hasDerivAt_const 0 z.2)
    have h2 : (fun r : ℝ => changedJets F P β τ x (z.1 + r • c, z.2)) =
        fun r => changedJets F P β τ x z + r • B := by
      funext r
      refine Prod.ext (funext fun i => jet_changedFamily hF hβ z.1.1 c.1 r (τ z.2) (x i z.2))
        (Prod.ext ?_ ?_)
      · simp [changedJets, B, smul_add, smul_smul, mul_comm, add_assoc]
      · simp [changedJets, B]
    have h3 := hA.comp_hasDerivAt_of_eq 0 h1 (by simp)
    rw [Function.comp_def, h2] at h3
    exact h3.unique (.const_add _ (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const B))
  have h2 : ∀ w, (A (0, w)).2.2 = w := fun w =>
    congrArg (fun B : ((Fin 9 → Fin 3 → ℂ) × Space) × W →L[ℝ] W => B (0, w))
      (hA.snd.snd.unique hasFDerivAt_snd)
  obtain ⟨c, hc⟩ := exists_jet_wave_eq_of_le hn (x := fun i => x i z.2) (fun i j hij k h => by
    refine hij (hinj ?_)
    have h3 := (changedFamily_periodic (β := β) hper (z.1.1, τ z.2)).int_mul k (x j z.2)
    rwa [← h, add_sub_cancel] at h3) fun i => (β (τ z.2))⁻¹ • (v i - (A (0, w)).1 i)
  refine ⟨((c, (β (τ z.2))⁻¹ • (q - (A (0, w)).2.1)), w), ?_⟩
  have h3 : ((c, (β (τ z.2))⁻¹ • (q - (A (0, w)).2.1)), w) =
    (((c, (β (τ z.2))⁻¹ • (q - (A (0, w)).2.1)), (0 : W)) : ((Fin 9 → Fin 3 → ℂ) × Space) × W) +
      (0, w) := by simp
  rw [h3, map_add, h1]
  refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ ?_)
  · simp [hc, smul_inv_smul₀ hz]
  · simp [smul_inv_smul₀ hz]
  · simpa using h2 w

end Change

/-- **General position of jets.**  For almost all changes of a family of closed curves and of a
moving point, a condition `Ψ` on some of the coordinates of the jets at up to three points of the
curves, of the moving point and of the variables is met transversely, if it is a submersion where
the points are different. -/
theorem ae_surjective_jets {n : ℕ} (hn : n ≤ 3) {F : ℝ → ℝ → Space}
    (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 x.2) (hper : ∀ t, Periodic (F t) (2 * Real.pi))
    {P : ℝ → Space} (hP : ContDiff ℝ ∞ P) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    {W X L : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {τ : W → ℝ} (hτ : ContDiff ℝ ∞ τ) {x : Fin n → W → ℝ}
    (hx : ∀ i, ContDiff ℝ ∞ (x i)) {R : (Fin n → Fin 3 → Space) × Space × W → X}
    (hR : ContDiff ℝ ∞ R) (hRs : ∀ v, ∃ δ, ∀ z, ∀ ε : ℝ, R (z + ε • δ) = R z + ε • v)
    {Ψ : X → L} (hΨ : ContDiff ℝ ∞ Ψ) {O : Set X} (hO : IsOpen O)
    (hOx : ∀ z, R z ∈ O → Injective fun i => z.1 i 0)
    (hs : ∀ y ∈ O, Ψ y = 0 → Surjective (fderiv ℝ Ψ y))
    [MeasurableSpace ((Fin 9 → Fin 3 → ℂ) × Space)] [BorelSpace ((Fin 9 → Fin 3 → ℂ) × Space)]
    (μ : Measure ((Fin 9 → Fin 3 → ℂ) × Space)) [μ.IsAddHaarMeasure] :
    ∀ᵐ c ∂μ, ∀ (G : ℝ → ℝ → Space) (Q : ℝ → Space),
      (∀ t s, G t s = F t s + β t • wave c.1 s) → (∀ t, Q t = P t + β t • c.2) →
      ∀ w, β (τ w) ≠ 0 → R ((fun i => jet (G (τ w)) (x i w)), Q (τ w), w) ∈ O →
        Ψ (R ((fun i => jet (G (τ w)) (x i w)), Q (τ w), w)) = 0 → Surjective
          (fderiv ℝ (fun w => Ψ (R ((fun i => jet (G (τ w)) (x i w)), Q (τ w), w))) w) := by
  have hJ := contDiff_changedJets hF hP hβ hτ hx
  have hU : IsOpen ({z : ((Fin 9 → Fin 3 → ℂ) × Space) × W | β (τ z.2) ≠ 0} ∩
      (R ∘ changedJets F P β τ x) ⁻¹' O) :=
    (isOpen_ne_fun ((hβ.comp hτ).comp contDiff_snd).continuous continuous_const).inter
      (hO.preimage (hR.comp hJ).continuous)
  have key := ae_surjective_fderiv (μ := μ) hU (F := Ψ ∘ R ∘ changedJets F P β τ x)
    (hΨ.comp (hR.comp hJ)).contDiffOn fun z hz h0 => by
      rw [fderiv_comp z (hΨ.differentiable (by simp) _) ((hR.comp hJ).differentiable (by simp) _),
        fderiv_comp z (hR.differentiable (by simp) _) (hJ.differentiable (by simp) _)]
      exact (hs _ hz.2 h0).comp ((surjective_fderiv_of_line (hR.differentiable (by simp) _)
        fun v => (hRs v).imp fun δ h => h _).comp
          (surjective_fderiv_changedJets hn hF hper hP hβ hτ hx hz.1 (hOx _ hz.2)))
  filter_upwards [key] with c hc G Q hG hQ w hw hwO h0
  obtain rfl : G = fun t s => changedFamily F β ((c.1, t), s) :=
    funext fun t => funext (hG t)
  obtain rfl : Q = fun t => P t + β t • c.2 := funext hQ
  exact hc w ⟨hw, hwO⟩ h0

end KnotContact
