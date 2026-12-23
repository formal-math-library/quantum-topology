/-
Representations with larger stabiliser in families that span first cohomology.
-/
import Canon.Lemmas.Goldman.Ergodicity.FixedNullCocycle
import Canon.Lemmas.Goldman.Ergodicity.FixedNullTools
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# A larger stabiliser is a null condition

Let a smooth family of representations of a surface group of genus at least two in a compact
connected Lie group have infinitesimal centraliser the centre, and let its velocities at a
parameter span first cohomology.  A non-central element fixing the representation there moves a
class, so the parameters near it at which a nearby element fixes the representation satisfy a
regular equation.

## Main results

* `Goldman.measure_setOf_spanning_fixed_eq_zero`
-/

open Set Filter Function LieGroup LieGroup.ChartCalculus MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type*} [Group π] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ρ : P → (π →* G)}

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- Cocycles of a surface group that agree on the generators are equal. -/
theorem cocycle_eq_of_eq_generators {g : ℕ} (e : π ≃* SurfaceGroup g) {φ : π →* G} {u u' : π → E}
    (hu : ∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (φ a) (u b))
    (hu' : ∀ a b, u' (a * b) = u' a + chartAd 𝓘(ℝ, E) (φ a) (u' b))
    (h : ∀ i, u (e.symm (PresentedGroup.of i)) = u' (e.symm (PresentedGroup.of i))) : u = u' := by
  funext γ
  have h1 : u 1 = u' 1 := by
    have e1 := hu 1 1
    have e2 := hu' 1 1
    simp only [mul_one, map_one, chartAd_one, ContinuousLinearMap.id_apply,
      left_eq_add] at e1 e2
    rw [e1, e2]
  obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective _ (e γ)
  rw [← e.symm_apply_apply γ, ← hw]
  clear hw
  induction w using FreeGroup.induction_on with
  | C1 => simpa using h1
  | of i => exact h i
  | inv_of i _ =>
    set a := e.symm (PresentedGroup.mk {SurfaceGroup.relator g} (FreeGroup.of i))
    rw [map_inv (PresentedGroup.mk _), map_inv e.symm]
    have e1 := hu a⁻¹ a
    have e2 := hu' a⁻¹ a
    rw [inv_mul_cancel] at e1 e2
    rw [eq_sub_of_add_eq e1.symm, eq_sub_of_add_eq e2.symm, h1,
      show u a = u' a from h i]
  | mul c d hc hd => rw [map_mul (PresentedGroup.mk _), map_mul e.symm, hu, hu', hc, hd]

variable [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] [CompactSpace G] [T2Space G]
  [ConnectedSpace G] {g : ℕ} (e : π ≃* SurfaceGroup g) (hg : 2 ≤ g)
  (B : LinearMap.BilinForm ℝ E)
  (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b)
  (hpos : ∀ a, a ≠ 0 → 0 < B a a)

include e hg hB hpos in
/-- Near a parameter at which the velocities span first cohomology and a non-central element `h`
fixes the representation, the parameters fixed by elements near `h` form a null set. -/
theorem exists_nhds_measure_fixed_eq_zero {x : P}
    (hρ : ∀ γ, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun y => ρ y γ) x)
    (hW : ρ x ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π)
    (hspan : ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (ρ x a) (u b)) →
      ∃ v z, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun y => ρ y γ) x v +
        (z - chartAd 𝓘(ℝ, E) (ρ x γ) z))
    {h : G} (hfix : conjHom h (ρ x) = ρ x) (hh : h ∉ Subgroup.center G) :
    ∃ U ∈ 𝓝 h, ∃ N ∈ 𝓝 x, ∀ μ : Measure P, μ.IsAddHaarMeasure →
      μ {y ∈ N | ∃ k ∈ U, conjHom k (ρ y) = ρ y} = 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (centerSubmodule 𝓘(ℝ, E) G)
  obtain ⟨hts, ht0, htd⟩ := rightLogDeriv_transversal (G := G) C
  set φ := ρ x
  -- the defect of the equation `conjHom (t c * h) (ρ y) = ρ y`
  let fam : C × P → (π →* G) := fun y => conjHom (transversal E C y.1 * h) (ρ y.2)
  have hfam0 : fam (0, x) = φ := by simpa [fam, ht0] using hfix
  have hf : ContMDiffAt 𝓘(ℝ, C × P) 𝓘(ℝ, E) ∞
      (fun y : C × P => transversal E (G := G) C y.1 * h) (0, x) :=
    (ContMDiffAt.comp ((0 : C), x) (g := transversal E (G := G) C) (f := Prod.fst)
      hts.self_of_nhds contDiff_fst.contDiffAt.contMDiffAt).mul contMDiffAt_const
  have hρ2 : ∀ γ, ContMDiffAt 𝓘(ℝ, C × P) 𝓘(ℝ, E) ∞ (fun y : C × P => ρ y.2 γ) (0, x) :=
    fun γ => ContMDiffAt.comp ((0 : C), x) (g := fun y => ρ y γ) (f := Prod.snd) (hρ γ)
      contDiff_snd.contDiffAt.contMDiffAt
  have hfam : ∀ γ, ContMDiffAt 𝓘(ℝ, C × P) 𝓘(ℝ, E) ∞ (fun y => fam y γ) (0, x) :=
    fun γ => (hf.mul (hρ2 γ)).mul hf.inv
  let Φ : C × P → (Fin g ⊕ Fin g → E) := fun y =>
    genCoord (𝕜 := ℝ) e (genValues e φ) (fam y) - genCoord (𝕜 := ℝ) e (genValues e φ) (ρ y.2)
  have hc1 : ContDiffAt ℝ ∞ (fun y => genCoord (𝕜 := ℝ) (E := E) e (genValues e φ) (fam y)) (0, x)
      := by
    simpa only [hfam0] using contDiffAt_genCoord (𝕜 := ℝ) (E := E) e hfam
  have hc2 : ContDiffAt ℝ ∞
      (fun y : C × P => genCoord (𝕜 := ℝ) (E := E) e (genValues e φ) (ρ y.2)) (0, x) :=
    contDiffAt_genCoord (𝕜 := ℝ) (E := E) e (ρ := fun y : C × P => ρ y.2) hρ2
  have hΦ : ContDiffAt ℝ ∞ Φ (0, x) := hc1.sub hc2
  set D := fderiv ℝ Φ (0, x)
  set vel : P → π → E := fun v γ => rightLogDeriv 𝓘(ℝ, E) (fun y => ρ y γ) x v
  have hD : ∀ (w : C × P) i, chartAd 𝓘(ℝ, E) (genValues e φ i) (D w i) =
      ((w.1 : E) - chartAd 𝓘(ℝ, E) (genValues e φ i) w.1) +
        (chartAd 𝓘(ℝ, E) h (vel w.2 (e.symm (PresentedGroup.of i))) -
          vel w.2 (e.symm (PresentedGroup.of i))) := by
    intro w i
    have h1 := fderiv_genCoord e hfam w i
    have h2 := fderiv_genCoord e (ρ := fun y : C × P => ρ y.2) hρ2 w i
    rw [hfam0] at h1
    have hd1 : rightLogDeriv 𝓘(ℝ, E) (fun y : C × P => transversal E (G := G) C y.1 * h)
        (0, x) w = w.1 := by
      rw [rightLogDeriv_mul_const 𝓘(ℝ, E)
        (x := fun y : C × P => transversal E (G := G) C y.1)
        (ContMDiffAt.comp ((0 : C), x) (g := transversal E (G := G) C) (f := Prod.fst)
          hts.self_of_nhds contDiff_fst.contDiffAt.contMDiffAt),
        rightLogDeriv_comp 𝓘(ℝ, E) (y := transversal E (G := G) C) (f := Prod.fst)
          (q := ((0 : C), x)) hts.self_of_nhds differentiableAt_fst]
      simp [fderiv_fst, htd]
    have hd2 : ∀ γ, rightLogDeriv 𝓘(ℝ, E) (fun y : C × P => ρ y.2 γ) (0, x) w = vel w.2 γ := by
      intro γ
      rw [rightLogDeriv_comp 𝓘(ℝ, E) (y := fun y => ρ y γ) (f := Prod.snd)
        (q := ((0 : C), x)) (hρ γ) differentiableAt_snd]
      simp [fderiv_snd, vel]
    rw [rightLogDeriv_conjHom (ρ := fun y : C × P => ρ y.2) hf hρ2, hd1, hd2,
      ht0, one_mul, hfix] at h1
    rw [hd2] at h2
    have hDw : D w = fderiv ℝ (fun y => genCoord (𝕜 := ℝ) (E := E) e (genValues e φ) (fam y)) (0, x)
        w -
        fderiv ℝ (fun y : C × P => genCoord (𝕜 := ℝ) (E := E) e (genValues e φ) (ρ y.2)) (0, x) w :=
            by
      rw [show D = _ from fderiv_fun_sub (hc1.differentiableAt (by simp))
        (hc2.differentiableAt (by simp))]
      rfl
    rw [hDw, Pi.sub_apply, map_sub, ← h1, ← h2]
    simp only [genValues]
    abel
  -- solve for the transversal
  have hinj : LinearMap.ker (D.toLinearMap ∘ₗ LinearMap.inl ℝ C P) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun c hc => Subtype.ext ?_
    refine Submodule.disjoint_def.1 hC.disjoint _ ?_ c.2
    have hgen : ∀ i, chartAd 𝓘(ℝ, E) (genValues e φ i) (c : E) = c := fun i => by
      have h0 := hD (c, 0) i
      rw [show D (c, 0) = 0 from hc, Pi.zero_apply, map_zero] at h0
      simp only [vel, map_zero, sub_self, add_zero] at h0
      exact (sub_eq_zero.1 h0.symm).symm
    refine mem_center_of_forall_fixed hW fun γ => ?_
    have := cocycle_eq_of_eq_generators e (φ := φ)
      (u := fun γ => (c : E) - chartAd 𝓘(ℝ, E) (φ γ) c) (u' := fun _ => 0)
      (fun a b => by simp [chartAd_mul]) (fun a b => by simp)
      (fun i => by simp [← genValues.eq_def, hgen])
    exact (sub_eq_zero.1 (congrFun this γ)).symm
  obtain ⟨p, hp⟩ := (D.toLinearMap ∘ₗ LinearMap.inl ℝ C P).exists_leftInverse_of_injective hinj
  let pC : (Fin g ⊕ Fin g → E) →L[ℝ] C := LinearMap.toContinuousLinearMap p
  let Ψ : C × P → C × P := fun y => (pC (Φ y), y.2)
  have hΨ : ContDiffAt ℝ ∞ Ψ (0, x) :=
    (pC.contDiff.contDiffAt.comp _ hΦ).prodMk contDiffAt_snd
  have hL : Injective ((pC ∘L D).prod (ContinuousLinearMap.snd ℝ C P)) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    obtain ⟨c, v⟩ := w
    obtain ⟨hw1, rfl⟩ : pC (D (c, v)) = 0 ∧ v = 0 := Prod.ext_iff.1 hw
    exact Prod.ext ((LinearMap.congr_fun hp c).symm.trans hw1) rfl
  let L : (C × P) ≃L[ℝ] C × P :=
    (LinearEquiv.ofInjectiveEndo _ hL).toContinuousLinearEquiv
  have hder : HasFDerivAt Ψ (L : C × P →L[ℝ] C × P) (0, x) :=
    ((pC.hasFDerivAt.comp (0, x) (hΦ.differentiableAt (by simp)).hasFDerivAt).prodMk
      hasFDerivAt_snd).congr_fderiv rfl
  let F := hΨ.toOpenPartialHomeomorph Ψ hder (by simp)
  have hsrc : ((0 : C), x) ∈ F.source := hΨ.mem_toOpenPartialHomeomorph_source hder (by simp)
  have hΦ0 : Φ (0, x) = 0 := by simp [Φ, hfam0, φ]
  have hF0 : F (0, x) = (0, x) := by
    show Ψ (0, x) = _
    simp [Ψ, hΦ0]
  have htgt : ((0 : C), x) ∈ F.target := hF0 ▸ F.map_source hsrc
  have hsymm : F.symm (0, x) = (0, x) := by
    conv_lhs => rw [← hF0]
    exact F.left_inv hsrc
  let κ : P → C × P := fun y => F.symm (0, y)
  have hκ : ContDiffAt ℝ ∞ κ x :=
    (F.contDiffAt_symm htgt (f₀' := L) (by rwa [hsymm]) (by rwa [hsymm])).comp x
      (contDiffAt_const.prodMk contDiffAt_id)
  have hκd : HasFDerivAt κ ((L.symm : C × P →L[ℝ] C × P) ∘L ContinuousLinearMap.inr ℝ C P) x :=
    (F.hasFDerivAt_symm htgt (f' := L) (by rwa [hsymm])).comp x
      ((hasFDerivAt_const (0 : C) x).prodMk (hasFDerivAt_id x))
  -- the equation has non-zero differential
  obtain ⟨v, hv⟩ : ∃ v, D (L.symm (0, v)) ≠ 0 := by
    by_contra hall
    push Not at hall
    let T : Module.End ℝ E := (chartAd 𝓘(ℝ, E) h).toLinearMap - 1
    have hcomm' : ∀ γ z, chartAd 𝓘(ℝ, E) h (chartAd 𝓘(ℝ, E) (φ γ) z) =
        chartAd 𝓘(ℝ, E) (φ γ) (chartAd 𝓘(ℝ, E) h z) := fun γ z => by
      simp only [← ContinuousLinearMap.comp_apply, ← chartAd_mul,
        (conjHom_eq_self_iff.1 hfix γ).eq]
    have hcomm : ∀ γ z, T (chartAd 𝓘(ℝ, E) (φ γ) z) = chartAd 𝓘(ℝ, E) (φ γ) (T z) := fun γ z => by
      simp [T, hcomm']
    have hT : T ≠ 0 := fun h0 => hh ((mem_center_iff_chartAd_eq_id (E := E) h).2
      (ContinuousLinearMap.coe_injective (sub_eq_zero.1 h0)))
    let R : Representation ℝ (SurfaceGroup g) E :=
      ((chartAdRep 𝓘(ℝ, E)).comp φ).comp e.symm.toMonoidHom
    obtain ⟨u, hu, hne⟩ := exists_cocycle_forall_apply_ne_coboundary (ρ := R) hg
      (fun γ z => hcomm (e.symm γ) z) hT (isCompl_ker_range_sub_one hpos fun a b => hB h a b)
    obtain ⟨w, z, hwz⟩ := hspan (fun γ => u (e γ)) fun a b => by simp [hu, R]
    set c : C := (L.symm (0, w)).1
    have hsnd : (L.symm (0, w)).2 = w :=
      congrArg Prod.snd (L.apply_symm_apply (0, w))
    have hvel : (fun γ => T (vel w γ)) = fun γ => -((c : E) - chartAd 𝓘(ℝ, E) (φ γ) c) := by
      refine cocycle_eq_of_eq_generators e (φ := φ) (fun a b => ?_)
        (fun a b => by simp [chartAd_mul]) fun i => ?_
      · simp only [vel, rightLogDeriv_map_mul 𝓘(ℝ, E) hρ, add_apply,
          ContinuousLinearMap.comp_apply, map_add, hcomm, φ]
      · have h0 := hD (L.symm (0, w)) i
        rw [hall w, Pi.zero_apply, map_zero, hsnd] at h0
        exact eq_neg_of_add_eq_zero_right h0.symm
    obtain ⟨γ, hγ⟩ := hne (T z - (c : E))
    refine hγ ?_
    have hu' := hwz (e.symm γ)
    rw [e.apply_symm_apply] at hu'
    rw [hu', map_add, map_sub, hcomm]
    have := congrFun hvel (e.symm γ)
    simp only [vel] at this
    rw [this]
    simp [R]
    abel
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hv
  have hΦκ : HasFDerivAt (fun y => Φ (κ y))
      (D ∘L (L.symm : C × P →L[ℝ] C × P) ∘L ContinuousLinearMap.inr ℝ C P) x :=
    HasFDerivAt.comp x (g := Φ)
      (by rw [show κ x = (0, x) from hsymm]; exact (hΦ.differentiableAt (by simp)).hasFDerivAt) hκd
  obtain ⟨N₀, hN₀, hnull⟩ := exists_nhds_measure_zeroSet_eq_zero
    (F := fun y => ℓ (Φ (κ y))) (x := x)
    (ℓ.contDiff.contDiffAt.comp x
      (ContDiffAt.comp x (g := Φ) (by rwa [show κ x = (0, x) from hsymm]) hκ))
    (by
      rw [show fderiv ℝ (fun y => ℓ (Φ (κ y))) x = _ from (ℓ.hasFDerivAt.comp x hΦκ).fderiv]
      exact fun h0 => hℓ (DFunLike.congr_fun h0 v))
  -- an element near `h` fixing a representation near `φ` gives a zero
  obtain ⟨A, hA, N₁, hN₁, hAN⟩ : ∃ A ∈ 𝓝 (0 : C), ∃ N ∈ 𝓝 x, A ×ˢ N ⊆ F.source :=
    mem_nhds_prod_iff.1 (F.open_source.mem_nhds hsrc)
  have hz : ∀ᶠ q in 𝓝 ((0 : C), (1 : G)), conjHom ((transversal E C q.1)⁻¹ * q.2) φ = φ →
      (transversal E C q.1)⁻¹ * q.2 ∈ Subgroup.center G := by
    have ht : Tendsto (fun q : C × G => (transversal E C q.1)⁻¹ * q.2) (𝓝 (0, 1)) (𝓝 1) := by
      have := ((hts.self_of_nhds.continuousAt.inv.comp
        (f := Prod.fst) (x := ((0 : C), (1 : G))) continuousAt_fst).mul continuousAt_snd).tendsto
      simpa [ht0, Function.comp_def, Pi.mul_def, Pi.inv_def] using this
    exact ht.eventually ((eventually_forall_mem_center_of_conjHom_eq E G π).mono
      fun k hk hkφ => hk φ hW hkφ)
  obtain ⟨A₁, hA₁, S, hS, hAS⟩ := mem_nhds_prod_iff.1 hz
  have hU : Tendsto (fun k => k * h⁻¹) (𝓝 h) (𝓝 (1 : G)) :=
    (continuous_mul_const h⁻¹).tendsto' _ _ (mul_inv_cancel h)
  refine ⟨_, hU.eventually ((exists_eventually_eq_transversal_mul e hW hC
    (Filter.inter_mem hA hA₁)).and hS), N₀ ∩ N₁, Filter.inter_mem hN₀ hN₁, fun μ hμ => ?_⟩
  refine measure_mono_null ?_ (hnull μ hμ)
  rintro y ⟨⟨hy₀, hy₁⟩, k, ⟨⟨c, ⟨hcA, hcA₁⟩, z, hzφ, hkz⟩, hkS⟩, hky⟩
  refine ⟨hy₀, ?_⟩
  have hz' : z = (transversal E C c)⁻¹ * (k * h⁻¹) := by rw [hkz, inv_mul_cancel_left]
  have hzc : z ∈ Subgroup.center G := by
    have := hAS (Set.mk_mem_prod hcA₁ hkS) (by rwa [← hz'])
    rwa [← hz'] at this
  have hconj : conjHom z (conjHom h (ρ y)) = conjHom h (ρ y) :=
    conjHom_eq_self_iff.2 fun γ => (Subgroup.mem_center_iff.1 hzc _).symm
  have hΦ0' : Φ (c, y) = 0 := by
    have : fam (c, y) = ρ y := by
      conv_rhs => rw [← hky, ← inv_mul_cancel_right k h, hkz, conjHom_mul, conjHom_mul, hconj,
        ← conjHom_mul]
    simp [Φ, this]
  have hκy : κ y = (c, y) := by
    have hFy : F (c, y) = (0, y) := by
      show Ψ (c, y) = _
      simp [Ψ, hΦ0']
    show F.symm (0, y) = _
    rw [← hFy]
    exact F.left_inv (hAN (Set.mk_mem_prod hcA hy₁))
  simp [hκy, hΦ0']

include e hg hB hpos in
/-- **A larger stabiliser is a null condition.** In a smooth family of representations of a
surface group of genus at least two with infinitesimal centraliser the centre, the parameters at
which the velocities span first cohomology and a non-central element fixes the representation
form a null set. -/
theorem measure_setOf_spanning_fixed_eq_zero (μ : Measure P) [μ.IsAddHaarMeasure] {V : Set P}
    (hV : IsOpen V) (hρ : ∀ γ, ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun y => ρ y γ) V)
    (hW : ∀ y ∈ V, ρ y ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π) :
    μ {y ∈ V | (∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (ρ y a) (u b)) →
      ∃ v z, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => ρ q γ) y v +
        (z - chartAd 𝓘(ℝ, E) (ρ y γ) z)) ∧
      ∃ k ∉ Subgroup.center G, conjHom k (ρ y) = ρ y} = 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : ProperSpace P := FiniteDimensional.proper_real P
  refine measure_null_of_locally_null _ fun x ⟨hx, hspan, _⟩ => ?_
  have hρx : ∀ γ, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun y => ρ y γ) x := fun γ =>
    (hρ γ).contMDiffAt (hV.mem_nhds hx)
  have hloc : ∀ h : G, ∃ U ∈ 𝓝 h, ∃ N ∈ 𝓝 x,
      μ {y ∈ N | ∃ k ∈ U, k ∉ Subgroup.center G ∧ conjHom k (ρ y) = ρ y} = 0 := by
    intro h
    by_cases hfix : conjHom h (ρ x) = ρ x
    · by_cases hh : h ∈ Subgroup.center G
      · have hU : Tendsto (fun k => h⁻¹ * k) (𝓝 h) (𝓝 (1 : G)) :=
          (continuous_const_mul h⁻¹).tendsto' _ _ (inv_mul_cancel h)
        refine ⟨_, hU.eventually (eventually_forall_mem_center_of_conjHom_eq E G π), V,
          hV.mem_nhds hx, measure_mono_null ?_ measure_empty⟩
        rintro y ⟨hy, k, hk, hkc, hky⟩
        refine hkc ?_
        have hl : conjHom (h⁻¹ * k) (ρ y) = ρ y := conjHom_eq_self_iff.2 fun γ =>
          (Commute.inv_left (Subgroup.mem_center_iff.1 hh _).symm).mul_left
            (conjHom_eq_self_iff.1 hky γ)
        rw [← mul_inv_cancel_left h k]
        exact Subgroup.mul_mem _ hh (hk _ (hW y hy) hl)
      · obtain ⟨U, hU, N, hN, h0⟩ :=
          exists_nhds_measure_fixed_eq_zero e hg B hB hpos hρx (hW x hx) hspan hfix hh
        exact ⟨U, hU, N, hN, measure_mono_null
          (t := {y ∈ N | ∃ k ∈ U, conjHom k (ρ y) = ρ y})
          (fun y ⟨hy, k, hk, _, hky⟩ => ⟨hy, k, hk, hky⟩) (h0 μ inferInstance)⟩
    · obtain ⟨γ, hγ⟩ : ∃ γ, h * ρ x γ * h⁻¹ ≠ ρ x γ := by
        by_contra hc
        push Not at hc
        exact hfix (MonoidHom.ext hc)
      have hev : ∀ᶠ q in 𝓝 (h, x), q.1 * ρ q.2 γ * q.1⁻¹ ≠ ρ q.2 γ := by
        have hc : ContinuousAt (fun q : G × P => ρ q.2 γ) (h, x) :=
          ContinuousAt.comp (g := fun y => ρ y γ) (f := Prod.snd) (x := (h, x)) (hρx γ).continuousAt
            continuousAt_snd
        exact ((continuousAt_fst.mul hc).mul continuousAt_fst.inv).ne_iff_eventually_ne hc |>.1 hγ
      obtain ⟨U, hU, N, hN, hUN⟩ := mem_nhds_prod_iff.1 hev
      refine ⟨U, hU, N, hN, measure_mono_null ?_ measure_empty⟩
      rintro y ⟨hy, k, hk, -, hky⟩
      exact hUN (Set.mk_mem_prod hk hy) (DFunLike.congr_fun hky γ)
  choose U hU N hN hnull using hloc
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover U fun h _ => hU h
  refine ⟨_, inter_mem_nhdsWithin _ ((biInter_finset_mem t).2 fun h _ => hN h), ?_⟩
  refine measure_mono_null ?_ ((measure_biUnion_null_iff t.countable_toSet).2 fun h _ => hnull h)
  rintro y ⟨⟨-, -, k, hkc, hky⟩, hy⟩
  obtain ⟨h, hht, hkU⟩ := mem_iUnion₂.1 (ht (mem_univ k))
  exact mem_iUnion₂.2 ⟨h, hht, mem_iInter₂.1 hy h hht, k, hkU, hkc, hky⟩

end Goldman
