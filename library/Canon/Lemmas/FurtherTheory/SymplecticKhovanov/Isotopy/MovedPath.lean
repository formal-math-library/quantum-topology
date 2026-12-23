import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Volume
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.Carried
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.GradedPath
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Fibres
import Canon.Lemmas.FurtherProofs.SeidelSmith.FibreManifold
import Canon.Lemmas.FurtherProofs.SeidelSmith.GradedImages
import Canon.Lemmas.FurtherProofs.SeidelSmith.LagrangianVolume

/-!
# Transport of paths of graded Lagrangian submanifolds

A path of graded Lagrangian submanifolds over one side of a square of parameters is carried by the
transport along the other direction to a path over the opposite side.  The gradings of its ends are
those continued along the transport.

## Main results

* `FurtherTheory.SymplecticKhovanov.AreJoined.transport`
-/

open Set Function Module EmbeddedKahler Filter Topology SeidelSmith SeidelSmith.Transport
open scoped ContDiff InnerProductSpace

namespace SeidelSmith.Transport

variable {B E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {G : B × E → W} {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {b : Q × ℝ → B} {σ : Q → ℝ} {S : Set Q} {J : Set ℝ} {φ : Q → ℝ → ℝ → E → E}

namespace IsEvolution

/-- The maps of an evolution are smooth. -/
theorem contDiff_map (h : IsEvolution G b σ S J φ) (q : Q) (r s : ℝ) : ContDiff ℝ ∞ (φ q r s) :=
  h.contDiff.comp (f := fun y : E => (q, r, s, y)) (by fun_prop)

/-- The maps of an evolution have inverses. -/
theorem map_map (h : IsEvolution G b σ S J φ) (q : Q) (r s : ℝ) (y : E) :
    φ q s r (φ q r s y) = y :=
  (h.comp q r s r y).trans (h.self q r y)

/-- The derivatives of the maps of an evolution have inverses. -/
theorem fderiv_fderiv (h : IsEvolution G b σ S J φ) (q : Q) (r s : ℝ) (y v : E) :
    fderiv ℝ (φ q s r) (φ q r s y) (fderiv ℝ (φ q r s) y v) = v := by
  have h1 := (((h.contDiff_map q s r).differentiable (by simp) (φ q r s y)).hasFDerivAt.comp y
    ((h.contDiff_map q r s).differentiable (by simp) y).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (h.map_map q r s z).symm)
  exact DFunLike.congr_fun (h1.unique (hasFDerivAt_id y)) v

end IsEvolution

end SeidelSmith.Transport

namespace FurtherTheory.SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}

/-- The function `A` is a grading of the images of the subset `L` under the maps `f s`, for `s` in
`[0, 1]`, that depends continuously on `s`. -/
structure IsGradingAlong (η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ) (L : Set E) (f : ℝ → E → E)
    (A : E → ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn (uncurry A) (L ×ˢ Icc 0 1)
  hasSquaredPhase : ∀ y ∈ L, ∀ s ∈ Icc (0 : ℝ) 1,
    HasSquaredPhase (η (f s y)) (tangent (f s '' L) (f s y)) (Circle.exp (2 * Real.pi * A y s))

/-- Only the values of the maps on the subset matter. -/
theorem IsGradingAlong.congr {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {L : Set E} {f g : ℝ → E → E}
    {A : E → ℝ → ℝ} (h : IsGradingAlong η L f A) (hfg : ∀ s ∈ Icc (0 : ℝ) 1, EqOn (g s) (f s) L) :
    IsGradingAlong η L g A :=
  ⟨h.continuousOn, fun y hy s hs => by
    rw [hfg s hs hy, (hfg s hs).image_eq]
    exact h.hasSquaredPhase y hy s hs⟩

/-- Two gradings continued along the same maps agree if they begin with the same grading. -/
theorem IsGradingAlong.eq {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {L : Set E} {f : ℝ → E → E}
    {A A' : E → ℝ → ℝ} (h : IsGradingAlong η L f A) (h' : IsGradingAlong η L f A')
    (h0 : ∀ y ∈ L, A y 0 = A' y 0) {y : E} (hy : y ∈ L) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    A y s = A' y s := by
  have hc : ∀ {A : E → ℝ → ℝ}, IsGradingAlong η L f A →
      ContinuousOn (fun s => 2 * Real.pi * A y s) (Icc 0 1) := fun h =>
    continuousOn_const.mul (h.continuousOn.comp (f := fun s => (y, s)) (by fun_prop)
      fun s hs => ⟨hy, hs⟩)
  have h1 := Circle.isCoveringMap_exp.eqOn_of_comp_eqOn isPreconnected_Icc (hc h) (hc h')
    (fun s hs => phase_unique (h.hasSquaredPhase y hy s hs) (h'.hasSquaredPhase y hy s hs))
    (left_mem_Icc.2 zero_le_one) (by simp [h0 y hy]) hs
  exact mul_left_cancel₀ Real.two_pi_pos.ne' h1

/-- The squared phases of a family of images of a compact submanifold are continuous. -/
theorem exists_continuousMap_phase_image [FiniteDimensional ℂ E] {X : Type*} [TopologicalSpace X]
    {L : Set E} (hc : IsCompact L) (hL : HigherBord.IsSubmanifold d L) {f : X → E → E}
    (hf : ∀ x, ContDiff ℝ ∞ (f x)) (hi : ∀ x, InjOn (f x) L)
    (him : ∀ x, ∀ y ∈ L, ∀ v ∈ tangent L y, fderiv ℝ (f x) y v = 0 → v = 0)
    (hfc : Continuous fun p : X × L => f p.1 p.2)
    (hfd : Continuous fun p : X × L => fderiv ℝ (f p.1) p.2)
    {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {S : Set (E × (Fin d → E))}
    (hη : ContinuousOn (fun p : E × (Fin d → E) => η p.1 p.2) S)
    (hS : ∀ x, ∀ y ∈ L, ∀ w : Fin d → E, LinearIndependent ℝ w →
      (∀ i, w i ∈ (tangent L y).map (fderiv ℝ (f x) y : E →ₗ[ℝ] E)) →
        (f x y, w) ∈ S ∧ η (f x y) w ≠ 0) :
    ∃ F : C(X × L, Circle), ∀ p,
      HasSquaredPhase (η (f p.1 p.2)) (tangent (f p.1 '' L) (f p.1 p.2)) (F p) := by
  refine exists_continuousMap_phase fun p => ?_
  obtain ⟨v, hv, h⟩ := exists_frame_tangent hL p.2
  let w : X × L → Fin d → E := fun q i => fderiv ℝ (f q.1) q.2 (v q.2 i)
  have hw : ContinuousAt w p := continuousAt_pi.2 fun i =>
    hfd.continuousAt.clm_apply ((continuousAt_pi.1 (hv.comp continuousAt_snd)) i)
  have h1 : ∀ᶠ q : X × L in 𝓝 p, ((f q.1 q.2, w q) ∈ S ∧ η (f q.1 q.2) (w q) ≠ 0) ∧
      LinearIndependent ℝ (w q) ∧
        Submodule.span ℝ (range (w q)) = tangent (f q.1 '' L) (f q.1 q.2) := by
    filter_upwards [continuousAt_snd.eventually h] with q hq
    have h2 := (isSubmanifold_image hc hL (hf q.1) (hi q.1) (him q.1)).2 q.2 q.2.2
    have h3 : ∀ i, v q.2 i ∈ tangent L (q.2 : E) := fun i =>
      hq.2 ▸ Submodule.subset_span (mem_range_self i)
    have h4 : LinearIndependent ℝ (w q) :=
      hq.1.map_injOn (fderiv ℝ (f q.1) q.2 : E →ₗ[ℝ] E) fun a ha b hb hab => by
        rw [hq.2] at ha hb
        exact sub_eq_zero.1 (him q.1 q.2 q.2.2 _ (sub_mem ha hb) (by
          rw [map_sub, sub_eq_zero]
          exact hab))
    refine ⟨hS q.1 q.2 q.2.2 _ h4 fun i => ⟨_, h3 i, rfl⟩, h4, ?_⟩
    rw [h2, ← hq.2, Submodule.map_span, ← range_comp]
    rfl
  refine ⟨w, ?_, h1.mono fun q hq => ⟨hq.1.2, hq.2⟩⟩
  exact (hη _ h1.self_of_nhds.1.1).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨(hfc.continuousAt.prodMk hw).tendsto, h1.mono fun q hq => hq.1.1⟩)

variable {B W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [FiniteDimensional ℂ W] {G : B × E → W} {O : Set B}

/-- The forms `η` are continuous along the members of a family over the parameters in `O`, and do
not vanish on bases of Lagrangian planes. -/
structure IsVolumeFamily (G : B × E → W) (O : Set B) (η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ) : Prop where
  continuousOn : ContinuousOn (fun p : E × (Fin d → E) => η p.1 p.2)
    {p | ∃ β ∈ O, p.1 ∈ level G β ∧ ∀ i, slope G (β, p.1) (p.2 i) = 0}
  ne_zero : ∀ β ∈ O, ∀ y ∈ level G β, ∀ v : Fin d → E, LinearIndependent ℝ v →
    (∀ i, slope G (β, y) (v i) = 0) → (∀ i j, symplecticForm (v i) (v j) = 0) → η y v ≠ 0

open FurtherProofs.SeidelSmith _root_.SymplecticKhovanov in
/-- The volume forms of the fibres of the slice. -/
theorem isVolumeFamily_fibreEquation {n : ℕ} (hn : 1 ≤ n) :
    IsVolumeFamily (fibreEquation n) {μ | Injective μ} (fibreVolume n) := by
  have h : ∀ (μ : Fin (2 * n) → ℂ) (y : Slice n),
      slope (fibreEquation n) (μ, y) = fderiv ℂ (adjointQuotient n) y := fun μ y => by
    have h1 : fderiv ℂ (fun y => fibreEquation n (μ, y)) y = fderiv ℂ (adjointQuotient n) y :=
      fderiv_sub_const (f := adjointQuotient n) fun k : Fin (2 * n - 1) =>
        (∏ j, (Polynomial.X - Polynomial.C (centred μ j))).coeff k
    exact h1
  refine ⟨(continuousOn_fibreVolume n).mono ?_, ?_⟩
  · rintro p ⟨μ, hμ, hp, hv⟩
    rw [h] at hv
    exact ⟨(mem_tangent_fibre_iff hn hμ ((mem_fibre_iff_fibreEquation hn μ p.1).2 hp)).1, hv⟩
  · intro μ hμ y hy v hv hv0 hω
    have hy' := (mem_fibre_iff_fibreEquation hn μ y).2 hy
    rw [h] at hv0
    exact (isRegularFibre_fibre hn hμ).apply_ne_zero (finrank_slice_eq_add n)
      (isVolumeFormOn_fibre hn hμ) hy' hv
      (fun i => ((mem_tangent_fibre_iff hn hμ hy').2 _).2 (hv0 i)) hω

variable {b : ℝ × ℝ → B} {σ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ → E → E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}
  {L : Set E} {f : ℝ → E → E} {θ : E → ℝ → ℝ}

/-- The grading of a path continues along the transport. -/
theorem IsGradedPath.exists_continued [FiniteDimensional ℂ E]
    (h : IsGradedPath η (fun r => level G (b (r, 0))) L f θ) (hη : IsVolumeFamily G O η)
    (hG : IsTameFamily G O)
    (hφ : IsEvolution G b σ (Icc 0 1) (Icc 0 1) φ)
    (hb : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, b (r, s) ∈ O) :
    ∃ Θ : E → ℝ → ℝ → ℝ,
      ContinuousOn (fun p : E × ℝ × ℝ => Θ p.1 p.2.1 p.2.2) (L ×ˢ Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ y ∈ L, ∀ r ∈ Icc (0 : ℝ) 1, Θ y r 0 = θ y r) ∧
      ∀ y ∈ L, ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
        HasSquaredPhase (η (φ r 0 s (f r y)))
          (tangent ((fun y => φ r 0 s (f r y)) '' L) (φ r 0 s (f r y)))
          (Circle.exp (2 * Real.pi * Θ y r s)) := by
  classical
  obtain ⟨k, hk, hke⟩ := h.exact
  have hf : ∀ r, ContDiff ℝ ∞ (f r) := fun r =>
    h.contDiff.comp (f := fun y : E => (r, y)) (by fun_prop)
  have hkr : ∀ r, ContDiff ℝ ∞ (k r) := fun r => hk.comp (f := fun y : E => (r, y)) (by fun_prop)
  have hdf : ∀ r s y v, fderiv ℝ (fun y => φ r 0 s (f r y)) y v =
      fderiv ℝ (φ r 0 s) (f r y) (fderiv ℝ (f r) y v) := fun r s y v => by
    rw [fderiv_fun_comp y ((hφ.contDiff_map r 0 s).differentiable (by simp) _)
      ((hf r).differentiable (by simp) y)]
    rfl
  let Ψ : ℝ × ℝ × E → E := fun p => φ p.1 0 p.2.1 (f p.1 p.2.2)
  have hΨ : ContDiff ℝ ∞ Ψ := hφ.contDiff.comp (f := fun p : ℝ × ℝ × E =>
    (p.1, 0, p.2.1, f p.1 p.2.2)) (contDiff_fst.prodMk (contDiff_const.prodMk
      ((contDiff_fst.comp contDiff_snd).prodMk (h.contDiff.comp (f := fun p : ℝ × ℝ × E =>
        (p.1, p.2.2)) (by fun_prop)))))
  have hΨd : Continuous fun p : ℝ × ℝ × E => fderiv ℝ (fun y => φ p.1 0 p.2.1 (f p.1 y)) p.2.2 :=
    (ContDiff.fderiv (f := fun (p : ℝ × ℝ × E) y => φ p.1 0 p.2.1 (f p.1 y)) (m := ∞) (n := 0)
      (hΨ.comp (f := fun q : (ℝ × ℝ × E) × E => (q.1.1, q.1.2.1, q.2)) (by fun_prop))
      (contDiff_snd.comp contDiff_snd) (by simp)).continuous
  let j : (unitInterval × unitInterval) × L → ℝ × ℝ × E := fun p => (p.1.2, p.1.1, p.2)
  have hj : Continuous j := by fun_prop
  obtain ⟨F, hF⟩ := exists_continuousMap_phase_image (X := unitInterval × unitInterval)
    h.isCompact h.isSubmanifold (f := fun x y => φ x.2 0 x.1 (f x.2 y))
    (fun x => (hφ.contDiff_map _ _ _).comp (hf _))
    (fun x y hy z hz hyz => h.injOn _ x.2.2 hy hz ((hφ.map_map x.2 0 x.1 (f x.2 y)).symm.trans
      ((congrArg _ hyz).trans (hφ.map_map _ _ _ _))))
    (fun x y hy v hv h0 => h.injective_fderiv _ x.2.2 y hy v hv (by
      rw [hdf] at h0
      rw [← hφ.fderiv_fderiv x.2 0 x.1 (f x.2 y) (fderiv ℝ (f x.2) y v), h0, map_zero]))
    (hΨ.continuous.comp hj) (hΨd.comp hj) hη.continuousOn
    fun x y hy w hw hwt => by
      have hbx := hb _ x.2.2 _ x.1.2
      have hmem := hφ.mem _ x.2.2 0 ⟨le_rfl, zero_le_one⟩ _ x.1.2 _ (h.mapsTo _ x.2.2 hy)
      choose v hv hvw using hwt
      have hvw' : ∀ i, w i = fderiv ℝ (φ x.2 0 x.1) (f x.2 y) (fderiv ℝ (f x.2) y (v i)) :=
        fun i => (hvw i).symm.trans (hdf _ _ _ _)
      have hs : ∀ i, slope G (b (x.2, 0), f x.2 y) (fderiv ℝ (f x.2) y (v i)) = 0 := fun i =>
        (hG.mem_tangent_iff (hb _ x.2.2 0 ⟨le_rfl, zero_le_one⟩) (h.mapsTo _ x.2.2 hy) _).1
          (fderiv_mem_tangent ((hf _).differentiable (by simp) y) (h.mapsTo _ x.2.2) (hv i))
      have hsw : ∀ i, slope G (b (x.2, x.1), φ x.2 0 x.1 (f x.2 y)) (w i) = 0 := fun i => by
        rw [hvw']
        exact (hφ.slope_fderiv _ x.2.2 0 ⟨le_rfl, zero_le_one⟩ _ x.1.2 _ (h.mapsTo _ x.2.2 hy)
          _).trans (hs i)
      refine ⟨⟨_, hbx, hmem, hsw⟩, hη.ne_zero _ hbx _ hmem _ hw hsw fun i j => ?_⟩
      have h1 := hφ.symplectic _ x.2.2 0 ⟨le_rfl, zero_le_one⟩ _ x.1.2 _ (h.mapsTo _ x.2.2 hy) _ _
        (hs i) (hs j)
      have h2 := symplecticForm_eq_zero_of_exact h.isSubmanifold (hf x.2) (hkr x.2)
        (hke _ x.2.2) hy (hv i) (hv j)
      rw [← hvw', ← hvw'] at h1
      exact (mul_eq_zero.1 (h1.trans h2)).resolve_left (Real.exp_pos _).ne'
  obtain ⟨Θ, ⟨h1, h2⟩, -⟩ := exists_lift_homotopy (X := unitInterval × L)
    ⟨fun p => F ((p.1, p.2.1), p.2.2), by fun_prop⟩
    ⟨fun p => θ p.2 p.1, h.continuousOn.comp_continuous (f := fun p : unitInterval × L =>
      ((p.2 : E), (p.1 : ℝ))) (by fun_prop) fun p => ⟨p.2.2, p.1.2⟩⟩ fun p => by
      have h3 := hF ((0, p.1), p.2)
      simp only [Icc.coe_zero, hφ.self] at h3
      exact phase_unique (h.hasSquaredPhase p.2 p.2.2 p.1 p.1.2) h3
  have hp : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → (projIcc 0 1 zero_le_one s : ℝ) = s := fun hs => by
    rw [projIcc_of_mem _ hs]
  refine ⟨fun y r s => if hy : y ∈ L then
    Θ (projIcc 0 1 zero_le_one s, projIcc 0 1 zero_le_one r, ⟨y, hy⟩) else 0, ?_,
    fun y hy r hr => ?_, fun y hy r hr s hs => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h4 : Continuous fun p : ↥(L ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =>
        Θ (projIcc 0 1 zero_le_one p.1.2.2, projIcc 0 1 zero_le_one p.1.2.1, ⟨p.1.1, p.2.1⟩) := by
      refine Θ.continuous.comp (Continuous.prodMk (continuous_projIcc.comp ?_)
        (Continuous.prodMk (continuous_projIcc.comp ?_) ?_)) <;> fun_prop
    exact h4.congr fun p => by simp [p.2.1]
  · simp only [hy, dite_true]
    rw [projIcc_left]
    exact (h2 (projIcc 0 1 zero_le_one r, ⟨y, hy⟩)).trans (congrArg (θ y) (hp hr))
  · have h4 := hF ((projIcc 0 1 zero_le_one s, projIcc 0 1 zero_le_one r), ⟨y, hy⟩)
    have h5 := h1 (projIcc 0 1 zero_le_one s, projIcc 0 1 zero_le_one r, ⟨y, hy⟩)
    simp only [hp hr, hp hs] at h4
    simp only [hy, dite_true]
    exact h5.symm ▸ h4

/-- **The transport of a path of graded Lagrangian submanifolds** is such a path. -/
theorem IsGradedPath.transport [FiniteDimensional ℂ E]
    (h : IsGradedPath η (fun r => level G (b (r, 0))) L f θ) (hG : IsTameFamily G O)
    (hσ : ContDiff ℝ ∞ σ) (hφ : IsEvolution G b σ (Icc 0 1) (Icc 0 1) φ)
    (hb : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, b (r, s) ∈ O) {Θ : E → ℝ → ℝ}
    (hΘ : IsGradingAlong η L (fun r y => φ r 0 1 (f r y)) Θ) :
    IsGradedPath η (fun r => level G (b (r, 1))) (φ 0 0 1 '' L)
      (fun r z => φ r 0 1 (f r (φ 0 1 0 z))) fun z r => Θ (φ 0 1 0 z) r := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨h.toIsExactPath.evolution (p := fun _ => 0) (q := fun _ => 1) hG hσ Subset.rfl
    ordConnected_Icc hφ contDiff_const contDiff_const (fun _ _ => h0) (fun _ _ => h1)
    fun r hr => hb r hr 0 h0, ?_, ?_⟩
  · refine hΘ.continuousOn.comp (f := fun p : E × ℝ => (φ 0 1 0 p.1, p.2)) ?_ ?_
    · exact (((hφ.contDiff_map 0 1 0).continuous.comp continuous_fst).prodMk
        continuous_snd).continuousOn
    · rintro ⟨_, r⟩ ⟨⟨y, hy, rfl⟩, hr⟩
      exact ⟨by simpa only [hφ.map_map] using hy, hr⟩
  · rintro _ ⟨y, hy, rfl⟩ r hr
    rw [image_image]
    simp only [hφ.map_map]
    exact hΘ.hasSquaredPhase y hy r hr

/-- Only the members at the times of the path matter. -/
theorem AreJoined.congr {F F' : ℝ → Set E} {L' : Set E} {a a' : E → ℝ}
    (h : AreJoined η F L a L' a') (hF : ∀ r ∈ Icc (0 : ℝ) 1, F r = F' r) :
    AreJoined η F' L a L' a' := by
  obtain ⟨f, θ, hf, h⟩ := h
  exact ⟨f, θ, ⟨hf.toIsExactPath.congr hF, hf.continuousOn, hf.hasSquaredPhase⟩, h⟩

/-- **Transport of joined submanifolds.**  Submanifolds that are joined over one side of a square of
parameters are carried to submanifolds that are joined over the opposite side, with the gradings
continued along the transport. -/
theorem AreJoined.transport [FiniteDimensional ℂ E] {L' : Set E} {a a' : E → ℝ}
    (h : AreJoined η (fun r => level G (b (r, 0))) L a L' a') (hη : IsVolumeFamily G O η)
    (hG : IsTameFamily G O) (hσ : ContDiff ℝ ∞ σ) (hφ : IsEvolution G b σ (Icc 0 1) (Icc 0 1) φ)
    (hb : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, b (r, s) ∈ O) {A A' : E → ℝ → ℝ}
    (hA : IsGradingAlong η L (φ 0 0) A) (hA0 : ∀ y ∈ L, A y 0 = a y)
    (hA' : IsGradingAlong η L' (φ 1 0) A') (hA0' : ∀ y ∈ L', A' y 0 = a' y) {a₁ a₁' : E → ℝ}
    (ha₁ : ∀ y ∈ L, a₁ (φ 0 0 1 y) = A y 1) (ha₁' : ∀ y ∈ L', a₁' (φ 1 0 1 y) = A' y 1) :
    AreJoined η (fun r => level G (b (r, 1))) (φ 0 0 1 '' L) a₁ (φ 1 0 1 '' L') a₁' := by
  obtain ⟨f, θ, hf, hθ0, rfl, hθ1⟩ := h
  obtain ⟨Θ, hΘ, hΘ0, hΘp⟩ := hf.exists_continued hη hG hφ hb
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hΘr : ∀ r ∈ Icc (0 : ℝ) 1,
      IsGradingAlong η L (fun s y => φ r 0 s (f r y)) fun y s => Θ y r s := fun r hr =>
    ⟨hΘ.comp (f := fun p : E × ℝ => (p.1, r, p.2)) (by fun_prop) fun p hp => ⟨hp.1, hr, hp.2⟩,
      fun y hy s hs => hΘp y hy r hr s hs⟩
  refine ⟨_, _, hf.transport hG hσ hφ hb (Θ := fun y r => Θ y r 1) ⟨hΘ.comp (f := fun p : E × ℝ =>
    (p.1, p.2, (1 : ℝ))) (by fun_prop) fun p hp => ⟨hp.1, hp.2, h1⟩, fun y hy r hr =>
      hΘp y hy r hr 1 h1⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    have h2 : IsGradingAlong η L (fun s y => φ 0 0 s (f 0 y)) A :=
      hA.congr fun s _ y hy => congrArg _ (hf.zero y hy)
    simp only [hφ.map_map]
    rw [ha₁ y hy]
    exact (hΘr 0 h0).eq h2 (fun z hz => by rw [hΘ0 z hz 0 h0, hθ0 z hz, hA0 z hz]) hy h1
  · rw [image_image, image_image]
    simp only [hφ.map_map]
  · rintro _ ⟨y, hy, rfl⟩
    have h2 : IsGradingAlong η L (fun s y => φ 1 0 s (f 1 y)) fun y s => A' (f 1 y) s := by
      refine ⟨hA'.continuousOn.comp (f := fun p : E × ℝ => (f 1 p.1, p.2)) ?_
        fun p hp => ⟨mem_image_of_mem _ hp.1, hp.2⟩, fun y hy s hs => ?_⟩
      · exact ((hf.contDiff.continuous.comp (f := fun p : E × ℝ => ((1 : ℝ), p.1))
          (by fun_prop)).prodMk continuous_snd).continuousOn
      · rw [← image_image (φ 1 0 s) (f 1)]
        exact hA'.hasSquaredPhase _ (mem_image_of_mem _ hy) s hs
    simp only [hφ.map_map]
    rw [ha₁' _ (mem_image_of_mem _ hy)]
    exact (h2.eq (hΘr 1 h1) (fun z hz => by
      rw [hΘ0 z hz 1 h1, ← hθ1 z hz, hA0' _ (mem_image_of_mem _ hz)]) hy h1)

end FurtherTheory.SymplecticKhovanov
