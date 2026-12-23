/-
A height of the middle piece corrected to fall straight into the corner.
-/
import Canon.Lemmas.HandleCalculus.Corner.Rise
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.FaceMap
import Canon.Lemmas.HandleCalculus.Trisection.Basic
import Canon.Lemmas.HandleCalculus.Trisection.CornerForms
import Canon.Lemmas.HandleCalculus.Trisection.Rigidity
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The correction at the corner

Let `h` be a function on the model of the middle piece which on its boundary has the signs of the
two faces, regularly where it vanishes. The normal lines of the corner charts at one point of the
surface agree by rigidity, so for one smooth `η` the derivative of `h + η height` kills all of
them. With a bounded profile of the height in place of the height the correction is small in the
piece, changes `h` only where it is independent of the height and adds no critical point.

## Main results

* `HandleCalculus.Trisect.exists_correction`: the corrected function.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace HandleCalculus.Trisect

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] {T : Fin 3 → Set M} {K : Set E4}
  {f : E4 → M} {c : Fin 3} {q : E4} {a a' : E4 → E4} {φ φ' : E4 → M}

/-- The two maps read `f` at `q` as the closing of the straight angle. -/
def IsCornerPair (T : Fin 3 → Set M) (K : Set E4) (c : Fin 3) (f : E4 → M) (q : E4)
    (a : E4 → E4) (φ : E4 → M) : Prop :=
  IsOpenEmbedding a ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a ∧ a 0 = q ∧
    a ⁻¹' K = {x : E4 | 0 ≤ x 3} ∧ IsTrisectionChart T φ ∧
    ∀ x, 0 ≤ x 3 → f (a x) = φ (cornerMap c x)

namespace IsCornerPair

/-- A corner pair reads the surface as a plane. -/
theorem mem_surface_iff (h : IsCornerPair T K c f q a φ) (x : E4) :
    a x ∈ K ∧ f (a x) ∈ ⋂ d, T d ↔ x 2 = 0 ∧ x 3 = 0 := by
  obtain ⟨-, -, -, hpre, ⟨-, -, hT⟩, heq⟩ := h
  have hK : a x ∈ K ↔ 0 ≤ x 3 := Set.ext_iff.1 hpre x
  have hmem : ∀ d z, φ z ∈ T d ↔ z ∈ sectorBlock d := fun d z => Set.ext_iff.1 (hT d) z
  refine ⟨fun ⟨hx, hS⟩ => ?_, fun ⟨h2, h3⟩ => ?_⟩
  · rw [heq x (hK.1 hx), mem_iInter] at hS
    have h := forall_mem_sectorBlock_iff.1 fun d => (hmem d _).1 (hS d)
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp only [splitPlane, cornerMap] at h2 h3
    simp at h2 h3
    have hn : ‖(⟨x 2, x 3⟩ : ℂ)‖ = 0 := by
      rcases h2 with h2 | h2
      · simp [h2]
      · rcases h3 with h3 | h3
        · simp [h3]
        · have := Real.sin_sq_add_cos_sq (2 * Real.pi * (c : ℝ) / 3 +
            2 * Complex.arg ⟨x 2, x 3⟩ / 3)
          rw [h2, h3] at this
          norm_num at this
    have := norm_eq_zero.1 hn
    exact ⟨congrArg Complex.re this, congrArg Complex.im this⟩
  · refine ⟨hK.2 h3.ge, ?_⟩
    rw [heq x h3.ge, mem_iInter]
    refine fun d => (hmem d _).2 (forall_mem_sectorBlock_iff.2 ?_ d)
    have h0 : (⟨0, 0⟩ : ℂ) = 0 := rfl
    ext i
    fin_cases i <;> simp [splitPlane, cornerMap, h2, h3, h0]

/-- A corner pair translated along the surface. -/
theorem translate (h : IsCornerPair T K c f q a φ) {y : E4} (h2 : y 2 = 0) (h3 : y 3 = 0) :
    IsCornerPair T K c f (a y) (fun x => a (x + y)) fun x => φ (x + y) := by
  obtain ⟨ha, hal, -, hpre, ⟨hφ, hφl, hT⟩, heq⟩ := h
  let t : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4 :=
    ⟨Equiv.addRight y, (contDiff_id.add contDiff_const).contMDiff,
      (contDiff_id.add contDiff_const).contMDiff⟩
  refine ⟨ha.comp t.toHomeomorph.isOpenEmbedding,
    fun x => IsLocalDiffeomorphAt.comp (𝓡 4) E4 (t.isLocalDiffeomorph x) (hal _),
    by simp, ?_, ⟨hφ.comp t.toHomeomorph.isOpenEmbedding,
      fun x => IsLocalDiffeomorphAt.comp (𝓡 4) M (t.isLocalDiffeomorph x) (hφl _), fun d => ?_⟩,
    fun x hx => ?_⟩
  · ext x
    show x + y ∈ a ⁻¹' K ↔ _
    rw [hpre]
    simp [h3]
  · ext x
    show x + y ∈ φ ⁻¹' T d ↔ _
    rw [hT d]
    have e : (splitPlane y).2 = 0 := by
      ext i
      fin_cases i <;> simp [splitPlane, h2, h3]
    rw [mem_sectorBlock_iff, mem_sectorBlock_iff, map_add, Prod.snd_add, e, add_zero]
  · show f (a (x + y)) = φ (cornerMap c x + y)
    rw [heq (x + y) (by simpa [h3] using hx)]
    congr 1
    ext i
    fin_cases i <;> simp [cornerMap, h2, h3]

/-- A corner pair reads the boundary as the hyperplane. -/
theorem mem_frontier (h : IsCornerPair T K c f q a φ) {x : E4} (hx : x 3 = 0) :
    a x ∈ frontier K := by
  rw [← mem_preimage, h.1.isOpenMap.preimage_frontier_eq_frontier_preimage h.1.continuous,
    h.2.2.2.1]
  rw [show {x : E4 | 0 ≤ x 3} = EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4) ⁻¹' Ici 0 from rfl,
    ← (ContinuousLinearMap.isOpenMap _ fun r => ⟨EuclideanSpace.single 3 r, by simp⟩
      ).preimage_frontier_eq_frontier_preimage (ContinuousLinearMap.continuous _), frontier_Ici]
  exact hx

/-- The derivative of a corner pair at the origin is onto. -/
theorem exists_fderiv_eq (h : IsCornerPair T K c f q a φ) (u : E4) : ∃ v, fderiv ℝ a 0 v = u := by
  obtain ⟨v, hv⟩ := ((h.2.1 0).mfderivToContinuousLinearEquiv (by simp)).surjective u
  refine ⟨v, ?_⟩
  rw [← mfderiv_eq_fderiv]
  exact hv

/-- A function which vanishes on the surface has in a corner pair no derivative along it. -/
theorem fderiv_eq_zero (h : IsCornerPair T K c f q a φ) {H : E4 → ℝ} (hH : ContDiff ℝ ∞ H)
    (h0 : ∀ z ∈ K, f z ∈ ⋂ d, T d → H z = 0) {v : E4} (h2 : v 2 = 0) (h3 : v 3 = 0) :
    fderiv ℝ (H ∘ a) 0 v = 0 := by
  have hd : DifferentiableAt ℝ (H ∘ a) 0 :=
    (hH.comp h.2.1.contMDiff.contDiff).differentiable (by simp) 0
  refine (hd.hasFDerivAt.hasLineDerivAt v).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
  obtain ⟨hk, hS⟩ := (h.mem_surface_iff (0 + t • v)).2 ⟨by simp [h2], by simp [h3]⟩
  exact h0 _ hk hS

/-- All corner pairs at a point of the surface agree on the direction across it. -/
theorem exists_fderiv_normal_eq (h : IsCornerPair T K c f q a φ)
    (h' : IsCornerPair T K c f q a' φ') {H : E4 → ℝ} (hH : ContDiff ℝ ∞ H)
    (h0 : ∀ z ∈ K, f z ∈ ⋂ d, T d → H z = 0) :
    ∃ r : ℝ, fderiv ℝ (H ∘ a') 0 (EuclideanSpace.single 3 1) =
      r * fderiv ℝ (H ∘ a) 0 (EuclideanSpace.single 3 1) := by
  obtain ⟨ha, hal, ha0, hpre, hφ, heq⟩ := h
  obtain ⟨-, hal', ha0', hpre', hφ', heq'⟩ := h'
  obtain ⟨r, -, hr⟩ := exists_scale_of_cornerCharts ha hal hpre hφ heq hal' hpre' hφ' heq'
    (ha0'.trans ha0.symm)
  set θ := invFun a ∘ a'
  have hθ0 : θ 0 = 0 := by simp [θ, ha0', ← ha0, leftInverse_invFun ha.injective 0]
  have hev : H ∘ a' =ᶠ[𝓝 0] (H ∘ a) ∘ θ :=
    (hal'.contMDiff.continuous.continuousAt.eventually_mem (ha.isOpen_range.mem_nhds
      ⟨0, ha0.trans ha0'.symm⟩)).mono fun x hx => congrArg H (invFun_eq hx).symm
  have hθ : DifferentiableAt ℝ θ 0 := by
    have h1 := PieceSplitting.contMDiffAt_invFun hal ha.injective 0
    rw [ha0, ← ha0'] at h1
    exact (h1.comp 0 hal'.contMDiff.contMDiffAt).contDiffAt.differentiableAt (by simp)
  rw [hev.fderiv_eq, fderiv_comp 0 ((hH.comp hal.contMDiff.contDiff).differentiable (by simp) _)
    hθ, hθ0, ContinuousLinearMap.comp_apply]
  set w := fderiv ℝ θ 0 (EuclideanSpace.single 3 1)
  have hw : w = (w - r • EuclideanSpace.single 3 1) + r • EuclideanSpace.single 3 1 := by abel
  refine ⟨r, ?_⟩
  rw [hw, map_add, map_smul, fderiv_eq_zero ⟨ha, hal, ha0, hpre, hφ, heq⟩ hH h0, zero_add,
    smul_eq_mul]
  · simp [w, hr]
  · simp [w, hr]

end IsCornerPair

/-- Two forms independent somewhere take any two values. -/
theorem exists_apply_eq {L A : E4 →L[ℝ] ℝ} {v w : E4} (h : L v * A w - L w * A v ≠ 0) (l s : ℝ) :
    ∃ u, L u = l ∧ A u = s := by
  refine ⟨((l * A w - s * L w) / (L v * A w - L w * A v)) • v +
    ((s * L v - l * A v) / (L v * A w - L w * A v)) • w, ?_, ?_⟩ <;>
    simp only [map_add, map_smul, smul_eq_mul] <;>
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h] <;> ring

/-- Independence of the differential of `h + s η` from that of `A` on a compact set is kept for
small `s`. -/
theorem exists_bound {h A η : E4 → ℝ} (hh : ContDiff ℝ ∞ h) (hA : ContDiff ℝ ∞ A)
    (hη : ContDiff ℝ ∞ η) {C : Set E4} (hC : IsCompact C)
    (hind : ∀ q ∈ C, ∃ v w,
      fderiv ℝ h q v * fderiv ℝ A q w - fderiv ℝ h q w * fderiv ℝ A q v ≠ 0) :
    ∃ δ > (0 : ℝ), ∀ s, |s| < δ → ∀ q ∈ C, ∃ v w,
      (fderiv ℝ h q v + s * fderiv ℝ η q v) * fderiv ℝ A q w -
        (fderiv ℝ h q w + s * fderiv ℝ η q w) * fderiv ℝ A q v ≠ 0 := by
  have hdA := hA.continuous_fderiv (by simp)
  have hev : ∀ v, Continuous fun p : ℝ × E4 =>
      fderiv ℝ h p.2 v + p.1 * fderiv ℝ η p.2 v := fun v =>
    (((hh.continuous_fderiv (by simp)).clm_apply continuous_const).comp continuous_snd).add
      (continuous_fst.mul
        (((hη.continuous_fderiv (by simp)).clm_apply continuous_const).comp continuous_snd))
  obtain ⟨U, W, hU, -, h0U, hW, hUW⟩ := generalized_tube_lemma isCompact_singleton hC
    (n := {p : ℝ × E4 | ∃ v w, (fderiv ℝ h p.2 v + p.1 * fderiv ℝ η p.2 v) * fderiv ℝ A p.2 w -
      (fderiv ℝ h p.2 w + p.1 * fderiv ℝ η p.2 w) * fderiv ℝ A p.2 v ≠ 0}) (by
      simp only [ofPred_exists]
      exact isOpen_iUnion fun v => isOpen_iUnion fun w => isOpen_ne_fun
        (((hev v).mul ((hdA.clm_apply continuous_const).comp continuous_snd)).sub
          ((hev w).mul ((hdA.clm_apply continuous_const).comp continuous_snd))) continuous_const)
    (by
      rintro ⟨s, q⟩ ⟨hs : s = 0, hq⟩
      subst hs
      obtain ⟨v, w, hvw⟩ := hind q hq
      exact ⟨v, w, by simpa using hvw⟩)
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hU 0 (h0U rfl)
  exact ⟨δ, hδ, fun s hs q hq =>
    hUW (mk_mem_prod (hb (by simpa [Real.dist_eq] using hs)) (hW hq))⟩

variable [IsManifold (𝓡 4) ∞ M]

omit [IsManifold (𝓡 4) ∞ M] in
/-- A smooth factor `η`, supported near the surface, for which `h + η A` has in every corner pair
no derivative across the surface. -/
theorem exists_normalFactor {h A : E4 → ℝ} (hh : ContDiff ℝ ∞ h) (hA : ContDiff ℝ ∞ A)
    {S O : Set E4} (hSc : IsClosed S) (hO : IsOpen O) (hSO : S ⊆ O)
    (hcorner : ∀ q ∈ S, ∃ a φ, IsCornerPair T K c f q a φ)
    (hSA : ∀ q ∈ K, f q ∈ ⋂ d, T d → A q = 0 ∧ h q = 0)
    (hfr : ∀ x ∈ frontier K, A x = 0) (hAd : ∀ q, A q = 0 → fderiv ℝ A q ≠ 0) :
    ∃ η : E4 → ℝ, ContDiff ℝ ∞ η ∧ tsupport η ⊆ O ∧
      ∀ q ∈ S, ∀ a φ, IsCornerPair T K c f q a φ →
        fderiv ℝ (h ∘ a) 0 (EuclideanSpace.single 3 1) +
          η q * fderiv ℝ (A ∘ a) 0 (EuclideanSpace.single 3 1) = 0 := by
  obtain ⟨V, hVo, hSV, hVO⟩ := normal_exists_closure_subset hSc hO hSO
  -- the factor of the height
  set e₃ : E4 := EuclideanSpace.single 3 1
  let t : E4 → Set ℝ := fun q =>
    {r | (q ∈ S → ∀ a φ, IsCornerPair T K c f q a φ →
        fderiv ℝ (h ∘ a) 0 e₃ + r * fderiv ℝ (A ∘ a) 0 e₃ = 0) ∧ (q ∉ closure V → r = 0)}
  obtain ⟨⟨η, hηs⟩, hη⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓡 4) (n := (⊤ : ℕ∞))
      (t := t) (fun q x hx y hy α β _ _ hαβ => ⟨fun hq a φ ha => by
        have e : α • x + β • y = α * x + β * y := rfl
        have h1 := hx.1 hq a φ ha
        have h2 := hy.1 hq a φ ha
        rw [e]
        linear_combination α * h1 + β * h2 - fderiv ℝ (h ∘ a) 0 e₃ * hαβ,
        fun hq => by simp [hx.2 hq, hy.2 hq]⟩) fun q => by
    by_cases hq : q ∈ S
    · obtain ⟨a, φ, hp'⟩ := hcorner q hq
      obtain ⟨ha, hal, ha0, -⟩ := id hp'
      have hac : ContDiff ℝ ∞ a := hal.contMDiff.contDiff
      have hB : ContDiff ℝ ∞ fun y => fderiv ℝ (A ∘ a) y e₃ :=
        ((hA.comp hac).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      have hC : ContDiff ℝ ∞ fun y => fderiv ℝ (h ∘ a) y e₃ :=
        ((hh.comp hac).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      set P : Set E4 := {y | fderiv ℝ (A ∘ a) y e₃ ≠ 0}
      have hP : IsOpen P := isOpen_ne_fun hB.continuous continuous_const
      have h0P : (0 : E4) ∈ P := fun h0 => by
        have hqK : q ∈ K ∧ f q ∈ ⋂ d, T d := ha0 ▸ (hp'.mem_surface_iff 0).2 ⟨rfl, rfl⟩
        refine hAd q (hSA q hqK.1 hqK.2).1 ?_
        ext u
        obtain ⟨v, rfl⟩ := hp'.exists_fderiv_eq u
        have hline : ∀ w : E4, w 3 = 0 → fderiv ℝ (A ∘ a) 0 w = 0 := fun w hw =>
          ((hA.comp hac).differentiable (by simp) 0).hasFDerivAt.hasLineDerivAt w |>.unique
            ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall
              fun s => hfr _ (hp'.mem_frontier (by simp [hw]))))
        have hz : fderiv ℝ (A ∘ a) 0 v = 0 := by
          rw [show v = (v - v 3 • e₃) + v 3 • e₃ by abel, map_add, map_smul, h0, smul_zero,
            add_zero, hline _ (by simp [e₃])]
        rw [fderiv_comp 0 (hA.differentiable (by simp) _) (hac.differentiable (by simp) _),
          ha0] at hz
        exact hz
      refine ⟨a '' P ∩ V, inter_mem ((ha.isOpenMap P hP).mem_nhds ⟨0, h0P, ha0⟩)
        (hVo.mem_nhds (hSV hq)), fun z => -(fderiv ℝ (h ∘ a) (invFun a z) e₃) /
          fderiv ℝ (A ∘ a) (invFun a z) e₃, ?_, ?_⟩
      · rintro _ ⟨⟨y, hy, rfl⟩, -⟩
        have hinv := PieceSplitting.contMDiffAt_invFun hal ha.injective y
        refine (ContDiffAt.comp (g := fun y => -(fderiv ℝ (h ∘ a) y e₃) /
          fderiv ℝ (A ∘ a) y e₃) (a y) ?_ hinv.contDiffAt).contMDiffAt.contMDiffWithinAt
        rw [leftInverse_invFun ha.injective y]
        exact hC.neg.contDiffAt.div hB.contDiffAt hy
      · rintro _ ⟨⟨y, hy, rfl⟩, hyV⟩
        refine ⟨fun hzS a' φ' hp'' => ?_, fun hn => absurd (subset_closure hyV) hn⟩
        obtain ⟨a₀, φ₀, hp₀⟩ := hcorner _ hzS
        obtain ⟨h2, h3⟩ := (hp'.mem_surface_iff y).1
          (hp₀.2.2.1 ▸ (hp₀.mem_surface_iff 0).2 ⟨rfl, rfl⟩)
        obtain ⟨r, hr⟩ := (hp'.translate h2 h3).exists_fderiv_normal_eq hp''
          (H := fun z => h z + -(fderiv ℝ (h ∘ a) y e₃) / fderiv ℝ (A ∘ a) y e₃ * A z)
          (hh.add (contDiff_const.mul hA)) fun z hz hfz => by simp [hSA z hz hfz]
        simp only [leftInverse_invFun ha.injective y]
        set ρ := -(fderiv ℝ (h ∘ a) y e₃) / fderiv ℝ (A ∘ a) y e₃
        have hsum : ∀ (b : E4 → E4), ContDiff ℝ ∞ b → ∀ x,
            fderiv ℝ ((fun z => h z + ρ * A z) ∘ b) x e₃ =
              fderiv ℝ (h ∘ b) x e₃ + ρ * fderiv ℝ (A ∘ b) x e₃ := fun b hb x => by
          have := (((hh.comp hb).differentiable (by simp) x).hasFDerivAt.add
            (((hA.comp hb).differentiable (by simp) x).hasFDerivAt.const_mul ρ)).fderiv
          exact (DFunLike.congr_fun this e₃).trans (by simp)
        rw [hsum a' hp''.2.1.contMDiff.contDiff] at hr
        rw [hr]
        have htr : fderiv ℝ ((fun z => h z + ρ * A z) ∘ fun x => a (x + y)) 0 e₃ = 0 := by
          rw [show ((fun z => h z + ρ * A z) ∘ fun x => a (x + y)) =
            fun x => ((fun z => h z + ρ * A z) ∘ a) (x + y) from rfl, fderiv_comp_add_right,
            zero_add, hsum a hac]
          rw [div_mul_cancel₀ _ hy, add_neg_cancel]
        rw [htr, mul_zero]
    · exact ⟨Sᶜ, hSc.isOpen_compl.mem_nhds hq, fun _ => 0, contMDiffOn_const,
        fun z hz => ⟨fun h => absurd h hz, fun _ => rfl⟩⟩
  exact ⟨η, hηs.contDiff, (closure_minimal (fun z (hz : η z ≠ 0) => by_contra fun hn =>
    hz ((hη z).2 hn)) isClosed_closure).trans hVO, fun q hq => (hη q).1 hq⟩

variable [T2Space M] {g : ℕ} {k : Fin 3 → ℕ}

/-- **The correction.** A function on the model of the middle piece with the signs of its faces
can be changed, not on the boundary, only in a given open set about the surface and without new
critical points, to one which falls in some corner chart at each point of the surface at the rate
of the middle sector. -/
theorem exists_correction (hT : IsTrisection g k T)
    (hfs : ContinuousOn f (Trisection.model (k 1))) (hinj : InjOn f (Trisection.model (k 1)))
    (himg : f '' Trisection.model (k 1) = T 1)
    (hfl : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ f (Trisection.model (k 1) \ f ⁻¹' ⋂ d, T d))
    (hcorner : ∀ q ∈ Trisection.model (k 1), f q ∈ ⋂ d, T d →
      ∃ a φ, IsOpenEmbedding a ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a ∧ a 0 = q ∧
        a ⁻¹' Trisection.model (k 1) = {x : E4 | 0 ≤ x 3} ∧
        IsTrisectionChart T φ ∧ ∀ x, 0 ≤ x 3 → f (a x) = φ (cornerMap 1 x))
    {h : E4 → ℝ} (hh : ContDiff ℝ ∞ h)
    (hle : ∀ q ∈ frontier (Trisection.model (k 1)), f q ∈ T 0 ↔ h q ≤ 0)
    (hge : ∀ q ∈ frontier (Trisection.model (k 1)), f q ∈ T 2 ↔ 0 ≤ h q)
    (hreg : ∀ q ∈ frontier (Trisection.model (k 1)), h q = 0 →
      ∃ v, fderiv ℝ (Model.height (k 1)) q v = 0 ∧ fderiv ℝ h q v ≠ 0)
    (hin : ∀ q ∈ frontier (Trisection.model (k 1)), h q < 0 →
      ∃ v, fderiv ℝ (Model.height (k 1)) q v < 0 ∧ 0 < fderiv ℝ h q v)
    (hout : ∀ q ∈ frontier (Trisection.model (k 1)), 0 < h q →
      ∃ v, 0 < fderiv ℝ (Model.height (k 1)) q v ∧ 0 < fderiv ℝ h q v)
    {W : Set E4} (hW : IsOpen W)
    (hSW : ∀ q ∈ Trisection.model (k 1), f q ∈ ⋂ d, T d → q ∈ W) :
    ∃ h' : E4 → ℝ, ContDiff ℝ ∞ h' ∧
      (∀ q ∉ W, h' =ᶠ[𝓝 q] h) ∧
      (∀ q ∈ frontier (Trisection.model (k 1)), h' q = h q) ∧
      (∀ q ∈ frontier (Trisection.model (k 1)), h' q = 0 →
        ∃ v, fderiv ℝ (Model.height (k 1)) q v = 0 ∧ fderiv ℝ h' q v ≠ 0) ∧
      (∀ q ∈ frontier (Trisection.model (k 1)), h' q < 0 →
        ∃ v, fderiv ℝ (Model.height (k 1)) q v < 0 ∧ 0 < fderiv ℝ h' q v) ∧
      (∀ q ∈ frontier (Trisection.model (k 1)), 0 < h' q →
        ∃ v, 0 < fderiv ℝ (Model.height (k 1)) q v ∧ 0 < fderiv ℝ h' q v) ∧
      (∀ q ∈ Trisection.model (k 1), fderiv ℝ h' q = 0 ↔ fderiv ℝ h q = 0) ∧
      (∀ q ∈ Trisection.model (k 1), fderiv ℝ h q = 0 → h' =ᶠ[𝓝 q] h) ∧
      ∀ q ∈ Trisection.model (k 1), f q ∈ ⋂ d, T d →
        ∃ a φ, IsOpenEmbedding a ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a ∧ a 0 = q ∧
          a ⁻¹' Trisection.model (k 1) = {x : E4 | 0 ≤ x 3} ∧
          IsTrisectionChart T φ ∧ (∀ x, 0 ≤ x 3 → f (a x) = φ (cornerMap 1 x)) ∧
          ∃ μ : ℝ, 0 < μ ∧ ∀ v, fderiv ℝ (h' ∘ a) 0 v = μ * cornerRate 1 ⟨v 2, v 3⟩ := by
  set K := Trisection.model (k 1)
  set A := Model.height (k 1)
  have hA : ContDiff ℝ ∞ A := Model.contDiff_height _
  have hfr : ∀ q, q ∈ frontier K ↔ A q = 0 := fun q => Set.ext_iff.1 (Model.frontier_model _) q
  have hKfr : frontier K ⊆ K := (Model.isCompact_model _).isClosed.frontier_subset
  -- the points over the surface
  set S : Set E4 := {q | q ∈ K ∧ f q ∈ ⋂ d, T d}
  have hS : ∀ q, q ∈ S ↔ q ∈ frontier K ∧ h q = 0 := fun q => by
    refine ⟨fun ⟨hq, hfq⟩ => ?_, fun ⟨hq, h0⟩ => ⟨hKfr hq, ?_⟩⟩
    · have hq' : q ∈ frontier K := (hT.mem_frontier_model_iff hfs hinj himg hfl hcorner hq).2
        (Or.inl (mem_iInter.1 hfq _))
      exact ⟨hq', le_antisymm ((hle q hq').1 (mem_iInter.1 hfq _))
        ((hge q hq').1 (mem_iInter.1 hfq _))⟩
    · refine mem_iInter.2 fun d => ?_
      fin_cases d
      exacts [(hle q hq).2 h0.le, himg ▸ mem_image_of_mem f (hKfr hq), (hge q hq).2 h0.ge]
  have hSA : ∀ q ∈ K, f q ∈ ⋂ d, T d → A q = 0 ∧ h q = 0 := fun q hq hfq =>
    ⟨(hfr q).1 ((hS q).1 ⟨hq, hfq⟩).1, ((hS q).1 ⟨hq, hfq⟩).2⟩
  have hSc : IsClosed S := by
    rw [show S = frontier K ∩ h ⁻¹' {0} from Set.ext hS]
    exact isClosed_frontier.inter (isClosed_singleton.preimage hh.continuous)
  -- where the function is independent of the height
  have hdh := hh.continuous_fderiv (by simp)
  have hdA := hA.continuous_fderiv (by simp)
  set O : Set E4 :=
    {q | ∃ v w, fderiv ℝ h q v * fderiv ℝ A q w - fderiv ℝ h q w * fderiv ℝ A q v ≠ 0}
  have hO : IsOpen O := by
    simp only [O, ofPred_exists]
    exact isOpen_iUnion fun v => isOpen_iUnion fun w => isOpen_ne_fun
      (((hdh.clm_apply continuous_const).mul (hdA.clm_apply continuous_const)).sub
        ((hdh.clm_apply continuous_const).mul (hdA.clm_apply continuous_const))) continuous_const
  have hSO : S ⊆ O := fun q hq => by
    obtain ⟨hq, h0⟩ := (hS q).1 hq
    obtain ⟨v, hv, hv'⟩ := hreg q hq h0
    obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 (Model.fderiv_height_ne_zero ((hfr q).1 hq))
    exact ⟨v, w, by rw [hv, mul_zero, sub_zero]; exact mul_ne_zero hv' hw⟩
  obtain ⟨η, hηs, hsupp', hη⟩ := exists_normalFactor (c := 1) (f := f) (K := K) (T := T)
    hh hA hSc (hO.inter hW) (fun q hq => ⟨hSO hq, hSW q hq.1 hq.2⟩)
    (fun q hq => hcorner q hq.1 hq.2)
    hSA (fun x hx => (hfr x).1 hx) fun q hq =>
      Model.fderiv_height_ne_zero hq
  have hsupp : tsupport η ⊆ O := hsupp'.trans inter_subset_left
  obtain ⟨δ, hδ, hind⟩ := exists_bound hh hA hηs
    ((Model.isCompact_model (k 1)).inter_left (isClosed_tsupport η)) fun q hq => hsupp hq.1
  set κ : ℝ → ℝ := fun s => s / (1 + (s / δ) ^ 2)
  have hpos : ∀ s : ℝ, (0 : ℝ) < 1 + (s / δ) ^ 2 := fun s => by positivity
  have hκ : ContDiff ℝ ∞ κ := contDiff_id.div
    (contDiff_const.add ((contDiff_id.div_const δ).pow 2)) fun s => (hpos s).ne'
  have hκb : ∀ s, |κ s| < δ := fun s => by
    rw [abs_div, abs_of_pos (hpos s), div_lt_iff₀ (hpos s)]
    have e : δ * (1 + (s / δ) ^ 2) = δ + s ^ 2 / δ := by field_simp
    rw [e]
    rcases lt_or_ge |s| δ with hs | hs
    · linarith [div_nonneg (sq_nonneg s) hδ.le]
    · have : |s| ≤ s ^ 2 / δ := by
        rw [le_div_iff₀ hδ, ← sq_abs]
        nlinarith
      linarith
  have hκ0 : HasDerivAt κ 1 0 := by
    have hd : HasDerivAt (fun s : ℝ => 1 + (s / δ) ^ 2) 0 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).div_const δ).pow 2).const_add 1
    exact ((hasDerivAt_id (0 : ℝ)).div hd (hpos 0).ne').congr_deriv (by simp)
  set h' : E4 → ℝ := fun z => h z + η z * κ (A z) with hh'
  have hh's : ContDiff ℝ ∞ h' := hh.add (hηs.mul (hκ.comp hA))
  have hder : ∀ q v, fderiv ℝ h' q v = fderiv ℝ h q v + κ (A q) * fderiv ℝ η q v +
      η q * deriv κ (A q) * fderiv ℝ A q v := fun q v => by
    have := ((hh.differentiable (by simp) q).hasFDerivAt.add
      ((hηs.differentiable (by simp) q).hasFDerivAt.mul
        ((hκ.differentiable (by simp) (A q)).hasDerivAt.comp_hasFDerivAt q
          (hA.differentiable (by simp) q).hasFDerivAt))).fderiv
    exact (DFunLike.congr_fun this v).trans (by simp; ring)
  have hsame : ∀ q, q ∉ tsupport η → h' =ᶠ[𝓝 q] h := fun q hq =>
    (notMem_tsupport_iff_eventuallyEq.1 hq).mono fun z hz => by simp [hh', hz]
  have hboth : ∀ q ∈ K, q ∈ tsupport η → ∀ l s, ∃ u, fderiv ℝ h' q u = l ∧ fderiv ℝ A q u = s :=
      fun q hqK hq l s => by
    obtain ⟨v, w, hvw⟩ := hind _ (hκb (A q)) q ⟨hq, hqK⟩
    refine exists_apply_eq (v := v) (w := w) ?_ l s
    rw [hder, hder]
    convert hvw using 1
    ring
  have hfrv : ∀ q ∈ frontier K, h' q = h q := fun q hq => by simp [hh', κ, (hfr q).1 hq]
  refine ⟨h', hh's, fun q hq => hsame q fun hs => hq (hsupp' hs).2, hfrv,
    fun q hq h0 => ?_, fun q hq h0 => ?_, fun q hq h0 => ?_,
    fun q hq => ?_, fun q hq h0 => hsame q fun hs => ?_, fun q hq hfq => ?_⟩
  · by_cases hs : q ∈ tsupport η
    · obtain ⟨u, h1, h2⟩ := hboth q (hKfr hq) hs 1 0
      exact ⟨u, h2, h1 ▸ one_ne_zero⟩
    · rw [(hsame q hs).fderiv_eq]
      exact hreg q hq (hfrv q hq ▸ h0)
  · by_cases hs : q ∈ tsupport η
    · obtain ⟨u, h1, h2⟩ := hboth q (hKfr hq) hs 1 (-1)
      exact ⟨u, by rw [h2]; norm_num, h1 ▸ one_pos⟩
    · rw [(hsame q hs).fderiv_eq]
      exact hin q hq (hfrv q hq ▸ h0)
  · by_cases hs : q ∈ tsupport η
    · obtain ⟨u, h1, h2⟩ := hboth q (hKfr hq) hs 1 1
      exact ⟨u, h2 ▸ one_pos, h1 ▸ one_pos⟩
    · rw [(hsame q hs).fderiv_eq]
      exact hout q hq (hfrv q hq ▸ h0)
  · by_cases hs : q ∈ tsupport η
    · refine iff_of_false (fun h0 => ?_) fun h0 => ?_
      · obtain ⟨u, h1, -⟩ := hboth q hq hs 1 0
        simp [h0] at h1
      · obtain ⟨v, w, hvw⟩ := hsupp hs
        simp [h0] at hvw
    · rw [(hsame q hs).fderiv_eq]
  · obtain ⟨v, w, hvw⟩ := hsupp hs
    simp [h0] at hvw
  · obtain ⟨a, φ, hp⟩ := hcorner q hq hfq
    have hp' : IsCornerPair T K 1 f q a φ := hp
    obtain ⟨ha, hal, ha0, hpre, hφ, heq⟩ := hp
    refine ⟨a, φ, ha, hal, ha0, hpre, hφ, heq, ?_⟩
    obtain ⟨hA0, hh0⟩ := hSA q hq hfq
    have hac : ContDiff ℝ ∞ a := hal.contMDiff.contDiff
    have hqf : q ∈ frontier K := ((hS q).1 ⟨hq, hfq⟩).1
    have hda : ∀ {H : E4 → ℝ}, ContDiff ℝ ∞ H → ∀ v,
        fderiv ℝ (H ∘ a) 0 v = fderiv ℝ H q (fderiv ℝ a 0 v) := fun {H} hH v => by
      rw [fderiv_comp 0 (hH.differentiable (by simp) _) (hac.differentiable (by simp) _), ha0]
      rfl
    set e₃ : E4 := EuclideanSpace.single 3 1
    have h3 : fderiv ℝ (h' ∘ a) 0 e₃ = 0 := by
      rw [hda hh's, hder, hA0, hκ0.deriv, show κ 0 = 0 by simp [κ], zero_mul, add_zero, mul_one,
        ← hda hh, ← hda hA]
      exact hη q ⟨hq, hfq⟩ a φ hp'
    have h01 : ∀ v : E4, v 2 = 0 → v 3 = 0 → fderiv ℝ (h' ∘ a) 0 v = 0 := fun v => by
      exact hp'.fderiv_eq_zero hh's fun z hz hfz => by simp [hh', κ, hSA z hz hfz]
    set μ := -fderiv ℝ (h' ∘ a) 0 (EuclideanSpace.single 2 1)
    have hval : ∀ v : E4, fderiv ℝ (h' ∘ a) 0 v = -(μ * v 2) := fun v => by
      have e : v = (v - v 2 • EuclideanSpace.single 2 1 - v 3 • e₃) +
          v 2 • EuclideanSpace.single 2 1 + v 3 • e₃ := by abel
      conv_lhs => rw [e]
      rw [map_add, map_add, map_smul, map_smul, h3, h01 _ (by simp [e₃]) (by simp [e₃])]
      simp [μ, mul_comm]
    -- on the boundary the height does not rise where the second coordinate is positive
    have hlim : Tendsto (fun s : ℝ => s • (EuclideanSpace.single 2 1 : E4)) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul _ _)).mono_left
        nhdsWithin_le_nhds
    have hμ : 0 ≤ μ := by
      have := nonneg_of_eventually_nonneg_line (G := fun z => -(h' ∘ a) z)
        ((hh's.comp hac).differentiable (by simp) 0).neg
        (p := 0) (v := EuclideanSpace.single 2 1) (by simp [ha0, hfrv q hqf, hh0]) ?_
      · rw [fderiv_fun_neg] at this
        simpa [μ] using this
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      rw [zero_add, Function.comp_apply, neg_nonneg]
      have hz : a (s • EuclideanSpace.single 2 1) ∈ frontier K := hp'.mem_frontier (by simp)
      rw [hfrv _ hz, ← hle _ hz, heq _ (by simp), ← mem_preimage, hφ.2.2 0]
      have e : (⟨s, 0⟩ : ℂ).arg = 0 := by
        rw [show (⟨s, 0⟩ : ℂ) = ((s : ℝ) : ℂ) from rfl, Complex.arg_ofReal_of_nonneg hs.le]
      have hn : ‖(⟨s, 0⟩ : ℂ)‖ = s := by
        rw [show (⟨s, 0⟩ : ℂ) = ((s : ℝ) : ℂ) from rfl, Complex.norm_real,
          Real.norm_of_nonneg hs.le]
      have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]
      have hs2 : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
          Real.sin_pi_div_three]
      obtain ⟨b0, b1, -⟩ := blockForm_apply (cornerMap 1 (s • EuclideanSpace.single 2 1))
      rw [mem_sectorBlock_iff_blockForm, zero_add, b0, b1]
      simp [planeCoords, pairEquiv, splitPlane, cornerMap, e, hn, hc, hs2]
      constructor <;> field_simp <;> linarith
    refine ⟨μ, hμ.lt_of_ne fun hμ0 => ?_, fun v => ?_⟩
    · obtain ⟨u, hu1, hu2⟩ : ∃ u, fderiv ℝ A q u = 0 ∧ fderiv ℝ h' q u ≠ 0 := by
        by_cases hs : q ∈ tsupport η
        · obtain ⟨u, h1, h2⟩ := hboth q hq hs 1 0
          exact ⟨u, h2, h1 ▸ one_ne_zero⟩
        · rw [(hsame q hs).fderiv_eq]
          exact hreg q hqf hh0
      obtain ⟨w, rfl⟩ := hp'.exists_fderiv_eq u
      refine hu2 ?_
      have := hval w
      rwa [← hμ0, zero_mul, neg_zero, hda hh's] at this
    · simp [hval, cornerRate]

end HandleCalculus.Trisect

end
