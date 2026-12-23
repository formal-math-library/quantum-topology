/-
Isomorphisms of connections with the same twin traces keep cylinder functions of twin traces.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Fields
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Full
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Signs

/-!
# Connections with the same twin traces

Let two bundles over an orbifold be trivialised over a full part.  Connections on them with the same
twin traces, one of them irreducible over the region of the second loops, correspond under an
isomorphism of the bundles.  This isomorphism keeps all cylinder functions of twin traces.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.exists_isBundleMap_eval_eq`
-/

open scoped Manifold ContDiff Quaternion
open Set TopologicalSpace FarTopology.InstantonClosed
open InstantonFloer.Closed (CylinderData OrientedFrame Form IsConnection alongCurve
  exists_clm_eq_star)
open FurtherProofs.InstantonKnot (formMap formMap_apply formMap_formMap)

noncomputable section

namespace FurtherProofs.Orbifold

section Transport

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {R : Set M}
  {χ χ' : (ℝ → M) → ℝ}

/-- The loops of a solid torus have one sign. -/
private theorem sign_eq (hχ : IsSign R χ) (D : TwinData R) (k : Fin D.l)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) :
    χ (fun τ => D.tori.q (D.pair (k, 1)) τ y) = χ fun τ => D.tori.q (D.pair (k, 1)) τ 0 := by
  have hq := D.tori.contMDiff_q (D.pair (k, 1))
  let F : C(unitInterval × ℝ, M) := ⟨fun p => D.tori.q (D.pair (k, 1)) p.2 ((p.1 : ℝ) • y),
    hq.continuous.comp (f := fun p : unitInterval × ℝ => (p.2, (p.1 : ℝ) • y)) (by fun_prop)⟩
  have h1 (s : unitInterval) : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (F.curry s) :=
    hq.comp (contDiff_id.prodMk (contDiff_const (c := (s : ℝ) • y))).contMDiff
  have h2 (s : unitInterval) : F.curry s (2 * Real.pi) = F.curry s 0 := (D.tori.periodic_q _ _).eq
  have h3 (s : unitInterval) : range (F.curry s) ⊆ R := range_subset_iff.2 fun τ =>
    D.mem_q k τ _ (by
      rw [norm_smul, Real.norm_of_nonneg s.2.1]
      exact mul_le_one₀ s.2.2 (norm_nonneg _) hy)
  have h4 : IsLocallyConstant fun s => χ (F.curry s) := (IsLocallyConstant.iff_eventually_eq _).2
    fun s => (F.curry.continuous.continuousAt.eventually
      (hχ.eventually_eq (h1 s) (h2 s) (h3 s))).mono fun r hr => hr (h1 r) (h2 r)
  refine Eq.trans (congrArg χ (funext fun τ => ?_)) ((h4.apply_eq_of_preconnectedSpace 1 0).trans
    (congrArg χ (funext fun τ => ?_)))
  · simp [F]
  · simp [F]

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  {A B : Form M} (hA : IsConnection A) (hB : IsConnection B)
include hA hB

/-- Functions of twin traces see only the twin traces with the signs. -/
theorem TwinData.eval_eq (hχ : IsSign R χ) (hχ' : IsSign R χ') (D : TwinData R)
    (h : ∀ k y, ‖y‖ ≤ 1 → χ (fun τ => D.tori.q (D.pair (k, 1)) τ y) * twin (fun j =>
        curveTransport e A (fun τ => D.tori.q (D.pair (k, j)) τ y) (2 * Real.pi)) =
      χ' (fun τ => D.tori.q (D.pair (k, 1)) τ y) * twin fun j =>
        curveTransport e B (fun τ => D.tori.q (D.pair (k, j)) τ y) (2 * Real.pi)) :
    D.eval e χ A = D.eval e χ' B := by
  rw [TwinData.eval, TwinData.eval, CylinderData.eval_eq_loopHolonomy e _ 0 hA,
    CylinderData.eval_eq_loopHolonomy e _ 0 hB]
  refine MeasureTheory.integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [(loopHolonomy_eq e _ hA hA y).1, (loopHolonomy_eq e _ hB hB y).1]
  rcases le_or_gt ‖y‖ 1 with hy | hy
  · refine congrArg (· * D.tori.μ y) (congrArg D.f (funext fun k => ?_))
    have h1 := h k y hy
    rw [sign_eq hχ D k hy, sign_eq hχ' D k hy] at h1
    exact h1
  · obtain ⟨r, hr, h1⟩ := D.tori.support_μ
    have h2 : D.tori.μ y = 0 := h1 y (hr.le.trans hy.le)
    show _ * D.tori.μ y = _ * D.tori.μ y
    rw [h2, mul_zero, mul_zero]

omit hB in
/-- A flat path which runs through a part of a curve. -/
private theorem curveTransport_flatTime {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ γ) (t : ℝ) :
    IsFlatPath (γ 0) (γ t) (γ ∘ fun s => t * flatTime s) ∧
      curveTransport e A (γ ∘ fun s => t * flatTime s) 1 = curveTransport e A γ t := by
  have h1 : ContDiff ℝ ∞ fun s => t * flatTime s := contDiff_const.mul contDiff_flatTime
  refine ⟨⟨hγ.comp h1.contMDiff, fun s hs => ?_, fun s hs => ?_⟩, ?_⟩
  · simp [flatTime_early hs]
  · simp [flatTime_late hs]
  · rw [curveTransport_comp e hγ hA h1, flatTime_early (τ := 0) (by norm_num), mul_zero,
      flatTime_late (τ := 1) (by norm_num), mul_one, curveTransport_zero e hγ hA, star_one, mul_one]

variable {g : ℍ[ℝ]} (hg : ‖g‖ = 1) {W : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {x : M}
  (hW : ∀ y c, IsFlatPath x y c → ∀ q,
    W y (curveTransport e A c 1 * q * star (curveTransport e A c 1)) =
      curveTransport e B c 1 * (g * q * star g) * star (curveTransport e B c 1))
  {c γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ γ) (hc : IsFlatPath x (γ 0) c)
include hW hγ hc

/-- The isomorphisms along a curve. -/
private theorem apply_eq_mul (t : ℝ) {u : ℍ[ℝ]} (hu : u = curveTransport e B γ t *
      (curveTransport e B c 1 * g * star (curveTransport e A c 1)) * star (curveTransport e A γ t))
    (q : ℍ[ℝ]) : W (γ t) q = u * q * star u := by
  obtain ⟨h1, h2⟩ := curveTransport_flatTime e hA hγ t
  obtain ⟨-, h3⟩ := curveTransport_flatTime e hB hγ t
  have h4 := hW _ _ (isFlatPath_composite hc h1)
    (star (curveTransport e A γ t * curveTransport e A c 1) * q *
      (curveTransport e A γ t * curveTransport e A c 1))
  rw [curveTransport_composite e hc h1 hA, curveTransport_composite e hc h1 hB, h2, h3] at h4
  have h5 (p : ℍ[ℝ]) : curveTransport e A γ t * (star (curveTransport e A γ t) * p) = p := by
    rw [← mul_assoc, (star_mul_curveTransport e hγ hA t).2, one_mul]
  have h6 (p : ℍ[ℝ]) : curveTransport e A c 1 * (star (curveTransport e A c 1) * p) = p := by
    rw [← mul_assoc, (star_mul_curveTransport e hc.1 hA 1).2, one_mul]
  simp only [star_mul, mul_assoc, h5, h6, (star_mul_curveTransport e hγ hA t).2, mul_one] at h4
  rw [h4, hu]
  simp only [star_mul, star_star, mul_assoc]

variable {A' B' : Form M} (hA' : IsConnection A') (hB' : IsConnection B')
  (h : ∀ i y, W y ((A' - A) i y) = (B' - B) i y) {u : ℍ[ℝ]}
  (hu : u = curveTransport e B c 1 * g * star (curveTransport e A c 1))
include hg hA' hB' h hu

/-- The transports of all pairs of corresponding connections differ in the same way. -/
private theorem curveTransport_mul (t : ℝ) : curveTransport e B' γ t * u =
    curveTransport e B γ t * u * star (curveTransport e A γ t) * curveTransport e A' γ t := by
  have h1 (s : ℝ) : alongCurve e B' γ s - alongCurve e B γ s =
      W (γ s) (alongCurve e A' γ s - alongCurve e A γ s) := by
    simp only [alongCurve_eq_frameSpeed, ← Finset.sum_sub_distrib, ← smul_sub, map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (h i (γ s)).symm
  obtain ⟨L, hL⟩ := exists_clm_eq_star
  have h2 := eq_curveTransport_mul e hγ hB' convex_univ (mem_univ 0)
    (u := fun s => curveTransport e B γ s * u * star (curveTransport e A γ s) *
      curveTransport e A' γ s) (fun s _ => by
      refine (((((hasDerivAt_curveTransport e hγ hB s).mul_const u).mul
        ((L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_curveTransport e hγ hA s)
          ).congr_of_eventuallyEq (.of_forall fun s => (hL _).symm))).mul
            (hasDerivAt_curveTransport e hγ hA' s)).congr_deriv ?_).hasDerivWithinAt
      obtain ⟨p, hp⟩ : ∃ p, p = curveTransport e B γ s * u * star (curveTransport e A γ s) :=
        ⟨_, rfl⟩
      have hp1 : ‖p‖ = 1 := by
        simp [hp, hu, hg, norm_curveTransport e hγ hA, norm_curveTransport e hγ hB,
          norm_curveTransport e hc.1 hA, norm_curveTransport e hc.1 hB]
      have h3 : (alongCurve e B' γ s - alongCurve e B γ s) * p =
          p * (alongCurve e A' γ s - alongCurve e A γ s) := by
        rw [h1, apply_eq_mul e hA hB hW hγ hc s (hp.trans (congrArg (_ * · * _) hu)), mul_assoc,
          (LinearTransport.star_mul_self_of_norm_eq_one hp1).1, mul_one]
      rw [hp] at h3
      simp only [hL, star_mul, star_neg, Pi.mul_apply,
        Quaternion.star_eq_neg.2 (re_alongCurve e hA γ s)]
      linear_combination (norm := noncomm_ring) h3 * curveTransport e A' γ s) (mem_univ t)
  simpa [curveTransport_zero e hγ, hA, hA', hB] using h2.symm

/-- **Transports round closed curves** of corresponding connections are conjugate up to signs, for
curves in `R` the signs `χ`. -/
private theorem exists_curveTransport_eq_smul (hχ : IsSign R χ) (hgR : ∀ c, IsFlatPath x x c →
      (range c ⊆ R → χ c • curveTransport e B c 1 = g * curveTransport e A c 1 * star g) ∧
        (curveTransport e B c 1 = g * curveTransport e A c 1 * star g ∨
          curveTransport e B c 1 = -(g * curveTransport e A c 1 * star g)))
    (hγ1 : γ (2 * Real.pi) = γ 0) (hcR : range c ⊆ R) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ (range γ ⊆ R → ε = χ γ) ∧ curveTransport e B' γ (2 * Real.pi) =
      ε • (u * curveTransport e A' γ (2 * Real.pi) * star u) := by
  obtain ⟨h1, -⟩ := curveTransport_flatTime e hA hγ (2 * Real.pi)
  rw [hγ1] at h1
  have h2 := isFlatPath_composite hc h1
  have h3 {C : Form M} (hC : IsConnection C) : curveTransport e C (composite (composite c
      (γ ∘ fun s => 2 * Real.pi * flatTime s)) fun t => c (1 - t)) 1 =
        star (curveTransport e C c 1) * (curveTransport e C γ (2 * Real.pi) *
          curveTransport e C c 1) := by
    rw [curveTransport_composite e h2 hc.symm hC, curveTransport_composite e hc h1 hC,
      (hc.symm_transport e hC hC).1, (curveTransport_flatTime e hC hγ (2 * Real.pi)).2]
  obtain ⟨ε, hε, hεR, h4⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ (range γ ⊆ R → ε = χ γ) ∧
      star (curveTransport e B c 1) * (curveTransport e B γ (2 * Real.pi) *
        curveTransport e B c 1) = ε • (g * (star (curveTransport e A c 1) *
          (curveTransport e A γ (2 * Real.pi) * curveTransport e A c 1)) * star g) := by
    rw [← h3 hA, ← h3 hB]
    obtain ⟨h4, h5⟩ := hgR _ (isFlatPath_composite h2 hc.symm)
    by_cases hγR : range γ ⊆ R
    · rw [hχ.eq_of_isFlatPath hc hcR hγ rfl hγ1 hγR (contDiff_const.mul contDiff_flatTime)
        (fun t ht => by rw [flatTime_early ht, mul_zero])
        (fun t ht => by rw [flatTime_late ht, mul_one])] at h4
      refine ⟨χ γ, hχ.eq_one_or γ, fun _ => rfl, ?_⟩
      rw [← h4 ?_, smul_smul]
      · rcases hχ.eq_one_or γ with h | h <;> simp [h]
      · rw [range_composite h2 hc.symm, range_composite hc h1]
        exact union_subset (union_subset hcR ((range_comp_subset_range _ γ).trans hγR))
          ((range_comp_subset_range (fun t => 1 - t) c).trans hcR)
    · rcases h5 with h5 | h5
      · exact ⟨1, .inl rfl, fun h => absurd h hγR, by rw [h5, one_smul]⟩
      · exact ⟨-1, .inr rfl, fun h => absurd h hγR, by rw [h5, neg_one_smul]⟩
  refine ⟨ε, hε, hεR, ?_⟩
  have hu1 : ‖u‖ = 1 := by
    simp [hu, hg, norm_curveTransport e hc.1 hA, norm_curveTransport e hc.1 hB]
  have h5 : curveTransport e B γ (2 * Real.pi) * u * star (curveTransport e A γ (2 * Real.pi)) =
      ε • u := by
    have h5 := congrArg (curveTransport e B c 1 * ·) h4
    simp only [← mul_assoc, (star_mul_curveTransport e hc.1 hB 1).2, one_mul, mul_smul_comm] at h5
    rw [hu, ← mul_assoc, ← mul_assoc, h5]
    simp only [smul_mul_assoc, mul_assoc]
    simp only [← mul_assoc (star g) g, (LinearTransport.star_mul_self_of_norm_eq_one hg).1, one_mul,
      ← mul_assoc (curveTransport e A c 1), (star_mul_curveTransport e hc.1 hA 1).2,
      (star_mul_curveTransport e hγ hA (2 * Real.pi)).2, mul_one]
  have h6 := curveTransport_mul e hA hB hg hW hγ hc hA' hB' h hu (2 * Real.pi)
  rw [← mul_one (curveTransport e B' γ _), ← (LinearTransport.star_mul_self_of_norm_eq_one hu1).2,
    ← mul_assoc, h6, h5, smul_mul_assoc, smul_mul_assoc]

end Transport

open RegularPart

variable {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [OrbifoldSpace (𝓡 3) X]
  {T : MetricFrame (𝓡 3) X 3} {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U}
  {F F' : QuaternionBundle T} {e : OrientedFrame o}

/-- **Connections with the same twin traces** correspond under an isomorphism which keeps all
cylinder functions of twin traces. -/
theorem QuaternionBundle.Trivialization.exists_isBundleMap_eval_eq (V : F.Trivialization e)
    (V' : F'.Trivialization e) (hU : IsFull U) {R : Set X} (hR : IsOpen R) (hR' : IsPreconnected R)
    {x : U} (hx : x.1.1 ∈ R) {χ χ' : (ℝ → U) → ℝ} (hχ : IsSign {y : U | y.1.1 ∈ R} χ)
    (hχ' : IsSign {y : U | y.1.1 ∈ R} χ') {a b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.IsConnection a) (hb : F'.IsConnection b) (hspan : Submodule.span ℝ
      (loopTransports e (V.connection a) {y : U | y.1.1 ∈ R} x) = ⊤)
    (h : IsTwin e {y : U | y.1.1 ∈ R} x (χ * χ') (V.connection a) (V'.connection b)) :
    ∃ (Φ : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (c : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]),
      F.IsBundleMap F' (.refl X) Φ 1 c ∧ (∀ y, a y = formMap 1 (Φ y).symm (b y) + c y) ∧
        ∀ (D : TwinData {y : U | y.1.1 ∈ R}) a' b', F.IsConnection a' → F'.IsConnection b' →
          (∀ y, a' y = formMap 1 (Φ y).symm (b' y) + c y) →
            D.eval e χ (V.connection a') = D.eval e χ' (V'.connection b') := by
  have hA := V.isConnection_connection ha
  have hB := V'.isConnection_connection hb
  have : PreconnectedSpace U := ⟨by simpa using hU.isPreconnected isOpen_univ isPreconnected_univ⟩
  have hs := hχ.mul hχ'
  obtain ⟨g, hg, hgR⟩ := exists_conj_of_twin e hA hspan hB (hs.isLoopSign e x) h
  obtain ⟨W, hWmul, hW, hWD⟩ := exists_field_of_conj e hA hB hg fun c hc => (hgR c hc).2
  obtain ⟨Φ, c, hΦ, hac, hΦW⟩ := V.exists_isBundleMap V' hU ha hb hWmul hWD
  refine ⟨Φ, c, hΦ, hac, fun D a' b' ha' hb' hac' => ?_⟩
  have hA' := V.isConnection_connection ha'
  have hB' := V'.isConnection_connection hb'
  have hm (y : U) : V.matrix y = V'.matrix y := T.onRegular.eq_of_sum_smul_frame_eq fun i =>
    (V.isBundleMap.mfderiv_frame i (mem_univ y)).symm.trans
      (V'.isBundleMap.mfderiv_frame i (mem_univ y))
  have hd (i : Fin 3) (y : U) : W y ((V.connection a' - V.connection a) i y) =
      (V'.connection b' - V'.connection b) i y := by
    have h1 : (a' - a) y.1.1 = formMap 1 (Φ y.1.1).symm ((b' - b) y.1.1) := by
      rw [Pi.sub_apply, hac, hac', add_sub_add_right_eq_sub, ← map_sub]
      rfl
    have h2 (q : ℍ[ℝ]) : W y ((V.toFibre y).symm ((Φ y.1.1).symm q)) = (V'.toFibre y).symm q := by
      rw [LinearIsometryEquiv.eq_symm_apply, ← hΦW]
      simp
    rw [V.connection_sub, V'.connection_sub, form, form, h1, formMap_formMap, mul_one, hm,
      formMap_apply, formMap_apply, map_sum]
    exact Finset.sum_congr rfl fun l _ => (map_smul _ _ _).trans (congrArg _ (h2 _))
  refine D.eval_eq e hA' hB' hχ hχ' fun k y hy => ?_
  -- the two loops through a point of the disc
  obtain ⟨η, hη, hbase⟩ := D.tori.base_q
  have h0 (j : Fin 2) : D.tori.q (D.pair (k, 1)) 0 y = D.tori.q (D.pair (k, j)) 0 y :=
    hbase _ _ 0 y (by simp [hη.le]) hy
  obtain ⟨p, hp, hpR⟩ := exists_isFlatPath_subset e (hR.preimage (by fun_prop))
    (hU.isPreconnected hR hR') hx (D.mem_q k 0 y hy)
  choose ε hε hεR hT using fun j : Fin 2 => exists_curveTransport_eq_smul e hA hB hg hW
    (γ := fun τ => D.tori.q (D.pair (k, j)) τ y)
    ((D.tori.contMDiff_q _).comp (contDiff_id.prodMk contDiff_const).contMDiff) (h0 j ▸ hp) hA' hB'
    hd rfl hs hgR (D.tori.periodic_q _ y).eq hpR
  have h1 (q : Fin 2 → ℍ[ℝ]) : twin (fun j => ε j • q j) = ε 1 * twin q := by
    rcases hε 0 with h | h <;> simp [twin, h, mul_left_comm]
  simp only [hT]
  rw [h1, hεR 1 (range_subset_iff.2 fun τ => D.mem_q k τ y hy), Pi.mul_apply, twin_conj (by
    simp [hg, norm_curveTransport e hp.1 hA, norm_curveTransport e hp.1 hB])]
  rcases hχ'.eq_one_or fun τ => D.tori.q (D.pair (k, 1)) τ y with h | h <;> simp [h]

end FurtherProofs.Orbifold
