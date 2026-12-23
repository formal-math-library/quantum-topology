/-
Homeomorphisms of a ball that are linear on the segments from a point, or supported in a collar.
-/
import Canon.Bridge.Proofs.Export.Manifold.RegularIsotopy
import Canon.Lemmas.Topology.RadialExtension
import Canon.Lemmas.Topology.SphereCone
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Linear and collared extensions

The boundary values of a homeomorphism of a convex body extend linearly to the segments from any
interior point: the gauge of the body turns them into radii of the unit ball.  The end of an
isotopy of the unit sphere extends over a thin collar, in which the radii over the fixed points
stay in place.

## Main results

* `FurtherProofs.HaydenSundberg.exists_conical`: extension along the segments from a point.
* `FurtherProofs.HaydenSundberg.exists_collarExtension`: extension over a collar.
-/

open Set Metric Filter Function Topology

noncomputable section

namespace FurtherProofs.HaydenSundberg

open Homeomorph.SphereCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial extension is linear on the radii. -/
theorem cone_smul (k : sphere (0 : E) 1 → sphere (0 : E) 1) (u : sphere (0 : E) 1) {t : ℝ}
    (ht : 0 ≤ t) : cone k (t • (u : E)) = t • (k u : E) := by
  have hu := mem_sphere_zero_iff_norm.1 u.2
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_smul, zero_smul, cone_zero]
  · have h0 : t • (u : E) ≠ 0 := smul_ne_zero ht.ne' fun h => by simp [h] at hu
    have hn : ‖t • (u : E)‖ = t := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg ht.le]
    have hd : dir (t • (u : E)) h0 = u := Subtype.ext <| by
      show ‖t • (u : E)‖⁻¹ • t • (u : E) = u
      rw [hn, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    rw [cone_of_ne_zero k h0, hn, hd]

/-- **Coning.** The values on the boundary of a homeomorphism which keeps a convex body extend
linearly to the segments that join the boundary to a point inside. -/
theorem exists_conical {K : Set E} (hK : Convex ℝ K) (hcl : IsClosed K)
    (hb : Bornology.IsBounded K) {a : E} (ha : a ∈ interior K) (P : E ≃ₜ E) (hP : P '' K = K) :
    ∃ G : E ≃ₜ E, G '' K = K ∧ ∀ x ∈ frontier K, ∀ t ∈ Icc (0 : ℝ) 1,
      G (a + t • (x - a)) = a + t • (P x - a) := by
  let s : Set E := (· + a) ⁻¹' K
  have hsc : Convex ℝ s := hK.translate_preimage_left a
  have hs0 : s ∈ 𝓝 0 := (continuous_add_const a).continuousAt.preimage_mem_nhds
    (by rw [zero_add]; exact mem_interior_iff_mem_nhds.1 ha)
  have hsimg : Homeomorph.addRight (-a) '' K = s := by
    rw [Homeomorph.image_eq_preimage_symm]
    exact congrArg (· ⁻¹' K) (funext fun x => congrArg (x + ·) (neg_neg a))
  have hscl : IsClosed s := hcl.preimage (continuous_add_const a)
  have hsb : Bornology.IsVonNBounded ℝ s := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
    refine (NormedSpace.isVonNBounded_iff ℝ).2 (isBounded_iff_forall_norm_le.2 ⟨C + ‖a‖, ?_⟩)
    exact fun x hx => (norm_le_add_norm_add x a).trans (add_le_add_left (hC _ hx) _)
  let ψ : E ≃ₜ E := (Homeomorph.addRight (-a)).trans (gaugeRescaleHomeomorph s (closedBall 0 1)
    hsc hs0 hsb (convex_closedBall _ _) (closedBall_mem_nhds _ one_pos)
    (NormedSpace.isVonNBounded_closedBall _ _ _))
  have hψ : ∀ x, ψ x = gaugeRescale s (closedBall 0 1) (x + -a) := fun _ => rfl
  have hψK : ψ '' K = closedBall 0 1 := by
    have h := image_gaugeRescaleHomeomorph_closure hsc hs0 hsb (convex_closedBall (0 : E) 1)
      (closedBall_mem_nhds _ one_pos) (NormedSpace.isVonNBounded_closedBall _ _ _)
    rw [hscl.closure_eq, isClosed_closedBall.closure_eq] at h
    exact (image_comp (gaugeRescaleHomeomorph s (closedBall 0 1) _ _ _ _ _ _)
      (Homeomorph.addRight (-a)) K).trans ((congrArg _ hsimg).trans h)
  have hψt : ∀ x, ∀ t : ℝ, 0 ≤ t → ψ (a + t • (x - a)) = t • ψ x := fun x t ht => by
    rw [hψ, hψ, ← gaugeRescale_smul _ _ ht]
    congr 1
    abel_nf
  have hψf : ψ '' frontier K = sphere 0 1 := by
    rw [ψ.image_frontier, hψK, frontier_closedBall _ one_ne_zero]
  let Q : E ≃ₜ E := (ψ.symm.trans P).trans ψ
  have hQψ : ∀ x, Q (ψ x) = ψ (P x) := fun x => by simp [Q]
  have hQ : ∀ x, x ∈ sphere (0 : E) 1 ↔ Q x ∈ sphere (0 : E) 1 := fun x => by
    have h : Q '' sphere 0 1 = sphere 0 1 := by
      rw [← hψf, ← image_comp, show Q ∘ ψ = ψ ∘ P from funext hQψ, image_comp, P.image_frontier, hP]
    conv_rhs => rw [← h]
    exact Q.injective.mem_set_image.symm
  let R := (Q.subtype hQ).radialExtension
  refine ⟨(ψ.trans R).trans ψ.symm, ?_, fun x hx t ht => ?_⟩
  · have hR : R '' closedBall 0 1 = closedBall 0 1 := by
      ext y
      rw [← R.apply_symm_apply y, R.injective.mem_set_image, mem_closedBall_zero_iff,
        mem_closedBall_zero_iff, Homeomorph.norm_radialExtension]
    rw [show ⇑((ψ.trans R).trans ψ.symm) = ψ.symm ∘ R ∘ ψ from rfl, image_comp, image_comp, hψK, hR,
      ← hψK, ← image_comp, ψ.symm_comp_self, image_id]
  · have hu : ψ x ∈ sphere (0 : E) 1 := hψf ▸ mem_image_of_mem ψ hx
    show ψ.symm (R (ψ _)) = _
    rw [hψt x t ht.1, ψ.symm_apply_eq, hψt _ t ht.1, ← hQψ]
    exact cone_smul (Q.subtype hQ) ⟨ψ x, hu⟩ ht.1

/-- **Collars.** The end of an isotopy of the sphere relative to a set extends to a homeomorphism
which keeps the norm and fixes a smaller ball and the radii to the points of the set. -/
theorem exists_collarExtension {V : Set (sphere (0 : E) 1)}
    {θ : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1} (hθ : Canon.IsIsotopicToIdRel V θ) {r₀ : ℝ}
    (h₀ : r₀ < 1) :
    ∃ Θ : E ≃ₜ E, (∀ x, ‖Θ x‖ = ‖x‖) ∧ (∀ u : sphere (0 : E) 1, Θ u = θ u) ∧
      (∀ x, ‖x‖ ≤ r₀ → Θ x = x) ∧ ∀ u ∈ V, ∀ r : ℝ, 0 ≤ r → Θ (r • (u : E)) = r • (u : E) := by
  obtain ⟨F, hF, hF0, hF1, hFV⟩ := hθ
  have hsymm : ∀ p, (F.symm p).1 = p.1 := fun p => by rw [← hF, F.apply_symm_apply]
  have hpair : ∀ s x, (s, (F (s, x)).2) = F (s, x) := fun s x => Prod.ext (hF (s, x)).symm rfl
  have hpair' : ∀ s x, (s, (F.symm (s, x)).2) = F.symm (s, x) :=
    fun s x => Prod.ext (hsymm (s, x)).symm rfl
  let σ : ℝ → unitInterval := fun r => projIcc 0 1 zero_le_one ((r - r₀) / (1 - r₀))
  have hσ : Continuous σ := continuous_projIcc.comp (by fun_prop)
  have hσ1 : σ 1 = 1 := by
    simp only [σ, div_self (sub_pos.2 h₀).ne']
    exact projIcc_right (zero_le_one' ℝ)
  have hσ0 : ∀ r ≤ r₀, σ r = 0 := fun r hr => projIcc_of_le_left _
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hc : ∀ {G : unitInterval × sphere (0 : E) 1 → unitInterval × sphere (0 : E) 1},
      Continuous G → Continuous fun x : E => cone (fun u => (G (σ ‖x‖, u)).2) x := fun hG =>
    (continuous_cone_family (continuous_snd.comp hG)).comp
      ((hσ.comp continuous_norm).prodMk continuous_id)
  refine ⟨⟨⟨fun x => cone (fun u => (F (σ ‖x‖, u)).2) x,
    fun x => cone (fun u => (F.symm (σ ‖x‖, u)).2) x, fun x => ?_, fun x => ?_⟩,
    hc F.continuous, hc F.symm.continuous⟩, fun x => norm_cone (fun u => (F (σ ‖x‖, u)).2) x,
    fun u => ?_, fun x hx => ?_,
    fun u hu r hr => ?_⟩
  · dsimp only
    rw [norm_cone, cone_cone]
    refine Eq.trans (congrArg (cone · x) (funext fun u => ?_)) (cone_id x)
    simp [hpair]
  · dsimp only
    rw [norm_cone, cone_cone]
    refine Eq.trans (congrArg (cone · x) (funext fun u => ?_)) (cone_id x)
    simp [hpair']
  · show cone (fun v => (F (σ ‖(u : E)‖, v)).2) (u : E) = _
    rw [mem_sphere_zero_iff_norm.1 u.2, hσ1, cone_of_norm_eq_one _ (mem_sphere_zero_iff_norm.1 u.2),
      hF1]
  · show cone (fun v => (F (σ ‖x‖, v)).2) x = _
    rw [hσ0 _ hx]
    refine Eq.trans (congrArg (cone · x) (funext fun u => ?_)) (cone_id x)
    rw [hF0]
    rfl
  · show cone (fun v => (F (σ ‖r • (u : E)‖, v)).2) (r • (u : E)) = _
    rw [cone_smul _ u hr, hFV _ u hu]

end FurtherProofs.HaydenSundberg
