/-
Two-ball diagrams cut along a round ball in which the surface is a cone.
-/
import Canon.Lemmas.Lasagna.Cutting.Diagram
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.FurtherNotions.FoamAlgebraUnique.Many.Keeps
import Canon.Lemmas.FurtherNotions.FoamAlgebraUnique.Proofs.Many.Crossed

/-!
# Cutting along a round ball

If the surface of a diagram with two balls is a cone near a round sphere that holds one of the
balls and leaves out the other, the diagram is cut along the sphere into a diagram with one ball
and one with a round ball.

## Main results

* `Lasagna.Surface.sub_mem_span_of_cone`: the radial vectors are tangent to the cone.
* `Lasagna.Diagram.exists_cut_round`: the two parts.
-/

open scoped Manifold ContDiff Topology
open Set Function Bundle Module Metric Filter

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A point off a centre is on the ray of a point of the unit sphere. -/
theorem exists_eq_add_smul {c x : E4} (h : 0 < ‖x - c‖) :
    ∃ p : S3, x = c + ‖x - c‖ • (p : E4) :=
  ⟨⟨‖x - c‖⁻¹ • (x - c), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.ne']⟩, by
    rw [smul_inv_smul₀ h.ne', add_sub_cancel]⟩

/-- **The radial vectors are tangent to a cone.** -/
theorem Surface.sub_mem_span_of_cone {S : Surface (𝓡 4) E4} {c : E4} {a b : ℝ} (ha : 0 < a)
    {M : Set S3} (h : ∀ p : S3, ∀ t ∈ Icc a b, c + t • (p : E4) ∈ S.carrier ↔ p ∈ M)
    {q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4} (hq : q ∈ S.frames)
    (hqa : a < ‖q.1.proj - c‖) (hqb : ‖q.1.proj - c‖ < b) :
    q.1.proj - c ∈ Submodule.span ℝ ({fibreVec q.1, fibreVec q.2} : Set E4) := by
  obtain ⟨p, hp⟩ := exists_eq_add_smul (ha.trans hqa)
  have hpM : p ∈ M := (h p _ ⟨hqa.le, hqb.le⟩).1 (hp ▸ (S.proj_mem_carrier_of_mem_frames hq).1)
  have h1 : HasDerivWithinAt (fun t : ℝ => c + t • (p : E4)) (p : E4) (Icc a b) ‖q.1.proj - c‖ := by
    simpa using (((hasDerivAt_id ‖q.1.proj - c‖).smul_const (p : E4)).const_add c).hasDerivWithinAt
  have h2 := S.mem_span_frames_of_hasDerivWithinAt
    (uniqueDiffOn_Icc (hqa.trans hqb) _ ⟨hqa.le, hqb.le⟩) ⟨hqa.le, hqb.le⟩ h1
    (fun t ht => (h p t ht).2 hpM) hq hp
  rw [show q.1.proj - c = ‖q.1.proj - c‖ • (p : E4) from sub_eq_of_eq_add' hp]
  exact Submodule.smul_mem _ _ h2

variable {k : Type} [CommRing k] {N : ℕ} {L₁ L₂ K : SphereLink}

/-- **A diagram with two balls cut along a round sphere** about one of them. -/
theorem Diagram.exists_cut_round
    (D : Diagram (Sum.elim (fun _ : Unit => L₁) fun _ : Unit => L₂) K) {c : E4} {a r b : ℝ}
    (ha : 0 < a) (har : a < r) (hrb : r < b) {M : Set S3}
    (h : ∀ p : S3, ∀ t ∈ Icc a b, c + t • (p : E4) ∈ D.surface.carrier ↔ p ∈ M)
    (hin : (D.ball (.inl ())).image ⊆ Metric.ball c r)
    (hout : Disjoint (D.ball (.inr ())).image (closedBall c r))
    (hc : closedBall c r ⊆ Metric.ball 0 1) :
    ∃ (M' : SphereLink) (D₁ : Diagram (fun _ : Unit => L₁) M')
      (D₂ : Diagram (Sum.elim (fun _ : Unit => L₂) fun _ : Unit => M') K), M'.carrier = M ∧
      (∀ (P : Theory.{0} k N) (G : ∀ K p, Submodule k (P.space K p)), P.Keeps G D₁ →
        P.Keeps G D₂ → P.Keeps G D) ∧
      (∀ p, (D₂.ball (.inr ())).toFun p = c + r • p) ∧
      D₂.ball (.inl ()) = D.ball (.inr ()) ∧
      D₂.surface.carrier = D.surface.carrier \ Metric.ball c r := by
  have hr : 0 < r := ha.trans har
  let β := Ball.affine c r hr
  have hβ : ∀ p, β.toFun p = c + r • p := fun _ => rfl
  have hβn : ∀ p, ‖β.toFun p - c‖ = r * ‖p‖ := fun p => by
    rw [hβ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
  have hβs : ∀ x, β.toFun (r⁻¹ • (x - c)) = x := fun x => by
    rw [hβ, smul_inv_smul₀ hr.ne', add_sub_cancel]
  have hβi : β.image = closedBall c r := by
    ext x
    rw [mem_closedBall_iff_norm]
    refine ⟨?_, fun hx => ⟨_, ?_, hβs x⟩⟩
    · rintro ⟨p, hp, rfl⟩
      rw [hβn]
      exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hp)
    · rwa [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
        inv_mul_le_one₀ hr]
  have hβo : β.toFun '' Metric.ball 0 1 = Metric.ball c r := by
    ext x
    rw [mem_ball_iff_norm]
    refine ⟨?_, fun hx => ⟨_, ?_, hβs x⟩⟩
    · rintro ⟨p, hp, rfl⟩
      rw [hβn]
      exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hp)
    · rwa [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_lt_one₀ hr]
  have hsp : ∀ p : S3, ‖β.sphereMap p - c‖ = r := fun p =>
    (hβn p).trans (by rw [norm_eq_of_mem_sphere, mul_one])
  have hbd : Disjoint D.surface.boundary (range β.sphereMap) := by
    rw [disjoint_left, D.boundary_eq']
    rintro _ hx ⟨p, rfl⟩
    have hpi : β.sphereMap p ∈ closedBall c r := mem_closedBall_iff_norm.2 (hsp p).le
    rcases hx with ⟨q, -, hq⟩ | hx
    · have h1 := mem_ball_zero_iff.1 (hc hpi)
      rw [← hq] at h1
      exact h1.ne (norm_eq_of_mem_sphere q)
    · obtain ⟨_ | _, q, -, hq⟩ := mem_iUnion.1 hx
      · have h1 := mem_ball_iff_norm.1 (hin ⟨q, sphere_subset_closedBall q.2, hq⟩)
        exact h1.ne (hsp p)
      · exact disjoint_left.1 hout ⟨q, sphere_subset_closedBall q.2, hq⟩ hpi
  obtain ⟨D', M', hb', hc', -, hiso, hM'⟩ := D.exists_crosses β
    (O := {x | a < ‖x - c‖ ∧ ‖x - c‖ < b}) (u := fun x => x - c)
    ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const))
    (contDiff_id.sub contDiff_const).contDiffOn
    (fun q hq hqO => Surface.sub_mem_span_of_cone ha h hq hqO.1 hqO.2) hbd
    fun p _ => ⟨⟨(hsp p).symm ▸ har, (hsp p).symm ▸ hrb⟩, p, by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]; norm_num, by
      rw [show fderiv ℝ β.toFun p = r • ContinuousLinearMap.id ℝ E4 from
        (((hasFDerivAt_id (p : E4)).const_smul r).const_add c).fderiv]
      exact add_sub_cancel_left c _⟩
  obtain ⟨D₁, D₂, hins, hn, hs, hcar, -⟩ := D'.exists_insertion_of_crosses β M'
    (hβi ▸ hc) (fun _ => by rw [hb', hβo]; exact hin) (fun _ => by rw [hb', hβi]; exact hout) hM'
  obtain ⟨D₃, hD₃, hD₃s⟩ := D₂.exists_relabel
    (L' := Sum.elim (fun _ : Unit => L₂) fun _ : Unit => M')
    (e := (Equiv.optionEquivSumPUnit Unit).symm) fun i => by
      rcases i with _ | _ <;> rfl
  refine ⟨M', D₁, D₃, ?_, fun P G h₁ h₃ => ?_, fun p => ?_, ?_, ?_⟩
  · have h1 := hc' ▸ hM'.1
    ext p
    refine ⟨fun hp => (h p r ⟨har.le, hrb.le⟩).1 (h1.superset ⟨p, hp, rfl⟩).1, fun hp => ?_⟩
    obtain ⟨q, hq, hqp⟩ := h1.subset ⟨(h p r ⟨har.le, hrb.le⟩).2 hp, p, rfl⟩
    have h2 : q = p := Subtype.ext (smul_right_injective E4 hr.ne' (add_left_cancel hqp))
    exact h2 ▸ hq
  · refine Theory.Keeps.of_isIsotopicRel (D' := D') ?_ hiso
    refine Theory.Keeps.of_isInsertion h₁ (D₂ := D₂) ?_ hins
    exact Theory.Keeps.of_relabel h₃ _ (fun i => by rcases i with _ | _ <;> rfl) hD₃ hD₃s
  · rw [hD₃]
    exact congrArg (fun b : Ball _ => b.toFun p) hn
  · rw [hD₃]
    exact (hs ()).trans (congrFun hb' _)
  · rw [hD₃s, hcar, hβo, hc']

end Lasagna

end
