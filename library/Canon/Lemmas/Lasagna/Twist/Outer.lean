/-
A diagram which is a product near the unit sphere, cut at the inner end of the product.
-/
import Canon.Lemmas.Lasagna.Cutting.Diagram
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Lasagna.UnitBall.Split
import Canon.Lemmas.Lasagna.UnitBall.StraightFrames

/-!
# Cutting off the product at the output sphere

A diagram whose surface is the product of the output link with `[r, 1]` outside the radius `r`,
framed at this radius by the scaled framing, is the part inside inserted into a cylinder.

## Main results

* `Lasagna.Theory.of_evaluate_eq_relabel`: renamed balls in the same order.
* `Lasagna.Diagram.exists_cut_outer`: the two parts and the value.
-/

open scoped Manifold ContDiff DirectSum Pointwise
open Metric Set Function

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {R : Type w} [CommRing R] {N : ℕ} {ι ι' : Type} {L : ι → SphereLink}
  {L' : ι' → SphereLink} {T : SphereLink}

/-- Renaming the balls in the same order keeps the value, the links and the labels being given up
to equality. -/
theorem Theory.of_evaluate_eq_relabel (A : Theory.{v} R N) [Fintype ι] [Fintype ι']
    [LinearOrder ι] [LinearOrder ι'] (D : Diagram L T) (D' : Diagram L' T) (e : ι' ≃ ι)
    (he : StrictMono e) (hb : ∀ i, D'.ball i = D.ball (e i)) (hS : D'.surface = D.surface)
    (hL : ∀ i, L' i = L (e i)) (d : ι → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i))
    (d' : ι' → ℤ × ℤ) (hd : ∀ i, d' i = d (e i)) (v' : ∀ i, A.space (L' i) (d' i))
    (hv : ∀ i, HEq (v' i) (v (e i))) :
    DirectSum.of (fun p => A.space T p) (D'.surface.degree N d') (A.evaluate D' d' v') =
      DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) := by
  obtain rfl : L' = fun i => L (e i) := funext hL
  obtain rfl : d' = fun i => d (e i) := funext hd
  obtain rfl : v' = fun i => v (e i) := funext fun i => eq_of_heq (hv i)
  refine Eq.trans ?_ (A.of_evaluate_reindex D e he d v)
  refine A.of_evaluate_eq_of_eqOn (D.reindex e) D' (fun i => ?_) ?_ ?_ ?_ _ _
  · rw [hb i]; exact fun _ _ => rfl
  all_goals rw [hS]; rfl

/-- **A diagram cut at the inner end of its product.** -/
theorem Diagram.exists_cut_outer (A : Theory.{v} R N) [Fintype ι] [LinearOrder ι]
    (D : Diagram L T) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hball : ∀ i, (D.ball i).image ⊆ Metric.ball 0 r)
    (hcone : D.surface.carrier ∩ {x | r ≤ ‖x‖} = T.cone r)
    (hnorm : ∀ v ∈ T.framing,
      (⟨r • (v.proj : E4), r • sphereVec v⟩ : TangentBundle (𝓡 4) E4) ∈ D.surface.normal) :
    ∃ (D₁ : Diagram L T) (F : Diagram (fun _ : Unit => T) T),
      (∀ p, (F.ball ()).toFun p = r • p) ∧ F.surface.carrier = T.cone r ∧
      F.surface.frames = T.coneFrames r ∧
      F.surface.normal = {v | v ∈ D.surface.normal ∧ r ≤ ‖v.proj‖} ∧
      (∀ i, ∀ p ∈ closedBall (0 : E4) 1, (D.ball i).toFun p = r • (D₁.ball i).toFun p) ∧
      (fun x : E4 => r • x) '' D₁.surface.carrier = {x | x ∈ D.surface.carrier ∧ ‖x‖ ≤ r} ∧
      Prod.map (tangentMap (𝓡 4) (𝓡 4) fun x : E4 => r • x)
          (tangentMap (𝓡 4) (𝓡 4) fun x : E4 => r • x) '' D₁.surface.frames =
        {q | q ∈ D.surface.frames ∧ ‖q.1.proj‖ ≤ r} ∧
      tangentMap (𝓡 4) (𝓡 4) (fun x : E4 => r • x) '' D₁.surface.normal =
        {v | v ∈ D.surface.normal ∧ ‖v.proj‖ ≤ r} ∧
      ∀ d v, DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) =
        DirectSum.of (fun p => A.space T p) (F.surface.degree N fun _ => D₁.surface.degree N d)
          (A.evaluate F (fun _ => D₁.surface.degree N d) fun _ => A.evaluate D₁ d v) := by
  set b := Ball.affine 0 r hr with hbdef
  have hbf : b.toFun = fun x : E4 => r • x := funext fun x => by simp [b, Ball.affine]
  have himg : ∀ x : E4, x ∈ b.image ↔ ‖x‖ ≤ r := fun x => by
    rw [Ball.image, hbf, image_smul, smul_unitClosedBall_of_nonneg hr.le,
      mem_closedBall_zero_iff]
  have hopen : ∀ x : E4, x ∉ b.toFun '' Metric.ball 0 1 ↔ r ≤ ‖x‖ := fun x => by
    rw [hbf, image_smul, smul_unitBall hr.ne', mem_ball_zero_iff, Real.norm_of_nonneg hr.le,
      not_lt]
  have hfr := D.frames_inter_of_carrier_inter hr hr1 hcone
  have hsph : b.sphereMap = (fun x : E4 => r • x) ∘
      fun q : sphere (0 : E4) 1 => (q : E4) := funext fun q => congrFun hbf q
  have htan : ∀ v : TangentBundle (𝓡 3) (sphere (0 : E4) 1),
      tangentMap (𝓡 3) (𝓡 4) b.sphereMap v = ⟨r • (v.proj : E4), r • sphereVec v⟩ := fun v => by
    have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
    rw [hsph, tangentMap_comp_at (g := fun x : E4 => r • x) v
        ((contDiff_const_smul r).contMDiff.mdifferentiableAt (n := ∞) (by simp))
        ((contMDiff_coe_sphere (m := ∞) v.proj).mdifferentiableAt (by simp)),
      tangentMap_smul_apply]
    rfl
  have hX : D.surface.Crosses b T := by
    refine ⟨Subset.antisymm ?_ ?_, fun v hv => ⟨(v.proj : E4), ?_, ?_⟩, ?_⟩
    · rintro x ⟨hx, q, rfl⟩
      have hn : r ≤ ‖b.sphereMap q‖ := le_of_eq (by
        rw [hsph]; simp [norm_smul, abs_of_pos hr])
      obtain ⟨p, hp, t, ht, e⟩ := hcone.subset ⟨hx, hn⟩
      refine ⟨q, ?_, rfl⟩
      have e' : r • (q : E4) = t • (p : E4) := (congrFun hsph q).symm.trans e
      have htr : t = r := by
        have := congrArg norm e'
        simpa [norm_smul, abs_of_pos hr, abs_of_pos (hr.trans_le ht.1)] using this.symm
      rw [htr] at e'
      rwa [Subtype.ext (smul_right_injective E4 hr.ne' e')]
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨(hcone.symm.subset ⟨p, hp, r, ⟨le_rfl, hr1.le⟩, ?_⟩).1, p, rfl⟩
      exact congrFun hsph p
    · rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]; norm_num
    · refine (hfr.symm.subset ⟨v, hv, r, ⟨le_rfl, hr1.le⟩, r, 0, 0, r, ?_, Prod.ext ?_ ?_⟩).1
      · nlinarith
      · refine Bundle.TotalSpace.ext (congrFun hbf _) (heq_of_eq ?_)
        show mfderiv (𝓡 4) (𝓡 4) b.toFun (v.proj : E4) (v.proj : E4) = _
        have hd : HasFDerivAt (fun x : E4 => r • x) (r • ContinuousLinearMap.id ℝ E4)
            (v.proj : E4) := (hasFDerivAt_id (v.proj : E4)).const_smul r
        rw [hbf, mfderiv_eq_fderiv, hd.fderiv]
        simp
        rfl
      · exact (htan v).trans (by simp)
    · rintro _ ⟨v, hv, rfl⟩
      rw [htan]
      exact hnorm v hv
  obtain ⟨D', hDb, hDS⟩ := D.exists_relabel (Equiv.sumEmpty ι Empty)
    (L' := Sum.elim L fun e : Empty => e.elim) fun
    | .inl _ => rfl
    | .inr e => e.elim
  let _ := sumOrder ι Empty
  let _ := optionOrder Empty
  obtain ⟨D₁, D₂, hins, hnone, -, hc₂, hf₂, hn₂, hc₁, hf₁, hn₁⟩ :=
    D'.exists_insertion_of_crosses b T
      (fun x hx => mem_ball_zero_iff.2 (((himg x).1 hx).trans_lt hr1))
      (fun i x hx => not_not.1 fun hn => by
        have h := hball i ((hDb (.inl i)) ▸ hx)
        rw [mem_ball_zero_iff] at h
        exact absurd ((hopen x).1 hn) (not_le.2 h))
      (fun e => e.elim) (hDS.symm ▸ hX)
  rw [hDS] at hc₁ hf₁ hn₁ hc₂ hf₂ hn₂
  obtain ⟨F, hFb, hFS⟩ := D₂.exists_relabel (Equiv.ofUnique Unit (Option Empty))
    (L' := fun _ : Unit => T) fun _ => rfl
  refine ⟨D₁, F, fun p => ?_, ?_, ?_, ?_, fun i p hp => ?_, ?_, ?_, ?_, fun d v => ?_⟩
  · rw [hFb]
    exact (congrArg (fun c : Ball _ => c.toFun p) hnone).trans (congrFun hbf p)
  · rw [hFS, hc₂, ← hcone]
    exact Set.ext fun x => and_congr_right fun _ => hopen x
  · rw [hFS, hf₂, ← hfr]
    exact Set.ext fun x => and_congr_right fun _ => hopen _
  · rw [hFS, hn₂]
    exact Set.ext fun x => and_congr_right fun _ => hopen _
  · have h := hins.1 i p hp
    rw [hDb, hnone, hbf] at h
    exact h
  · rw [← hbf, hc₁]
    exact Set.ext fun x => and_congr_right fun _ => himg x
  · rw [← hbf, hf₁]
    exact Set.ext fun x => and_congr_right fun _ => himg _
  · rw [← hbf, hn₁]
    exact Set.ext fun x => and_congr_right fun _ => himg _
  · have he : ∀ i j, (sumOrder ι Empty).lt i j →
        Equiv.sumEmpty ι Empty i < Equiv.sumEmpty ι Empty j := by
      rintro (i | i) (j | j) h
      · exact Sum.lex_inl_inl.1 h
      · exact j.elim
      · exact i.elim
      · exact i.elim
    have h1 := A.of_evaluate_eq_relabel D D' (Equiv.sumEmpty ι Empty) (fun _ _ h => he _ _ h)
      hDb hDS
      (fun | .inl _ => rfl | .inr e => e.elim) d v (Sum.elim d fun e : Empty => e.elim)
      (fun | .inl _ => rfl | .inr e => e.elim) (fun
        | .inl i => v i
        | .inr e => e.elim) (fun | .inl _ => HEq.rfl | .inr e => e.elim)
    have h2 := A.evaluate_comp' D₁ D₂ D' hins d (fun e : Empty => e.elim) v fun e => e.elim
    have h3 := A.of_evaluate_eq_relabel D₂ F (Equiv.ofUnique Unit (Option Empty))
      (fun _ _ h => absurd h (by simp)) hFb hFS (fun _ => rfl)
      (fun i : Option Empty => i.elim (D₁.surface.degree N d) fun e => e.elim) (fun
        | none => A.evaluate D₁ d v
        | some e => e.elim) (fun _ => D₁.surface.degree N d) (fun _ => rfl)
      (fun _ => A.evaluate D₁ d v) fun _ => HEq.rfl
    refine h1.symm.trans (Eq.trans ?_ ((h2.trans ?_).trans h3.symm))
    · congr 2
      funext i
      match i with
      | .inl _ => rfl
      | .inr e => exact e.elim
    · congr 2
      funext i
      match i with
      | none => rfl
      | some e => exact e.elim

end Lasagna

end
