import Canon.Lemmas.Links2.Graph.Thickening
import Canon.Lemmas.Links2.GraphHomology.Examples
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The surface of a loop is an annulus

## Main result

* `Published2.FatGraph.exists_homeomorph_sphereLoop`: the surface of a loop on the sphere.
-/

noncomputable section

namespace Published2.FatGraph

open Set unitInterval NNReal Graph Realization Thickening GraphHomology

/-- Every point of the surface of a loop lies on one of its two strips. -/
theorem exists_strip_sphereLoop (x : Thickening sphereLoop) : ∃ b t y, strip sphereLoop b t y = x := by
  rcases exists_eq x with ⟨p, rfl⟩ | h | ⟨v, -⟩
  · rcases Realization.exists_eq p with ⟨v, rfl⟩ | ⟨b, t, rfl⟩
    · exact ⟨true, 0, 0, (strip_zero true 0).trans (congrArg _ (edgePoint_zero true))⟩
    · exact ⟨b, t, 0, strip_zero b t⟩
  · exact h
  · exact (v.2 true rfl).elim

/-- **The annulus.**  The surface of a loop on the sphere is an open annulus with the loop as core. -/
theorem exists_homeomorph_sphereLoop : ∃ h : Thickening sphereLoop ≃ₜ AddCircle (1 : ℝ) × ℝ,
    ∀ t, h (spine sphereLoop (edgePoint _ true t)) = (((t : ℝ) : AddCircle (1 : ℝ)), 0) := by
  have h01 : ((1 : ℝ) : AddCircle (1 : ℝ)) = 0 := AddCircle.coe_period 1
  have hP : sphereLoop.facePerm = 1 := by decide
  have hc : Continuous fun t : I => ((t : ℝ) : AddCircle (1 : ℝ)) :=
    (AddCircle.continuous_mk' 1).comp continuous_subtype_val
  let e (b : Bool) (p : I × ℝ) : AddCircle (1 : ℝ) × ℝ :=
    bif b then (((p.1 : ℝ) : AddCircle (1 : ℝ)), p.2) else (((σ p.1 : ℝ) : AddCircle (1 : ℝ)), -p.2)
  have he (b : Bool) : Continuous (e b) := by
    cases b
    · exact (hc.comp (continuous_symm.comp continuous_fst)).prodMk continuous_snd.neg
    · exact (hc.comp continuous_fst).prodMk continuous_snd
  let f : C(Thickening sphereLoop, AddCircle (1 : ℝ) × ℝ) := Thickening.lift
    (Realization.lift (fun _ => 0) (fun b t => e b (t, 0)) (fun b => by cases b <;> simp [e, h01])
      (fun b t => by cases b <;> simp [e, sphereLoop]) fun b => (he b).comp (by fun_prop))
    (fun b => ⟨fun p => e b (p.1, p.2), (he b).comp (by fun_prop)⟩)
    (fun v => (v.2 true rfl).elim) (fun _ _ => rfl) (fun b y => by
      rw [hP]
      cases b <;> simp [e, h01]) fun v => (v.2 true rfl).elim
  let k (p : I × ℝ) : Thickening sphereLoop :=
    if 0 ≤ p.2 then strip sphereLoop true p.1 p.2.toNNReal else
      strip sphereLoop false (σ p.1) (-p.2).toNNReal
  have h0 (t : I) : strip sphereLoop true t 0 = strip sphereLoop false (σ t) 0 := by
    rw [strip_zero, strip_zero, ← edgePoint_reverse (Γ := sphereLoop.toLinkGraph) true]
    simp [sphereLoop]
  have hk : Continuous k := by
    refine Continuous.if_le ((continuous_strip true).comp (continuous_fst.prodMk
        (continuous_real_toNNReal.comp continuous_snd))) ((continuous_strip false).comp
      ((continuous_symm.comp continuous_fst).prodMk (continuous_real_toNNReal.comp continuous_snd.neg)))
      continuous_const continuous_snd fun p hp => ?_
    rw [← hp, neg_zero, Real.toNNReal_zero, h0]
  have hfk : f ∘ k = Prod.map (fun t : I => ((t : ℝ) : AddCircle (1 : ℝ))) id := by
    ext1 p
    by_cases hp : 0 ≤ p.2
    · simp [f, k, hp, e, Prod.map]
    · simp [f, k, hp, e, (not_le.1 hp).le, Prod.map]
  have hq : Topology.IsQuotientMap (f ∘ k) := by
    rw [hfk]
    refine (hc.isProperMap.prodMap isProperMap_id).isClosedMap.isQuotientMap (by fun_prop)
      (Function.Surjective.prodMap (fun x => ?_) Function.surjective_id)
    have h := (AddCircle.equivIco (1 : ℝ) 0 x).2
    exact ⟨⟨AddCircle.equivIco (1 : ℝ) 0 x, h.1, by linarith [h.2]⟩,
      (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply x⟩
  have hks (x : Thickening sphereLoop) : ∃ p : I × ℝ, (p.1 : ℝ) < 1 ∧ k p = x := by
    have h (b : Bool) (y : ℝ≥0) : strip sphereLoop b 1 y = strip sphereLoop b 0 y :=
      (strip_one b y).trans (by rw [hP]; rfl)
    have h (p : I × ℝ) : ∃ q : I × ℝ, (q.1 : ℝ) < 1 ∧ k q = k p := by
      obtain ⟨t, y⟩ := p
      rcases t.2.2.lt_or_eq with ht | ht
      · exact ⟨(t, y), ht, rfl⟩
      · exact ⟨(0, y), zero_lt_one, by simp [k, h, show t = 1 from Subtype.ext ht]⟩
    obtain ⟨b | b, t, y, rfl⟩ := exists_strip_sphereLoop x
    · convert h (σ t, -y)
      rcases eq_or_ne y 0 with rfl | hy
      · simp [k, h0]
      · simp [k, (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hy)).not_ge]
    · convert h (t, y)
      simp [k]
  have hf : Function.Injective f := by
    intro x y hxy
    obtain ⟨p, hp, rfl⟩ := hks x
    obtain ⟨q, hq, rfl⟩ := hks y
    have h := (congrFun hfk p).symm.trans (hxy.trans (congrFun hfk q))
    refine congrArg k (Prod.ext (Subtype.ext ?_) (Prod.ext_iff.1 h).2)
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) ⟨p.1.2.1, by simpa using hp⟩
        ⟨q.1.2.1, by simpa using hq⟩).1 (Prod.ext_iff.1 h).1
  exact ⟨(isHomeomorph_iff_isQuotientMap_injective.2 ⟨hq.of_comp hk f.continuous, hf⟩).homeomorph,
    fun t => rfl⟩

end Published2.FatGraph

end
