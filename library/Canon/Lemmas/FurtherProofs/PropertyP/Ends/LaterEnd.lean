/-
Parts of torus ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.End

/-!
# Later parts of torus ends

The part of a torus end after a given time is a torus end.  If far out every end of a framed
four-manifold lies in the subset `V` or in its complement, the later parts of those which lie in `V`
are the ends of `V`.

## Main definitions

* `FurtherProofs.PropertyP.TorusEnd.after`: the part of an end after a time.

## Main results

* `FurtherProofs.PropertyP.IsTorusTime.exists_ends`: the ends of a subset.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]

/-- The part of a torus end after the time `c`. -/
def TorusEnd.after (Φ : TorusEnd e G) {c : ℝ} (hc : 0 ≤ c) : TorusEnd e G where
  toFun p := Φ.toFun (p.1 + c, p.2)
  length := Φ.length
  turn := Φ.turn
  shift := Φ.shift
  length_pos := Φ.length_pos
  contDiff_turn := Φ.contDiff_turn
  turn_mem := Φ.turn_mem
  contMDiffOn_toFun := Φ.contMDiffOn_toFun.comp
    ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contMDiff.contMDiffOn
      fun _ hp => add_pos_of_pos_of_nonneg hp hc
  mfderiv_toFun t x i ht := by
    have ht' : 0 < t + c := add_pos_of_pos_of_nonneg ht hc
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ.toFun (t + c, x) :=
      (Φ.contMDiffOn_toFun.contMDiffAt ((isOpen_lt continuous_const continuous_fst).mem_nhds
        ht')).mdifferentiableAt (by simp)
    have h2 : HasFDerivAt (fun p : ℝ × (Fin 3 → ℝ) => (p.1 + c, p.2))
        (ContinuousLinearMap.id ℝ (ℝ × (Fin 3 → ℝ))) (t, x) :=
      ((hasFDerivAt_id (t, x)).add_const (c, (0 : Fin 3 → ℝ))).congr_of_eventuallyEq
        (.of_forall fun p => Prod.ext rfl (add_zero p.2).symm)
    have h3 := (h1.hasMFDerivAt.comp (t, x) h2.hasMFDerivAt).mfderiv
    refine (congrArg (fun A : ℝ × (Fin 3 → ℝ) →L[ℝ] E => A (endBasis i)) h3).trans ?_
    exact Φ.mfderiv_toFun (t + c) x i ht'
  toFun_eq_iff t t' x y ht ht' := by
    rw [Φ.toFun_eq_iff _ _ x y (add_pos_of_pos_of_nonneg ht hc) (add_pos_of_pos_of_nonneg ht' hc),
      add_left_inj]
  smul_toFun g t x ht := Φ.smul_toFun g _ x (add_pos_of_pos_of_nonneg ht hc)

/-- **The ends of a subset** in which or outside which every end lies far out. -/
theorem IsTorusTime.exists_ends {κ : Type*} [Finite κ] {τ : M → ℝ} {Φ : κ → TorusEnd e G}
    (h : IsTorusTime τ Φ) {V : Set M} {c : ℝ} (hc : 0 ≤ c)
    (hV : IsOpen {x | x ∈ V ∧ c < τ x}) (hV' : IsOpen {x | x ∉ V ∧ c < τ x}) :
    ∃ (m : ℕ) (Ψ : Fin m → TorusEnd e G),
      (∀ k t x, 0 < t → (Ψ k).toFun (t, x) ∈ V ∧ τ ((Ψ k).toFun (t, x)) = t + c) ∧
      (∀ x ∈ V, c < τ x → ∃ k y, (Ψ k).toFun (τ x - c, y) = x) ∧
      ∀ k l t x y, 0 < t → (Ψ k).toFun (t, x) = (Ψ l).toFun (t, y) → k = l := by
  classical
  have h0 : ∀ k, ∀ p : ℝ × (Fin 3 → ℝ), c < p.1 → τ ((Φ k).toFun p) = p.1 := fun k p hp =>
    h.height k p.1 p.2 (hc.trans_lt hp)
  have h1 : ∀ k, ∀ p p' : ℝ × (Fin 3 → ℝ), c < p.1 → c < p'.1 → (Φ k).toFun p ∈ V →
      (Φ k).toFun p' ∈ V := fun k p p' hp hp' hpV => by
    have h2 : IsPreconnected ((Φ k).toFun '' {p | c < p.1}) := by
      refine ((convex_halfSpace_gt (𝕜 := ℝ) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
        c).isPreconnected).image _ ((Φ k).contMDiffOn_toFun.continuousOn.mono fun p hp => ?_)
      exact hc.trans_lt hp
    have h3 := h2.subset_left_of_subset_union hV hV'
      (disjoint_left.2 fun x hx hx' => hx'.1 hx.1) (fun x => ?_)
      ⟨_, mem_image_of_mem (Φ k).toFun hp, hpV, by rwa [h0 k p hp]⟩
    · exact (h3 (mem_image_of_mem (Φ k).toFun hp')).1
    · rintro ⟨p, hp, rfl⟩
      have h4 : c < τ ((Φ k).toFun p) := by rwa [h0 k p hp]
      by_cases h5 : (Φ k).toFun p ∈ V
      exacts [Or.inl ⟨h5, h4⟩, Or.inr ⟨h5, h4⟩]
  have := Fintype.ofFinite κ
  let S : Type _ := {k // (Φ k).toFun (c + 1, 0) ∈ V}
  have hS : ∀ k : κ, ∀ p : ℝ × (Fin 3 → ℝ), c < p.1 →
      ((Φ k).toFun p ∈ V ↔ (Φ k).toFun (c + 1, 0) ∈ V) := fun k p hp =>
    ⟨h1 k _ _ hp (lt_add_one c), h1 k _ _ (lt_add_one c) hp⟩
  let b : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  refine ⟨_, fun k => (Φ (b k)).after hc, fun k t x ht => ?_, fun x hx hx' => ?_,
    fun k l t x y ht hk => ?_⟩
  · have ht' : c < t + c := by linarith
    exact ⟨(hS _ _ ht').2 (b k).2, h0 _ _ ht'⟩
  · obtain ⟨k, y, hy⟩ := h.exists_eq x (hc.trans_lt hx')
    refine ⟨b.symm ⟨k, (hS k (τ x, y) hx').1 (by rwa [hy])⟩, y, ?_⟩
    show (Φ (b (b.symm _))).toFun (τ x - c + c, y) = x
    rw [b.apply_symm_apply, sub_add_cancel, hy]
  · exact b.injective (Subtype.ext (h.disjoint _ _ _ x y (add_pos_of_pos_of_nonneg ht hc) hk))

end FurtherProofs.PropertyP
