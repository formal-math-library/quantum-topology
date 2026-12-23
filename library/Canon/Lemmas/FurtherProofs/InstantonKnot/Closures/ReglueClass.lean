/-
Maps to the circle on spaces which are glued again after isotopic maps.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Moves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Regluing
import Mathlib.Topology.Order.ProjIcc

/-!
# Classes of maps to the circle and regluing

A space cut along the middle of a collar is glued again after isotopic homeomorphisms of the
surface.  A map to the circle on one of the results is compared with a map on the other one.  They
have the same class if the isotopy changes the logarithm at the middle as the gluing does.

## Main result

* `FurtherProofs.InstantonKnot.IsReglued.sameClassOn`
-/

open Set Topology

namespace FurtherProofs.InstantonKnot

/-- **Isotopic regluing keeps the class of a map to the circle**, if the logarithms fit. -/
theorem IsReglued.sameClassOn {S Y Z : Type*} [TopologicalSpace S] [TopologicalSpace Y]
    [TopologicalSpace Z] {u : S × ℝ → Y} {v v' : S × ℝ → Z} {φ f : S ≃ₜ S} {Ψ Ψ' : Y ≃ Z}
    (h : IsReglued u v φ Ψ) (h' : IsReglued u v' f Ψ') (hc : IsClosed (u '' (univ ×ˢ Icc 0 1)))
    {G : Z ≃ₜ Z} {H : C(unitInterval × S, S)}
    (hv : ∀ p t, v' (H (projIcc 0 1 zero_le_one t, p), t) = G (v (φ p, t)))
    (hΨ : ∀ y ∉ u '' (univ ×ˢ Ioo 0 1), Ψ' y = G (Ψ y)) {θ : Y → ℂ} {θ' : Z → ℂ} {e : S → ℂ}
    (hθ : ∀ p t, θ (u (p, t)) = e p) (hef : ∀ p, e (f p) = e p) {W : C(unitInterval × S, ℝ)}
    (hW : ∀ t p, e (H (t, p)) = e p * Complex.exp (W (t, p) * .I)) (hW1 : ∀ p, W (1, p) = 0)
    {l : Y → ℝ} (hl : ∀ y ∉ range fun p => u (p, 0), ContinuousAt l y)
    (hl0 : ContinuousOn (l ∘ u) {a | a.2 ≤ 0}) {l' : S × ℝ → ℝ}
    (hl' : ContinuousOn l' {a | 0 ≤ a.2}) (hll' : ∀ p, ∀ t > 0, l (u (p, t)) = l' (p, t))
    (hW0 : ∀ p, W (0, p) = l' (p, 0) - l (u (φ p, 0)))
    (hΨl : ∀ y, θ' (Ψ y) = θ y * Complex.exp (l y * .I)) :
    SameClassOn univ (θ' ∘ G.symm) (θ ∘ Ψ'.symm) := by
  classical
  have hu := h.isOpenEmbedding_source
  let c : ℝ → unitInterval := projIcc 0 1 zero_le_one
  -- the logarithm of the isotopy
  let w : Y → ℝ := Function.extend u (fun a => if a.2 ≤ 0 then 0 else W (c a.2, a.1)) 0
  have hw (a : S × ℝ) : w (u a) = if a.2 ≤ 0 then 0 else W (c a.2, a.1) :=
    hu.injective.extend_apply _ _ a
  have hw' {y : Y} (hy : y ∉ u '' (univ ×ˢ Ioo 0 1)) : w y = 0 := by
    by_cases hy' : ∃ a, u a = y
    · obtain ⟨⟨p, t⟩, rfl⟩ := hy'
      rw [hw]
      split_ifs with ht
      · rfl
      · have ht' : 1 ≤ t := le_of_not_gt fun h' => hy ⟨(p, t), ⟨trivial, not_le.1 ht, h'⟩, rfl⟩
        rw [show c t = 1 from projIcc_of_right_le _ ht', hW1]
    · exact Function.extend_apply' _ _ _ hy'
  have hM : Continuous fun z => w (Ψ.symm z) - l (Ψ.symm z) := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ range v
    · obtain ⟨a, rfl⟩ := hz
      have h1 : (fun z => w (Ψ.symm z) - l (Ψ.symm z)) ∘ v = fun a =>
          if a.2 ≤ 0 then -l (u a) else W (c a.2, φ.symm a.1) - l' (φ.symm a.1, a.2) := by
        funext ⟨p, t⟩
        simp only [Function.comp_apply]
        split_ifs with ht
        · rw [← h.apply_of_nonpos p t ht, Ψ.symm_apply_apply, hw, if_pos ht, zero_sub]
        · have h2 := h.apply_of_pos (φ.symm p) t (not_le.1 ht)
          rw [φ.apply_symm_apply] at h2
          rw [← h2, Ψ.symm_apply_apply, hw, if_neg ht, hll' _ t (not_le.1 ht)]
      rw [← h.isOpenEmbedding_target.continuousAt_iff, h1]
      refine (continuous_if_le continuous_snd continuous_const hl0.neg ?_ ?_).continuousAt
      · exact (W.continuous.comp ((continuous_projIcc.comp continuous_snd).prodMk
          (φ.symm.continuous.comp continuous_fst))).continuousOn.sub (hl'.comp
            ((φ.symm.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
              fun a ha => ha)
      · rintro ⟨p, t⟩ (rfl : t = 0)
        have h2 := hW0 (φ.symm p)
        rw [φ.apply_symm_apply] at h2
        rw [show c 0 = 0 from projIcc_of_le_left _ le_rfl, h2]
        simp
    · have hz' : Ψ.symm z ∉ range u := by
        rintro ⟨⟨p, t⟩, hp⟩
        obtain ht | ht := le_or_gt t 0
        · exact hz ⟨(p, t), by rw [← h.apply_of_nonpos p t ht, hp, Ψ.apply_symm_apply]⟩
        · exact hz ⟨(φ p, t), by rw [← h.apply_of_pos p t ht, hp, Ψ.apply_symm_apply]⟩
      have h1 : ContinuousAt Ψ.symm z := h.continuousAt_symm z fun ⟨p, hp⟩ => hz ⟨_, hp⟩
      refine ((hl _ fun ⟨p, hp⟩ => hz' ⟨_, hp⟩).neg.comp h1).congr ?_
      filter_upwards [h1 (hc.isOpen_compl.mem_nhds fun h' => hz' (image_subset_range _ _ h'))]
        with x hx
      rw [hw' fun h' => hx (image_mono (prod_mono_right Ioo_subset_Icc_self) h'), zero_sub]
      rfl
  refine ⟨_, (hM.comp G.symm.continuous).continuousOn, fun z _ => ?_⟩
  obtain ⟨z, rfl⟩ := G.surjective z
  obtain ⟨y, rfl⟩ := Ψ.surjective z
  simp only [Function.comp_apply, G.symm_apply_apply, Ψ.symm_apply_apply]
  rw [hΨl, mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_sub_cancel]
  by_cases h1 : y ∈ u '' (univ ×ˢ Ioo 0 1)
  · obtain ⟨⟨p, t⟩, ⟨-, ht, -⟩, rfl⟩ := h1
    have h2 := h'.apply_of_pos (f.symm (H (c t, p))) t ht
    rw [f.apply_symm_apply, hv, ← h.apply_of_pos p t ht] at h2
    rw [← h2, Ψ'.symm_apply_apply, hθ, hθ, ← hef, f.apply_symm_apply, hW, hw, if_neg ht.not_ge]
  · rw [← hΨ y h1, Ψ'.symm_apply_apply, hw' h1, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      mul_one]

end FurtherProofs.InstantonKnot
