/-
The arc between the poles of the four-sphere, closed up to a circle.
-/
import Canon.Lemmas.Manifold.RadialCollar
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.FurtherTheorems.StableTheory.Undo.Join
import Mathlib.Topology.Homotopy.Path

/-!
# The arc between the poles

The arc of the four-sphere from one pole to the other one through a point of the equator runs once
through a circle if its ends are joined.

## Main results

* `FurtherTheorems.StableTheory.nullhomotopic_of_loop`: maps of a circle and their loops.
* `FurtherTheorems.StableTheory.exists_arc`: the arc.
-/

open Set Function Metric Filter Topology
open scoped unitInterval Manifold ContDiff

noncomputable section

namespace FurtherTheorems.StableTheory

/-- A map of a circle is null-homotopic if its loop is, for any parametrisation of the circle by an
interval whose ends are joined. -/
theorem nullhomotopic_of_loop {C K : Type*} [TopologicalSpace C] [T2Space C] [TopologicalSpace K]
    {Ω : C(C, K)} {l : C(I, C)} (hl : Surjective l)
    (hl' : ∀ s t, l s = l t → s = t ∨ (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) {k : K} {p : Path k k}
    (hp : ∀ t, Ω (l t) = p t) (hn : p.Homotopic (Path.refl k)) : Ω.Nullhomotopic := by
  obtain ⟨H⟩ := hn
  let q : C(I × I, I × C) := (ContinuousMap.id I).prodMap l
  have hq : IsQuotientMap q :=
    q.continuous.isClosedMap.isQuotientMap q.continuous (surjective_id.prodMap hl)
  have hH : FactorsThrough (H : C(I × I, K)) q := by
    rintro ⟨r, s⟩ ⟨r', t⟩ h
    obtain ⟨h2, h1⟩ := Prod.ext_iff.1 h
    obtain rfl : r = r' := h2
    have h0 : ∀ u : I, u = 0 ∨ u = 1 → H (r, u) = k := by
      rintro u (rfl | rfl)
      exacts [H.source r, H.target r]
    rcases hl' s t h1 with rfl | ⟨hs, ht⟩
    · rfl
    · exact (h0 s hs).trans (h0 t ht).symm
  let G : C(I × C, K) := hq.lift (H : C(I × I, K)) hH
  have hG : ∀ r t, G (r, l t) = H (r, t) := fun r t => DFunLike.congr_fun (hq.lift_comp _ hH) (r, t)
  refine ⟨k, ⟨⟨G, fun x => ?_, fun x => ?_⟩⟩⟩
  · obtain ⟨t, rfl⟩ := hl x
    exact (hG 0 t).trans ((H.apply_zero t).trans (hp t).symm)
  · obtain ⟨t, rfl⟩ := hl x
    exact (hG 1 t).trans (H.apply_one t)

/-- Euclidean space. -/
private abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- The unit sphere. -/
private abbrev S (k : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

/-- The dimension of Euclidean space. -/
private instance (k : ℕ) : Fact (Module.finrank ℝ (E (k + 1)) = k + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- **The arc between the poles**, through a point `v` of the equator, and the circle. -/
theorem exists_arc (L : (E 1 × E 4) ≃L[ℝ] E 5) (v : S 3) (a : S 0) (b : S 1) :
    ∃ (w : C(I, S 4)) (l : C(I, S 1)), w 0 = joinRay L (-a, 0) ∧ w 1 = joinRay L (a, 0) ∧
      (∀ t, w t ≠ joinRay L (0, -v)) ∧ l 0 = -b ∧ l 1 = -b ∧ Surjective l ∧
      (∀ s t, l s = l t → s = t ∨ (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) ∧
      ∀ t, t = 0 ∨ t = 1 ∨ ∃ s, l t = Manifold.sphereBall' b s ∧ w t = joinRay L (s, v) := by
  let α : I → ℝ := fun t => 2 * t - 1
  let β : I → ℝ := fun t => t * (1 - t)
  have hβ : ∀ t : I, t = 0 ∨ t = 1 ∨ 0 < β t := fun t => by
    rcases t.2.1.eq_or_lt with h | h
    · exact Or.inl (Subtype.ext h.symm)
    · rcases t.2.2.eq_or_lt with h' | h'
      · exact Or.inr (Or.inl (Subtype.ext h'))
      · exact Or.inr (Or.inr (mul_pos h (sub_pos.2 h')))
  let u : I → E 2 := fun t =>
    (2 * α t * β t) • ((Manifold.stereoIso b).symm (a : E 1) : E 2) +
      (β t ^ 2 - α t ^ 2) • (b : E 2)
  have hball : ∀ t, 0 < β t → ∃ r : ℝ, 0 < r ∧
      (Manifold.sphereBall' b ((α t / β t) • (a : E 1)) : E 2) = r • u t := fun t ht => by
    refine ⟨((α t / β t) ^ 2 + 1)⁻¹ * (β t ^ 2)⁻¹, by positivity, ?_⟩
    have hn : ‖(α t / β t) • (a : E 1)‖ ^ 2 = (α t / β t) ^ 2 := by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, sq_abs]
    rw [Manifold.sphereBall'_coe, hn, map_smul, Submodule.coe_smul, smul_smul]
    exact Manifold.smul_comb_eq _ _ (by field_simp) (by field_simp)
  have hu : ∀ t, u t ≠ 0 := fun t ht => by
    rcases hβ t with rfl | rfl | h
    · simp [u, α, β, ne_zero_of_mem_unit_sphere b] at ht
    · norm_num [u, α, β, ne_zero_of_mem_unit_sphere b] at ht
    · obtain ⟨r, -, h1⟩ := hball t h
      rw [ht, smul_zero] at h1
      exact ne_zero_of_mem_unit_sphere _ h1
  have huc : Continuous u := by fun_prop
  let l : C(I, S 1) := ⟨fun t => Schoenflies.sphereRetraction 1 (u t), continuous_iff_continuousAt.2
    fun t => (Manifold.contMDiffAt_sphereRetraction (hu t)).continuousAt.comp huc.continuousAt⟩
  have hlb : ∀ t, 0 < β t → l t = Manifold.sphereBall' b ((α t / β t) • (a : E 1)) := fun t ht => by
    obtain ⟨r, hr, h1⟩ := hball t ht
    rw [← Schoenflies.sphereRetraction_coe (Manifold.sphereBall' b _), h1,
      Schoenflies.sphereRetraction_smul hr]
    rfl
  have hl0 : l 0 = -b := by
    rw [← Schoenflies.sphereRetraction_coe (-b)]
    show Schoenflies.sphereRetraction 1 (u 0) = _
    simp [u, α, β]
  have hl1 : l 1 = -b := by
    rw [← Schoenflies.sphereRetraction_coe (-b)]
    show Schoenflies.sphereRetraction 1 (u 1) = _
    norm_num [u, α, β]
  have hne : ∀ t, ((α t • (a : E 1), β t • (v : E 4)) : E 1 × E 4) ≠ 0 := fun t h => by
    have h1 : β t = 0 := (smul_eq_zero.1 (congrArg Prod.snd h)).resolve_right
      (ne_zero_of_mem_unit_sphere v)
    have h2 : α t = 0 := (smul_eq_zero.1 (congrArg Prod.fst h)).resolve_right
      (ne_zero_of_mem_unit_sphere a)
    rcases hβ t with rfl | rfl | h3
    · simp [α] at h2
    · norm_num [α] at h2
    · exact h3.ne' h1
  let w : C(I, S 4) := ⟨fun t => joinRay L (α t • (a : E 1), β t • (v : E 4)),
    continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (g := joinRay L)
      (contMDiffAt_joinRay (hne t)).continuousAt (by fun_prop)⟩
  have hwb : ∀ t, 0 < β t → w t = joinRay L ((α t / β t) • (a : E 1), v) := fun t ht => by
    rw [← joinRay_smul ht, smul_smul, mul_div_cancel₀ _ ht.ne']
    rfl
  have hw0 : w 0 = joinRay L (-a, 0) := by
    show joinRay L _ = _
    simp [α, β]
  have hw1 : w 1 = joinRay L (a, 0) := by
    show joinRay L _ = _
    norm_num [α, β]
  have hrange : ∀ s : E 1, Manifold.sphereBall' b s ≠ -b := fun s h => by
    have h1 : Manifold.sphereBall' b s ∈ range (Manifold.sphereBall' (n := 1) b) := mem_range_self s
    rw [Manifold.range_sphereBall'] at h1
    exact h1 h
  refine ⟨w, l, hw0, hw1, fun t => ?_, hl0, hl1, fun θ => ?_, fun s t h => ?_, fun t => ?_⟩
  · rcases hβ t with rfl | rfl | h
    · rw [hw0]
      exact (joinRay_ne (neg_ne_zero.2 (ne_zero_of_mem_unit_sphere a)) (-v)).symm
    · rw [hw1]
      exact (joinRay_ne (ne_zero_of_mem_unit_sphere a) (-v)).symm
    · rw [hwb t h]
      exact fun h1 => ne_neg_of_mem_unit_sphere ℝ v (joinRay_eq_iff (w := -v).1 h1).2
  · by_cases hθ : θ = -b
    · exact ⟨0, hl0.trans hθ.symm⟩
    · have h1 : θ ∈ range (Manifold.sphereBall' (n := 1) b) := by rwa [Manifold.range_sphereBall']
      obtain ⟨x, rfl⟩ := h1
      obtain ⟨ξ, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (a : E 1) (ne_zero_of_mem_unit_sphere a)).1
        finrank_euclideanSpace_fin x
      obtain ⟨t, ht⟩ : (0 : ℝ) ∈ range fun t => ξ * β t - α t :=
        mem_range_of_exists_le_of_exists_ge (by fun_prop) ⟨1, by norm_num [α, β]⟩
          ⟨0, by norm_num [α, β]⟩
      have ht0 : 0 < β t := by
        rcases hβ t with rfl | rfl | h
        · norm_num [α, β] at ht
        · norm_num [α, β] at ht
        · exact h
      exact ⟨t, by rw [hlb t ht0, ← sub_eq_zero.1 ht, mul_div_cancel_right₀ _ ht0.ne']⟩
  · have hend : ∀ {s t}, l s = l t → s = 0 ∨ s = 1 → t = 0 ∨ t = 1 := fun {s t} h hs => by
      have h1 : l s = -b := by rcases hs with rfl | rfl <;> assumption
      rcases hβ t with ht | ht | ht
      · exact Or.inl ht
      · exact Or.inr ht
      · exact absurd ((hlb t ht).symm.trans (h.symm.trans h1)) (hrange _)
    rcases hβ s with hs | hs | hs
    · exact Or.inr ⟨Or.inl hs, hend h (Or.inl hs)⟩
    · exact Or.inr ⟨Or.inr hs, hend h (Or.inr hs)⟩
    · rcases hβ t with ht | ht | ht
      · exact Or.inr ⟨hend h.symm (Or.inl ht), Or.inl ht⟩
      · exact Or.inr ⟨hend h.symm (Or.inr ht), Or.inr ht⟩
      · rw [hlb s hs, hlb t ht] at h
        have h1 := smul_left_injective ℝ (ne_zero_of_mem_unit_sphere a)
          (Manifold.injective_sphereBall' b h)
        rw [div_eq_div_iff hs.ne' ht.ne'] at h1
        have h2 : ((s : ℝ) - t) * ((1 - s) * (1 - t) + s * t) = 0 := by
          simp only [α, β] at h1
          linear_combination h1
        have h3 : ∀ {r : I}, 0 < β r → 0 < (r : ℝ) := fun {r} hr =>
          pos_of_mul_pos_left hr (sub_nonneg.2 r.2.2)
        have h4 := mul_nonneg (sub_nonneg.2 s.2.2) (sub_nonneg.2 t.2.2)
        refine Or.inl (Subtype.ext (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right ?_)))
        exact (add_pos_of_nonneg_of_pos h4 (mul_pos (h3 hs) (h3 ht))).ne'
  · exact (hβ t).imp_right (Or.imp_right fun h => ⟨_, hlb t h, hwb t h⟩)

end FurtherTheorems.StableTheory

end
