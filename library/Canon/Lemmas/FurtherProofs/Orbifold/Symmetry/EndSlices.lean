/-
The slices of automorphisms of bundles over orbifolds with ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.HiddenGroup

/-!
# The slices of automorphisms at the ends

On an end the slices of an automorphism differ by gauge transformations.  So up to gauge
transformations an automorphism has one slice at each end.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasSlice W U k u`: on the end `k` the slices of
  the automorphism `U` are `u`, up to gauge transformations.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_hasSlice`: **slices of automorphisms**.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.mem_symmetries_iff`: automorphisms whose slices
  are in given groups.
-/

open scoped Manifold Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- On the end `k` the slices of `U` are `u`, up to gauge transformations. -/
def HasSlice (W : F.Ends N ε) (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (k : κ)
    (u : (N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop :=
  ∀ t, 1 / 4 < ε k * t →
    (fun y => U ((W.endAt k).map (t, y))) / u ∈ (N k).bundle.innerAutomorphisms

variable {W : F.Ends N ε} {U V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {k : κ}
  {u v : (N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- Gauge transformations have trivial slices. -/
theorem hasSlice_one (hU : U ∈ F.innerAutomorphisms) (k : κ) : W.HasSlice U k 1 := fun t ht => by
  obtain ⟨v, hv, hU⟩ := hU
  exact ⟨_, (W.toEnd k).slice_mem_gaugeGroup hv (lt_trans (by norm_num) ht), fun y q => hU _ _⟩

omit [I.Boundaryless] [J.Boundaryless] in
private theorem lt_sign_mul_self (W : F.Ends N ε) (k : κ) : 1 / 4 < ε k * ε k := by
  rw [W.sign_mul_self k]
  norm_num

variable (W) in
/-- **Automorphisms have slices** at the ends.  Up to a gauge transformation they do not depend on
the time there. -/
theorem exists_hasSlice (hU : U ∈ F.automorphisms) : ∃ C ∈ F.innerAutomorphisms,
    ∃ u : ∀ k, (N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], ∀ k, u k ∈ (N k).bundle.automorphisms ∧
      W.HasSlice U k (u k) ∧
        ∀ t, 1 / 4 < ε k * t → ∀ y, (C * U) ((W.endAt k).map (t, y)) = u k y := by
  obtain ⟨v, hv, V, hV, hU, hs⟩ := W.exists_static hU
  obtain ⟨C, hC, hCv⟩ := F.exists_mem_innerAutomorphisms hv
  have h1 : C⁻¹ * U = V := funext fun x => LinearIsometryEquiv.ext fun q =>
    (C x).symm_apply_eq.2 ((hU x q).trans (hCv x _).symm)
  refine ⟨C⁻¹, inv_mem hC, fun k => W.sliceHom k V, fun k => ⟨W.slice_mem_automorphisms hV
    ((by norm_num : (0 : ℝ) < 1 / 4).trans (W.lt_sign_mul_self k)), fun t ht => ?_,
      fun t ht y => ?_⟩⟩
  · have h2 : W.sliceHom k V = fun y => (C⁻¹ * U) ((W.endAt k).map (t, y)) := by
      rw [h1]
      exact funext fun y => hs k _ _ y (W.lt_sign_mul_self k) ht
    have h3 := inv_mem (hasSlice_one (W := W) (inv_mem hC) k t ht)
    show _ / W.sliceHom k V ∈ _
    rw [h2]
    convert h3 using 1
    rw [div_one]
    exact div_mul_cancel_right _ fun y => (C⁻¹) ((W.endAt k).map (t, y))
  · rw [h1]
    exact hs k _ _ y ht (W.lt_sign_mul_self k)

namespace HasSlice

omit [I.Boundaryless] in
/-- The slice at an end is determined up to gauge transformations. -/
theorem div_mem (hu : W.HasSlice U k u) (hv : W.HasSlice U k v) :
    u / v ∈ (N k).bundle.innerAutomorphisms := by
  have h1 := mul_mem (inv_mem (hu _ (W.lt_sign_mul_self k))) (hv _ (W.lt_sign_mul_self k))
  rwa [inv_div, div_mul_div_cancel] at h1

omit [I.Boundaryless] in
/-- Slices which differ by a gauge transformation. -/
theorem trans (h : W.HasSlice U k u) (huv : u / v ∈ (N k).bundle.innerAutomorphisms) :
    W.HasSlice U k v := fun t ht => by
  have h1 := mul_mem (h t ht) huv
  rwa [div_mul_div_cancel] at h1

/-- The slice at one time. -/
theorem of_div_mem (hU : U ∈ F.automorphisms) {t : ℝ} (ht : 1 / 4 < ε k * t)
    (h : (fun y => U ((W.endAt k).map (t, y))) / u ∈ (N k).bundle.innerAutomorphisms) :
    W.HasSlice U k u := fun s hs => by
  obtain ⟨_, -, v, hv⟩ := W.exists_hasSlice hU
  have h1 := mul_mem (mul_mem ((hv k).2.1 s hs) (inv_mem ((hv k).2.1 t ht))) h
  rwa [inv_div, div_mul_div_cancel, div_mul_div_cancel] at h1

/-- The slices are automorphisms. -/
theorem mem_automorphisms (h : W.HasSlice U k u) (hU : U ∈ F.automorphisms) :
    u ∈ (N k).bundle.automorphisms := by
  have h1 := mul_mem (inv_mem ((N k).bundle.innerAutomorphisms_le (h _ (lt_sign_mul_self W k))))
    (W.slice_mem_automorphisms hU ((by norm_num : (0 : ℝ) < 1 / 4).trans (lt_sign_mul_self W k)))
  rwa [inv_div, div_mul_cancel] at h1

/-- Quotients of automorphisms. -/
theorem inv_mul (h : W.HasSlice U k u) (h' : W.HasSlice V k v) (hU : U ∈ F.automorphisms) :
    W.HasSlice (U⁻¹ * V) k (u⁻¹ * v) := fun t ht => by
  have h1 := conj_mem_innerAutomorphisms (inv_mem (h.mem_automorphisms hU))
    (mul_mem (inv_mem (h t ht)) (h' t ht))
  convert h1 using 1
  show (fun y => U ((W.endAt k).map (t, y)))⁻¹ * (fun y => V ((W.endAt k).map (t, y))) / _ = _
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

variable {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}

/-- The slices of automorphisms whose slices are in given groups. -/
theorem mem (h : W.HasSlice U k u) (hG : (N k).bundle.innerAutomorphisms ≤ G k)
    (hU : U ∈ W.symmetries G) : u ∈ G k := by
  obtain ⟨R, hR⟩ := hU.2
  set t := ε k * (max R (1 / 4) + 1)
  have ht : ε k * t = max R (1 / 4) + 1 := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  have h1 := hG (h t (ht ▸ (le_max_right _ _).trans_lt (lt_add_one _)))
  have h2 := mul_mem (inv_mem h1) (hR k t (ht ▸ (le_max_left _ _).trans_lt (lt_add_one _)))
  rwa [inv_div, div_mul_cancel] at h2

end HasSlice

/-- **Automorphisms whose slices are in given groups.** -/
theorem mem_symmetries_iff {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
    (hG : ∀ k, (N k).bundle.innerAutomorphisms ≤ G k) (hU : U ∈ F.automorphisms) :
    U ∈ W.symmetries G ↔ ∀ k, ∃ u ∈ G k, W.HasSlice U k u := by
  refine ⟨fun h => ?_, fun h => ⟨hU, 1 / 4, fun k t ht => ?_⟩⟩
  · obtain ⟨_, -, u, hu⟩ := W.exists_hasSlice hU
    exact fun k => ⟨u k, (hu k).2.1.mem (hG k) h, (hu k).2.1⟩
  · obtain ⟨u, hu, h1⟩ := h k
    have h2 := mul_mem (hG k (h1 t ht)) hu
    rwa [div_mul_cancel] at h2

/-- Gauge transformations have slices in all these groups. -/
theorem innerAutomorphisms_le {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
    (hG : ∀ k, (N k).bundle.innerAutomorphisms ≤ G k) : F.innerAutomorphisms ≤ W.symmetries G :=
  fun _ hU => (mem_symmetries_iff hG (F.innerAutomorphisms_le hU)).2 fun k =>
    ⟨1, one_mem _, hasSlice_one hU k⟩

end FurtherProofs.Orbifold.QuaternionBundle.Ends
