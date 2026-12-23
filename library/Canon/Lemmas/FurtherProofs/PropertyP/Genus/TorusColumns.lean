/-
Columns of tori in tori with half translations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.SurfaceEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TorusNeck
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LateTerms

/-!
# Columns of tori in tori with half translations

The group of the changes of two signs acts on three-tori by half translations of the first two
coordinates.  The part of a torus where the third coordinate is in an interval is a column of tori.

## Main results

* `FurtherProofs.PropertyP.IsTorusUnion.mem_connectedComponent_iff`: the components are the tori.
* `FurtherProofs.PropertyP.IsTorusUnion.exists_isColumnSystem`: the columns.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The coordinates of the column over the interval from `a` to `b`. -/
private def intervalColumn (a b : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1 / 2, x 2 / 2, (a + b) / 2 + (b - a) / Real.pi * Real.arctan (x 0)]

private theorem intervalColumn_mem {a b : ℝ} (hab : a < b) (x : Fin 3 → ℝ) :
    intervalColumn a b x 2 ∈ Ioo a b := by
  have h1 := Real.neg_pi_div_two_lt_arctan (x 0)
  have h2 := Real.arctan_lt_pi_div_two (x 0)
  have h3 : 0 < (b - a) / Real.pi := div_pos (sub_pos.2 hab) Real.pi_pos
  have h4 : (b - a) / Real.pi * (Real.pi / 2) = (b - a) / 2 := by field_simp
  show a < (a + b) / 2 + (b - a) / Real.pi * Real.arctan (x 0) ∧
    (a + b) / 2 + (b - a) / Real.pi * Real.arctan (x 0) < b
  constructor
  · linarith [mul_lt_mul_of_pos_left h1 h3]
  · linarith [mul_lt_mul_of_pos_left h2 h3]

private theorem isLocalDiffeomorph_intervalColumn {a b : ℝ} (hab : a < b) :
    IsLocalDiffeomorph 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ (intervalColumn a b) := by
  intro x
  have h1 : ContDiff ℝ ∞ (intervalColumn a b) := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact (contDiff_apply ℝ ℝ (1 : Fin 3)).div_const 2
    · exact (contDiff_apply ℝ ℝ (2 : Fin 3)).div_const 2
    · exact contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan.comp
        (contDiff_apply ℝ ℝ (0 : Fin 3))))
  let L : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ := ContinuousLinearMap.pi
    ![(2 : ℝ)⁻¹ • .proj 1, (2 : ℝ)⁻¹ • .proj 2, ((b - a) / Real.pi) • (1 / (1 + x 0 ^ 2)) • .proj 0]
  refine isLocalDiffeomorphAt_of_hasFDerivAt_bijective (f' := L)
    (.of_forall fun y => h1.contDiffAt) (hasFDerivAt_pi.2 fun i => ?_) ?_
  · fin_cases i
    · exact (hasFDerivAt_apply (1 : Fin 3) x).mul_const (2 : ℝ)⁻¹
    · exact (hasFDerivAt_apply (2 : Fin 3) x).mul_const (2 : ℝ)⁻¹
    · exact (((hasFDerivAt_apply (0 : Fin 3) x).arctan).const_mul _).const_add _
  · have h2 : Function.Injective L := (injective_iff_map_eq_zero L).2 fun v hv => by
      have h3 := congrFun hv 0
      have h4 := congrFun hv 1
      have h5 := congrFun hv 2
      have h6 : 1 + x 0 ^ 2 ≠ 0 := by positivity
      ext k
      fin_cases k
      · simpa [L, Real.pi_ne_zero, h6, (sub_pos.2 hab).ne'] using h5
      · simpa [L] using h3
      · simpa [L] using h4
    exact ⟨h2, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
      rfl).1 h2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [MulAction (Fin 2 → ℤˣ) N]
  {κ : Type*} {p : κ → (Fin 3 → ℝ) → N}

omit [MulAction (Fin 2 → ℤˣ) N] in
/-- The components are the tori. -/
theorem IsTorusUnion.mem_connectedComponent_iff (h : IsTorusUnion J p) {k l : κ}
    {x y : Fin 3 → ℝ} : p l y ∈ connectedComponent (p k x) ↔ l = k := by
  have ho (k : κ) : IsOpen (range (p k)) :=
    (h.isLocalDiffeomorph k).isLocalHomeomorph.isOpenMap.isOpen_range
  refine ⟨fun hy => ?_, ?_⟩
  · have h1 : (range (p k))ᶜ = ⋃ m : {m // m ≠ k}, range (p m) := by
      ext z
      obtain ⟨m, z, rfl⟩ := h.exists_eq z
      refine ⟨fun hz => mem_iUnion.2 ⟨⟨m, ?_⟩, z, rfl⟩, fun hz => ?_⟩
      · rintro rfl
        exact hz ⟨z, rfl⟩
      · obtain ⟨⟨m', hm'⟩, z', hz'⟩ := mem_iUnion.1 hz
        rintro ⟨w, hw⟩
        exact hm' ((h.eq_iff _ _ _ _).1 (hz'.trans hw.symm)).1
    have h2 : IsClopen (range (p k)) := ⟨⟨h1 ▸ isOpen_iUnion fun m => ho m⟩, ho k⟩
    obtain ⟨z, hz⟩ := h2.connectedComponent_subset ⟨x, rfl⟩ hy
    exact ((h.eq_iff _ _ _ _).1 hz).1.symm
  · rintro rfl
    exact (isPreconnected_univ.image (p l)
      (h.isLocalDiffeomorph l).contMDiff.continuous.continuousOn).subset_connectedComponent
        (mem_image_of_mem _ (mem_univ x)) (mem_image_of_mem _ (mem_univ y))

/-- **Columns of tori** over an interval of the third coordinate. -/
theorem IsTorusUnion.exists_isColumnSystem (h : IsTorusUnion J p)
    (hs : ∀ g k x, g • p k x = p k fun i => x i + halfShift g i) {a b : ℝ} (hab : a < b)
    (hb : b ≤ a + 1) : ∃ C : κ → TorusColumn J N (Fin 2 → ℤˣ), IsColumnSystem univ C ∧
      ∀ k x, ∃ y, (C k).coord x = p k y ∧ y 2 ∈ Ioo a b := by
  have key : ∀ g : Fin 2 → ℤˣ, ∃ m n : Fin 2, g = ![-1, 1] ^ (m : ℕ) * ![1, -1] ^ (n : ℕ) := by
    decide
  refine ⟨fun k => {
    coord := fun x => p k (intervalColumn a b x)
    first := ![-1, 1]
    second := ![1, -1]
    isLocalDiffeomorph := fun x => (isLocalDiffeomorph_intervalColumn hab x).comp J N
      (h.isLocalDiffeomorph k _)
    coord_add_first := fun x => (congrArg (p k) (funext fun i => ?_)).trans (hs _ k _).symm
    coord_add_second := fun x => (congrArg (p k) (funext fun i => ?_)).trans (hs _ k _).symm
    exists_eq_pow := fun g => ?_
    exists_eq_add := fun {x y} hxy => ?_ },
    ⟨fun _ _ => trivial, fun y => ?_⟩, fun k x => ⟨_, rfl, intervalColumn_mem hab x⟩⟩
  · fin_cases i <;> simp [intervalColumn, halfShift, add_div]
  · fin_cases i <;> simp [intervalColumn, halfShift, add_div]
  · obtain ⟨m, n, hg⟩ := key g
    exact ⟨m, n, hg⟩
  · obtain ⟨-, n, hn⟩ := (h.eq_iff _ _ _ _).1 hxy
    have h1 := intervalColumn_mem hab x
    have h2 := intervalColumn_mem hab y
    have h3 : (n 2 : ℝ) < 1 := by linarith [hn 2, h1.1, h2.2]
    have h4 : (-1 : ℝ) < n 2 := by linarith [hn 2, h1.2, h2.1]
    have h5 : n 2 = 0 := by
      have h3 : n 2 < 1 := by exact_mod_cast h3
      have h4 : -1 < n 2 := by exact_mod_cast h4
      omega
    have h6 : y 0 = x 0 := by
      have h6 := hn 2
      rw [h5, Int.cast_zero, add_zero] at h6
      simpa [intervalColumn, Real.pi_ne_zero, (sub_pos.2 hab).ne'] using h6
    have h7 : y 1 / 2 = x 1 / 2 + n 0 := hn 0
    have h8 : y 2 / 2 = x 2 / 2 + n 1 := hn 1
    refine ⟨2 * n 0, 2 * n 1, funext fun i => ?_⟩
    fin_cases i
    · simp [h6]
    · simp
      linarith
    · simp
      linarith
  · obtain ⟨k, x, rfl⟩ := h.exists_eq y
    exact ⟨k, h.mem_connectedComponent_iff.2 rfl, fun l hl => h.mem_connectedComponent_iff.1 hl⟩

end FurtherProofs.PropertyP
