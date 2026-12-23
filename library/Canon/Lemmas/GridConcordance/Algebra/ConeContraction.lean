/-
Filtered quasi-isomorphisms over a field are filtered homotopy equivalences.
-/
import Canon.Lemmas.GridConcordance.Algebra.Reduction
import Mathlib.LinearAlgebra.Prod

/-!
# Filtered quasi-isomorphisms over a field

A filtered graded chain map between graded complexes over a field, with filtrations exhaustive
and bounded below in each degree, that is bijective on the homology of every level in every
degree is a filtered homotopy equivalence: its mapping cone has acyclic levels, hence a
contracting homotopy that respects grading and levels, and the components of the homotopy are an
inverse and two homotopies.

## Main results

* `GridConcordance.GradedFiltered.cone`: the mapping cone is a graded filtered complex.
* `GridConcordance.GradedFiltered.exists_homotopyInverse_of_homogeneous`: the homotopy inverse
  and homotopies.
-/

namespace GridConcordance

variable {k M M' : Type*} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M']
  {P F : ℤ → Submodule k M} {d : M →ₗ[k] M} {P' F' : ℤ → Submodule k M'} {d' : M' →ₗ[k] M'}

/-- The mapping cone of a filtered graded chain map, on `M' × M` with the differential
`(y, x) ↦ (d' y + f x, - d x)`, is a graded filtered complex. -/
theorem GradedFiltered.cone (h : GradedFiltered P F d) (h' : GradedFiltered P' F' d')
    (f : M →ₗ[k] M') (hfP : ∀ e, ∀ x ∈ P e, f x ∈ P' e) (hfF : ∀ m, ∀ x ∈ F m, f x ∈ F' m)
    (hfd : ∀ x, f (d x) = d' (f x)) :
    GradedFiltered (fun e => (P' e).prod (P (e - 1))) (fun m => (F' m).prod (F m))
      ((d'.coprod f).prod (-(d ∘ₗ LinearMap.snd k M' M))) := by
  refine ⟨?_, fun m n hmn => Submodule.prod_mono (h'.mono hmn) (h.mono hmn), fun m => ?_,
    fun e z hz => ?_, fun m z hz => ⟨add_mem (h'.d_level m _ hz.1) (hfF m _ hz.2),
      neg_mem (h.d_level m _ hz.2)⟩, fun z => ?_, fun e => ?_, fun e z hz => ?_⟩
  · refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun e => ?_) ?_
    · have hle : (⨆ (j : ℤ) (_ : j ≠ e), (P' j).prod (P (j - 1))) ≤
          (⨆ (j : ℤ) (_ : j ≠ e), P' j).prod (⨆ (j : ℤ) (_ : j ≠ e - 1), P j) :=
        iSup₂_le fun j hj => Submodule.prod_mono
          (le_iSup₂ (f := fun (i : ℤ) (_ : i ≠ e) => P' i) j hj)
          (le_iSup₂ (f := fun (i : ℤ) (_ : i ≠ e - 1) => P i) (j - 1) (by omega))
      refine Submodule.disjoint_def.2 fun z hz hz' => ?_
      exact Prod.ext (h'.eq_zero_of_mem_others hz.1 (hle hz').1)
        (h.eq_zero_of_mem_others hz.2 (hle hz').2)
    · refine eq_top_iff.2 fun z _ => ?_
      have h1 : (⊤ : Submodule k M').map (LinearMap.inl k M' M) ≤
          ⨆ j, (P' j).prod (P (j - 1)) := by
        rw [← h'.isInternal.submodule_iSup_eq_top, Submodule.map_iSup]
        refine iSup_mono fun j => ?_
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨hy, zero_mem _⟩
      have h2 : (⊤ : Submodule k M).map (LinearMap.inr k M' M) ≤
          ⨆ j, (P' j).prod (P (j - 1)) := by
        rw [← h.isInternal.submodule_iSup_eq_top, Submodule.map_iSup]
        refine iSup_le fun j => le_iSup_of_le (j + 1) ?_
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨zero_mem _, by rwa [add_sub_cancel_right]⟩
      have h3 := add_mem (h1 (Submodule.mem_map_of_mem (Submodule.mem_top (x := z.1))))
        (h2 (Submodule.mem_map_of_mem (Submodule.mem_top (x := z.2))))
      simpa using h3
  · intro z hz
    have h1 : (F' m).map (LinearMap.inl k M' M) ≤
        ⨆ j, (F' m).prod (F m) ⊓ (P' j).prod (P (j - 1)) := by
      refine (Submodule.map_mono (h'.homogeneous m)).trans ?_
      rw [Submodule.map_iSup]
      refine iSup_mono fun j => ?_
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨⟨hy.1, zero_mem _⟩, hy.2, zero_mem _⟩
    have h2 : (F m).map (LinearMap.inr k M' M) ≤
        ⨆ j, (F' m).prod (F m) ⊓ (P' j).prod (P (j - 1)) := by
      refine (Submodule.map_mono (h.homogeneous m)).trans ?_
      rw [Submodule.map_iSup]
      refine iSup_le fun j => le_iSup_of_le (j + 1) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨zero_mem _, hx.1⟩, zero_mem _, by simpa using hx.2⟩
    have h3 := add_mem (h1 (Submodule.mem_map_of_mem hz.1)) (h2 (Submodule.mem_map_of_mem hz.2))
    simpa using h3
  · exact ⟨add_mem (h'.d_grade e _ hz.1) (hfP _ _ hz.2), neg_mem (h.d_grade _ _ hz.2)⟩
  · refine Prod.ext ?_ ?_
    · simp [h'.d_d, hfd]
    · simp [h.d_d]
  · obtain ⟨a, ha⟩ := h'.exists_bot e
    obtain ⟨a', ha'⟩ := h.exists_bot (e - 1)
    refine ⟨min a a', eq_bot_iff.2 ?_⟩
    rintro ⟨y, x⟩ ⟨⟨hy, hx⟩, hy', hx'⟩
    have hy0 : y = 0 := (Submodule.mem_bot k).1 (ha ▸ ⟨h'.mono (min_le_left _ _) hy, hy'⟩)
    have hx0 : x = 0 := (Submodule.mem_bot k).1 (ha' ▸ ⟨h.mono (min_le_right _ _) hx, hx'⟩)
    simp [hy0, hx0]
  · obtain ⟨a, ha⟩ := h'.exists_mem e _ hz.1
    obtain ⟨a', ha'⟩ := h.exists_mem (e - 1) _ hz.2
    exact ⟨max a a', h'.mono (le_max_left _ _) ha, h.mono (le_max_right _ _) ha'⟩

/-- **Filtered quasi-isomorphisms are filtered homotopy equivalences over a field.**  Let `f` be
a filtered graded chain map between graded complexes whose filtrations are exhaustive and
bounded below in each degree.  If in every degree of every level a cycle whose image bounds
there bounds, and every cycle of the target is the image of a cycle up to a boundary, then `f`
has a filtered graded inverse up to filtered homotopies of degree one. -/
theorem GradedFiltered.exists_homotopyInverse_of_homogeneous (h : GradedFiltered P F d)
    (h' : GradedFiltered P' F' d') (f : M →ₗ[k] M') (hfP : ∀ e, ∀ x ∈ P e, f x ∈ P' e)
    (hfF : ∀ m, ∀ x ∈ F m, f x ∈ F' m) (hfd : ∀ x, f (d x) = d' (f x))
    (hinj : ∀ m e, ∀ x ∈ F m ⊓ P e, d x = 0 → (∃ y ∈ F' m ⊓ P' (e + 1), d' y = f x) →
      ∃ x' ∈ F m ⊓ P (e + 1), d x' = x)
    (hsurj : ∀ m e, ∀ y ∈ F' m ⊓ P' e, d' y = 0 →
      ∃ x ∈ F m ⊓ P e, d x = 0 ∧ ∃ y' ∈ F' m ⊓ P' (e + 1), d' y' = f x - y) :
    ∃ (g : M' →ₗ[k] M) (K : M →ₗ[k] M) (K' : M' →ₗ[k] M'),
      (∀ e, ∀ y ∈ P' e, g y ∈ P e) ∧ (∀ m, ∀ y ∈ F' m, g y ∈ F m) ∧
      (∀ e, ∀ x ∈ P e, K x ∈ P (e + 1)) ∧ (∀ m, ∀ x ∈ F m, K x ∈ F m) ∧
      (∀ e, ∀ y ∈ P' e, K' y ∈ P' (e + 1)) ∧ (∀ m, ∀ y ∈ F' m, K' y ∈ F' m) ∧
      (∀ y, g (d' y) = d (g y)) ∧ (∀ x, g (f x) = x - d (K x) - K (d x)) ∧
      ∀ y, f (g y) = y - d' (K' y) - K' (d' y) := by
  have hc := h.cone h' f hfP hfF hfd
  obtain ⟨H, hH, hHP, hHF⟩ := hc.exists_contraction (hc.le_graded_boundaries_of_acyclic
    fun m e z hz hdz => by
      obtain ⟨y, x⟩ := z
      have h1 : d' y + f x = 0 := congrArg Prod.fst hdz
      have h2 : d x = 0 := neg_eq_zero.1 (congrArg Prod.snd hdz)
      obtain ⟨⟨hy, hx⟩, hy', hx'⟩ := hz
      obtain ⟨x₁, ⟨hx₁, hx₁'⟩, hdx₁⟩ := hinj m (e - 1) x ⟨hx, hx'⟩ h2
        ⟨-y, ⟨neg_mem hy, by rw [sub_add_cancel]; exact neg_mem hy'⟩,
          by rw [map_neg, neg_eq_iff_add_eq_zero, h1]⟩
      rw [sub_add_cancel] at hx₁'
      obtain ⟨a, ⟨ha, ha'⟩, hda, b, ⟨hb, hb'⟩, hdb⟩ := hsurj m e (y + f x₁)
        ⟨add_mem hy (hfF m _ hx₁), add_mem hy' (hfP e _ hx₁')⟩
        (by rw [map_add, ← hfd, hdx₁, h1])
      refine ⟨(-b, a - x₁), ⟨⟨neg_mem hb, sub_mem ha hx₁⟩, neg_mem hb',
        by rw [add_sub_cancel_right]; exact sub_mem ha' hx₁'⟩, Prod.ext ?_ ?_⟩
      · change d' (-b) + f (a - x₁) = y
        rw [map_neg, hdb, map_sub]
        abel
      · change -d (a - x₁) = x
        rw [map_sub, hda, hdx₁]
        abel)
  set D := (d'.coprod f).prod (-(d ∘ₗ LinearMap.snd k M' M))
  let A : M' →ₗ[k] M' := LinearMap.fst k M' M ∘ₗ H ∘ₗ LinearMap.inl k M' M
  let g : M' →ₗ[k] M := LinearMap.snd k M' M ∘ₗ H ∘ₗ LinearMap.inl k M' M
  let B : M →ₗ[k] M' := LinearMap.fst k M' M ∘ₗ H ∘ₗ LinearMap.inr k M' M
  let C : M →ₗ[k] M := LinearMap.snd k M' M ∘ₗ H ∘ₗ LinearMap.inr k M' M
  have hsplit : ∀ y x, H (y, x) = (A y + B x, g y + C x) := fun y x => by
    have hyx : ((y, x) : M' × M) = (y, 0) + (0, x) := by simp
    rw [hyx, map_add]
    rfl
  have hrow : ∀ y x, d' (A y + B x) + f (g y + C x) + (A (d' y + f x) + B (-d x)) = y ∧
      -d (g y + C x) + (g (d' y + f x) + C (-d x)) = x := by
    intro y x
    have h1 := hH (y, x)
    have h2 : D (y, x) = (d' y + f x, -d x) := rfl
    have h3 : D (H (y, x)) = (d' (A y + B x) + f (g y + C x), -d (g y + C x)) := by
      rw [hsplit]
      rfl
    rw [h2, h3, hsplit] at h1
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  have hgd : ∀ y, g (d' y) = d (g y) := fun y => by
    have h1 := (hrow y 0).2
    simp only [map_zero, add_zero, neg_zero] at h1
    rw [add_comm, ← sub_eq_add_neg, sub_eq_zero] at h1
    exact h1
  refine ⟨g, -C, A, fun e y hy => ?_, fun m y hy => (hHF m (y, 0) ⟨hy, zero_mem _⟩).2,
    fun e x hx => ?_, fun m x hx => neg_mem (hHF m (0, x) ⟨zero_mem _, hx⟩).2,
    fun e y hy => (hHP e (y, 0) ⟨hy, zero_mem _⟩).1,
    fun m y hy => (hHF m (y, 0) ⟨hy, zero_mem _⟩).1, hgd, fun x => ?_, fun y => ?_⟩
  · have h1 := (hHP e (y, 0) ⟨hy, zero_mem _⟩).2
    rw [add_sub_cancel_right] at h1
    exact h1
  · have h1 := (hHP (e + 1) (0, x) ⟨zero_mem _, by rwa [add_sub_cancel_right]⟩).2
    rw [add_sub_cancel_right] at h1
    exact neg_mem h1
  · have h1 := (hrow 0 x).2
    simp only [map_zero, zero_add, map_neg] at h1
    simp only [LinearMap.neg_apply, map_neg]
    rw [eq_comm, ← sub_eq_zero] at h1 ⊢
    rw [← h1]
    abel
  · have h1 := (hrow y 0).1
    simp only [map_zero, add_zero, neg_zero] at h1
    rw [eq_comm, ← sub_eq_zero] at h1 ⊢
    rw [← h1]
    abel

end GridConcordance
