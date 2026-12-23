import Canon.Lemmas.Bordism.Torus.SlabCuts
import Canon.Lemmas.Links3.Proofs.Bordism.CutTransversally

/-!
# Submersive points of functions on a submanifold: two versions that agree

A proof of the library speaks of the points of a submanifold at which one function, or two
functions together, are submersive, and cuts a submanifold by two functions. These are the official
notions `Published3.Submanifold.IsSubmersiveAt` and `Published3.Submanifold.IsCutTransversally`.

## Main results

* `Published3.Links.SubmersivePoints.isSubmersiveAt_iff`: one function.
* `Published3.Links.SubmersivePoints.isJointlySubmersiveAt_iff`: two functions.
* `Published3.Links.SubmersivePoints.fits_iff`: transversal cuts with a compact part over the box.
-/

open Bundle HigherBord

namespace Published3.Links.SubmersivePoints

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] {n : ℕ} (N : StructuredSubset F E n V)

/-- **One function.** A function is submersive at a point of a submanifold in the sense of the
proof exactly when it is in the official sense. -/
theorem isSubmersiveAt_iff (t : V → ℝ) (v : N.carrier) :
    N.IsSubmersiveAt t v ↔ Submanifold.IsSubmersiveAt ⟨N.carrier, N.isSubmanifold⟩ t v := by
  constructor
  · rintro ⟨u, hu, h⟩
    refine ⟨by_contra fun hd => h (by simp [fderiv_zero_of_not_differentiableAt hd]), fun w =>
      ⟨(w / fderiv ℝ t v u) • u, Submodule.smul_mem _ _ hu, ?_⟩⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h]
  · rintro ⟨-, h⟩
    obtain ⟨u, hu, h⟩ := h 1
    exact ⟨u, hu, by simp [h]⟩

/-- **Two functions.** Two functions are submersive together at a point of a submanifold in the
sense of the proof exactly when the map to the plane that they form is submersive in the official
sense. -/
theorem isJointlySubmersiveAt_iff (s t : V → ℝ) (v : N.carrier) :
    N.IsJointlySubmersiveAt s t v ↔
      Submanifold.IsSubmersiveAt ⟨N.carrier, N.isSubmanifold⟩ (fun y => (s y, t y)) v := by
  constructor
  · intro h
    have hs : DifferentiableAt ℝ s v := by
      by_contra hd
      obtain ⟨u, -, h, -⟩ := h (1, 0)
      simp [fderiv_zero_of_not_differentiableAt hd] at h
    have ht : DifferentiableAt ℝ t v := by
      by_contra hd
      obtain ⟨u, -, -, h⟩ := h (0, 1)
      simp [fderiv_zero_of_not_differentiableAt hd] at h
    refine ⟨hs.prodMk ht, fun w => ?_⟩
    obtain ⟨u, hu, h1, h2⟩ := h w
    exact ⟨u, hu, by rw [hs.fderiv_prodMk ht]; exact Prod.ext h1 h2⟩
  · rintro ⟨hd, h⟩ w
    obtain ⟨u, hu, h⟩ := h w
    have hs : DifferentiableAt ℝ s v := hd.fst
    have ht : DifferentiableAt ℝ t v := hd.snd
    rw [hs.fderiv_prodMk ht] at h
    exact ⟨u, hu, congrArg Prod.fst h, congrArg Prod.snd h⟩

open CutTransversally (overBox)

/-- **Cuts with a compact part.** The condition of the proof on two functions and some intervals
says that a compact part of the submanifold contains the part over the open box spanned by the
intervals, and that the functions cut the latter transversally. -/
theorem fits_iff {a b : ℕ} (I : Cuts a b) {f : V → Fin (1 + 1) → ℝ} (hf : Differentiable ℝ f) :
    N.Fits f I ↔ (∃ C ⊆ N.carrier, IsCompact C ∧ (overBox N I hf).1 ⊆ C) ∧
      Submanifold.IsCutTransversally (overBox N I hf) f fun i => (I.left i, I.right i) :=
  and_congr (exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun h _ hv => h _ hv.1 hv.2, fun h _ hv hI => h ⟨hv, hI⟩⟩))
    (CutTransversally.transversal_iff N I hf)

end Published3.Links.SubmersivePoints
