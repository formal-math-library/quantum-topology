/-
Threadings that agree modulo the radical.
-/
import Canon.Bridge.Proofs.Export.Skein.ThreadSymmetry
import Canon.Lemmas.QuantumRep.FiniteImage.Transparent

/-!
# Threadings modulo the radical

Polynomials threaded along the bands of any oriented three-manifold may be changed, modulo the
radical, as in space: by multiples of `S_{r-1}`, and for an odd theory by reflecting the colours.
Other framed links may be added to elements of the radical.

## Main results

* `FurtherNotions.PointAction.unionRight_mem_radical`
* `FurtherNotions.PointAction.threadFamily_sub_mem_radical_of_dvd`
* `FurtherNotions.PointAction.threadFamily_mem_radical`
* `FurtherNotions.PointAction.threadFamily_sub_mem_radical_of_odd`
-/

open scoped Manifold ContDiff
open Function Polynomial Set Skein

noncomputable section

namespace FurtherNotions.PointAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {A : ℂˣ}

omit [T2Space M] in
/-- **The radical absorbs framed links** outside the image of an embedding. -/
theorem unionRight_mem_radical {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold I' ∞ N]
    {o' : Manifold.Orientation I' N} {j : M → N} (hj : ContMDiff I I' ∞ j) (hji : Injective j)
    (ho : o.Preserves o' j) {L : FramedLink I' N} (hL : Disjoint (range j) (L : Set N))
    {x : SkeinModule o ℂ A} (hx : x ∈ QuantumRep.radical o A) :
    SkeinModule.unionRight o o' ℂ A j L x ∈ QuantumRep.radical o' A := by
  rw [QuantumRep.mem_radical_iff] at hx ⊢
  intro f K hf hfi hfo hK
  have hfj : o.Preserves (Manifold.Orientation.euclidean 3) (f ∘ j) := fun p =>
    (hfo (j p)).comp (ho p) ((hf _).mdifferentiableAt (by simp))
      ((hj p).mdifferentiableAt (by simp))
  have hdisj : Disjoint (range (f ∘ j)) (((L.map f).union K : FramedLink (𝓡 3) _) :
      Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [FramedLink.coe_map_union hf hfi hfo L hK, disjoint_union_right, range_comp,
      disjoint_image_iff hfi]
    exact ⟨hL, hK.mono_left (image_subset_range _ _)⟩
  have hcomp : (SkeinModule.unionRight o' (Manifold.Orientation.euclidean 3) ℂ A f K).comp
      (SkeinModule.unionRight o o' ℂ A j L) =
      SkeinModule.unionRight o (Manifold.Orientation.euclidean 3) ℂ A (f ∘ j)
        ((L.map f).union K) := by
    refine SkeinModule.hom_ext _ ℂ A fun J => ?_
    rw [LinearMap.comp_apply, SkeinModule.unionRight_mk hj hji ho hL,
      SkeinModule.unionRight_mk hf hfi hfo hK]
    refine (SkeinModule.unionRight_mk_of_coe_eq (hf.comp hj) (hfi.comp hji) hfj hdisj ?_).symm
    rw [FramedLink.coe_map_union hf hfi hfo _ hK, FramedLink.coe_map_union hj hji ho _ hL,
      FramedLink.coe_map_union hf hfi hfo _ hK, image_union, image_comp, union_assoc]
  exact (congrArg (fun g => g x) hcomp).trans (hx _ _ (hf.comp hj) (hfi.comp hji) hfj hdisj)

variable {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
include hb

/-- Threadings that agree in space beside all bands agree modulo the radical. -/
theorem threadFamily_sub_mem_radical {P P' : Fin n → ℂ[X]}
    (h : ∀ (m : ℕ) (B : Fin (n + m) → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)), IsBandFamily (𝓡 3) B →
      threadFamily (Manifold.Orientation.euclidean 3) A (Fin.append P fun _ => X) B =
        threadFamily (Manifold.Orientation.euclidean 3) A (Fin.append P' fun _ => X) B) :
    threadFamily o A P b - threadFamily o A P' b ∈ QuantumRep.radical o A := by
  rw [QuantumRep.mem_radical_iff]
  intro j L hj hji ho hL
  obtain ⟨m, c, hc, hLc⟩ := L.exists_bands
  have hLc : (L : Set (EuclideanSpace ℝ (Fin 3))) = bandSet c := hLc
  have hd : Disjoint (range j) (bandSet c) := hLc ▸ hL
  rw [map_sub, SkeinModule.unionRight_thread hj hji ho hc hd L hLc hb,
    SkeinModule.unionRight_thread hj hji ho hc hd L hLc hb,
    h m _ (hb.comp_append hj hji ho hc hd).1, sub_self]

/-- Threadings depend modulo the radical only on the polynomials modulo `S_{r-1}`. -/
theorem threadFamily_sub_mem_radical_of_dvd {r : ℕ} (hr : 2 ≤ r) (hA : orderOf (A ^ 4) = r)
    {P P' : Fin n → ℂ[X]} (h : ∀ c, Chebyshev.S ℂ ((r : ℤ) - 1) ∣ P c - P' c) :
    threadFamily o A P b - threadFamily o A P' b ∈ QuantumRep.radical o A := by
  refine threadFamily_sub_mem_radical hb fun m B hB => Export.threadFamily_eq_of_dvd_sub (r := r)
    (by omega) (by rw [pow_mul, ← hA, pow_orderOf_eq_one]) (fun h2 => ?_) hB fun c => ?_
  · rw [Units.val_inj] at h2
    have h4 : A ^ 4 = 1 := by
      calc A ^ 4 = A ^ (2 : ℤ) * A ^ (2 : ℤ) := by rw [← zpow_add]; rfl
        _ = 1 := by nth_rw 1 [h2]; rw [← zpow_add]; simp
    rw [h4, orderOf_one] at hA
    omega
  · induction c using Fin.addCases with
    | left c => simpa only [Fin.append_left] using h c
    | right c => simp

/-- Threadings with `S_{r-1}` along one of the bands lie in the radical. -/
theorem threadFamily_mem_radical {r : ℕ} (hr : 2 ≤ r) (hA : orderOf (A ^ 4) = r) {P : Fin n → ℂ[X]}
    {i : Fin n} (hi : P i = Chebyshev.S ℂ ((r : ℤ) - 1)) :
    threadFamily o A P b ∈ QuantumRep.radical o A := by
  have h := threadFamily_sub_mem_radical_of_dvd (o := o) hb hr hA (P := P) (P' := update P i 0)
    fun c => by
      rcases eq_or_ne c i with rfl | hc
      · rw [update_self, sub_zero, hi]
      · rw [update_of_ne hc, sub_self]
        exact dvd_zero _
  rwa [thread_eq_zero o A _ _ (update_self i (0 : ℂ[X]) P), sub_zero] at h

/-- For an odd theory every framed link is modulo the radical the threading of an even colour. -/
theorem threadFamily_sub_mem_radical_of_odd {k : ℕ} (hk : 1 ≤ k)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * k + 1))) :
    threadFamily o A (fun _ => X) b -
      threadFamily o A (fun _ => Chebyshev.S ℂ (2 * (k : ℤ) - 2)) b ∈ QuantumRep.radical o A := by
  classical
  refine threadFamily_sub_mem_radical hb fun m B hB => ?_
  have h1 : ∀ s : Finset (Fin n), threadFamily (Manifold.Orientation.euclidean 3) A
      (Fin.append (fun _ : Fin n => (X : ℂ[X])) fun _ : Fin m => X) B =
      threadFamily (Manifold.Orientation.euclidean 3) A (Fin.append
        (fun c : Fin n => if c ∈ s then Chebyshev.S ℂ (2 * (k : ℤ) - 2) else X)
          fun _ : Fin m => X) B := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have h2 := Export.threadFamily_update_reflect hk hA hB (Fin.castAdd m i) (Fin.append
        (fun c : Fin n => if c ∈ s then Chebyshev.S ℂ (2 * (k : ℤ) - 2) else X)
          fun _ : Fin m => X) 1
      rw [Chebyshev.S_one, show 2 * (k : ℤ) - 1 - 1 = 2 * (k : ℤ) - 2 by ring] at h2
      rw [ih]
      refine Eq.trans ?_ (h2.symm.trans ?_) <;>
        refine congrArg (threadFamily _ A · B) (funext fun c => ?_)
      · rcases eq_or_ne c (Fin.castAdd m i) with rfl | hc
        · simp [hi]
        · rw [update_of_ne hc]
      · rcases eq_or_ne c (Fin.castAdd m i) with rfl | hc
        · simp
        · rw [update_of_ne hc]
          induction c using Fin.addCases with
          | left c =>
            have : c ≠ i := fun h => hc (h ▸ rfl)
            simp [this]
          | right c => simp
  simpa using h1 Finset.univ

end FurtherNotions.PointAction
