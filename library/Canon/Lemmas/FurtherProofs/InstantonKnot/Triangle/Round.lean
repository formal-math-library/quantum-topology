/-
The index of real one-forms once round a surgery triangle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.CutIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Traces

/-!
# Once round a surgery triangle

The three bordisms of a surgery triangle, one after another, are the closed four-manifold cut along
one slice.  The index of real one-forms on it is the sum of those of the three bordisms.

## Main results

* `FurtherProofs.InstantonKnot.Circuit.exists_hasFormIndex_add`: two parts of the closed manifold.
* `FurtherProofs.InstantonKnot.IsTriangle.IsTrace.hasFormIndex_sum`: the three bordisms.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

open Join

namespace Circuit

/-- **The next of the three times.** -/
theorem clock_succ {k : Fin 3} {t : ℝ} (h : clock t = clock k) :
    clock (t + 1) = clock ((k + 1 : Fin 3) : ℕ) := by
  obtain ⟨n, rfl⟩ := clock_eq_clock_iff.1 h
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((k + 1 : Fin 3) : ℕ) + m * 3 = k + 1 := ⟨_, Nat.mod_add_div' _ _⟩
  refine clock_eq_clock_iff.2 ⟨n + m, ?_⟩
  have h2 := congrArg (Nat.cast (R := ℝ)) hm
  push_cast at h2 ⊢
  linarith

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {τ : Circle × ℂ → Y} {hτ : IsTube τ} {a b u : ℝ} {A B C : FloerSlice}
  {T : MetricFrame (𝓡 4) (Circuit hτ) 4} {F : QuaternionBundle T}

/-- The parts of the closed manifold are periodic in the time. -/
theorem between_eq_between {a' b' : ℝ} (h : clock a = clock a') (hb : b - a = b' - a') :
    between hτ a b = between hτ a' b' := by
  obtain ⟨n, rfl⟩ := clock_eq_clock_iff.1 h
  obtain rfl : b = b' + n * 3 := by linarith
  rw [between, between, ← image_add_const_Ioo, image_image]
  exact congrArg _ (image_congr fun t _ => clock_eq_clock_iff.2 ⟨n, rfl⟩)

/-- **The index of the part between two necks** which is cut in the middle of a third one. -/
theorem exists_hasFormIndex_add [CompactSpace Y] [ConnectedSpace Y] (hau : a + 1 ≤ u)
    (hub : u + 1 ≤ b) (hb : b ≤ a + 3) {c : OpenPartialHomeomorph (ℝ × A.Space) (Circuit hτ)}
    {d : OpenPartialHomeomorph (ℝ × B.Space) (Circuit hτ)}
    {e : OpenPartialHomeomorph (ℝ × C.Space) (Circuit hτ)} (hc : IsNeckAt hτ c a)
    (hd : IsNeckAt hτ d u) (he : IsNeckAt hτ e b)
    (hA : A.bundle.cylinder.AgreesAlong F.toMetricBundle c)
    (hB : B.bundle.cylinder.AgreesAlong F.toMetricBundle d)
    (hC : C.bundle.cylinder.AgreesAlong F.toMetricBundle e)
    {L : Bordism (fun _ : Unit => A) fun _ : Unit => B}
    {R : Bordism (fun _ : Unit => B) fun _ : Unit => C} {j j'}
    (hL : L.IsEmbedded F (between hτ a u) (fun _ => earlyEnd c) (fun _ => lateEnd d) j)
    (hR : R.IsEmbedded F (between hτ u b) (fun _ => earlyEnd d) (fun _ => lateEnd e) j')
    {k k' : ℤ} (hk : L.HasFormIndex k) (hk' : R.HasFormIndex k') :
    ∃ (X : Bordism (fun _ : Unit => A) fun _ : Unit => C)
      (i : OpenPartialHomeomorph X.Space (Circuit hτ)),
      X.IsEmbedded F (between hτ a b) (fun _ => earlyEnd c) (fun _ => lateEnd e) i ∧
        X.HasFormIndex (k + k') := by
  obtain ⟨X, i, -, hX⟩ := exists_isEmbedded_between (by linarith) hb hc he hA hC
  obtain ⟨h1, h2⟩ := hd.between_cut (a := a) (b := b) ⟨by linarith, by linarith⟩ hb
  exact ⟨X, i, hX, hX.hasFormIndex_add hL hR h1 (between_mono le_rfl (by linarith))
    (between_mono (by linarith) le_rfl) h2 hd.source_eq hB hk hk'⟩

end Circuit

namespace IsTriangle

open Circuit

variable {N : Fin 3 → FloerSlice} {κ : ℝ × ℂ → (N 0).Space} {f : (N 0).Space → (N 1).Space}
  {ν : ℝ × ℂ → (N 1).Space} {f' : (N 0).Space → (N 2).Space} {ν' : ℝ × ℂ → (N 2).Space}
  {hτ : IsTube (unroll κ)}
  {ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) (N 0).Space (N k).Space ∞}
  {τ' : ∀ k, Circle × ℂ → (N k).Space} {h : IsTriangle N κ f ν f' ν' hτ ψ τ'}
  {T : MetricFrame (𝓡 4) (Circuit hτ) 4} {F : QuaternionBundle T}
  {W : ∀ i, Bordism (fun _ : Unit => N i) fun _ : Unit => N (i + 1)}

/-- **Once round the triangle** the indices of real one-forms are added. -/
theorem IsTrace.hasFormIndex_sum (hW : h.IsTrace F W)
    (hF : ∀ k, (N k).bundle.cylinder.AgreesAlong F.toMetricBundle (neck hτ (h.isFilling k)))
    {k : Fin 3 → ℤ} (hk : ∀ i, (W i).HasFormIndex (k i)) (i : Fin 3) :
    ∃ (X : Bordism (fun _ : Unit => N i) fun _ : Unit => N i)
      (a : OpenPartialHomeomorph X.Space (Circuit hτ)),
      X.IsEmbedded F (between hτ i (i + 3)) (fun _ => earlyEnd (neck hτ (h.isFilling i)))
        (fun _ => lateEnd (neck hτ (h.isFilling i))) a ∧ X.HasFormIndex (∑ i, k i) := by
  have h1 {j : Fin 3} {t : ℝ} (hj : clock j = clock t) :
      clock ((j + 1 : Fin 3) : ℕ) = clock (t + 1) := (clock_succ hj.symm).symm
  have h2 : clock i = clock i := rfl
  obtain ⟨_, hj₀⟩ := hW.exists_isEmbedded i
  obtain ⟨_, hj₁⟩ := hW.exists_isEmbedded (i + 1)
  obtain ⟨_, hj₂⟩ := hW.exists_isEmbedded (i + 1 + 1)
  rw [between_eq_between (h1 h2) (b' := i + 1 + 1) (by ring)] at hj₁
  rw [between_eq_between (h1 (h1 h2)) (b' := i + 3) (by ring)] at hj₂
  obtain ⟨X, _, hX, hX'⟩ := exists_hasFormIndex_add le_rfl le_rfl (by linarith)
    (isNeckAt_neck _ h2) (isNeckAt_neck _ (h1 h2).symm) (isNeckAt_neck _ (h1 (h1 h2)).symm)
    (hF _) (hF _) (hF _) hj₀ hj₁ (hk _) (hk _)
  have h3 := exists_hasFormIndex_add (by linarith) (by linarith) le_rfl (isNeckAt_neck _ h2)
    (isNeckAt_neck _ (h1 (h1 h2)).symm)
    (isNeckAt_neck _ ((h1 (h1 (h1 h2))).trans (by ring_nf)).symm)
    (hF _) (hF _) (hF _) hX hj₂ hX' (hk _)
  have h4 : ∀ i : Fin 3, i + 1 + 1 + 1 = i := by decide
  have h5 : k i + k (i + 1) + k (i + 1 + 1) = ∑ i, k i := by
    rw [Fin.sum_univ_three]
    fin_cases i <;> simp <;> ring
  rwa [h5, h4 i] at h3

end IsTriangle

end FurtherProofs.InstantonKnot
