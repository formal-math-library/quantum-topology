/-
Coherent orientations for other signs of the generators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.OfficialSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.SignSystem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.Official
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Multiple

/-!
# Other signs of the generators

Let each critical class have a sign.  If the orientations for each choice of limits are multiplied
by the signs of the limits, they remain coherent, when the same is done on the cylinders.

## Main definitions

* `FurtherProofs.InstantonKnot.SliceDatum.twist σ o`: the new orientations on a cylinder.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.SignSystem.twist`: the new orientations for
  all families.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsCoherent.twist`
* `FurtherProofs.InstantonKnot.FloerSlice.HasOfficialSigns.twist`: the official signs in odd
  dimensions get the other sign.
-/

open scoped Manifold ContDiff
open Set Function Manifold InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The orientations of both halves are multiplied by signs. -/
theorem Orientation.IsGlued.smul {ι : Type*} {E F Z : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, TopologicalSpace (Z i)] {D : ∀ i, Z i → E i →L[ℝ] F i} {E₁ F₁ Z₁ E₂ F₂ Z₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [TopologicalSpace Z₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂] [TopologicalSpace Z₂] {D₁ : Z₁ → E₁ →L[ℝ] F₁} {D₂ : Z₂ → E₂ →L[ℝ] F₂}
    {l : Filter ι} {P : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)} {χ : ι → Z₁ → Z₂ → ℤ}
    {o : ∀ i, Orientation (D i)} {o₁ : Orientation D₁} {o₂ : Orientation D₂}
    (h : IsGlued l P χ o o₁ o₂) {e e₁ e₂ : ℤˣ} (he : e₁ * e₂ = e) :
    IsGlued l P χ (fun i => e • o i) (e₁ • o₁) (e₂ • o₂) := by
  intro z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ hS₁ hS₂
  obtain ⟨ε, hε, h⟩ := h z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ hS₁ hS₂
  refine ⟨ε, hε, h.mono fun i hi z hz => ?_⟩
  rw [smul_sign, smul_sign, smul_sign, hi z hz, ← he, Units.val_mul]
  ring

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}

/-- The orientations on a cylinder, multiplied by the signs of the limits. -/
def SliceDatum.twist {N : SliceDatum J} (σ : N.CriticalClass → ℤˣ) (o : N.Signs) : N.Signs :=
  fun x => (σ (x (.inl 0)) * σ (x (.inr 0))) • o x

namespace QuaternionBundle.Ends

variable {κ : Type*} [Fintype κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {r : κ → ℕ}
  {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}

/-- **Coherent orientations for other signs of the critical classes.** -/
theorem IsCoherent.twist {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}
    {o : ∀ x, P.Signs (W.withLimits x)} (h : W.IsCoherent r d o₀ P o)
    (σ : ∀ k, (N k).CriticalClass → ℤˣ) :
    W.IsCoherent r d (fun k => SliceDatum.twist (σ k) (o₀ k)) P
      fun x => (∏ k, σ k (x k)) • o x := by
  classical
  have h1 (B : ∀ k, {B // (N k).term.IsCritical B}) (k : κ) (C : {B // (N k).term.IsCritical B}) :
      σ k ⟦C⟧ * σ k ⟦B k⟧ * ∏ j, σ j ⟦B j⟧ = ∏ j, σ j ⟦update B k C j⟧ := by
    have h2 : (fun j => σ j ⟦update B k C j⟧) = update (fun j => σ j ⟦B j⟧) k (σ k ⟦C⟧) :=
      funext fun j => apply_update (fun j B => σ j ⟦B⟧) B k C j
    rw [h2, Finset.prod_update_of_mem (Finset.mem_univ k),
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ k) fun j => σ j ⟦B j⟧,
      mul_assoc, ← mul_assoc (σ k ⟦B k⟧), Int.units_mul_self, one_mul]
  refine ⟨fun x g z z' hz hz' p q L hL hL' => congrArg (fun a : ℤ => (∏ k, σ k (x k) : ℤˣ) * a)
    (h.isInvariant x g z z' hz hz' hL hL'), fun l B k C hk => ?_, fun l B k C hk => ?_⟩
  · obtain ⟨U, hU, h2⟩ := h.incoming l B C hk
    exact ⟨U, hU, h2.smul ((mul_comm _ _).trans (h1 B k C))⟩
  · obtain ⟨U, hU, h2⟩ := h.outgoing l B C hk
    exact ⟨U, hU, h2.smul ((congrArg (· * _) (mul_comm _ _)).trans (h1 B k C))⟩

/-- Coherent orientations for all families, for other signs of the critical classes. -/
def SignSystem.twist {Q : Perturbation F} (S : W.SignSystem Q r d o₀)
    (σ : ∀ k, (N k).CriticalClass → ℤˣ) :
    W.SignSystem Q r d fun k => SliceDatum.twist (σ k) (o₀ k) where
  signs hP x := (∏ k, σ k (x k)) • S.signs hP x
  isCoherent hP := (S.isCoherent hP).twist σ
  sign_eq hP hP' _ _ h x _ hA _ _ L := congrArg (fun a : ℤ => (∏ k, σ k (x k) : ℤˣ) * a)
    (S.sign_eq hP hP' h x hA L)

end QuaternionBundle.Ends

theorem SliceDatum.IsCoherent.twist {N : SliceDatum J} {d : N.CriticalClass → ZMod 2} {o : N.Signs}
    (h : N.IsCoherent d o) (σ : N.CriticalClass → ℤˣ) : N.IsCoherent d (SliceDatum.twist σ o) := by
  have h1 := QuaternionBundle.Ends.IsCoherent.twist h fun | .inl _ => σ | .inr _ => σ
  rw [IsCoherent]
  convert h1 using 2 with k x
  · rcases k with k | k <;> rfl
  · simp only [Fintype.prod_sum_type, Fin.prod_univ_one]
    rfl

/-- **Official signs** with the other sign in odd dimensions. -/
theorem FloerSlice.HasOfficialSigns.twist {N : FloerSlice} {η : ℤ} {d : OrientationData N.data}
    {o : N.datum.Signs} (h : N.HasOfficialSigns η d o) (hd : d.IsParity N.parity) :
    N.HasOfficialSigns (-η) d (SliceDatum.twist (N := N.datum) (fun s => (-1) ^ N.degree s) o) := by
  refine ⟨h.isOnBundle, ?_⟩
  intro s t k a ha ha' b J hJ S hS hS' hSJ hdet
  have h1 : N.degree t = N.degree s + (k : ℤ) :=
    OrientationData.IsParity.eq_add N.marked.isTransverseCurve hd ⟨_, ha⟩
  have h2 (σ : ℤ) :
      η ^ k * σ = (-η) ^ k * (((-1 : ℤˣ) ^ N.degree s * (-1) ^ N.degree t : ℤˣ) * σ) := by
    rw [← uzpow_add, h1, ← add_assoc, CharTwo.add_self_eq_zero, zero_add, Int.cast_natCast,
      uzpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ← mul_assoc, ← mul_pow,
      mul_neg_one, neg_neg]
  have h3 := h.isFrameSign ha ha' hJ hS hS' hSJ hdet
  rw [h2] at h3
  exact h3

end FurtherProofs.InstantonKnot
