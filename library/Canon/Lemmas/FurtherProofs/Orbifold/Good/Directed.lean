/-
Perturbations which are changed in given directions and make all solutions of small dimension
regular.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Good.DirectionLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Good.GenericDirections
import Canon.Lemmas.FurtherProofs.Orbifold.Window.Induction

/-!
# Perturbations in given directions

Perturbations of the equations on countably many bundles are changed in directions which together
detect all obstructions.  If sequences of solutions of small dimension have limits, there are
changes which make all solutions of dimension at most one regular, on all bundles at once.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreDirections.exists_forall_isOntoWith_empty`
-/

open scoped Topology
open Set Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] {κ : Type*} [Finite κ] {ε : κ → ℝ} {ι : Type} [Countable ι]
  {N : ι → κ → SliceDatum J} {K : ι → Set M} {T : ι → MetricFrame I M 4}
  {F : ∀ i, QuaternionBundle (T i)} {W : ∀ i, (F i).Ends (N i) ε} {𝒟 : Type}
  {R : ∀ i, 𝒟 → Perturbation (F i)} {Q : (𝒟 →₀ ℝ) → ∀ i, Perturbation (F i)}

/-- **Regular solutions of small dimension on countably many bundles at once.**  The perturbations
`Q π` are changed in the directions `R i D`, which together detect all obstructions.  Sequences of
solutions for perturbations which tend to `Q π` do not lose energy off the ends and live on one
bundle, if the solutions for `Q π` of smaller dimension are regular.  Then a perturbation with the
open property `p` makes the solutions of dimension at most one regular. -/
theorem QuaternionBundle.Ends.AreDirections.exists_forall_isOntoWith_empty
    (hR : ∀ i, (W i).AreDirections (K i) (R i)) (hRs : ∀ i D, (R i D).IsSmoothTerm)
    (hRb : ∀ i D, (R i D).HasSmoothBounds) (hN : ∀ i k, (N i k).IsMorse)
    (hN' : ∀ i k s t, (((N i k).family Unit).problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ (N i k).cylinder.between (fun _ => s) fun _ => t} 1)
    (hM : ∀ i, ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < (W i).time y)
    (hQs : ∀ π i, (Q π i).IsSmoothTerm)
    (hQc : ∀ π i, ((Q π i).family Unit).IsCylindricalAfter (W i) 0)
    (hQ : ∀ π c i A, (F i).IsConnection A →
      (Q (π + c) i).toFun A = (Q π i).toFun A + c.sum fun D r => r • (R i D).toFun A)
    {p : (𝒟 →₀ ℝ) → Prop} (h0 : p 0)
    (hp : ∀ π, p π → ∀ S : Finset 𝒟, ∃ δ > 0, ∀ c : 𝒟 →₀ ℝ, c.support ⊆ S → (∀ D, |c D| < δ) →
      p (π + c)) {j₀ : ℤ} (hj₀ : ∀ i, (W i).solutionsUpTo (Q 0 i) j₀ = ∅)
    (hd : ∀ π, p π → ∀ i, ∀ A ∈ (W i).solutionsUpTo (Q π i) 1, (Q π i).IsOntoWith (range (R i)) A)
    {S₀ : Finset 𝒟} (hL : ∀ π, p π → ∀ j, j₀ < j → j ≤ 1 →
      (∀ i, ∀ A ∈ (W i).solutionsUpTo (Q π i) (j - 1), (Q π i).IsOntoWith ∅ A) → ∀ S, S₀ ⊆ S →
        (∃ ν : ℕ, S.card + j < ν ∧ ∀ i,
          (((hR i).comp ((↑) : S → 𝒟)).family (Q π i)).HasInnerLimits (W i) {0} ν) ∧
        ∀ {α : Type} (l : Ultrafilter α) {ρ : α → ℝ} {c : α → 𝒟 →₀ ℝ} {i : α → ι}
          {A : α → M → FormSpace}, Tendsto ρ l atTop → (∀ n, (c n).support ⊆ S) →
            (∀ D, Tendsto (fun n => c n D) l (𝓝 0)) →
              (∀ n, A n ∈ (W (i n)).solutionsUpTo (Q (π + c n) (i n)) j) →
                ∃ i₀, ∀ᶠ n in l, i n = i₀) :
    ∃ π, p π ∧ ∀ i, ∀ A ∈ (W i).solutionsUpTo (Q π i) 1, (Q π i).IsOntoWith ∅ A := by
  classical
  have (i : ι) (k : κ) := (hN i k).connectedSpace
  have hN₁ (i : ι) (k : κ) := (hN i k).isRegular
  have hQa (π : 𝒟 →₀ ℝ) (i : ι) := (hQc π i).isCylindrical.isAdapted
  have hsol {π : 𝒟 →₀ ℝ} {i : ι} {j : ℤ} {A : M → FormSpace}
      (hA : A ∈ (W i).solutionsUpTo (Q π i) j) : (F i).theory.IsField A ∧
        (F i).IsSolution (Q π i).toFun A ∧ ∃ x, A ∈ (W i).withLimits x := by
    obtain ⟨x, d, -, h1, h2⟩ := hA
    exact ⟨h1.isField, (Perturbation.equation_problem_eq_zero_iff h1.isField.1).1
      h1.equation_eq_zero, x, h2.1⟩
  have hsum {c : 𝒟 →₀ ℝ} {S : Finset 𝒟} (hc : c.support ⊆ S) (i : ι) (A : M → FormSpace) :
      (c.sum fun D r => r • (R i D).toFun A) = ∑ D ∈ S, c D • (R i D).toFun A :=
    Finsupp.sum_of_support_subset _ hc _ fun D _ => zero_smul ℝ _
  suffices h : ∃ π, p π ∧ ∀ x ∈ {x : ι × (M → FormSpace) | x.2 ∈ (W x.1).solutionsUpTo (Q π x.1) 1},
      (Q π x.1).IsOntoWith (R x.1 '' (∅ : Finset 𝒟)) x.2 by
    obtain ⟨π, hπ, h⟩ := h
    exact ⟨π, hπ, fun i A hA => by simpa using h (i, A) hA⟩
  refine exists_forall_of_limits (S₀ := S₀) (j₀ := j₀) (j₁ := 1)
    (s := fun π j => {x : ι × (M → FormSpace) | x.2 ∈ (W x.1).solutionsUpTo (Q π x.1) j})
    (o := fun π S x => (Q π x.1).IsOntoWith (R x.1 '' S) x.2) h0 hp
    (fun π j j' hj x ⟨y, d, hd, h⟩ => ⟨y, d, hd.trans hj, h⟩)
    (eq_empty_of_forall_notMem fun x (hx : x.2 ∈ (W x.1).solutionsUpTo (Q 0 x.1) j₀) =>
      notMem_empty _ (hj₀ x.1 ▸ hx))
    (fun π x S S' hS h hA hb C hC p hp h𝓢 => h hA hb hC p hp fun R hR =>
      h𝓢 R (image_mono (Finset.coe_subset.2 hS) hR))
    (fun π hπ x hx => ?_) (fun π hπ S δ hδ => ?_)
    fun π hπ j hj₀ hj hx' S hS α l ρ c x hρ hcS hc hxc => ?_
  · -- finitely many directions suffice at one solution
    obtain ⟨hA, hs, y, hy⟩ := hsol hx
    obtain ⟨𝓣, h𝓣, hfin, h⟩ := (W x.1).exists_finite_isOntoWith (hN₁ x.1) (hQa π x.1) (by
      rintro _ ⟨D, rfl⟩
      exact ⟨K x.1, (hR x.1).isCompact, (hR x.1).support_subset D⟩) hA hs hy (hd π hπ x.1 x.2 hx)
    rw [← hfin.coe_toFinset, ← image_univ, Finset.subset_set_image_iff] at h𝓣
    obtain ⟨S, -, hS⟩ := h𝓣
    exact ⟨S, by rwa [← Finset.coe_image, hS, hfin.coe_toFinset]⟩
  · -- generic coefficients
    obtain ⟨b, hb, hbo⟩ := QuaternionBundle.Ends.AreDirections.exists_isOntoWith_empty
      (fun i => (hR i).comp ((↑) : S → 𝒟)) (fun i D => hRs i D) (fun i D => hRb i D) hN₁ hM (hQs π)
      (hQa π) (V := {b | ∀ D, |b D| < δ}) (eventually_all.2 fun D =>
        (continuous_apply D).abs.continuousAt.eventually_lt continuousAt_const (by simpa using hδ))
    set c : 𝒟 →₀ ℝ := Finsupp.onFinset S (fun D => if h : D ∈ S then b ⟨D, h⟩ else 0) fun D hD =>
      by_contra fun h => hD (dif_neg h)
    have hc (D : S) : c D = b D := dif_pos D.2
    have hcS : c.support ⊆ S := Finsupp.support_onFinset_subset
    refine ⟨c, hcS, fun D => ?_, fun x hx h => ?_⟩
    · by_cases hD : D ∈ S
      · exact (congrArg abs (hc ⟨D, hD⟩)).trans_lt (hb _)
      · rwa [Finsupp.notMem_support_iff.1 fun h => hD (hcS h), abs_zero]
    · obtain ⟨hA, hs, hy⟩ := hsol hx
      rw [Finset.coe_empty, image_empty]
      refine hbo x.1 _ (fun A hA => ?_) x.2 hA hs hy (image_eq_range (R x.1) S ▸ h)
      rw [hQ π c x.1 A hA, hsum hcS, ← Finset.sum_coe_sort]
      simp only [hc]
  · -- limits
    have hx₀ (i : ι) (A : M → FormSpace) (hA : A ∈ (W i).solutionsUpTo (Q π i) (j - 1)) :
        (Q π i).IsOntoWith ∅ A := by simpa using hx' (i, A) hA
    obtain ⟨⟨ν, hν, hin⟩, hone⟩ := hL π hπ j hj₀ hj hx₀ S hS
    obtain ⟨i₀, hi₀⟩ := hone l hρ hcS hc hxc
    let l' : Ultrafilter {n // (x n).1 = i₀} :=
      l.comap Subtype.val_injective (Subtype.range_val ▸ hi₀)
    have hl' : Tendsto (fun n : {n // (x n).1 = i₀} => n.1) l' l := by
      rw [Ultrafilter.coe_comap]
      exact tendsto_comap
    obtain ⟨B, hB, h⟩ := (hR i₀).exists_limit (hN i₀) (hN' i₀) (hM i₀) (hQc π i₀) hj
      (hx₀ i₀) hν (hin i₀) (hρ.comp hl')
      (c := fun n => c n) (tendsto_pi_nhds.2 fun D => (hc D).comp hl')
      (fun n A hA => (hQ π (c n) i₀ A hA).trans (congrArg _ (hsum (hcS n) i₀ A)))
      (A := fun n => (x n).2) fun n => by
        have h1 : (x n).2 ∈ (W (x n).1).solutionsUpTo (Q (π + c n) (x n).1) j := hxc n
        rwa [n.2] at h1
    refine ⟨(i₀, B), hB, fun T hT hTo => ?_⟩
    have h1 := h T hT hTo
    rw [Ultrafilter.coe_comap, eventually_comap] at h1
    filter_upwards [h1, hi₀] with n h1 h2
    have h3 : (Q (π + c n) i₀).IsOntoWith (R i₀ '' T) (x n).2 := h1 ⟨n, h2⟩ rfl
    rwa [← h2] at h3

end FurtherProofs.Orbifold
