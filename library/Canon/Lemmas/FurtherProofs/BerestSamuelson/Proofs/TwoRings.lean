/-
Two rings at a strand across a thickened annulus.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.AnnularRing
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.AnnularStrand

/-!
# Two rings at a strand

In a thickened annulus two rings at different positions may pass over or under a strand. The classes
of the four links with the strand alone, with both rings above it, with one ring on each side and
with both rings below it satisfy a linear relation in the skein module.

## Main results

* `Canon.Skein.IsAnnularChart.mk_ring`: a ring at a strand over a graph.
* `Canon.Skein.IsAnnularChart.mk_two_rings`: two rings at a strand.

Route: the ring at a strand is resolved twice, each time in a narrow part of the annulus. Every link
with two rings becomes a combination of the links whose strand runs round the annulus twice, twice
backwards, or first forwards and then backwards. The last two kinds are isotopic to the straight
strand, and the relation is an identity of the coefficients.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Canon.Skein.IsAnnularChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {R : Type*} [CommRing R] {o : ManifoldOrientation I M} {P : EuclideanSpace ℝ (Fin 3) → M}

/-- **A ring at a strand** over a graph: the relation depends on the sign of the height. -/
theorem mk_ring (hP : IsAnnularChart o P) (A : Rˣ) {K : Set (TangentBundle I M)} {t : ℝ}
    (ht : |t| ≤ 3 / 4)
    (hK : Disjoint (Bundle.TotalSpace.proj '' K) (P '' {q | |q 1 - t| < 1 / 4 ∧ |q 2| < 1}))
    {η f : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (h₀ : ∀ s ≤ -(1 / 2), η s = 0)
    (h₁ : ∀ s, 1 / 2 ≤ s → η s = 1) (hf : ∀ s, |s - t| < 1 / 4 → ∃ k : ℤ, f s = k) {a b h : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) {u : Rˣ}
    (hu : h ∈ Ioo (0 : ℝ) 1 ∧ u = A ∨ h ∈ Ioo (-1 : ℝ) 0 ∧ u = A⁻¹) {L L₁ L₂ : FramedLink I M}
    (hL : L.support = K ∪ annularStrand I P a f ∪ annularRing I P b t h)
    (hL₁ : L₁.support = K ∪ annularStrand I P a fun s => f s + η (4 * (s - t)))
    (hL₂ : L₂.support = K ∪ annularStrand I P a fun s => f s - η (4 * (s - t))) :
    SkeinModule.mk o R A L =
      (u : R) • SkeinModule.mk o R A L₁ + (↑u⁻¹ : R) • SkeinModule.mk o R A L₂ := by
  have hη' : ∀ s, 1 / 4 ≤ |s - t| → ∃ k : ℤ, η (4 * (s - t)) = k := fun s hs => by
    rcases le_abs.1 hs with hs | hs
    · exact ⟨1, by rw [h₁ _ (by linarith), Int.cast_one]⟩
    · exact ⟨0, by rw [h₀ _ (by linarith), Int.cast_zero]⟩
  rw [hP.annularStrand_eq ht (f := f) (ξ := 0)
    (fun s hs => (hf s hs).imp fun k hk => by simp [hk]) fun s _ => ⟨0, by simp⟩] at hL
  rw [hP.annularStrand_eq ht (f := f) (ξ := η)
    (fun s hs => (hf s hs).imp fun k hk => by rw [hk, add_comm])
    fun s hs => (hη' s hs).imp fun k hk => by rw [hk], ← union_assoc] at hL₁
  rw [hP.annularStrand_eq ht (f := f) (ξ := -η)
    (fun s hs => (hf s hs).imp fun k hk => by rw [hk, Pi.neg_apply]; ring)
    fun s hs => by
      obtain ⟨k, hk⟩ := hη' s hs
      exact ⟨-k, by rw [hk]; push_cast; ring⟩, ← union_assoc] at hL₂
  have hr : annularRing I P b t h = annularRing I (P ∘ narrowing t) b 0 h :=
    congrArg range (funext fun x => ((hP.annularPoint_narrow t b x 0 h).trans
      (by rw [zero_div, add_zero]; rfl)).symm)
  have hlt : ∀ q : EuclideanSpace ℝ (Fin 3), |q 1| < 1 → |t + q 1 / 4 - t| < 1 / 4 := fun q hq => by
    rw [add_sub_cancel_left, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  rw [hr, ← union_assoc] at hL
  have hC : Disjoint (Bundle.TotalSpace.proj '' (K ∪
      (fun s => annularPoint I P a (f s) s 0) '' (Ioo (-1) 1 \ {s | |s - t| < 1 / 4})))
      (P ∘ narrowing t '' {q | |q 1| < 1 ∧ |q 2| < 1}) := by
    rw [image_union, disjoint_union_left]
    refine ⟨hK.mono_right ?_, disjoint_left.2 ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨narrowing t q, ⟨hlt q hq.1, hq.2⟩, rfl⟩
    · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩ ⟨q, hq, h⟩
      have h1 : t + q 1 / 4 = s := (hP.eq_of_apply_eq h).1
      exact hs.2 (h1 ▸ hlt q hq.1)
  rcases hu with ⟨hh, rfl⟩ | ⟨hh, rfl⟩
  · exact (hP.comp_narrow t).mk_ring_above u hC hη h₀ h₁ ha hb hh hL hL₁ hL₂
  · rw [inv_inv]
    exact (hP.comp_narrow t).mk_ring_below A hC hη h₀ h₁ ha hb hh hL hL₁ hL₂

/-- **Two rings at a strand.** -/
theorem mk_two_rings (hP : IsAnnularChart o P) (A : Rˣ)
    {C : Set (TangentBundle I M)}
    (hC : Disjoint (Bundle.TotalSpace.proj '' C) (P '' {q | |q 1| < 1 ∧ |q 2| < 1}))
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {L L₁ L₂ L₃ : FramedLink I M}
    (hL : L.support = C ∪ annularStrand I P a 0)
    (hL₁ : L₁.support = L.support ∪ annularRing I P b (-(1 / 2)) (1 / 2) ∪
      annularRing I P b (1 / 2) (1 / 2))
    (hL₂ : L₂.support = L.support ∪ annularRing I P b (-(1 / 2)) (1 / 2) ∪
      annularRing I P b (1 / 2) (-(1 / 2)))
    (hL₃ : L₃.support = L.support ∪ annularRing I P b (-(1 / 2)) (-(1 / 2)) ∪
      annularRing I P b (1 / 2) (-(1 / 2))) :
    SkeinModule.mk o R A L₁ - ((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • SkeinModule.mk o R A L₂ +
        SkeinModule.mk o R A L₃ + ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ 2 • SkeinModule.mk o R A L =
      0 := by
  -- the strands that run round the annulus near the two rings
  let η : ℝ → ℝ := fun s => Real.smoothTransition (s + 1 / 2)
  have hη : ContDiff ℝ ∞ η := Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  have h₀ : ∀ s ≤ -(1 / 2), η s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h₁ : ∀ s, 1 / 2 ≤ s → η s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by linarith)
  let F : ℤ → ℤ → ℝ → ℝ := fun i j s => i * η (4 * (s - -(1 / 2))) + j * η (4 * (s - 1 / 2))
  have hF : ∀ i j, ContDiff ℝ ∞ (F i j) := fun i j =>
    (contDiff_const.mul (hη.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))).add
      (contDiff_const.mul (hη.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  have hF₀ : ∀ i j, ∀ s ≤ -(5 / 8), F i j s = 0 := fun i j s hs => by
    simp only [F]
    rw [h₀ _ (by linarith), h₀ _ (by linarith), mul_zero, mul_zero, add_zero]
  have hF₁ : ∀ i j, ∀ s, 5 / 8 ≤ s → F i j s = (i + j : ℤ) := fun i j s hs => by
    simp only [F]
    rw [h₁ _ (by linarith), h₁ _ (by linarith), mul_one, mul_one, Int.cast_add]
  have hL0 : L.support = C ∪ annularStrand I P a (F 0 0) := by
    rw [hL]
    congr 2
    funext s
    simp [F]
  choose K hK using fun i j => hP.exists_support_eq hC ha hL (hF i j) fun s hs => by
    rcases le_abs.1 hs with hs | hs
    · exact ⟨_, hF₁ i j s (by linarith)⟩
    · exact ⟨0, by rw [hF₀ i j s (by linarith), Int.cast_zero]⟩
  have hCt : ∀ t : ℝ, |t| ≤ 3 / 4 →
      Disjoint (Bundle.TotalSpace.proj '' C) (P '' {q | |q 1 - t| < 1 / 4 ∧ |q 2| < 1}) := by
    refine fun t ht => hC.mono_right (image_mono ?_)
    rintro q ⟨h1, h2⟩
    have h1 := abs_lt.1 h1
    have ht := abs_le.1 ht
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, h2⟩
  have h3 : |(1 / 2 : ℝ)| ≤ 3 / 4 := by norm_num [abs_of_pos]
  have h4 : |(-(1 / 2) : ℝ)| ≤ 3 / 4 := by rwa [abs_neg]
  have key : ∀ {X : FramedLink I M} {h h' : ℝ} {u v : Rˣ},
      (h ∈ Ioo (0 : ℝ) 1 ∧ u = A ∨ h ∈ Ioo (-1 : ℝ) 0 ∧ u = A⁻¹) →
      (h' ∈ Ioo (0 : ℝ) 1 ∧ v = A ∨ h' ∈ Ioo (-1 : ℝ) 0 ∧ v = A⁻¹) →
      X.support = L.support ∪ annularRing I P b (-(1 / 2)) h ∪ annularRing I P b (1 / 2) h' →
      SkeinModule.mk o R A X =
        (u : R) • ((v : R) • SkeinModule.mk o R A (K 1 1) +
          (↑v⁻¹ : R) • SkeinModule.mk o R A (K 1 (-1))) +
        (↑u⁻¹ : R) • ((v : R) • SkeinModule.mk o R A (K (-1) 1) +
          (↑v⁻¹ : R) • SkeinModule.mk o R A (K (-1) (-1))) := by
    intro X h h' u v hu hv hX
    have hh : |h'| < 1 ∧ h' ≠ 0 := by
      rcases hv with ⟨h, -⟩ | ⟨h, -⟩
      · exact ⟨abs_lt.2 ⟨by linarith [h.1], h.2⟩, h.1.ne'⟩
      · exact ⟨abs_lt.2 ⟨h.1, by linarith [h.2]⟩, h.2.ne⟩
    have hring : ∀ x : ℝ, P !₂[x, 1 / 2, h'] ∈ P '' {q | |q 1| < 1 ∧ |q 2| < 1} := fun x =>
      ⟨_, ⟨by norm_num [abs_of_pos], hh.1⟩, rfl⟩
    choose Y hY using fun i => hP.exists_support_union_ring (L := K i 0) (t := 1 / 2) (h := h') hb
      fun x hx => by
        rw [FramedLink.image, hK, image_union] at hx
        rcases hx with hx | ⟨_, ⟨s, hs, rfl⟩, hs'⟩
        · exact disjoint_left.1 hC hx (hring x)
        · exact hh.2 (hP.eq_of_apply_eq hs').2.symm
    have hY' : ∀ i, SkeinModule.mk o R A (Y i) = (v : R) • SkeinModule.mk o R A (K i 1) +
        (↑v⁻¹ : R) • SkeinModule.mk o R A (K i (-1)) := fun i => by
      refine hP.mk_ring A (K := C) (t := 1 / 2) (f := F i 0) h3 (hCt _ h3) hη h₀ h₁
        (fun s hs => ⟨i, ?_⟩) ha hb hv (by rw [hY, hK]) ?_ ?_
      · have := abs_lt.1 hs
        simp only [F]
        rw [h₁ (4 * (s - -(1 / 2))) (by linarith)]
        simp
      all_goals
        rw [hK]
        congr 2
        funext s
        simp [F, sub_eq_add_neg]
    rw [← hY', ← hY']
    refine hP.mk_ring A (K := C ∪ annularRing I P b (1 / 2) h') (t := -(1 / 2)) (f := F 0 0)
      h4 ?_ hη h₀ h₁ (fun s hs => ⟨0, by simp [F]⟩) ha hb hu ?_ ?_ ?_
    · rw [image_union, disjoint_union_left]
      refine ⟨hCt _ h4, disjoint_left.2 ?_⟩
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩ ⟨q, hq, h⟩
      have h1 : q 1 = 1 / 2 := (hP.eq_of_apply_eq h).1
      have := abs_lt.1 hq.1
      linarith
    · rw [hX, hL0]
      ac_rfl
    all_goals
      rw [hY, hK, union_right_comm]
      congr 2
      funext s
      simp [F, sub_eq_add_neg]
  have hiso : ∀ i : ℤ, SkeinModule.mk o R A (K i (-i)) = SkeinModule.mk o R A L := fun i =>
    (SkeinModule.mk_eq_mk_of_isIsotopic (hP.isIsotopic hC ha hL (hF i (-i)) (fun s hs => by
      rcases le_abs.1 hs with hs | hs
      · rw [hF₁ i (-i) s (by linarith), add_neg_cancel, Int.cast_zero]
      · exact hF₀ i (-i) s (by linarith)) (hK i (-i)))).symm
  have h2 : SkeinModule.mk o R A (K (-1) 1) = SkeinModule.mk o R A L := hiso (-1)
  rw [key (.inl ⟨by norm_num, rfl⟩) (.inl ⟨by norm_num, rfl⟩) hL₁,
    key (.inl ⟨by norm_num, rfl⟩) (.inr ⟨by norm_num, rfl⟩) hL₂,
    key (.inr ⟨by norm_num, rfl⟩) (.inr ⟨by norm_num, rfl⟩) hL₃, hiso 1, h2, inv_inv]
  have hA : (A : R) * ↑A⁻¹ = 1 := A.mul_inv
  generalize (A : R) = x at *
  generalize (↑A⁻¹ : R) = y at *
  match_scalars
  · linear_combination (-x ^ 2 - y ^ 2) * hA
  · linear_combination (-4 * x * y) * hA
  · linear_combination (-x ^ 2 - y ^ 2) * hA

end Canon.Skein.IsAnnularChart
