/-
Excision for the double of the complement of a fibre.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.Directions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.DoubleGluing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.OddSurfaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Weights

/-!
# Excision for doubles

The double of the complement of a fibre is made of two copies of the manifold, cut along the fibre
and glued crosswise.  A closed curve that is straight next to the fibre gives one in the double, to
which any closed curve in the second copy can be added.

## Main results

* `FurtherProofs.InstantonKnot.exists_excision_double`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.InstantonKnot

open PropertyP InstantonFloer.Admissible

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {E : N → ℂ} {J : S × ℝ → N} {ρ r δ : ℝ} {w : Set N} {n : ℕ}
  {c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯} {g : ℕ} {F : Set S}

/-- The map of a collar is dual to it, with any parameter. -/
theorem isDual_of_isCollar (hJ : IsCollar E J ρ) (hE : IsCircleMap E) (hρ : ρ < Real.pi)
    {l : ℝ → ℝ} (hl : StrictMono l) (h0 : l 0 = 0) (h1 : ∀ t, |l t| < ρ) :
    IsDual E fun p => J (p.1, l p.2) := by
  have him : ∀ s t, (E (J (s, l t))).im = Real.sin (l t) := fun s t => by
    rw [hJ.apply_eq s _ (abs_lt.1 (h1 t)), exp_ofReal_mul_I_im]
  refine ⟨hE.contMDiff.continuous, hE.norm_eq_one, fun y => (hJ.eq_one_iff y).trans
    (show _ ↔ ∃ s, J (s, l 0) = y by rw [h0]), fun s => ?_, fun s => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [him]
    exact Real.sin_pos_of_pos_of_lt_pi (h0 ▸ hl ht) ((abs_lt.1 (h1 t)).2.trans hρ)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [him]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (h0 ▸ hl ht) (by linarith [(abs_lt.1 (h1 t)).1])

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace S]

/-- A curve that is straight in a collar is odd on the fibre if it consists of an odd number of
lines. -/
theorem IsCircles.isOddSurface_of_isCollar [T1Space S] (hc : IsCircles w c) (hE : IsCircleMap E)
    (hJ : IsCollar E J ρ) (hg : Surface.IsOfType S g 0 0) (hF : F.Finite) (hodd : Odd F.ncard)
    (hδ : 0 < δ) (hw : ∀ t, |t| < δ → ∀ s, J (s, t) ∈ w ↔ s ∈ F) : IsOddSurface w E g := by
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.2 hJ.pos, hJ.pos⟩
  obtain ⟨h1, h2⟩ := hc.isTransverseCurve_of_isCollar hE hJ hF hδ hw
  refine isOddSurface_of_collar (u := J) (m := id) hE (fun s => hJ.contMDiff.contMDiffAt)
    (fun s s' h => congrArg Prod.fst (hJ.injOn ⟨mem_univ _, h0⟩ ⟨mem_univ _, h0⟩ h)) hJ.eq_one_iff
    (hasDerivAt_id _) one_ne_zero (fun s => ?_) hg h1 (h2 ▸ hodd)
  filter_upwards [continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds h0)] with p hp
  exact hJ.apply_eq p.1 p.2 hp

variable [CompactSpace N] [ConnectedSpace N] [IsManifold (𝓡 2) ∞ S] [T2Space S] [Nonempty S]

/-- **Excision for the double of the complement of a fibre.** -/
theorem exists_excision_double (hc : IsCircles w c) (hE : IsCircleMap E) (hJ : IsCollar E J ρ)
    (hρ : ρ < Real.pi) (o : Manifold.Orientation (𝓡 3) N) (H : IsFold 3 E r)
    [ConnectedSpace H.Double] (hr : Real.pi - r < δ) (hδ : δ < ρ) (hg : Surface.IsOfType S g 0 0)
    (hF : F.Finite) (hodd : Odd F.ncard) (hw : ∀ t, |t| < δ → ∀ s, J (s, t) ∈ w ↔ s ∈ F) :
    ∃ (o' : Manifold.Orientation (𝓡 3) H.Double) (Ψ : N ⊕ N ≃ H.Double),
      (∀ y, δ ≤ |arg (E y)| → H.proj (Ψ (.inl y)) = y ∧ H.proj (Ψ (.inr y)) = y) ∧
      (∀ y, E y ≠ 1 → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun x => Ψ (.inr x)) y) ∧
      ∀ {β : Set N} {m : ℕ} {b : Fin m → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯}, IsCircles β b →
        Disjoint w β → (∀ y ∈ β, δ ≤ |arg (E y)|) → ∃ (h₁ : IsOddSurface w E g)
          (h₂ : IsOddSurface (w ∪ β) (fun y => conj (E y)) g)
          (h : IsOddSurface (Ψ '' (Sum.inl '' w ∪ Sum.inr '' (w ∪ β))) (fun y => -I * H.angle y) g)
          (X : Excision (h₁.marked o) (h₂.marked (-o)) (h.marked o')), X.genus = g ∧
            X.dualLeft = E ∧ (X.dualRight = fun y => conj (E y)) ∧
              X.dual = fun y => -I * H.angle y := by
  obtain ⟨o', l, ψ, v₁, v₂, Ψ, hl, hl0, hlδ, hΨ, hd, hψ, hψ', hψv, hproj⟩ :=
    exists_isCrossGluing_double hJ hρ o H hr hδ
  have hδ0 : 0 < δ := (abs_nonneg _).trans_lt (hlδ 0)
  have hmid : ∀ y, E y ≠ 1 → ∀ t, t = 0 → y ∉ range fun s => J (s, t) := fun y hy t ht => by
    rintro ⟨s, rfl⟩
    exact hy ((hJ.eq_one_iff _).2 ⟨s, by rw [ht]⟩)
  have hl0' : -l 0 = 0 := by rw [hl0, neg_zero]
  refine ⟨o', Ψ, hproj, fun y hy => hΨ.isLocalDiffeomorphAt_inr y (hmid y hy _ hl0'),
    fun {β m b} hb hwβ hβ => ?_⟩
  have hβJ : ∀ s t, |t| < δ → J (s, t) ∉ β := fun s t ht h => by
    have h1 := hβ _ h
    rw [hJ.arg_apply hρ.le s (abs_lt.1 (ht.trans hδ))] at h1
    exact h1.not_gt ht
  have hwβ' : ∀ t, |t| < δ → ∀ s, J (s, -t) ∈ w ∪ β ↔ s ∈ F := fun t ht s => by
    rw [mem_union, or_iff_left (hβJ s _ (by rwa [abs_neg])), hw _ (by rwa [abs_neg])]
  have h₁ := hc.isOddSurface_of_isCollar hE hJ hg hF hodd hδ0 hw
  have h₂ := (hc.union hb hwβ).isOddSurface_of_isCollar hE.star (hJ.reverse hρ.le) hg hF hodd hδ0
    hwβ'
  -- the curve in the double
  let w' := Ψ '' (Sum.inl '' w ∪ Sum.inr '' (w ∪ β))
  have hinl : ∀ y, Ψ (.inl y) ∈ w' ↔ y ∈ w := fun y => by
    rw [Ψ.injective.mem_set_image]
    simp
  have hinr : ∀ y, Ψ (.inr y) ∈ w' ↔ y ∈ w ∪ β := fun y => by
    rw [Ψ.injective.mem_set_image]
    simp
  have hR := hΨ.isReglued
  have hv₁ : ∀ p, v₁ p ∈ w' ↔ p ∈ F ×ˢ (univ : Set ℝ) := fun ⟨s, t⟩ => by
    rcases le_or_gt t 0 with ht | ht
    · rw [show v₁ (s, t) = Ψ (.inl (J (s, l t))) from (hR.apply_of_nonpos (.inl s) t ht).symm, hinl,
        hw _ (hlδ t)]
      simp
    · rw [show v₁ (s, t) = Ψ (.inr (J (s, -l t))) from (hR.apply_of_pos (.inr s) t ht).symm, hinr,
        hwβ' _ (hlδ t)]
      simp
  have hv₂ : ∀ p, v₂ p ∈ w' ↔ p ∈ F ×ˢ (univ : Set ℝ) := fun ⟨s, t⟩ => by
    rcases le_or_gt t 0 with ht | ht
    · rw [show v₂ (s, t) = Ψ (.inr (J (s, -l t))) from (hR.apply_of_nonpos (.inr s) t ht).symm,
        hinr, hwβ' _ (hlδ t)]
      simp
    · rw [show v₂ (s, t) = Ψ (.inl (J (s, l t))) from (hR.apply_of_pos (.inl s) t ht).symm, hinl,
        hw _ (hlδ t)]
      simp
  have hc' : ∀ z, IsCurveAt (𝓡 3) w' z := fun z => by
    obtain ⟨y | y, rfl⟩ := Ψ.surjective z <;> by_cases hy : E y = 1
    · obtain ⟨s, rfl⟩ := (hJ.eq_one_iff y).1 hy
      rw [show Ψ (.inl (J (s, 0))) = v₁ (s, 0) from (congrArg (fun t => Ψ (.inl (J (s, t))))
        hl0.symm).trans (hR.apply_of_nonpos (.inl s) 0 le_rfl)]
      exact (isCurveAt_prod hF _).of_isLocalDiffeomorphAt (hΨ.isLocalDiffeomorph_fst _)
        (.of_forall hv₁)
    · exact (hc.isCurveAt y).of_isLocalDiffeomorphAt
        (hΨ.isLocalDiffeomorphAt_inl y (hmid y hy _ hl0)) (.of_forall hinl)
    · obtain ⟨s, rfl⟩ := (hJ.eq_one_iff y).1 hy
      rw [show Ψ (.inr (J (s, 0))) = v₂ (s, 0) from (congrArg (fun t => Ψ (.inr (J (s, t))))
        hl0'.symm).trans (hR.apply_of_nonpos (.inr s) 0 le_rfl)]
      exact (isCurveAt_prod hF _).of_isLocalDiffeomorphAt (hΨ.isLocalDiffeomorph_snd _)
        (.of_forall hv₂)
    · exact ((hc.union hb hwβ).isCurveAt y).of_isLocalDiffeomorphAt
        (hΨ.isLocalDiffeomorphAt_inr y (hmid y hy _ hl0')) (.of_forall hinr)
  have hθ : IsCircleMap (fun y : H.Double => -I * H.angle y) :=
    ⟨(contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun z : ℂ => -I * z).contMDiff.comp
      H.contMDiff_angle, fun y => by rw [norm_mul, norm_neg, norm_I, one_mul, H.norm_angle]⟩
  have h : IsOddSurface w' (fun y => -I * H.angle y) g := by
    obtain ⟨n', c', hc'⟩ := exists_isCircles_of_isCurveAt hc'
    exact hc'.isOddSurface hθ (fun s => hΨ.isLocalDiffeomorph_fst (s, 0))
      (fun s s' h => by
        have h1 := hR.isOpenEmbedding_target.injective (a₁ := (.inl s, 0)) (a₂ := (.inl s', 0)) h
        simpa using h1) hd.eq_one_iff (hψ.differentiable (by simp) 0).hasDerivAt (hψ' 0).ne'
      (fun s => .of_forall fun p => hψv p.1 p.2) hg hF hodd
      fun s => .of_forall fun p => (hv₁ p).trans (by simp)
  obtain ⟨ε, hε, hε'⟩ := exists_hasDirection_conj hE h₁.isTransverseCurve hb hwβ fun y hy h => by
    have h1 := hβ y hy
    rw [h, arg_one, abs_zero] at h1
    exact h1.not_gt hδ0
  exact ⟨h₁, h₂, h,
    { S := S
      genus := g
      left := fun p => J (p.1, l p.2)
      right := fun p => J (p.1, -l p.2)
      fst := v₁
      snd := v₂
      glue := Ψ
      isCrossGluing := hΨ
      dualLeft := E
      dualRight := fun y => conj (E y)
      dual := fun y => -I * H.angle y
      isDual_left := isDual_of_isCollar hJ hE hρ hl hl0 fun t => (hlδ t).trans hδ
      isDual_right := isDual_of_isCollar (hJ.reverse hρ.le) hE.star hρ hl hl0 fun t =>
        (hlδ t).trans hδ
      isDual := hd
      isOddSurface_left := h₁
      isOddSurface_right := h₂
      isOddSurface := h
      exists_preimage_eq_prod := ⟨F, Set.ext fun p => (hw _ (hlδ p.2) p.1).trans (by simp),
        Set.ext fun p => (hwβ' _ (hlδ p.2) p.1).trans (by simp)⟩
      exists_hasDirection := ⟨ε, ε, hε, hε', fun s => by rw [hl0, neg_zero]⟩
      curve_eq := rfl }, rfl, rfl, rfl, rfl⟩

end FurtherProofs.InstantonKnot

end
