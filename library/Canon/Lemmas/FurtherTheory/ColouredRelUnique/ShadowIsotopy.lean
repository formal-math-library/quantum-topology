/-
Flat relative links joined by a family of shadows are isotopic.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Lift

/-!
# Isotopies over families of shadows

Two flat relative framed links which are the ends of a family of shadows in `P` are isotopic in
every region which contains the inside of `P` at level zero in its own: the shadows are lifted to
heights which are as small as the region asks for.

## Main results

* `FurtherTheory.ColouredRelUnique.eqvGen_of_shadowFamily`: the isotopy.
* `FurtherTheory.ColouredRelUnique.mk_eq_of_shadowFamily`: the links have one class.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.KRel

noncomputable section

namespace FurtherTheory.ColouredRelUnique

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {P : Set F} {N : Set (F × ℝ)} {n m k : ℕ}
  {β : ℝ → Fin n → ℝ × ℝ → F} {α : ℝ → Fin m → ℝ × ℝ → F} {ξ : Fin k → ℝ → F × ℝ}

/-- A continuous map of a compact set which sends its points at height zero into an open set
sends those of small height into it. -/
theorem exists_pos_forall_height_mem {X W : Type*} [TopologicalSpace X] [TopologicalSpace W]
    {K : Set X} (hK : IsCompact K) {O : Set W} (hO : IsOpen O) {f : X × ℝ → W}
    (hf : ContinuousOn f (K ×ˢ Icc 0 1)) (h : ∀ x ∈ K, f (x, 0) ∈ O) :
    ∃ c > 0, ∀ x ∈ K, ∀ r ∈ Icc (0 : ℝ) 1, r ≤ c → f (x, r) ∈ O := by
  obtain ⟨V, hV, hfV⟩ := continuousOn_iff'.1 hf O hO
  have hV' : ∀ x ∈ K ×ˢ Icc (0 : ℝ) 1, f x ∈ O ↔ x ∈ V := fun x hx => by
    simpa [hx] using Set.ext_iff.1 hfV x
  obtain ⟨c, hc, hcV⟩ := exists_pos_forall_mem (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))) hV
    (g := Prod.snd) continuous_snd.continuousOn (fun x hx => hx.2.1) fun x hx h0 =>
      (hV' x hx).1 (by rw [show x = (x.1, (0 : ℝ)) from Prod.ext rfl h0]; exact h x.1 hx.1)
  exact ⟨c, hc, fun x hx r hr hrc => (hV' (x, r) ⟨hx, hr⟩).2 (hcV (x, r) ⟨hx, hr⟩ hrc)⟩

/-- **Small heights over a family of shadows stay in the region.** -/
theorem exists_lift_region (hS : IsShadowFamily P β α)
    (hP : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) (P ×ˢ Icc (-1 : ℝ) 1) ξ (fun i q => (β 0 i q, 0))
      (fun j q => (α 0 j q, 0)))
    (hN : ∀ x ∈ interior P, (x, (0 : ℝ)) ∈ interior N)
    (h0 : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) N ξ (fun i q => (β 0 i q, 0))
      (fun j q => (α 0 j q, 0))) :
    ∃ (δ : ℝ) (z : Fin n → ℝ → ℝ) (w : Fin m → ℝ → ℝ), 0 < δ ∧ (∀ i, ContDiff ℝ ∞ (z i)) ∧
      (∀ j, ContDiff ℝ ∞ (w j)) ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ c : ℝ, 0 < c → c ≤ 1 →
        IsRelLinkParamOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) N ξ δ 0
          (fun i q => (β u i q, c * z i q.1)) (fun j q => (α u j q, c * w j q.1)) := by
  obtain ⟨δ, z, w, hδ, hz, hw, hw0, hgerm⟩ := exists_lift hS hP
  -- the closed cores
  have hβ : ∀ i, ∃ c > 0, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, r ≤ c →
      (β x.1 i (x.2, 0), r * z i x.2) ∈ interior N := fun i =>
    exists_pos_forall_height_mem
      (f := fun y : (ℝ × ℝ) × ℝ => (β y.1.1 i (y.1.2, 0), y.2 * z i y.1.2))
      (isCompact_Icc.prod isCompact_Icc) isOpen_interior
      (((hS.contMDiff_loop i).continuous.comp (continuous_fst.fst.prodMk
        (continuous_fst.snd.prodMk continuous_const))).prodMk
        (continuous_snd.mul ((hz i).continuous.comp continuous_fst.snd))).continuousOn
      fun x hx => by
        simp only [zero_mul]
        exact hN _ (hS.loop_mem x.1 hx.1 i x.2)
  -- the rectangles off the ends
  let K : Set (ℝ × ℝ) := rectNear δ 0 ∩ {p | δ / 4 ≤ p.1 ∧ p.1 ≤ 1 - δ / 4}
  have hK : IsCompact K := (isCompact_rectNear_zero δ).inter_right
    ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst continuous_const))
  have hin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ p ∈ rectNear δ 0, ¬(p.1 = 0 ∨ p.1 = 1) →
      α u j p ∈ interior P := fun u hu j p hp h => by
    obtain ⟨h1, h2⟩ := (hgerm u hu 1 one_pos le_rfl).arc_mem j p hp
    have h3 := (mem_diff_regionBoundary_iff.1 ⟨h1, fun h' => h (h2.1 h')⟩).1
    rw [interior_prod_eq] at h3
    exact h3.1
  have hα : ∀ j, ∃ c > 0, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ K, ∀ r ∈ Icc (0 : ℝ) 1, r ≤ c →
      (α x.1 j x.2, r * w j x.2.1) ∈ interior N := fun j =>
    exists_pos_forall_height_mem
      (f := fun y : (ℝ × ℝ × ℝ) × ℝ => (α y.1.1 j y.1.2, y.2 * w j y.1.2.1))
      (isCompact_Icc.prod hK) isOpen_interior
      (((hS.contMDiffOn_arc j).continuousOn.comp continuous_fst.continuousOn
        fun y hy => ⟨mem_univ _, hy.1.2.1.1⟩).prodMk
        (continuous_snd.mul ((hw j).continuous.comp continuous_fst.snd.fst)).continuousOn)
      fun x hx => by
        simp only [zero_mul]
        refine hN _ (hin x.1 hx.1 j x.2 hx.2.1 ?_)
        have h1 := hx.2.2
        rintro (h | h) <;> rw [mem_ofPred_eq, h] at h1 <;> linarith [h1.1, h1.2]
  choose c₁ hc₁ hβc using hβ
  choose c₂ hc₂ hαc using hα
  obtain ⟨a₁, ha₁, hle₁⟩ := NormalBand.exists_pos_forall_le c₁ hc₁
  obtain ⟨a₂, ha₂, hle₂⟩ := NormalBand.exists_pos_forall_le c₂ hc₂
  set a := min (min a₁ a₂) 1
  have ha : 0 < a := lt_min (lt_min ha₁ ha₂) one_pos
  have ha1 : a ≤ 1 := min_le_right _ _
  refine ⟨δ, fun i s => a * z i s, fun j s => a * w j s, hδ, fun i => contDiff_const.mul (hz i),
    fun j => contDiff_const.mul (hw j), fun u hu c hc hc1 => ?_⟩
  have hca : 0 < c * a := mul_pos hc ha
  have hcaa : c * a ≤ a := mul_le_of_le_one_left ha.le hc1
  have h := hgerm u hu (c * a) hca (hcaa.trans ha1)
  simp only [← mul_assoc]
  refine ⟨h.contMDiff, h.periodic, h.injective_mfderiv, h.band_injective, fun i s t ht => ?_,
    h.contMDiffOn, h.injective_mfderivWithin, h.arc_injective, h.band_ne_arc, fun j p hp => ?_,
    h.ends, h.surjective⟩
  · obtain rfl := abs_nonpos_iff.1 ht
    refine ⟨?_, BoundarylessManifold.isInteriorPoint⟩
    have h1 := hβc i (u, Int.fract s) ⟨hu, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ (c * a)
      ⟨hca.le, hcaa.trans ha1⟩
      (hcaa.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (hle₁ i))))
    have h2 : Function.Periodic (fun s => ((β u i (s, 0), c * a * z i s) : F × ℝ)) 1 :=
      fun s => h.periodic i s 0
    have h3 := h2.sub_int_mul_eq (x := s) ⌊s⌋
    rw [mul_one] at h3
    exact h3 ▸ h1
  · by_cases he : p.1 = 0 ∨ p.1 = 1
    · have h1 := h0.2.2.2.2.2.2.1 j p hp.1
      have h2 : w j p.1 = 0 := hw0 j p.1 (he.imp (fun h => by rw [h]; positivity)
        fun h => by rw [h]; linarith)
      simp only [h2, mul_zero, hS.arc_end u hu j p hp.1 he]
      exact h1
    · have h1 : (α u j p, c * a * w j p.1) ∈ interior N := by
        by_cases hs : δ / 4 ≤ p.1 ∧ p.1 ≤ 1 - δ / 4
        · exact hαc j (u, p) ⟨hu, hp, hs⟩ (c * a) ⟨hca.le, hcaa.trans ha1⟩
            (hcaa.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (hle₂ j))))
        · rw [hw0 j p.1 ((not_and_or.1 hs).imp (fun h => (not_le.1 h).le) fun h => (not_le.1 h).le),
            mul_zero]
          exact hN _ (hin u hu j p hp he)
      obtain ⟨h2, h3⟩ := mem_diff_regionBoundary_iff (I := (𝓡 2).prod 𝓘(ℝ, ℝ)).2
        ⟨h1, BoundarylessManifold.isInteriorPoint⟩
      exact ⟨h2, iff_of_false h3 he⟩

/-- **Flat links joined by a family of shadows are isotopic** in every region which contains the
inside of `P` at level zero in its own. -/
theorem eqvGen_of_shadowFamily (hS : IsShadowFamily P β α)
    (hP : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) (P ×ˢ Icc (-1 : ℝ) 1) ξ (fun i q => (β 0 i q, 0))
      (fun j q => (α 0 j q, 0)))
    (hN : ∀ x ∈ interior P, (x, (0 : ℝ)) ∈ interior N)
    (h0 : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) N ξ (fun i q => (β 0 i q, 0))
      (fun j q => (α 0 j q, 0)))
    (h1 : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) N ξ (fun i q => (β 1 i q, 0))
      (fun j q => (α 1 j q, 0))) :
    Relation.EqvGen (Directed.RelBandIsotopic ((𝓡 2).prod 𝓘(ℝ, ℝ)) N ξ)
      (bandSet (fun i q => (β 0 i q, (0 : ℝ))) ∪ arcSet fun j q => (α 0 j q, (0 : ℝ)))
      (bandSet (fun i q => (β 1 i q, (0 : ℝ))) ∪ arcSet fun j q => (α 1 j q, (0 : ℝ))) := by
  obtain ⟨δ, z, w, hδ, hz, hw, hgerm⟩ := exists_lift_region hS hP hN h0
  let T : ℝ → ℝ := fun u => Real.smoothTransition (3 * u - 1)
  let Z : ℝ → ℝ := fun u => Real.smoothTransition (3 * u) * Real.smoothTransition (3 - 3 * u)
  have hT : ContDiff ℝ ∞ T := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hZ : ContDiff ℝ ∞ Z :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have hTI : ∀ u, T u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h00 : T 0 = 0 ∧ Z 0 = 0 := ⟨Real.smoothTransition.zero_of_nonpos (by norm_num),
    by simp [Z, Real.smoothTransition.zero]⟩
  have h11 : T 1 = 1 ∧ Z 1 = 0 := ⟨Real.smoothTransition.one_of_one_le (by norm_num),
    by simp [Z, Real.smoothTransition.zero]⟩
  let b : ℝ → Fin n → ℝ × ℝ → F × ℝ := fun u i q => (β (T u) i q, Z u * z i q.1)
  let a : ℝ → Fin m → ℝ × ℝ → F × ℝ := fun u j q => (α (T u) j q, Z u * w j q.1)
  have eb0 : b 0 = fun i q => (β 0 i q, (0 : ℝ)) := by simp [b, h00]
  have ea0 : a 0 = fun j q => (α 0 j q, (0 : ℝ)) := by simp [a, h00]
  have eb1 : b 1 = fun i q => (β 1 i q, (0 : ℝ)) := by simp [b, h11]
  have ea1 : a 1 = fun j q => (α 1 j q, (0 : ℝ)) := by simp [a, h11]
  rw [← eb0, ← ea0, ← eb1, ← ea1]
  refine eqvGen_relBandIsotopic_of_germ_family (fun i => ?_) (fun j => ?_) hδ
    (fun u hu => ?_) (by rwa [eb0, ea0]) (by rwa [eb1, ea1])
  · exact ((hS.contMDiff_loop i).comp ((hT.comp contDiff_fst).prodMk contDiff_snd).contMDiff).prodMk
      ((hZ.comp contDiff_fst).mul ((hz i).comp contDiff_snd.fst)).contMDiff
  · exact ((hS.contMDiffOn_arc j).comp
      ((hT.comp contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffOn
      fun q hq => ⟨mem_univ _, hq.2⟩).prodMk
      ((hZ.comp contDiff_fst).mul ((hw j).comp contDiff_snd.fst)).contMDiff.contMDiffOn
  · rcases hu.1.eq_or_lt with rfl | hu0
    · rw [eb0, ea0]
      exact (h0.isRelLinkParamOn δ).mono zero_le_one
    rcases hu.2.eq_or_lt with rfl | hu1
    · rw [eb1, ea1]
      exact (h1.isRelLinkParamOn δ).mono zero_le_one
    exact hgerm (T u) (hTI u) (Z u)
      (mul_pos (Real.smoothTransition.pos_of_pos (by linarith))
        (Real.smoothTransition.pos_of_pos (by linarith)))
      (mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _))

/-- **Flat links joined by a family of shadows have one class.** -/
theorem mk_eq_of_shadowFamily (o : Manifold.Orientation ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (R : Type*) [CommRing R] (A : Rˣ) (hS : IsShadowFamily P β α)
    (h0 : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) (P ×ˢ Icc (-1 : ℝ) 1) ξ (fun i q => (β 0 i q, 0))
      (fun j q => (α 0 j q, 0)))
    (h1 : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) (P ×ˢ Icc (-1 : ℝ) 1) ξ (fun i q => (β 1 i q, 0))
      (fun j q => (α 1 j q, 0))) :
    Directed.RelSkeinModule.mk o (P ×ˢ Icc (-1 : ℝ) 1) ξ R A
        (bandSet (fun i q => (β 0 i q, (0 : ℝ))) ∪ arcSet fun j q => (α 0 j q, (0 : ℝ))) =
      Directed.RelSkeinModule.mk o (P ×ˢ Icc (-1 : ℝ) 1) ξ R A
        (bandSet (fun i q => (β 1 i q, (0 : ℝ))) ∪ arcSet fun j q => (α 1 j q, (0 : ℝ))) := by
  have key : ∀ L L', Relation.EqvGen
      (Directed.RelBandIsotopic ((𝓡 2).prod 𝓘(ℝ, ℝ)) (P ×ˢ Icc (-1 : ℝ) 1) ξ) L L' →
      Directed.RelSkeinModule.mk o (P ×ˢ Icc (-1 : ℝ) 1) ξ R A L =
        Directed.RelSkeinModule.mk o (P ×ˢ Icc (-1 : ℝ) 1) ξ R A L' := fun L L' h => by
    induction h with
    | rel L L' h => exact Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o _ ξ R A h
    | refl L => rfl
    | symm L L' _ ih => exact ih.symm
    | trans L L' L'' _ _ ih ih' => exact ih.trans ih'
  exact key _ _ (eqvGen_of_shadowFamily hS h0 (fun x hx => by
    rw [interior_prod_eq, interior_Icc]
    exact ⟨hx, by norm_num, by norm_num⟩) h0 h1)

end FurtherTheory.ColouredRelUnique
