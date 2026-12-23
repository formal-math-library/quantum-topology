/-
A flat band along an edge keeps the sides of the strip.
-/
import Canon.Lemmas.FurtherTheory.GraphPoints.EdgeBand

/-!
# Flat bands along an edge respect the directions

A flat band is immersed in the plane, so its Jacobian has one sign.  It leaves one end of the square
inwards and reaches the other outwards.  So its directions at the two ends are those of the
boundary of the square, and points directed the same way across the edge have no flat band.

## Main results

* `FurtherTheory.GraphPoints.not_isColouredRelSkein_sameWay`
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.LadderGraph

noncomputable section

namespace FurtherTheory.GraphPoints

/-- The differential of a map to `W × ℝ` at height zero has the injectivity of its first part. -/
theorem injective_fderivWithin_of_flat {a : ℝ × ℝ → Plane × ℝ}
    (hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ a rect)
    (hz : ∀ q ∈ rect, (a q).2 = 0) {q : ℝ × ℝ} (hq : q ∈ rect)
    (hi : Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) a rect q)) :
    Function.Injective (fderivWithin ℝ (fun q => (a q).1) rect q) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) rect q :=
    (((uniqueDiffOn_Icc one_pos).prod (uniqueDiffOn_Icc (by norm_num))) q hq).uniqueMDiffWithinAt
  have hd := (hs q hq).mdifferentiableWithinAt (by simp)
  have h1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => (a q).1) rect q :=
    mdifferentiableAt_fst.comp_mdifferentiableWithinAt q hd
  have hc : mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) a rect q =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun q => ((a q).1, (0 : ℝ))) rect q :=
    mfderivWithin_congr (fun x hx => Prod.ext rfl (hz x hx)) (Prod.ext rfl (hz q hq))
  rw [hc, mfderivWithin_prodMk h1 mdifferentiableWithinAt_const hu, mfderivWithin_const,
    mfderivWithin_eq_fderivWithin] at hi
  intro v v' hv
  exact hi (Prod.ext hv rfl)

/-- A partial derivative of a component of a map on the rectangle. -/
theorem hasDerivWithinAt_comp {f : ℝ × ℝ → Plane} {q : ℝ × ℝ}
    (hf : DifferentiableWithinAt ℝ f rect q) (l : Plane →L[ℝ] ℝ) {g : ℝ → ℝ × ℝ} {v : ℝ × ℝ}
    {S : Set ℝ} {u : ℝ} (hgu : g u = q) (hg : HasDerivWithinAt g v S u) (hm : MapsTo g S rect) :
    HasDerivWithinAt (fun s => l (f (g s))) (l (fderivWithin ℝ f rect q v)) S u := by
  subst hgu
  exact l.hasFDerivAt.comp_hasDerivWithinAt u
    (hf.hasFDerivWithinAt.comp_hasDerivWithinAt u hg hm)

/-- A function with a right derivative at `0`, nowhere smaller than there, increases. -/
theorem deriv_nonneg_left {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivWithinAt f d (Icc 0 1) 0)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, f 0 ≤ f s) : 0 ≤ d := by
  have hd' := hd.mono (Ioc_subset_Icc_self (a := (0 : ℝ)) (b := 1))
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hd'
  have : NeBot (𝓝[Ioc (0 : ℝ) 1] 0) := by
    rw [nhdsWithin_Ioc_eq_nhdsGT one_pos]; infer_instance
  refine ge_of_tendsto hd' (eventually_nhdsWithin_of_forall fun s hs => ?_)
  rw [slope_def_field]
  exact div_nonneg (by linarith [h s (Ioc_subset_Icc_self hs)]) (by linarith [hs.1])

/-- A function with a left derivative at `1`, nowhere bigger than there, increases. -/
theorem deriv_nonneg_right {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivWithinAt f d (Icc 0 1) 1)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, f s ≤ f 1) : 0 ≤ d := by
  have hd' := hd.mono (Ico_subset_Icc_self : Ico (0 : ℝ) 1 ⊆ _)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hd'
  have : NeBot (𝓝[Ico (0 : ℝ) 1] 1) := by
    rw [nhdsWithin_Ico_eq_nhdsLT one_pos]; infer_instance
  refine ge_of_tendsto hd' (eventually_nhdsWithin_of_forall fun s hs => ?_)
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (by linarith [h s (Ico_subset_Icc_self hs)]) (by linarith [hs.2])

/-- **Points directed the same way across the edge have no flat band.** -/
theorem not_isColouredRelSkein_sameWay {nV nE : ℕ} {G : StripGraph Plane nV nE}
    (hP : G.pointSurface = box (-1) 1 (-1) 1) (o : Manifold.Orientation (𝓡 2) Plane) (A : ℂˣ)
    (colour : Fin nE → ℕ)
    (x : RelSkeinModule (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) sameWay ℂ A) :
    ¬ G.IsColouredRelSkein o A colour sameWay x := by
  rintro ⟨-, L, hL, -⟩
  obtain ⟨hflat, _, -, -, n, m, b, a, hp, hset, -⟩ :=
    hL fun e => TemperleyLiebB.Diagram.id (colour e)
  obtain ⟨-, -, hsm, himm, hinj, -, hN, hend, hcov⟩ := hp
  obtain ⟨j, -⟩ := hcov 0
  obtain ⟨i, i', he⟩ := hend j
  have hmem : ∀ q ∈ rect, (a j q).1 ∈ box (-1) 1 (-1) 1 := fun q hq => hP ▸ (hN j q hq).1.1
  have hz : ∀ q ∈ rect, (a j q).2 = 0 := fun q hq => (hflat (by
    rw [hset]
    exact Or.inr ⟨j, q.1, q.2, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩ :
      a j q ∈ L fun e => TemperleyLiebB.Diagram.id (colour e))).2
  have h01 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hr0 : ((0 : ℝ), (0 : ℝ)) ∈ rect := ⟨⟨le_rfl, zero_le_one⟩, h01⟩
  have hr1 : ((1 : ℝ), (0 : ℝ)) ∈ rect := ⟨⟨zero_le_one, le_rfl⟩, h01⟩
  have hne : i ≠ i' := fun h => by
    have e0 := (he 0 h01).1
    rw [neg_zero, h, ← (he 0 h01).2] at e0
    exact zero_ne_one (congrArg Prod.fst (hinj j j _ hr0 _ hr1 e0).2)
  set f : ℝ × ℝ → Plane := fun q => (a j q).1
  have hf : ContDiffOn ℝ ∞ f rect :=
    contMDiffOn_iff_contDiffOn.1 (contMDiff_fst.comp_contMDiffOn (hsm j))
  have hu : UniqueDiffOn ℝ rect :=
    (uniqueDiffOn_Icc one_pos).prod (uniqueDiffOn_Icc (by norm_num))
  set D := fderivWithin ℝ f rect with hD
  have hDc : ContinuousOn D rect := hf.continuousOn_fderivWithin hu (by simp)
  let det : ℝ → ℝ := fun s =>
    D (s, 0) (1, 0) 0 * D (s, 0) (0, 1) 1 - D (s, 0) (1, 0) 1 * D (s, 0) (0, 1) 0
  have hline : MapsTo (fun s : ℝ => (s, (0 : ℝ))) (Icc 0 1) rect := fun s hs => ⟨hs, h01⟩
  have hdet : ∀ s ∈ Icc (0 : ℝ) 1, det s ≠ 0 := by
    intro s hs h0
    have hinjD := injective_fderivWithin_of_flat (hsm j) hz (hline hs) (himm j _ (hline hs))
    set P := D (s, 0) (1, 0)
    set Q := D (s, 0) (0, 1)
    have hcomb : ∀ u v : ℝ, D (s, 0) (u, v) = u • P + v • Q := fun u v => by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    have hz' : ∀ u v : ℝ, u • P + v • Q = 0 → u = 0 ∧ v = 0 := fun u v h =>
      Prod.ext_iff.1 (hinjD (((hcomb u v).trans h).trans (map_zero (D (s, 0))).symm) :
        ((u, v) : ℝ × ℝ) = 0)
    have hvec : ∀ u v : ℝ, u * P 0 + v * Q 0 = 0 → u * P 1 + v * Q 1 = 0 →
        u = 0 ∧ v = 0 := fun u v h1 h2 => hz' u v (by
      ext i
      fin_cases i <;> simp <;> assumption)
    change P 0 * Q 1 - P 1 * Q 0 = 0 at h0
    obtain ⟨hQ, hP⟩ := hvec (Q 1) (-P 1) (by linarith) (by ring)
    obtain ⟨hQ', hP'⟩ := hvec (Q 0) (-P 0) (by ring) (by linarith)
    have := (hvec 1 0 (by rw [neg_eq_zero] at hP'; simp [hP'])
      (by rw [neg_eq_zero] at hP; simp [hP])).1
    exact one_ne_zero this
  have hDline := hDc.comp (by fun_prop : ContinuousOn (fun s : ℝ => (s, (0 : ℝ))) (Icc 0 1)) hline
  have happ : ∀ v : ℝ × ℝ, ∀ i : Fin 2, ContinuousOn (fun s => D (s, 0) v i) (Icc 0 1) :=
    fun v i => (PiLp.continuous_apply 2 _ i).comp_continuousOn
      (hDline.clm_apply continuousOn_const)
  have hcont : ContinuousOn det (Icc 0 1) :=
    ((happ (1, 0) 0).mul (happ (0, 1) 1)).sub ((happ (1, 0) 1).mul (happ (0, 1) 0))
  have hsign : 0 < det 0 * det 1 := by
    rcases lt_trichotomy 0 (det 0 * det 1) with h | h | h
    · exact h
    · rcases mul_eq_zero.1 h.symm with h | h
      · exact absurd h (hdet 0 (left_mem_Icc.2 zero_le_one))
      · exact absurd h (hdet 1 (right_mem_Icc.2 zero_le_one))
    · exfalso
      have h0 : (0 : ℝ) ∈ uIcc (det 0) (det 1) := by
        rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mem_uIcc.2 (Or.inr ⟨h2.le, h1.le⟩)
        · exact mem_uIcc.2 (Or.inl ⟨h1.le, h2.le⟩)
      obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc (by rwa [uIcc_of_le zero_le_one]) h0
      exact hdet s (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs) hs0
  have hpart : ∀ q ∈ rect, ∀ (i : Fin 2) (g : ℝ → ℝ × ℝ) (v : ℝ × ℝ) (S : Set ℝ) (u : ℝ),
      g u = q → HasDerivWithinAt g v S u → MapsTo g S rect →
      HasDerivWithinAt (fun s => f (g s) i) (D q v i) S u := fun q hq i g v S u hgu hg hm =>
    hasDerivWithinAt_comp (hf.differentiableOn (by simp) q hq) (PiLp.proj 2 _ i) hgu hg hm
  -- across the band at either end
  have hacross : ∀ e : ℝ, e ∈ Icc (0 : ℝ) 1 → ∀ (c : ℝ) (k : Fin 2),
      (∀ t ∈ Icc (-1 : ℝ) 1, a j (e, t) = sameWay k (c * t)) →
      D (e, 0) (0, 1) 0 = 0 ∧ D (e, 0) (0, 1) 1 = c / 2 := by
    intro e he' c k hek
    have hg : HasDerivWithinAt (fun t : ℝ => (e, t)) ((0, 1) : ℝ × ℝ) (Icc (-1) 1) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) _ e).prodMk (hasDerivWithinAt_id 0 _)
    have hm : MapsTo (fun t : ℝ => (e, t)) (Icc (-1) 1) rect := fun t ht => ⟨he', ht⟩
    have hu0 : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1) 0 := uniqueDiffOn_Icc (by norm_num) _ h01
    constructor
    · refine hu0.eq_deriv _ (hpart _ ⟨he', h01⟩ 0 (fun t => (e, t)) _ _ 0 rfl hg hm) ?_
      refine (hasDerivWithinAt_const 0 _ (f (e, 0) 0)).congr (fun t ht => ?_) rfl
      simp [f, hek t ht, hek 0 h01, sameWay]
    · refine hu0.eq_deriv _ (hpart _ ⟨he', h01⟩ 1 (fun t => (e, t)) _ _ 0 rfl hg hm) ?_
      have hl : HasDerivWithinAt (fun t : ℝ => c * t / 2) (c / 2) (Icc (-1) 1) 0 := by
        simpa using ((hasDerivWithinAt_id (0 : ℝ) (Icc (-1 : ℝ) 1)).const_mul c).div_const 2
      exact hl.congr (fun t ht => by simp [f, hek t ht, sameWay])
        (by simp [f, hek 0 h01, sameWay])
  obtain ⟨hQ00, hQ01⟩ := hacross 0 (left_mem_Icc.2 zero_le_one) (-1) i
    (fun t ht => by rw [(he t ht).1, neg_one_mul])
  obtain ⟨hQ10, hQ11⟩ := hacross 1 (right_mem_Icc.2 zero_le_one) 1 i'
    (fun t ht => by rw [(he t ht).2, one_mul])
  simp only [det, hQ00, hQ01, hQ10, hQ11, mul_zero, sub_zero] at hsign
  -- along the band, the abscissa
  have hg : ∀ u, HasDerivWithinAt (fun s : ℝ => (s, (0 : ℝ))) ((1, 0) : ℝ × ℝ) (Icc 0 1) u :=
    fun u => (hasDerivWithinAt_id u _).prodMk (hasDerivWithinAt_const u _ (0 : ℝ))
  have hd0 := hpart _ hr0 0 (fun s => (s, 0)) _ _ 0 rfl (hg 0) hline
  have hd1 := hpart _ hr1 0 (fun s => (s, 0)) _ _ 1 rfl (hg 1) hline
  have hbox : ∀ s ∈ Icc (0 : ℝ) 1, f (s, 0) 0 ∈ Icc (-1 : ℝ) 1 := fun s hs => by
    exact (hmem _ (hline hs)).1
  have hv0 : f (0, 0) 0 = if i = 1 then 1 else -1 := by
    simp only [f, (he 0 h01).1, sameWay, rung_apply_zero]
    split_ifs <;> norm_num
  have hv1 : f (1, 0) 0 = if i' = 1 then 1 else -1 := by
    simp only [f, (he 0 h01).2, sameWay, rung_apply_zero]
    split_ifs <;> norm_num
  fin_cases i <;> fin_cases i' <;> simp at hne hv0 hv1
  · have h1 := deriv_nonneg_left hd0 fun s hs => le_of_eq_of_le hv0 (hbox s hs).1
    have h2 := deriv_nonneg_right hd1 fun s hs => le_of_le_of_eq (hbox s hs).2 hv1.symm
    nlinarith
  · have h1 := deriv_nonneg_left hd0.neg fun s hs =>
      neg_le_neg (le_of_le_of_eq (hbox s hs).2 hv0.symm)
    have h2 := deriv_nonneg_right hd1.neg fun s hs =>
      neg_le_neg (le_of_eq_of_le hv1 (hbox s hs).1)
    nlinarith

end FurtherTheory.GraphPoints

end
