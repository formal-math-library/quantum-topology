/-
A parametrised box pushed off countably many curves by a squeeze across it.
-/
import Canon.Lemmas.Analysis.FibrewiseInverse
import Canon.Lemmas.Manifold.AvoidCurves
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.RibbonGraph.LineSqueeze

/-!
# Pushing a box off countably many curves

A box `[0, 1] × [u, v] × [-1, 1]` in a parametrised open set of a manifold is squeezed across
itself onto a thin neighbourhood of a segment along the second axis that misses a closed set of
countably many curves.  The squeeze keeps the second coordinate and the two intervals of the other
coordinates, so it also keeps apart from the curves the longer boxes whose ends miss them.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_diffeomorph_boxPush`: the push.
-/

open Set Function Filter RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-- The height stage of the squeeze of a box is a diffeomorphism of space. -/
theorem exists_diffeomorph_squeezeHeight {r s : ℝ} {a b c : ℝ × ℝ × ℝ} (hr : 0 < r)
    (hac : a.2.2 ≤ c.2.2) (hcb : c.2.2 ≤ b.2.2) (hs : s ∈ Ico (0 : ℝ) 1) :
    ∃ D : (ℝ × ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ),
      ⇑D = squeezeHeight r a b c s := by
  obtain ⟨G, hG, hGl, hGr⟩ := Real.exists_contDiff_fibrewise_inverse (P := ℝ × ℝ)
    (f := fun p => squeezeLine r a.2.2 b.2.2 c.2.2
      (s * plateau r a.1 b.1 p.1.1 * plateau r a.2.1 b.2.1 p.1.2) p.2)
    (by
      have hf := (contDiff_const (c := s)).mul
        ((contDiff_plateau r a.1 b.1).comp (contDiff_fst.comp (contDiff_fst (E := ℝ × ℝ) (F := ℝ))))
      have hg := hf.mul ((contDiff_plateau r a.2.1 b.2.1).comp
        (contDiff_snd.comp (contDiff_fst (E := ℝ × ℝ) (F := ℝ))))
      exact (contDiff_squeezeLine r a.2.2 b.2.2 c.2.2).comp (hg.prodMk contDiff_snd))
    (fun x _ => deriv_squeezeLine_pos hr hac hcb
      (weight_mem (r := r) hs a.1 b.1 a.2.1 b.2.1 x.1 x.2).1
      (weight_mem (r := r) hs a.1 b.1 a.2.1 b.2.1 x.1 x.2).2)
    (fun x => squeezeLine_surjective hr (a := a.2.2) (b := b.2.2) (c := c.2.2)
      (w := s * plateau r a.1 b.1 x.1 * plateau r a.2.1 b.2.1 x.2))
  refine ⟨{ toFun := squeezeHeight r a b c s
            invFun := fun x => (x.1, x.2.1, G ((x.1, x.2.1), x.2.2))
            left_inv := fun x => Prod.ext rfl (Prod.ext rfl (hGl (x.1, x.2.1) x.2.2))
            right_inv := fun x => Prod.ext rfl (Prod.ext rfl (hGr (x.1, x.2.1) x.2.2))
            contMDiff_toFun := contMDiff_iff_contDiff.2 ?_
            contMDiff_invFun := contMDiff_iff_contDiff.2 ?_ }, rfl⟩
  · exact contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_squeezeLine r a.2.2 b.2.2 c.2.2).comp
        (((contDiff_const.mul ((contDiff_plateau r a.1 b.1).comp contDiff_fst)).mul
          ((contDiff_plateau r a.2.1 b.2.1).comp (contDiff_fst.comp contDiff_snd))).prodMk
            (contDiff_snd.comp contDiff_snd))))
  · exact contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      (hG.comp ((contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_snd.comp contDiff_snd))))

/-- The first stage of the squeeze of a box is a diffeomorphism of space. -/
theorem exists_diffeomorph_squeezeFirst {r s : ℝ} {a b c : ℝ × ℝ × ℝ} (hr : 0 < r)
    (hac : a.1 ≤ c.1) (hcb : c.1 ≤ b.1) (hs : s ∈ Ico (0 : ℝ) 1) :
    ∃ D : (ℝ × ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ),
      ⇑D = squeezeFirst r a b c s := by
  obtain ⟨G, hG, hGl, hGr⟩ := Real.exists_contDiff_fibrewise_inverse (P := ℝ × ℝ)
    (f := fun p => squeezeLine r a.1 b.1 c.1
      (s * plateau r a.2.1 b.2.1 p.1.1 * plateau r a.2.2 b.2.2 p.1.2) p.2)
    (by
      have hf := (contDiff_const (c := s)).mul ((contDiff_plateau r a.2.1 b.2.1).comp
        (contDiff_fst.comp (contDiff_fst (E := ℝ × ℝ) (F := ℝ))))
      have hg := hf.mul ((contDiff_plateau r a.2.2 b.2.2).comp
        (contDiff_snd.comp (contDiff_fst (E := ℝ × ℝ) (F := ℝ))))
      exact (contDiff_squeezeLine r a.1 b.1 c.1).comp (hg.prodMk contDiff_snd))
    (fun x _ => deriv_squeezeLine_pos hr hac hcb
      (weight_mem (r := r) hs a.2.1 b.2.1 a.2.2 b.2.2 x.1 x.2).1
      (weight_mem (r := r) hs a.2.1 b.2.1 a.2.2 b.2.2 x.1 x.2).2)
    (fun x => squeezeLine_surjective hr (a := a.1) (b := b.1) (c := c.1)
      (w := s * plateau r a.2.1 b.2.1 x.1 * plateau r a.2.2 b.2.2 x.2))
  refine ⟨{ toFun := squeezeFirst r a b c s
            invFun := fun x => (G (x.2, x.1), x.2)
            left_inv := fun x => Prod.ext (hGl x.2 x.1) rfl
            right_inv := fun x => Prod.ext (hGr x.2 x.1) rfl
            contMDiff_toFun := contMDiff_iff_contDiff.2 ?_
            contMDiff_invFun := contMDiff_iff_contDiff.2 ?_ }, rfl⟩
  · exact ((contDiff_squeezeLine r a.1 b.1 c.1).comp
      (((contDiff_const.mul
          ((contDiff_plateau r a.2.1 b.2.1).comp (contDiff_fst.comp contDiff_snd))).mul
        ((contDiff_plateau r a.2.2 b.2.2).comp (contDiff_snd.comp contDiff_snd))).prodMk
          contDiff_fst)).prodMk ((contDiff_fst.comp contDiff_snd).prodMk
            (contDiff_snd.comp contDiff_snd))
  · exact (hG.comp (contDiff_snd.prodMk contDiff_fst)).prodMk contDiff_snd

/-- The squeeze of the line keeps the interval. -/
theorem squeezeLine_mem_interval {r a b c w t : ℝ} (hr : 0 < r) (hc : c ∈ Icc a b) (hw : 0 ≤ w)
    (hw1 : w < 1) (ht : t ∈ Icc a b) : squeezeLine r a b c w t ∈ Icc a b := by
  rw [squeezeLine_eq hr ht.1 ht.2]
  constructor <;> nlinarith [hc.1, hc.2, ht.1, ht.2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **A box pushed off countably many curves.**  Let `q` parametrise an open set of the manifold by
an open set about the box `[0, 1] × [u, v] × [-1, 1]`, `Γ` be a closed set of countably many curves
and `K` a closed set off the box.  An orientation preserving diffeomorphism that fixes `K` moves
the box off `Γ`, and it keeps every slice `[0, 1] × {t} × [-1, 1]` of the parameters. -/
theorem exists_diffeomorph_boxPush (o : Manifold.Orientation I M) {q : ℝ × ℝ × ℝ → M}
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hq : ∀ z ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ q z) (hinj : InjOn q U)
    {u v : ℝ} (huv : u ≤ v) (hBU : Icc (0 : ℝ) 1 ×ˢ Icc u v ×ˢ Icc (-1 : ℝ) 1 ⊆ U)
    {ι : Type*} [Countable ι] {Γ : Set M} (hΓ : IsClosed Γ) {γ : ι → ℝ → M}
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) (hΓγ : Γ ⊆ ⋃ i, range (γ i))
    {K : Set M} (hK : IsClosed K)
    (hKB : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc u v ×ˢ Icc (-1 : ℝ) 1, q z ∉ K) :
    ∃ Φ : M ≃ₘ⟮I, I⟯ M, o.Preserves o Φ ∧ (∀ x ∈ K, Φ x = x) ∧
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc u v ×ˢ Icc (-1 : ℝ) 1, Φ (q z) ∉ Γ) ∧
      ∀ z ∈ U, z.1 ∈ Icc (0 : ℝ) 1 → z.2.2 ∈ Icc (-1 : ℝ) 1 →
        ∃ z' ∈ U, z'.1 ∈ Icc (0 : ℝ) 1 ∧ z'.2.1 = z.2.1 ∧ z'.2.2 ∈ Icc (-1 : ℝ) 1 ∧
          Φ (q z) = q z' := by
  set B : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc u v ×ˢ Icc (-1 : ℝ) 1 with hB
  have hBc : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hqc : ContinuousOn q U := fun z hz => (hq z hz).contMDiffAt.continuousAt.continuousWithinAt
  -- room about the box
  obtain ⟨r, hr, hrO⟩ := hBc.exists_cthickening_subset_open
    (hqc.isOpen_inter_preimage hU hK.isOpen_compl) fun z hz => ⟨hBU hz, hKB z hz⟩
  set C : Set (ℝ × ℝ × ℝ) :=
    Icc (0 - r) (1 + r) ×ˢ Icc (u - r) (v + r) ×ˢ Icc (-1 - r) (1 + r) with hC
  have hCc : IsCompact C := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hclamp : ∀ {lo hi t : ℝ}, lo ≤ hi → t ∈ Icc (lo - r) (hi + r) →
      max lo (min t hi) ∈ Icc lo hi ∧ dist t (max lo (min t hi)) ≤ r := fun {lo hi t} h ht => by
    refine ⟨⟨le_max_left _ _, max_le h (min_le_right _ _)⟩, ?_⟩
    rw [Real.dist_eq, abs_le]
    rcases le_total t lo with h1 | h1
    · rw [min_eq_left (h1.trans h), max_eq_left h1]
      constructor <;> linarith [ht.1]
    rcases le_total t hi with h2 | h2
    · rw [min_eq_left h2, max_eq_right h1, sub_self]
      constructor <;> linarith
    · rw [min_eq_right h2, max_eq_right h]
      constructor <;> linarith [ht.2]
  have hCO : C ⊆ U ∩ q ⁻¹' Kᶜ := by
    rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
    refine hrO (Metric.mem_cthickening_of_dist_le _
      (max 0 (min x 1), max u (min y v), max (-1) (min z 1)) r _
      ⟨(hclamp zero_le_one hx).1, (hclamp huv hy).1, (hclamp (by norm_num) hz).1⟩ ?_)
    simp only [Prod.dist_eq]
    exact max_le (hclamp zero_le_one hx).2
      (max_le (hclamp huv hy).2 (hclamp (by norm_num) hz).2)
  have hCU : C ⊆ U := fun z hz => (hCO hz).1
  -- a segment along the second axis off the curves
  have hDo : ∀ i, IsOpen (γ i ⁻¹' (q '' U)) := fun i =>
    (Manifold.isOpen_image_of_isLocalDiffeomorphAt hU hq).preimage (hγ i).continuous
  obtain ⟨p, ⟨hp₁, -, hp₃⟩, hp⟩ := Manifold.exists_mem_forall_add_ne (P := ℝ × ℝ × ℝ)
    (by simp) (σ := fun t : ℝ => ((0 : ℝ), t, (0 : ℝ)))
    (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
    (c := fun i => invFunOn q U ∘ γ i) hDo (fun i => contMDiffOn_iff_contDiffOn.1 fun t ht => by
      obtain ⟨z, hz, hzt⟩ := ht
      refine (ContMDiffAt.comp t ?_ (hγ i t)).contMDiffWithinAt
      rw [← hzt]
      exact (Manifold.isLocalDiffeomorphAt_invFunOn hU hinj hz (hq z hz)).contMDiffAt)
    (O := Ioo (0 : ℝ) 1 ×ˢ univ ×ˢ Ioo (-1 : ℝ) 1)
    (isOpen_Ioo.prod (isOpen_univ.prod isOpen_Ioo))
    ⟨(1 / 2, 0, 0), by norm_num, mem_univ _, by norm_num⟩
  set S : Set (ℝ × ℝ × ℝ) := {p.1} ×ˢ Icc u v ×ˢ {p.2.2} with hS
  have hSΓ : S ⊆ U ∩ q ⁻¹' Γᶜ := by
    rintro ⟨x, t, z⟩ ⟨rfl : x = p.1, ht, rfl : z = p.2.2⟩
    have hzU : (p.1, t, p.2.2) ∈ U := hBU ⟨Ioo_subset_Icc_self hp₁, ht, Ioo_subset_Icc_self hp₃⟩
    refine ⟨hzU, fun hz => ?_⟩
    obtain ⟨i, τ, hτ⟩ := mem_iUnion.1 (hΓγ hz)
    refine hp i τ (show γ i τ ∈ q '' U from hτ ▸ mem_image_of_mem q hzU) (t - p.2.1) ?_
    show ((0 : ℝ), t - p.2.1, (0 : ℝ)) + p = invFunOn q U (γ i τ)
    rw [hτ, hinj.leftInvOn_invFunOn hzU]
    ext <;> simp
  obtain ⟨δ, hδ, hδΓ⟩ :=
    (isCompact_singleton.prod
      (isCompact_Icc.prod isCompact_singleton)).exists_cthickening_subset_open
      (hqc.isOpen_inter_preimage hU hΓ.isOpen_compl) hSΓ
  -- the squeezes
  set s : ℝ := 1 - min (1 / 2) (δ / 2) with hsd
  have hs₀ : 0 < min (1 / 2) (δ / 2) := lt_min (by norm_num) (by linarith)
  have hs : s ∈ Ico (0 : ℝ) 1 := ⟨by linarith [min_le_left (1 / 2) (δ / 2)], by linarith⟩
  set a : ℝ × ℝ × ℝ := (0, u, -1) with ha
  set b : ℝ × ℝ × ℝ := (1, v, 1) with hb
  set c : ℝ × ℝ × ℝ := (p.1, u, p.2.2) with hc
  have hc₁ : c.1 ∈ Icc a.1 b.1 := Ioo_subset_Icc_self hp₁
  have hc₃ : c.2.2 ∈ Icc a.2.2 b.2.2 := Ioo_subset_Icc_self hp₃
  set h : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun w =>
    squeezeFirst r a b c (s * Real.smoothTransition w.1)
      (squeezeHeight r a b c (s * Real.smoothTransition w.1) w.2) with hh
  have hhs : ContDiff ℝ ∞ h := by
    have hw : ContDiff ℝ ∞ fun w : ℝ × (ℝ × ℝ × ℝ) => s * Real.smoothTransition w.1 :=
      contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst)
    have hl : ∀ (u₀ v₀ e : ℝ) {f g : ℝ × (ℝ × ℝ × ℝ) → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
        ContDiff ℝ ∞ fun w => squeezeLine r u₀ v₀ e (f w) (g w) := fun u₀ v₀ e _ _ hf hg =>
      (contDiff_squeezeLine r u₀ v₀ e).comp (hf.prodMk hg)
    have h3 : ContDiff ℝ ∞ fun w : ℝ × (ℝ × ℝ × ℝ) => w.2.2.2 :=
      contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
    have h2 : ContDiff ℝ ∞ fun w : ℝ × (ℝ × ℝ × ℝ) => w.2.2.1 :=
      contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
    have h1 : ContDiff ℝ ∞ fun w : ℝ × (ℝ × ℝ × ℝ) => w.2.1 := contDiff_fst.comp contDiff_snd
    have hz := hl a.2.2 b.2.2 c.2.2 ((hw.mul ((contDiff_plateau r a.1 b.1).comp h1)).mul
      ((contDiff_plateau r a.2.1 b.2.1).comp h2)) h3
    exact (hl a.1 b.1 c.1 ((hw.mul ((contDiff_plateau r a.2.1 b.2.1).comp h2)).mul
      ((contDiff_plateau r a.2.2 b.2.2).comp hz)) h1).prodMk (h2.prodMk hz)
  have hsw : ∀ w, s * Real.smoothTransition w ∈ Ico (0 : ℝ) 1 := fun w =>
    ⟨mul_nonneg hs.1 (Real.smoothTransition.nonneg _),
      (mul_le_of_le_one_right hs.1 (Real.smoothTransition.le_one _)).trans_lt hs.2⟩
  have hdiff : ∀ w, ∃ D : (ℝ × ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ),
      ⇑D = fun z => h (w, z) := fun w => by
    obtain ⟨D₁, hD₁⟩ := exists_diffeomorph_squeezeHeight (a := a) (b := b) (c := c) hr hc₃.1 hc₃.2
      (hsw w)
    obtain ⟨D₂, hD₂⟩ := exists_diffeomorph_squeezeFirst (a := a) (b := b) (c := c) hr hc₁.1 hc₁.2
      (hsw w)
    exact ⟨D₁.trans D₂, by ext1 z; simp [hh, hD₁, hD₂]⟩
  choose D hD using hdiff
  have hid : ∀ w, ∀ z ∉ C, h (w, z) = z := fun w z hz => by
    simp only [hC, mem_prod, mem_Icc, not_and_or, not_le] at hz
    rcases hz with e | e | e <;>
      have := plateau_eq_zero hr (e.imp le_of_lt le_of_lt) <;>
      simp [hh, squeezeFirst, squeezeHeight, squeezeLine, ha, hb, this]
  have hbij : ∀ w, Bijective fun z => h (w, z) := fun w => hD w ▸ (D w).bijective
  have hmaps : ∀ w, ∀ z ∈ U, h (w, z) ∈ U := fun w z hz => by
    by_contra hn
    have h1 : h (w, h (w, z)) = h (w, z) := hid w _ fun hc => hn (hCU hc)
    exact hn (by rwa [(hbij w).1 h1])
  set F : ℝ → M → M := fun w => Manifold.implantOn q U fun z => h (w, z) with hF
  have hFs : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun x : ℝ × M => F x.1 x.2) :=
    Manifold.contMDiff_implantOn hU hq hinj hCc hCU hhs hid hmaps
  have hloc : ∀ w, IsLocalDiffeomorph I I ∞ (F w) := fun w x =>
    Manifold.isLocalDiffeomorphAt_implantOn hU hq hinj hCc hCU
      (fun z => hD w ▸ (D w).isLocalDiffeomorph z) (hid w) (fun z => hmaps w z) x
  have hFbij : ∀ w, Bijective (F w) := fun w =>
    Manifold.bijective_implantOn hinj (hbij w) (fun z => hmaps w z) fun z hz =>
      hid w z fun hc => hz (hCU hc)
  set T : ℝ → M ≃ₘ⟮I, I⟯ M := fun w => (hloc w).diffeomorphOfBijective (hFbij w) with hT
  have hT0 : T 0 = Diffeomorph.refl I M ∞ := Diffeomorph.ext fun x => by
    show F 0 x = x
    have e : (fun z => h ((0 : ℝ), z)) = fun z => z := funext fun z => by
      simp [hh, squeezeFirst, squeezeHeight, squeezeLine]
    rw [hF]
    exact (congrArg (fun g => Manifold.implantOn q U g x) e).trans (Manifold.implantOn_id hinj x)
  have hTq : ∀ z ∈ U, T 1 (q z) = q (h (1, z)) := fun z hz =>
    Manifold.implantOn_apply hinj (fun z => h ((1 : ℝ), z)) hz
  refine ⟨T 1, o.preserves_of_diffeomorph_family T hFs hT0 1, fun x hx => ?_, fun z hz => ?_,
    fun z hz h1 h3 => ⟨h (1, z), hmaps 1 z hz, ?_, rfl, ?_, hTq z hz⟩⟩
  · refine Manifold.implantOn_of_notMem_image hinj (C := C) (hid 1) ?_
    rintro ⟨z, hz, rfl⟩
    exact (hCO hz).2 hx
  · rw [hTq z (hBU hz)]
    obtain ⟨hz₁, hz₂, hz₃⟩ := hz
    have e₃ : squeezeLine r (-1) 1 p.2.2 s z.2.2 = p.2.2 + (1 - s) * (z.2.2 - p.2.2) :=
      squeezeLine_eq hr hz₃.1 hz₃.2
    have e₁ : squeezeLine r 0 1 p.1 s z.1 = p.1 + (1 - s) * (z.1 - p.1) :=
      squeezeLine_eq hr hz₁.1 hz₁.2
    have hm : p.2.2 + (1 - s) * (z.2.2 - p.2.2) ∈ Icc (-1 : ℝ) 1 :=
      e₃ ▸ squeezeLine_mem_interval hr hc₃ hs.1 hs.2 hz₃
    have e : h (1, z) = (p.1 + (1 - s) * (z.1 - p.1), z.2.1,
        p.2.2 + (1 - s) * (z.2.2 - p.2.2)) := by
      simp [hh, squeezeFirst, squeezeHeight, ha, hb, hc, plateau_eq_one hr hz₁.1 hz₁.2,
        plateau_eq_one hr hz₂.1 hz₂.2, e₃, plateau_eq_one hr hm.1 hm.2, e₁]
    rw [e]
    refine (hδΓ (Metric.mem_cthickening_of_dist_le _ (p.1, z.2.1, p.2.2) δ _
      ⟨rfl, hz₂, rfl⟩ ?_)).2
    have hs2 : 1 - s ≤ δ / 2 := by rw [hsd, sub_sub_cancel]; exact min_le_right _ _
    have hs3 : 0 ≤ 1 - s := by linarith [hs.2]
    simp only [Prod.dist_eq, Real.dist_eq, add_sub_cancel_left, sub_self, abs_zero, abs_mul,
      abs_of_nonneg hs3]
    have d₁ : |z.1 - p.1| ≤ 2 := abs_le.2
      ⟨by linarith [hz₁.1, hp₁.2], by linarith [hz₁.2, hp₁.1]⟩
    have d₃ : |z.2.2 - p.2.2| ≤ 2 := abs_le.2
      ⟨by linarith [hz₃.1, hp₃.2], by linarith [hz₃.2, hp₃.1]⟩
    refine max_le ?_ (max_le hδ.le ?_) <;>
      nlinarith [abs_nonneg (z.1 - p.1), abs_nonneg (z.2.2 - p.2.2)]
  · exact squeezeLine_mem_interval hr hc₁ (weight_mem (hsw 1) _ _ _ _ _ _).1
      (weight_mem (hsw 1) _ _ _ _ _ _).2 h1
  · exact squeezeLine_mem_interval hr hc₃ (weight_mem (hsw 1) _ _ _ _ _ _).1
      (weight_mem (hsw 1) _ _ _ _ _ _).2 h3

end FieldTheoryResults.SurgeryHQFT

end
