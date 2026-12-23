/-
Linear charts in which the second derivative is definite along the linear field.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Rechart.FieldRate
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.Nearby
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Endpoint

/-!
# Strict charts of pseudo-gradients

A field linear in a chart at a critical point of a function only needs to increase it weakly to
second order.  A chart is strict when the second derivative pairs every vector with its linear
field positively.  A small multiple of the normal forms of the linear charts of a pseudo-gradient
can be added to the function so that the field stays a pseudo-gradient and these charts become
strict, while an adapted pseudo-gradient stays one too.  So two such fields share a function for
which both are strict.

## Main definitions

* `HandleCalculus.Rechart.IsStrictChart g X p i e`: a linear chart of `X` which is strict for `g`.

## Main results

* `HandleCalculus.Rechart.IsStrictChart.index_eq`: strict charts at one point have one index;
* `HandleCalculus.Rechart.exists_strict_perturbation`: the common function.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Rechart

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f g : M → ℝ} {X Y : M → EuclideanSpace ℝ (Fin n)} {p : M} {i j : ℕ}
  {e e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- A linear chart of `X` at `p` in which the second derivative of `g` at the centre pairs each
non-zero vector with its linear field of index `i` positively. -/
structure IsStrictChart (g : M → ℝ) (X : M → EuclideanSpace ℝ (Fin n)) (p : M) (i : ℕ)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) : Prop
    extends IsLinearChart X p i e where
  le : i ≤ n
  pos : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (g ∘ e.symm)) 0 v (linField i v)

/-- A strict chart at a critical point of a Morse function has the index of the point, so two of
them have the same index. -/
theorem IsStrictChart.index_eq (hg : IsMorseFunction (𝓡 n) g) (hp : IsCriticalPoint (𝓡 n) g p)
    (h : IsStrictChart g X p i e) (h' : IsStrictChart g Y p j e') : i = j := by
  obtain ⟨k, a, ha⟩ := exists_isAdaptedChart hg hp
  have hf2 : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 2 g p :=
    hg.1.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨S, hS⟩ := exists_chartHessian_eq_of_mem_maximalAtlas ha.mem_atlas ha.mem_source hf2 hp
  have key : ∀ {Z : M → EuclideanSpace ℝ (Fin n)} {m : ℕ}
      {χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))},
      IsStrictChart g Z p m χ → m = k := fun {Z m χ} hχ => by
    obtain ⟨T, hT⟩ := exists_chartHessian_eq_of_mem_maximalAtlas hχ.mem_atlas hχ.mem_source hf2 hp
    refine index_eq_of_apply_linField_nonneg hχ.le ha.le (A := T.symm.trans S) (fun v => ?_)
      fun u => (eq_or_ne u 0).elim (fun e => by simp [e]) fun hu => (hχ.pos u hu).le
    have h1 := hT (T.symm v) (T.symm v)
    rw [T.apply_symm_apply, hχ.map_center] at h1
    rw [← h1, hS, ha.map_center, ha.hessian]
    rfl
  rw [key h, key h']

omit [IsManifold (𝓡 n) ∞ M] in
/-- An adapted zero has a linear chart strict for the function. -/
theorem exists_isStrictChart_of_isAdaptedAt (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (h : IsAdaptedAt f X p) : ∃ i e, IsStrictChart f X p i e := by
  obtain ⟨i, e, he, hX⟩ := h
  obtain ⟨U, hU, hUo, hpU⟩ := _root_.eventually_nhds_iff.1 hX
  refine ⟨i, e.restr U, ⟨⟨restr_mem_maximalAtlas _ he.mem_atlas hUo, ?_, he.map_center,
    fun x hx l => ?_⟩, he.le, fun v hv => ?_⟩⟩
  · rw [e.restr_source' U hUo]
    exact ⟨he.mem_source, hpU⟩
  · rw [e.restr_source' U hUo] at hx
    exact (congrArg (fun z : EuclideanSpace ℝ (Fin n) => z l) (hU x hx.2)).trans
      (linField_apply i (e x) l)
  · rw [show f ∘ (e.restr U).symm = f ∘ e.symm from rfl, he.apply_linField hf]
    positivity

variable [T2Space M]

/-- **A common function.**  A pseudo-gradient linear in given charts and an adapted one are
pseudo-gradients of one Morse function with the same critical points, changed only in a given
compact set which holds these in its interior, for which the given charts, and charts of the same
indices for the second field, are strict. -/
theorem exists_strict_perturbation (hf : IsMorseFunction (𝓡 n) f)
    (hfin : {x | IsCriticalPoint (𝓡 n) f x}.Finite) {K : Set M} (hK : IsCompact K)
    (hKc : ∀ x, IsCriticalPoint (𝓡 n) f x → x ∈ interior K) (hX : IsPseudoGradient f X)
    {k : {p // IsCriticalPoint (𝓡 n) f p} → ℕ}
    {χ : {p // IsCriticalPoint (𝓡 n) f p} → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hk : ∀ q, k q ≤ n) (hc : ∀ q, IsLinearChart X q.1 (k q) (χ q)) (hY : IsPseudoGradient f Y)
    (had : ∀ p, IsCriticalPoint (𝓡 n) f p → IsAdaptedAt f Y p) :
    ∃ g, IsMorseFunction (𝓡 n) g ∧
      (∀ x, IsCriticalPoint (𝓡 n) g x ↔ IsCriticalPoint (𝓡 n) f x) ∧
      IsPseudoGradient g X ∧ IsPseudoGradient g Y ∧ (∀ x ∉ K, g x = f x) ∧
      ∀ q, IsStrictChart g X q.1 (k q) (χ q) ∧ ∃ e, IsStrictChart g Y q.1 (k q) e := by
  classical
  have : Finite {p // IsCriticalPoint (𝓡 n) f p} := hfin.to_subtype
  let := Fintype.ofFinite {p // IsCriticalPoint (𝓡 n) f p}
  choose w V hw hVo hpV hVs hwV hw0 using fun q : {p // IsCriticalPoint (𝓡 n) f p} =>
    (hc q).exists_formBump (s := {x | IsCriticalPoint (𝓡 n) f x} \ {q.1} ∪ (interior K)ᶜ)
      ((hfin.subset sdiff_subset).isClosed.union isOpen_interior.isClosed_compl)
      fun h => h.elim (fun h => h.2 rfl) fun h => h (hKc q.1 q.2)
  set b : M → ℝ := fun x => ∑ q, w q x
  have hb : ∀ q, ∀ᶠ x in 𝓝 q.1, x ∈ (χ q).source ∧ b x = morseForm (k q) (χ q x) := fun q => by
    have hall : ∀ᶠ x in 𝓝 q.1, ∀ q', q' ≠ q → w q' x = 0 := by
      refine eventually_all.2 fun q' => ?_
      by_cases hne : q' = q
      · exact .of_forall fun x h => absurd hne h
      · exact (hw0 q' q.1 (.inl ⟨q.2, fun h => hne (Subtype.ext h).symm⟩)).mono fun x hx _ => hx
    filter_upwards [hall, (hVo q).eventually_mem (hpV q)] with x hx hxV
    exact ⟨hVs q hxV, (Finset.sum_eq_single q (fun q' _ h => hx q' h) (by simp)).trans
      (hwV q x hxV)⟩
  set G : ℝ → M → ℝ := fun t x => f x + t * b x
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (uncurry G) :=
    (hf.1.comp contMDiff_snd).add (contMDiff_fst.mul
      ((contMDiff_finsetSum fun q _ => hw q).comp contMDiff_snd))
  have hG0 : G 0 = f := funext fun x => by simp [G]
  have hGt : ∀ t, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (G t) := contMDiff_member hG
  have hG' : ∀ t, ∀ x ∉ K, G t x = f x := fun t x hx => by
    have h0 : b x = 0 := Finset.sum_eq_zero fun q _ =>
      (hw0 q x (.inr fun h => hx (interior_subset h))).self_of_nhds
    simp [G, h0]
  have hout : ∀ t, ∀ x ∉ K, G t =ᶠ[𝓝 x] f := fun t x hx =>
    eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) fun y hy => hG' t y hy
  have hnc : ∀ t, ∀ x ∉ K, ¬IsCriticalPoint (𝓡 n) (G t) x := fun t x hx h =>
    hx (interior_subset (hKc x ⟨h.1.congr_of_eventuallyEq (hout t x hx).symm,
      (hout t x hx).mfderiv_eq.symm.trans h.2⟩))
  -- the members read in the given charts
  have hread : ∀ q, ∀ᶠ x in 𝓝 q.1, x ∈ (χ q).source ∧ ∀ t,
      fderiv ℝ (G t ∘ (χ q).symm) (χ q x) (linField (k q) (χ q x)) =
        fderiv ℝ (f ∘ (χ q).symm) (χ q x) (linField (k q) (χ q x)) + t * (2 * ‖χ q x‖ ^ 2) ∧
      (x = q.1 → fderiv ℝ (G t ∘ (χ q).symm) (χ q x) = 0) := fun q => by
    obtain ⟨O, hO, hOo, hqO⟩ := _root_.eventually_nhds_iff.1 (hb q)
    filter_upwards [hOo.eventually_mem hqO] with x hxO
    have hxs := (hO x hxO).1
    refine ⟨hxs, fun t => ?_⟩
    set y := χ q x
    have hev : G t ∘ (χ q).symm =ᶠ[𝓝 y]
        fun z => (f ∘ (χ q).symm) z + t * (0 + morseForm (k q) z) := by
      filter_upwards [(χ q).open_target.eventually_mem ((χ q).map_source hxs),
        ((χ q).continuousAt_symm ((χ q).map_source hxs)).eventually
          (hOo.eventually_mem (by rwa [(χ q).left_inv hxs]))] with z hz hzO
      simp only [G, comp_apply, zero_add, (hO _ hzO).2, (χ q).right_inv hz]
    have hd : HasFDerivAt (fun z => (f ∘ (χ q).symm) z + t * (0 + morseForm (k q) z)) _ y :=
      (((contDiffAt_comp_symm hf.1 (hc q).mem_atlas ((χ q).map_source hxs)
      ).differentiableAt (by simp)).hasFDerivAt).add
        ((hasFDerivAt_morseForm (k q) 0 y).const_mul t)
    rw [hev.fderiv_eq, hd.fderiv]
    refine ⟨?_, fun hx => ?_⟩
    · simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, PiLp.proj_apply,
        linField_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Finset.mul_sum,
        smul_eq_mul]
      refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
      linear_combination 2 * t * y l ^ 2 * morseSign_mul_self (k q) l
    · have hy : y = 0 := by simp [y, hx, (hc q).map_center]
      rw [(fderiv_comp_symm_eq_zero_iff (hc q).mem_atlas hf.1 hxs).1 (hx ▸ q.2)]
      simp [hy]
  have hcritq : ∀ t (q : {p // IsCriticalPoint (𝓡 n) f p}), IsCriticalPoint (𝓡 n) (G t) q.1 :=
    fun t q => by
      have h := (hread q).self_of_nhds
      exact (fderiv_comp_symm_eq_zero_iff (hc q).mem_atlas (hGt t) h.1).2 ((h.2 t).2 rfl)
  have hcrit : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, IsCriticalPoint (𝓡 n) (G t) x ↔
      IsCriticalPoint (𝓡 n) (G 0) x := by
    rw [hG0]
    obtain ⟨c, -, -, hciff⟩ := exists_critical_curves_of_compact hG (hG0.symm ▸ hf)
      (hG0.symm ▸ hfin) hK (.of_forall fun t => hnc t)
    filter_upwards [hciff] with t ht x
    have hfin : Finite {p // IsCriticalPoint (𝓡 n) (G 0) p} := hG0.symm ▸ ‹Finite _›
    choose m hm using fun q : {p // IsCriticalPoint (𝓡 n) (G 0) p} =>
      (ht q.1).1 (hcritq t ⟨q.1, hG0 ▸ q.2⟩)
    refine ⟨fun hx => ?_, fun hx => hcritq t ⟨x, hx⟩⟩
    obtain ⟨q, rfl⟩ := (ht x).1 hx
    have hinj : Injective m := fun a a' h => Subtype.ext (by rw [hm a, h, ← hm a'])
    obtain ⟨q', rfl⟩ := Finite.injective_iff_surjective.1 hinj q
    exact hm q' ▸ hG0 ▸ q'.2
  have hrate : Continuous fun z : ℝ × M => differential (𝓡 n) 𝓘(ℝ, ℝ) (G z.1) z.2 (X z.2) :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) (n := ∞)).continuous.comp
      ((contMDiff_tangentMap_family (g := G) hG).continuous.comp
        (continuous_fst.prodMk (hX.contMDiff_field.continuous.comp continuous_snd)))
  have hrateout : ∀ (Z : M → EuclideanSpace ℝ (Fin n)) t, ∀ x ∉ K, IsPseudoGradient f Z →
      0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (G t) x (Z x) := fun Z t x hx hZ => by
    rw [differential, (hout t x hx).mfderiv_eq]
    exact hZ.pos x fun h => hx (interior_subset (hKc x h))
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, 0 < t → ¬IsCriticalPoint (𝓡 n) f x →
      0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (G t) x (X x) := by
    refine hK.eventually_forall_of_forall_eventually fun p _ => ?_
    by_cases hp : IsCriticalPoint (𝓡 n) f p
    · refine (continuousAt_snd.eventually (hread ⟨p, hp⟩)).mono ?_
      rintro ⟨t, x⟩ ⟨hxs, hx⟩ (ht : 0 < t) hne
      rw [differential_apply_eq_fderiv (hc _) (hGt t) hxs, (hx t).1,
        ← differential_apply_eq_fderiv (hc _) hf.1 hxs]
      have := hX.pos x hne
      positivity
    · refine ((hrate.tendsto ((0 : ℝ), p)).eventually (eventually_gt_nhds ?_)).mono
        fun z hz _ _ => hz
      simpa [hG0] using hX.pos p hp
  have hYs : ∀ p, IsCriticalPoint (𝓡 n) f p → ∃ j e, IsStrictChart f Y p j e := fun p hp =>
    exists_isStrictChart_of_isAdaptedAt hf.1 (had p hp)
  choose j e he using fun q : {p // IsCriticalPoint (𝓡 n) f p} => hYs q.1 q.2
  have hYpos : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q, ∀ v, v ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (G t ∘ (e q).symm)) 0 v (linField (j q) v) := by
    refine eventually_all.2 fun q => ?_
    have h0t : (0 : EuclideanSpace ℝ (Fin n)) ∈ (e q).target :=
      (he q).map_center ▸ (e q).map_source (he q).mem_source
    have hg := ((contDiffOn_familyInChart hG (he q).mem_atlas).contDiffAt
      ((isOpen_univ.prod (e q).open_target).mem_nhds (x := ((0 : ℝ), (0 : Coords n)))
        ⟨trivial, h0t⟩)).of_le (m := 2) (WithTop.coe_le_coe.2 le_top)
    refine (Continuous.prodMk_left (0 : Coords n)).continuousAt.eventually
      ((continuousAt_fderiv_slice hg).snd.eventually
        (eventually_forall_apply_linField_pos fun u hu => ?_))
    change 0 < fderiv ℝ (fderiv ℝ (G 0 ∘ (e q).symm)) 0 u (linField (j q) u)
    rw [hG0]
    exact (he q).pos u hu
  have hYG := eventually_isPseudoGradient_of_compact hG (X := Y) (hG0.symm ▸ hY)
    (fun p hp => hG0.symm ▸ had p (hG0 ▸ hp)) hcrit hK
    (.of_forall fun t x hx => hrateout Y t x hx hY)
  have hM : ∀ᶠ t in 𝓝 (0 : ℝ), IsMorseFunction (𝓡 n) (G t) := by
    have hin : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K,
        IsCriticalPoint (𝓡 n) (G t) x → IsNondegenerateCriticalPoint (𝓡 n) (G t) x :=
      hK.eventually_forall_of_forall_eventually fun x _ =>
        (isOpen_setOf_critical_imp_nondegenerate hG).mem_nhds
          (x := ((0 : ℝ), x)) ((hG0.symm ▸ hf).2 x)
    exact hin.mono fun t ht =>
      ⟨hGt t, fun x hx => ht x (by_contra fun h => hnc t x h hx) hx⟩
  obtain ⟨t, ⟨⟨⟨⟨hmt, hct⟩, hpt⟩, hYt⟩, hYGt⟩, ht⟩ :=
    ((((((hM.and hcrit).and hpos).and hYpos).and hYG).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  replace ht : 0 < t := ht
  have hct' : ∀ x, IsCriticalPoint (𝓡 n) (G t) x ↔ IsCriticalPoint (𝓡 n) f x := by
    rwa [hG0] at hct
  have hXs : ∀ q, IsStrictChart (G t) X q.1 (k q) (χ q) := fun q => by
    refine ⟨hc q, hk q, fun v hv => ?_⟩
    have h0t : (0 : EuclideanSpace ℝ (Fin n)) ∈ (χ q).target :=
      (hc q).map_center ▸ (χ q).map_source (hc q).mem_source
    have h0 : fderiv ℝ (G t ∘ (χ q).symm) 0 = 0 := by
      rw [← (hc q).map_center]
      exact ((hread q).self_of_nhds.2 t).2 rfl
    have hle := le_apply_linField (contDiffAt_comp_symm (hGt t) (hc q).mem_atlas h0t) h0
      (i := k q) (c := 2 * t) ?_ v
    · exact lt_of_lt_of_le (by positivity) hle
    · have hs0 : (χ q).symm 0 = q.1 := by
        rw [← (hc q).map_center, (χ q).left_inv (hc q).mem_source]
      filter_upwards [(χ q).open_target.eventually_mem h0t,
        ((χ q).continuousAt_symm h0t).eventually (hs0 ▸ hread q)] with y hy hread'
      obtain ⟨hxs, hx⟩ := hread'
      have h1 := (hx t).1
      rw [(χ q).right_inv hy] at h1
      have h2 : 0 ≤ fderiv ℝ (f ∘ (χ q).symm) y (linField (k q) y) := by
        rcases eq_or_ne y 0 with rfl | hy0
        · rw [← linFieldCLM_apply, map_zero, map_zero]
        · have h3 := differential_apply_eq_fderiv (hc q) hf.1 hxs
          rw [(χ q).right_inv hy] at h3
          rw [← h3]
          by_cases hz : IsCriticalPoint (𝓡 n) f ((χ q).symm y)
          · rw [hX.eq_zero _ hz, map_zero]
          · exact (hX.pos _ hz).le
      rw [h1]
      linarith
  refine ⟨G t, hmt, hct', ⟨hX.contMDiff_field, fun p hp => hX.eq_zero p ((hct' p).1 hp),
    fun x hx => ?_⟩, hYGt, hG' t, fun q => ⟨hXs q, e q, ?_⟩⟩
  · by_cases hxK : x ∈ K
    · exact hpt x hxK ht fun h => hx ((hct' x).2 h)
    · exact hrateout X t x hxK hX
  have hY' : IsStrictChart (G t) Y q.1 (j q) (e q) := ⟨(he q).toIsLinearChart, (he q).le, hYt q⟩
  exact (hXs q).index_eq hmt ((hct' q.1).2 q.2) hY' ▸ hY'

end HandleCalculus.Rechart

end
