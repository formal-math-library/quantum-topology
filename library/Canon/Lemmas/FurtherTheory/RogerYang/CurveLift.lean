/-
Links over curves of a surface with finitely many multiple points.
-/
import Canon.Lemmas.FurtherTheory.RogerYang.Branches
import Canon.Lemmas.Skein.Wall.WallGap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Curves with finitely many multiple points carry a link

Immersed closed curves of a surface and arcs from puncture to puncture may meet each other and
themselves.  If they do so in finitely many points, then there are heights that keep the strands
apart over all these points, hence a link with vertical framing over the curves.

## Main definitions and results

* `FurtherTheory.RogerYang.multiplePoints K`: the points passed more than once.
* `FurtherTheory.RogerYang.exists_nhds_curve_inj`: in a smooth family of immersed curves the curves
  are injective near a parameter.
* `FurtherTheory.RogerYang.IsShadow.exists_isLift`: the link over the curves.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.KRel Skein.RogerYang

noncomputable section

namespace FurtherTheory.RogerYang

/-- A map that is `C¹` on a convex set of the plane with non-zero derivative in the second variable
is injective on the vertical slices near a point. -/
theorem exists_nhds_slice_inj {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ × ℝ → F} {S : Set ℝ} (hS : Convex ℝ S) {p : ℝ × ℝ} (hp : p.2 ∈ S)
    (hg : ContDiffWithinAt ℝ 1 g (univ ×ˢ S) p) {v : F} (hv : v ≠ 0)
    (hd : HasDerivWithinAt (fun t => g (p.1, t)) v S p.2) (hu : UniqueDiffWithinAt ℝ S p.2) :
    ∃ W ∈ 𝓝 p, ∀ u t t', (u, t) ∈ W → (u, t') ∈ W → t ∈ S → t' ∈ S → g (u, t) = g (u, t') →
      t = t' := by
  have hpS : p ∈ univ ×ˢ S := ⟨trivial, hp⟩
  obtain ⟨w, hw, -, -, f', hf', hc⟩ :=
    (contDiffWithinAt_succ_iff_hasFDerivWithinAt' (n := 0) (by simp)).1 (by simpa using hg)
  rw [insert_eq_of_mem hpS] at hw
  have hpw : p ∈ w := mem_of_mem_nhdsWithin hpS hw
  have hv' : f' p (0, 1) = v := by
    have h1 : HasDerivWithinAt (fun t => g (p.1, t)) (f' p (0, 1)) S p.2 :=
      (hf' p hpw).comp_hasDerivWithinAt p.2 ((hasDerivWithinAt_const p.2 S p.1).prodMk
        (hasDerivWithinAt_id p.2 S))
        (show MapsTo (fun t => (p.1, t)) S (univ ×ˢ S) from fun x hx => ⟨trivial, hx⟩)
    exact hu.eq_deriv _ h1 hd
  have hε : 0 < ‖v‖ / 2 := by positivity
  have h2 : ∀ᶠ q in 𝓝[univ ×ˢ S] p, ‖f' q - f' p‖ ≤ ‖v‖ / 2 := by
    have := hc.continuousWithinAt (Metric.ball_mem_nhds _ hε)
    filter_upwards [this] with q hq
    exact (mem_ball_iff_norm.1 hq).le
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem hw h2)
  refine ⟨Metric.ball p ρ, Metric.ball_mem_nhds _ hρ, fun u t t' ht ht' hts hts' e => ?_⟩
  have hconv : Convex ℝ (Metric.ball p ρ ∩ univ ×ˢ S) :=
    (convex_ball p ρ).inter (convex_univ.prod hS)
  have h3 := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := g) (f' := f') (φ := f' p)
    (C := ‖v‖ / 2) (fun q hq => (hf' q (hball hq).1).mono inter_subset_right)
    (fun q hq => (hball hq).2) ⟨ht, trivial, hts⟩ ⟨ht', trivial, hts'⟩
  rw [e, sub_self, zero_sub, norm_neg, Prod.mk_sub_mk, sub_self,
    show ((0 : ℝ), t' - t) = (t' - t) • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, hv', norm_smul,
    norm_smul, Prod.norm_mk] at h3
  simp only [norm_zero, norm_one, zero_le_one, sup_of_le_right, mul_one] at h3
  have h4 : ‖t' - t‖ = 0 := by
    have := norm_pos_iff.2 hv
    nlinarith [norm_nonneg (t' - t)]
  exact (sub_eq_zero.1 (norm_eq_zero.1 h4)).symm

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]

/-- In a smooth family of curves, one that is immersed at a parameter, the curves are injective
near that parameter. -/
theorem exists_nhds_curve_inj {F : ℝ × ℝ → Sbar} {S : Set ℝ} (hS : Convex ℝ S) {p : ℝ × ℝ}
    (hp : p.2 ∈ S) (hF : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 F (univ ×ˢ S) p)
    (hd : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (fun t => F (p.1, t)) S p.2 ≠ 0)
    (hu : UniqueDiffWithinAt ℝ S p.2) :
    ∃ W ∈ 𝓝 p, ∀ u t t', (u, t) ∈ W → (u, t') ∈ W → t ∈ S → t' ∈ S → F (u, t) = F (u, t') →
      t = t' := by
  set e := extChartAt (𝓡 2) (F p)
  have hg : ContDiffWithinAt ℝ 1 (e ∘ F) (univ ×ˢ S) p :=
    contMDiffWithinAt_iff_contDiffWithinAt.1 (contMDiffWithinAt_iff_target.1 hF).2
  have hmaps : MapsTo (fun t : ℝ => (p.1, t)) S (univ ×ˢ S) := fun x hx => ⟨trivial, hx⟩
  have hs : ContDiffWithinAt ℝ 1 (fun t : ℝ => (p.1, t)) S p.2 := by fun_prop
  have hc : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡 2) 1 (fun t => F (p.1, t)) S p.2 :=
    ContMDiffWithinAt.comp (t := univ ×ˢ S) p.2 hF hs.contMDiffWithinAt hmaps
  have hgc : ContDiffWithinAt ℝ 1 (fun t => (e ∘ F) (p.1, t)) S p.2 :=
    ContDiffWithinAt.comp (t := univ ×ˢ S) p.2 hg hs hmaps
  have hder := (hgc.differentiableWithinAt one_ne_zero).hasDerivWithinAt
  have hv : derivWithin (fun t => (e ∘ F) (p.1, t)) S p.2 ≠ 0 := fun h0 => hd <| by
    have h1 : fderivWithin ℝ (fun t => (e ∘ F) (p.1, t)) S p.2 = 0 :=
      ContinuousLinearMap.ext_ring (by rw [fderivWithin_derivWithin, h0]; rfl)
    rw [(hc.mdifferentiableWithinAt one_ne_zero).mfderivWithin]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, modelWithCornersSelf_coe,
      range_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, inter_univ, preimage_id,
      Function.comp_id, id_eq]
    exact h1
  obtain ⟨W, hW, h⟩ := exists_nhds_slice_inj hS hp hg hv hder hu
  exact ⟨W, hW, fun u t t' h1 h2 h3 h4 h5 => h u t t' h1 h2 h3 h4 (congrArg e h5)⟩

variable {V : Set Sbar} {n m : ℕ} {K : Fin n ⊕ Fin m → ℝ → Sbar}

/-- The points of the surface that the curves pass more than once. -/
def multiplePoints (K : Fin n ⊕ Fin m → ℝ → Sbar) : Set Sbar :=
  {x | ∃ κ κ', ∃ t ∈ coreDom (n := n) (m := m) κ, ∃ t' ∈ coreDom (n := n) (m := m) κ',
    K κ t = x ∧ K κ' t' = x ∧ ¬SameParam κ κ' t t'}

theorem convex_coreDom (κ : Fin n ⊕ Fin m) : Convex ℝ (coreDom (n := n) (m := m) κ) := by
  cases κ
  · exact convex_univ
  · exact convex_Icc 0 1

theorem uniqueDiffOn_coreDom (κ : Fin n ⊕ Fin m) :
    UniqueDiffOn ℝ (coreDom (n := n) (m := m) κ) := by
  cases κ
  · exact uniqueDiffOn_univ
  · exact uniqueDiffOn_Icc zero_lt_one

theorem IsShadow.contMDiffOn (hK : IsShadow V K) (κ : Fin n ⊕ Fin m) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ (K κ) (coreDom (n := n) (m := m) κ) := by
  cases κ
  · exact (hK.contMDiff _).contMDiffOn
  · exact hK.arcs.contMDiffOn _

theorem IsShadow.mfderivWithin_ne (hK : IsShadow V K) {κ : Fin n ⊕ Fin m} {t : ℝ}
    (ht : t ∈ coreDom (n := n) (m := m) κ) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (K κ) (coreDom (n := n) (m := m) κ) t ≠ 0 := by
  rcases κ with i | j
  · simpa only [coreDom_inl, mfderivWithin_univ] using hK.mfderiv_ne i t
  · intro h
    have := hK.arcs.injective_deriv j t ht (a₁ := (1 : ℝ)) (a₂ := (0 : ℝ)) (by
      rw [show mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (K (Sum.inr j)) (Icc 0 1) t = 0 from h]; rfl)
    exact one_ne_zero (α := ℝ) this

/-- A point of the surface is passed finitely often. -/
theorem IsShadow.finite_preimage (hK : IsShadow V K) (κ : Fin n ⊕ Fin m) (x : Sbar) :
    {t | t ∈ Icc (0 : ℝ) 1 ∧ K κ t = x}.Finite := by
  have h : ({t | K κ t = x} ∩ Icc (0 : ℝ) 1).Finite := by
    refine (isCompact_Icc (a := (0 : ℝ)) (b := 1)).induction_on
      (p := fun s => ({t | K κ t = x} ∩ s ∩ Icc (0 : ℝ) 1).Finite) ?_ ?_ ?_ ?_ |>.subset ?_
    · simp
    · exact fun s t hst h => h.subset (by gcongr)
    · intro s t hs ht
      rw [inter_union_distrib_left, union_inter_distrib_right]
      exact hs.union ht
    · intro t₀ ht₀
      have hS := Icc_subset_coreDom (n := n) (m := m) κ ht₀
      have hs : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ)
          (univ ×ˢ coreDom (n := n) (m := m) κ) (0, t₀) :=
        contDiff_snd.contDiffWithinAt.contMDiffWithinAt
      obtain ⟨W, hW, h⟩ := exists_nhds_curve_inj (F := fun q : ℝ × ℝ => K κ q.2)
        (convex_coreDom κ) (p := (0, t₀)) hS
        ((ContMDiffWithinAt.comp (t := coreDom (n := n) (m := m) κ) (0, t₀)
          (hK.contMDiffOn κ t₀ hS) hs fun q hq => hq.2).of_le (by simp)) (hK.mfderivWithin_ne hS)
        (uniqueDiffOn_coreDom κ _ hS)
      have h1 : Prod.mk (0 : ℝ) ⁻¹' W ∈ 𝓝 t₀ := (Continuous.prodMk_right (0 : ℝ)).continuousAt hW
      refine ⟨_, mem_nhdsWithin_of_mem_nhds h1, Set.Subsingleton.finite ?_⟩
      rintro t ⟨⟨e, ht⟩, ht'⟩ s ⟨⟨e', hs⟩, hs'⟩
      exact h 0 t s ht hs (Icc_subset_coreDom κ ht') (Icc_subset_coreDom κ hs') (e.trans e'.symm)
    · exact fun t ht => ⟨⟨ht.1, ht.2⟩, ht.2⟩
  exact h.subset fun t ht => ⟨ht.2, ht.1⟩

/-- A cosine separates finitely many points of a circle. -/
theorem exists_cos_separates {T : Set ℝ} (hT : T.Finite) :
    ∃ θ : ℝ, ∀ t ∈ T, ∀ t' ∈ T,
      Real.cos (2 * Real.pi * (t - θ)) = Real.cos (2 * Real.pi * (t' - θ)) →
        ∃ z : ℤ, t' = t + z := by
  have hB : (⋃ t ∈ T, ⋃ t' ∈ T, range fun z : ℤ => (t + t' - z) / 2).Countable :=
    hT.countable.biUnion fun t _ => hT.countable.biUnion fun t' _ => countable_range _
  obtain ⟨θ, hθ⟩ := (Set.Countable.dense_compl ℝ hB).nonempty
  refine ⟨θ, fun t ht t' ht' h => ?_⟩
  obtain ⟨z, hz | hz⟩ := Real.cos_eq_cos_iff.1 h
  · refine ⟨z, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
    linarith
  · refine absurd ?_ hθ
    refine mem_biUnion ht (mem_biUnion ht' ⟨z, ?_⟩)
    have : t' - θ = z - (t - θ) := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
    show (t + t' - z) / 2 = θ
    linarith

/-- **Curves with finitely many multiple points carry a link.** -/
theorem IsShadow.exists_isLift (hK : IsShadow V K) (hf : (multiplePoints K).Finite) :
    ∃ H r, IsLift K H r := by
  -- the parameters of the multiple points
  let P : Fin n ⊕ Fin m → Set ℝ := fun κ => {t | t ∈ Icc (0 : ℝ) 1 ∧ K κ t ∈ multiplePoints K}
  have hP : ∀ κ, (P κ).Finite := fun κ =>
    (hf.biUnion fun x _ => hK.finite_preimage κ x).subset fun t ht =>
      mem_biUnion ht.2 ⟨ht.1, rfl⟩
  obtain ⟨θ, hθ⟩ := exists_cos_separates (finite_iUnion hP)
  -- the heights
  let c : Fin n ⊕ Fin m → ℕ := Sum.elim (fun i => i) fun j => n + j
  have hc : Function.Injective c := by
    rintro (i | j) (i' | j') h
    · exact congrArg _ (Fin.ext h)
    · have : (i : ℕ) = n + j' := h
      omega
    · have : n + (j : ℕ) = i' := h
      omega
    · have : n + (j : ℕ) = n + j' := h
      exact congrArg _ (Fin.ext (by omega))
  let w : Fin n ⊕ Fin m → ℝ → ℝ :=
    Sum.elim (fun _ t => Real.cos (2 * Real.pi * (t - θ))) fun _ t => t
  let H : Fin n ⊕ Fin m → ℝ → ℝ := fun κ t => 3 * c κ + w κ t
  have hw : ∀ κ, ∀ t ∈ coreDom (n := n) (m := m) κ, |w κ t| ≤ 1 := by
    rintro (i | j) t ht
    · exact Real.abs_cos_le_one _
    show |t| ≤ 1
    · exact abs_le.2 ⟨by linarith [(show t ∈ Icc (0 : ℝ) 1 from ht).1], ht.2⟩
  -- the points of the fundamental domain
  have hred : ∀ κ, ∀ t ∈ coreDom (n := n) (m := m) κ, ∃ s ∈ Icc (0 : ℝ) 1,
      SameParam (n := n) (m := m) κ κ t s ∧ H κ s = H κ t := by
    rintro (i | j) t ht
    · refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
        ⟨rfl, .inr ⟨rfl, -⌊t⌋, by rw [Int.fract]; push_cast; ring⟩⟩, ?_⟩
      show 3 * (c (.inl i) : ℝ) + Real.cos (2 * Real.pi * (Int.fract t - θ)) =
        3 * (c (.inl i) : ℝ) + Real.cos (2 * Real.pi * (t - θ))
      rw [Int.fract, show 2 * Real.pi * (t - ⌊t⌋ - θ) =
        2 * Real.pi * (t - θ) - ⌊t⌋ * (2 * Real.pi) by ring, Real.cos_sub_int_mul_two_pi]
    · exact ⟨t, ht, .rfl, rfl⟩
  have hne : ∀ κ κ', ∀ t ∈ P κ, ∀ t' ∈ P κ', ¬SameParam κ κ' t t' → H κ t ≠ H κ' t' := by
    intro κ κ' t ht t' ht' hs he
    by_cases hκ : κ = κ'
    · subst hκ
      have he' : w κ t = w κ t' := add_left_cancel he
      rcases κ with i | j
      · obtain ⟨z, hz⟩ := hθ t (mem_iUnion.2 ⟨_, ht⟩) t' (mem_iUnion.2 ⟨_, ht'⟩) he'
        exact hs ⟨rfl, .inr ⟨rfl, z, hz⟩⟩
      · exact hs ⟨rfl, .inl he'⟩
    · have h1 := abs_le.1 (hw κ t (Icc_subset_coreDom κ ht.1))
      have h2 := abs_le.1 (hw κ' t' (Icc_subset_coreDom κ' ht'.1))
      have he' : 3 * (c κ : ℝ) + w κ t = 3 * c κ' + w κ' t' := he
      rcases lt_or_gt_of_ne (hc.ne hκ) with h | h
      · have : (c κ : ℝ) + 1 ≤ c κ' := by exact_mod_cast h
        linarith
      · have : (c κ' : ℝ) + 1 ≤ c κ := by exact_mod_cast h
        linarith
  -- the width
  have hD : {d : ℝ | ∃ κ κ', ∃ t ∈ P κ, ∃ t' ∈ P κ', |H κ t - H κ' t'| = d}.Finite := by
    refine (finite_iUnion fun κ => finite_iUnion fun κ' => ((hP κ).prod (hP κ')).image
      fun q : ℝ × ℝ => |H κ q.1 - H κ' q.2|).subset ?_
    rintro _ ⟨κ, κ', t, ht, t', ht', rfl⟩
    exact mem_iUnion.2 ⟨κ, mem_iUnion.2 ⟨κ', (t, t'), ⟨ht, ht'⟩, rfl⟩⟩
  obtain ⟨δ, hδ, hmin⟩ := exists_min_image (insert 1 ({d : ℝ | ∃ κ κ', ∃ t ∈ P κ, ∃ t' ∈ P κ',
    |H κ t - H κ' t'| = d} ∩ Ioi 0)) id ((hD.subset inter_subset_left).insert 1)
    ⟨1, mem_insert _ _⟩
  have hδ0 : 0 < δ := by
    rcases hδ with rfl | hδ
    · exact one_pos
    · exact hδ.2
  refine ⟨H, δ / 3, by positivity, fun i => ?_, fun i t => ?_, fun j => ?_,
    fun κ κ' t ht t' ht' e hs => ?_⟩
  · exact contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul
      (contDiff_id.sub contDiff_const)))
  · show 3 * (c (.inl i) : ℝ) + Real.cos (2 * Real.pi * (t + 1 - θ)) =
      3 * (c (.inl i) : ℝ) + Real.cos (2 * Real.pi * (t - θ))
    rw [show 2 * Real.pi * (t + 1 - θ) = 2 * Real.pi * (t - θ) + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  · exact (contDiff_const.add contDiff_id).contDiffOn
  · obtain ⟨s, hs1, hts, hH⟩ := hred κ t ht
    obtain ⟨s', hs1', hts', hH'⟩ := hred κ' t' ht'
    have hss : ¬SameParam κ κ' s s' := fun h =>
      hs (SameParam.trans (SameParam.trans hts h) (SameParam.symm hts'))
    have e1 : K κ s = K κ t := (hK.eq_of_sameParam hts).symm
    have e2 : K κ' s' = K κ' t' := (hK.eq_of_sameParam hts').symm
    have hx : K κ t ∈ multiplePoints K := ⟨κ, κ', t, ht, t', ht', rfl, e.symm, hs⟩
    have hsP : s ∈ P κ := ⟨hs1, e1 ▸ hx⟩
    have hsP' : s' ∈ P κ' := ⟨hs1', by rw [e2, ← e]; exact hx⟩
    have h1 := hmin _ (.inr ⟨⟨κ, κ', s, hsP, s', hsP', rfl⟩,
      abs_pos.2 (sub_ne_zero.2 (hne κ κ' s hsP s' hsP' hss))⟩)
    rw [← hH, ← hH']
    have h2 : δ ≤ |H κ s - H κ' s'| := h1
    linarith

end FurtherTheory.RogerYang
