/-
A concordance of knots of `ℝ³` as a link cobordism.
-/
import Canon.Lemmas.Knot.Concordance.SlabMap
import Canon.Lemmas.LevineTristram.CobordismSection
import Canon.Lemmas.LevineTristram.SpaceTime
import Canon.Lemmas.Surface.PlanarType

/-!
# The cobordism of a concordance

A concordance of knots of `ℝ³` is a map of the periodic strip; its image, oriented by the
parameters, is a link cobordism whose part in the slab is an annulus.

## Main results

* `Knot.IsConcordance.exists_linkCobordism`: the cobordism, of genus zero with two boundary
  circles.
* `Knot.Concordant.nonempty_slabSurface`: the slab surface of concordant knots.
-/

open Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Knot

/-- A vector of `ℝ³ × ℝ` as a linear form. -/
theorem sqForm_vertical : sqForm ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)) =
    (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).coprod (ContinuousLinearMap.id ℝ ℝ) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [sqForm_apply]

/-- The forms of two tangent vectors at a horizontal velocity and the upward vector. -/
theorem collarCoframe_eq_sqForm (v : EuclideanSpace ℝ (Fin 3)) :
    collarCoframe v = (sqForm (v, 0), sqForm (0, 1)) := by
  refine Prod.ext (ContinuousLinearMap.ext fun w => ?_) sqForm_vertical.symm
  simp [collarCoframe, sqForm_apply]

/-- The forms of two independent vectors are positive on them. -/
theorem wedge_sqForm_pos {a b : SpaceTime} (h : 0 < areaSq a b) :
    0 < wedge (sqForm a, sqForm b) a b := by
  rw [areaSq_eq] at h
  simp only [wedge, sqForm_comm b a]
  nlinarith

/-- A closed set of parameters in a strip of one period has a closed image. -/
theorem IsConcordance.isClosed_image {K₀ K₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) 1} {F : ℝ × ℝ → SpaceTime} (hF : IsConcordance K₀ K₁ F) (a : ℝ)
    {C : Set (ℝ × ℝ)} (hC : IsClosed C) :
    IsClosed (F '' (C ∩ Icc a (a + 2 * Real.pi) ×ˢ univ)) := by
  have hs := hF.isSlabMap
  let g : Icc a (a + 2 * Real.pi) × ℝ → SpaceTime := fun q => F (q.1, q.2)
  have hg : Continuous g :=
    hs.contDiff.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hproper : IsProperMap g := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hg, fun K hK => ?_⟩
    obtain ⟨m, hm⟩ := (hK.image continuous_snd).bddBelow
    obtain ⟨M, hM⟩ := (hK.image continuous_snd).bddAbove
    refine (isCompact_univ.prod (isCompact_Icc (a := min m 0) (b := max M 1))).of_isClosed_subset
      (hK.isClosed.preimage hg) fun q hq => ⟨mem_univ _, ?_⟩
    have h := hs.isAnnulusHeight.snd_mem_Icc ((q.1 : ℝ), q.2)
    exact ⟨(min_le_min_right 0 (hm (mem_image_of_mem _ hq))).trans h.1,
      h.2.trans (max_le_max_right 1 (hM (mem_image_of_mem _ hq)))⟩
  have hCg : IsClosed {q : Icc a (a + 2 * Real.pi) × ℝ | ((q.1 : ℝ), q.2) ∈ C} :=
    hC.preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  convert hproper.isClosedMap _ hCg using 1
  ext p
  constructor
  · rintro ⟨⟨t, u⟩, ⟨hc, ht, -⟩, rfl⟩
    exact ⟨(⟨t, ht⟩, u), hc, rfl⟩
  · rintro ⟨⟨⟨t, ht⟩, u⟩, hc, rfl⟩
    exact ⟨(t, u), ⟨hc, ht, mem_univ _⟩, rfl⟩

open Classical in
/-- The forms of the tangent frame of the strip at a point of the image of `F`. -/
def stripCoframe (F : ℝ × ℝ → SpaceTime) (p : SpaceTime) : (SpaceTime →L[ℝ] ℝ) ×
    (SpaceTime →L[ℝ] ℝ) :=
  if h : ∃ q, F q = p then
    (sqForm (fderiv ℝ F h.choose (1, 0)), sqForm (fderiv ℝ F h.choose (0, 1)))
  else 0

/-- The forms of the strip at the point of any parameter. -/
theorem IsConcordance.stripCoframe_apply {K₀ K₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) 1} {F : ℝ × ℝ → SpaceTime} (hF : IsConcordance K₀ K₁ F) (q : ℝ × ℝ) :
    stripCoframe F (F q) = (sqForm (fderiv ℝ F q (1, 0)), sqForm (fderiv ℝ F q (0, 1))) := by
  classical
  have h : ∃ r, F r = F q := ⟨q, rfl⟩
  rw [stripCoframe, dif_pos h]
  obtain ⟨k, hk⟩ := hF.isSlabMap.exists_eq_add_deck (mem_univ _) h.choose_spec
  have hd : fderiv ℝ F (q + deck k) = fderiv ℝ F q := by
    have h : (fun x => F (x + deck k)) = F := funext fun x => hF.isSlabMap.apply_add_deck x k
    rw [← fderiv_comp_add_right, h]
  rw [hk, hd]

/-- The image of an open set of parameters in an interval of one period is open in the image of
the strip. -/
theorem IsConcordance.exists_isOpen_image {K₀ K₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) 1} {F : ℝ × ℝ → SpaceTime} (hF : IsConcordance K₀ K₁ F) {a : ℝ}
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hsub : V ⊆ Ioo a (a + 2 * Real.pi) ×ˢ univ) :
    ∃ U : Set SpaceTime, IsOpen U ∧ F '' V = range F ∩ U := by
  refine ⟨(F '' (Vᶜ ∩ Icc a (a + 2 * Real.pi) ×ˢ univ))ᶜ,
    (hF.isClosed_image a hV.isClosed_compl).isOpen_compl, ?_⟩
  have hs := hF.isSlabMap
  have hper : 0 < 2 * Real.pi := by positivity
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨mem_range_self q, ?_⟩
    rintro ⟨r, ⟨hrV, hrI, -⟩, hr⟩
    obtain ⟨k, hk⟩ := hs.exists_eq_add_deck (mem_univ _) hr
    have hqI := (hsub hq).1
    have h1 : r.1 = q.1 + k * (2 * Real.pi) := congrArg Prod.fst hk
    have hk0 : k = 0 := by
      have h2 : |(k : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> nlinarith [hrI.1, hrI.2, hqI.1, hqI.2]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    rw [hk0, deck_zero, add_zero] at hk
    exact hrV (hk ▸ hq)
  · rintro ⟨⟨q, rfl⟩, hU⟩
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico hper q.1 a
    have hq' : F (q + deck k) = F q := hs.apply_add_deck q k
    by_cases hV' : q + deck k ∈ V
    · exact ⟨q + deck k, hV', hq'⟩
    · refine absurd ⟨q + deck k, ⟨hV', ?_, mem_univ _⟩, hq'⟩ hU
      rw [Prod.fst_add, deck_fst, ← zsmul_eq_mul]
      exact Ico_subset_Icc_self hk

/-- The image of the strip is the cylinder over the first knot below some positive height and
over the second above some height smaller than `1`. -/
theorem IsConcordance.exists_ends {K₀ K₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) 1} {F : ℝ × ℝ → SpaceTime} (hF : IsConcordance K₀ K₁ F) :
    ∃ ε > 0, (∀ t < ε, (∀ x, (x, t) ∈ range F ↔ x ∈ K₀.carrier) ∧
        ∀ i s, stripCoframe F (K₀ i s, t) = collarCoframe (deriv (K₀ i) s)) ∧
      ∀ t > 1 - ε, (∀ x, (x, t) ∈ range F ↔ x ∈ K₁.carrier) ∧
        ∀ i s, stripCoframe F (K₁ i s, t) = collarCoframe (deriv (K₁ i) s) := by
  have hs := hF.isSlabMap
  obtain ⟨-, -, ⟨ε₀, hε₀, hb⟩, ⟨ε₁, hε₁, ht⟩, hmid, -, -⟩ := id hF
  -- the heights over the middle of the strip stay away from `0` and `1`
  obtain ⟨η, hη, hmin, hmax⟩ : ∃ η > 0, (∀ q : ℝ × ℝ, ε₀ ≤ q.2 → η ≤ (F q).2) ∧
      ∀ q : ℝ × ℝ, q.2 ≤ 1 - ε₁ → (F q).2 ≤ 1 - η := by
    have hc : Continuous fun q : ℝ × ℝ => (F q).2 := hs.contDiff.continuous.snd
    have hK1 : IsCompact (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc ε₀ 1) :=
      isCompact_Icc.prod isCompact_Icc
    have hK2 : IsCompact (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc 0 (1 - ε₁)) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨c₁, hc₁, h1⟩ := hK1.exists_forall_le' hc.continuousOn (a := 0) fun q hq => by
      rcases hq.2.2.eq_or_lt with h | h
      · rw [(hs.isAnnulusHeight.apply_eq_one_iff q).2 h]
        exact one_pos
      · exact (hmid q.1 q.2 (hε₀.trans_le hq.2.1) h).1
    obtain ⟨c₂, hc₂, h2⟩ := hK2.exists_forall_le' (f := fun q => 1 - (F q).2)
      (continuous_const.sub hc).continuousOn (a := 0) fun q hq => by
      rcases hq.2.1.eq_or_lt with h | h
      · rw [(hs.isAnnulusHeight.apply_eq_zero_iff q).2 h.symm, sub_zero]
        exact one_pos
      · exact sub_pos.2 (hmid q.1 q.2 h (hq.2.2.trans_lt (by linarith))).2
    refine ⟨min (min c₁ c₂) (min ε₀ (min ε₁ 1)),
      lt_min (lt_min hc₁ hc₂) (lt_min hε₀ (lt_min hε₁ one_pos)), fun q hq => ?_, fun q hq => ?_⟩
    · obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico (by positivity : 0 < 2 * Real.pi) q.1 0
      rw [← hs.apply_add_deck q k]
      rcases le_or_gt q.2 1 with h | h
      · refine ((min_le_left _ _).trans (min_le_left _ _)).trans (h1 _ ⟨?_, ?_⟩)
        · rw [Prod.fst_add, deck_fst, ← zsmul_eq_mul]
          exact ⟨hk.1, by linarith [hk.2]⟩
        · rw [Prod.snd_add, deck_snd, add_zero]
          exact ⟨hq, h⟩
      · rw [hs.apply_add_deck q k, ← Prod.mk.eta (p := q), ht q.1 q.2 (by linarith)]
        have : min (min c₁ c₂) (min ε₀ (min ε₁ 1)) ≤ 1 :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        linarith
    · obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico (by positivity : 0 < 2 * Real.pi) q.1 0
      rw [← hs.apply_add_deck q k]
      rcases le_or_gt 0 q.2 with h | h
      · have h' : c₂ ≤ 1 - (F (q + deck k)).2 := h2 _ ⟨by
            rw [Prod.fst_add, deck_fst, ← zsmul_eq_mul]
            exact ⟨hk.1, by linarith [hk.2]⟩, by
            rw [Prod.snd_add, deck_snd, add_zero]
            exact ⟨h, hq⟩⟩
        linarith [(min_le_left (min c₁ c₂) (min ε₀ (min ε₁ 1))).trans (min_le_right _ _)]
      · rw [hs.apply_add_deck q k, ← Prod.mk.eta (p := q), hb q.1 q.2 (by linarith)]
        have : min (min c₁ c₂) (min ε₀ (min ε₁ 1)) ≤ 1 :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        linarith
  have hcarrier : ∀ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.carrier = range (K 0) := fun K => by
    ext x
    simp only [Link.carrier, mem_iUnion, Fin.exists_fin_one]
  have hfd : ∀ (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (I : Set ℝ), IsOpen I → (∀ t, ∀ u ∈ I, F (t, u) = (K 0 t, u)) → ∀ i s, ∀ u ∈ I,
        stripCoframe F (K i s, u) = collarCoframe (deriv (K i) s) := by
    intro K I hI h i s u hu
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [← h s u hu, hF.stripCoframe_apply]
    have hev : F =ᶠ[𝓝 (s, u)] fun q : ℝ × ℝ => (K 0 q.1, q.2) :=
      eventually_of_mem ((hI.preimage continuous_snd).mem_nhds hu) fun q hq => h q.1 q.2 hq
    rw [hev.fderiv_eq, K.fderiv_cylinderMap_fst, K.fderiv_cylinderMap_snd,
      collarCoframe_eq_sqForm]
  set ε := min η (min ε₀ ε₁)
  have hεη : ε ≤ η := min_le_left _ _
  have hεb : ε ≤ ε₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hεt : ε ≤ ε₁ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, lt_min hη (lt_min hε₀ hε₁), fun t h => ⟨fun x => ?_, fun i s =>
    hfd K₀ (Iio ε₀) isOpen_Iio hb i s t (h.trans_le hεb)⟩, fun t h => ⟨fun x => ?_, fun i s =>
    hfd K₁ (Ioi (1 - ε₁)) isOpen_Ioi ht i s t (by rw [mem_Ioi]; linarith)⟩⟩
  · rw [hcarrier]
    constructor
    · rintro ⟨q, hq⟩
      have hlt : q.2 < ε₀ := by
        by_contra hle
        have h1 := hmin q (not_lt.1 hle)
        rw [hq] at h1
        linarith
      rw [← Prod.mk.eta (p := q), hb q.1 q.2 hlt] at hq
      exact ⟨q.1, congrArg Prod.fst hq⟩
    · rintro ⟨s, rfl⟩
      exact ⟨(s, t), hb s t (h.trans_le hεb)⟩
  · rw [hcarrier]
    constructor
    · rintro ⟨q, hq⟩
      have hlt : 1 - ε₁ < q.2 := by
        by_contra hle
        have h1 := hmax q (not_lt.1 hle)
        rw [hq] at h1
        linarith
      rw [← Prod.mk.eta (p := q), ht q.1 q.2 hlt] at hq
      exact ⟨q.1, congrArg Prod.fst hq⟩
    · rintro ⟨s, rfl⟩
      exact ⟨(s, t), ht s t (by linarith)⟩

/-- **The cobordism of a concordance**: its part in the slab is an annulus. -/
theorem IsConcordance.exists_linkCobordism {K₀ K₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) 1} {F : ℝ × ℝ → SpaceTime} (hF : IsConcordance K₀ K₁ F) :
    ∃ S : LinkCobordism K₀ K₁, Surface.IsOfType S.surface 0 2 0 := by
  have hs := hF.isSlabMap
  obtain ⟨ε, hε, hb, ht⟩ := hF.exists_ends
  have hper : 0 < 2 * Real.pi := by positivity
  have hheight : ∀ q : ℝ × ℝ, (F q).2 ∈ Icc (0 : ℝ) 1 ↔ q.2 ∈ Icc (0 : ℝ) 1 := fun q => by
    constructor
    · intro h
      have h' := hs.isAnnulusHeight.snd_mem_Icc q
      exact ⟨(min_eq_right h.1).ge.trans h'.1, h'.2.trans (max_eq_right h.2).le⟩
    · intro h
      rcases h.1.eq_or_lt with h0 | h0
      · rw [(hs.isAnnulusHeight.apply_eq_zero_iff q).2 h0.symm]
        exact ⟨le_rfl, zero_le_one⟩
      rcases h.2.eq_or_lt with h1 | h1
      · rw [(hs.isAnnulusHeight.apply_eq_one_iff q).2 h1]
        exact ⟨zero_le_one, le_rfl⟩
      · obtain ⟨ha, hb⟩ := hs.isAnnulusHeight.mem_Ioo q.1 q.2 h0 h1
        exact ⟨ha.le, hb.le⟩
  -- the annulus
  have hexp : IsOpenQuotientMap Circle.exp :=
    ⟨Circle.exp_surjective, Circle.exp.continuous, Circle.isCoveringMap_exp.isOpenMap⟩
  let G : Circle × unitInterval → SpaceTime := fun z => F
      (Function.surjInv Circle.exp_surjective z.1, z.2)
  have hG : ∀ (t : ℝ) (u : unitInterval), G (Circle.exp t, u) = F (t, u) := fun t u => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1
      (Function.surjInv_eq Circle.exp_surjective (Circle.exp t))
    have : (Function.surjInv Circle.exp_surjective (Circle.exp t), (u : ℝ)) =
        ((t, (u : ℝ)) + deck k) := by
      rw [hk]
      ext <;> simp [deck]
    show F _ = _
    rw [this, hs.apply_add_deck]
  have hGc : Continuous G := by
    rw [(hexp.prodMap IsOpenQuotientMap.id).isQuotientMap.continuous_iff]
    refine (hs.contDiff.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).congr fun z => (hG z.1 z.2).symm
  have hGinj : Function.Injective G := by
    rintro ⟨z, u⟩ ⟨w, v⟩ h
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    obtain ⟨r, rfl⟩ := Circle.exp_surjective w
    rw [hG, hG] at h
    obtain ⟨k, hk⟩ := hs.exists_eq_add_deck (mem_univ _) h
    have h1 : t = r + k * (2 * Real.pi) := congrArg Prod.fst hk
    have h2 : (u : ℝ) = v := by simpa [deck] using congrArg Prod.snd hk
    exact Prod.ext (Circle.exp_eq_exp.2 ⟨k, h1⟩) (Subtype.ext h2)
  have hrange : range G = range F ∩ {p : SpaceTime | 0 ≤ p.2 ∧ p.2 ≤ 1} := by
    ext p
    constructor
    · rintro ⟨⟨z, u⟩, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      rw [hG]
      exact ⟨mem_range_self _, (hheight (t, u)).2 u.2⟩
    · rintro ⟨⟨q, rfl⟩, hq⟩
      exact ⟨(Circle.exp q.1, ⟨q.2, (hheight q).1 hq⟩), hG _ _⟩
  let S : LinkCobordism K₀ K₁ :=
    { carrier := range F
      coframe := stripCoframe F
      exists_chart' := by
        rintro p ⟨q, rfl⟩
        refine ⟨Ioo (q.1 - Real.pi) (q.1 - Real.pi + 2 * Real.pi) ×ˢ univ, F,
          ⟨isOpen_Ioo.prod isOpen_univ, hs.contDiff.contDiffOn, fun a ha b hb h => ?_,
            fun V' hV' ho => hF.exists_isOpen_image ho hV', fun r _ => ?_⟩,
          q, ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, mem_univ _⟩, rfl⟩
        · obtain ⟨k, hk⟩ := hs.exists_eq_add_deck (mem_univ _) h
          have h1 : a.1 = b.1 + k * (2 * Real.pi) := congrArg Prod.fst hk
          have h2 : |(k : ℝ)| < 1 := by
            rw [abs_lt]
            constructor <;> nlinarith [ha.1.1, ha.1.2, hb.1.1, hb.1.2]
          rw [Int.abs_lt_one_iff.1 (by exact_mod_cast h2 : |k| < 1), deck_zero, add_zero] at hk
          exact hk
        · rw [hF.stripCoframe_apply]
          refine wedge_sqForm_pos (areaSq_pos fun x y h => ?_)
          rw [← continuousLinearMap_apply_prodMk] at h
          have h0 := hs.injective_fderiv r (mem_univ _) (h.trans (map_zero _).symm)
          exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
      isCompact' := hrange ▸ isCompact_range hGc
      bottom' := ⟨ε, hε, hb⟩
      top' := ⟨ε, hε, ht⟩ }
  refine ⟨S, ?_⟩
  have h : S.surface = range G := hrange.symm
  rw [h]
  exact Surface.isOfType_cylinder.of_homeomorph
    (hGc.isClosedEmbedding hGinj).isEmbedding.toHomeomorph

/-- Concordant knots of `ℝ³` are the ends of a slab surface of genus zero. -/
theorem Concordant.nonempty_slabSurface {K₀ K₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) 1} (h : Concordant K₀ K₁) : Nonempty (SlabSurface K₀ K₁ 0) := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨S, hS⟩ := hF.exists_linkCobordism
  exact S.nonempty_slabSurface hS

end Knot
