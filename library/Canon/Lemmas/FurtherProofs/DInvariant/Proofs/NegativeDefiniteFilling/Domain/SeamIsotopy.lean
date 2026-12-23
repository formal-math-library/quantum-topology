import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Domain.TubeReading
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.LoopSurgery.TubeFrame

/-!
# Changing a pair on a collar

A pair read in a frame along a collar with no puncture is deformed there, off the end, to one
that arrives at a given field `K 0` on the end away from one point `x₀`, `K` being a path of
positive structures to the reading on the end: the path runs on the part of height below
`τ δ (y)` at time `τ`, where `δ` vanishes at `x₀` alone, and the reading is pushed above it.

## Main definitions

* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.seamBlend`: the field at one time.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.exists_seamIsotopy`: the deformation.
-/

open Set Filter Function

open scoped Manifold ContDiff Topology

open FloerAnalysis.LoopSurgery FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery Manifold

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

namespace LoopSurgery

variable {Y : Type*}

/-- Below the height `d` the path `K`, above it the field `M` pushed off the band. -/
def seamBlend (K : ℝ → Y → TubeVector →L[ℝ] TubeVector) (M : ℝ × Y → TubeVector →L[ℝ] TubeVector)
    (d s : ℝ) (y : Y) : TubeVector →L[ℝ] TubeVector :=
  if d ≤ s then M (max 0 (min s (2 * (s - d))), y) else K (s / d) y

variable {K : ℝ → Y → TubeVector →L[ℝ] TubeVector} {M : ℝ × Y → TubeVector →L[ℝ] TubeVector}

/-- At twice the height of the band and above nothing changes. -/
theorem seamBlend_of_le {d s : ℝ} (hd : 0 ≤ d) (hs : 2 * d ≤ s) (y : Y) :
    seamBlend K M d s y = M (s, y) := by
  rw [seamBlend, if_pos (by linarith), min_eq_left (by linarith), max_eq_right (by linarith)]

/-- The values are values of the field or of the path. -/
theorem seamBlend_cases {d s : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s) (y : Y) :
    (∃ u ∈ Icc 0 s, seamBlend K M d s y = M (u, y)) ∨
      (0 < d ∧ ∃ u, seamBlend K M d s y = K u y) := by
  by_cases h : d ≤ s
  · exact Or.inl ⟨_, ⟨le_max_left _ _, max_le hs (min_le_left _ _)⟩, if_pos h⟩
  · exact Or.inr ⟨lt_of_le_of_ne hd fun h0 => h (h0 ▸ hs), _, if_neg h⟩

/-- The blend is continuous off the singular end points. -/
theorem continuousOn_seamBlend [TopologicalSpace Y] {r : ℝ}
    (hM : ContinuousOn M (Ico 0 r ×ˢ univ)) {x₀ : Y}
    (hK : ContinuousOn (uncurry K) (univ ×ˢ {x₀}ᶜ)) (hK1 : ∀ y ≠ x₀, K 1 y = M (0, y))
    {δ : Y → ℝ} (hδc : Continuous δ) (hδ0 : ∀ y, 0 ≤ δ y) (hδx : δ x₀ = 0) :
    ContinuousOn (fun q : ℝ × ℝ × Y => seamBlend K M (q.1 * δ q.2.2) q.2.1 q.2.2)
      {q | 0 ≤ q.1 ∧ q.2.1 ∈ Ico 0 r ∧ ¬(q.1 * δ q.2.2 = 0 ∧ q.2.1 = 0)} := by
  set D : Set (ℝ × ℝ × Y) :=
    {q | 0 ≤ q.1 ∧ q.2.1 ∈ Ico 0 r ∧ ¬(q.1 * δ q.2.2 = 0 ∧ q.2.1 = 0)}
  have hd : Continuous fun q : ℝ × ℝ × Y => q.1 * δ q.2.2 := by fun_prop
  have hs : Continuous fun q : ℝ × ℝ × Y => q.2.1 := by fun_prop
  have hlow : ∀ q ∈ D, q.2.1 ≤ q.1 * δ q.2.2 → 0 < q.1 * δ q.2.2 ∧ q.2.2 ≠ x₀ := by
    intro q hq hle
    have h0 : q.1 * δ q.2.2 ≠ 0 := fun h0 => hq.2.2 ⟨h0, le_antisymm (hle.trans h0.le) hq.2.1.1⟩
    exact ⟨lt_of_le_of_ne (mul_nonneg hq.1 (hδ0 _)) h0.symm,
      fun hy => h0 (by rw [hy, hδx, mul_zero])⟩
  refine ContinuousOn.if (fun q hq => ?_) ?_ ?_
  · have he : q.1 * δ q.2.2 = q.2.1 := frontier_le_subset_eq hd hs hq.2
    obtain ⟨hpos, hy⟩ := hlow q hq.1 he.ge
    rw [he, div_self (by rw [← he]; exact hpos.ne'), hK1 _ hy, sub_self, mul_zero,
      min_eq_right hq.1.2.1.1, max_self]
  · have hc : Continuous fun q : ℝ × ℝ × Y =>
        ((max 0 (min q.2.1 (2 * (q.2.1 - q.1 * δ q.2.2))), q.2.2) : ℝ × Y) := by fun_prop
    exact hM.comp hc.continuousOn fun q hq =>
      ⟨⟨le_max_left _ _, (max_le hq.1.2.1.1 (min_le_left _ _)).trans_lt hq.1.2.1.2⟩, trivial⟩
  · have hcl : closure {q : ℝ × ℝ × Y | ¬q.1 * δ q.2.2 ≤ q.2.1} ⊆
        {q | q.2.1 ≤ q.1 * δ q.2.2} :=
      closure_minimal (fun q hq => (not_le.1 hq).le) (isClosed_le hs hd)
    exact hK.comp ((hs.continuousOn.div hd.continuousOn fun q hq =>
        (hlow q hq.1 (hcl hq.2)).1.ne').prodMk (by fun_prop : Continuous fun q : ℝ × ℝ × Y =>
          q.2.2).continuousOn)
      fun q hq => ⟨trivial, (hlow q hq.1 (hcl hq.2)).2⟩

end LoopSurgery

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}
  {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
  {c : EuclideanHalfSpace 1 × Y → X}
  {A : ∀ p, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (c p)}

/-- **A pair is deformed near a collar, off its end, to take given values there off one
point.** -/
theorem exists_seamIsotopy (hc : Topology.IsOpenEmbedding c) (hA : IsTubeReading oX c A)
    (S : AlmostComplexPair oX) {r : ℝ} (hr : 0 < r)
    (hP : ∀ p, halfLineCoord p.1 < r → c p ∉ S.punctures) {x₀ : Y} {δ : Y → ℝ}
    (hδc : Continuous δ) (hδ0 : ∀ y, 0 ≤ δ y) (hδr : ∀ y, δ y ≤ r / 4) (hδx : δ x₀ = 0)
    (hδne : ∀ y ≠ x₀, δ y ≠ 0) {K : ℝ → Y → TubeVector →L[ℝ] TubeVector}
    (hK : ContinuousOn (uncurry K) (univ ×ˢ {x₀}ᶜ))
    (hKsq : ∀ u, ∀ y ≠ x₀, ∀ v, K u y (K u y v) = -v)
    (hKpos : ∀ u, ∀ y ≠ x₀, IsPositiveTubeMap (K u y))
    (hK1 : ∀ y ≠ x₀, K 1 y = tubeRead (A (halfLineMk 0, y)) (S.J (c (halfLineMk 0, y)))) :
    ∃ H : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x,
      IsAlmostComplexFamilyOn oX ((S.punctures : Set X) ∪ c '' {p | halfLineCoord p.1 = 0})ᶜ H ∧
      (∀ x ∉ c '' {p | halfLineCoord p.1 = 0}, H 0 x = S.J x) ∧
      IsAlmostComplexFamilyOn oX ((S.punctures : Set X) ∪ {c (halfLineMk 0, x₀)})ᶜ (fun _ => H 1) ∧
      (∀ τ, ∀ x ∉ c '' {p | halfLineCoord p.1 < r}, H τ x = S.J x) ∧
      ∀ y ≠ x₀, tubeRead (A (halfLineMk 0, y)) (H 1 (c (halfLineMk 0, y))) = K 0 y := by
  classical
  set O := c '' {p | halfLineCoord p.1 < r} with hOdef
  set M : ℝ × Y → TubeVector →L[ℝ] TubeVector := fun q =>
    tubeRead (A (halfLineMk q.1, q.2)) (S.J (c (halfLineMk q.1, q.2)))
  let val : ℝ → EuclideanHalfSpace 1 × Y → TubeVector →L[ℝ] TubeVector := fun τ p =>
    seamBlend K M (τ * δ p.2) (halfLineCoord p.1) p.2
  let H : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x := fun τ x =>
    if x ∈ O then (tubeWrite (A (invFun c x)) (val τ (invFun c x)) :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) else S.J x
  have hJc := S.isAlmostComplex
  have hsqJ : ∀ p : EuclideanHalfSpace 1 × Y, halfLineCoord p.1 < r →
      ∀ v, S.J (c p) (S.J (c p) v) = -v := fun p hp =>
    (hJc.2 0 (left_mem_Icc.2 zero_le_one) _ (hP p hp)).1
  have hMp : ∀ u ∈ Ico (0 : ℝ) r, ∀ y, (∀ v, M (u, y) (M (u, y) v) = -v) ∧
      IsPositiveTubeMap (M (u, y)) := fun u hu y => by
    have hp : halfLineCoord (halfLineMk u) < r := by
      rw [halfLineCoord_mk_of_nonneg hu.1]; exact hu.2
    exact ⟨hA.tubeRead_sq _ (hsqJ (_, y) hp), (hA.isPositiveTubeMap_iff _ (hsqJ (_, y) hp)).2
      (hJc.2 0 (left_mem_Icc.2 zero_le_one) _ (hP (_, y) hp)).2⟩
  have hMc : ContinuousOn M (Ico 0 r ×ˢ univ) := by
    have hg : Continuous fun q : ℝ × Y => (halfLineMk q.1, q.2) :=
      (continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd
    refine (hA.comp hg).continuousOn_tubeRead fun v => ?_
    refine hJc.1.comp (f := fun q : ℝ × Y => ((0 : ℝ),
      (⟨c (halfLineMk q.1, q.2), A (halfLineMk q.1, q.2) v⟩ : TangentBundle (𝓡∂ 4) X))) ?_ ?_
    · exact (continuous_const.prodMk
        (hA.continuous.comp (hg.prodMk continuous_const))).continuousOn
    · intro q hq
      refine ⟨left_mem_Icc.2 zero_le_one, hP (halfLineMk q.1, q.2) ?_⟩
      rw [halfLineCoord_mk_of_nonneg hq.1.1]
      exact hq.1.2
  have hblend := continuousOn_seamBlend hMc hK
    (fun y hy => (hK1 y hy).trans rfl) hδc hδ0 hδx
  have hval : ∀ p : EuclideanHalfSpace 1 × Y, halfLineCoord p.1 < r → ∀ τ, 0 ≤ τ →
      (∀ v, val τ p (val τ p v) = -v) ∧ IsPositiveTubeMap (val τ p) := fun p hp τ hτ => by
    have hs := halfLineCoord_nonneg p.1
    have hd := mul_nonneg hτ (hδ0 p.2)
    rcases seamBlend_cases (K := K) (M := M) hd hs p.2 with ⟨u, hu, e⟩ | ⟨hpos, u, e⟩
    · simp only [val, e]
      exact hMp u ⟨hu.1, hu.2.trans_lt hp⟩ p.2
    · have hy : p.2 ≠ x₀ := fun h => by rw [h, hδx, mul_zero] at hpos; exact lt_irrefl _ hpos
      simp only [val, e]
      exact ⟨hKsq u _ hy, hKpos u _ hy⟩
  have hHO : ∀ τ, ∀ x ∈ O, (H τ x : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) =
      tubeWrite (A (invFun c x)) (val τ (invFun c x)) := fun τ x hx => if_pos hx
  have hHn : ∀ τ, ∀ x ∉ O, H τ x = S.J x := fun τ x hx => if_neg hx
  have hHp : ∀ τ p, halfLineCoord p.1 < r → H τ (c p) = tubeWrite (A p) (val τ p) :=
    fun τ p hp => by
      have key : ∀ z, z = p → (tubeWrite (A z) (val τ z) :
          EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) = tubeWrite (A p) (val τ p) :=
        fun z hz => by rw [hz]
      exact (hHO τ (c p) ⟨p, hp, rfl⟩).trans (key _ (leftInverse_invFun hc.injective p))
  have hfam : ∀ (U : Set X) (T : Set ℝ), T ⊆ Icc 0 1 → (∀ x ∈ U, x ∉ S.punctures) →
      (∀ τ ∈ T, ∀ p, halfLineCoord p.1 < r → c p ∈ U →
        ¬(τ * δ p.2 = 0 ∧ halfLineCoord p.1 = 0)) →
      ContinuousOn (fun q : ℝ × TangentBundle (𝓡∂ 4) X =>
          (⟨q.2.1, H q.1 q.2.1 q.2.2⟩ : TangentBundle (𝓡∂ 4) X))
        (T ×ˢ (Bundle.TotalSpace.proj ⁻¹' U)) ∧
      ∀ τ ∈ T, ∀ x ∈ U, (∀ v, H τ x (H τ x v) = -v) ∧ InducesOrientationAt oX x (H τ x) := by
    intro U T hT hUP hbad
    have hO : IsOpen O := hc.isOpenMap _
      (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)
    constructor
    · rintro ⟨τ₀, x₀', v₀⟩ ⟨hτ₀, hx₀⟩
      set D := T ×ˢ (Bundle.TotalSpace.proj ⁻¹' U : Set (TangentBundle (𝓡∂ 4) X))
      have hproj : Continuous fun q : ℝ × TangentBundle (𝓡∂ 4) X => q.2.1 :=
        (FiberBundle.continuous_proj _ _).comp continuous_snd
      by_cases hxO : x₀' ∈ O
      · let D' := D ∩ {q | q.2.1 ∈ O}
        suffices ContinuousOn (fun q : ℝ × TangentBundle (𝓡∂ 4) X =>
            (⟨q.2.1, H q.1 q.2.1 q.2.2⟩ : TangentBundle (𝓡∂ 4) X)) D' from
          ((this _ ⟨⟨hτ₀, hx₀⟩, hxO⟩).mono_of_mem_nhdsWithin
            (inter_mem_nhdsWithin _ ((hO.preimage hproj).mem_nhds hxO)))
        rw [continuousOn_iff_continuous_domRestrict]
        let e := hc.isEmbedding.toHomeomorph
        let g : D' → EuclideanHalfSpace 1 × Y := fun q => invFun c q.1.2.1
        have hgc : ∀ q : D', c (g q) = q.1.2.1 := fun q =>
          invFun_eq (by obtain ⟨p, -, hp⟩ := q.2.2; exact ⟨p, hp⟩)
        have hg : Continuous g := by
          rw [hc.isEmbedding.continuous_iff]
          exact (hproj.comp continuous_subtype_val).congr fun q => (hgc q).symm
        have hgr : ∀ q : D', halfLineCoord (g q).1 < r := fun q => by
          obtain ⟨p, hp, hpq⟩ := q.2.2
          rwa [hc.injective ((hgc q).trans hpq.symm)]
        have hvc : Continuous fun q : D' => val q.1.1 (g q) := by
          refine hblend.comp_continuous (f := fun q : D' =>
            ((q.1.1, halfLineCoord (g q).1, (g q).2) : ℝ × ℝ × Y)) ?_ fun q => ⟨(hT q.2.1.1).1,
              ⟨halfLineCoord_nonneg _, hgr q⟩, hbad _ q.2.1.1 _ (hgr q) ?_⟩
          · exact (continuous_fst.comp continuous_subtype_val).prodMk
              ((continuous_halfLineCoord.comp hg.fst).prodMk hg.snd)
          · rw [hgc]; exact q.2.1.2
        have hu : Continuous fun q : D' =>
            (⟨c (g q), q.1.2.2⟩ : TangentBundle (𝓡∂ 4) X) :=
          (continuous_snd.comp continuous_subtype_val).congr fun q =>
            tangentBundle_mk_eq (hgc q).symm rfl
        refine continuous_iff_continuousAt.2 fun q => ?_
        have h1 := (hA.comp hg).continuousWithinAt_tubeWrite (z₀ := q)
          hvc.continuousWithinAt (s := univ) hu.continuousWithinAt
        rw [continuousWithinAt_univ] at h1
        refine h1.congr (Eventually.of_forall fun q' => ?_)
        refine tangentBundle_mk_eq (hgc q') ?_
        exact (congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) =>
          L q'.1.2.2) (hHO q'.1.1 _ q'.2.2)).symm
      · let F := c '' {p | halfLineCoord p.1 ≤ r / 2}
        have hF : IsClosed F := by
          refine (IsCompact.image ?_ hc.continuous).isClosed
          have he : {p : EuclideanHalfSpace 1 × Y | halfLineCoord p.1 ≤ r / 2} =
              ((fun s => halfLineMk s) '' Icc 0 (r / 2)) ×ˢ univ := by
            ext p
            refine ⟨fun hp => ⟨⟨_, ⟨halfLineCoord_nonneg _, hp⟩, halfLineMk_coord _⟩, trivial⟩, ?_⟩
            rintro ⟨⟨s, hs, e⟩, -⟩
            show halfLineCoord p.1 ≤ r / 2
            rw [← e, halfLineCoord_mk_of_nonneg hs.1]
            exact hs.2
          rw [he]
          exact (isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ
        have hxF : x₀' ∉ F := fun ⟨p, hp, e⟩ =>
          hxO ⟨p, (show halfLineCoord p.1 < r from lt_of_le_of_lt hp (by linarith)), e⟩
        have hout : ∀ q ∈ D, q.2.1 ∉ F →
            (⟨q.2.1, H q.1 q.2.1 q.2.2⟩ : TangentBundle (𝓡∂ 4) X) = ⟨q.2.1, S.J q.2.1 q.2.2⟩ := by
          intro q hq hqF
          refine congrArg (Bundle.TotalSpace.mk q.2.1) ?_
          by_cases hq2 : q.2.1 ∈ O
          · have hpe : c (invFun c q.2.1) = q.2.1 := invFun_eq (by
              obtain ⟨p, -, hp⟩ := hq2; exact ⟨p, hp⟩)
            have hlt : r / 2 < halfLineCoord (invFun c q.2.1).1 :=
              not_le.1 fun hle => hqF ⟨_, hle, hpe⟩
            have he : val q.1 (invFun c q.2.1) =
                tubeRead (A (invFun c q.2.1)) (S.J (c (invFun c q.2.1))) := by
              refine (seamBlend_of_le (mul_nonneg (hT hq.1).1 (hδ0 _)) ?_ _).trans ?_
              · nlinarith [(hT hq.1).2, hδ0 (invFun c q.2.1).2, hδr (invFun c q.2.1).2]
              · show tubeRead (A (halfLineMk _, _)) (S.J (c (halfLineMk _, _))) = _
                rw [halfLineMk_coord]
            refine congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) =>
              L q.2.2) ((hHO _ _ hq2).trans ?_)
            rw [he, hA.tubeWrite_tubeRead]
            have key : ∀ z, z = q.2.1 → (S.J z : EuclideanSpace ℝ (Fin 4) →L[ℝ]
                EuclideanSpace ℝ (Fin 4)) = S.J q.2.1 := fun z hz => by rw [hz]
            exact key _ hpe
          · rw [hHn _ _ hq2]
        have hJ : ContinuousWithinAt (fun q : ℝ × TangentBundle (𝓡∂ 4) X =>
            (⟨q.2.1, S.J q.2.1 q.2.2⟩ : TangentBundle (𝓡∂ 4) X)) D (τ₀, ⟨x₀', v₀⟩) :=
          (hJc.1.mono (prod_mono hT fun q hq => hUP _ hq)) _ ⟨hτ₀, hx₀⟩
        refine hJ.congr_of_eventuallyEq ?_ (hout _ ⟨hτ₀, hx₀⟩ hxF)
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((hF.isOpen_compl.preimage hproj).mem_nhds hxF)] with q hq hqF using hout q hq hqF
    · intro τ hτ x hx
      by_cases hxO : x ∈ O
      · obtain ⟨p, hp, rfl⟩ := hxO
        rw [hHp τ p hp]
        obtain ⟨hsq, hpos⟩ := hval p hp τ (hT hτ).1
        refine ⟨hA.tubeWrite_sq p hsq, (hA.isPositiveTubeMap_iff p (hA.tubeWrite_sq p hsq)).1 ?_⟩
        rw [hA.tubeRead_tubeWrite]
        exact hpos
      · rw [hHn τ x hxO]
        exact hJc.2 0 (left_mem_Icc.2 zero_le_one) x (hUP x hx)
  refine ⟨H, ?_, fun x hx => ?_, ?_, fun τ x hx => if_neg hx, fun y hy => ?_⟩
  · obtain ⟨h1, h2⟩ := hfam ((S.punctures : Set X) ∪ c '' {p | halfLineCoord p.1 = 0})ᶜ (Icc 0 1) subset_rfl
      (fun x hx h => hx (Or.inl h))
      fun τ _ p _ hpU h => hpU (Or.inr ⟨p, h.2, rfl⟩)
    exact ⟨h1, h2⟩
  · by_cases hxO : x ∈ O
    · obtain ⟨p, hp, rfl⟩ := hxO
      rw [hHp 0 p hp]
      have he : val 0 p = tubeRead (A p) (S.J (c p)) := by
        have hs : 0 < halfLineCoord p.1 :=
          lt_of_le_of_ne (halfLineCoord_nonneg _) fun h => hx ⟨p, h.symm, rfl⟩
        refine (seamBlend_of_le (by simp) (by simp [hs.le]) _).trans ?_
        show tubeRead (A (halfLineMk _, _)) (S.J (c (halfLineMk _, _))) = _
        rw [halfLineMk_coord]
      rw [he]
      exact hA.tubeWrite_tubeRead p _
    · exact hHn 0 x hxO
  · obtain ⟨h1, h2⟩ := hfam ((S.punctures : Set X) ∪ {c (halfLineMk 0, x₀)})ᶜ {1}
      (by simp) (fun x hx h => hx (Or.inl h)) fun τ hτ p _ hpU h => by
        rw [mem_singleton_iff.1 hτ, one_mul] at h
        refine hpU (Or.inr ?_)
        have h2 : p.2 = x₀ := by_contra fun hne => hδne _ hne h.1
        show c p = c (halfLineMk 0, x₀)
        rw [← h2, ← h.2, halfLineMk_coord]
    exact ⟨h1.comp (f := fun q : ℝ × TangentBundle (𝓡∂ 4) X => ((1 : ℝ), q.2))
      (continuous_const.prodMk continuous_snd).continuousOn fun q hq => ⟨rfl, hq.2⟩,
      fun _ _ x hx => h2 1 rfl x hx⟩
  · have hp : halfLineCoord (halfLineMk (0 : ℝ)) < r := by
      rw [halfLineCoord_mk_of_nonneg le_rfl]; exact hr
    rw [hHp 1 (halfLineMk 0, y) hp, hA.tubeRead_tubeWrite]
    have hd : ¬(1 * δ y ≤ 0) := not_le.2 (by
      rw [one_mul]; exact lt_of_le_of_ne (hδ0 y) (hδne y hy).symm)
    show seamBlend K M (1 * δ y) (halfLineCoord (halfLineMk 0)) y = K 0 y
    rw [halfLineCoord_mk_of_nonneg le_rfl, seamBlend, if_neg hd, zero_div]

end FurtherProofs.DInvariant.FloerAnalysis

end
