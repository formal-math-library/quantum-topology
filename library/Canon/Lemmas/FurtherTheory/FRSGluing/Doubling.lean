/-
Lifts of local diffeomorphisms of surfaces with boundary to their doubles.
-/
import Canon.DefectTQFT.FRS.Double
import Canon.Lemmas.DefectTQFT.Manifold.RegionLift
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Lifts to doubles

A closed surface `S` in `X × ℝ` onto a level set `t² = h x` doubles the surface `X`.  A map between
two such surfaces which, near a point, lies over a local diffeomorphism `φ` of the surfaces doubled
and keeps the sign of `t` is there the restriction of `(x, t) ↦ (φ x, r x * t)` for a positive
smooth `r`: so it is smooth with bijective differential, and it preserves orientation if `φ` does.

## Main definitions

* `FurtherTheory.FRSGluing.IsDoubling oX h S i`: the surface `S` doubles `X`.

## Main results

* `FurtherTheory.FRSGluing.IsDoubling.exists_over`: the point over a point with a given sign.
* `FurtherTheory.FRSGluing.IsDoubling.exists_lift`: lifts over open sets.
-/

open Set Function
open DefectTQFT.FRS (IsBoundaryDefining)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.FRSGluing

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] {oX : Manifold.Orientation (𝓡∂ 2) X}
  {S : BordismB.ClosedOrientedManifold 2}

/-- The closed oriented surface `S` is embedded by `i` as the level `t² = h` in `X × ℝ`, for a
regular equation `h` of the boundary, oriented as `oX` above and oppositely below. -/
structure IsDoubling (oX : Manifold.Orientation (𝓡∂ 2) X) (h : X → ℝ)
    (S : BordismB.ClosedOrientedManifold 2) (i : C(S.carrier, X × ℝ)) : Prop where
  isBoundaryDefining : IsBoundaryDefining h
  contMDiff_incl : ContMDiff (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ i
  injective_incl : Injective i
  injective_mfderiv_incl : ∀ s, Injective (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) i s)
  range_incl : range i = {p : X × ℝ | p.2 ^ 2 = h p.1}
  upper_orientation : ∀ s, 0 < (i s).2 → S.orientation.PreservesAt oX (fun y => (i y).1) s
  lower_orientation : ∀ s, (i s).2 < 0 → S.orientation.PreservesAt (-oX) (fun y => (i y).1) s

namespace IsDoubling

variable {h : X → ℝ} {i : C(S.carrier, X × ℝ)} (hd : IsDoubling oX h S i)
include hd

theorem incl_level (s : S.carrier) : (i s).2 ^ 2 = h (i s).1 :=
  (hd.range_incl ▸ mem_range_self s : i s ∈ {p : X × ℝ | p.2 ^ 2 = h p.1})

theorem snd_eq_zero_iff (s : S.carrier) : (i s).2 = 0 ↔ (i s).1 ∈ (𝓡∂ 2).boundary X := by
  rw [← hd.isBoundaryDefining.eq_zero_iff, ← hd.incl_level, sq_eq_zero_iff]

/-- There is one point over a point with a sign that fits it. -/
theorem exists_over {y : X} {σ : SignType} (hσ : σ = 0 ↔ y ∈ (𝓡∂ 2).boundary X) :
    ∃ s, (i s).1 = y ∧ SignType.sign (i s).2 = σ := by
  have hy := hd.isBoundaryDefining.nonneg y
  obtain ⟨s, hs⟩ : (y, (σ : ℝ) * √(h y)) ∈ range i := by
    rw [hd.range_incl]
    show ((σ : ℝ) * √(h y)) ^ 2 = h y
    rcases eq_or_ne σ 0 with h0 | h0
    · simp [h0, (hd.isBoundaryDefining.eq_zero_iff y).2 (hσ.1 h0)]
    · cases σ <;> simp_all [Real.sq_sqrt]
  refine ⟨s, by rw [hs], ?_⟩
  rw [hs]
  rcases eq_or_ne σ 0 with h0 | h0
  · simp [h0]
  · have hpos : 0 < √(h y) := Real.sqrt_pos.2
      (hy.lt_of_ne fun e => h0 (hσ.2 ((hd.isBoundaryDefining.eq_zero_iff y).1 e.symm)))
    cases σ <;> simp_all

/-- A point is determined by what it lies over and by its sign. -/
theorem eq_of {s s' : S.carrier} (h1 : (i s).1 = (i s').1)
    (h2 : SignType.sign (i s).2 = SignType.sign (i s').2) : s = s' := by
  refine hd.injective_incl (Prod.ext h1 ?_)
  have he : |(i s).2| = |(i s').2| := by
    rw [← sq_eq_sq_iff_abs_eq_abs, hd.incl_level, hd.incl_level, h1]
  rw [← sign_mul_abs (i s).2, ← sign_mul_abs (i s').2, h2, he]

end IsDoubling

variable {X' : Type} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
  [IsManifold (𝓡∂ 2) ∞ X'] {oX' : Manifold.Orientation (𝓡∂ 2) X'}
  {S' : BordismB.ClosedOrientedManifold 2}
  {h : X → ℝ} {i : C(S.carrier, X × ℝ)} {h' : X' → ℝ} {i' : C(S'.carrier, X' × ℝ)}

omit [IsManifold (𝓡∂ 2) ∞ X'] in
/-- Near a point the equations correspond under a local diffeomorphism by a positive square. -/
theorem exists_sq_ratio (hh : IsBoundaryDefining h) (hh' : IsBoundaryDefining h')
    {φ : X → X'} {x : X} (hφ : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ φ x) :
    ∃ r : X → ℝ, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ r x ∧ 0 < r x ∧
      ∀ᶠ y in 𝓝 x, h' (φ y) = r y ^ 2 * h y := by
  obtain ⟨Φ, hxΦ, hΦ⟩ := id hφ
  have hl : ∀ y ∈ Φ.source, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ φ y := fun y hy => ⟨Φ, hy, hΦ⟩
  have hb : ∀ y ∈ Φ.source, φ y ∈ (𝓡∂ 2).boundary X' ↔ y ∈ (𝓡∂ 2).boundary X := fun y hy =>
    ((hl y hy).isBoundaryPoint_iff (by simp)).symm
  obtain ⟨q, hq, hqy⟩ := Manifold.HalfSpace.exists_contMDiffOn_pos_eq_mul Φ.open_source
    hh.contMDiff.contMDiffOn (fun y _ => hh.nonneg y) (fun y _ => hh.eq_zero_iff y)
    (fun y _ => hh.mfderiv_ne_zero y) (h' := h' ∘ φ)
    (fun y hy => ((hh'.contMDiff _).comp y (hl y hy).contMDiffAt).contMDiffWithinAt)
    (fun y _ => hh'.nonneg _) (fun y hy => (hh'.eq_zero_iff _).trans (hb y hy))
    fun y hy hyb h0 => hh'.mfderiv_ne_zero _ ((hb y hy).2 hyb) (by
      rw [mfderiv_comp y (hh'.contMDiff.mdifferentiableAt (by simp))
        ((hl y hy).mdifferentiableAt (by simp))] at h0
      ext v
      obtain ⟨w, rfl⟩ := (IsLocalDiffeomorphAt.bijective_mfderiv (hl y hy) (by simp)).2 v
      exact congrArg (fun L => L w) h0)
  have hn := Φ.open_source.mem_nhds hxΦ
  refine ⟨fun y => √(q y), (Real.contDiffAt_sqrt (hqy x hxΦ).1.ne').comp_contMDiffAt
    (hq.contMDiffAt hn), Real.sqrt_pos.2 (hqy x hxΦ).1, ?_⟩
  filter_upwards [hn] with y hy
  rw [Real.sq_sqrt (hqy y hy).1.le]
  exact (hqy y hy).2

/-- A continuous map into an immersed surface is smooth when its composite with the immersion
is. -/
theorem IsDoubling.contMDiffAt_of_comp (hd' : IsDoubling oX' h' S' i')
    {g : S.carrier → S'.carrier} {s : S.carrier}
    (hg : ContinuousAt g s) {Ψ : S.carrier → X' × ℝ}
    (hΨ : ContMDiffAt (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Ψ s) (he : i' ∘ g =ᶠ[𝓝 s] Ψ) :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ g s := by
  set ψ := extChartAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (i' (g s)) with hψ
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ψ (i' (g s))).comp
      (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) i' (g s))
  have hT : Injective T :=
    (isInvertible_mfderiv_extChartAt (mem_extChartAt_source _)).injective.comp
      (hd'.injective_mfderiv_incl (g s))
  obtain ⟨ρ, hρ⟩ := T.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hT)
  let ρc : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap ρ
  set G : S'.carrier → EuclideanSpace ℝ (Fin 2) := ρc ∘ (ψ ∘ i') with hG
  have hsrc : ∀ᶠ y in 𝓝 (g s),
      i' y ∈ (chartAt (ModelProd (EuclideanHalfSpace 2) ℝ) (i' (g s))).source :=
    hd'.contMDiff_incl.continuous.continuousAt.eventually
      (chart_source_mem_nhds (ModelProd (EuclideanHalfSpace 2) ℝ) (i' (g s)))
  have hGs : ∀ᶠ y in 𝓝 (g s), ContMDiffAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ G y :=
    hsrc.mono fun y hy => ρc.contMDiff.contMDiffAt.comp y
      ((contMDiffAt_extChartAt' hy).comp y (hd'.contMDiff_incl y))
  have hG' : mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) G (g s) = ρc.comp T := by
    have h1 : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ψ
        (i' (g s)) := contMDiffAt_extChartAt.mdifferentiableAt (n := ∞) (by simp)
    have h2 := hd'.contMDiff_incl.mdifferentiableAt (by simp) (x := g s)
    rw [hG, mfderiv_comp (g s) ρc.mdifferentiableAt (h1.comp _ h2), mfderiv_comp (g s) h1 h2,
      ContinuousLinearMap.mfderiv_eq]
    rfl
  have hbij : Bijective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) G (g s)) := by
    rw [hG']
    have h0 : ∀ v, ρc (T v) = v := fun v => LinearMap.congr_fun hρ v
    exact ⟨fun a b hab => (h0 a).symm.trans (hab.trans (h0 b)), fun v => ⟨v, h0 v⟩⟩
  have hl := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint hGs hbij
  have hGg : ContMDiffAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (G ∘ g) s := by
    have hm : Ψ s ∈ (chartAt (ModelProd (EuclideanHalfSpace 2) ℝ) (i' (g s))).source :=
      he.self_of_nhds ▸ mem_chart_source _ _
    refine ((ρc.contMDiff.contMDiffAt.comp (Ψ s) (contMDiffAt_extChartAt' hm)).comp s
      hΨ).congr_of_eventuallyEq ?_
    filter_upwards [he] with y hy
    exact congrArg (fun z => ρc (ψ z)) hy
  refine ((hl.localInverse_contMDiffAt).comp_of_eq hGg rfl).congr_of_eventuallyEq ?_
  filter_upwards [hg.eventually hl.localInverse_eventuallyEq_left] with y hy
  exact hy.symm

namespace IsDoubling

variable (hd : IsDoubling oX h S i) (hd' : IsDoubling oX' h' S' i') {φ : X → X'}
  {g : S.carrier → S'.carrier} {s : S.carrier} [T2Space X']
include hd hd'

/-- A map which near a point lies over a local diffeomorphism and keeps the signs is there smooth
with bijective differential. -/
theorem contMDiffAt_lift (hg : ∀ᶠ y in 𝓝 s, (i' (g y)).1 = φ (i y).1 ∧
      SignType.sign (i' (g y)).2 = SignType.sign (i y).2)
    (hφ : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ φ (i s).1) :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ g s ∧ Bijective (mfderiv (𝓡 2) (𝓡 2) g s) := by
  obtain ⟨r, hr, hr0, hre⟩ := exists_sq_ratio hd.isBoundaryDefining hd'.isBoundaryDefining hφ
  have hfc : Continuous fun y => (i y).1 := continuous_fst.comp hd.contMDiff_incl.continuous
  let Ψ : S.carrier → X' × ℝ := fun y => (φ (i y).1, r (i y).1 * (i y).2)
  have hev : i' ∘ g =ᶠ[𝓝 s] Ψ := by
    filter_upwards [hg, hfc.continuousAt.eventually hre,
      hfc.continuousAt.eventually (hr.continuousAt.eventually (lt_mem_nhds hr0))]
      with y hy hy' hy0
    refine Prod.ext hy.1 ?_
    have h1 : |(i' (g y)).2| = |r (i y).1 * (i y).2| := by
      rw [← sq_eq_sq_iff_abs_eq_abs, hd'.incl_level, hy.1, hy', mul_pow, hd.incl_level]
    show (i' (g y)).2 = r (i y).1 * (i y).2
    rw [← sign_mul_abs (i' (g y)).2, hy.2, h1]
    refine Eq.trans ?_ (sign_mul_abs _)
    rw [sign_mul, sign_pos hy0, one_mul]
  have hi := (hd.contMDiff_incl.mdifferentiableAt (by simp) (x := s)).hasMFDerivAt
  have hf : ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞ (fun y => (i y).1) s :=
    contMDiff_fst.contMDiffAt.comp s (hd.contMDiff_incl s)
  have hs : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun y => (i y).2) s :=
    contMDiff_snd.contMDiffAt.comp s (hd.contMDiff_incl s)
  have hΨ : ContMDiffAt (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Ψ s :=
    (hφ.contMDiffAt.comp s hf).prodMk ((hr.comp s hf).mul hs)
  have hgs := hd'.contMDiffAt_of_comp (by
    rw [((hd'.contMDiff_incl.continuous.isClosedEmbedding
      hd'.injective_incl).isEmbedding).isInducing.continuousAt_iff]
    exact hΨ.continuousAt.congr hev.symm) hΨ hev
  refine ⟨hgs, ?_⟩
  -- the differentials of the two coordinates
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ _ ℝ).comp (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) i s)
  let L₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp
      (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) i s)
  let L₃ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) r (i s).1
  have h₁ : HasMFDerivAt (𝓡 2) (𝓡∂ 2) (fun y => (i y).1) s L₁ := (hasMFDerivAt_fst (i s)).comp s hi
  have h₂ : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (fun y => (i y).2) s L₂ :=
    (hasMFDerivAt_snd (i s)).comp s hi
  have hd₁ := (hφ.mdifferentiableAt (by simp)).hasMFDerivAt.comp s h₁
  have hd₂ : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (fun y => r (i y).1 * (i y).2) s
      (r (i s).1 • L₂ + (i s).2 • L₃.comp L₁) :=
    ((hr.mdifferentiableAt (by simp)).hasMFDerivAt.comp s h₁).mul h₂
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) g s
  suffices hL : Injective L from
    ⟨hL, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hL⟩
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h0 : mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Ψ s v = 0 := by
    rw [← hev.mfderiv_eq]
    exact (mfderiv_comp_apply s (hd'.contMDiff_incl.mdifferentiableAt (by simp))
      (hgs.mdifferentiableAt (by simp)) v).trans ((congrArg _ hv).trans (map_zero _))
  replace h0 := (congrArg (fun T => T v) (hd₁.prodMk hd₂).mfderiv).symm.trans h0
  have hv₁ : L₁ v = 0 := (IsLocalDiffeomorphAt.bijective_mfderiv hφ (by simp)).1
    ((congrArg Prod.fst h0).trans (map_zero _).symm)
  have hv₂ : r (i s).1 * L₂ v + (i s).2 * L₃ (L₁ v) = 0 := congrArg Prod.snd h0
  rw [hv₁, map_zero, mul_zero, add_zero] at hv₂
  exact hd.injective_mfderiv_incl s
    ((Prod.ext hv₁ ((mul_eq_zero.1 hv₂).resolve_left hr0.ne')).trans (map_zero _).symm)

/-- **Lifts of local diffeomorphisms.**  Over an orientation preserving local diffeomorphism a
map which keeps the signs is smooth and preserves orientation. -/
theorem preservesAt_lift (hg : ∀ᶠ y in 𝓝 s, (i' (g y)).1 = φ (i y).1 ∧
      SignType.sign (i' (g y)).2 = SignType.sign (i y).2)
    (hφ : ∀ᶠ x in 𝓝 (i s).1, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ φ x ∧ oX.PreservesAt oX' φ x) :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ g s ∧ S.orientation.PreservesAt S'.orientation g s := by
  have hfc : Continuous fun y => (i y).1 := continuous_fst.comp hd.contMDiff_incl.continuous
  obtain ⟨hgs, hbij⟩ := hd.contMDiffAt_lift hd' hg hφ.self_of_nhds.1
  refine ⟨hgs, Manifold.Orientation.preservesAt_of_mem_closure (hgs.of_le (by simp)) hbij ?_⟩
  obtain ⟨V, hV, hVo, hsV⟩ := eventually_nhds_iff.1
    ((eventually_eventually_nhds.2 hg).and (hfc.continuousAt.eventually hφ))
  have hdense : Dense {s | (i s).2 ≠ 0} :=
    Manifold.HalfSpace.dense_setOf_snd_ne_zero hd.isBoundaryDefining.contMDiff
      (fun y hy => (hd.isBoundaryDefining.eq_zero_iff y).1 hy)
      hd.isBoundaryDefining.mfderiv_ne_zero hd.contMDiff_incl hd.injective_mfderiv_incl
      hd.incl_level
  refine closure_mono ?_ (hdense.open_subset_closure_inter hVo hsV)
  rintro y ⟨hy, hyt⟩
  obtain ⟨hgy, hφy, hoy⟩ := hV y hy
  have hgd := (hd.contMDiffAt_lift hd' hgy hφy).1.mdifferentiableAt (by simp)
  have hpd : MDifferentiableAt (𝓡 2) (𝓡∂ 2) (fun z => (i z).1) y :=
    (contMDiff_fst.comp hd.contMDiff_incl).mdifferentiableAt (by simp)
  have hpd' : MDifferentiableAt (𝓡 2) (𝓡∂ 2) (fun z => (i' z).1) (g y) :=
    (contMDiff_fst.comp hd'.contMDiff_incl).mdifferentiableAt (by simp)
  have heq : φ ∘ (fun z => (i z).1) =ᶠ[𝓝 y] (fun z => (i' z).1) ∘ g :=
    hgy.mono fun z hz => hz.1.symm
  have hsgn := hgy.self_of_nhds.2
  rcases lt_or_gt_of_ne (show (i y).2 ≠ 0 from hyt) with hneg | hpos
  · exact Manifold.Orientation.PreservesAt.of_comp_left
      (hd'.lower_orientation (g y) (sign_eq_neg_one_iff.1 (hsgn.trans (sign_neg hneg))))
      ((Manifold.Orientation.PreservesAt.comp (f := fun z => (i z).1) hoy.neg
        (hd.lower_orientation y hneg) (hφy.mdifferentiableAt (by simp)) hpd).congr_of_eventuallyEq
          heq) hpd' hgd
  · exact Manifold.Orientation.PreservesAt.of_comp_left
      (hd'.upper_orientation (g y) (sign_eq_one_iff.1 (hsgn.trans (sign_pos hpos))))
      ((Manifold.Orientation.PreservesAt.comp (f := fun z => (i z).1) hoy
        (hd.upper_orientation y hpos) (hφy.mdifferentiableAt (by simp)) hpd).congr_of_eventuallyEq
          heq) hpd' hgd

omit g s in
/-- **Over an open set a local diffeomorphism lifts to the doublings.** -/
theorem exists_lift [Nonempty S'.carrier] {U : Set X} (hU : IsOpen U)
    (hφ : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ φ x ∧ oX.PreservesAt oX' φ x) :
    ∃ g : S.carrier → S'.carrier, ∀ s, (i s).1 ∈ U →
      (i' (g s)).1 = φ (i s).1 ∧ SignType.sign (i' (g s)).2 = SignType.sign (i s).2 ∧
        ContMDiffAt (𝓡 2) (𝓡 2) ∞ g s ∧ S.orientation.PreservesAt S'.orientation g s := by
  classical
  have hex : ∀ s, ∃ s', (i s).1 ∈ U →
      (i' s').1 = φ (i s).1 ∧ SignType.sign (i' s').2 = SignType.sign (i s).2 := fun s => by
    by_cases hs : (i s).1 ∈ U
    · obtain ⟨s', h1, h2⟩ := hd'.exists_over (y := φ (i s).1) (σ := SignType.sign (i s).2) (by
        rw [sign_eq_zero_iff, hd.snd_eq_zero_iff]
        exact (hφ _ hs).1.isBoundaryPoint_iff (by simp))
      exact ⟨s', fun _ => ⟨h1, h2⟩⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h hs⟩
  choose g hg using hex
  refine ⟨g, fun s hs => ⟨(hg s hs).1, (hg s hs).2, hd.preservesAt_lift hd' ?_
    ((hU.eventually_mem hs).mono hφ)⟩⟩
  filter_upwards [(hU.preimage (continuous_fst.comp i.continuous)).mem_nhds hs] with y hy
  exact hg y hy

end IsDoubling

end FurtherTheory.FRSGluing

end
