import Canon.Lemmas.Analysis.LineTransport
import Canon.Lemmas.Bordism.Higher.TangentField
import Canon.Lemmas.Bordism.Higher.Trivialisation
import Canon.Lemmas.HigherFusion.Ribbon.CurveSlab
import Mathlib.Topology.Separation.Regular

/-!
# Transport along a family of curves that keeps the two faces

A family of curves over the line of parameters is a surface `M` in `E × ℝ`.  When its curves lie
over `c < h < d`, are proper there and cross all levels of `h` outside `a < h < b` transversally,
it has a transport along the parameter that keeps every level outside the open slab.  So the part
of every fibre in the slab is carried diffeomorphically to that of every other fibre, faces to
faces.

## Main definitions

* `HigherFusion.Ribbon.IsCurveFamily`: the hypotheses on the surface.
* `HigherFusion.Ribbon.slice`: a fibre of the surface.

## Main results

* `HigherFusion.Ribbon.IsCurveFamily.exists_transport`: the transport.
-/

open Set Filter Topology Function Module
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Set (E × ℝ)} {h : E →L[ℝ] ℝ} {a b c d : ℝ}

/-- The height and the parameter. -/
def levelProj (h : E →L[ℝ] ℝ) : E × ℝ →L[ℝ] ℝ × ℝ :=
  (h.comp (ContinuousLinearMap.fst ℝ E ℝ)).prod (ContinuousLinearMap.snd ℝ E ℝ)

/-- The fibre of a family over the parameter `s`. -/
def slice (M : Set (E × ℝ)) (s : ℝ) : Set E :=
  {x | (x, s) ∈ M}

omit [FiniteDimensional ℝ E] in
/-- Crossing the levels transversally is an open condition on the family. -/
theorem eventually_levelSubmersive {y : E × ℝ}
    (hy : HigherBord.IsSubmersiveOnAt 2 M (levelProj h).toLinearMap ⊤ y) :
    ∀ᶠ z in 𝓝 y, z ∈ M → HigherBord.IsSubmersiveOnAt 2 M (levelProj h).toLinearMap ⊤ z := by
  obtain ⟨-, k, F, hk, hF, -, honto⟩ := hy
  set A : E × ℝ → E × ℝ →L[ℝ] (Fin k → ℝ) × (ℝ × ℝ) := fun z =>
    (ContinuousLinearMap.inl ℝ _ _).comp (fderiv ℝ F z) +
      (ContinuousLinearMap.inr ℝ _ _).comp (levelProj h)
  have hAc : Continuous A :=
    (continuous_const.clm_comp (hF.1.continuous_fderiv (by simp))).add continuous_const
  have hA : Function.Surjective (A y) := fun ⟨α, β⟩ => by
    obtain ⟨e₁, he₁⟩ := hF.2.1 α
    obtain ⟨e₂, he₂, he₂'⟩ := honto (β - levelProj h e₁) trivial
    refine ⟨e₁ + e₂, Prod.ext (by simp [A, he₁, he₂]) ?_⟩
    have he : (levelProj h) e₂ = β - levelProj h e₁ := he₂'
    simp [A, he]
  obtain ⟨R, hR⟩ := (A y).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hA)
  have hnear : ∀ᶠ z in 𝓝 y, ∃ e : ((Fin k → ℝ) × (ℝ × ℝ)) ≃L[ℝ] (Fin k → ℝ) × (ℝ × ℝ),
      ↑e = (A z).comp R := by
    have hm : ContinuousAt (fun z => (A z).comp R) y :=
      (hAc.clm_comp continuous_const).continuousAt
    have h1 : ∀ᶠ m in 𝓝 ((A y).comp R),
        ∃ e : ((Fin k → ℝ) × (ℝ × ℝ)) ≃L[ℝ] (Fin k → ℝ) × (ℝ × ℝ), ↑e = m := by
      rw [hR]
      exact ContinuousLinearEquiv.nhds (ContinuousLinearEquiv.refl ℝ _)
    exact hm.eventually h1
  filter_upwards [hnear, hF.eventually_isLocalEquation] with z ⟨e, he⟩ hloc hz
  have hsurj : Function.Surjective (A z) := fun w => by
    obtain ⟨u, hu⟩ := e.surjective w
    exact ⟨R u, (congrArg (fun L => L u) he).symm.trans hu⟩
  have hFz : Function.Surjective (fderiv ℝ F z) := fun α => by
    obtain ⟨u, hu⟩ := hsurj (α, 0)
    exact ⟨u, by simpa [A] using congrArg Prod.fst hu⟩
  refine ⟨hz, k, F, hk, hloc hFz, fun _ _ => trivial, fun β _ => ?_⟩
  obtain ⟨u, hu⟩ := hsurj (0, β)
  exact ⟨u, by simpa [A] using congrArg Prod.fst hu,
    show levelProj h u = β by simpa [A] using congrArg Prod.snd hu⟩

/-- The surface `M` is a family over the line of curves over `c < h < d`, proper there and
crossing the levels outside `a < h < b` transversally. -/
structure IsCurveFamily (M : Set (E × ℝ)) (h : E →L[ℝ] ℝ) (a b c d : ℝ) : Prop where
  lt_left : c < a
  lt : a < b
  lt_right : b < d
  mem_range : ∀ y ∈ M, h y.1 ∈ Ioo c d
  submersion : ∀ y ∈ M,
    HigherBord.IsSubmersiveOnAt 2 M (ContinuousLinearMap.snd ℝ E ℝ).toLinearMap ⊤ y
  proper : ∀ c' d' p q, c < c' → d' < d →
    IsCompact (M ∩ (h ⁻¹' Icc c' d') ×ˢ Icc p q)
  regular : ∀ y ∈ M, h y.1 ∉ Ioo a b →
    HigherBord.IsSubmersiveOnAt 2 M (levelProj h).toLinearMap ⊤ y

namespace IsCurveFamily

variable (hM : IsCurveFamily M h a b c d)
include hM

omit [FiniteDimensional ℝ E] in
/-- In the open range of heights the family is closed. -/
theorem mem_of_mem_closure {y : E × ℝ} (hy : y ∈ closure M) (hr : h y.1 ∈ Ioo c d) : y ∈ M := by
  obtain ⟨c', h1, h2⟩ := exists_between hr.1
  obtain ⟨d', h3, h4⟩ := exists_between hr.2
  have hV : IsOpen ((h ⁻¹' Ioo c' d') ×ˢ Ioo (y.2 - 1) (y.2 + 1)) :=
    (isOpen_Ioo.preimage h.continuous).prod isOpen_Ioo
  have := hV.closure_inter ⟨hy, ⟨h2, h3⟩, by linarith, by linarith⟩
  exact ((hM.proper c' d' (y.2 - 1) (y.2 + 1) h1 h4).isClosed.closure_subset
    (closure_mono (inter_subset_inter_right _
      (Set.prod_mono (preimage_mono Ioo_subset_Icc_self) Ioo_subset_Icc_self)) this)).1

omit [FiniteDimensional ℝ E] in
/-- The family is a surface. -/
theorem exists_localEquation {y : E × ℝ} (hy : y ∈ M) :
    ∃ (k : ℕ) (F : E × ℝ → Fin k → ℝ), k + 2 = finrank ℝ (E × ℝ) ∧
      HigherBord.IsLocalEquation M y F := by
  obtain ⟨-, k, F, hk, hF, -⟩ := hM.submersion y hy
  exact ⟨k, F, hk, hF⟩

/-- A lift of the parameter direction, tangent to the family, that keeps the levels near the
complement of the open slab. -/
theorem exists_lift :
    ∃ (N : Set (E × ℝ)) (L : E × ℝ → ℝ →L[ℝ] E × ℝ),
      ContDiffOn ℝ ∞ L {p | h p.1 ∈ Ioo c d} ∧ (∀ p, h p.1 ∉ Ioo a b → N ∈ 𝓝 p) ∧
      ∀ y ∈ M, ∀ v, HigherBord.IsTangent M y (L y v) ∧ (L y v).2 = v ∧
        (y ∈ N → h (L y v).1 = 0) := by
  classical
  set O : Set (E × ℝ) := {p | h p.1 ∈ Ioo c d}
  have hO : IsOpen O := isOpen_Ioo.preimage (h.continuous.comp continuous_fst)
  set T : Set (E × ℝ) :=
    {y | HigherBord.IsSubmersiveOnAt 2 M (levelProj h).toLinearMap ⊤ y}
  have hTmid : M \ T ⊆ {p | h p.1 ∈ Ioo a b} := fun y hy => by
    by_contra hab
    exact hy.2 (hM.regular y hy.1 hab)
  -- the points of the family without level crossing form a closed set
  have hclosed : IsClosed (M \ T) := isClosed_of_closure_subset fun y hy => by
    have hIcc : closure (M \ T) ⊆ {p | h p.1 ∈ Icc a b} :=
      closure_minimal (fun p hp => Ioo_subset_Icc_self (hTmid hp))
        (isClosed_Icc.preimage (h.continuous.comp continuous_fst))
    have hyM : y ∈ M := hM.mem_of_mem_closure (closure_mono sdiff_subset hy)
      ⟨hM.lt_left.trans_le (hIcc hy).1, (hIcc hy).2.trans_lt hM.lt_right⟩
    refine ⟨hyM, fun hyT => ?_⟩
    obtain ⟨z, hzT, hz⟩ := mem_closure_iff_nhds.1 hy _ (eventually_levelSubmersive hyT)
    exact hz.2 (hzT hz.1)
  obtain ⟨W, hW, hTW, hWmid⟩ := normal_exists_closure_subset hclosed
    (isOpen_Ioo.preimage (h.continuous.comp continuous_fst)) hTmid
  set N : Set (E × ℝ) := Wᶜ
  have hN : IsClosed N := hW.isClosed_compl
  let t : E × ℝ → Set (ℝ →L[ℝ] E × ℝ) := fun y =>
    {L | y ∈ M → ∀ v, HigherBord.IsTangent M y (L v) ∧ (L v).2 = v ∧ (y ∈ N → h (L v).1 = 0)}
  obtain ⟨L, hL, hLt⟩ := HigherBord.exists_contDiffOn_forall_mem_convex (F := ℝ →L[ℝ] E × ℝ)
    (t := t) hO (fun y L₁ h₁ L₂ h₂ α β _ _ hαβ hy v => by
      obtain ⟨t₁, p₁, n₁⟩ := h₁ hy v
      obtain ⟨t₂, p₂, n₂⟩ := h₂ hy v
      refine ⟨fun k F hF => ?_, ?_, fun hn => ?_⟩
      · simp [t₁ k F hF, t₂ k F hF]
      · simp [p₁, p₂, ← add_mul, hαβ]
      · simp [n₁ hn, n₂ hn]) fun y hy => by
    by_cases hyM : y ∈ M
    case neg =>
      exact ⟨0, (closure M)ᶜ, isClosed_closure.isOpen_compl,
        fun hc => hyM (hM.mem_of_mem_closure hc hy), contDiffOn_const,
        fun z hz _ hzM => absurd (subset_closure hzM) hz⟩
    by_cases hyN : y ∈ N
    · have hyT : HigherBord.IsSubmersiveOnAt 2 M (levelProj h).toLinearMap ⊤ y := by
        by_contra hT
        exact hyN (hTW ⟨hyM, hT⟩)
      obtain ⟨L, U, hU, hyU, hLs, hL⟩ := HigherBord.IsSubmersiveOnAt.exists_tangent_lift
        (W := fun _ => ContinuousLinearMap.inr ℝ ℝ ℝ) hyT (fun _ _ _ _ => trivial)
        (Eventually.of_forall fun _ => contDiffAt_const) fun _ _ => trivial
      refine ⟨L, U, hU, hyU, hLs, fun z hz _ hzM v => ⟨(hL z hz hzM v).1,
        congrArg Prod.snd (hL z hz hzM v).2, fun _ => congrArg Prod.fst (hL z hz hzM v).2⟩⟩
    · obtain ⟨L, U, hU, hyU, hLs, hL⟩ := HigherBord.IsSubmersiveOnAt.exists_tangent_lift
        (W := fun _ => ContinuousLinearMap.id ℝ ℝ) (hM.submersion y hyM)
        (fun _ _ _ _ => trivial) (Eventually.of_forall fun _ => contDiffAt_const)
        fun _ _ => trivial
      exact ⟨L, U ∩ Nᶜ, hU.inter hN.isOpen_compl, ⟨hyU, hyN⟩, hLs.mono inter_subset_left,
        fun z hz _ hzM v => ⟨(hL z hz.1 hzM v).1, (hL z hz.1 hzM v).2,
          fun hn => absurd hn hz.2⟩⟩
  refine ⟨N, L, hL, fun p hp => ?_, fun y hy => hLt y (hM.mem_range y hy) hy⟩
  exact mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds fun hc => hp (hWmid hc))
    (compl_subset_compl.2 subset_closure)

/-- Transport curves of a level-keeping lift exist from every point of the family, stay in it and
move with unit speed along the parameter; a level outside the open slab is kept, and the closed
slab is kept. -/
theorem exists_transport_curve {N : Set (E × ℝ)} {L : E × ℝ → ℝ →L[ℝ] E × ℝ}
    (hL : ContDiffOn ℝ ∞ L {p | h p.1 ∈ Ioo c d}) (hN : ∀ p, h p.1 ∉ Ioo a b → N ∈ 𝓝 p)
    (hLM : ∀ y ∈ M, ∀ v, HigherBord.IsTangent M y (L y v) ∧ (L y v).2 = v ∧
      (y ∈ N → h (L y v).1 = 0))
    {x : E × ℝ} (hx : x ∈ M) (v : ℝ) :
    ∃ γ : ℝ → E × ℝ, γ 0 = x ∧ LineTransport.IsCurve {p | h p.1 ∈ Ioo c d} L v γ ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, γ τ ∈ M ∧ (γ τ).2 = x.2 + τ * v ∧
        (h x.1 ∉ Ioo a b → h (γ τ).1 = h x.1) ∧
        (h x.1 ∈ Ioo a b → h (γ τ).1 ∈ Icc a b) := by
  classical
  set O : Set (E × ℝ) := {p | h p.1 ∈ Ioo c d}
  have hO : IsOpen O := isOpen_Ioo.preimage (h.continuous.comp continuous_fst)
  -- the range of heights in which the curve stays
  set lo := min a (h x.1)
  set hi := max b (h x.1)
  have hxr := hM.mem_range x hx
  set K : Set (E × ℝ) :=
    M ∩ (h ⁻¹' Icc lo hi) ×ˢ Icc (x.2 - |v|) (x.2 + |v|)
  have hK : IsCompact K := hM.proper _ _ _ _ (lt_min hM.lt_left hxr.1) (max_lt hM.lt_right hxr.2)
  have hKO : K ⊆ O := fun y hy => hM.mem_range y hy.1
  obtain ⟨X, hXs, hXc, hX0, V, hV, hKV, hVO, hX⟩ := LineTransport.exists_field hO hL hK hKO v
  obtain ⟨Θ, hΘs, h0, hΘ, -⟩ := SmoothFlow.exists_contDiff_flow hXs hXc
  set γ : ℝ → E × ℝ := fun τ => (Θ τ (x, v)).1
  have hγc : Continuous γ :=
    continuous_fst.comp (hΘs.continuous.comp (continuous_id.prodMk continuous_const))
  have hsnd : ∀ τ, (Θ τ (x, v)).2 = v := fun τ => by
    have hd : ∀ t, HasDerivAt (fun t => (Θ t (x, v)).2) 0 t := fun t => by
      simpa [hX0, Function.comp_def] using
        (ContinuousLinearMap.snd ℝ (E × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt t (hΘ t (x, v))
    simpa [h0] using is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) τ 0
  have hγd : ∀ τ, (γ τ, v) ∈ V → HasDerivAt γ (L (γ τ) v) τ := fun τ hτ => by
    have h := (ContinuousLinearMap.fst ℝ (E × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt τ (hΘ τ (x, v))
    rw [show Θ τ (x, v) = (γ τ, v) from Prod.ext rfl (hsnd τ), hX _ hτ] at h
    exact h
  set u : ℝ → ℝ := fun τ => h (γ τ).1
  have huc : Continuous u := h.continuous.comp hγc.fst
  set A : Set ℝ := {τ | γ τ ∈ K ∧ (γ τ).2 = x.2 + τ * v ∧
    (h x.1 ∉ Ioo a b → u τ = h x.1) ∧ (h x.1 ∈ Ioo a b → u τ ∈ Icc a b)}
  have hγ0 : γ 0 = x := by simp [γ, h0]
  have hA0 : (0 : ℝ) ∈ A := by
    refine ⟨hγ0 ▸ ⟨hx, ⟨min_le_right _ _, le_max_right _ _⟩, ?_, ?_⟩, by simp [hγ0],
      fun _ => by simp [u, hγ0], fun hh => by simpa [u, hγ0] using Ioo_subset_Icc_self hh⟩ <;>
        linarith [abs_nonneg v]
  have hAc : IsClosed A := by
    refine (hK.isClosed.preimage hγc).inter ((isClosed_eq hγc.snd (by fun_prop)).inter ?_)
    change IsClosed {τ | (h x.1 ∉ Ioo a b → u τ = h x.1) ∧ (h x.1 ∈ Ioo a b → u τ ∈ Icc a b)}
    by_cases hh : h x.1 ∈ Ioo a b
    · rw [show {τ | (h x.1 ∉ Ioo a b → u τ = h x.1) ∧ (h x.1 ∈ Ioo a b → u τ ∈ Icc a b)} =
        u ⁻¹' Icc a b from
          Set.ext fun τ => ⟨fun h' => h'.2 hh, fun h' => ⟨fun hn => absurd hh hn, fun _ => h'⟩⟩]
      exact isClosed_Icc.preimage huc
    · rw [show {τ | (h x.1 ∉ Ioo a b → u τ = h x.1) ∧ (h x.1 ∈ Ioo a b → u τ ∈ Icc a b)} =
        {τ | u τ = h x.1} from
          Set.ext fun τ => ⟨fun h' => h'.1 hh, fun h' => ⟨fun _ => h', fun hn => absurd hn hh⟩⟩]
      exact isClosed_eq huc continuous_const
  have hall : Icc (0 : ℝ) 1 ⊆ A := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (hAc.inter isClosed_Icc) hA0 ?_
    rintro τ ⟨⟨hτK, hτs, hτout, hτin⟩, hτ⟩
    have hτV : (γ τ, v) ∈ V := hKV ⟨hτK, rfl⟩
    have hevV : ∀ᶠ t in 𝓝 τ, (γ t, v) ∈ V :=
      (hγc.prodMk continuous_const).continuousAt.preimage_mem_nhds (hV.mem_nhds hτV)
    obtain ⟨k, F, -, hF⟩ := hM.exists_localEquation hτK.1
    have hmem : ∀ᶠ t in 𝓝[≥] τ, γ t ∈ M :=
      hF.eventually_mem_of_hasDerivAt hτK.1 (X := fun p => L p v)
        ((((hL.contDiffAt (hO.mem_nhds (hKO hτK))).clm_apply contDiffAt_const)).of_le (by simp))
        (Eventually.of_forall fun p hp => (hLM p hp v).1)
        (hevV.mono hγd)
    -- on a short interval to the right the curve solves the equation inside the family
    obtain ⟨η, hη, hball⟩ : ∃ η > τ, ∀ t ∈ Ico τ η, (γ t, v) ∈ V ∧ γ t ∈ M := by
      obtain ⟨η, hη, h'⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1
        ((hevV.filter_mono nhdsWithin_le_nhds).and hmem)
      exact ⟨η, hη, fun t ht => h' ht⟩
    have hs : ∀ t ∈ Ico τ η, (γ t).2 = x.2 + t * v := fun t ht => by
      have hd : ∀ r ∈ Icc τ t, HasDerivWithinAt (fun r => (γ r).2 - r * v) 0 (Icc τ t) r :=
        fun r hr => by
          have hr' := hball r ⟨hr.1, hr.2.trans_lt ht.2⟩
          have h1 := (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp_hasDerivAt r
            (hγd r hr'.1)
          have h2 : HasDerivAt (fun r => (γ r).2) v r := by
            simpa [(hLM _ hr'.2 v).2.1, Function.comp_def] using h1
          simpa using (h2.fun_sub ((hasDerivAt_id r).mul_const v)).hasDerivWithinAt
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
        (fun r _ => by simp) (convex_Icc τ t) (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1)
      simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
      linarith
    -- a level outside the open slab stays
    have hlevel : u τ ∉ Ioo a b → ∀ᶠ t in 𝓝[≥] τ, u t = u τ := fun hout => by
      obtain ⟨ζ, hζ, hζN⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
        (mem_nhdsWithin_of_mem_nhds (hγc.continuousAt.preimage_mem_nhds (hN _ hout)) :
          γ ⁻¹' N ∈ 𝓝[≥] τ)
      filter_upwards [Ico_mem_nhdsGE (lt_min hη hζ)] with t ht
      have hd : ∀ r ∈ Icc τ t, HasDerivWithinAt u 0 (Icc τ t) r := fun r hr => by
        have hrt := hr.2.trans_lt ht.2
        have hr' := hball r ⟨hr.1, hrt.trans_le (min_le_left _ _)⟩
        have h1 := (h.comp (ContinuousLinearMap.fst ℝ E ℝ)).hasFDerivAt.comp_hasDerivAt r
          (hγd r hr'.1)
        simpa [(hLM _ hr'.2 v).2.2 (hζN ⟨hr.1, hrt.trans_le (min_le_right _ _)⟩), u,
          Function.comp_def] using h1.hasDerivWithinAt
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
        (fun r _ => by simp) (convex_Icc τ t) (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1)
      simpa [sub_eq_zero] using this
    have hu : ∀ᶠ t in 𝓝[≥] τ,
        (h x.1 ∉ Ioo a b → u t = h x.1) ∧ (h x.1 ∈ Ioo a b → u t ∈ Icc a b) := by
      by_cases hh : h x.1 ∈ Ioo a b
      · by_cases hτio : u τ ∈ Ioo a b
        · filter_upwards [(huc.continuousAt.eventually (isOpen_Ioo.mem_nhds hτio)).filter_mono
            nhdsWithin_le_nhds] with t ht
          exact ⟨fun hn => absurd hh hn, fun _ => Ioo_subset_Icc_self ht⟩
        · filter_upwards [hlevel hτio] with t ht
          exact ⟨fun hn => absurd hh hn, fun _ => ht ▸ hτin hh⟩
      · filter_upwards [hlevel (by rw [hτout hh]; exact hh)] with t ht
        exact ⟨fun _ => ht.trans (hτout hh), fun hn => absurd hn hh⟩
    filter_upwards [(eventually_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] τ, t ∈ Ioi τ),
      (Iio_mem_nhds (lt_min hη hτ.2) : Iio (min η 1) ∈ 𝓝 τ) |> mem_nhdsWithin_of_mem_nhds,
      hu.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)] with t htτ ht hut
    have htI : t ∈ Ico τ η := ⟨(mem_Ioi.1 htτ).le, (mem_Iio.1 ht).trans_le (min_le_left _ _)⟩
    have ht1 : t ∈ Icc (0 : ℝ) 1 :=
      ⟨hτ.1.trans htI.1, ((mem_Iio.1 ht).trans_le (min_le_right _ _)).le⟩
    refine ⟨⟨(hball t htI).2, ?_, ?_⟩, hs t htI, hut.1, hut.2⟩
    · show u t ∈ Icc lo hi
      by_cases hh : h x.1 ∈ Ioo a b
      · exact ⟨(min_le_left _ _).trans (hut.2 hh).1, (hut.2 hh).2.trans (le_max_left _ _)⟩
      · rw [hut.1 hh]; exact ⟨min_le_right _ _, le_max_right _ _⟩
    · rw [hs t htI]
      have h1 : |t * v| ≤ |v| := by
        rw [abs_mul, abs_of_nonneg ht1.1]
        exact mul_le_of_le_one_left (abs_nonneg v) ht1.2
      exact ⟨by linarith [neg_abs_le (t * v)], by linarith [le_abs_self (t * v)]⟩
  refine ⟨γ, hγ0, fun τ hτ => ⟨hKO (hall hτ).1, hγd τ (hKV ⟨(hall hτ).1, rfl⟩)⟩,
    fun τ hτ => ⟨(hall hτ).1.1, (hall hτ).2.1, (hall hτ).2.2⟩⟩

/-- **Level-keeping transport.**  A map `Φ : E × ℝ × ℝ → E` carries a point of the fibre over `s`
to one of the fibre over `s + v`, smoothly and reversibly, keeping every level outside the open
slab and carrying the open slab to itself. -/
theorem exists_transport :
    ∃ Φ : (E × ℝ) × ℝ → E, ∀ x s, (x, s) ∈ M → ∀ v,
      (Φ ((x, s), v), s + v) ∈ M ∧ ContDiffAt ℝ ∞ Φ ((x, s), v) ∧ Φ ((x, s), 0) = x ∧
        Φ ((Φ ((x, s), v), s + v), -v) = x ∧
        (h x ∉ Ioo a b → h (Φ ((x, s), v)) = h x) ∧
        (h x ∈ Ioo a b → h (Φ ((x, s), v)) ∈ Ioo a b) := by
  obtain ⟨N, L, hL, hN, hLM⟩ := hM.exists_lift
  set O : Set (E × ℝ) := {p | h p.1 ∈ Ioo c d}
  have hO : IsOpen O := isOpen_Ioo.preimage (h.continuous.comp continuous_fst)
  set G : (E × ℝ) × ℝ → E × ℝ := fun p => LineTransport.endPoint O L p.1 p.2
  have hG : ∀ y ∈ M, ∀ v, G (y, v) ∈ M ∧ (G (y, v)).2 = y.2 + v ∧
      ContDiffAt ℝ ∞ G (y, v) ∧ G (G (y, v), -v) = y ∧
      (h y.1 ∉ Ioo a b → h (G (y, v)).1 = h y.1) ∧
      (h y.1 ∈ Ioo a b → h (G (y, v)).1 ∈ Icc a b) := by
    intro y hy v
    obtain ⟨γ, hγ0, hγ, hγM⟩ := hM.exists_transport_curve hL hN hLM hy v
    have he : G (y, v) = γ 1 := LineTransport.endPoint_eq hO hL hγ hγ0
    obtain ⟨h1, h2, h3, h4⟩ := hγM 1 (right_mem_Icc.2 zero_le_one)
    refine ⟨he ▸ h1, he ▸ (by simpa using h2), hγ0 ▸ LineTransport.contDiffAt_endPoint hO hL hγ,
      ?_, fun hh => he ▸ h3 hh, fun hh => he ▸ h4 hh⟩
    have := LineTransport.endPoint_endPoint_neg hO hL hγ
    rw [hγ0] at this
    exact this
  refine ⟨fun p => (G p).1, fun x s hxs v => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hG _ hxs v
  have hGe : G ((x, s), v) = ((G ((x, s), v)).1, s + v) := Prod.ext rfl h2
  refine ⟨hGe ▸ h1, h3.fst, ?_, ?_, h5, fun hh => ?_⟩
  · have hc : LineTransport.IsCurve O L 0 fun _ : ℝ => (x, s) := fun t _ =>
      ⟨hM.mem_range _ hxs, by simpa using hasDerivAt_const t (x, s)⟩
    exact congrArg Prod.fst (LineTransport.endPoint_eq hO hL hc rfl)
  · show (G ((_, s + v), -v)).1 = x
    rw [← hGe, h4]
  · by_contra hout
    have h7 := (hG _ (hGe ▸ h1) (-v)).2.2.2.2.1 hout
    rw [h4] at h7
    exact hout (by show h (G ((x, s), v)).1 ∈ Ioo a b; rw [← h7]; exact hh)

end IsCurveFamily

end HigherFusion.Ribbon
