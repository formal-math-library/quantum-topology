/-
Cobordisms near the trivial one are targets of one family on the cone of the limit.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CobordismBound
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CobordismSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.FamilyUnion
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.LimitFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.NearWeights
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.SmallDiffeomorphisms

/-!
# Targets on the cone of the limit

Cobordisms that tend to the trivial one of data `K₀`, `p₀`, `J₀` are pulled back to the cone over
`K₀` and `p₀`.  There they belong, with the limit, to one family in the sense of compactness, and
their discs are bounded curves.

## Main results

* `KnotContact.IsNearTrivial.exists_isLimitFamily`: the family.
* `KnotContact.IsNearTrivial.exists_isBoundedCurve`: the discs.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

open Compactness

/-- On bounded sets that stay away from the zero section the members of the family of a target with
two ends are scalings of it. -/
theorem Compactness.Target.IsTwoEnded.exists_scale_eq {T T₀ T₁ S : Target} {A₀ A₁ : Set Phase}
    (hT : T.IsTwoEnded T₀ T₁ A₀ A₁) (h₀ : IsFamily {S | S.IsSame T₀})
    (h₁ : IsFamily {S | S.IsSame T₁}) (hS : S ∈ T.family T₀ T₁) {a : ℝ} (ha : 0 < a) :
    ∃ c > 0, ∀ x : Phase, a⁻¹ ≤ ‖x.2‖ → ‖x.2‖ ≤ a →
      S.acs x = (T.scale c).acs x ∧ S.weight x = (T.scale c).weight x := by
  obtain ⟨r, r', hr, hsize⟩ := hT.exists_size
  have hx {x : Phase} (h : a⁻¹ ≤ ‖x.2‖) : x ∈ punctured :=
    norm_pos_iff.1 ((inv_pos.2 ha).trans_le h)
  have hc {c : ℝ} (hc : 0 < c) (x : Phase) : ‖(scaleFibre c x).2‖ = c * ‖x.2‖ :=
    (norm_smul _ _).trans (by rw [Real.norm_of_nonneg hc.le])
  rcases hS with hS | hS | ⟨c, hc, hS⟩
  · have hc0 : 0 < r / a := div_pos hr ha
    refine ⟨r / a, hc0, fun x h1 h2 => ?_⟩
    obtain ⟨h3, h4⟩ := Target.scale_eq_of_mem (h₀.scale_mem T₀ (.refl T₀) _ hc0) hT.lower (hx h1)
      ((hsize _ (smul_ne_zero hc0.ne' (hx h1))).1 (by
        rw [hc hc0, div_mul_eq_mul_div, div_le_iff₀ ha]
        exact mul_le_mul_of_nonneg_left h2 hr.le))
    exact ⟨(hS.1 (hx h1)).trans h3.symm, (hS.2 (hx h1)).trans h4.symm⟩
  · have hc0 : 0 < a * (|r'| + 1) := by positivity
    refine ⟨a * (|r'| + 1), hc0, fun x h1 h2 => ?_⟩
    obtain ⟨h3, h4⟩ := Target.scale_eq_of_mem (h₁.scale_mem T₁ (.refl T₁) _ hc0) hT.upper (hx h1)
      ((hsize _ (smul_ne_zero hc0.ne' (hx h1))).2 (by
        rw [hc hc0, mul_right_comm]
        have h5 : 1 ≤ a * ‖x.2‖ := (inv_le_iff_one_le_mul₀' ha).1 h1
        nlinarith [le_abs_self r', abs_nonneg r']))
    exact ⟨(hS.1 (hx h1)).trans h3.symm, (hS.2 (hx h1)).trans h4.symm⟩
  · exact ⟨c, hc, fun x h1 _ => ⟨hS.1 (hx h1), hS.2 (hx h1)⟩⟩

/-- Targets with two ends may converge at all scales.  Then so do members of their families. -/
theorem tendstoTarget_of_isTwoEnded {S T₀ T₁ : ℕ → Target} {T' : Target}
    (hS : ∀ n, ∃ A₀ A₁, (S n).IsTwoEnded (T₀ n) (T₁ n) A₀ A₁)
    (h₀ : ∀ n, IsFamily {S | S.IsSame (T₀ n)}) (h₁ : ∀ n, IsFamily {S | S.IsSame (T₁ n)})
    (hT' : ContDiffOn ℝ ∞ T'.acs punctured ∧ ContDiffOn ℝ ∞ T'.weight punctured)
    (h : ∀ s : ℕ → ℝ, (∀ n, 0 < s n) → TendstoTarget (fun n => (S n).scale (s n)) T')
    {N : ℕ → ℕ} (hN : StrictMono N) {T : ℕ → Target}
    (hT : ∀ m, T m ∈ (S (N m)).family (T₀ (N m)) (T₁ (N m))) : TendstoTarget T T' := by
  choose A₀ A₁ hS using hS
  choose c hc hcT using fun m : ℕ => (hS (N m)).exists_scale_eq (h₀ _) (h₁ _) (hT m)
    (Nat.cast_add_one_pos (α := ℝ) m)
  have hs (n : ℕ) : 0 < Function.extend N c 1 n := by
    by_cases hn : ∃ m, N m = n
    · obtain ⟨m, rfl⟩ := hn
      rw [hN.injective.extend_apply]
      exact hc m
    · rw [Function.extend_apply' _ _ _ hn]
      exact one_pos
  have hfam (n : ℕ) := (hS n).isFamily (h₀ n) (h₁ n)
  have hmem (m : ℕ) : (S (N m)).scale (c m) ∈ (S (N m)).family (T₀ (N m)) (T₁ (N m)) :=
    .inr (.inr ⟨c m, hc m, .refl _⟩)
  have h1 : TendstoTarget (fun m => (S (N m)).scale (c m)) T' := by
    have h2 := h _ hs
    have h3 := And.intro (h2.1.comp hN.tendsto_atTop) (h2.2.comp hN.tendsto_atTop)
    simp only [hN.injective.extend_apply] at h3
    exact h3
  have h2 (x : Phase) (hx : x ∈ punctured) : ∃ O : Set Phase, x ∈ O ∧ IsOpen O ∧ O ⊆ punctured ∧
      ∀ᶠ m in atTop, ∀ y ∈ O, (T m).acs y = ((S (N m)).scale (c m)).acs y ∧
        (T m).weight y = ((S (N m)).scale (c m)).weight y := by
    have hr : 0 < ‖x.2‖ := norm_pos_iff.2 hx
    refine ⟨(fun y => ‖y.2‖) ⁻¹' Ioo (‖x.2‖ / 2) (2 * ‖x.2‖), ⟨by linarith, by linarith⟩,
      isOpen_Ioo.preimage continuous_snd.norm,
      fun y hy => norm_pos_iff.1 ((half_pos hr).trans hy.1), ?_⟩
    have h3 : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    filter_upwards [h3.eventually_ge_atTop (2 * ‖x.2‖), h3.inv_tendsto_atTop.eventually_le_const
      (half_pos hr)] with m h4 h5 y hy
    exact hcT m y (h5.trans hy.1.le) (hy.2.le.trans h4)
  constructor <;> refine tendstoSmoothlyOn_of_locally fun x hx => ?_ <;>
    obtain ⟨O, hxO, hO, hO', h3⟩ := h2 x hx
  · exact ⟨O, fun m => ((S (N m)).scale (c m)).acs, hxO, IsSmoothLimit.mono ⟨isOpen_punctured,
      fun m => (hfam _).contDiffOn_acs _ (hmem m), hT'.1, h1.1⟩ hO hO',
      h3.mono fun m hm y hy => (hm y hy).1⟩
  · exact ⟨O, fun m => ((S (N m)).scale (c m)).weight, hxO, IsSmoothLimit.mono ⟨isOpen_punctured,
      fun m => (hfam _).contDiffOn_weight _ (hmem m), hT'.2, h1.2⟩ hO hO',
      h3.mono fun m hm y hy => (hm y hy).2⟩

/-- A target pulled back by diffeomorphisms that tend to the identity. -/
theorem tendstoTarget_pullBack {φ : ℕ → Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space}
    (hφ : TendstoSmoothlyOn univ univ (fun n => ⇑(φ n)) id) {T : ℕ → Target} {T' : Target}
    (h : TendstoTarget T T')
    (hT : ∀ n, ContDiffOn ℝ ∞ (T n).acs punctured ∧ ContDiffOn ℝ ∞ (T n).weight punctured)
    (hT' : ContDiffOn ℝ ∞ T'.acs punctured ∧ ContDiffOn ℝ ∞ T'.weight punctured) :
    TendstoTarget (fun n => (T n).pullBack (φ n) 1) T' := by
  have h1 : T'.pullBack id 1 = T' := by
    simp only [Target.pullBack, cotangentLift_id, pullBack_id, one_mul, id]
  exact h1 ▸ h.pullBack hT hT' (isSmoothLimit_cotangentLift hφ) 1

variable {K K' : ℕ → SpaceKnot} {K₀ : SpaceKnot} {p p' : ℕ → Space} {p₀ : Space}
  {J J' : ℕ → Phase → Phase →L[ℝ] Phase} {J₀ : Phase → Phase →L[ℝ] Phase}
  {C : ∀ n, Cobordism (K n) (p n) (J n) (K' n) (p' n) (J' n)} {R : ℝ}

/-- A subsequence of the cobordisms. -/
theorem IsNearTrivial.comp (h : IsNearTrivial C R J₀) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    IsNearTrivial (fun n => C (ψ n)) R J₀ where
  tendsto_map := h.tendsto_map.comp hψ.tendsto_atTop
  tendsto_acs s hs := by
    have h1 := (h.tendsto_acs (Function.extend ψ s fun _ => 1) fun n => by
      by_cases hn : ∃ m, ψ m = n
      · obtain ⟨m, rfl⟩ := hn
        exact hψ.injective.extend_apply s _ m ▸ hs m
      · exact Function.extend_apply' s _ n hn ▸ one_pos).comp hψ.tendsto_atTop
    simpa only [hψ.injective.extend_apply] using h1
  lower n := h.lower (ψ n)
  upper n := h.upper (ψ n)
  ratio_eq n := h.ratio_eq (ψ n)
  far n := h.far (ψ n)

/-- The same cobordisms, numbered from `N` on. -/
theorem IsNearTrivial.comp_add (h : IsNearTrivial C R J₀) (N : ℕ) :
    IsNearTrivial (fun n => C (n + N)) R J₀ :=
  h.comp (strictMono_id.add_const N)

/-- **Cobordisms near the trivial one are targets of one family on the cone of the limit**, for any
diffeomorphisms near the identity that carry this cone to theirs. -/
theorem IsNearTrivial.exists_isLimitFamily_of (h : IsNearTrivial C R J₀)
    (hJ : ∀ n, IsCylindrical (J n)) (hJ' : ∀ n, IsCylindrical (J' n)) (hJ₀ : IsCylindrical J₀)
    {φ : ℕ → Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space} {Rφ : ℝ}
    (hφR : ∀ n q, Rφ ≤ ‖q‖ → φ n q = q) (hφ : TendstoSmoothlyOn univ univ (fun n => ⇑(φ n)) id)
    (hφK : ∀ᶠ n in atTop, (∀ s, φ n (K₀ 0 s) = K n 0 s) ∧ φ n p₀ = p n) :
    ∃ N f κ 𝒯, IsLimitFamily (fun n => C (n + N)) K₀ p₀ J₀ (fun n => φ (n + N)) f κ 𝒯 := by
  obtain ⟨f, κ, hκ, hf, hlim⟩ := h.exists_weight hJ hJ' hJ₀
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hφK.and (hf.and (hκ.eventually_const_lt one_pos)))
  replace hN (n : ℕ) := hN (n + N) (Nat.le_add_left N n)
  have hadd : Tendsto (fun n => n + N) atTop atTop := tendsto_add_atTop_nat N
  replace hφ := hφ.comp hadd
  set T' : Target := ⟨J₀, fun x => ‖x.2‖⁻¹⟩
  set S : ℕ → Target := fun n => ⟨(C (n + N)).acs, f (n + N)⟩
  set T₀ : ℕ → Target := fun n => ⟨J (n + N), fun x => ‖x.2‖⁻¹⟩
  set T₁ : ℕ → Target := fun n =>
    Target.pullBack ⟨J' (n + N), fun x => ‖x.2‖⁻¹⟩ (C (n + N)).map (κ (n + N))
  have h₀ (n : ℕ) : IsFamily {S | S.IsSame (T₀ n)} := isFamily_cylindricalTargets (hJ (n + N))
  have h₁ (n : ℕ) : IsFamily {S | S.IsSame (T₁ n)} :=
    IsFamily.pullBack _ (isFamily_cylindricalTargets (hJ' (n + N))) (hN n).2.2
  have h' : IsFamily {S | S.IsSame T'} := isFamily_cylindricalTargets hJ₀
  have hS (n : ℕ) : ∃ A₀ A₁, (S n).IsTwoEnded (T₀ n) (T₁ n) A₀ A₁ := (hN n).2.1
  have hfam (n : ℕ) : IsFamily ((S n).family (T₀ n) (T₁ n)) := by
    obtain ⟨A₀, A₁, h1⟩ := hS n
    exact h1.isFamily (h₀ n) (h₁ n)
  have hS' (s : ℕ → ℝ) (hs : ∀ n, 0 < s n) : TendstoTarget (fun n => (S n).scale (s n)) T' := by
    have h1 := hlim (fun n => s (n - N)) fun n => hs _
    have h2 := And.intro (h1.1.comp hadd) (h1.2.comp hadd)
    simp only [Nat.add_sub_cancel] at h2
    exact h2
  have hT' := And.intro (h'.contDiffOn_acs T' (.refl _)) (h'.contDiffOn_weight T' (.refl _))
  have hsm (n : ℕ) {T : Target} (hT : T ∈ (S n).family (T₀ n) (T₁ n)) :=
    And.intro ((hfam n).contDiffOn_acs T hT) ((hfam n).contDiffOn_weight T hT)
  have hscale (n : ℕ) {c : ℝ} (hc : 0 < c) : (S n).scale c ∈ (S n).family (T₀ n) (T₁ n) :=
    .inr (.inr ⟨c, hc, .refl _⟩)
  exact ⟨N, fun n => f (n + N), fun n => κ (n + N), _, {
    map_knot := fun n => (hN n).1.1
    map_point := fun n => (hN n).1.2
    tendsto_map := hφ
    far := ⟨Rφ, fun n => hφR (n + N)⟩
    isTwoEnded := hS
    tendsto_factor := hκ.comp hadd
    isFamily := h'.union (fun n => (hfam n).image_pullBack (φ (n + N)) one_pos) fun M T hM hT => by
      choose T'' hT'' hT using hT
      exact ⟨T', .refl _, (tendstoTarget_pullBack (hφ.comp hM.tendsto_atTop)
        (tendstoTarget_of_isTwoEnded hS h₀ h₁ hT' hS' hM hT'') (fun m => hsm _ (hT'' m)) hT').congr
          hT⟩
    mem := fun n => .inr ⟨n, S n, by simpa only [Target.scale_one] using hscale n one_pos, .refl _⟩
    mem_limit := .inl (.refl _)
    tendsto := fun s hs => by
      have h1 := tendstoTarget_pullBack hφ (hS' s hs) (fun n => hsm n (hscale n (hs n))) hT'
      simpa only [limitTarget, Target.scale_pullBack _ _ (hs _).ne'] using h1 }⟩

/-- There are such diffeomorphisms. -/
theorem IsNearTrivial.exists_isLimitFamily (h : IsNearTrivial C R J₀) (hK : KnotTendsto K K₀)
    (hp : Tendsto p atTop (𝓝 p₀)) (h₀ : ∀ s, K₀ 0 s ≠ p₀) (hJ : ∀ n, IsCylindrical (J n))
    (hJ' : ∀ n, IsCylindrical (J' n)) (hJ₀ : IsCylindrical J₀) :
    ∃ N φ f κ 𝒯, IsLimitFamily (fun n => C (n + N)) K₀ p₀ J₀ φ f κ 𝒯 := by
  obtain ⟨Rφ, φ, hφR, hφ, hφK⟩ := exists_diffeomorph_tendsto (K := fun _ => K₀) (p := fun _ => p₀)
    (fun m U hU => .of_forall fun n x => refl_mem_uniformity hU) hK tendsto_const_nhds hp h₀
  obtain ⟨N, f, κ, 𝒯, hC⟩ := h.exists_isLimitFamily_of hJ hJ' hJ₀ hφR hφ hφK
  exact ⟨N, _, f, κ, 𝒯, hC⟩

/-- Their discs are bounded curves with boundary on the cone of the limit. -/
theorem IsNearTrivial.exists_isBoundedCurve (h : IsNearTrivial C R J₀)
    {φ f κ 𝒯} (hC : IsLimitFamily C K₀ p₀ J₀ φ f κ 𝒯) : ∃ R' : ℝ, ∀ n (D : (C n).Disc),
      IsBoundedCurve (limitTarget C φ f n) (conormalCone K₀ ∪ fibreCone p₀) R' upperHalf
        {z | ∀ i, z ≠ D.puncture i} fun z => cotangentLift (φ n).symm (D.toFun z) := by
  obtain ⟨Rφ, hRφ⟩ := hC.far
  obtain ⟨R₀, hR₀⟩ := exists_norm_fst_le K₀ p₀
  obtain ⟨R', h1, h2, h3, h4⟩ : ∃ R' : ℝ, R ≤ R' ∧ Rφ ≤ R' ∧ R₀ ≤ R' ∧ 0 ≤ R' :=
    ((eventually_ge_atTop R).and ((eventually_ge_atTop Rφ).and ((eventually_ge_atTop R₀).and
      (eventually_ge_atTop 0)))).exists
  refine ⟨R', fun n D => ?_⟩
  have hL : cotangentLift (φ n) ⁻¹' (conormalCone (K n) ∪ fibreCone (p n)) =
      conormalCone K₀ ∪ fibreCone p₀ := by
    rw [preimage_union, preimage_cotangentLift_conormalCone _ (hC.map_knot n),
      preimage_cotangentLift_fibreCone _ (hC.map_point n)]
  have hφ {q : Space} : ‖(φ n).symm q‖ ≤ R' ↔ ‖q‖ ≤ R' :=
    norm_symm_le_iff fun q hq => hRφ n q (h2.trans hq.le)
  have hbound : ∀ x ∈ conormalCone (K n) ∪ fibreCone (p n), ‖x.1‖ ≤ R' := fun x hx => hφ.1 <|
    (hR₀ (cotangentLift (φ n).symm x) <| by
      rwa [← hL, mem_preimage, cotangentLift_apply_symm]).trans h3
  refine ⟨?_, fun z hz => hφ.2 ((C n).norm_disc_le h4 (fun x hx hxR => h.far n x hx
    (h1.trans hxR.le)) hbound D ⟨hz.2, hz.1⟩)⟩
  rw [← hL]
  refine (isCurve_pullBack_iff (φ n) uniqueDiffOn_upperHalf).2 ?_
  simpa only [Function.comp_def, cotangentLift_apply_symm] using D.isDisc.isCurve

end KnotContact

end
