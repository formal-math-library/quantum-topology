import Canon.Bordism.CornerMorphism
import Canon.Lemmas.Bordism.Higher.SlabIsotopy
import Canon.Lemmas.Manifold.CollarUniqueCorners
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.Manifold.Orientation.CollarSupport
import Canon.Lemmas.Manifold.SupportedConj
import Canon.Lemmas.FurtherNotions.FilledBordism.SliceManifold

/-!
# Diffeomorphisms that are the identity near a slice

Two manifolds with corners lie in the half of a vector space, and just above a height both are the
half of one submanifold. A diffeomorphism between them that is the identity at this height can be
changed into one that is the identity near it: the slices of the submanifold are carried to each
other, which gives a collar of the lowest slice in both manifolds, and collars are unique.

## Main results

* `FurtherNotions.exists_slice_isotopy`: the slices of the half of a submanifold are carried to each
  other.
* `FurtherNotions.exists_collar_of_isotopy`: the collar of the lowest slice.
* `FurtherNotions.exists_diffeomorph_eq_near_face`: the diffeomorphism that is the identity near the
  slice.
-/

open Set Function Topology HigherBord Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {m : ℕ}
  {N : Set V} {L H : V →L[ℝ] ℝ} {a δ : ℝ}

/-- The graph of a function of the height over a submanifold: a linear map that is submersive on the
submanifold together with the height is submersive on the graph together with the time. -/
theorem isSubmersiveOnAt_heightGraph {G : Type*} [AddCommGroup G] [Module ℝ G]
    {p : V →ₗ[ℝ] G} {T : Submodule ℝ G} {z : V × ℝ} (hz : H z.1 = a + δ * z.2)
    (h : IsSubmersiveOnAt (m + 1) N (p.prod (H : V →ₗ[ℝ] ℝ)) (T.prod ⊤) z.1) :
    IsSubmersiveOnAt (m + 1) {z : V × ℝ | z.1 ∈ N ∧ H z.1 = a + δ * z.2}
      ((p.comp (LinearMap.fst ℝ V ℝ)).prod (LinearMap.snd ℝ V ℝ)) (T.prod ⊤) z := by
  let g : V × ℝ → ℝ := fun z => H z.1 - a - δ * z.2
  have hg : ContDiff ℝ ∞ g := by fun_prop
  have hgd : (fderiv ℝ g z : V × ℝ →ₗ[ℝ] ℝ) =
      (H : V →ₗ[ℝ] ℝ).comp (LinearMap.fst ℝ V ℝ) - δ • LinearMap.snd ℝ V ℝ := by
    have h1 : HasFDerivAt g (H.comp (ContinuousLinearMap.fst ℝ V ℝ) -
        δ • ContinuousLinearMap.snd ℝ V ℝ) z :=
      ((H.hasFDerivAt.comp z hasFDerivAt_fst).sub_const a).sub (hasFDerivAt_snd.const_mul δ)
    rw [h1.fderiv]
    rfl
  have h2 := IsSubmersiveOnAt.inter_level (M := (ContinuousLinearMap.fst ℝ V ℝ) ⁻¹' N) (x := z)
    (p := (p.comp (LinearMap.fst ℝ V ℝ)).prod (LinearMap.snd ℝ V ℝ)) (T := T.prod ⊤) (d := m + 1)
    hg (by simp [g, hz]) (by
      refine IsSubmersiveOnAt.preimage_linear (ContinuousLinearMap.fst ℝ V ℝ) (d := m + 1)
        (by rw [Module.finrank_prod, Module.finrank_self]; ring) h
        (fun K _ y => ⟨(y, 0), 0, K.zero_mem, by simp⟩) (fun K hK w hw => ?_)
        fun e he => ⟨⟨he.1, trivial⟩, trivial⟩
      obtain ⟨e, he, hew⟩ := hK (w.1.1, w.2 + δ * w.1.2) ⟨hw.1.1, trivial⟩
      have h3 : p e = w.1.1 := congrArg Prod.fst hew
      have h4 : H e = w.2 + δ * w.1.2 := congrArg Prod.snd hew
      refine ⟨(e, w.1.2), he, ?_⟩
      rw [hgd]
      refine Prod.ext (Prod.ext h3 rfl) ?_
      simp [h4])
  refine h2.congr_inter isOpen_univ (mem_univ _) ?_
  ext z
  simp [g, sub_sub, sub_eq_zero]

/-- Where the height has no critical point it is submersive. -/
theorem isSubmersiveOnAt_height (hN : IsSubmanifold (m + 1) N) {y : V} (hy : y ∈ N)
    (hH : ∃ v ∈ tangentSpace N y, H v = 1) :
    IsSubmersiveOnAt (m + 1) N ((0 : V →ₗ[ℝ] ℝ).prod (H : V →ₗ[ℝ] ℝ))
      ((⊥ : Submodule ℝ ℝ).prod ⊤) y := by
  obtain ⟨e, he, he1⟩ := hH
  refine (isSubmersiveOnAt_iff_map_tangentSpace hy).2 ⟨hN y hy, le_antisymm ?_ fun w hw =>
    ⟨w.2 • e, Submodule.smul_mem _ _ he, Prod.ext hw.1.symm (by simp [he1])⟩⟩
  rintro _ ⟨v, -, rfl⟩
  exact ⟨rfl, trivial⟩

/-- Where moreover `L` has no critical point on the slice, the two together are submersive. -/
theorem isSubmersiveOnAt_prod_height (hN : IsSubmanifold (m + 1) N) {y : V} (hy : y ∈ N)
    (hH : ∃ v ∈ tangentSpace N y, H v = 1) (hL : ∃ v ∈ tangentSpace N y, H v = 0 ∧ L v = 1) :
    IsSubmersiveOnAt (m + 1) N ((L : V →ₗ[ℝ] ℝ).prod (H : V →ₗ[ℝ] ℝ))
      ((⊤ : Submodule ℝ ℝ).prod ⊤) y := by
  obtain ⟨e, he, he1⟩ := hH
  obtain ⟨v, hv, hv0, hv1⟩ := hL
  exact (isSubmersiveOnAt_iff_map_tangentSpace hy).2 ⟨hN y hy,
    le_antisymm (fun _ _ => ⟨trivial, trivial⟩) fun w _ => ⟨(w.1 - w.2 * L e) • v + w.2 • e,
      Submodule.add_mem _ (Submodule.smul_mem _ _ hv) (Submodule.smul_mem _ _ he),
      Prod.ext (by simp [hv1]) (by simp [hv0, he1])⟩⟩

/-- **The slices of the half of a submanifold are carried to each other** by an isotopy of the
vector space. -/
theorem exists_slice_isotopy (hN : IsSubmanifold (m + 1) N) (hδ : 0 < δ)
    (hH : ∀ y ∈ N, H y ∈ Icc a (a + δ) → ∃ v ∈ tangentSpace N y, H v = 1)
    (hL : ∀ y ∈ N, L y = 0 → H y ∈ Icc a (a + δ) → ∃ v ∈ tangentSpace N y, H v = 0 ∧ L v = 1)
    (hK : IsCompact {y | y ∈ N ∧ 0 ≤ L y ∧ H y ∈ Icc a (a + δ)}) :
    ∃ Θ Ξ : ℝ → V → V, ContDiff ℝ ∞ (fun p : ℝ × V => Θ p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × V => Ξ p.1 p.2) ∧ (∀ x, Θ 0 x = x) ∧ (∀ u x, Ξ u (Θ u x) = x) ∧
      (∀ u x, Θ u (Ξ u x) = x) ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ x,
        (Θ u x ∈ N ∧ 0 ≤ L (Θ u x) ∧ H (Θ u x) = a + δ * u) ↔ (x ∈ N ∧ 0 ≤ L x ∧ H x = a) := by
  obtain ⟨R, hR⟩ := (hK.image L.continuous).bddAbove
  have hR' : ∀ y ∈ N, 0 ≤ L y → H y ∈ Icc a (a + δ) → L y < |R| + 1 := fun y hy h0 h1 =>
    ((hR ⟨y, ⟨hy, h0, h1⟩, rfl⟩).trans (le_abs_self R)).trans_lt (lt_add_one _)
  have hR0 : 0 < |R| + 1 := by positivity
  let ℓ : V →L[ℝ] ℝ := (|R| + 1)⁻¹ • L
  have hℓ : ∀ y, ℓ y = (|R| + 1)⁻¹ * L y := fun _ => rfl
  have hℓ0 : ∀ y, 0 ≤ ℓ y ↔ 0 ≤ L y := fun y => by
    rw [hℓ, mul_nonneg_iff_of_pos_left (inv_pos.2 hR0)]
  have hℓ1 : ∀ y, ℓ y < 1 ↔ L y < |R| + 1 := fun y => by
    rw [hℓ, inv_mul_lt_iff₀ hR0, mul_one]
  have hu : ∀ u ∈ Icc (0 : ℝ) 1, a + δ * u ∈ Icc a (a + δ) := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hmem : ∀ y ∈ N, ∀ u ∈ Icc (0 : ℝ) 1, H y = a + δ * u → (ℓ y ∈ Icc (0 : ℝ) 1 ↔ 0 ≤ L y) :=
    fun y hy u hu' h => ⟨fun h' => (hℓ0 y).1 h'.1, fun h' => ⟨(hℓ0 y).2 h',
      ((hℓ1 y).2 (hR' y hy h' (h ▸ hu u hu'))).le⟩⟩
  have hs : ∀ z : V × ℝ, z ∈ {z : V × ℝ | z.1 ∈ N ∧ H z.1 = a + δ * z.2} →
      ℓ z.1 ∈ Icc (0 : ℝ) 1 → z.2 ∈ Icc (0 : ℝ) 1 → ∃ (p : V →L[ℝ] ℝ) (T : Submodule ℝ ℝ) (e : V),
        (ℓ z.1 ∉ Ioo (0 : ℝ) 1 → p = L ∧ L e = 1) ∧ (∀ x, p x ∈ T) ∧
        IsSubmersiveOnAt (m + 1) {z : V × ℝ | z.1 ∈ N ∧ H z.1 = a + δ * z.2}
          (((p : V →ₗ[ℝ] ℝ).comp (LinearMap.fst ℝ V ℝ)).prod (LinearMap.snd ℝ V ℝ)) (T.prod ⊤)
            z := by
    intro z hz h1 h2
    have h3 := hz.2 ▸ hu _ h2
    by_cases h4 : ℓ z.1 ∈ Ioo (0 : ℝ) 1
    · exact ⟨0, ⊥, 0, fun h => absurd h4 h, fun _ => rfl, isSubmersiveOnAt_heightGraph hz.2
        (isSubmersiveOnAt_height hN hz.1 (hH _ hz.1 h3))⟩
    · have h5 : L z.1 = 0 := by
        by_contra h
        have h6 := (hℓ0 _).1 h1.1
        exact h4 ⟨mul_pos (inv_pos.2 hR0) (h6.lt_of_ne' h), (hℓ1 _).2 (hR' _ hz.1 h6 h3)⟩
      obtain ⟨e, he, he0, he1⟩ := hL _ hz.1 h5 h3
      exact ⟨L, ⊤, e, fun _ => ⟨rfl, he1⟩, fun _ => trivial, isSubmersiveOnAt_heightGraph hz.2
        (isSubmersiveOnAt_prod_height hN hz.1 (hH _ hz.1 h3) ⟨e, he, he0, he1⟩)⟩
  have hc : IsCompact {z ∈ {z : V × ℝ | z.1 ∈ N ∧ H z.1 = a + δ * z.2} |
      ℓ z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc (0 : ℝ) 1} := by
    have h1 := hK.image (f := fun y => (y, (H y - a) / δ)) (by fun_prop)
    convert h1 using 1
    ext z
    constructor
    · rintro ⟨hz, h2, h3⟩
      refine ⟨z.1, ⟨hz.1, (hmem _ hz.1 _ h3 hz.2).1 h2, hz.2 ▸ hu _ h3⟩, Prod.ext rfl ?_⟩
      show (H z.1 - a) / δ = z.2
      rw [hz.2]
      field_simp
      ring
    · rintro ⟨y, ⟨h1, h2, h3⟩, rfl⟩
      have h4 : H y = a + δ * ((H y - a) / δ) := by
        field_simp
        ring
      have h5 : (H y - a) / δ ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.2 h3.1) hδ.le, (div_le_one hδ).2 (by linarith [h3.2])⟩
      exact ⟨⟨h1, h4⟩, (hmem _ h1 _ h5 h4).2 h2, h5⟩
  obtain ⟨Θ, Ξ, hΘ, hΞ, h0, hΞΘ, hΘΞ, hlev, hT⟩ := exists_slab_isotopy hc (fun z hz => by
    obtain ⟨p, T, e, -, -, -, c, F, -, hF, -⟩ := hs z hz.1 hz.2.1 hz.2.2
    exact ⟨c, F, hF⟩) fun z hz => by
    obtain ⟨p, T, e, hp, hpT, hsub⟩ := hs z hz.1 hz.2.1 hz.2.2
    obtain ⟨F, U, hU, hzU, hF, hFt⟩ := IsSubmersiveOnAt.exists_tangent_lift (S := ℝ)
      (P := (p.comp (ContinuousLinearMap.fst ℝ V ℝ)).prod (ContinuousLinearMap.snd ℝ V ℝ))
      (W := fun _ => ContinuousLinearMap.inr ℝ ℝ ℝ) hsub (fun _ _ _ _ => ⟨hpT _, trivial⟩)
      (.of_forall fun _ => contDiffAt_const) fun _ _ => ⟨T.zero_mem, trivial⟩
    refine ⟨fun y => F y 1 - p (F y 1).1 • (e, 0), U, hU, hzU, ?_, fun y hy => ⟨fun hyT => ?_,
      fun h => ?_⟩⟩
    · have h1 : ContDiffOn ℝ ∞ (fun y => F y 1) U := hF.clm_apply contDiffOn_const
      exact h1.sub ((p.contDiff.comp_contDiffOn h1.fst).smul contDiffOn_const)
    · obtain ⟨h1, h2⟩ := hFt y hy hyT 1
      have h3 : p (F y 1).1 = 0 := congrArg Prod.fst h2
      beta_reduce
      rw [h3, zero_smul, sub_zero]
      exact ⟨h1, congrArg Prod.snd h2⟩
    · obtain ⟨rfl, he⟩ := hp h
      simp [hℓ, he]
  refine ⟨Θ, Ξ, hΘ, hΞ, h0, hΞΘ, hΘΞ, fun u hu' x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 := (hlev u x).2.2.1 ((hmem _ h.1 u hu' h.2.2).2 h.2.1)
    have h2 := (hT u hu' x h1).1 ⟨h.1, h.2.2⟩
    exact ⟨h2.1, (hℓ0 x).1 h1.1, by simpa using h2.2⟩
  · have h1 : ℓ x ∈ Icc (0 : ℝ) 1 := (hmem x h.1 0 (by simp) (by simpa using h.2.2)).2 h.2.1
    have h2 := (hT u hu' x h1).2 ⟨h.1, by simpa using h.2.2⟩
    exact ⟨h2.1, (hℓ0 _).1 ((hlev u x).2.2.2 h1).1, h2.2⟩

/-- A smooth increasing function that carries the half-line `[0, ∞)` to `[0, 1)`. -/
def halfLineTime (s : ℝ) : ℝ := 2 / Real.pi * Real.arctan s

/-- The function is smooth. -/
theorem contDiff_halfLineTime : ContDiff ℝ ∞ halfLineTime :=
  contDiff_const.mul Real.contDiff_arctan

/-- The function is increasing. -/
theorem strictMono_halfLineTime : StrictMono halfLineTime :=
  fun _ _ h => mul_lt_mul_of_pos_left (Real.arctan_strictMono h) (div_pos two_pos Real.pi_pos)

/-- The function vanishes at the end of the half-line. -/
theorem halfLineTime_zero : halfLineTime 0 = 0 := by simp [halfLineTime]

/-- On the half-line the values are in `[0, 1)`. -/
theorem halfLineTime_mem {s : ℝ} (hs : 0 ≤ s) : halfLineTime s ∈ Ico (0 : ℝ) 1 := by
  refine ⟨halfLineTime_zero ▸ strictMono_halfLineTime.monotone hs, ?_⟩
  have h := Real.arctan_lt_pi_div_two s
  rw [halfLineTime, div_mul_eq_mul_div, div_lt_one Real.pi_pos]
  linarith

/-- Every number in `[0, 1)` is a value. -/
theorem exists_halfLineTime_eq {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ∃ s, 0 ≤ s ∧ halfLineTime s = t := by
  have hπ := Real.pi_pos
  have h0 : 0 ≤ t * (Real.pi / 2) := mul_nonneg ht.1 (by positivity)
  have h1 : t * (Real.pi / 2) < Real.pi / 2 := by nlinarith [ht.2]
  refine ⟨Real.tan (t * (Real.pi / 2)), Real.tan_nonneg_of_nonneg_of_le_pi_div_two h0 h1.le, ?_⟩
  rw [halfLineTime, Real.arctan_tan (by linarith) h1]
  field_simp

section Collar

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {S : Type} [TopologicalSpace S] [ChartedSpace G S] [IsManifold J ∞ S]
  {ι : S → V} {Θ Ξ : ℝ → V → V}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {W : Type} [TopologicalSpace W] [ChartedSpace B W] [IsManifold I ∞ W] [CompactSpace W]
  {j : W → V}

/-- **The collar of the lowest slice** in a manifold with corners that is the half of the
submanifold up to some height: it follows the isotopy of the slices. -/
theorem exists_collar_of_isotopy (hδ : 0 < δ)
    (hΘ : ContDiff ℝ ∞ fun p : ℝ × V => Θ p.1 p.2) (hΞ : ContDiff ℝ ∞ fun p : ℝ × V => Ξ p.1 p.2)
    (hΞΘ : ∀ u x, Ξ u (Θ u x) = x) (hΘΞ : ∀ u x, Θ u (Ξ u x) = x)
    (hT : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x,
      (Θ u x ∈ N ∧ 0 ≤ L (Θ u x) ∧ H (Θ u x) = a + δ * u) ↔ (x ∈ N ∧ 0 ≤ L x ∧ H x = a))
    (hι : ContMDiff J 𝓘(ℝ, V) ∞ ι) (hιe : IsEmbedding ι)
    (hιd : ∀ x, Injective (mfderiv J 𝓘(ℝ, V) ι x))
    (hιr : range ι = {y | y ∈ N ∧ 0 ≤ L y ∧ H y = a})
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1)
    (hj : ContMDiff I 𝓘(ℝ, V) ∞ j) (hji : Injective j)
    (hjd : ∀ x, Injective (mfderiv I 𝓘(ℝ, V) j x))
    (hjr : range j ∩ {y | H y ≤ a + δ} = {y | y ∈ N ∧ 0 ≤ L y ∧ H y ∈ Icc a (a + δ)}) :
    ∃ c : EuclideanHalfSpace 1 × S → W, IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c ∧ Injective c ∧
      range c = {w | H (j w) < a + δ} ∧
        ∀ p, j (c p) = Θ (halfLineTime (halfLineCoord p.1)) (ι p.2) := by
  let C : EuclideanHalfSpace 1 × S → V := fun p => Θ (halfLineTime (halfLineCoord p.1)) (ι p.2)
  have hσ : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ fun t => halfLineTime (halfLineCoord t) :=
    contDiff_halfLineTime.contMDiff.comp contMDiff_halfLineCoord
  have hC : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ, V) ∞ C :=
    hΘ.contMDiff.comp ((hσ.comp contMDiff_fst).prodMk_space (hι.comp contMDiff_snd))
  have hIcc : ∀ t : EuclideanHalfSpace 1, halfLineTime (halfLineCoord t) ∈ Ico (0 : ℝ) 1 :=
    fun t => halfLineTime_mem (halfLineCoord_nonneg t)
  have hCN : ∀ p, C p ∈ N ∧ 0 ≤ L (C p) ∧ H (C p) = a + δ * halfLineTime (halfLineCoord p.1) :=
    fun p => (hT _ (Ico_subset_Icc_self (hIcc p.1)) _).2 (hιr.le (mem_range_self p.2))
  have hCa : ∀ p, H (C p) < a + δ := fun p => by
    rw [(hCN p).2.2]
    nlinarith [(hIcc p.1).2]
  have hCj : ∀ p, C p ∈ range j := fun p => by
    refine (hjr.ge ⟨(hCN p).1, (hCN p).2.1, ?_, (hCa p).le⟩).1
    rw [(hCN p).2.2]
    nlinarith [(hIcc p.1).1]
  choose c hc using hCj
  -- the height and the foot of a point determine it
  let R : V → ℝ × V := fun y => ((H y - a) / δ, Ξ ((H y - a) / δ) y)
  have hHd : ContDiff ℝ ∞ fun y : V => (H y - a) / δ := by fun_prop
  have hR : ContMDiff 𝓘(ℝ, V) (𝓘(ℝ).prod 𝓘(ℝ, V)) ∞ R :=
    hHd.contMDiff.prodMk (hΞ.comp (hHd.prodMk contDiff_id)).contMDiff
  have hRC : R ∘ C = Prod.map (fun t => halfLineTime (halfLineCoord t)) ι := funext fun p => by
    have h : (H (C p) - a) / δ = halfLineTime (halfLineCoord p.1) := by
      rw [(hCN p).2.2]
      field_simp
      ring
    exact Prod.ext h (by
      change Ξ ((H (C p) - a) / δ) (C p) = ι p.2
      rw [h, hΞΘ])
  have hce : IsEmbedding c := by
    have h1 : IsEmbedding halfLineTime := strictMono_halfLineTime.isEmbedding_of_ordConnected
      (isPreconnected_range contDiff_halfLineTime.continuous).ordConnected
    have h2 : IsEmbedding halfLineCoord := Function.LeftInverse.isEmbedding halfLineMk_coord
      continuous_halfLineMk continuous_halfLineCoord
    have h3 : IsEmbedding C := IsEmbedding.of_comp hC.continuous hR.continuous
      (hRC ▸ (h1.comp h2).prodMap hιe)
    have h4 : IsEmbedding j := (hj.continuous.isClosedEmbedding hji).isEmbedding
    exact IsEmbedding.of_comp (h4.continuous_iff.2 ((funext hc : j ∘ c = C) ▸ hC.continuous))
      hj.continuous ((funext hc : j ∘ c = C) ▸ h3)
  have hrange : range c = {w | H (j w) < a + δ} := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨p, rfl⟩
      exact (congrArg H (hc p)).trans_lt (hCa p)
    · have h1 := hjr.le ⟨mem_range_self w, (le_of_lt hw : H (j w) ≤ a + δ)⟩
      have h2 : (H (j w) - a) / δ ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.2 h1.2.2.1) hδ.le,
        (div_lt_one hδ).2 (sub_lt_iff_lt_add'.2 hw)⟩
      obtain ⟨s, hs, hst⟩ := exists_halfLineTime_eq h2
      obtain ⟨x, hx⟩ := hιr.ge ((hT _ (Ico_subset_Icc_self h2) (Ξ ((H (j w) - a) / δ) (j w))).1 (by
        rw [hΘΞ]
        refine ⟨h1.1, h1.2.1, ?_⟩
        field_simp
        ring))
      refine ⟨(halfLineMk s, x), hji ?_⟩
      rw [hc]
      change Θ (halfLineTime (halfLineCoord (halfLineMk s))) (ι x) = j w
      rw [halfLineCoord_mk_of_nonneg hs, hst, hx, hΘΞ]
  have hcs : ContMDiff ((𝓡∂ 1).prod J) I ∞ c :=
    contMDiff_of_comp_eq_of_injective_mfderiv hj hji hjd hC hc
  refine ⟨c, isLocalDiffeomorph_of_isOpenEmbedding hcs ⟨hce, ?_⟩ fun p => ?_, hce.injective, hrange,
    hc⟩
  · rw [hrange]
    exact isOpen_lt (H.continuous.comp hj.continuous) continuous_const
  · have hσd : Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun t => halfLineTime (halfLineCoord t)) p.1) := by
      have h1 : HasDerivAt halfLineTime (2 / Real.pi * (1 / (1 + halfLineCoord p.1 ^ 2)))
        (halfLineCoord p.1) := (Real.hasDerivAt_arctan _).const_mul _
      have h2 : 2 / Real.pi * (1 / (1 + halfLineCoord p.1 ^ 2)) ≠ 0 := by positivity
      have h3 := h1.hasFDerivAt.hasMFDerivAt.comp p.1 (hasMFDerivAt_halfLineCoord p.1)
      refine (congrArg (fun D => Injective (DFunLike.coe D)) h3.mfderiv).mpr
        fun (u v : EuclideanSpace ℝ (Fin 1)) h => PiLp.ext fun i => ?_
      fin_cases i
      exact mul_right_cancel₀ h2 h
    have hCd : Injective (mfderiv ((𝓡∂ 1).prod J) 𝓘(ℝ, V) C p) := by
      refine Injective.of_comp (f := mfderiv 𝓘(ℝ, V) (𝓘(ℝ).prod 𝓘(ℝ, V)) R (C p)) ?_
      have h := mfderiv_comp p (hR.mdifferentiableAt (by simp))
        (hC.mdifferentiableAt (by simp) (x := p))
      rw [hRC, mfderiv_prodMap (hσ.mdifferentiableAt (by simp))
        (hι.mdifferentiableAt (by simp))] at h
      exact (congrArg (fun L => Injective (DFunLike.coe L)) h).mp (hσd.prodMap (hιd _))
    have hcd : Injective (mfderiv ((𝓡∂ 1).prod J) I c p) := by
      rw [← show j ∘ c = C from funext hc, mfderiv_comp p (hj.mdifferentiableAt (by simp))
        (hcs.mdifferentiableAt (by simp))] at hCd
      exact Injective.of_comp hCd
    let D : EuclideanSpace ℝ (Fin 1) × F →L[ℝ] E := mfderiv ((𝓡∂ 1).prod J) I c p
    exact ⟨hcd, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
      (by rw [hdim]; simp [add_comm])).1 hcd⟩

end Collar

/-- **A diffeomorphism that is the identity on the lowest slice is changed into one that is the
identity near it**, and nothing is changed above the height `a + δ`. -/
theorem exists_diffeomorph_eq_near_face [NeZero m] (hN : IsSubmanifold (m + 1) N) (hδ : 0 < δ)
    (hH : ∀ y ∈ N, H y ∈ Icc a (a + δ) → ∃ v ∈ tangentSpace N y, H v = 1)
    (hL : ∀ y ∈ N, L y = 0 → H y ∈ Icc a (a + δ) → ∃ v ∈ tangentSpace N y, H v = 0 ∧ L v = 1)
    {W W' : Bordism.CornerPiece} [CompactSpace W.carrier] [CompactSpace W'.carrier]
    (hW : Module.finrank ℝ W.vectorSpace = m + 1) (hW' : Module.finrank ℝ W'.vectorSpace = m + 1)
    {j : W.carrier → V} (hj : ContMDiff W.modelWithCorners 𝓘(ℝ, V) ∞ j) (hji : Injective j)
    (hjd : ∀ x, Injective (mfderiv W.modelWithCorners 𝓘(ℝ, V) j x))
    (hjr : range j ∩ {y | H y ≤ a + δ} = {y | y ∈ N ∧ 0 ≤ L y ∧ H y ∈ Icc a (a + δ)})
    {j' : W'.carrier → V} (hj' : ContMDiff W'.modelWithCorners 𝓘(ℝ, V) ∞ j') (hji' : Injective j')
    (hjd' : ∀ x, Injective (mfderiv W'.modelWithCorners 𝓘(ℝ, V) j' x))
    (hjr' : range j' ∩ {y | H y ≤ a + δ} = {y | y ∈ N ∧ 0 ≤ L y ∧ H y ∈ Icc a (a + δ)})
    (e : W.carrier ≃ₘ^∞⟮W.modelWithCorners, W'.modelWithCorners⟯ W'.carrier)
    (he : W.orientation.Preserves W'.orientation e) (hend : ∀ w, H (j w) = a → j' (e w) = j w) :
    ∃ (e₁ : W.carrier ≃ₘ^∞⟮W.modelWithCorners, W'.modelWithCorners⟯ W'.carrier) (δ' : ℝ), 0 < δ' ∧
      W.orientation.Preserves W'.orientation e₁ ∧ (∀ w, H (j w) ≤ a + δ' → j' (e₁ w) = j w) ∧
        ∀ w, a + δ ≤ H (j' (e w)) → e₁ w = e w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  have hK : IsCompact {y | y ∈ N ∧ 0 ≤ L y ∧ H y ∈ Icc a (a + δ)} := by
    rw [← hjr]
    exact (isCompact_range hj.continuous).inter_right
      (isClosed_le H.continuous continuous_const)
  obtain ⟨Θ, Ξ, hΘ, hΞ, h0, hΞΘ, hΘΞ, hT⟩ := exists_slice_isotopy hN hδ hH hL hK
  -- the slice at the height `a` is a manifold with boundary
  have ha : a ∈ Icc a (a + δ) := ⟨le_rfl, by linarith⟩
  let S : Set V := {y | y ∈ N ∩ {y | H y = a} ∧ 0 ≤ L y}
  have hS : ∀ x : S, ∃ C : DomainChart (𝓡∂ (k + 1)) S, (x : V) ∈ C.source :=
    exists_domainChart_half (fun y hy => by
      obtain ⟨-, c, F, hc, hF, -⟩ := isSubmersiveOnAt_inter_height hy.2
        (isSubmersiveOnAt_height hN hy.1 (hH y hy.1 (hy.2.symm ▸ ha)))
      exact ⟨c, F, hc, hF⟩) fun y hy hy0 => isSubmersiveOnAt_inter_height hy.2
        (isSubmersiveOnAt_prod_height hN hy.1 (hH y hy.1 (hy.2.symm ▸ ha))
          (hL y hy.1 hy0 (hy.2.symm ▸ ha)))
  let _ := DomainChart.chartedSpace hS
  have := DomainChart.isManifold hS
  have hSr : range (Subtype.val : S → V) = {y | y ∈ N ∧ 0 ≤ L y ∧ H y = a} := by
    rw [Subtype.range_coe]
    ext y
    exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
  have : CompactSpace S := isCompact_iff_compactSpace.1 (by
    rw [← Subtype.range_coe (s := S), hSr]
    convert hK.inter_right (isClosed_eq H.continuous continuous_const) using 1
    ext y
    exact ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2 ▸ ha⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2.1, h.2⟩⟩)
  have hdim : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F],
      Module.finrank ℝ F = k + 1 + 1 →
        Module.finrank ℝ F = Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) + 1 :=
    fun h => h.trans (by simp)
  obtain ⟨c, hc, hci, hcr, hcj⟩ := exists_collar_of_isotopy hδ hΘ hΞ hΞΘ hΘΞ hT
    (DomainChart.contMDiff_val hS) .subtypeVal (DomainChart.injective_mfderiv_val hS) hSr (hdim hW)
    hj hji hjd hjr
  obtain ⟨c', hc', hci', hcr', hcj'⟩ := exists_collar_of_isotopy hδ hΘ hΞ hΞΘ hΘΞ hT
    (DomainChart.contMDiff_val hS) .subtypeVal (DomainChart.injective_mfderiv_val hS) hSr (hdim hW')
    hj' hji' hjd' hjr'
  have hz : halfLineTime (halfLineCoord (halfLineMk 0)) = 0 := by
    rw [halfLineCoord_mk_of_nonneg le_rfl, halfLineTime_zero]
  have hc0 : ∀ x, j (c (halfLineMk 0, x)) = x := fun x => by rw [hcj, hz, h0]
  have hec0 : ∀ x, e (c (halfLineMk 0, x)) = c' (halfLineMk 0, x) := fun x => hji' <| by
    rw [hend _ (by rw [hc0]; exact x.2.1.2), hc0, hcj', hz, h0]
  obtain ⟨Γ, ε, R, hε, hnear, hfar, -⟩ := exists_collar_transition (c := e ∘ c) (B := ∅)
    (fun p => (hc p).comp _ _ (e.isLocalDiffeomorph _)) (e.injective.comp hci) hc' hci' hec0 one_pos
    fun _ h => absurd h (notMem_empty _)
  have hfar' : ∀ q, R ≤ halfLineCoord q.1 → Γ.symm q = q := fun q hq => by
    conv_lhs => rw [← hfar q hq]
    exact Γ.symm_apply_apply q
  let Φ := collarConjDiffeomorph hc' hci' Γ.symm.contMDiff Γ.contMDiff hfar' hfar
    Γ.symm_apply_apply Γ.apply_symm_apply
  have hΦ : W'.orientation.Preserves W'.orientation Φ :=
    Orientation.preserves_of_eq_id_off_collar _ (n := ∞) (by simp) Φ.isLocalDiffeomorph
      hc'.contMDiff.continuous hci' fun _ hy => collarConj_of_notMem_image hci' hfar' hy
  have hε0 : 0 < halfLineTime ε := halfLineTime_zero ▸ strictMono_halfLineTime hε
  refine ⟨e.trans Φ, δ * halfLineTime ε / 2, by positivity, he.diffeomorph_trans hΦ, fun w hw => ?_,
    fun w hw => collarConj_of_notMem_range (fun h => ?_) _⟩
  · have hw' : H (j w) < a + δ := by nlinarith [(halfLineTime_mem hε.le).2]
    obtain ⟨p, rfl⟩ := hcr.ge hw'
    have hp : halfLineCoord p.1 < ε := strictMono_halfLineTime.lt_iff_lt.1 (by
      have h := ((hT _ (Ico_subset_Icc_self (halfLineTime_mem (halfLineCoord_nonneg p.1))) _).2
        (hSr.le (mem_range_self p.2))).2.2
      rw [hcj, h] at hw
      nlinarith)
    change j' (collarConj c' Γ.symm (e (c p))) = j (c p)
    rw [← show c' (Γ p) = e (c p) from hnear p hp, collarConj_apply hci', Γ.symm_apply_apply, hcj,
      hcj']
  · exact absurd (hcr'.le h) (not_lt.2 hw)

end FurtherNotions
