/-
The peripheral deck transformations of a punctured surface as words in a free group.
-/
import Canon.Lemmas.Covering.LoopLines
import Canon.Lemmas.FurtherNotions.FuchsianComponent.PeripheralDeck
import Canon.Lemmas.Surface.PuncturedBasis.Basic
import Mathlib.Analysis.Complex.CoveringMap

/-!
# The words of the punctures

The deck group of the universal cover of a punctured surface of genus `g` with `m + 1` punctures is
free, with a basis in which the loops round the punctures are standard words.  The peripheral deck
transformations are the conjugates of the powers of these words.

## Main results

* `Hyperbolic.exists_loopLine_of_representsLoop`: lines over a closed curve.
* `Hyperbolic.exists_mulEquiv_isPeripheralDeck`: the peripheral deck transformations.
-/

open Filter Topology Set MulOpposite FundamentalGroup Metric

namespace Hyperbolic

variable {S E G : Type*} [TopologicalSpace S] [TopologicalSpace E] [Group G] [MulAction G E]
  {p : E → S}

/-- A path from a point to its translate is one period of a line over a closed curve. -/
theorem exists_loopLine_of_path (hp : IsQuotientCoveringMap p G) {g : G} {e : E}
    (Γ : Path e (g • e)) : ∃ (c : C(Circle, S)) (L : ℝ → E),
      (∀ t : unitInterval, c (Circle.exp (2 * Real.pi * t)) = p (Γ t)) ∧ Continuous L ∧
        (∀ t, L (t + 1) = g • L t) ∧ ∀ t, p (L t) = c (Circle.exp (2 * Real.pi * t)) := by
  obtain ⟨c, hc⟩ := exists_circleMap ((Γ.map hp.continuous).cast rfl (hp.map_smul g).symm)
  have hc' (t : unitInterval) : c (Circle.exp (2 * Real.pi * t)) = p (Γ t) := hc t
  obtain ⟨L, b, hL, hb, hLc⟩ := hp.exists_loopLine c
  obtain ⟨h, hh⟩ := hp.exists_smul_eq_of_comp_eq (f₁ := Γ) (f₂ := fun t : unitInterval => L t)
    Γ.continuous (hL.comp continuous_subtype_val) fun t => by rw [hLc, hc']
  have := hp.toContinuousConstSMul
  have := hp.isCancelSMul
  have h0 : e = h • L 0 := by simpa using hh 0
  have h1 : g • e = h • b • L 0 := by simpa [← hb 0] using hh 1
  have hg : g = h * b * h⁻¹ := IsCancelSMul.right_cancel _ _ e (by
    rw [h1, mul_smul, mul_smul, h0, inv_smul_smul])
  refine ⟨c, fun t => h • L t, hc', hL.const_smul h, fun t => ?_, fun t => by rw [hp.map_smul, hLc]⟩
  show h • L (t + 1) = g • h • L t
  rw [hb, hg, mul_smul, mul_smul, inv_smul_smul]

/-- The lines of a peripheral deck transformation can be pushed off a compact set. -/
theorem IsPeripheralDeck.exists_loopLine_notMem {hp : IsQuotientCoveringMap p G} {g : G}
    (h : IsPeripheralDeck hp g) {K : Set S} (hK : IsCompact K) :
    ∃ L : ℝ → E, Continuous L ∧ (∀ t, L (t + 1) = g • L t) ∧ ∀ t, p (L t) ∉ K := by
  obtain ⟨f, hf, e, Γ, hΓ⟩ := (isPeripheralDeck_iff hp).1 h
  obtain ⟨c, L, hc, hL, hLg, hLc⟩ := exists_loopLine_of_path hp Γ
  obtain ⟨c', hcc, hc'⟩ := PuncturedDisc.exists_homotopic_forall_notMem hf hK (c := c) fun z => by
    obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
    exact hc t ▸ hΓ t
  obtain ⟨L', hL', hL'g, hL'c⟩ := hp.exists_loopLine_of_homotopic hcc hL hLg hLc
  exact ⟨L', hL', hL'g, fun t => hL'c t ▸ hc' _⟩

/-- The deck transformation of an element that represents a closed curve moves a line over it. -/
theorem exists_loopLine_of_representsLoop (hp : IsQuotientCoveringMap p G) {e : E}
    {γ : FundamentalGroup S (p e)} {c : C(Circle, S)} (h : RepresentsLoop γ c) :
    ∃ L : ℝ → E, Continuous L ∧
      (∀ t, L (t + 1) = (hp.fundamentalGroupToMulOpposite ⟨e, rfl⟩ γ).unop • L t) ∧
        ∀ t, p (L t) = c (Circle.exp (2 * Real.pi * t)) := by
  obtain ⟨l, ℓ, rfl, hl, hℓ⟩ := representsLoop_iff_exists_homotopic.1 h
  obtain ⟨L, b, hL, hb, hLℓ⟩ := hp.exists_loopLine ℓ
  have := hp.toContinuousConstSMul
  obtain ⟨a, ha⟩ := hp.apply_eq_iff_mem_orbit.1 (show p e = p (L 0) by
    rw [hLℓ, ← l.source, hl]
    simp [circleLoop])
  have hper (t : ℝ) : a • L (t + 1) = (a * b * a⁻¹) • a • L t := by
    rw [hb, mul_smul, mul_smul, inv_smul_smul]
  let Γ : Path e ((a * b * a⁻¹) • e) :=
    { toFun := fun t : unitInterval => a • L t
      continuous_toFun := (hL.comp continuous_subtype_val).const_smul a
      source' := by simpa using ha
      target' := by simpa [ha] using hper 0 }
  have hl' : l = (Γ.map hp.continuous).cast rfl (hp.map_smul _).symm :=
    Path.ext (funext fun t => by
      show l t = p (a • L t)
      rw [hp.map_smul, hLℓ, hl]
      rfl)
  have hd : hp.fundamentalGroupToMulOpposite ⟨e, rfl⟩ (fromPath (.mk l)) = op (a * b * a⁻¹) := by
    rw [hp.fundamentalGroupToMulOpposite_apply_eq_Iff, hl']
    exact congrArg Subtype.val (hp.isCoveringMap.monodromy_eq_of_map_eq (ex := ⟨e, rfl⟩)
      (ey := ⟨_, hp.map_smul _⟩) (.mk Γ) rfl).symm
  rw [hd, MulOpposite.unop_op]
  exact hp.exists_loopLine_of_homotopic hℓ (hL.const_smul a) hper fun t =>
    (hp.map_smul a).trans (hLℓ t)


/-- **The peripheral deck transformations of a punctured surface** of genus `g` are the conjugates
of the powers of the words of the punctures in a free basis of the deck group. -/
theorem exists_mulEquiv_isPeripheralDeck [SimplyConnectedSpace E] {Sbar : Type*}
    [TopologicalSpace Sbar] {ι : S → Sbar} {g m : ℕ} (hS : Surface.IsPuncturedSurface ι g (m + 1))
    (hp : IsQuotientCoveringMap p G) :
    ∃ e : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) ≃* G, ∀ a, IsPeripheralDeck hp a ↔
      ∃ (k : Fin (m + 1)) (n : ℤ) (b : G), a = b * e (Surface.peripheralWord g m k) ^ n * b⁻¹ := by
  have hι := hS.2.1
  have := hS.1.t2Space
  have := hS.1.compactSpace
  have := hp.toContinuousConstSMul
  have := hp.isCancelSMul
  obtain ⟨D, hD, hdis, hrange⟩ := hS.exists_centred_discs
  let v : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hv : Continuous v := v.continuous
  -- the half cylinders over the punctured discs and their lifts
  have hne : ∀ k (z : ℂ), D k (v (Complex.exp z)) ∈ range ι := fun k z => by
    rw [hrange]
    rintro ⟨j, hj⟩
    obtain rfl : j = k := by
      by_contra hjk
      exact disjoint_left.1 (hdis hjk) ⟨0, rfl⟩ ⟨_, hj.symm⟩
    exact z.exp_ne_zero (v.map_eq_zero_iff.1 ((hD j).injective hj).symm)
  choose Q hQ using hne
  have hQc (k) : Continuous (Q k) := hι.isInducing.continuous_iff.2 (by
    rw [show ι ∘ Q k = fun z => D k (v (Complex.exp z)) from funext (hQ k)]
    exact (hD k).continuous.comp (hv.comp Complex.continuous_exp))
  have hQper (k z) : Q k (z + 2 * Real.pi * Complex.I) = Q k z := hι.injective (by
    rw [hQ, hQ, Complex.exp_periodic])
  have hJ (k) : ∃ (J : ℂ → E) (b : G), Continuous J ∧ (∀ z, p (J z) = Q k z) ∧
      ∀ z, J (z + 2 * Real.pi * Complex.I) = b • J z := by
    obtain ⟨e₀, he₀⟩ := hp.surjective (Q k 0)
    obtain ⟨J, ⟨-, hJ⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts ⟨_, hQc k⟩ 0 e₀ he₀
    have hJp (z) : p (J z) = Q k z := congrFun hJ z
    obtain ⟨b, hb⟩ := hp.exists_smul_eq_of_comp_eq
      (f₁ := fun z => J (z + 2 * Real.pi * Complex.I)) (f₂ := J) (by fun_prop) J.continuous
      fun z => by rw [hJp, hJp, hQper]
    exact ⟨J, b, J.continuous, hJp, hb⟩
  choose J b hJ hJp hJb using hJ
  have hJn (k) (n : ℤ) : ∀ z, J k (z + n * (2 * Real.pi * Complex.I)) = b k ^ n • J k z := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro z
      rw [show z + ((n : ℤ) + 1 : ℤ) * (2 * Real.pi * Complex.I) =
        z + 2 * Real.pi * Complex.I + (n : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring, ih,
        hJb, zpow_add_one, mul_smul]
    | pred n ih =>
      intro z
      have h := hJb k (z + (-n - 1 : ℤ) * (2 * Real.pi * Complex.I))
      rw [show z + (-n - 1 : ℤ) * (2 * Real.pi * Complex.I) + 2 * Real.pi * Complex.I =
        z + (-n : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring, ih] at h
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, mul_smul, h, inv_smul_smul, ← sub_eq_neg_add]
  -- a transformation that is peripheral is conjugate to a power
  have key (a : G) : IsPeripheralDeck hp a ↔ ∃ k, ∃ (n : ℤ) (c : G), a = c * b k ^ n * c⁻¹ := by
    constructor
    · intro h
      let W : Fin (m + 1) → Set Sbar := fun k => D k '' ball 0 1
      have hW (k) : IsOpen (W k) := (hD k).isOpenMap _ isOpen_ball
      have hWι : (⋃ k, W k)ᶜ ⊆ range ι := by
        rw [compl_subset_comm, hrange, compl_compl]
        rintro _ ⟨k, rfl⟩
        exact mem_iUnion.2 ⟨k, 0, mem_ball_self one_pos, rfl⟩
      obtain ⟨L, hL, hLa, hLK⟩ := h.exists_loopLine_notMem (K := ι ⁻¹' (⋃ k, W k)ᶜ)
        (hι.isInducing.isCompact_preimage' (isOpen_iUnion hW).isClosed_compl.isCompact hWι)
      -- the line over one disc
      have hsub : range (ι ∘ p ∘ L) ⊆ ⋃ k, W k := range_subset_iff.2 fun t => not_not.1 (hLK t)
      have hc : Continuous (ι ∘ p ∘ L) := hι.continuous.comp (hp.continuous.comp hL)
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hsub (mem_range_self 0))
      have hin : range (ι ∘ p ∘ L) ⊆ W k := by
        refine (isPreconnected_range hc).subset_left_of_subset_union
          (hW k) (isOpen_iUnion fun j : {j // j ≠ k} => hW j) ?_ ?_ ⟨_, mem_range_self 0, hk⟩
        · exact disjoint_iUnion_right.2 fun j => (hdis (Ne.symm j.2)).mono (image_subset_range _ _)
            (image_subset_range _ _)
        · refine hsub.trans (iUnion_subset fun j => ?_)
          by_cases hj : j = k
          · exact hj ▸ subset_union_left
          · exact fun x hx => Or.inr (mem_iUnion.2 ⟨⟨j, hj⟩, hx⟩)
      choose w _ hw using fun t => hin (mem_range_self t)
      have hwc : Continuous w := (hD k).isInducing.continuous_iff.2 (by
        rwa [show D k ∘ w = ι ∘ p ∘ L from funext hw])
      have hw0 (t) : v.symm (w t) ≠ 0 := fun h0 => by
        have h1 : ι (p (L t)) ∈ range ι := mem_range_self _
        rw [show ι (p (L t)) = D k (w t) from (hw t).symm, v.symm.map_eq_zero_iff.1 h0,
          hrange] at h1
        exact h1 ⟨k, rfl⟩
      -- its lift to the half cylinder
      obtain ⟨z₀, hz₀⟩ : v.symm (w 0) ∈ range Complex.exp := Complex.range_exp ▸ hw0 0
      obtain ⟨lam, ⟨-, hlam⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
        (⟨fun t => ⟨v.symm (w t), hw0 t⟩, (v.symm.continuous.comp hwc).subtype_mk _⟩ :
          C(ℝ, {z : ℂ // z ≠ 0})) 0 z₀ (Subtype.ext hz₀)
      have hlam' (t) : Complex.exp (lam t) = v.symm (w t) := congrArg Subtype.val (congrFun hlam t)
      obtain ⟨c, hc⟩ := hp.exists_smul_eq_of_comp_eq hL ((hJ k).comp lam.continuous) fun t => by
        refine hι.injective ((hw t).symm.trans ?_)
        rw [Function.comp_apply, hJp, hQ, hlam', v.apply_symm_apply]
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (show Complex.exp (lam (0 + 1)) =
        Complex.exp (lam 0) by
          rw [hlam', hlam', (hD k).injective ((hw (0 + 1)).trans (Eq.trans ?_ (hw 0).symm))]
          simp only [Function.comp_apply, hLa, hp.map_smul])
      refine ⟨k, n, c, IsCancelSMul.right_cancel _ _ (L 0) ?_⟩
      rw [← hLa, hc, hc 0, Function.comp_apply, hn, hJn, Function.comp_apply]
      simp only [mul_smul, inv_smul_smul]
    · rintro ⟨k, n, c, rfl⟩
      obtain ⟨K, hK, hKg⟩ := exists_isCompact_isPeripheralDeck hS hp
      -- a circle close to the puncture
      obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ z : ℂ, z.re = R → Q k z ∉ K := by
        have h0 : (ι '' K)ᶜ ∈ 𝓝 (D k (v 0)) :=
          (hK.image hι.continuous).isClosed.isOpen_compl.mem_nhds fun ⟨x, _, hx⟩ => by
            have h1 : ι x ∈ range ι := mem_range_self x
            rw [hx, map_zero, hrange] at h1
            exact h1 ⟨k, rfl⟩
        have h1 := (((hD k).continuous.comp hv).tendsto 0).comp Complex.tendsto_exp_comap_re_atBot
        obtain ⟨R, hR⟩ := (eventually_comap.1 (h1 h0)).exists
        exact ⟨R, fun z hz hzK => hR z hz ⟨_, hzK, hQ k z⟩⟩
      let Γ : Path (c • J k R) ((c * b k ^ n * c⁻¹) • c • J k R) :=
        { toFun := fun t => c • J k (R + (t : ℝ) * (n * (2 * Real.pi * Complex.I)))
          continuous_toFun := ((hJ k).comp (by fun_prop)).const_smul c
          source' := by simp
          target' := by simp [hJn, mul_smul] }
      refine hKg _ _ Γ fun t => ?_
      show p (c • J k _) ∉ K
      rw [hp.map_smul, hJp]
      exact hR _ (by simp)
  -- the free basis
  obtain ⟨e₀⟩ : Nonempty E := inferInstance
  obtain ⟨ψ, hψ⟩ := Surface.exists_mulEquiv_freeGroup_punctured hS.1 hι.isEmbedding hD
    (fun i j h => (hdis h).mono (image_subset_range _ _) (image_subset_range _ _)) hrange (p e₀)
  let e : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) ≃* G :=
    (ψ.symm.trans (hp.fundamentalGroupEquiv ⟨e₀, rfl⟩)).trans (MulEquiv.inv' G).symm
  have hbe (k) : ∃ (ε : ℤˣ) (h : G),
      b k = h * e (Surface.peripheralWord g m k) ^ (ε : ℤ) * h⁻¹ := by
    obtain ⟨ε, hε⟩ := hψ k
    have hplane (z : Circle) : v z = Surface.circlePlane z := by
      ext i
      fin_cases i <;> simp [v, Surface.circlePlane]
    have hcirc (t : ℝ) : ι (Q k (t * (2 * Real.pi * Complex.I))) =
        D k (Surface.circlePlane (Circle.exp (2 * Real.pi * t))) := by
      rw [hQ, ← hplane, Circle.coe_exp]
      congr 3
      push_cast
      ring
    have hmem (z : Circle) : D k (Surface.circlePlane z) ∈ range ι := by
      obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
      exact ⟨_, hcirc t⟩
    choose c hc using hmem
    have hcc : Continuous c := hι.isInducing.continuous_iff.2 (by
      rw [show ι ∘ c = D k ∘ Surface.circlePlane from funext hc]
      exact (hD k).continuous.comp Surface.continuous_circlePlane)
    obtain ⟨L, hL, hLg, hLc⟩ := exists_loopLine_of_representsLoop hp (hε ⟨c, hcc⟩ hc)
    obtain ⟨h, hh⟩ := hp.exists_conj_of_homotopic (.refl ⟨c, hcc⟩) hL hLg hLc
      (L' := fun t : ℝ => J k (t * (2 * Real.pi * Complex.I))) (γ' := b k)
      ((hJ k).comp (by fun_prop)) (fun t => by
        rw [← hJb]
        congr 1
        push_cast
        ring) fun t => hι.injective (by rw [hJp, hcirc]; exact (hc _).symm)
    have he : e (Surface.peripheralWord g m k ^ (ε : ℤ)) = (hp.fundamentalGroupToMulOpposite
        ⟨e₀, rfl⟩ (ψ.symm (Surface.peripheralWord g m k ^ (ε : ℤ)))).unop⁻¹ := rfl
    refine ⟨-ε, h, hh.trans ?_⟩
    rw [Units.val_neg, zpow_neg, ← map_zpow, he, inv_inv]
  refine ⟨e, fun a => (key a).trans (exists_congr fun k => ?_)⟩
  obtain ⟨ε, h, hb⟩ := hbe k
  have hε : (ε : ℤ) * ε = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  rw [hb]
  constructor
  · rintro ⟨n, c, rfl⟩
    exact ⟨ε * n, c * h, by rw [conj_zpow, zpow_mul]; group⟩
  · rintro ⟨n, c, rfl⟩
    refine ⟨ε * n, c * h⁻¹, ?_⟩
    rw [conj_zpow, ← zpow_mul, ← mul_assoc (ε : ℤ), hε, one_mul]
    group

end Hyperbolic
