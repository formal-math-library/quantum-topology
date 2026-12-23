/-
The map to the circle that cuts the side of a double along two sheets.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.DoubledSide
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.MappedCopy
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Rim
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.SheetCopy
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.SideMap

/-!
# Sheets on the double

In the double of a side each piece occurs with both signs.  If two sheets of a piece have opposite
classes on its edge, one map to the circle is the first sheet on the copies of sign `1` and the
conjugate of the second on those of sign `-1`.

## Main results

* `FurtherProofs.PropertyP.exists_contMDiff_angle`
* `FurtherProofs.PropertyP.TurnsOutside.exists_double_sheet`
-/

noncomputable section

open Set Filter Function Topology Complex Canon Canon.Sutured
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The angle of a smooth map to the circle is smooth where it lies between `-π` and `π`. -/
private theorem contMDiffOn_arg {F : N → ℂ} (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => arg (F x)) {x | F x ∈ slitPlane} := fun x hx =>
  ((Manifold.contDiffAt_arg hx).contMDiffAt.comp x (hF x)).contMDiffWithinAt

/-- **Smooth angles.** A smooth map with an angle on a closed set has a smooth angle next to it,
where its norm is one. -/
theorem exists_contMDiff_angle [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {K : Set N}
    (hK : IsClosed K) {φ : N → ℂ} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ)
    (h : ∃ θ : N → ℝ, ContinuousOn θ K ∧ ∀ x ∈ K, exp (θ x * I) = φ x) :
    ∃ θ : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ‖φ y‖ = 1 → exp (θ y * I) = φ y := by
  obtain ⟨θ, hθ, hθφ⟩ := h
  have hu : ∀ {t : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ t →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun z => φ z * exp (-t z * I) := fun ht => by
    have h1 : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1 * exp (-q.2 * I) :=
      contDiff_fst.mul ((ofRealCLM.contDiff.comp contDiff_snd).neg.mul contDiff_const).cexp
    exact h1.contMDiff.comp (hφ.prodMk_space ht)
  -- a smooth angle on the set
  obtain ⟨g, hg, hgθ, -⟩ := exists_contMDiff_eqOn (I := 𝓡 3) hK univ_mem (f := θ) fun x hx => by
      have hux : φ x * exp (-θ x * I) = 1 := by
        rw [← hθφ x hx, ← exp_add]
        simp
      obtain ⟨V, hV, hVθ⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
        ((hθ x hx).eventually (eventually_abs_sub_lt (θ x) Real.pi_pos))
      refine ⟨{z | φ z * exp (-θ x * I) ∈ slitPlane} ∩ V, inter_mem
        ((isOpen_slitPlane.preimage (hu contMDiff_const).continuous).mem_nhds
          (mem_preimage.2 (hux.symm ▸ one_mem_slitPlane))) hV,
        fun z => θ x + arg (φ z * exp (-θ x * I)),
        contMDiffOn_const.add ((contMDiffOn_arg (hu contMDiff_const)).mono inter_subset_left),
        fun z hz => ?_⟩
      have h1 : |θ z - θ x| < Real.pi := hVθ ⟨hz.2.2, hz.1⟩
      rw [abs_lt] at h1
      have h2 : φ z * exp (-θ x * I) = exp ((θ z - θ x : ℝ) * I) := by
        rw [← hθφ z hz.1, ← exp_add]
        congr 1
        push_cast
        ring
      have h3 : arg (exp ((θ z - θ x : ℝ) * I)) = θ z - θ x := by
        rw [← log_im, log_exp (by simpa using h1.1) (by simpa using h1.2.le)]
        simp
      show θ x + arg _ = θ z
      rw [h2, h3]
      ring
  -- what is left of the map is near one next to the set
  set u : N → ℂ := fun z => φ z * exp (-g z * I)
  have hO : IsOpen {z | u z ∈ slitPlane} := isOpen_slitPlane.preimage (hu hg).continuous
  have hKO : ∀ x ∈ K, u x ∈ slitPlane := fun x hx => by
    have h1 : u x = 1 := by
      simp only [u]
      rw [hgθ hx, ← hθφ x hx, ← exp_add]
      simp
    exact h1 ▸ one_mem_slitPlane
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓡 3) (n := ⊤)
    hO.isClosed_compl hK (disjoint_left.2 fun x hx hxK => hx (hKO x hxK))
  refine ⟨fun x => g x + χ x * arg (u x), hg.add fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : u x ∈ slitPlane
    · exact (χ.contMDiff x).mul ((contMDiffOn_arg (hu hg)).contMDiffAt (hO.mem_nhds hx))
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_nhdsSet_iff_forall.1 hχ0 x hx] with y hy
      simp [hy]
  · filter_upwards [eventually_nhdsSet_iff_forall.1 hχ1 x hx] with y hy h1
    have h2 : ‖u y‖ = 1 := by
      rw [norm_mul, h1, ← ofReal_neg, norm_exp_ofReal_mul_I, one_mul]
    have h3 := norm_mul_exp_arg_mul_I (u y)
    rw [h2, ofReal_one, one_mul] at h3
    rw [hy, one_mul, ofReal_add, add_mul, exp_add, h3, mul_left_comm, ← exp_add]
    simp

/-- A map to the circle has a logarithm on a connected set where its real part is not zero. -/
private theorem exists_log {F : N → ℂ} (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F) (h1 : ∀ x, ‖F x‖ = 1)
    {C : Set N} (hC : IsPreconnected C) (hre : ∀ x ∈ C, (F x).re ≠ 0) :
    ∃ l : N → ℝ, (∀ x ∈ C, ∃ U ∈ 𝓝 x, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ l U) ∧
      ∀ x ∈ C, F x * exp (l x * I) = 1 := by
  have key : ∀ {G : N → ℂ} (c : ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ G → (∀ x, F x * exp (c * I) = G x) →
      (∀ x ∈ C, 0 < (G x).re) → ∃ l : N → ℝ,
        (∀ x ∈ C, ∃ U ∈ 𝓝 x, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ l U) ∧
          ∀ x ∈ C, F x * exp (l x * I) = 1 := fun {G} c hG hFG hGC => by
    refine ⟨fun x => c - arg (G x), fun x hx => ⟨{z | G z ∈ slitPlane},
      (isOpen_slitPlane.preimage hG.continuous).mem_nhds (Or.inl (hGC x hx)),
      contMDiffOn_const.sub (contMDiffOn_arg hG)⟩, fun x _ => ?_⟩
    have h2 : ‖G x‖ = 1 := by
      rw [← hFG, norm_mul, h1, norm_exp_ofReal_mul_I, one_mul]
    have h3 := norm_mul_exp_arg_mul_I (G x)
    rw [h2, ofReal_one, one_mul] at h3
    rw [ofReal_sub, sub_mul, exp_sub, mul_div_assoc', hFG, h3,
      div_self fun h4 => by simp [h4] at h2]
  have hFr := continuous_re.comp hF.continuous
  rcases isPreconnected_iff_subset_of_disjoint.1 hC {x | 0 < (F x).re} {x | (F x).re < 0}
    (isOpen_lt continuous_const hFr) (isOpen_lt hFr continuous_const)
    (fun x hx => (hre x hx).gt_or_lt) (eq_empty_of_forall_notMem fun x hx =>
      lt_asymm (show 0 < (F x).re from hx.2.1) hx.2.2) with h2 | h2
  · exact key 0 hF (by simp) h2
  · exact key Real.pi hF.neg (by simp) fun x hx => by simpa using h2 hx

/-- **The twist of a double.**  In the double of a side each piece occurs with both signs.  If `Φ`
is the sheet `φ` on the copies of the piece `P`, and on its edge `φ` and `ψ` have opposite classes,
then a map that is one outside the side turns `Φ` into `φ` on the copies of sign `1` and the
conjugate of `ψ` on those of sign `-1`, up to angles. -/
private theorem TurnsOutside.exists_twist [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    {h : N → ℝ} {E Φ : N → ℂ} (T : TurnsOutside h E) {r : ℝ} (H : IsFold 3 E r)
    (hr : Real.pi ≤ √2 * r) {P : PlacedPiece} {φ ψ : P.space → ℂ} (hφ : P.piece.IsSheet φ)
    (hψ : P.piece.IsSheet ψ) {K : Set P.space} (hK : IsClosed K) (hEK : P.piece.edge ⊆ K)
    (hnull : ∃ θ : P.space → ℝ, ContinuousOn θ K ∧ ∀ x ∈ K, exp (θ x * I) = φ x * ψ x)
    {S : Set PlacedPiece}
    (hc : HasMapsOf (insert ⟨P, φ⟩ ((fun P' => ⟨P', fun _ => 1⟩) '' S)) h E Φ) :
    ∃ c : H.Double → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ c ∧ (∀ y, ‖c y‖ = 1) ∧
      (∀ y, h (H.proj y) ≤ 0 → c y = 1) ∧ (P.piece.side ⊆ K → ∀ y, c y = 1) ∧
      ∀ y, 0 ≤ h (H.proj y) → ∃ p ∈ ({⟨P, φ⟩, ⟨P, ψ⟩} ∪ (fun P' => ⟨P', fun _ => -1⟩) '' S :
        Set (Σ P : PlacedPiece, P.space → ℂ)), ∃ (W : TopologicalSpace.Opens p.1.space)
        (i : W → H.Double) (a : ℝ) (g : p.1.space → ℝ),
        IsMappedCopy p.1.piece W i a (h ∘ H.proj) (fun y => -H.angle y ^ 2) ∧ y ∈ range i ∧
        ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ ∀ x : W, (x : p.1.space) ∈ p.1.piece.side →
          (Φ (H.proj (i x)) * c (i x) * exp (g x * I)).re = (p.2 x).re ∧
          (Φ (H.proj (i x)) * c (i x) * exp (g x * I)).im = a * (p.2 x).im := by
  have T' := T.double H hr
  have hhD : Continuous fun y => h (H.proj y) := T'.isCompactSide.contMDiff.continuous
  -- the angle of the product next to the edge
  have hφψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => φ x * ψ x :=
    (contDiff_fst.mul contDiff_snd).contMDiff.comp (hφ.contMDiff.prodMk_space hψ.contMDiff)
  obtain ⟨θ, hθ, hθK⟩ := exists_contMDiff_angle hK hφψ hnull
  have h1 : ∀ x ∈ P.piece.side, ‖φ x * ψ x‖ = 1 := fun x hx => by
    rw [norm_mul, hφ.norm_eq_one x hx, hψ.norm_eq_one x hx, one_mul]
  set f : P.space → ℂ := fun x => conj (φ x * ψ x) * exp (θ x * I)
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f := by
    have h2 : ContDiff ℝ ∞ fun q : ℂ × ℝ => conj q.1 * exp (q.2 * I) :=
      (conjCLE.contDiff.comp contDiff_fst).mul
        ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp
    exact h2.contMDiff.comp (hφψ.prodMk_space hθ)
  have hfK : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, y ∈ P.piece.side → f y = 1 := fun x hx => by
    filter_upwards [hθK x hx] with y hy hyP
    simp only [f]
    rw [hy (h1 y hyP), mul_comm, mul_conj, normSq_eq_norm_sq, h1 y hyP]
    simp
  -- the twist on the side
  obtain ⟨v, hv, -, hvQ⟩ := exists_contMDiff_of_components (I := 𝓡 3) (F := ℂ)
    T'.isCompactSide.isCompact.isClosed univ_mem (Q := fun C v =>
      ∃ p ∈ ({⟨P, φ⟩, ⟨P, ψ⟩} ∪ (fun P' => ⟨P', fun _ => -1⟩) '' S :
        Set (Σ P : PlacedPiece, P.space → ℂ)), ∃ (W : TopologicalSpace.Opens p.1.space)
        (i : W → H.Double) (a : ℝ) (g : p.1.space → ℝ),
        IsMappedCopy p.1.piece W i a (h ∘ H.proj) (fun y => -H.angle y ^ 2) ∧
        C = {y | 0 ≤ h (H.proj y)} ∩ range i ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧
        ∀ x : W, (x : p.1.space) ∈ p.1.piece.side →
          ‖v (i x)‖ = 1 ∧ (P.piece.side ⊆ K → v (i x) = 1) ∧
          ((x : p.1.space) ∈ p.1.piece.edge →
            ∀ᶠ z : W in 𝓝 x, (z : p.1.space) ∈ p.1.piece.side → v (i z) = 1) ∧
          (Φ (H.proj (i x)) * v (i x) * exp (g x * I)).re = (p.2 x).re ∧
          (Φ (H.proj (i x)) * v (i x) * exp (g x * I)).im = a * (p.2 x).im)
    (fun y hy => by
      obtain ⟨p, -, W, j, a, Hj, hyj, -⟩ := hc (H.proj y) hy
      obtain ⟨W', hW, i, i', hi, hi', Hi, Hi', hcov⟩ := Hj.double T H hr
      rcases hcov y (Hj.image_eq.symm ▸ ⟨hy, hyj⟩) with h2 | h2
      · exact mem_of_superset (inter_mem_nhdsWithin _ (Hi.isOpen_range.mem_nhds h2))
          (Hi.connectedComponentIn_eq hy h2).symm.subset
      · exact mem_of_superset (inter_mem_nhdsWithin _ (Hi'.isOpen_range.mem_nhds h2))
          (Hi'.connectedComponentIn_eq hy h2).symm.subset)
    (by
      rintro _ v v' hvv ⟨p, hp, W, i, a, g, Hi, rfl, hg, hvi⟩
      have h2 : ∀ x : W, (x : p.1.space) ∈ p.1.piece.side → v (i x) = v' (i x) := fun x hx =>
        hvv ⟨(Hi.nonneg_iff x).2 hx, mem_range_self x⟩
      refine ⟨p, hp, W, i, a, g, Hi, rfl, hg, fun x hx => ?_⟩
      obtain ⟨h3, h4, h5, h6⟩ := hvi x hx
      rw [← h2 x hx]
      exact ⟨h3, h4, fun hxe => (h5 hxe).mono fun z hz hzP => (h2 z hzP).symm.trans (hz hzP), h6⟩)
    fun y hy => by
      obtain ⟨p, hp, W, j, a, Hj, hyj, hΦ⟩ := hc (H.proj y) hy
      obtain ⟨W', hW, i, i', hi, hi', Hi, Hi', hcov⟩ := Hj.double T H hr
      obtain ⟨k, b, hk, Hk, hyk⟩ : ∃ (k : W' → H.Double) (b : ℝ),
          (∀ x, H.proj (k x) = j ⟨x, hW x.2⟩) ∧
            IsMappedCopy p.1.piece W' k b (h ∘ H.proj) (fun y => -H.angle y ^ 2) ∧ y ∈ range k := by
        rcases hcov y (Hj.image_eq.symm ▸ ⟨hy, hyj⟩) with h1 | h1
        exacts [⟨i, a, hi, Hi, h1⟩, ⟨i', -a, hi', Hi', h1⟩]
      have hC := Hk.connectedComponentIn_eq hy hyk
      rcases hp with rfl | ⟨P', hP', rfl⟩
      · rcases sq_eq_one_iff.1 Hk.sq_eq_one with rfl | rfl
        · refine ⟨fun _ => 1, fun _ _ => ⟨univ, univ_mem, contMDiffOn_const⟩, ⟨P, φ⟩,
            Or.inl (Or.inl rfl), W', k, 1, 0, Hk, hC, contMDiff_const,
            fun x hx => ⟨norm_one, fun _ => rfl, fun _ => by simp, ?_⟩⟩
          rw [hk, hΦ _ hx]
          simp
        · obtain ⟨v, hv, hvf⟩ := Hk.exists_comp_eq hf
          refine ⟨v, fun _ _ => ⟨univ, univ_mem, hv.contMDiffOn⟩, ⟨P, ψ⟩, .inl (.inr rfl), W', k,
            -1, fun x => -θ x, Hk, hC, hθ.neg, fun x hx => ⟨?_, fun hPK => ?_, fun hxe => ?_, ?_⟩⟩
          · rw [hvf x hx, norm_mul, norm_conj, h1 _ hx, norm_exp_ofReal_mul_I, one_mul]
          · rw [hvf x hx]
            exact (hfK _ (hPK hx)).self_of_nhds hx
          · filter_upwards [continuous_subtype_val.continuousAt.eventually (hfK _ (hEK hxe))]
              with z hz hzP
            rw [hvf z hzP, hz hzP]
          · have h2 : φ x * f x * exp ((-θ x : ℝ) * I) = conj (ψ x) := by
              have h3 : φ x * conj (φ x) = 1 := by
                rw [mul_conj, normSq_eq_norm_sq, hφ.norm_eq_one _ hx]
                simp
              have h4 : exp (θ x * I) * exp ((-θ x : ℝ) * I) = 1 := by
                rw [← exp_add]
                simp
              simp only [f, map_mul]
              linear_combination conj (ψ x) * exp (θ x * I) * exp ((-θ x : ℝ) * I) * h3 +
                conj (ψ x) * h4
            rw [hk, hΦ _ hx, hvf x hx]
            simp only
            rw [h2]
            simp
      · refine ⟨fun _ => 1, fun _ _ => ⟨univ, univ_mem, contMDiffOn_const⟩, ⟨P', fun _ => -1⟩,
          Or.inr ⟨P', hP', rfl⟩, W', k, b, fun _ => Real.pi, Hk, hC, contMDiff_const,
          fun x hx => ⟨norm_one, fun _ => rfl, fun _ => by simp, ?_⟩⟩
        rw [hk, hΦ _ hx]
        simp
  have hvy : ∀ y, 0 ≤ h (H.proj y) → ‖v y‖ = 1 ∧ (P.piece.side ⊆ K → v y = 1) ∧
      (h (H.proj y) = 0 → ∀ᶠ z in 𝓝 y, 0 ≤ h (H.proj z) → v z = 1) := fun y hy => by
    obtain ⟨p, hp, W, i, a, g, Hi, hC, -, hvi⟩ := hvQ y hy
    obtain ⟨-, x, rfl⟩ := hC.subset (mem_connectedComponentIn hy)
    obtain ⟨h2, h3, h4, -⟩ := hvi x ((Hi.nonneg_iff x).1 hy)
    refine ⟨h2, h3, fun h0 => ?_⟩
    rw [← (IsOpenEmbedding.of_continuous_injective_isOpenMap
      Hi.isLocalDiffeomorph.contMDiff.continuous Hi.injective
      Hi.isLocalDiffeomorph.isOpenMap).map_nhds_eq, eventually_map]
    filter_upwards [h4 (Hi.mem_edge T'.isCompactSide h0)] with z hz hz0
    exact hz ((Hi.nonneg_iff z).1 hz0)
  -- and outside
  classical
  set c : H.Double → ℂ := fun y => if 0 ≤ h (H.proj y) then v y else 1
  have hcv : ∀ y, 0 ≤ h (H.proj y) → c y = v y := fun y hy => if_pos hy
  refine ⟨c, fun y => ?_, fun y => ?_, fun y hy => ?_, fun hPK y => ?_, fun y hy => ?_⟩
  · rcases lt_trichotomy (h (H.proj y)) 0 with h0 | h0 | h0
    · refine (contMDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hhD.continuousAt.eventually_lt_const h0] with z hz using if_neg hz.not_ge
    · refine (contMDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(hvy y h0.ge).2.2 h0] with z hz
      by_cases hz0 : 0 ≤ h (H.proj z)
      exacts [(hcv z hz0).trans (hz hz0), if_neg hz0]
    · refine (hv y).congr_of_eventuallyEq ?_
      filter_upwards [hhD.continuousAt.eventually_const_lt h0] with z hz using hcv z hz.le
  · by_cases h0 : 0 ≤ h (H.proj y)
    · rw [hcv y h0, (hvy y h0).1]
    · rw [show c y = 1 from if_neg h0, norm_one]
  · rcases hy.lt_or_eq with h0 | h0
    · exact if_neg h0.not_ge
    · rw [hcv y h0.ge]
      exact ((hvy y h0.ge).2.2 h0).self_of_nhds h0.ge
  · by_cases h0 : 0 ≤ h (H.proj y)
    exacts [(hcv y h0).trans ((hvy y h0).2.1 hPK), if_neg h0]
  · obtain ⟨p, hp, W, i, a, g, Hi, hC, hg, hvi⟩ := hvQ y hy
    refine ⟨p, hp, W, i, a, g, Hi, (hC.subset (mem_connectedComponentIn hy)).2, hg, fun x hx => ?_⟩
    rw [hcv _ ((Hi.nonneg_iff x).2 hx)]
    exact (hvi x hx).2.2.2

/-- **The sheet on the double.**  The twist is one outside the side, and everywhere if the classes
of the two sheets are opposite on the whole piece. -/
theorem TurnsOutside.exists_double_sheet [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    {h : N → ℝ} {E Φ : N → ℂ} (T : TurnsOutside h E) {r : ℝ} (H : IsFold 3 E r)
    (hr : Real.pi ≤ √2 * r) {P : PlacedPiece} {φ ψ : P.space → ℂ} (hφ : P.piece.IsSheet φ)
    (hψ : P.piece.IsSheet ψ) {K : Set P.space} (hK : IsClosed K) (hEK : P.piece.edge ⊆ K)
    (hnull : ∃ θ : P.space → ℝ, ContinuousOn θ K ∧ ∀ x ∈ K, exp (θ x * I) = φ x * ψ x)
    {S : Set PlacedPiece} (hc : HasMapsOf (insert ⟨P, φ⟩ ((fun P' => ⟨P', fun _ => 1⟩) '' S)) h E Φ)
    {O : Set H.Double} (hO : O ∈ 𝓝ˢ {y | 0 ≤ h (H.proj y)}) :
    ∃ (c : H.Double → ℂ) (η : H.Double → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ c ∧ (∀ y, ‖c y‖ = 1) ∧
      (∀ y, h (H.proj y) ≤ 0 → c y = 1) ∧ (P.piece.side ⊆ K → ∀ y, c y = 1) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ η ∧ (∀ y, y ∉ O → η y = 0) ∧
      HasSheetCopies ({⟨P, φ⟩, ⟨P, ψ⟩} ∪ (fun P' => ⟨P', fun _ => -1⟩) '' S) (h ∘ H.proj)
        (fun y => -H.angle y ^ 2) fun y => Φ (H.proj y) * c y * H.angle y * exp (η y * I) := by
  obtain ⟨c, hc1, hc2, hc3, hc4, hcD⟩ := T.exists_twist H hr hφ hψ hK hEK hnull hc
  let A : Set (Σ P : PlacedPiece, P.space → ℂ) :=
    {⟨P, φ⟩, ⟨P, ψ⟩} ∪ (fun P' => ⟨P', fun _ => -1⟩) '' S
  let C₀ : Set H.Double := {y | 0 ≤ h (H.proj y)}
  let G : (H.Double → ℝ) → H.Double → ℂ :=
    fun η y => Φ (H.proj y) * c y * H.angle y * exp (η y * I)
  let Q : Set H.Double → (H.Double → ℝ) → Prop := fun C η => ∃ p ∈ A,
    ∃ (W : TopologicalSpace.Opens p.1.space) (i : W → H.Double) (a : ℝ),
      IsSheetCopy p.1.piece p.2 W i a (h ∘ H.proj) (fun y => -H.angle y ^ 2) (G η) ∧
        C = C₀ ∩ range i
  have T' := T.double H hr
  obtain ⟨η, hη, hηO, hηQ⟩ := exists_contMDiff_of_components (I := 𝓡 3) (F := ℝ)
    T'.isCompactSide.isCompact.isClosed hO (Q := Q)
    (fun y hy => by
      obtain ⟨p, -, W, i, a, -, Hi, hi, -⟩ := hcD y hy
      exact mem_of_superset (inter_mem_nhdsWithin _ (Hi.isOpen_range.mem_nhds hi))
        (Hi.connectedComponentIn_eq hy hi).symm.subset)
    (by
      rintro _ f g hfg ⟨p, hp, W, i, a, Hi, rfl⟩
      have h1 : ∀ x : W, (x : p.1.space) ∈ p.1.piece.side → G f (i x) = G g (i x) := fun x hx => by
        simp only [G]
        rw [hfg ⟨(Hi.nonneg_iff x).2 hx, mem_range_self x⟩]
      exact ⟨p, hp, W, i, a, ⟨Hi.toIsMappedCopy, fun x hx => h1 x hx ▸ Hi.re_eq x hx,
        fun x hx => h1 x hx ▸ Hi.im_eq x hx⟩, rfl⟩)
    fun y hy => by
      obtain ⟨p, hp, W, i, a, g, Hi, hi, hg, hgi⟩ := hcD y hy
      obtain ⟨g', hg', hgg⟩ := Hi.exists_comp_eq hg
      obtain ⟨l, hl, hl1⟩ := exists_log H.contMDiff_angle H.norm_angle
        (isPreconnected_connectedComponentIn (F := C₀) (x := y)) fun z hz h0 => by
          have h1 := T'.re_neg z (connectedComponentIn_subset C₀ y hz)
          simp only [sq, neg_re, mul_re, h0] at h1
          nlinarith [sq_nonneg (H.angle z).im]
      have hC := Hi.connectedComponentIn_eq hy hi
      refine ⟨fun z => g' z + l z, fun z hz => ?_, p, hp, W, i, a, ?_, hC⟩
      · obtain ⟨U, hU, hlU⟩ := hl z hz
        exact ⟨U, hU, hg'.contMDiffOn.add hlU⟩
      · have h1 : ∀ x : W, (x : p.1.space) ∈ p.1.piece.side →
            G (fun z => g' z + l z) (i x) = Φ (H.proj (i x)) * c (i x) * exp (g x * I) :=
          fun x hx => by
            have h2 := hl1 (i x) (hC.symm ▸ ⟨(Hi.nonneg_iff x).2 hx, mem_range_self x⟩)
            simp only [G]
            rw [hgg x hx, ofReal_add, add_mul, exp_add]
            linear_combination Φ (H.proj (i x)) * c (i x) * exp (g x * I) * h2
        exact ⟨Hi, fun x hx => h1 x hx ▸ (hgi x hx).1, fun x hx => h1 x hx ▸ (hgi x hx).2⟩
  refine ⟨c, η, hc1, hc2, hc3, hc4, hη, hηO, fun y hy => ?_⟩
  obtain ⟨p, hp, W, i, a, Hi, hC⟩ := hηQ y hy
  exact ⟨p, hp, W, i, a, Hi, (hC.subset (mem_connectedComponentIn hy)).2⟩

end FurtherProofs.PropertyP

end
