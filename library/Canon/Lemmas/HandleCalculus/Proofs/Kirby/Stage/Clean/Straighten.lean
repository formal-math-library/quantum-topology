/-
Tubes with coordinates of one handedness at their crossings with the left walls.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.Crossings
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.Translate

/-!
# The crossings of tubes with the left walls

Tubes on the left in general position to the rows cross the left walls finitely often.  After
conjugating the normal coordinate of some of them, the coordinates at all the crossings have
derivatives of negative determinant: along a core off the axis this determinant never vanishes.

## Main results

* `HandleCalculus.Calculus.IsColumnLevel.exists_crossings`.
-/

noncomputable section

open Set Metric Function Module Real
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold SphereThree)
open Kirby (secondCoord firstCoord)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k d : ℕ} {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4} {A : E4 ≃ₗᵢ[ℝ] E4}
  {ψ : SphereThree → Y.carrier} {σ : Fin (k + k) → ℝ × ℂ → Y.carrier} {α β m : ℝ → ℝ}
  {T T' : Fin d → ℝ × ℂ → Y.carrier} {cj : Fin d → ℂ → ℂ}

/-- The normal coordinate conjugated or not, as a linear map of determinant `±1`. -/
theorem exists_conjMap {f : ℂ → ℂ} (hf : f = id ∨ f = starRingEnd ℂ) :
    ∃ C : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ), (∀ p, C p = (p.1, f p.2)) ∧
      (f = id → (C : ℝ × ℂ →L[ℝ] ℝ × ℂ).det = 1) ∧
        (f ≠ id → (C : ℝ × ℂ →L[ℝ] ℝ × ℂ).det = -1) := by
  rcases hf with rfl | rfl
  · exact ⟨ContinuousLinearEquiv.refl ℝ _, fun p => rfl, fun _ => by simp [ContinuousLinearMap.det],
      fun e => absurd rfl e⟩
  · have hne : (starRingEnd ℂ : ℂ → ℂ) ≠ id := fun e => by
      have := congrArg Complex.im (congrFun e Complex.I)
      norm_num at this
    refine ⟨(ContinuousLinearEquiv.refl ℝ ℝ).prodCongr Complex.conjCLE, fun p => rfl,
      fun e => absurd e hne, fun _ => ?_⟩
    show LinearMap.det ((LinearMap.id (R := ℝ) (M := ℝ)).prodMap Complex.conjAe.toLinearMap) = -1
    rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul]
    exact Complex.det_conjAe

/-- Conjugating the normal coordinate keeps tubes. -/
theorem isTubes_conj (hT : Cerf.IsTubes T) (hc : ∀ i, cj i = id ∨ cj i = starRingEnd ℂ) :
    Cerf.IsTubes fun i p => T i (p.1, cj i p.2) := by
  choose C hC _ using fun i => exists_conjMap (hc i)
  rw [show (fun i (p : ℝ × ℂ) => T i (p.1, cj i p.2)) = fun i => T i ∘ C i from
    funext fun i => funext fun p => by rw [comp_apply, hC]]
  exact Cerf.isTubes_comp (S := univ) (Ψ := fun i => C i) hT.contMDiff hT.periodic
    (fun i s w _ => hT.mfderiv_bijective i (s, w))
    (fun i l s t w _ w' _ => hT.injective i l s t w w') (fun i => (C i).contDiff)
    (fun i t w => by simp only [hC, Prod.mk_add_mk, add_zero]) (fun i => (C i).injective)
    (fun i p => by rw [(C i).fderiv]; exact (C i).bijective) fun _ _ => mem_univ _

namespace IsColumnLevel

variable (h : IsColumnLevel k (pairCentre k) Y j A ψ σ α β m)

include h

/-- Conjugating the normal coordinate keeps isotopies on the left. -/
theorem isLeftIsotopic_conj (hT : IsLeftIsotopic k (pairCentre k) j T T')
    (hc : ∀ i, cj i = id ∨ cj i = starRingEnd ℂ) :
    IsLeftIsotopic k (pairCentre k) j (fun i p => T i (p.1, cj i p.2))
      fun i p => T' i (p.1, cj i p.2) := by
  obtain ⟨H, hs, ht, hl, rfl, rfl⟩ := h.exists_leftFamily hT
  have hcs : ∀ i, ContDiff ℝ ∞ (cj i) := fun i => by
    rcases hc i with e | e <;> rw [e]
    · exact contDiff_id
    · exact Complex.conjCLE.contDiff
  exact h.isLeftIsotopic_of_family (H := fun u i p => H u i (p.1, cj i p.2))
    (fun i => (hs i).comp (contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
      ((hcs i).comp_contMDiff (contMDiff_snd.comp contMDiff_snd)))))
    (fun u => isTubes_conj (ht u) hc) fun u i p => hl u i _

/-- Along a core off the axis the derivatives of the coordinates have determinants of one sign. -/
theorem exists_orientation {G : ℝ × ℂ → Y.carrier}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ G)
    (hbij : ∀ s, Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) G (s, 0)))
    (hne : ∀ s, firstCoord (j (G (s, 0))) ≠ 0) :
    ∃ f : ℂ → ℂ, (f = id ∨ f = starRingEnd ℂ) ∧ ∀ (s : ℝ) (Γ : ℝ × ℂ → ℝ × ℂ),
      ContDiffAt ℝ ∞ Γ (s, 0) →
      (∀ᶠ q in 𝓝 (s, 0), (Γ q).2 ∈ levelDomain k ∧ levelPoint k A ψ β (Γ q) = G q) →
      ∀ C : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ), (∀ p, C p = (p.1, f p.2)) →
        ((fderiv ℝ Γ (s, 0)).comp (C : ℝ × ℂ →L[ℝ] ℝ × ℂ)).det < 0 := by
  obtain ⟨P, hP⟩ := exists_firstCLM
  obtain ⟨Q, hQ⟩ := exists_secondCLM
  set F : ℝ × ℂ → E4 := fun q => j (G q)
  have hF : ContDiff ℝ ∞ F := by
    have h1 := h.isLevelCopy.1.comp hG
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
    exact h1.contDiff
  set z : ℝ → ℂ := fun s => firstCoord (F (s, 0))
  have hz : Continuous z := Kirby.Straightening.contDiff_firstCoord.continuous.comp
    (hF.continuous.comp (continuous_id.prodMk continuous_const))
  set D : ℝ → ℝ × ℂ →L[ℝ] E4 := fun s => fderiv ℝ F (s, 0)
  have hD : Continuous D :=
    (hF.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)
  set L : ℝ → ℝ × ℂ →L[ℝ] ℝ × ℂ := fun s =>
    ((‖z s‖ ^ 2)⁻¹ • Complex.imCLM.comp (starRingEnd ℂ (z s) • P.comp (D s))).prod (Q.comp (D s))
  have hL : Continuous L := by
    have h1 : Continuous fun s => Complex.imCLM.comp (starRingEnd ℂ (z s) • P.comp (D s)) :=
      continuous_const.clm_comp ((Complex.continuous_conj.comp hz).smul
        (continuous_const.clm_comp hD))
    have h2 : Continuous fun s => (‖z s‖ ^ 2)⁻¹ :=
      (hz.norm.pow 2).inv₀ fun s => pow_ne_zero 2 (norm_ne_zero_iff.2 (hne s))
    exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
      ((h2.smul h1).prodMk (continuous_const.clm_comp hD))
  have key : ∀ (s : ℝ) (Γ : ℝ × ℂ → ℝ × ℂ), ContDiffAt ℝ ∞ Γ (s, 0) →
      (∀ᶠ q in 𝓝 (s, 0), (Γ q).2 ∈ levelDomain k ∧ levelPoint k A ψ β (Γ q) = G q) →
      fderiv ℝ Γ (s, 0) = L s ∧ (fderiv ℝ Γ (s, 0)).det ≠ 0 := by
    intro s Γ hΓ hev
    constructor
    · refine ContinuousLinearMap.ext fun v => ?_
      obtain ⟨e1, e2⟩ := h.fderiv_levelCoord hΓ hev (hF.differentiable (by simp) _) v
      have hz0 : ‖z s‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hne s))
      refine Prod.ext ?_ (e2.symm.trans (hQ _).symm)
      show _ = (‖z s‖ ^ 2)⁻¹ * (starRingEnd ℂ (z s) * P (D s v)).im
      rw [hP, e1, inv_mul_cancel_left₀ hz0]
    · obtain ⟨hq, -⟩ := hev.self_of_nhds
      have hlp := h.contMDiffOn_levelPoint.contMDiffAt
        ((isOpen_univ.prod (isOpen_levelDomain k)).mem_nhds (x := Γ (s, 0)) ⟨mem_univ _, hq⟩)
      have hΓm : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) Γ (s, 0) := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact (hΓ.differentiableAt (by simp)).mdifferentiableAt
      have hb := hbij s
      have he : levelPoint k A ψ β ∘ Γ =ᶠ[𝓝 (s, 0)] G := hev.mono fun q hq => hq.2
      rw [← he.mfderiv_eq, mfderiv_comp _ (hlp.mdifferentiableAt (by simp)) hΓm] at hb
      have hb' : Bijective (fderiv ℝ Γ (s, 0)) := by
        rw [← Cerf.mfderiv_prod_eq_fderiv]
        exact (Bijective.of_comp_iff' (h.bijective_mfderiv_levelPoint hq) _).1 hb
      exact (LinearEquiv.ofBijective (fderiv ℝ Γ (s, 0)).toLinearMap hb').isUnit_det'.ne_zero
  have hdet : ∀ s, (L s).det ≠ 0 := fun s => by
    obtain ⟨hw, φ, e⟩ := h.exists_levelPoint_eq (hne s)
    obtain ⟨Γ, -, hsm, hev⟩ := h.exists_levelCoord hG (q := (s, 0)) hw e
    obtain ⟨e', hd⟩ := key s Γ hsm.self_of_nhds hev
    rwa [← e']
  have hcont : Continuous fun s => (L s).det := ContinuousLinearMap.continuous_det.comp hL
  classical
  refine ⟨if (L 0).det < 0 then id else starRingEnd ℂ, by split_ifs <;> simp, ?_⟩
  intro s Γ hΓ hev C hC
  obtain ⟨C', hC', hCdet⟩ := exists_conjMap (f := if (L 0).det < 0 then id else starRingEnd ℂ)
    (by split_ifs <;> simp)
  obtain rfl : C = C' := ContinuousLinearEquiv.ext (funext fun p => (hC p).trans (hC' p).symm)
  rw [(key s Γ hΓ hev).1]
  rw [show ((L s).comp (C : ℝ × ℂ →L[ℝ] ℝ × ℂ)).det =
    (L s).det * (C : ℝ × ℂ →L[ℝ] ℝ × ℂ).det from LinearMap.det_comp _ _]
  by_cases h0 : (L 0).det < 0
  · rw [hCdet.1 (if_pos h0), mul_one]
    by_contra hs
    obtain ⟨t, ht⟩ := intermediate_value_univ 0 s hcont ⟨h0.le, not_lt.1 hs⟩
    exact hdet t ht
  · have hne' : (starRingEnd ℂ : ℂ → ℂ) ≠ id := fun e => by
      have := congrArg Complex.im (congrFun e Complex.I)
      norm_num at this
    rw [hCdet.2 (by rw [if_neg h0]; exact hne'), mul_neg_one, neg_lt_zero]
    by_contra hs
    obtain ⟨t, ht⟩ := intermediate_value_univ s 0 hcont ⟨not_lt.1 hs, not_lt.1 h0⟩
    exact hdet t ht

/-- **The crossings.**  Tubes on the left are isotopic, after conjugating some normal coordinates,
to tubes whose cores cross the left walls transversally at finitely many points, with coordinates
of negative determinant there. -/
theorem exists_crossings (hT : Cerf.IsTubes T) (hleft : ∀ i p, T i p ∈ leftRegion j (1 / 32)) :
    ∃ (cj : Fin d → ℂ → ℂ) (n : ℕ) (D : CrossingData k d n) (η : ℝ)
      (T₁ : Fin d → ℝ × ℂ → Y.carrier), (∀ i, cj i = id ∨ cj i = starRingEnd ℂ) ∧
      IsLeftIsotopic k (pairCentre k) j (fun i p => T i (p.1, cj i p.2)) T₁ ∧
      Cerf.IsTubes T₁ ∧ (∀ i p, T₁ i p ∈ leftRegion j (1 / 32)) ∧
      HasCrossings k A ψ β j η D T₁ ∧ ∀ c, (fderiv ℝ (D.point c) 0).det < 0 := by
  obtain ⟨T₀, hiso, hT₀, hleft₀, hne, hrows⟩ := h.exists_translate hT hleft
  choose cj hcj hsign using fun i => h.exists_orientation (hT₀.contMDiff i)
    (fun s => hT₀.mfderiv_bijective i (s, 0)) (hne i)
  choose C hC _ using fun i => exists_conjMap (hcj i)
  set T₁ : Fin d → ℝ × ℂ → Y.carrier := fun i p => T₀ i (p.1, cj i p.2)
  have hT₁ : Cerf.IsTubes T₁ := isTubes_conj hT₀ hcj
  have hcore : ∀ i s, T₁ i (s, 0) = T₀ i (s, 0) := fun i s => by
    rcases hcj i with e | e <;> simp [T₁, e]
  have hleft₁ : ∀ i p, T₁ i p ∈ leftRegion j (1 / 32) := fun i p => hleft₀ i _
  -- finitely many crossings
  set wall : Set Y.carrier := ⋃ l, leftWall k j l
  set S : Set (Fin d × ℝ) := {p | p.2 ∈ Ico 0 (2 * π) ∧ T₁ p.1 (p.2, 0) ∈ wall}
  have hwall : IsClosed wall := by
    have hsec : Continuous fun y => secondCoord (j y) :=
      Kirby.Straightening.contDiff_secondCoord.continuous.comp h.isLevelCopy.1.continuous
    exact isClosed_iUnion_of_finite fun l =>
      (isClosed_eq (Complex.continuous_im.comp hsec) continuous_const).inter
        (isClosed_le (Complex.continuous_re.comp hsec) continuous_const)
  have hS : S.Finite := by
    have hfin : ∀ i, (Icc (0 : ℝ) (2 * π) ∩ {s | T₁ i (s, 0) ∈ wall}).Finite := fun i => by
      set f : ℝ → ℝ := fun t => (secondCoord (j (T₀ i (t, 0)))).im
      set K := Icc (0 : ℝ) (2 * π) ∩ {s | T₁ i (s, 0) ∈ wall}
      have hK : IsCompact K := isCompact_Icc.inter_right (hwall.preimage
        ((hT₁.contMDiff i).continuous.comp (continuous_id.prodMk continuous_const)))
      have hiso' : ∀ s, ∀ᶠ t in 𝓝 s, t ∈ K → t = s := fun s => by
        have hall : ∀ᶠ t in 𝓝 s, ∀ l, f t = rowHeight k l → t = s := by
          refine Filter.eventually_all.2 fun l => ?_
          by_cases hs : f s = rowHeight k l
          · have hd : deriv f s ≠ 0 := (hrows i s l hs).2
            have := (differentiableAt_of_deriv_ne_zero hd).hasDerivAt.eventually_ne hd
              (c := rowHeight k l)
            rw [eventually_nhdsWithin_iff] at this
            exact this.mono fun t ht e => by_contra fun hts => ht hts e
          · have hc : Continuous f := Complex.continuous_im.comp
              (Kirby.Straightening.contDiff_secondCoord.continuous.comp
                (h.isLevelCopy.1.continuous.comp
                  ((hT₀.contMDiff i).continuous.comp (continuous_id.prodMk continuous_const))))
            exact (hc.continuousAt.eventually_ne hs).mono fun t ht e => absurd e ht
        refine hall.mono fun t ht htK => ?_
        obtain ⟨l, hl⟩ := mem_iUnion.1 htK.2
        refine ht l ?_
        show (secondCoord (j (T₀ i (t, 0)))).im = _
        rw [← hcore]
        exact hl.1
      obtain ⟨u, hu⟩ := hK.elim_nhds_subcover (fun s => {t | t ∈ K → t = s}) fun s _ => hiso' s
      refine (u.finite_toSet).subset fun t ht => ?_
      obtain ⟨s, hs, hts⟩ := mem_iUnion₂.1 (hu.2 ht)
      rw [hts ht]
      exact hs
    refine (Set.finite_iUnion fun i => (hfin i).image (Prod.mk i)).subset fun p hp =>
      mem_iUnion.2 ⟨p.1, p.2, ⟨Ico_subset_Icc_self hp.1, hp.2⟩, rfl⟩
  have hSf : Fintype S := hS.fintype
  set e := (Fintype.equivFin S).symm
  choose row hrow using fun c => mem_iUnion.1 (e c).2.2
  set comp : Fin (Fintype.card S) → Fin d := fun c => (e c).1.1
  set mid : Fin (Fintype.card S) → ℝ := fun c => (e c).1.2
  have hmid : ∀ c, mid c ∈ Ico 0 (2 * π) := fun c => (e c).2.1
  have hhit : ∀ c, T₁ (comp c) (mid c, 0) ∈ leftWall k j (row c) := hrow
  have hcover : ∀ i s l, T₁ i (s, 0) ∈ leftWall k j l →
      ∃ c, ∃ z : ℤ, comp c = i ∧ row c = l ∧ s = mid c + z * (2 * π) := by
    intro i s l hl
    set z : ℤ := toIcoDiv two_pi_pos 0 s
    have hs' : s - z * (2 * π) ∈ Ico 0 (2 * π) := by
      have := sub_toIcoDiv_zsmul_mem_Ico two_pi_pos 0 s
      rw [zero_add, zsmul_eq_mul] at this
      exact this
    have hl' : T₁ i (s - z * (2 * π), 0) ∈ leftWall k j l := by
      rw [show s - z * (2 * π) = s + ((-z : ℤ) : ℝ) * (2 * π) by push_cast; ring,
        Cerf.apply_add_int (hT₁.periodic i)]
      exact hl
    set c := e.symm ⟨(i, s - z * (2 * π)), hs', mem_iUnion.2 ⟨l, hl'⟩⟩
    have hc : e c = ⟨(i, s - z * (2 * π)), hs', mem_iUnion.2 ⟨l, hl'⟩⟩ := e.apply_symm_apply _
    refine ⟨c, z, by simp [comp, hc], ?_, by simp [mid, hc]⟩
    have h1 := (hhit c).1
    rw [show comp c = i by simp [comp, hc], show mid c = s - z * (2 * π) by simp [mid, hc],
      hl'.1] at h1
    by_contra hne'
    have := rowGap_le_abs_sub hne'
    rw [h1, sub_self, abs_zero] at this
    linarith [(rowGap_mem k).1]
  have hinj : ∀ c c', comp c = comp c' → mid c = mid c' → c = c' := fun c c' h1 h2 =>
    e.injective (Subtype.ext (Prod.ext h1 h2))
  -- coordinates at the crossings
  have hco : ∀ c, ∃ Γ : ℝ × ℂ → ℝ × ℂ, (∀ᶠ q in 𝓝 (0 : ℝ × ℂ), ContDiffAt ℝ ∞ Γ q ∧
      (Γ q).2 ∈ levelDomain k ∧ T₁ (comp c) (mid c + q.1, q.2) = levelPoint k A ψ β (Γ q)) ∧
      (Γ 0).2 = secondCoord (j (T₁ (comp c) (mid c, 0))) ∧
      (fderiv ℝ Γ 0).det < 0 ∧ (fderiv ℝ Γ 0 (1, 0)).2.im ≠ 0 := by
    intro c
    set i := comp c
    set s := mid c
    obtain ⟨hw, φ, eφ⟩ := h.exists_levelPoint_eq (hne i s)
    obtain ⟨Γ₀, hΓ₀, hsm, hev⟩ := h.exists_levelCoord (hT₀.contMDiff i) (q := (s, 0)) hw eφ
    set M : ℝ × ℂ → ℝ × ℂ := fun q => (s, 0) + C i q
    have hM0 : M 0 = (s, 0) := by simp [M]
    have hMd : HasFDerivAt M (C i : ℝ × ℂ →L[ℝ] ℝ × ℂ) 0 := (C i).hasFDerivAt.const_add _
    have hMc : ContDiff ℝ ∞ M := contDiff_const.add (C i).contDiff
    have hMt : Filter.Tendsto M (𝓝 0) (𝓝 (s, 0)) := hM0 ▸ hMc.continuous.continuousAt
    have hMeq : ∀ q, T₀ i (M q) = T₁ i (s + q.1, q.2) := fun q => by
      simp only [M, hC, T₁, Prod.mk_add_mk, zero_add]
    have hd : HasFDerivAt (Γ₀ ∘ M) ((fderiv ℝ Γ₀ (s, 0)).comp (C i : ℝ × ℂ →L[ℝ] ℝ × ℂ)) 0 := by
      exact HasFDerivAt.comp 0 (by
        rw [hM0]
        exact (hsm.self_of_nhds.differentiableAt (by simp)).hasFDerivAt) hMd
    refine ⟨Γ₀ ∘ M, ?_, ?_, ?_, ?_⟩
    · filter_upwards [hMt.eventually hsm, hMt.eventually hev] with q h1 h2
      exact ⟨h1.comp q hMc.contDiffAt, h2.1, by rw [← hMeq]; exact h2.2.symm⟩
    · rw [comp_apply, hM0, hΓ₀, hcore]
    · rw [hd.fderiv]
      exact hsign i s Γ₀ hsm.self_of_nhds hev (C i) (hC i)
    · obtain ⟨-, e2⟩ := h.fderiv_levelCoord hsm.self_of_nhds hev
        ((h.contDiff_comp_tube hT₀ i).differentiable (by simp) _) (1, 0)
      have hd0 : deriv (fun t => (secondCoord (j (T₀ i (t, 0)))).im) s ≠ 0 :=
        (hrows i s (row c) (by rw [← hcore]; exact (hhit c).1)).2
      have hder : HasDerivAt (fun t => (secondCoord (j (T₀ i (t, 0)))).im)
          (secondCoord (fderiv ℝ (fun q => j (T₀ i q)) (s, 0) (1, 0))).im s := by
        obtain ⟨Q, hQ⟩ := exists_secondCLM
        have := (Complex.imCLM.comp Q).hasFDerivAt.comp_hasDerivAt s
          ((((h.contDiff_comp_tube hT₀ i).differentiable (by simp) _).hasFDerivAt
            ).comp_hasDerivAt (f := fun t : ℝ => ((t, 0) : ℝ × ℂ)) s
              ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℂ))))
        simpa [comp_def, hQ] using this
      rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        show C i ((1 : ℝ), (0 : ℂ)) = (1, 0) by rcases hcj i with e | e <;> simp [hC, e], ← e2,
        ← hder.deriv]
      exact hd0
  choose Γ hΓev hΓ0 hΓdet hΓslope using hco
  -- the width
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 hΓev)
  have hsep : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c c', ∀ z ∈ ({-1, 0, 1} : Finset ℤ), comp c = comp c' →
      |mid c - mid c' - z * (2 * π)| < 2 * η → c = c' ∧ z = 0 := by
    refine Filter.eventually_all.2 fun c => Filter.eventually_all.2 fun c' =>
      (Finset.eventually_all _).2 fun z hz => ?_
    rcases eq_or_ne (mid c - mid c' - z * (2 * π)) 0 with h0 | h0
    · refine Filter.Eventually.of_forall fun η hc _ => ?_
      have hz0 : z = 0 := by
        have h1 := hmid c
        have h2 := hmid c'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · push_cast at h0; linarith [h1.1, h2.2]
        · rfl
        · push_cast at h0; linarith [h1.2, h2.1]
      subst hz0
      exact ⟨hinj c c' hc (by simpa [sub_eq_zero] using h0), rfl⟩
    · filter_upwards [Ioo_mem_nhdsGT (show 0 < |mid c - mid c' - z * (2 * π)| / 2 by positivity)]
        with η hη _ hlt
      linarith [hη.2]
  obtain ⟨η, hsepη, hη⟩ := (hsep.and (Ioo_mem_nhdsGT (show 0 < min R 1 / 2 by positivity))).exists
  have hηR : η < R := by linarith [hη.2, min_le_left R 1, hη.1]
  have hη1 : η < 1 := by linarith [hη.2, min_le_right R 1, hη.1]
  have hbox : ∀ q ∈ windowBox η, dist q 0 < R := fun q hq => by
    rw [dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs]
    exact ⟨hq.1.trans hηR, hq.2.trans hηR⟩
  refine ⟨cj, _, ⟨comp, mid, row, Γ⟩, η, T₁, hcj, h.isLeftIsotopic_conj hiso hcj, hT₁, hleft₁, ?_,
    hΓdet⟩
  refine ⟨hη.1, fun c c' z hc hz => ?_, hT₁.isCores, fun i s => hleft₁ i _,
    fun i s => hcore i s ▸ hne i s, fun i s l hl => Or.inl ?_, hcover,
    fun c q hq => ((hball (hbox q hq) c).1).contDiffWithinAt,
    fun c q hq => (hball (hbox q hq) c).2, fun c => ?_, hΓslope⟩
  · refine hsepη c c' z ?_ hc hz
    have h1 := hmid c
    have h2 := hmid c'
    obtain ⟨hlo, hhi⟩ := abs_lt.1 hz
    have hzle : (z : ℝ) < 2 := by nlinarith [pi_gt_three, h1.1, h1.2, h2.1, h2.2]
    have hzge : -2 < (z : ℝ) := by nlinarith [pi_gt_three, h1.1, h1.2, h2.1, h2.2]
    have a1 : z < 2 := by exact_mod_cast hzle
    have a2 : -2 < z := by exact_mod_cast hzge
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · rw [hcore] at hl ⊢
    exact (hrows i s l hl).1
  · show (Γ c 0).2.im = _ ∧ (Γ c 0).2.re ≤ _
    rw [hΓ0]
    exact hhit c

end IsColumnLevel

end HandleCalculus.Calculus

end
