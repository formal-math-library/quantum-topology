/-
Discs near a building with a middle disc are determined by the length of the necks.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.BranchMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.BranchPieces
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Family
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NearbyBranch
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NormalBranch

/-!
# Uniqueness near a branch

Discs that converge to a branch, and on which the equations of its discs are zero, are pairs along
the joined maps on which the added equations are zero.  There is one such pair for each length of
the necks, so discs near a branch with necks of one length agree up to the symmetries.

## Main results

* `KnotContact.Gluing.BranchMap.exists_eqOn`: the disc with given necks.
* `KnotContact.Gluing.IsBranch.eventually_isMoved`: the uniqueness.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting IsEndDisc cylinderMaps)

attribute [local instance] decidableEqMiddleParameter

/-- The equations of a disc are zero on the vectors that give a normalised map in the charts along
it. -/
theorem MarkedDisc.IsSpread.exists_sum_form_eq_zero {𝒯 : Set Target} {L : Set Phase} {R : ℝ}
    {ν : Type*} {V : Cylinders ν} {N : Phase → Phase} {k n : ℕ} {D : MarkedDisc k n}
    (hD : D.IsSpread) (hV : IsSetting 𝒯 L R V) (hN : IsRetraction L N) (hT : D.target ∈ 𝒯)
    {c : ν} {e : Fin k → ν} (hw : IsEndDisc D.target L R V D.point c e D.map) :
    ∃ r > 0, ∀ ρ ≤ r, ∀ (ε : ℝ) (u : ℂ → Phase) (v : ℂ → Vec), D.IsNormal N ρ ε u →
      (∀ j, ∀ z ∈ (D.form j).support,
        ‖v z‖ ≤ r ∧ nearby N D.target.acs (D.map z) (v z) = u z) →
          ∀ j, ((D.form j).sum fun z ℓ => ℓ (v z)) = 0 := by
  obtain ⟨C, hC⟩ := hw.exists_isBoundedMap hV hT
  obtain ⟨r, hr, K, -, hchart⟩ := hN.exists_chart hV.isFamily hV.isLagrangianCone C
  refine ⟨r, hr, fun ρ hρ ε u v ⟨_, w, hw, hw0⟩ hv j => ?_⟩
  refine Eq.trans (Finsupp.sum_congr fun z hz => ?_) (hw0 j)
  have hz' : z ∈ upperHalf \ D.marks :=
    ⟨(hD.form_mem j z hz).1.le, fun h1 => (isMarking.2 z h1).not_gt (hD.form_mem j z hz).1⟩
  obtain ⟨h1, h2⟩ := hv j z hz
  obtain ⟨h3, h4⟩ := hw j z hz
  have h5 := ((hchart _ hT _ (hC.fibre_ne_zero z hz') (hC.norm_le z hz')).2.1 _ _ h1
    (h3.trans hρ)).1
  rw [h2, h4] at h5
  rw [sub_eq_zero.1 (norm_le_zero_iff.1 (h5.trans_eq (by simp [Compactness.relDist])))]

variable {ι ν : Type} [Fintype ι] [DecidableEq ι] {k₀ k₁ n₀ n₁ : ℕ} {k' n' : ι → ℕ} {𝒯 : Set Target}
  {L : Set Phase} {R δ δ₀ : ℝ} {V : Cylinders ν} {N : Phase → Phase} {D₀ : MarkedDisc k₀ n₀}
  {D₁ : MarkedDisc k₁ n₁} {E : ∀ i, MarkedDisc (k' i) (n' i)} {p₀ : Fin k₀} {p : ι → Fin k₁} {c : ν}
  {e₀ : Fin k₀ → ν} {e₁ : Fin k₁ → ν} {e' : ∀ i, Fin (k' i) → ν} {σ : ℝ} {T : Target}

/-- **There is one disc near a branch** for each length of its necks, if it is normalised at the
discs of the branch. -/
theorem BranchMap.exists_eqOn (M : BranchMap 𝒯 L N V δ δ₀ D₀ D₁ E p₀ p e₀ e₁ σ T)
    (h : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p c e₀ e₁ e' σ T) (hV : IsSetting 𝒯 L R V)
    (hN : IsRetraction L N) (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hr : HasRate 𝒯 L R V δ₀) :
    ∃ g : ℝ → ℂ → Phase, ∀ᶠ ρ in 𝓝[>] 0, ∀ {s : ℕ → ℝ} {y : ℕ → BranchIndex p₀ p k' → ℝ}
      {u : ℕ → ℂ → Phase} {x t : ℕ → ℝ} {x' t' : ℕ → ι → ℝ} {q₀ : ℕ → Fin k₀ → ℝ}
      {q₁ : ℕ → Fin k₁ → ℝ} {q' : ∀ i, ℕ → Fin (k' i) → ℝ} {ε : ℕ → ℝ}, Tendsto s atTop atTop →
      (∀ m, IsEndDisc T L R V (y m) c (branchEnds p₀ p e₀ e₁ e') (u m)) →
      TendstoLevels D₀ D₁ E p₀ p σ s y u x t x' t' q₀ q₁ q' →
      (∀ m, D₀.IsNormal N ρ (ε m) (u m) ∧
        D₁.IsNormal N ρ (ε m) (fun z => scaleFibre (Real.exp (σ * s m)) (u m (x m + t m * z))) ∧
        ∀ i, (E i).IsNormal N ρ (ε m) fun z => u m (x' m i + t' m i * z)) →
      ∀ᶠ m in atTop, EqOn (u m) (g (s m)) {z | 0 < z.im} := by
  obtain ⟨hD₀, hD₁, hE⟩ := h.isRegular
  obtain ⟨nf, C, M₁, hF⟩ := M.exists_isFramed
  obtain ⟨ρ₁, hρ₁, s₁, hs₁, _, hfam⟩ := exists_family (U := BranchParameter k₀ k₁ k')
    (Q := Fin n₀ ⊕ Σ _ : Unit, Fin n₁ ⊕ Σ i, Fin (n' i)) hV.isFamily hV.isLagrangianCone hN nf
      (by positivity : 0 < (2 * (1 + ‖-Complex.I‖))⁻¹ ^ δ) C M₁
  obtain ⟨r, hr0, hvalue⟩ := M.exists_nearby_eq h hV hN
  obtain ⟨r₀, hr₀, hf₀⟩ := hD₀.1.exists_sum_form_eq_zero hV hN h.mem.2.1 h.isEndDisc
  obtain ⟨r₁, hr₁, hf₁⟩ := hD₁.1.exists_sum_form_eq_zero hV hN h.mem.2.2.1 h.isEndDisc_middle
  choose r' hr' hf' using fun i =>
    (hE i).1.exists_sum_form_eq_zero hV hN (h.mem.2.2.2 i) (h.isEndDisc_last i)
  -- the disc
  have hdisc : ∀ᶠ s in atTop, ∃ g : ℂ → Phase, ∀ v Θ (u : ℂ → Phase),
      IsNearby N T.acs (M.piece s).marks (endWeight (M.piece s).marks δ δ) (M.map s)
        (M.piece s).motion (min ρ₁ (1 / 4)) v Θ →
      (∀ j, (((M.piece s).form j).sum fun z ℓ => ℓ (v z)) = 0) →
      (∀ z ∈ upperHalf \ (M.piece s).marks,
        nearby N T.acs (M.map s z) (v z) = u ((M.piece s).motion.map Θ z)) →
      EqOn u g {z | 0 < z.im} := by
    filter_upwards [hF, M.defect_le s₁ hs₁] with s hF hdef
    have hI : -Complex.I ∈ (M.piece s).marks := Piece.mem_marks_glue.2
      (.inl ⟨Finset.mem_insert_self _ _, fun i h2 => by simpa using congrArg Complex.im h2⟩)
    obtain ⟨w, q₀, hw, -⟩ := hfam T h.mem.1 (M.piece s).marks (M.piece s).punctures
      (endWeight (M.piece s).marks δ δ) (M.map s) (M.piece s).motion (M.piece s).form
      hF.isAdmissible hF.isInvertible hF.isBoundedMap (fun z hz => le_endWeight hI hδ.le hz.2)
      hF.isMotion (fun a ha => Piece.mem_punctures.2 ha) hF.norm_part_le hF.eLpNorm_part_le hdef
    obtain ⟨-, -, huniq, -⟩ := hw 0 (by simpa using hs₁.le)
    set ψ := Function.invFunOn ((M.piece s).motion.map (q₀ 0)) upperHalf with hψ
    refine ⟨fun z => nearby N T.acs (M.map s (ψ z)) (w 0 (ψ z)),
      fun v Θ u hv hv0 hvu z (hz : 0 < z.im) => ?_⟩
    obtain ⟨h2, rfl⟩ := huniq v Θ (hv.mono (min_le_left _ _)) hv0
    have hsmall : (M.piece s).motion.IsSmall (q₀ 0) := fun z =>
      (hv.norm_part_le z).trans (min_le_right _ _)
    have hz' := (hF.isMotion.bijOn _ hsmall).surjOn (show z ∈ upperHalf from hz.le)
    have h3 : (M.piece s).motion.map (q₀ 0) (ψ z) = z := Function.invFunOn_eq hz'
    have h4 : ψ z ∈ upperHalf \ (M.piece s).marks := by
      refine ⟨Function.invFunOn_mem hz', fun h4 => hz.ne' ?_⟩
      have h5 : (ψ z).im = 0 :=
        le_antisymm (hF.isAdmissible.isMarking.2 _ h4) (Function.invFunOn_mem hz')
      have h6 : (((ψ z).re : ℝ) : ℂ) = ψ z := Complex.ext rfl h5.symm
      rw [← h3, ← h6]
      exact hF.isMotion.im_eq_zero _ hsmall _
    exact (congrArg u h3.symm).trans ((hvu _ h4).symm.trans (by rw [h2 h4]))
  obtain ⟨g, hg⟩ := hdisc.choice
  obtain ⟨η, hη, hηr, hη₀, hη₁, hη'⟩ : ∃ η > 0, η ≤ r ∧ η ≤ r₀ ∧ η ≤ r₁ ∧ ∀ i, η ≤ r' i := by
    have h1 {a : ℝ} (ha : 0 < a) : ∀ᶠ η : ℝ in 𝓝[>] 0, η ≤ a := by
      filter_upwards [Ioc_mem_nhdsGT ha] with η hη using hη.2
    have h2 : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
    exact (h2.and ((h1 hr0).and ((h1 hr₀).and ((h1 hr₁).and
      (eventually_all.2 fun i => h1 (hr' i)))))).exists
  refine ⟨g, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hη] with ρ hρ s y u x t x' t' q₀ q₁ q' ε hs hu hl hn
  filter_upwards [h.eventually_isNearby hV hN hδ hδ₀ hr M hs hu hl
    (lt_min (lt_min hρ₁ (by norm_num : (0 : ℝ) < 1 / 4)) hη), hs.eventually hvalue,
    hs.eventually hg] with m ⟨v, θ₀, θ₁, θ', hv, hvu, hmot⟩ hval hg
  obtain ⟨h₀, h₁, h'⟩ := hval η hηr v θ₀ θ₁ θ' (u m) _ _ _ _
    (fun z hz => ⟨(hv.norm_le z hz).trans (min_le_right _ _), (hvu z hz).symm⟩) hmot
  refine hg v _ (u m) (hv.mono (min_le_left _ _))
    ((sum_form_branchPiece_iff (M.scale_pos _).1 (M.scale_pos _).2).2 ⟨?_, ?_, fun i => ?_⟩) hvu
  · exact hf₀ ρ (hρ.2.trans hη₀) (ε m) _ _ (hn m).1 fun j z hz =>
      (h₀ j z hz).imp_left (·.trans hη₀)
  · exact hf₁ ρ (hρ.2.trans hη₁) (ε m) _ _ (hn m).2.1 fun j z hz =>
      (h₁ j z hz).imp_left (·.trans hη₁)
  · exact hf' i ρ (hρ.2.trans (hη' i)) (ε m) _ _ ((hn m).2.2 i) fun j z hz =>
      (h' i j z hz).imp_left (·.trans (hη' i))

omit [Fintype ι] [DecidableEq ι] in
/-- **Discs near a branch with necks of one length** are moved by symmetries. -/
theorem IsBranch.eventually_isMoved [Finite ι]
    (h : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p c e₀ e₁ e' σ T) (hG : IsGluingSetting 𝒯 L R V N δ)
    {S : Subgroup ℝˣ}
    (hS : S = ⊥ ∨ S = Units.posSubgroup ℝ ∧ ∀ s : ℝ, 0 < s → (T.scale s).IsSame T) {K : ℕ}
    {e : Fin K → ν} (j : Fin K ≃ BranchIndex p₀ p k')
    (he : ∀ x, e x = branchEnds p₀ p e₀ e₁ e' (j x)) (hj : ∀ x y, x < y →
      branchLevel p₀ p k' (j x) < branchLevel p₀ p k' (j y) ∨
        branchLevel p₀ p k' (j x) = branchLevel p₀ p k' (j y) ∧
          branchPoint D₀ D₁ E p₀ p (j x) < branchPoint D₀ D₁ E p₀ p (j y)) :
    ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ ε in 𝓝[>] 0, ∀ v ∈ cylinderMaps T L R V c e,
      ∀ v' ∈ cylinderMaps T L R V c e, ∀ s, HasBranch N ρ D₀ D₁ E p₀ p S σ ε v s →
        HasBranch N ρ D₀ D₁ E p₀ p S σ ε v' s → HalfMap.IsMoved S v v' := by
  classical
  have := Fintype.ofFinite ι
  have hV := hG.toIsSetting
  obtain ⟨hD₀, hD₁, hE⟩ := h.isRegular
  obtain ⟨δ', hδ', ⟨M⟩⟩ := h.exists_branchMap hG
  obtain ⟨g, hg⟩ := M.exists_eqOn h hV hG.isRetraction hδ'.1 hδ'.2 hG.hasRate
  filter_upwards [hg] with ρ hg
  have key : ∀ᶠ ε in 𝓝[>] 0, ∀ v ∈ cylinderMaps T L R V c e, ∀ s a₁ b₁ a' b',
      HasBranchAt N ρ D₀ D₁ E p₀ p S σ ε v s 0 0 0 a₁ b₁ a' b' → ∀ z, v z = g s z := by
    by_contra hcon
    obtain ⟨ε, hε, hcon⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
    push Not at hcon
    choose v hv s a₁ b₁ a' b' hn z hz using hcon
    choose y w hy hw hvw using hv
    obtain ⟨hs, h₀, h₁, h', ha, hb, hab⟩ := tendsto_of_hasBranchAt hε hn
    simp only [sub_zero, neg_zero, Real.exp_zero, one_mul, zero_add] at ha hb h₁
    have hw' m : IsEndDisc T L R V (fun x => y m (j.symm x)) c (branchEnds p₀ p e₀ e₁ e')
        (w m) := by
      have h1 := (hw m).comp_equiv j.symm
      simpa only [he, j.apply_symm_apply] using h1
    have hmov m (a b χ : ℝ) : EqOn ((v m).moved a b χ) (fun z => scaleFibre (Real.exp χ)
      (w m (b + Real.exp a * z))) {z | 0 < z.im} := fun z hz => moved_eq (hvw m) a b χ hz
    have hmov' m (a b : ℝ) : EqOn ((v m).moved a b 0) (fun z => w m (b + Real.exp a * z))
      {z | 0 < z.im} := fun z hz => by simpa [scaleFibre] using hmov m a b 0 hz
    have hmov₀ m : EqOn ((v m).moved 0 0 0) (w m) {z | 0 < z.im} := fun z hz => by
      simpa using hmov' m 0 0 hz
    have hord : StrictMono fun x => toLex (branchLevel p₀ p k' (j x),
        branchPoint D₀ D₁ E p₀ p (j x)) := fun x x' hx => Prod.Lex.toLex_lt_toLex.2 (hj x x' hx)
    obtain ⟨q₀, q₁, q', hl⟩ := h.exists_tendstoLevels hV hw' (fun m x x' hx => hy m
      (hord.lt_iff_lt.1 (Prod.Lex.toLex_lt_toLex.2 (by simpa using hx)))) hs (h₀.congr hmov₀)
      (h₁.congr fun m => hmov m _ _ _) (fun i => (h' i).congr fun m => hmov' m _ _) ha hb hab
    have hε0 m := (abs_nonneg _).trans_lt (hn m).near_middle.2
    obtain ⟨m, hm⟩ := (hg hs hw' hl fun m => ⟨(hn m).isNormal.congr hD₀.1 (hε0 m) (hmov₀ m),
      (hn m).isNormal_middle.congr hD₁.1 (hε0 m) (by simpa only [zero_add] using hmov m _ _ _),
      fun i => ((hn m).isNormal_last i).congr (hE i).1 (hε0 m) (hmov' m _ _)⟩).exists
    exact hz m ((hvw m _).trans (hm (z m).im_pos))
  filter_upwards [key] with ε hε v hv v' hv' s hs hs'
  exact HasBranch.isMoved hV h.mem.1 ⟨hD₀.1, hD₁.1, fun i => (hE i).1⟩ hS
    (fun u hu v hv _ _ _ _ _ _ _ _ h1 h2 => by
      ext z : 1
      exact (hε u hu _ _ _ _ _ h1 z).trans (hε v hv _ _ _ _ _ h2 z).symm) hv hv' hs hs'

end KnotContact.Gluing

end
