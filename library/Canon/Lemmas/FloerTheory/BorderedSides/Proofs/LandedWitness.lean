/-
A parametrisation landed on the disc has a landed companion.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.LandedDisc

/-!
# Landed companions

A parametrisation of the start which is regular on the disc of radius nine tenths, and whose
disc and cores are where landed ones are, agrees on the disc of radius three quarters with a
landed parametrisation.  The cores are smoothed in their strips outside this disc and away from
the feet.

## Main results

* `FloerTheory.BorderedSides.exists_homeomorph_regular_cores`,
  `FloerTheory.BorderedSides.exists_landed_companion`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter Metric Topology BorderedFloer Canon

noncomputable section

namespace FloerTheory.BorderedSides

variable {k : ℕ} {Z : PointedMatchedCircle k}

section Surface

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X]

omit [T2Space X] [IsManifold (𝓡 2) ∞ X] in
/-- Regularity in the disc gives it in a strip where the disc reaches. -/
theorem isLocalDiffeomorphAt_strip {g : Z.Surface → X} {ρ : ℝ} (hρ : ρ ≤ 1)
    (hg : ∀ z : ℂ, ‖z‖ < ρ → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z => g (Z.planePoint z)) z)
    (p : Fin (4 * k)) {w : ℂ} (hw : w ∈ PointedMatchedCircle.sideBox k)
    (hr : Real.exp (-|w.re|) < ρ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun w => g (Z.sideMap p w)) w := by
  have left : ∀ q : Fin (4 * k), ∀ z : ℂ, z.re < 0 → Real.exp z.re < ρ →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun w => g (Z.sideMap q w)) z := fun q z h0 h1 => by
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((PointedMatchedCircle.isLocalDiffeomorphAt_sectorPoint q z).comp (K := 𝓡 2) (P := X)
        (hg _ (by rwa [PointedMatchedCircle.norm_sectorPoint]))) ?_
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds h0] with u hu
    show g _ = g _
    rw [PointedMatchedCircle.sideMap, if_pos (le_of_lt hu)]
  rcases lt_trichotomy w.re 0 with h | h | h
  · exact left p w h (by rwa [abs_of_neg h, neg_neg] at hr)
  · rw [h, abs_zero, neg_zero, Real.exp_zero] at hr
    linarith
  · have hn : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun v : ℂ => -v) w :=
      (ContinuousLinearEquiv.neg ℝ (M := ℂ)).toDiffeomorph.isLocalDiffeomorph w
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (hn.comp (K := 𝓡 2) (P := X) (left (Z.partner p) (-w) (by simpa)
        (by rwa [Complex.neg_re, ← abs_of_pos h]))) ?_
    filter_upwards [(PointedMatchedCircle.isOpen_sideBox k).mem_nhds hw] with u hu
    show g (Z.sideMap (Z.partner p) (-u)) = g _
    rw [Z.sideMap_partner p (by simpa [PointedMatchedCircle.sideBox] using hu), neg_neg]

/-- The cores of a parametrisation regular on the disc of radius nine tenths are made regular
by a homeomorphism which moves neither given points nor the disc of radius three quarters. -/
theorem exists_homeomorph_regular_cores (ψ : Z.Surface ≃ₜ X) {P : Set X} (hP : P.Finite)
    (hd : ∀ z : ℂ, ‖z‖ < 9 / 10 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z => ψ (Z.planePoint z)) z)
    (hcP : ∀ p, ∀ s : ℝ, |s| ≤ Real.log 2 → ψ (Z.sideMap p s) ∉ P) :
    ∃ G : X ≃ₜ X, (∀ x ∈ P, G x = x) ∧
      (∀ z : ℂ, ‖z‖ ≤ 3 / 4 → G (ψ (Z.planePoint z)) = ψ (Z.planePoint z) ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z => G (ψ (Z.planePoint z))) z) ∧
      ∀ p, ∀ s : ℝ, |s| ≤ Real.log 2 →
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun w => G (ψ (Z.sideMap p w))) s := by
  classical
  set D : Set X := (fun z => ψ (Z.planePoint z)) '' closedBall (0 : ℂ) (3 / 4)
  suffices h : ∀ S : Finset (Fin (2 * k)), ∃ (G : X ≃ₜ X) (C : Set X), IsClosed C ∧
      (∀ x ∈ C, ∃ q, Z.matching q ∈ S ∧ x ∈ ψ '' range (Z.sideEmb q)) ∧ Disjoint C P ∧
      Disjoint C D ∧ (∀ x ∉ C, G x = x) ∧ ∀ p, Z.matching p ∈ S → ∀ s : ℝ, |s| ≤ Real.log 2 →
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun w => G (ψ (Z.sideMap p w))) s by
    obtain ⟨G, C, hC, -, hCP, hCD, hG, hreg⟩ := h Finset.univ
    refine ⟨G, fun x hx => hG x (disjoint_right.1 hCP hx), fun z hz => ?_,
      fun p => hreg p (Finset.mem_univ _)⟩
    have hm : ψ (Z.planePoint z) ∉ C :=
      disjoint_right.1 hCD ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩
    have hl := hd z (hz.trans_lt (by norm_num))
    refine ⟨hG _ hm, Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hl ?_⟩
    filter_upwards [hl.contMDiffAt.continuousAt.preimage_mem_nhds
      (hC.isOpen_compl.mem_nhds hm)] with u hu
    exact (hG _ hu).symm
  intro S
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨Homeomorph.refl X, ∅, isClosed_empty, fun x hx => hx.elim, empty_disjoint _,
      empty_disjoint _, fun x _ => rfl, fun p hp => absurd hp (Finset.notMem_empty _)⟩
  | insert i S hiS ih =>
    obtain ⟨G, C, hC, hCS, hCP, hCD, hG, hreg⟩ := ih
    by_cases hi : ∃ p, Z.matching p = i
    swap
    · exact ⟨G, C, hC, fun x hx => (hCS x hx).imp fun q hq => ⟨Finset.mem_insert_of_mem hq.1, hq.2⟩,
        hCP, hCD, hG, fun p hp =>
          hreg p ((Finset.mem_insert.1 hp).resolve_left fun e => hi ⟨p, e⟩)⟩
    obtain ⟨p, hp⟩ := hi
    have hbox : IsOpen (PointedMatchedCircle.sideBox k) := PointedMatchedCircle.isOpen_sideBox k
    set g : ℂ → X := fun w => ψ (Z.sideMap p w)
    have hge : IsOpenEmbedding ((PointedMatchedCircle.sideBox k).domRestrict g) :=
      ψ.isOpenEmbedding.comp (Z.isOpenEmbedding_sideEmb p)
    have hgc : ContinuousOn g (PointedMatchedCircle.sideBox k) :=
      continuousOn_iff_continuous_domRestrict.2 hge.continuous
    set L : ℝ := -Real.log (3 / 4)
    set U : Set ℂ := (PointedMatchedCircle.sideBox k ∩ g ⁻¹' Pᶜ) ∩ {w | |w.re| < L}
    have hU : IsOpen U := (hgc.isOpen_inter_preimage hbox hP.isClosed.isOpen_compl).inter
      (isOpen_lt Complex.continuous_re.abs continuous_const)
    have hUb : U ⊆ PointedMatchedCircle.sideBox k := fun w hw => hw.1.1
    have hUe : IsOpenEmbedding (U.domRestrict g) := by
      have hinc : IsOpenEmbedding (inclusion hUb) := ⟨.inclusion hUb, by
        rw [range_inclusion]; exact hU.preimage continuous_subtype_val⟩
      exact hge.comp hinc
    have hL : (0 : ℝ) < L := neg_pos.2 (Real.log_neg (by norm_num) (by norm_num))
    set L' : ℝ := -Real.log (17 / 20)
    have hL' : L' < L := neg_lt_neg (Real.log_lt_log (by norm_num) (by norm_num))
    have hexp : ∀ {r : ℝ}, L' ≤ r → Real.exp (-r) < 9 / 10 := fun {r} h =>
      ((Real.exp_le_exp.2 (neg_le.1 h)).trans_eq (Real.exp_log (by norm_num))).trans_lt
        (by norm_num)
    have hCU : (fun s : ℝ => (s : ℂ)) '' {s | |s| ≤ L' ∧ |s| ≤ Real.log 2} ⊆ U := by
      rintro _ ⟨s, ⟨hs, hs2⟩, rfl⟩
      exact ⟨⟨PointedMatchedCircle.ofReal_mem_sideBox p hs2, hcP p s hs2⟩,
        by simpa using hs.trans_lt hL'⟩
    obtain ⟨H, Q, -, -, hQ, hQU, hHQ, hHd⟩ := exists_isotopy_localDiffeomorphAt hU hUe
      (K := {w | L' ≤ |w.re|}) (isClosed_le continuous_const Complex.continuous_re.abs)
      (fun w hw => isLocalDiffeomorphAt_strip (g := ψ) (by norm_num) hd p (hUb hw.1) (hexp hw.2))
      ((Metric.isCompact_of_isClosed_isBounded
        ((isClosed_le continuous_abs continuous_const).inter
          (isClosed_le continuous_abs continuous_const))
        ((Metric.isBounded_closedBall (x := (0 : ℝ)) (r := Real.log 2)).subset fun s hs => by
          simpa using hs.2)).image Complex.continuous_ofReal) hCU
    have hgQ : IsClosed (g '' Q) :=
      (hQ.image_of_continuousOn (hgc.mono (hQU.trans hUb))).isClosed
    have hgi : InjOn g (PointedMatchedCircle.sideBox k) := fun a ha b hb hab =>
      congrArg Subtype.val (hge.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)
    have hstrip : ∀ q, Z.matching q ∈ S → ∀ v ∈ PointedMatchedCircle.sideBox k,
        ψ (Z.sideMap q v) ∉ g '' Q := by
      rintro q hq v hv ⟨w, hw, hwv⟩
      exact disjoint_left.1 (Z.disjoint_range_sideEmb (p := p) (q := q)
          fun e => hiS (hp.symm.trans e ▸ hq))
        ⟨⟨w, hUb (hQU hw)⟩, rfl⟩ ⟨⟨v, hv⟩, (ψ.injective hwv).symm⟩
    have hpC : ∀ w ∈ PointedMatchedCircle.sideBox k, g w ∉ C := by
      intro w hw hwC
      obtain ⟨q, hq, _, ⟨v, rfl⟩, hv⟩ := hCS _ hwC
      exact disjoint_left.1 (Z.disjoint_range_sideEmb (p := p) (q := q)
          fun e => hiS (hp.symm.trans e ▸ hq))
        ⟨⟨w, hw⟩, rfl⟩ ⟨v, ψ.injective hv⟩
    have hnew : ∀ s : ℝ, |s| ≤ Real.log 2 →
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun w => H 1 (G (g w))) s := by
      intro s hs
      have hsb := PointedMatchedCircle.ofReal_mem_sideBox p hs
      have key : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun w => H 1 (g w)) s := by
        by_cases hsU : (s : ℂ) ∈ U
        · rcases le_or_gt |s| L' with h | h
          · exact hHd _ (.inr ⟨s, ⟨h, hs⟩, rfl⟩)
          · exact hHd _ (.inl ⟨hsU, by simpa using h.le⟩)
        · have h1 : L ≤ |s| := not_lt.1 fun h => hsU ⟨⟨hsb, hcP p s hs⟩, by simpa using h⟩
          have hl := isLocalDiffeomorphAt_strip (g := ψ) (by norm_num) hd p hsb
            (hexp (by simpa using hL'.le.trans h1))
          have hm : g s ∉ g '' Q := by
            rintro ⟨w, hw, hws⟩
            exact hsU (hgi (hUb (hQU hw)) hsb hws ▸ hQU hw)
          refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hl ?_
          filter_upwards [hl.contMDiffAt.continuousAt.preimage_mem_nhds
            (hgQ.isOpen_compl.mem_nhds hm)] with u hu
          exact (hHQ 1 _ hu).symm
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq key ?_
      filter_upwards [hbox.mem_nhds hsb] with u hu
      exact congrArg (H 1) (hG _ (hpC u hu)).symm
    refine ⟨G.trans (H 1), C ∪ g '' Q, hC.union hgQ, ?_, ?_, ?_, fun x hx => ?_, fun q hq s hs => ?_⟩
    · rintro x (hx | ⟨w, hw, rfl⟩)
      · exact (hCS x hx).imp fun q hq => ⟨Finset.mem_insert_of_mem hq.1, hq.2⟩
      · exact ⟨p, hp ▸ Finset.mem_insert_self _ _, _, ⟨⟨w, hUb (hQU hw)⟩, rfl⟩, rfl⟩
    · exact disjoint_union_left.2 ⟨hCP, disjoint_left.2 fun x ⟨w, hw, hwx⟩ hxP =>
        (hQU hw).1.2 (show g w ∈ P from hwx ▸ hxP)⟩
    · refine disjoint_union_left.2 ⟨hCD, disjoint_left.2 ?_⟩
      rintro _ ⟨w, hw, rfl⟩ ⟨z, hz, hzw⟩
      rw [mem_closedBall_zero_iff] at hz
      have hwb := hUb (hQU hw)
      have hwL : |w.re| < L := (hQU hw).2
      have hl := Z.sideEmb_eq_or p ⟨w, hwb⟩
      have he : Z.sideMap p w = Z.planePoint z := (ψ.injective hzw).symm
      have hbig : ∀ (q : Fin (4 * k)) (u : ℂ), u.re ≤ 0 → -L < u.re →
          Z.planePoint z ≠ Z.planePoint (PointedMatchedCircle.sectorPoint q u) := by
        intro q u h0 h1 heq
        have := Z.eq_of_planePoint_eq (hz.trans_lt (by norm_num))
          (by rw [PointedMatchedCircle.norm_sectorPoint]; exact Real.exp_le_one_iff.2 h0) heq
        rw [this, PointedMatchedCircle.norm_sectorPoint] at hz
        have h2 := Real.log_le_log (Real.exp_pos _) hz
        rw [Real.log_exp] at h2
        simp only [L, neg_neg] at h1
        linarith
      rw [abs_lt] at hwL
      rcases le_total w.re 0 with h | h
      · exact hbig p w h hwL.1 (he.symm.trans (hl.1 h))
      · exact hbig _ (-w) (by simpa) (by simpa using neg_lt_neg hwL.2) (he.symm.trans (hl.2 h))
    · rw [mem_union, not_or] at hx
      show H 1 (G x) = x
      rw [hG x hx.1, hHQ 1 x hx.2]
    · rcases Finset.mem_insert.1 hq with hqi | hqS
      · rcases Z.eq_or_eq_partner (hqi.trans hp.symm) with rfl | rfl
        · exact hnew s hs
        · have hn : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun v : ℂ => -v) (s : ℂ) :=
            (ContinuousLinearEquiv.neg ℝ (M := ℂ)).toDiffeomorph.isLocalDiffeomorph _
          refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
            (hn.comp (K := 𝓡 2) (P := X) (by simpa using hnew (-s) (by rwa [abs_neg]))) ?_
          filter_upwards [hbox.mem_nhds (PointedMatchedCircle.ofReal_mem_sideBox p hs)] with v hv
          show H 1 (G (ψ _)) = H 1 (G (ψ _))
          rw [Z.sideMap_partner p hv]
      · have hl := hreg q hqS s hs
        refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hl ?_
        filter_upwards [hbox.mem_nhds (PointedMatchedCircle.ofReal_mem_sideBox q hs)] with v hv
        refine (hHQ 1 _ ?_).symm
        by_cases hm : ψ (Z.sideMap q v) ∈ C
        · -- a bijection which fixes what is off `C` keeps `C`
          intro hGv
          obtain ⟨w, hw, hwv⟩ := hGv
          have h1 : G (g w) = g w := hG _ (hpC w (hUb (hQU hw)))
          exact hstrip q hqS v hv ⟨w, hw, G.injective (h1.trans hwv)⟩
        · rw [hG _ hm]
          exact hstrip q hqS v hv

end Surface

variable {M N : BordismB.ClosedOrientedManifold 2} {W : BordismB M N}
  {f : W.carrier → ℝ} {v : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q} {δ low high c : ℝ}
  {Θ : ℝ → W.carrier → W.carrier}

/-- **The landed companion** of a parametrisation with regular disc. -/
theorem exists_landed_companion (ψ : Z.Surface ≃ₜ M.carrier)
    (hP : (columnFeet W f δ low Θ).Finite)
    (hd : ∀ z : ℂ, ‖z‖ < 9 / 10 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z => ψ (Z.planePoint z)) z)
    (hlow : ∀ z : ℂ, ‖z‖ ≤ 3 / 4 → ψ (Z.planePoint z) ∉ columnFeet W f δ low Θ)
    (hhigh : ∀ z : ℂ, ‖z‖ ≤ 3 / 4 → ∀ p, Canon.IsCriticalPoint (𝓡∂ 3) f p → f p = high →
      ¬Tendsto (fun t => Θ t (column W f δ c Θ c (ψ (Z.planePoint z)))) atTop (𝓝 p))
    (hcore : ∀ p, ∀ s : ℝ, |s| ≤ Real.log 2 → ψ (Z.sideMap p s) ∉ columnFeet W f δ low Θ)
    (hpos : Sutured.IsPositiveFrame W.orientation (landedPoint W f δ c Θ ψ (δ / 2, 0))
      ![v (landedPoint W f δ c Θ ψ (δ / 2, 0)),
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) (landedPoint W f δ c Θ ψ) (δ / 2, 0) ((0 : ℝ), (1 : ℂ)),
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) (landedPoint W f δ c Θ ψ) (δ / 2, 0) ((0 : ℝ), Complex.I)]) :
    ∃ ψ₁ : Z.Surface ≃ₜ M.carrier, IsLanded W f v δ low high c Θ ψ₁ ∧
      ∀ z : ℂ, ‖z‖ ≤ 3 / 4 → ψ₁ (Z.planePoint z) = ψ (Z.planePoint z) := by
  obtain ⟨G, hGP, hGd, hGc⟩ := exists_homeomorph_regular_cores ψ hP hd hcore
  have hmem : ∀ x, x ∉ columnFeet W f δ low Θ → G x ∉ columnFeet W f δ low Θ := fun x hx h =>
    hx (by
      have := G.injective (hGP _ h)
      rwa [this] at h)
  refine ⟨ψ.trans G, ⟨fun z hz => (hGd z hz).2, hGc, fun z hz => hmem _ (hlow z hz),
    fun z hz => ?_, fun p s hs => hmem _ (hcore p s hs), ?_⟩, fun z hz => (hGd z hz).1⟩
  · show ∀ p, Canon.IsCriticalPoint (𝓡∂ 3) f p → f p = high →
      ¬Tendsto (fun t => Θ t (column W f δ c Θ c (G (ψ (Z.planePoint z))))) atTop (𝓝 p)
    rw [(hGd z hz).1]
    exact hhigh z hz
  · have hev : landedPoint W f δ c Θ (ψ.trans G) =ᶠ[𝓝 ((δ / 2, 0) : ℝ × ℂ)]
        landedPoint W f δ c Θ ψ := by
      filter_upwards [(continuous_snd : Continuous (Prod.snd : ℝ × ℂ → ℂ)).continuousAt.preimage_mem_nhds
        (closedBall_mem_nhds (0 : ℂ) (show (0 : ℝ) < 3 / 4 by norm_num))] with y hy
      exact congrArg (column W f δ c Θ y.1) (hGd (conj y.2)
        (by simpa [Complex.norm_conj] using hy)).1
    rw [hev.mfderiv_eq, hev.eq_of_nhds]
    exact hpos

end FloerTheory.BorderedSides

end
