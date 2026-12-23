/-
Regular perturbations of the equation of anti-self-duality on a four-orbifold with cone points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Dimension
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Families
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Limits
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Solutions
import Canon.Lemmas.FurtherProofs.Orbifold.Window.IrreducibleEnds

/-!
# Regular perturbations on orbifolds with cone points

Without its cone points a four-orbifold has further ends.  On all bundles over the orbifold whose
ends are one of finitely many, perturbations in a short and late window of one end make the
solutions of dimension at most one regular, since they do so without these points.

## Main result

* `FurtherProofs.Orbifold.exists_isRegularTo_of_puncture`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set TopologicalSpace
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

section OneBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M M' : Type}
  [TopologicalSpace M] [OrbifoldSpace I M] [TopologicalSpace M'] [OrbifoldSpace I M'] {κ ι : Type}
  {ε : κ → ℝ} {N : κ → SliceDatum (𝓡 3)} {N₀ : ι → SliceDatum (𝓡 3)}
  {j : OpenPartialHomeomorph M' M} {q : ι → M} {K : Set M} {T₁ T₂ : MetricFrame I M 4}
  {T₁' T₂' : MetricFrame I M' 4} {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂}
  {F₁' : QuaternionBundle T₁'} {F₂' : QuaternionBundle T₂'} {W₁ : F₁.Ends N ε} {W₂ : F₂.Ends N ε}
  {W₁' : F₁'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)}
  {W₂' : F₂'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)}

open QuaternionBundle.Ends

/-- **Bundles which are isomorphic near each point** are so without the points. -/
private theorem isRelative_of_puncture (p₁ : Puncture W₁' W₁ j q K) (p₂ : Puncture W₂' W₂ j q K)
    (hT : T₁'.IsIdentification T₂' (.refl M'))
    (hW : ∀ k z, 0 < (Sum.elim ε (fun _ => 1) k : ℝ) * z.1 →
      (W₁'.endAt k).map z = (W₂'.endAt k).map z)
    (hF : ∀ x, ∃ (O : Set M) (hO : IsOpen O) (u : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (b : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]), x ∈ O ∧
        F₁.IsBundleMap F₂ (.ofSet O hO) u (fun _ => 1) b) {C : Set M'}
    (hC : ∀ x ∈ C, 0 < W₂'.time x) : F₁'.IsRelative F₂' C := by
  have hc : IsClosed {x | W₂'.time x ≤ 0} :=
    isClosed_le W₂'.isEndSystem.contMDiff.continuous continuous_const
  refine ⟨hT, ⟨_, hc, W₂'.isEndSystem.isCompact_le 0, disjoint_left.2 fun x hx hxC =>
    (hC x hxC).not_ge hx, .of_forall_exists fun x hx => ?_⟩, fun y => ?_⟩
  · have hx : ¬W₂'.time x ≤ 0 := hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 (W₂'.isEndSystem.iUnion_target.ge (not_le.1 hx))
    have h1 {x} (hx : x ∈ (W₂'.endAt k).map.target) :
        x ∈ ((W₁'.endAt k).map.symm.trans (W₂'.endAt k).map).source ∧
          x = (W₁'.endAt k).map.symm.trans (W₂'.endAt k).map x := by
      obtain ⟨z, hz, rfl⟩ := (W₂'.endAt k).map.image_source_eq_target.ge hx
      have hz₀ := ((W₂'.endAt k).mem_source_map z).1 hz
      have hz₁ := ((W₁'.endAt k).mem_source_map z).2 hz₀
      have h1 : (W₁'.endAt k).map.symm ((W₂'.endAt k).map z) = z :=
        hW k z hz₀ ▸ (W₁'.endAt k).map.left_inv hz₁
      exact ⟨⟨hW k z hz₀ ▸ (W₁'.endAt k).map.map_source hz₁,
        (congrArg (· ∈ (W₂'.endAt k).map.source) h1).mpr hz⟩, congrArg (W₂'.endAt k).map h1.symm⟩
    exact ⟨_, (W₁'.endAt k).isIdentification.symm.trans (W₂'.endAt k).isIdentification, (h1 hk).1,
      Filter.eventually_of_mem ((W₂'.endAt k).map.open_target.mem_nhds hk) fun z hz => (h1 hz).2⟩
  · obtain ⟨O, hO, u, b, hx, hu⟩ := hF (j y)
    have h1 := (p₁.isBundleMap.trans hu).trans (p₂.isBundleMap.symm p₂.isPositive)
    have hO' : IsOpen (j ⁻¹' O) := hO.preimage p₁.continuous
    have h2 : .ofSet (j ⁻¹' O) hO' ≈ (j.trans (.ofSet O hO)).trans j.symm := by
      refine ⟨?_, fun y _ => (p₁.symm_apply_apply y).symm⟩
      ext y
      have hy : j y ∈ j.target := j.map_source (p₁.source_eq ▸ mem_univ y)
      simp [p₁.source_eq, hy]
    obtain ⟨V, b', hV, -⟩ := MetricFrame.IsIdentification.exists_isBundleMap (F := F₂') (F' := F₁')
      (j := .ofSet _ hO') ((hT.restrOpen hO').of_eqOnSource ⟨(univ_inter _).symm, fun _ _ => rfl⟩)
        h1.map_mul fun y hy => by
          obtain ⟨e, W, he⟩ := h1.isCovered y (h2.1.subset hy)
          exact ⟨e, W, he.toIsLift.of_eqOnSource h2, he.isCovered, he.apply_eq⟩
    exact ⟨_, hO', V, b', hx, hV⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {φ b : ℝ → ℝ}
  {S : ∀ k, SliceTerm (N k).bundle}

variable (W₁ S) in
/-- **Perturbations with a given window** exist. -/
private theorem exists_hasWindow [T2Space M] [Finite κ] (hφ : ContDiff ℝ ∞ φ)
    (hb : ContDiff ℝ ∞ b) {α β : ℝ} (hα : 0 < α) (h0 : ∀ t ≤ α, φ t = 0 ∧ b t = 0)
    (h1 : ∀ t, β ≤ t → φ t = 1 ∧ b t = 0) :
    ∃ P : Family F₁ Unit, W₁.HasWindow φ b S P ∧ P.IsCylindrical W₁ ∧
      ∀ D : Set M, {x | α ≤ W₁.time x} ⊆ D → P.IsWithin D := by
  have key (S : ∀ k, SliceTerm (N k).bundle) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {c : ℝ}
      (h0 : ∀ t ≤ α, ψ t = 0) (h1 : ∀ t, β ≤ t → ψ t = c) : ∃ P : Perturbation F₁,
        P.IsLocalOver W₁.time ∧ W₁.HasTerms ψ S P ∧
          ∀ D : Set M, {x | α ≤ W₁.time x} ⊆ D → P.IsWithin D := by
    obtain ⟨P, hP, hPd, hPl, hPS, -⟩ := W₁.exists_isWeightedTerm S (fun _ => isClosed_univ)
      (fun _ => _root_.dependsOn_univ _) (φ := fun k t => ψ (ε k * t))
      (fun k => hψ.comp (contDiff_const.mul contDiff_id)) hα (fun k t ht => h0 _ ht)
      fun k t ht => h1 _ ht
    have hP' := hP.trans_subset <| W₁.iUnion_image_subset (isClosed_Ici (a := α))
      (fun t ht => hα.trans_le ht) fun k t ht => (not_le.1 fun h => ht (h0 _ h)).le
    exact ⟨P, hPl, ⟨hPS, fun _ hx => P.eq_zero fun h => (hα.trans_le (hP' h)).not_ge hx⟩,
      fun D hD => ⟨hP'.trans hD, fun hfg x _ => congrFun (hPd fun y hy => hfg (hD (hP' hy))) x⟩⟩
  obtain ⟨P, hPl, hP, hPw⟩ := key (fun k => (N k).term) hφ (fun t ht => (h0 t ht).1)
    fun t ht => (h1 t ht).1
  obtain ⟨Q, hQl, hQ, hQw⟩ := key S hb (fun t ht => (h0 t ht).2) fun t ht => (h1 t ht).2
  have h2 {A : M → FormSpace} {k : κ} {t : ℝ} (y : (N k).Slice) (hA : F₁.IsConnection A)
      (ht : 0 < ε k * t) : (P + Q).toFun A ((W₁.endAt k).map (t, y)) =
        liftForm (φ (ε k * t) • (N k).term.toFun ((W₁.toEnd k).slice A t) y +
          b (ε k * t) • (S k).toFun ((W₁.toEnd k).slice A t) y) := by
    refine (congrArg₂ (· + ·) (hP.isWeightedTerm k A hA t ht y)
      (hQ.isWeightedTerm k A hA t ht y)).trans (PiLp.ext (Fin.cases ?_ fun i => rfl))
    show (_ : ℝ) • (0 : ℍ[ℝ]) + (_ : ℝ) • (0 : ℍ[ℝ]) = 0
    rw [smul_zero, smul_zero, add_zero]
  refine ⟨(P + Q).family Unit, ⟨rfl, fun {A x} hA hx => ?_, fun y hA ht => ?_⟩,
    ⟨fun _ _ => .one, ⟨max β 0, fun k A hA t y ht => ?_⟩, 0,
      (hPl.add hQl).mono fun x y hxy => by rw [hxy], Empty.rec⟩, fun D hD => ⟨⟨union_subset
        (hPw D hD).support_subset (hQw D hD).support_subset, fun hfg x hx =>
          congrArg₂ (· + ·) ((hPw D hD).eqOn hfg hx) ((hQw D hD).eqOn hfg hx)⟩, Empty.rec⟩⟩
  · rw [Perturbation.family_term]
    exact (congrArg₂ (· + ·) (hP.toFun_eq_zero hA hx) (hQ.toFun_eq_zero hA hx)).trans (add_zero _)
  · rw [Perturbation.family_term]
    exact h2 y hA ht
  · have ht' : max β 0 < ε k * t := ht
    obtain ⟨h3, h4⟩ := h1 (ε k * t) ((le_max_left _ _).trans ht'.le)
    refine (h2 y hA ((le_max_right _ _).trans_lt ht')).trans ?_
    rw [h3, h4, one_smul, zero_smul, add_zero]
    rfl

/-- **A window on later ends** of another bundle which is the same there. -/
private theorem term_eq_of_hasWindow
    (hW : ∀ k z, 0 < ε k * z.1 → (W₂.endAt k).map z = (W₁.endAt k).map z) {R : ℝ}
    (hR : 0 ≤ R) {P : Family F₁ Unit} {P' : Family F₂ Unit} (hP : (W₁.late hR).HasWindow φ b S P)
    (hP' : W₂.HasWindow (fun t => φ (t - R)) (fun t => b (t - R)) S P')
    (h0 : ∀ t ≤ 0, φ t = 0 ∧ b t = 0) {A A' : M → FormSpace} (hA : F₁.IsConnection A)
    (hA' : F₂.IsConnection A') (h : ∀ x, R ≤ W₁.time x → A x = A' x) :
    P'.term () A' = P.term () A := funext fun x => by
  rcases le_or_gt (W₁.time x) R with hx | hx
  · rw [hP.term_eq_zero hA (sub_nonpos.2 hx)]
    rcases le_or_gt (W₂.time x) 0 with hx' | hx'
    · exact hP'.term_eq_zero hA' hx'
    obtain ⟨k, z, hz, rfl⟩ := W₂.isEndSystem.exists_map_eq hx'
    have h1 : 0 < ε k * z.1 := ((W₂.endAt k).mem_source_map z).1 hz
    have h2 : ε k * z.1 - R ≤ 0 := by
      refine sub_nonpos.2 (le_of_eq_of_le ?_ hx)
      exact ((congrArg W₁.time (hW k z h1)).trans (W₁.time_map k h1)).symm
    refine (hP'.term_map z.2 hA' h1).trans ?_
    rw [(h0 _ h2).1, (h0 _ h2).2, zero_smul, zero_smul, add_zero]
    exact PiLp.ext (Fin.cases rfl fun _ => rfl)
  · obtain ⟨k, z, hz, rfl⟩ := (W₁.late hR).isEndSystem.exists_map_eq (sub_pos.2 hx)
    have h1 : 0 < ε k * z.1 := (((W₁.late hR).endAt k).mem_source_map z).1 hz
    have h2 : ε k * (z.1 + ε k * R) = ε k * z.1 + R := by
      rw [mul_add, ← mul_assoc, W₁.sign_mul_self, one_mul]
    have h3 : 0 < ε k * (z.1 + ε k * R) := h2 ▸ add_pos_of_pos_of_nonneg h1 hR
    have h4 : (W₂.toEnd k).slice A' (z.1 + ε k * R) = ((W₁.late hR).toEnd k).slice A z.1 :=
      funext fun y => by
        refine congrArg (fun a : FormSpace => WithLp.toLp 2 fun i : Fin 3 => a i.succ) ?_
        refine (congrArg A' (hW k (z.1 + ε k * R, y) h3)).trans (h _ ?_).symm
        rw [W₁.time_map k h3, h2]
        exact le_add_of_nonneg_left h1.le
    refine (congrArg (P'.term () A') (hW k (z.1 + ε k * R, z.2) h3).symm).trans ?_
    refine (hP'.term_map z.2 hA' h3).trans (Eq.trans ?_ (hP.term_map z.2 hA h1).symm)
    rw [h4, h2, add_sub_cancel_right]

variable [MeasurableSpace M'] [BorelSpace M']

omit [I.Boundaryless] in
/-- **Perturbations with the same window** on both orbifolds. -/
private theorem isPulled_of_hasWindow (p : Puncture W₁' W₁ j q K)
    (h0 : ∀ i A y, (N₀ i).term.toFun A y = 0) {P : Family F₁ Unit} {P' : Family F₁' Unit}
    (hP : W₁.HasWindow φ b S P) (hP' : W₁'.HasWindow φ b (Sum.rec S fun _ => 0) P') {α : ℝ}
    (hα : 0 < α) (hPα : P.IsWithin {x | α ≤ W₁.time x}) : p.IsPulled P' P := by
  have hK (A : M → FormSpace) {x : M} (hx : x ∈ K) : P.term () A x = 0 :=
    hPα.term_eq_zero (fun h => (hα.trans_le h).not_ge (p.time_nonpos hx)) () A
  refine ⟨fun _ x _ => congrArg (fun G => G.toFun x) hP.metric_eq, fun _ y =>
    (congrArg (fun G => G.toFun y) hP'.metric_eq).trans (congrArg (fun G => G.toFun (j y))
      hP.metric_eq).symm, fun _ A _ hx => hK A hx, fun _ {A A'} hA hA' h y => ?_⟩
  rcases le_or_gt (W₁'.time y) 0 with hy | hy
  · rw [hP'.term_eq_zero hA' hy]
    by_cases hyK : j y ∈ K
    · exact (hK A hyK).symm
    · refine (hP.term_eq_zero hA ?_).symm
      have h1 := p.max_time_eq hyK
      rw [max_eq_left hy] at h1
      exact max_eq_left_iff.1 h1.symm
  · obtain ⟨k | i, z, hz, rfl⟩ := W₁'.isEndSystem.exists_map_eq hy
    · have h1 : 0 < ε k * z.1 := ((W₁'.endAt (.inl k)).mem_source_map z).1 hz
      have h2 (y : (N k).Slice) := p.apply_inl k (z.1, y) h1
      have h3 : (W₁.toEnd k).slice A z.1 = (W₁'.toEnd (.inl k)).slice A' z.1 := funext fun y => by
        refine congrArg (fun a : FormSpace => WithLp.toLp 2 fun i : Fin 3 => a i.succ) ?_
        refine (congrArg A (h2 y).symm).trans (h _ fun hy => (p.time_nonpos hy).not_gt ?_).symm
        exact h1.trans_eq ((congrArg W₁.time (h2 y)).trans
          (W₁.time_map k (p := (z.1, y)) h1)).symm
      refine (hP'.term_map (k := .inl k) z.2 hA' h1).trans (Eq.trans ?_
        ((congrArg (P.term () A) (h2 z.2)).trans (hP.term_map z.2 hA h1)).symm)
      rw [h3]
      rfl
    · have h1 : 0 < 1 * z.1 := ((W₁'.endAt (.inr i)).mem_source_map z).1 hz
      refine (hP'.term_map (k := .inr i) z.2 hA' h1).trans (Eq.trans ?_
        (hK A (p.apply_inr_mem i z (one_mul z.1 ▸ h1))).symm)
      refine (congrArg liftForm (a₂ := 0) ?_).trans (PiLp.ext (Fin.cases rfl fun _ => rfl))
      refine (congrArg₂ (φ _ • · + ·) (h0 i _ z.2) (smul_zero _)).trans ?_
      rw [smul_zero, add_zero]

omit [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace M'] [BorelSpace M'] in
/-- Components of the orbifold reach the ends, if there is only one without the points. -/
private theorem exists_time_pos [ConnectedSpace M'] (p : Puncture W₁' W₁ j q K)
    [∀ i, Nonempty (N₀ i).Slice] {k : κ} (y : (N k).Slice) (U : Set M) (hU : IsClopen U)
    (hU' : U.Nonempty) : ∃ x ∈ U, 0 < W₁.time x := by
  have h1 : (j ⁻¹' U).Nonempty := by
    obtain ⟨x, hx⟩ := hU'
    by_cases hxj : x ∈ j.target
    · exact ⟨j.symm x, by rwa [mem_preimage, j.right_inv hxj]⟩
    · rw [p.target_eq, mem_compl_iff, not_not] at hxj
      obtain ⟨i, rfl⟩ := hxj
      have h1 : (Filter.comap (Prod.fst : ℝ × (N₀ i).Slice → ℝ) Filter.atTop).NeBot :=
        Filter.NeBot.comap_of_surj inferInstance Prod.fst_surjective
      exact (h1.nonempty_of_mem (p.tendsto i (hU.isOpen.mem_nhds hx))).imp' _ fun _ => id
  have h2 : 0 < ε k * ε k := by rw [W₁.sign_mul_self]; exact one_pos
  refine ⟨_, ((hU.preimage p.continuous).eq_univ h1).ge (mem_univ
    ((W₁'.endAt (.inl k)).map (ε k, y))), ?_⟩
  exact h2.trans_eq ((congrArg W₁.time (p.apply_inl k (ε k, y) h2)).trans (W₁.time_map k h2)).symm

variable [T2Space M] [SigmaCompactSpace M] [T2Space M'] [SigmaCompactSpace M'] [Finite κ] [Finite ι]

/-- **Regular solutions** without the points are so with them. -/
private theorem isRegularTo_of_isPulled (p : Puncture W₁' W₁ j q K)
    (h0 : ∀ i A y, (N₀ i).term.toFun A y = 0) (hN : ∀ k, (N k).term.IsRegular)
    (hN₀ : ∀ i, (N₀ i).term.IsRegular)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W₁.time y) {P : Family F₁ Unit}
    {P' : Family F₁' Unit} (hP : p.IsPulled P' P) (hPc : P.IsCylindrical W₁)
    (hPc' : P'.IsCylindrical W₁') {k : ℤ}
    (h : ∀ x, (P'.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W₁'.withLimits x} k)
    (x : ∀ k, (N k).CriticalClass) :
    (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W₁.withLimits x} k := by
  obtain ⟨r, hr⟩ := p.exists_pull_mem_withLimits h0
  intro z hz L hL hF hk
  have hA := hz.1.isField.1
  obtain ⟨L', hL', hF', hk'⟩ := (hP.hasDimension_iff h0 hN hN₀ hM hPc hPc' (f := fun _ => ())
    contDiff_const hz.1 hz.2).2 ⟨L, hL, hF, rfl⟩
  have h1 := h _ (z.1, p.pull z.2) ⟨(hP.isSolution_iff hA).2 hz.1, (hr x z.2 hA).1 hz.2⟩
  exact (hP.surjective_iff h0 hN hN₀ hM hPc hPc' contDiff_const hz.1 hz.2 hL hL').1
    (h1 L' hL' hF' (hk'.trans_le hk))

/-- **Regular perturbations** on bundles which are the same on the ends. -/
private theorem isRegularTo_of_hasWindow (p : Puncture W₁' W₁ j q K)
    (h0 : ∀ i A y, (N₀ i).term.toFun A y = 0) (hN : ∀ k, (N k).term.IsRegular)
    (hN₀ : ∀ i, (N₀ i).term.IsRegular)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W₁.time y) {C : Set M'}
    (h : F₁'.IsRelative F₂' C) (hW : ∀ k z, 0 < (Sum.elim ε (fun _ => 1) k : ℝ) * z.1 →
      (W₁'.endAt k).map z = (W₂'.endAt k).map z) {r : ℝ}
    (hr : 0 ≤ r) (hC : ∀ x, r ≤ W₂'.time x → x ∈ C) (hφ : ContDiff ℝ ∞ φ) (hb : ContDiff ℝ ∞ b)
    {α β : ℝ} (hα : 0 < α) (hφ0 : ∀ t ≤ α, φ t = 0 ∧ b t = 0)
    (hφ1 : ∀ t, β ≤ t → φ t = 1 ∧ b t = 0)
    (hreg : ∀ P : Family F₂' Unit, (W₂'.late hr).HasWindow φ b (Sum.rec S fun _ => 0) P →
      P.IsWithin C → P.IsRegularBelow (W₂'.late hr) C univ 1) {Q : Family F₁ Unit}
    (hQ : W₁.HasWindow (fun t => φ (t - r)) (fun t => b (t - r)) S Q)
    (x : ∀ k, (N k).CriticalClass) :
    (Q.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W₁.withLimits x} 1 := by
  have hφ' : ContDiff ℝ ∞ fun t => φ (t - r) := hφ.comp (by fun_prop)
  have hb' : ContDiff ℝ ∞ fun t => b (t - r) := hb.comp (by fun_prop)
  have hαr : 0 < α + r := by positivity
  have h2 (t : ℝ) (ht : t ≤ α + r) : φ (t - r) = 0 ∧ b (t - r) = 0 := hφ0 _ (by linarith)
  have h3 (t : ℝ) (ht : β + r ≤ t) : φ (t - r) = 1 ∧ b (t - r) = 0 := hφ1 _ (by linarith)
  have h4 (t : ℝ) (ht : t ≤ 0) := hφ0 t (ht.trans hα.le)
  obtain ⟨P, hP, hPc, hPα⟩ := exists_hasWindow W₁ S hφ' hb' hαr h2 h3
  obtain ⟨P', hP', hPc', -⟩ := exists_hasWindow W₁' (Sum.rec S fun _ => 0) hφ' hb' hαr h2 h3
  obtain ⟨P₁, hP₁, -⟩ := exists_hasWindow (W₁.late hr) S hφ hb hα hφ0 hφ1
  obtain ⟨P₂, hP₂, -, hP₂α⟩ :=
    exists_hasWindow (W₂'.late hr) (Sum.rec S fun _ => 0) hφ hb hα hφ0 hφ1
  have h5 := hreg P₂ hP₂ (hP₂α C fun y hy => hC y (sub_nonneg.1 (hα.le.trans hy)))
  -- the equation on the bundle without the points
  have h6 : (P'.problem fun _ _ => ()).Coincides
      ((h.carryFamily h5.isClosed h5.isWithin).problem fun _ _ => ()) := Family.coincides fun l =>
    ⟨(congrArg h.isIdentification_frame.carryMetric hP₂.metric_eq).trans hP'.metric_eq.symm,
      fun A hA => by
        obtain ⟨B, hB, hBA⟩ := h.exists_eqOn h5.isClosed hA
        exact (h.term_carryFamily h5.isClosed h5.isWithin hB hA hBA l).trans
          (term_eq_of_hasWindow hW hr hP₂ hP' h4 hB hA fun y hy => hBA (hC y hy)).symm⟩
  have h7 : W₁'.IsShift (h.ends (W₂'.late hr) h5.mem) := ⟨fun _ => r, 0, fun k z hz =>
    (hW k (z.1 + (Sum.elim ε (fun _ => 1) k : ℝ) * r, z.2) (by
      rw [mul_add, ← mul_assoc, W₁'.sign_mul_self, one_mul]
      exact add_pos_of_pos_of_nonneg hz hr)).symm⟩
  refine (Problem.Coincides.isRegularTo_iff (Family.coincides fun l => ⟨?_, fun A hA => ?_⟩)).2
    (isRegularTo_of_isPulled p h0 hN hN₀ hM (isPulled_of_hasWindow p h0 hP hP' hαr
      (hPα _ subset_rfl)) hPc hPc' (fun s => h6.isRegularTo_iff.1
        ((h5.isRegularTo h s).mono fun z hz => ⟨(h7.withLimits_eq s).ge hz, trivial⟩)) x)
  · exact hQ.metric_eq.trans hP.metric_eq.symm
  · exact (term_eq_of_hasWindow (fun _ _ _ => rfl) hr hP₁ hQ h4 hA hA fun _ _ => rfl).trans
      (term_eq_of_hasWindow (fun _ _ _ => rfl) hr hP₁ hP h4 hA hA fun _ _ => rfl).symm

end OneBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M M' : Type} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace M']
  [OrbifoldSpace I M'] [T2Space M'] [SigmaCompactSpace M'] [ConnectedSpace M'] [MeasurableSpace M']
  [BorelSpace M'] {κ ι : Type} [Finite κ] [Finite ι] {ε : κ → ℝ} {η : Type} [Finite η]
  {N : η → κ → SliceDatum (𝓡 3)} {N₀ : ι → SliceDatum (𝓡 3)} {Γ : η → Type*}
  {T : ∀ p, Γ p → MetricFrame I M 4} {T' : ∀ p, Γ p → MetricFrame I M' 4}
  {F : ∀ p γ, QuaternionBundle (T p γ)} {F' : ∀ p γ, QuaternionBundle (T' p γ)}
  {W : ∀ p γ, (F p γ).Ends (N p) ε}
  {W' : ∀ p γ, (F' p γ).Ends (Sum.elim (N p) N₀) (Sum.elim ε fun _ => 1)}
  {j : OpenPartialHomeomorph M' M} {q : ι → M} {K : Set M} {k₀ : κ}
  {U : ∀ p, Opens (RegularPart (𝓡 3) (N p k₀).Slice)} {o : ∀ p, Manifold.Orientation (𝓡 3) (U p)}
  {e : ∀ p, OrientedFrame (o p)} {R : ∀ p, Set (N p k₀).Slice} {χ : ∀ p, (ℝ → U p) → ℝ} {𝒟 : Type}

/-- **Regular perturbations** by twin traces in a window of length `l` of the end `k₀`, for all
bundles `F p γ` over an orbifold with the cone points `q i`.  Those with the same `p` have the same
ends. -/
theorem exists_isRegularTo_of_puncture
    (P : ∀ p γ, QuaternionBundle.Ends.Puncture (W' p γ) (W p γ) j q K)
    (hT : ∀ p γ γ', (T' p γ).IsIdentification (T' p γ') (.refl M'))
    (hW : ∀ p γ γ' k z, 0 < (Sum.elim ε (fun _ => 1) k : ℝ) * z.1 →
      ((W' p γ).endAt k).map z = ((W' p γ').endAt k).map z)
    (hF : ∀ p γ γ' x, ∃ (O : Set M) (hO : IsOpen O) (u : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (b : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]), x ∈ O ∧
        (F p γ).IsBundleMap (F p γ') (.ofSet O hO) u (fun _ => 1) b)
    (hN : ∀ p k, (N p k).IsMorse) (hNs : ∀ p k, (N p k).term.IsSmoothTerm)
    (hN' : ∀ p k s t, (((N p k).family Unit).problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ (N p k).cylinder.between (fun _ => s) fun _ => t} 1)
    (h0 : ∀ i A y, (N₀ i).term.toFun A y = 0) (h0N : ∀ i, (N₀ i).IsMorse)
    (h0s : ∀ i, (N₀ i).term.IsSmoothTerm)
    (h0N' : ∀ i s t, (((N₀ i).family Unit).problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ (N₀ i).cylinder.between (fun _ => s) fun _ => t} 1)
    (hM : IsSharp I M') (hν : HasIndexStep 2 I M') (hI : ∀ x : M', ¬IsClopenOnStrata I {x})
    (hI' : ∀ x : M', HasSignChart 4 I x) (V : ∀ p, (N p k₀).bundle.Trivialization (e p))
    (hχ : ∀ p, IsSign {y : U p | y.1.1 ∈ R p} (χ p)) (hU : ∀ p, IsFull (U p))
    (hU' : ∀ p, ∃ x, ∀ y : U p, y.1.1 ≠ x) (hR : ∀ p, IsOpen (R p))
    (hR' : ∀ p, IsPreconnected (R p)) (hR0 : ∀ p, (R p).Nonempty)
    (hirr : ∀ p a, (N p k₀).bundle.IsConnection a → (N p k₀).bundle.IsIrreducibleOver (R p) a)
    {D : ∀ p, 𝒟 → TwinData {y : U p | y.1.1 ∈ R p}} (hD : ∀ p, (D p).Surjective) {c₀ : 𝒟 →₀ ℝ}
    (hc₀ : ∀ p (S : SliceTerm (N p k₀).bundle), (∀ a, (N p k₀).bundle.IsConnection a →
      S.function a = c₀.sum fun d r => r * (D p d).eval (e p) (χ p) ((V p).connection a)) →
        ∀ a, (0 : SliceTerm (N p k₀).bundle).IsCritical a → S.toFun a ≠ 0) (t₀ : ℝ) {l : ℝ}
    (hl : 0 < l) :
    ∃ α ≥ t₀, ∃ (φ b : ℝ → ℝ) (c : 𝒟 →₀ ℝ), ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ b ∧
      (∀ t ≤ α, φ t = 0 ∧ b t = 0) ∧ (∀ t, α + l ≤ t → φ t = 1 ∧ b t = 0) ∧
        ∀ p (S : ∀ k, SliceTerm (N p k).bundle), (∀ a, (N p k₀).bundle.IsConnection a →
          (S k₀).function a = c.sum fun d r => r * (D p d).eval (e p) (χ p) ((V p).connection a)) →
            (∀ k ≠ k₀, ∀ a, (N p k).bundle.IsConnection a → (S k).function a = 0) →
              ∀ γ (Q : Family (F p γ) Unit), (W p γ).HasWindow φ b S Q →
                ∀ x, (Q.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ (W p γ).withLimits x} 1 := by
  let γ₀ (p : {p // Nonempty (Γ p)}) : Γ p := p.2.some
  let τ (p : {p // Nonempty (Γ p)}) : M' → ℝ := (W' p (γ₀ p)).time
  have hτ (p) : Continuous (τ p) := (W' p (γ₀ p)).isEndSystem.contMDiff.continuous
  -- the ends begin at the time `r`
  obtain ⟨r, hr0, hr⟩ : ∃ r, 0 ≤ r ∧ ∀ p p' x, τ p x ≤ 0 → τ p' x < r := by
    refine ((Filter.eventually_ge_atTop 0).and (Filter.eventually_all.2 fun p =>
      Filter.eventually_all.2 fun p' => ?_)).exists
    obtain ⟨s, hs⟩ := (((W' p (γ₀ p)).isEndSystem.isCompact_le 0).image (hτ p')).bddAbove
    filter_upwards [Filter.eventually_gt_atTop s] with r hr x hx
    exact (hs (mem_image_of_mem _ hx)).trans_lt hr
  set C : Set M' := ⋃ p, {x | r ≤ τ p x}
  have hC : IsClosed C := isClosed_iUnion_of_finite fun p => isClosed_le continuous_const (hτ p)
  have hC0 (p) (x : M') (hx : x ∈ C) : 0 < τ p x := by
    obtain ⟨p', hp'⟩ := mem_iUnion.1 hx
    exact not_le.1 fun h => (hr p p' x h).not_ge hp'
  have hWC (p) (x : M') (hx : r ≤ τ p x) : x ∈ C := mem_iUnion.2 ⟨p, hx⟩
  have hα : 1 / 4 < max t₀ 1 := lt_max_of_lt_right (by norm_num)
  obtain ⟨φ, b, c, hφ, hb, hφ0, hφ1, hreg⟩ := exists_isRegularBelow_of_isIrreducibleOver
    (η := {p // Nonempty (Γ p)}) (N := fun p => Sum.elim (N p) N₀) (F := fun p => F' p (γ₀ p))
    (W := fun p => (W' p (γ₀ p)).late hr0) (C := C) (k₀ := .inl k₀) (U := fun p => U p)
    (e := fun p => e p) (R := fun p => R p) (χ := fun p => χ p) (D := fun p => D p) (c₀ := c₀)
    (fun p => Sum.rec (hN p) h0N) (fun p => Sum.rec (hNs p) h0s) (fun p => Sum.rec (hN' p) h0N') hC
    (fun p x hx => hWC p x (sub_pos.1 hx).le)
    (fun p U hU ⟨x, hxU, hxC⟩ => ((W' p (γ₀ p)).isEndSystem.exists_lt_of_isClopenOnStrata hU
      ⟨x, hxU, hC0 p x hxC⟩ r).imp fun y hy => ⟨hy.1, sub_pos.2 hy.2⟩) hM hν hI hI'
    (fun p => V p) (fun p => hχ p) (fun p => hU p) (fun p => hU' p) (fun p => hR p)
    (fun p => hR' p) (fun p => hR0 p) (fun p => hirr p) (fun p => hD p) (fun p => hc₀ p) hα
    (lt_add_of_pos_right _ hl)
  refine ⟨max t₀ 1 + r, by linarith [le_max_left t₀ 1], fun t => φ (t - r), fun t => b (t - r), c,
    hφ.comp (by fun_prop),
    hb.comp (by fun_prop), fun t ht => hφ0 _ (by linarith), fun t ht => hφ1 _ (by linarith),
    fun p S hS hS' γ Q hQ x => ?_⟩
  let p' : {p // Nonempty (Γ p)} := ⟨p, ⟨γ⟩⟩
  have (i : ι) : Nonempty (N₀ i).Slice := (h0N i).connectedSpace.toNonempty
  obtain ⟨y⟩ := (hN p k₀).connectedSpace.toNonempty
  let S' : ∀ k, SliceTerm (Sum.elim (N p) N₀ k).bundle := Sum.rec S fun _ => 0
  refine isRegularTo_of_hasWindow (P p γ) h0 (fun k => (hN p k).isRegular)
    (fun i => (h0N i).isRegular) (exists_time_pos (P p γ) y) (isRelative_of_puncture (P p γ)
      (P p (γ₀ p')) (hT p γ _) (hW p γ _) (hF p γ _) (hC0 p')) (hW p γ _) hr0 (hWC p') hφ hb
        (by linarith) hφ0 hφ1 (hreg p' S' hS ?_) hQ x
  rintro (k | i) hk a ha
  · exact hS' k (fun h => hk (congrArg Sum.inl h)) a ha
  · exact SliceTerm.zero_function _

end FurtherProofs.Orbifold
