/-
One end of a four-orbifold over a link may get another chart.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Exchanged
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.HomotopicNumbers
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.LineNeck
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.LineOverLink

/-!
# Exchanged ends over links

Two bundles over a four-dimensional orbifold are isomorphic, and the isomorphism keeps all ends but
one, whose slice is the link of an isolated point of the strata.  This end may have two different
charts.  Then a line over the link joins the one orbifold to the other one, and the numbers of
solutions are homotopic.

## Main result

* `FurtherProofs.Orbifold.ModTwoSlice.IsCountingSpace.haveHomotopicNumbers_of_isSimpleLink`: **one
  end over a link** may be exchanged.
-/

open scoped Manifold ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace QuaternionBundle.Ends

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {T T₁ : MetricFrame I M 4} {F : QuaternionBundle T} {F₁ : QuaternionBundle T₁}
  {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set M}

/-- **The ends of an equivalent bundle.** -/
private theorem QuaternionBundle.IsEquivalence.exists_ends (e : F₁.IsEquivalence F (.refl M) V K)
    (W : F.Ends N ε) (hK : ∀ x ∈ K, W.time x ≤ 0) : ∃ W₁ : F₁.Ends N ε, W₁.time = W.time ∧
      ∀ k, (W₁.endAt k).map = (W.endAt k).map := by
  have h1 (k : κ) : (N k).bundle.toMetricBundle.cylinder.IsIdentification F₁.toMetricBundle
      (W.endAt k).map := by
    have h2 : IsOpen {x | 0 < W.time x} :=
      isOpen_lt continuous_const W.isEndSystem.contMDiff.continuous
    have h3 (p : ℝ × (N k).Slice) (hp : p ∈ (W.endAt k).map.source) :
        (W.endAt k).map p ∈ interior Kᶜ :=
      interior_maximal (fun x hx hxK => (hK x hxK).not_gt hx) h2
        ((((W.endAt k).mem_source_map p).1 hp).trans_eq (W.isEndSystem.apply_map k p hp).symm)
    refine ((W.endAt k).isIdentification.trans e.isIdentification.symm).of_eqOnSource
      ⟨?_, fun _ _ => rfl⟩
    ext p
    exact ⟨fun hp => ⟨hp, trivial, h3 p hp⟩, fun hp => hp.1⟩
  exact ⟨{
    endAt := fun k =>
      { map := (W.endAt k).map
        mem_source_map := (W.endAt k).mem_source_map
        isIdentification := h1 k }
    sign_mul_self := W.sign_mul_self
    time := W.time
    isEndSystem := ⟨W.isEndSystem.contMDiff, W.isEndSystem.isCompact_le, W.isEndSystem.apply_map,
      W.isEndSystem.iUnion_target, W.isEndSystem.disjoint⟩ }, rfl, fun _ => rfl⟩

end

namespace ModTwoSlice

/-- The slice `K` is a link whose cover is simply connected, and `u` are all automorphisms. -/
structure IsSimpleLink (K : ModTwoSlice)
    (u : Subgroup (K.datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) : Prop where
  isLink : K.IsLink
  eq_automorphisms : u = K.datum.bundle.automorphisms
  simplyConnectedSpace : SimplyConnectedSpace (Cover (𝓡 3) K.datum.Slice)
  exists_isUniformized : ∃ s : Finset (Move (𝓡 3) K.datum.Slice),
    IsUniformized (univ : Set (Cover (𝓡 3) K.datum.Slice)) s

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {T T' : MetricFrame I M 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {κ : Type} [Fintype κ] {N : κ → ModTwoSlice}
  {ε : κ → ℝ} {G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {ν : ℕ}
  {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

namespace IsCountingSpace

/-- One end over a link begins late on that of another bundle. -/
private theorem haveHomotopicNumbers_of_lt {K : ModTwoSlice}
    {W : F.Ends (Sum.elim (fun k => (N k).datum) fun _ : Fin 1 => K.datum) (Sum.elim ε fun _ => 1)}
    {W' : F'.Ends (Sum.elim (fun k => (N k).datum) fun _ : Fin 1 => K.datum)
      (Sum.elim ε fun _ => 1)} (hM : IsCountingSpace I M ν)
    (hG : ∀ k, (N k).datum.IsUniformGroup (G k))
    (hN : ∀ k, IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) (N k).datum.Slice))ᶜ)
    (hK : K.IsLink) [SimplyConnectedSpace (Cover (𝓡 3) K.datum.Slice)]
    {s₀ : Finset (Move (𝓡 3) K.datum.Slice)}
    (hs₀ : IsUniformized (univ : Set (Cover (𝓡 3) K.datum.Slice)) s₀)
    (hNK : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) K.datum.Slice))ᶜ)
    (hW : HasFreeEnds (N := outerSlice N K) W (outerGroups (fun _ => K.datum) G) (range Sum.inl))
    (hp : T'.IsPositive T (.refl M))
    (hV : F'.toMetricBundle.IsCovered F.toMetricBundle (.refl M) V)
    (hmul : ∀ x p q, V x (p * q) = V x p * V x q)
    (hk : ∀ k t y, 0 < ε k * t →
      (W'.endAt (.inl k)).map (t, y) = (W.endAt (.inl k)).map (t, y) ∧
        V ((W'.endAt (.inl k)).map (t, y)) = .refl ℝ ℍ[ℝ])
    (hi : ∀ t y, 0 < t → ∃ s z, 2 < s ∧
      (W'.endAt (.inr 0)).map (t, y) = (W.endAt (.inr 0)).map (s, z)) :
    HaveHomotopicNumbers (N := outerSlice N K) (ε := Sum.elim ε fun _ => 1) W W'
      (outerGroups (fun _ => K.datum) G) := by
  have h1 := zero_le_one (α := ℝ)
  -- the ends of `W` with the link in the first place
  obtain ⟨Wr, hWr⟩ := (W.late h1).exists_isReindexed (Equiv.sumComm (Fin 1) κ)
    (N' := Sum.elim (fun _ : Fin 1 => K.datum) fun k => (N k).datum) (ε' := Sum.elim (fun _ => 1) ε)
    (Sum.rec (fun _ => rfl) fun _ => rfl) (Sum.rec (fun _ => rfl) fun _ => rfl)
  have hWr1 : Wr.endAt (.inl 0) = (W.late h1).endAt (.inr 0) := eq_of_heq (hWr.endAt_heq (.inl 0))
  have hWr2 (k) : Wr.endAt (.inr k) = (W.late h1).endAt (.inl k) :=
    eq_of_heq (hWr.endAt_heq (.inr k))
  have hm {k : κ} (t : ℝ) : ε k * (t + ε k * 1) = ε k * t + 1 := by
    have h2 : ε k * ε k = 1 := W.sign_mul_self (.inl k)
    rw [mul_one, mul_add, h2]
  obtain ⟨r, hr, F₂, V₂, T'', F'', W'', a, a', c, hj, he, hja, hja', hφ, hT, U₀, hU, hUm, hUr⟩ :=
    exists_isJoin_line (W'.late h1) Wr (j := .refl M) (U := fun x => (V x).symm) rfl rfl hp.symm
      hV.symm (fun x p q => (V x).injective (by simp [hmul])) (fun k t y ht => by
        rw [hWr2]
        have h2 := hk k (t + ε k * 1) y (by rw [hm]; linarith)
        exact ⟨h2.1.symm, (congrArg (fun x => (V x).symm) h2.1.symm).trans
          (congrArg LinearIsometryEquiv.symm h2.2)⟩) (fun t y ht => by
        rw [hWr1]
        obtain ⟨s, z, hs, h2⟩ := hi (t + 1 * 1) y (by linarith)
        refine ⟨s - 1 * 1, z, by linarith, Eq.trans ?_ h2.symm⟩
        exact congrArg (fun s => (W.endAt (.inr 0)).map (s, z)) (sub_add_cancel s _))
  obtain ⟨W₂, hW₂, hW₂'⟩ := he.exists_ends ((W'.late h1).late hr) fun x hx => hx
  -- all parts have free ends
  obtain ⟨y₀⟩ := K.connectedSpace.toNonempty
  have hWf : HasFreeEnds (N := outerSlice N K) W' (outerGroups (fun _ => K.datum) G)
      (range Sum.inl) := hW.of_map (j := .refl M) rfl rfl fun k => by
    rcases k with k | i
    · obtain ⟨y⟩ := (N k).connectedSpace.toNonempty
      have h2 : 0 < ε k * ε k := one_pos.trans_eq (W.sign_mul_self (.inl k)).symm
      exact ⟨(ε k, y), (ε k, y), h2, h2, (hk k _ y h2).1⟩
    · obtain rfl := Subsingleton.elim i 0
      obtain ⟨s, z, hs, h2⟩ := hi 1 y₀ one_pos
      have h3 : (0 : ℝ) < 1 * 1 := by norm_num
      have h4 : 0 < 1 * s := by linarith
      exact ⟨(1, y₀), (s, z), h3, h4, h2⟩
  have hWl := hW.late h1
  have hWL := hWl.late hr
  have hWM := (hWf.late h1).late hr
  have hWf₂ : HasFreeEnds (N := outerSlice N K) W₂ (outerGroups (fun _ => K.datum) G)
      (range Sum.inl) := hWM.of_map (j := .refl M) rfl rfl fun k => by
    obtain ⟨y⟩ := (outerSlice N K k).connectedSpace.toNonempty
    have h2 := one_pos.trans_eq (W.sign_mul_self k).symm
    refine ⟨(_, y), (_, y), h2, h2, ?_⟩
    show (W₂.endAt k).map _ = _
    rw [hW₂' k]
    rfl
  intro C₀ P₀ C₁ P₁ hP₀ hP₁
  -- the closed set
  have hC : IsClosed {x | 1 ≤ W.time x} :=
    isClosed_le continuous_const W.isEndSystem.contMDiff.continuous
  have hCL (x) (hx : 0 < ((W.late h1).late hr).time x) : x ∈ {x | 1 ≤ W.time x} := by
    have h2 : 0 < W.time x - 1 - r := hx
    show 1 ≤ W.time x
    linarith
  have hlt (k : κ ⊕ Fin 1) (t : ℝ) (y) (ht : 0 < (Sum.elim ε (fun _ => 1) k : ℝ) * t) :
      1 ≤ W.time (((W'.late h1).endAt k).map (t, y)) := by
    rcases k with k | i
    · have h2 : 1 < ε k * (t + ε k * 1) := (lt_add_of_pos_left 1 ht).trans_eq (hm t).symm
      refine (h2.trans_eq ((W.time_map (.inl k) (p := (t + ε k * 1, y))
        (one_pos.trans h2)).symm.trans (congrArg W.time ?_))).le
      exact (hk k _ y (one_pos.trans h2)).1.symm
    · obtain rfl := Subsingleton.elim i 0
      have ht' : 0 < 1 * t := ht
      obtain ⟨s, z, hs, h2⟩ := hi (t + 1 * 1) y (by linarith)
      have h3 : 1 < 1 * s := by linarith
      refine (h3.trans_eq ((W.time_map (.inr 0) (p := (s, z)) (one_pos.trans h3)).symm.trans
        (congrArg W.time ?_))).le
      exact h2.symm
  have hCM (x) (hx : 0 < W₂.time x) : x ∈ {x | 1 ≤ W.time x} := by
    obtain ⟨k, p, hp, rfl⟩ : ∃ k, ∃ p : ℝ × (outerSlice N K k).datum.Slice,
      p ∈ (W₂.endAt k).map.source ∧ (W₂.endAt k).map p = x := W₂.isEndSystem.exists_map_eq hx
    have h2 := ((W₂.endAt k).mem_source_map p).1 hp
    rw [hW₂' k]
    refine hlt k (p.1 + Sum.elim ε (fun _ => 1) k * r) p.2 ?_
    rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
    exact add_pos_of_pos_of_nonneg h2 hr
  have hG' : ∀ k : κ ⊕ Fin 1,
      (outerSlice N K k).datum.IsUniformGroup (outerGroups (fun _ => K.datum) G k) :=
    Sum.rec hG fun _ => hK.isUniformGroup
  have hN' : ∀ k : κ ⊕ Fin 1,
      IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) (outerSlice N K k).datum.Slice))ᶜ :=
    Sum.rec hN fun _ => hNK
  obtain ⟨Q, hQ, hQ1, hQR, hQl, -⟩ := exists_isRegularDatum (N := outerSlice N K)
    ((W.late h1).late hr) hG' hWL.exists_isSymmetryGroup hC hCL one_pos
  obtain ⟨P, hP, hP1, hPR, hPl, -⟩ := exists_isRegularDatum (N := outerSlice N K) W₂ hG'
    hWf₂.exists_isSymmetryGroup hC hCM one_pos
  have hQs (S) (hS : IsClopenOnStrata I S) (hne : (S ∩ {x | 1 ≤ W.time x}).Nonempty) (B : ℝ) :
      ∃ y ∈ S, B < W.time y :=
    let ⟨x, hxS, hx⟩ := hne
    W.isEndSystem.exists_lt_of_isClopenOnStrata hS ⟨x, hxS, one_pos.trans_le hx⟩ B
  have hPs (S) (hS : IsClopenOnStrata I S) (hne : (S ∩ {x | 1 ≤ W.time x}).Nonempty) :
      ∃ y ∈ S, 0 < W₂.time y := by
    obtain ⟨B, hB⟩ := ((W₂.isEndSystem.isCompact_le 0).image
      W.isEndSystem.contMDiff.continuous).bddAbove
    obtain ⟨y, hy, hyB⟩ := hQs S hS hne B
    exact ⟨y, hy, not_le.1 fun h2 => hyB.not_ge (hB (mem_image_of_mem _ h2))⟩
  have hQs' (S) (hS : IsClopenOnStrata I S) (hne : (S ∩ {x | 1 ≤ W.time x}).Nonempty) :
      ∃ y ∈ S, 0 < ((W.late h1).late hr).time y := by
    obtain ⟨y, hy, hyB⟩ := hQs S hS hne (1 + r)
    refine ⟨y, hy, ?_⟩
    show 0 < W.time y - 1 - r
    linarith
  have hA : HaveHomotopicNumbers (N := outerSlice N K) (ε := Sum.elim ε fun _ => 1) W
      ((W.late h1).late hr) (outerGroups (fun _ => K.datum) G) :=
    (hM.haveHomotopicNumbers_late hG' hN' hW h1).trans (hM.haveHomotopicNumbers_late hG' hN' hWl hr)
      (hW.exists_isCountDatum_late hG' one_pos)
  have hB : HaveHomotopicNumbers (N := outerSlice N K) (ε := Sum.elim ε fun _ => 1) W'
      ((W'.late h1).late hr) (outerGroups (fun _ => K.datum) G) :=
    (hM.haveHomotopicNumbers_late hG' hN' hWf h1).trans
      (hM.haveHomotopicNumbers_late hG' hN' (hWf.late h1) hr)
      (hWf.exists_isCountDatum_late hG' one_pos)
  have hB' : HaveHomotopicNumbers (N := outerSlice N K) (ε := Sum.elim ε fun _ => 1)
      ((W'.late h1).late hr) W₂ (outerGroups (fun _ => K.datum) G) :=
    hM.haveHomotopicNumbers_of_endAt_eq hG' hN' hWM hM rfl rfl he.isPositive he.isCovered he.map_mul
      ⟨0, fun k t y h => ⟨congrArg (fun f : OpenPartialHomeomorph _ M => f (t, y)) (hW₂' k),
        he.lift_eq (not_le.2 (h.trans_eq ((W₂.time_map k (p := (t, y)) h).symm.trans
          (congrFun hW₂ _))))⟩⟩
  -- the neck
  have hWrr : (Wr.late hr).IsReindexed ((W.late h1).late hr) (Equiv.sumComm (Fin 1) κ) :=
    hWr.elim (motive := fun W' => (W'.late hr).IsReindexed ((W.late h1).late hr)
      (Equiv.sumComm (Fin 1) κ)) (((W.late h1).late hr).isReindexed_comp _)
  have hC' (φ) (hφ' : φ ∈ neckSlices (Wr.late hr) W'' a a' (fun k => c k) 0) (y) :
      1 ≤ W.time (φ y) := by
    obtain ⟨s, z, hs, h2⟩ := hφ φ hφ' y
    have h3 : 1 < 1 * (s + 1 * 1) := by linarith
    refine (h3.trans_eq ((W.time_map (.inr 0) (p := (s + 1 * 1, z)) (one_pos.trans h3)).symm.trans
      (congrArg W.time ?_))).le
    rw [h2, hWr1]
    rfl
  have hr₀ (t y) (ht : t < -0) :
      (W''.endAt (.inl 0)).map (t, y) = (t, y) ∧ U₀ (t, y) = .refl ℝ ℍ[ℝ] :=
    hUr t y (ht.trans_eq neg_zero)
  have hsymm : (Wr.late hr).symmetries (Sum.rec (fun _ => K.datum.bundle.automorphisms) G) =
      ((W.late h1).late hr).symmetries (outerGroups (fun _ => K.datum) G) :=
    hWrr.symmetries_eq (Sum.rec (fun _ => .rfl) fun _ => .rfl)
  choose f hf using exists_orbitBoundary_eq_of_line (W := W₂) (C' := {x | 1 ≤ W.time x}) (B := univ)
    hK hj (fun k t y h => by rw [hW₂']; exact hja k t y h)
    (fun t y h => by rw [hW₂']; exact hja' t y h) hM.one_lt hM.hasIndexStep hM.hasIndexStep
    hM.isSharp hM.isSharp hM.hasSignChart hM.not_isClopenOnStrata
    hM.not_isClopenOnStrata (G := G) (fun S hS hne => by
      obtain ⟨_, ⟨k, rfl⟩, h⟩ := hWf₂ S hS hne
      exact ⟨k, h⟩) (fun S hS hne => by
      obtain ⟨k, _, _, _, p, hp, hpS⟩ := hWL S hS hne
      exact ⟨_, hpS, hp.trans_eq ((((W.late h1).late hr).time_map k hp).symm.trans
        (congrFun hWrr.time_eq.symm _))⟩) hPs
    (fun S hS hne => by rw [hWrr.time_eq]; exact hQs' S hS hne) hG hN hNK hs₀
    (hK.exists_hasIndices_line hs₀ hT hU hUm ⟨0, hr₀⟩) hT hU hUm hr₀
    (fun φ hφ' => eq_univ_of_forall fun y => hC' φ hφ' y) one_pos hP hP1 (hPR _ subset_rfl) hPl
    (hWrr.isCylindrical hQ.isCylindrical) hQ1 (hQR _ (by rw [hWrr.time_eq])) (hWrr.isLate hQl)
    (hQR _ (fun x hx => by
      obtain ⟨k, p, hp, rfl⟩ : ∃ k, ∃ p : ℝ × (Sum.elim (fun _ : Fin 1 => K.datum)
        (fun k => (N k).datum) k).Slice, p ∈ ((Wr.late hr).endAt k).map.source ∧
          ((Wr.late hr).endAt k).map p = x := (Wr.late hr).isEndSystem.exists_map_eq
            ((one_pos.trans_le hx).trans_eq (congrFun hWrr.time_eq.symm x))
      have h2 := (((Wr.late hr).endAt k).mem_source_map p).1 hp
      rcases k with i | k
      · obtain rfl := Subsingleton.elim i 0
        exact hC' (fun y => a (((Wr.late hr).endAt (.inl 0)).map (p.1, y)))
          (.inr ⟨p.1, h2.trans_eq (one_mul _), .inl rfl⟩) p.2
      · refine (hja k p.1 p.2 h2).subst (motive := fun x => 1 ≤ W.time x)
          (hlt (.inl k) (p.1 + ε k * r) p.2 ?_)
        show 0 < ε k * (p.1 + ε k * r)
        have h3 : ε k * ε k = 1 := W.sign_mul_self (.inl k)
        rw [mul_add, ← mul_assoc, h3, one_mul]
        exact add_pos_of_pos_of_nonneg h2 hr)) (by
      rw [hsymm]
      exact hQ.mem_commutingData) (hWrr.isRegularBelow hQ.isRegularBelow)
  have hQP : ∃ f, ∀ s, solutionNumber (N := outerSlice N K) Q ((W.late h1).late hr)
      (outerGroups (fun _ => K.datum) G) s + solutionNumber (N := outerSlice N K) P W₂
        (outerGroups (fun _ => K.datum) G) s = orbitBoundary (N := outerSlice N K)
          (outerGroups (fun _ => K.datum) G) (Sum.elim ε fun _ => 1) f s := by
    refine ⟨fun s => f (s (.inr 0)) fun k => s (.inl k), fun s => ?_⟩
    obtain ⟨s, t, rfl⟩ : ∃ (s₁ : ∀ k, (N k).datum.Orbit (G k))
        (t : Fin 1 → K.datum.Orbit K.datum.bundle.automorphisms), s = fun k => k.rec s₁ t :=
      ⟨fun k => s (.inl k), fun i => s (.inr i), funext (Sum.rec (fun _ => rfl) fun _ => rfl)⟩
    obtain ⟨t, rfl⟩ : ∃ t₀, t = fun _ => t₀ :=
      ⟨t 0, funext fun i => congrArg t (Subsingleton.elim i 0)⟩
    refine Eq.trans ?_ ((hf t s).trans (orbitBoundary_outerGroups hK
      (fun s => f (s (.inr 0)) fun k => s (.inl k)) s fun _ => t).symm)
    rw [add_comm]
    have h2 : (Wr.late hr).withOrbits (Sum.rec (fun _ => K.datum.bundle.automorphisms) G)
        (Sum.rec (fun _ => t) s) = ((W.late h1).late hr).withOrbits
          (outerGroups (fun _ => K.datum) G) fun k => k.rec s fun _ => t :=
      hWrr.withOrbits_eq (Sum.rec (fun _ => .rfl) fun _ => .rfl)
        (Sum.rec (fun _ => .rfl) fun _ => .rfl)
    rw [hsymm, h2]
    rfl
  obtain ⟨P', hP', -⟩ := exists_isRegularDatum (N := outerSlice N K) ((W'.late h1).late hr) hG'
    hWM.exists_isSymmetryGroup hC (by rwa [← hW₂]) one_pos
  exact exists_orbitBoundary_eq_trans (N := outerSlice N K) (hA hP₀ ⟨hQ, hQs'⟩)
    (exists_orbitBoundary_eq_trans hQP
      ((hB.trans hB' ⟨_, P', hP', by rwa [← hW₂]⟩).symm ⟨hP, hPs⟩ hP₁))

/-- **One end over a link** may be exchanged, if it is the last one. -/
private theorem haveHomotopicNumbers_of_inr {N : κ ⊕ Fin 1 → ModTwoSlice} {ε : κ ⊕ Fin 1 → ℝ}
    {G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
    {W : F.Ends (fun k => (N k).datum) ε}
    {W' : F'.Ends (fun k => (N k).datum) ε} (hM : IsCountingSpace I M ν)
    (hG : ∀ k, (N k).datum.IsUniformGroup (G k))
    (hN : ∀ k, IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) (N k).datum.Slice))ᶜ)
    (hW : HasFreeEnds W G (range Sum.inl)) (hi : IsSimpleLink (N (.inr 0)) (G (.inr 0)))
    (hεi : ε (.inr 0) = 1) (hp : T'.IsPositive T (.refl M))
    (hV : F'.toMetricBundle.IsCovered F.toMetricBundle (.refl M) V)
    (hmul : ∀ x p q, V x (p * q) = V x p * V x q)
    (hk : ∀ k, ∃ r, ∀ t y, r < ε (.inl k) * t →
      (W'.endAt (.inl k)).map (t, y) = (W.endAt (.inl k)).map (t, y) ∧
        V ((W'.endAt (.inl k)).map (t, y)) = .refl ℝ ℍ[ℝ])
    (hi' : ∀ r, ∃ r', ∀ t y, r' < ε (.inr 0) * t → ∃ s z, r < ε (.inr 0) * s ∧
      (W'.endAt (.inr 0)).map (t, y) = (W.endAt (.inr 0)).map (s, z)) :
    HaveHomotopicNumbers W W' G := by
  obtain ⟨N, K, rfl⟩ : ∃ N₁ K, N = outerSlice N₁ K := ⟨fun k => N (.inl k), N (.inr 0),
    funext (Sum.rec (fun _ => rfl) fun i => by rw [Subsingleton.elim i 0]; rfl)⟩
  obtain ⟨ε, rfl⟩ : ∃ ε₁, ε = Sum.elim ε₁ fun _ => 1 := ⟨fun k => ε (.inl k),
    funext (Sum.rec (fun _ => rfl) fun i => by rw [Subsingleton.elim i 0, hεi]; rfl)⟩
  obtain ⟨hK, hGK, hKs, s₀, hs₀⟩ := hi
  have : SimplyConnectedSpace (Cover (𝓡 3) K.datum.Slice) := hKs
  obtain ⟨G, rfl⟩ : ∃ G₁, G = outerGroups (fun _ => K.datum) G₁ := ⟨fun k => G (.inl k),
    funext (Sum.rec (fun _ => rfl) fun i => by
      obtain rfl := Subsingleton.elim i 0
      exact hGK)⟩
  obtain ⟨r, hr4, hk⟩ : ∃ r, 4 ≤ r ∧ ∀ k t y, r < ε k * t →
      (W'.endAt (.inl k)).map (t, y) = (W.endAt (.inl k)).map (t, y) ∧
        V ((W'.endAt (.inl k)).map (t, y)) = .refl ℝ ℍ[ℝ] := by
    choose r hr using hk
    obtain ⟨r', hr'⟩ := (Set.finite_range r).bddAbove
    exact ⟨max r' 4, le_max_right _ _, fun k t y h => hr k t y ((hr' (mem_range_self k)).trans_lt
      ((le_max_left _ _).trans_lt h))⟩
  have hr : 0 < r := four_pos.trans_le hr4
  obtain ⟨c, hc2, hc⟩ : ∃ c, 2 < c ∧ ∀ t y, c < t → ∃ s z, r + 2 < s ∧
      (W'.endAt (.inr 0)).map (t, y) = (W.endAt (.inr 0)).map (s, z) := by
    obtain ⟨c, hc⟩ := hi' (r + 2)
    refine ⟨max c 3, lt_max_of_lt_right (by norm_num), fun t y h => ?_⟩
    obtain ⟨s, z, hs, h1⟩ := hc t y (((le_max_left _ _).trans_lt h).trans_eq (one_mul t).symm)
    exact ⟨s, z, hs.trans_eq (one_mul s), h1⟩
  obtain ⟨T₁, F₁, W₁, V₁, h1, h2, h3, h4, h5⟩ :=
    W'.exists_lateEnd (.inr 0) (c := c) (two_pos.trans hc2).le
  have hm {k : κ} (t : ℝ) : ε k * (t + ε k * r) = ε k * t + r := by
    have h6 : ε k * ε k = 1 := W.sign_mul_self (.inl k)
    rw [mul_add, ← mul_assoc, h6, one_mul]
  have h6 (k : κ) (t : ℝ) (y) (ht : 0 < ε k * t) :
      ((W₁.late hr.le).endAt (.inl k)).map (t, y) = ((W'.late hr.le).endAt (.inl k)).map (t, y) ∧
        V₁ (((W₁.late hr.le).endAt (.inl k)).map (t, y)) = .refl ℝ ℍ[ℝ] :=
    have h7 := h4 (.inl k) Sum.inl_ne_inr (t + ε k * r) y
      ((hr4.trans (le_add_of_nonneg_left ht.le)).trans_eq (hm t).symm)
    ⟨h7.1, (congrArg V₁ h7.1).trans h7.2⟩
  have h7 (t : ℝ) (y) (ht : 0 < t) : ((W₁.late hr.le).endAt (.inr 0)).map (t, y) =
      (W'.endAt (.inr 0)).map (t + r + c, y) := by
    have h8 : 4 ≤ 1 * (t + 1 * r) := by linarith
    refine (h5 (t + 1 * r) y h8).1.trans (congrArg (fun t => (W'.endAt (.inr 0)).map (t, y)) ?_)
    show t + 1 * r + 1 * c = t + r + c
    rw [one_mul, one_mul]
  have hy (k : κ) := (N k).connectedSpace.toNonempty
  have hε (k : κ) (a : ℝ) : a < ε k * (ε k * (a + 1)) := by
    have h8 : ε k * ε k = 1 := W.sign_mul_self (.inl k)
    rw [← mul_assoc, h8, one_mul]
    exact lt_add_one a
  obtain ⟨y₀⟩ := K.connectedSpace.toNonempty
  have hW' : HasFreeEnds (N := outerSlice N K) W' (outerGroups (fun _ => K.datum) G)
      (range Sum.inl) := hW.of_map (j := .refl M) rfl rfl fun k => by
    rcases k with k | i
    · obtain ⟨y⟩ := hy k
      exact ⟨(ε k * (r + 1), y), (ε k * (r + 1), y), hr.trans (hε k r), hr.trans (hε k r),
        (hk k _ y (hε k r)).1⟩
    · obtain rfl := Subsingleton.elim i 0
      obtain ⟨s, z, hs, h8⟩ := hc (c + 1) y₀ (lt_add_one c)
      have h9 : 0 < 1 * (c + 1) := by linarith
      have h10 : 0 < 1 * s := by linarith
      exact ⟨(c + 1, y₀), (s, z), h9, h10, h8⟩
  have hW₁ : HasFreeEnds (N := outerSlice N K) W₁ (outerGroups (fun _ => K.datum) G)
      (range Sum.inl) := hW'.of_map (j := .refl M) rfl rfl fun k => by
    rcases k with k | i
    · obtain ⟨y⟩ := hy k
      exact ⟨(ε k * (4 + 1), y), (ε k * (4 + 1), y), four_pos.trans (hε k 4),
        four_pos.trans (hε k 4), (h4 (.inl k) Sum.inl_ne_inr _ y (hε k 4).le).1⟩
    · obtain rfl := Subsingleton.elim i 0
      have h8 : (4 : ℝ) ≤ 1 * 4 := by norm_num
      have h9 : 0 < 1 * (4 + 1 * c) := by linarith
      exact ⟨(4, y₀), (4 + 1 * c, y₀), four_pos.trans_le h8, h9, (h5 4 y₀ h8).1⟩
  have hA : HaveHomotopicNumbers (N := outerSlice N K) (ε := Sum.elim ε fun _ => 1) (W.late hr.le)
      (W₁.late hr.le) (outerGroups (fun _ => K.datum) G) := by
    refine haveHomotopicNumbers_of_lt (V := fun x => (V₁ x).trans (V x)) hM (fun k => hG (.inl k))
      (fun k => hN (.inl k)) hK hs₀ (hN (.inr 0)) (hW.late hr.le) (by simpa using h1.trans hp)
      (by simpa using h2.trans hV) (fun x p q => by simp [h3, hmul]) (fun k t y ht => ?_)
      fun t y ht => ?_
    · have h8 := h6 k t y ht
      have h9 := hk k (t + ε k * r) y ((lt_add_of_pos_left r ht).trans_eq (hm t).symm)
      exact ⟨h8.1.trans h9.1, congrArg₂ (fun u v => u.trans v) h8.2 ((congrArg V h8.1).trans h9.2)⟩
    · obtain ⟨s, z, hs, h8⟩ := hc (t + r + c) y (by linarith)
      refine ⟨s - 1 * r, z, by linarith, (h7 t y ht).trans (h8.trans ?_)⟩
      exact congrArg (fun s => (W.endAt (.inr 0)).map (s, z)) (sub_add_cancel s _).symm
  have hB : HaveHomotopicNumbers (N := outerSlice N K) (ε := Sum.elim ε fun _ => 1) (W'.late hr.le)
      (W₁.late hr.le) (outerGroups (fun _ => K.datum) G) :=
    haveHomotopicNumbers_of_lt hM (fun k => hG (.inl k)) (fun k => hN (.inl k)) hK hs₀ (hN (.inr 0))
      (hW'.late hr.le) h1 h2 h3 h6 fun t y ht => ⟨t + c, y, by linarith, (h7 t y ht).trans
        (congrArg (fun t => (W'.endAt (.inr 0)).map (t, y)) (by
          show t + r + c = t + c + 1 * r
          ring))⟩
  exact (hM.haveHomotopicNumbers_late hG hN hW hr.le).trans (hA.trans (hB.symm.trans
    (hM.haveHomotopicNumbers_late hG hN hW' hr.le).symm (hW'.exists_isCountDatum_late hG hr))
      (hW₁.exists_isCountDatum_late hG hr)) (hW.exists_isCountDatum_late hG hr)

/-- **One end over a link** may be exchanged. -/
theorem haveHomotopicNumbers_of_isSimpleLink {W : F.Ends (fun k => (N k).datum) ε}
    {W' : F'.Ends (fun k => (N k).datum) ε} {S : Set κ} (hM : IsCountingSpace I M ν)
    (hG : ∀ k, (N k).datum.IsUniformGroup (G k))
    (hN : ∀ k, IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) (N k).datum.Slice))ᶜ)
    (hW : HasFreeEnds W G S) {i : κ} (hiS : i ∉ S) (hi : IsSimpleLink (N i) (G i)) (hεi : ε i = 1)
    (hp : T'.IsPositive T (.refl M))
    (hV : F'.toMetricBundle.IsCovered F.toMetricBundle (.refl M) V)
    (hmul : ∀ x p q, V x (p * q) = V x p * V x q)
    (hk : ∀ k ≠ i, ∃ r, ∀ t y, r < ε k * t → (W'.endAt k).map (t, y) = (W.endAt k).map (t, y) ∧
      V ((W'.endAt k).map (t, y)) = .refl ℝ ℍ[ℝ])
    (hi' : ∀ r, ∃ r', ∀ t y, r' < ε i * t → ∃ s z, r < ε i * s ∧
      (W'.endAt i).map (t, y) = (W.endAt i).map (s, z)) : HaveHomotopicNumbers W W' G := by
  classical
  obtain ⟨κ', _, e, rfl⟩ : ∃ (κ' : Type) (_ : Fintype κ') (e : κ' ⊕ Fin 1 ≃ κ), e (.inr 0) = i :=
    ⟨{k // ¬k = i}, inferInstance, (Equiv.sumComm _ _).trans (((Equiv.ofUnique (Fin 1)
      {k // k = i}).sumCongr (.refl _)).trans (Equiv.sumCompl (· = i))), rfl⟩
  refine HaveHomotopicNumbers.of_comp e (haveHomotopicNumbers_of_inr (V := V) hM (fun k => hG (e k))
    (fun k => hN (e k)) (fun U hU hne => ?_) hi hεi hp hV hmul
      (fun k => hk _ (e.injective.ne Sum.inl_ne_inr)) hi')
  obtain ⟨k, hk, h⟩ := hW U hU hne
  obtain ⟨k | k, rfl⟩ := e.surjective k
  · exact ⟨_, ⟨k, rfl⟩, h⟩
  · exact (hiS (Subsingleton.elim k 0 ▸ hk)).elim

end IsCountingSpace

end ModTwoSlice

end FurtherProofs.Orbifold
