/-
Automorphisms of the halves of a four-orbifold with a long neck which agree on the neck.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.MatchedGlue
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.OuterLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedParts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.LocalAutomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Orbits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.StaticTurns

/-!
# Automorphisms on long necks

Automorphisms of the bundles over the halves of a long neck which do not depend on the time on the
neck and agree there are joined to one automorphism.  It carries glued connections to glued
connections.

## Main result

* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.exists_isTurn`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [I₁.Boundaryless] {L : Type*} [TopologicalSpace L] [OrbifoldSpace I₁ L] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*}
  [TopologicalSpace R] [OrbifoldSpace I₂ R] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4}
  {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {X : LongNeck T' s T'' s' T r}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {V' : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {V'' : R → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c : ℝ}

omit [I.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] in
/-- Points before the end of the neck lie on the left half. -/
private theorem exists_left_eq (X : LongNeck T' s T'' s' T r) {y : M} (hy : X.time y < r / 2) :
    ∃ x ∈ X.left.source, X.left x = y ∧ s x < 3 / 2 * r := by
  have h1 : y ∈ X.left.target := by
    rw [X.isNeckHalf_left.target_eq]
    exact hy.trans (by linarith [X.pos])
  have h2 := X.left.map_target h1
  have h3 := h2
  rw [X.isNeckHalf_left.source_eq] at h3
  have h4 := X.isNeckHalf_left.apply_eq _ h3
  rw [X.left.right_inv h1] at h4
  exact ⟨_, h2, X.left.right_inv h1, by linarith⟩

omit [J.Boundaryless] in
/-- Automorphisms of the halves which agree on the neck. -/
private theorem JoinsEnds.exists_mem_automorphisms (hX : X.JoinsEnds F W' W'')
    {u : ∀ k, (K k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hV' : V' ∈ F'.automorphisms) (hV'' : V'' ∈ F''.automorphisms)
    (hu : ∀ k t y, c < t → V' ((W'.endAt (.inl k)).map (t, y)) = u k y)
    (hu' : ∀ k t y, c < -t → V'' ((W''.endAt (.inl k)).map (t, y)) = u k y) (hc : 2 * c ≤ r) :
    ∃ U ∈ F.automorphisms, (∀ x, s x < 3 / 2 * r → U (X.left x) = V' x) ∧
      ∀ x, s' x < 3 / 2 * r → U (X.right x) = V'' x := by
  have hr := X.pos
  -- both automorphisms on the neck
  have key {x : L} (hx : r / 2 < s x) (hx' : s x < 3 / 2 * r) :
      V'' (X.right.symm (X.left x)) = V' x := by
    obtain ⟨k, t, y, -, rfl, h1, h2⟩ := hX.exists_map_eq (x := x) (by linarith) (by linarith)
    rw [h2, hu k t y (by linarith), hu' k _ y (by linarith)]
  let U (y : M) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    if X.time y < 0 then V' (X.left.symm y) else V'' (X.right.symm y)
  have hU (x : L) (hx : s x < 3 / 2 * r) : U (X.left x) = V' x := by
    have h1 := X.isNeckHalf_left.apply_eq x (by linarith)
    show (if X.time (X.left x) < 0 then _ else _) = _
    split_ifs with h2
    · rw [X.left_symm_left (by linarith)]
    · exact key (by linarith) hx
  have hU' (x : R) (hx : s' x < 3 / 2 * r) : U (X.right x) = V'' x := by
    have h0 : X.right.symm (X.right x) = x := X.swap.left_symm_left (by linarith)
    have h1 := X.isNeckHalf_right.apply_eq x (by linarith)
    show (if X.time (X.right x) < 0 then _ else _) = _
    split_ifs with h2
    · obtain ⟨z, hz, h3, h4⟩ := X.exists_left_eq (y := X.right x) (by linarith)
      have h5 := X.isNeckHalf_left.apply_eq z (by linarith)
      rw [h3] at h5
      rw [← h3, X.left.left_inv hz, ← key (by linarith) h4, h3, h0]
    · rw [h0]
  refine ⟨U, mem_automorphisms_iff.2 fun y => ?_, hU, hU'⟩
  rcases lt_or_ge (X.time y) (r / 2) with hy | hy
  · obtain ⟨x, hx, rfl, h1⟩ := X.exists_left_eq hy
    refine (isAutomorphismAt_comp_iff hX.isIdentification_left hx).1
      ((mem_automorphisms_iff.1 hV' x).congr_of_eventuallyEq ?_)
    filter_upwards [(isOpen_lt X.isNeckTime_left.contMDiff.continuous continuous_const).mem_nhds h1]
      with z hz using hU z hz
  · obtain ⟨x, hx, rfl, h1⟩ := X.swap.exists_left_eq (y := y) (by rw [swap_time]; linarith)
    refine (isAutomorphismAt_comp_iff hX.isIdentification_right hx).1
      ((mem_automorphisms_iff.1 hV'' x).congr_of_eventuallyEq ?_)
    filter_upwards [(isOpen_lt X.isNeckTime_right.contMDiff.continuous
      continuous_const).mem_nhds h1] with z hz using hU' z hz

variable {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} [T2Space M]
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {G' : ∀ k, Subgroup ((N' k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {b' : L → FormSpace} {b'' : R → FormSpace}
  {u' : ∀ k, (Sum.elim K N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {u'' : ∀ k, (Sum.elim K N' k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

omit [I₂.Boundaryless] in
/-- Connections on the left half. -/
private theorem weight_smul_carry (X : LongNeck T' s T'' s' T r)
    (hX : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left) {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {b : M → FormSpace} (h : F.IsTurn F U b) (h' : F'.IsTurn F' V' b')
    (hU : ∀ x, s x < 3 / 2 * r → U (X.left x) = V' x) (A : L → FormSpace) (y : M) :
    X.weight y • h.carry (A ∘ X.left.symm) y = X.weight y • h'.carry A (X.left.symm y) := by
  rcases lt_or_ge (X.time y) (r / 2) with hy | hy
  · obtain ⟨x, hx, rfl, h1⟩ := X.exists_left_eq hy
    have h2 := h.carry_comp hX h' hx (by
      filter_upwards [(isOpen_lt X.isNeckTime_left.contMDiff.continuous
        continuous_const).mem_nhds h1] with z hz using hU z hz) (A ∘ X.left.symm)
    rw [X.left.left_inv hx, h2]
    exact congrArg (fun v => X.weight (X.left x) • (InstantonKnot.formMap 1 _ v + b' x))
      (congrArg A (X.left.left_inv hx))
  · rw [X.weight_eq_zero hy, zero_smul, zero_smul]

/-- **Automorphisms of the halves which agree on the neck** are joined to one automorphism, which
carries glued connections to glued connections. -/
theorem JoinsEnds.exists_isTurn (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W)
    (h' : F'.IsTurn F' V' b') (h'' : F''.IsTurn F'' V'' b'')
    (hV' : ∀ k, ∀ p : ℝ × (Sum.elim K N k).Slice, c < Sum.elim (fun _ => 1) ε k * p.1 →
      V' ((W'.endAt k).map p) = u' k p.2)
    (hV'' : ∀ k, ∀ p : ℝ × (Sum.elim K N' k).Slice, c < Sum.elim (fun _ => -1) ε' k * p.1 →
      V'' ((W''.endAt k).map p) = u'' k p.2)
    (hu : ∀ k, u' (.inl k) = u'' (.inl k)) (hG : ∀ k, u' (.inr k) ∈ G k)
    (hG' : ∀ k, u'' (.inr k) ∈ G' k) (hr : 2 * c ≤ r) :
    ∃ U ∈ W.symmetries (Sum.rec G G'), ∃ b, ∃ h : F.IsTurn F U b, ∀ A B,
      h.carry (X.glue A B) = X.glue (h'.carry A) (h''.carry B) := by
  have h1 (k : η) (t : ℝ) (y : (K k).Slice) (ht : c < t) :
      V' ((W'.endAt (.inl k)).map (t, y)) = u' (.inl k) y :=
    hV' (.inl k) (t, y) (ht.trans_eq (one_mul t).symm)
  have h2 (k : η) (t : ℝ) (y : (K k).Slice) (ht : c < -t) :
      V'' ((W''.endAt (.inl k)).map (t, y)) = u' (.inl k) y :=
    (hV'' (.inl k) (t, y) (ht.trans_eq (neg_one_mul t).symm)).trans (congrFun (hu k) y).symm
  obtain ⟨U, ⟨b, hb⟩, hl, hl'⟩ := hX.exists_mem_automorphisms ⟨b', h'.isBundleMap⟩
    ⟨b'', h''.isBundleMap⟩ h1 h2 hr
  have hr0 := X.pos
  -- the outer ends
  have h3 (k : κ) (t : ℝ) (y : (N k).Slice) (ht : max c 0 < ε k * t) :
      U ((W.endAt (.inl k)).map (t, y)) = u' (.inr k) y := by
    have h3 : 0 < ε k * t := (le_max_right c 0).trans_lt ht
    exact (congrArg U (hW.apply_left k (t, y) h3)).trans ((hl _
      ((neckTime_outer hX.isEndTime_left h3).trans_lt (by linarith))).trans
        (hV' (.inr k) (t, y) ((le_max_left c 0).trans_lt ht)))
  have h4 (k : κ') (t : ℝ) (y : (N' k).Slice) (ht : max c 0 < ε' k * t) :
      U ((W.endAt (.inr k)).map (t, y)) = u'' (.inr k) y := by
    have h3 : 0 < ε' k * t := (le_max_right c 0).trans_lt ht
    exact (congrArg U (hW.apply_right k (t, y) h3)).trans ((hl' _
      ((neckTime_outer hX.isEndTime_right h3).trans_lt (by linarith))).trans
        (hV'' (.inr k) (t, y) ((le_max_left c 0).trans_lt ht)))
  have h : F.IsTurn F U b := W.isTurn hb (R := max c 0) (Sum.rec
    (fun k y => ⟨_, fun t ht => h3 k t y ht⟩) fun k y => ⟨_, fun t ht => h4 k t y ht⟩)
  have hG₁ (k : κ) (t : ℝ) (ht : max c 0 < ε k * t) :
      (fun y : (N k).Slice => U ((W.endAt (.inl k)).map (t, y))) ∈ G k :=
    (funext fun y => h3 k t y ht : _ = u' (.inr k)) ▸ hG k
  have hG₂ (k : κ') (t : ℝ) (ht : max c 0 < ε' k * t) :
      (fun y : (N' k).Slice => U ((W.endAt (.inr k)).map (t, y))) ∈ G' k :=
    (funext fun y => h4 k t y ht : _ = u'' (.inr k)) ▸ hG' k
  refine ⟨U, ⟨⟨b, hb⟩, max c 0, Sum.rec hG₁ hG₂⟩, b, h, fun A B => funext fun y => ?_⟩
  have h5 : h.carry (X.glue A B) y = X.weight y • h.carry (A ∘ X.left.symm) y +
      X.swap.weight y • h.carry (B ∘ X.right.symm) y := by
    simp only [IsTurn.carry_apply, glue, map_add, map_smul, smul_add, Function.comp_apply]
    rw [add_add_add_comm, ← add_smul, X.weight_add, one_smul]
  exact h5.trans (congrArg₂ _ (X.weight_smul_carry hX.isIdentification_left h h' hl A y)
    (X.swap.weight_smul_carry hX.isIdentification_right h h'' hl' B y))

end FurtherProofs.Orbifold.LongNeck
