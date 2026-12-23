/-
Automorphisms which commute with data that are joined in a long neck.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.JoinedWithin
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.RestrictedAutomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedParts

/-!
# Joined data and automorphisms

On the halves of a long neck a metric and a perturbation are given, and automorphisms commute with
the perturbation.  Then they commute with the joined perturbation.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.stretch`: automorphisms and other metrics.
* `FurtherProofs.Orbifold.LongNeck.IsJoinedAt.keeps`: **joined data commute with automorphisms**.
* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.mem_commutingData`,
  `FurtherProofs.Orbifold.LongNeck.JoinsEnds.IsJoinedAt.mem_commutingData`: glued data, and data
  which are joined in a longer neck.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open FurtherProofs.PropertyP (FormSpace lateTime_nonpos)
open FurtherProofs.InstantonKnot (Slab formMap)

noncomputable section

namespace FurtherProofs.Orbifold

section Stretch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {G : T.Stretch} {C : Set M}

/-- **Automorphisms** in the frames of a metric which is the same off a compact set. -/
theorem QuaternionBundle.IsTurn.stretch (h : F.IsTurn F U b) (hC : IsCompact C)
    (hG : ∀ x ∉ C, G.toFun x = 1) :
    (F.stretch G).IsTurn (F.stretch G) U (G.components b) where
  isBundleMap := h.isBundleMap.stretch G G fun _ _ => (mul_one _).trans (one_mul _).symm
  exists_norm_le := by
    obtain ⟨B, hB⟩ := h.exists_norm_le
    obtain ⟨D, hD⟩ := G.exists_enorm_components_le ℍ[ℝ] hC hG
    refine ⟨D * B, fun x => ?_⟩
    have h1 := hD b x
    rw [enorm_eq_nnnorm, enorm_eq_nnnorm] at h1
    have h2 : ‖G.components b x‖ ≤ D * ‖b x‖ := by exact_mod_cast h1
    exact h2.trans (mul_le_mul_of_nonneg_left (hB x) D.2)

/-- Connections in the frames of another metric. -/
theorem QuaternionBundle.IsTurn.stretch_carry (h : F.IsTurn F U b) (hC : IsCompact C)
    (hG : ∀ x ∉ C, G.toFun x = 1) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    (h.stretch hC hG).carry (G.components A) = G.components (h.carry A) :=
  funext fun _ => (IsBundleMap.components_eq (j := .refl M) (B := fun _ => 1) (R := fun _ => 1)
    ((mul_one _).trans (one_mul _).symm) A).symm

end Stretch

namespace LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] [T2Space L] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂]
  [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [I₂.Boundaryless] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R] [MeasurableSpace R]
  [BorelSpace R] [T2Space R] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4}
  {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {X : LongNeck T' s T'' s' T r}
  {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → FormSpace}

omit [I₂.Boundaryless] [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R] [BorelSpace R]
  [T2Space R] in
/-- The data up to the middle of the neck. -/
private theorem IsHalfAt.term_carry {Λ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] {c : ℝ} {P : Family F Λ} {l : Λ} {P' : Family F' Λ'}
    {l' : Λ'} (hP : X.IsHalfAt c P l P' l') (hc : c < r)
    (hX : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left) (h : F.IsTurn F U b)
    {V : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b' : L → FormSpace} (h' : F'.IsTurn F' V b')
    (hV : ∀ x, s x < 3 / 2 * r → V x = U (X.left x)) (hk : h'.Keeps (P'.term l'))
    {A : M → FormSpace} (hA : F.IsConnection A) {y : M} (hy : X.time y ≤ 0) :
    P.term l (h.carry A) y = formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (P.term l A y) := by
  have hr := X.pos
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ X.left.source, X.left x = y := by
    have h1 : y ∈ X.left.target := X.isNeckHalf_left.target_eq.superset (hy.trans_lt X.pos)
    exact ⟨_, X.left.map_target h1, X.left.right_inv h1⟩
  have hxr : s x ≤ r := by
    rw [X.isNeckHalf_left.apply_eq x (X.isNeckHalf_left.source_eq.le hx)] at hy
    linarith
  obtain ⟨A', hA', hAA'⟩ := exists_isConnection hX hA (c := r) (by linarith)
  have h1 (z : L) (hz : max c (s z) = max c (s x)) : s z ≤ r :=
    (le_max_right _ _).trans (hz.trans_le (max_le hc.le hxr))
  rw [hP.term_eq (h.isConnection_carry.2 hA) (h'.isConnection_carry.2 hA') (by linarith)
    fun z hz => ?_, hk A' hA' x, hP.term_eq hA hA' (by linarith) fun z hz => hAA' z (h1 z hz),
    hV x (by linarith)]
  have h2 := h1 z hz
  rw [h.carry_comp hX h' (X.isNeckHalf_left.source_eq.superset (show s z < 2 * r by
    linarith)) ?_ A, h'.carry_apply, h'.carry_apply, Function.comp_apply, hAA' z h2]
  filter_upwards [(isOpen_lt X.isNeckTime_left.contMDiff.continuous
    (continuous_const (y := 3 / 2 * r))).mem_nhds (show s z < 3 / 2 * r by linarith)] with w hw
  exact (hV w hw).symm

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {GK : ∀ k, Subgroup ((K k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {G' : ∀ k, Subgroup ((N' k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}

/-- **Joined data commute with an automorphism** if the data on the halves commute with all
automorphisms whose slices are in the same groups. -/
theorem IsJoinedAt.keeps {Λ Λ' Λ'' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ'']
    {P : Family F Λ} {l : Λ} {P' : Family F' Λ'} {l' : Λ'} {P'' : Family F'' Λ''} {l'' : Λ''}
    (hP : X.IsJoinedAt P l P' l' P'' l'') (hX : X.JoinsEnds F W' W'')
    (hW : X.HasOuterEnds W' W'' W) (hU : U ∈ W.symmetries (Sum.rec G G')) (h : F.IsTurn F U b)
    (hK : ∀ k, (K k).bundle.innerAutomorphisms ≤ GK k)
    (hGK : ∀ k, ∃ t ∈ Ioo 0 (2 * r + 3),
      (fun y : (K k).Slice => U (X.left ((W'.endAt (.inl k)).map (t, y)))) ∈ GK k)
    (h' : (P'.metric l', P'.term l') ∈ F'.commutingData (W'.symmetries (Sum.rec GK G)))
    (h'' : (P''.metric l'', P''.term l'') ∈ F''.commutingData (W''.symmetries (Sum.rec GK G'))) :
    h.Keeps (P.term l) := by
  obtain ⟨⟨V, hV, b', hb', hV'⟩, V', hVr, b'', hb'', hVr'⟩ := hX.exists_halves hW hU h hK hGK
  obtain ⟨c, -, hc, h2, h3⟩ := hP
  intro A hA y
  rcases le_total (X.time y) 0 with hy | hy
  · exact h2.term_carry hc hX.isIdentification_left h hb' hV' (h' V hV b' hb') hA hy
  · exact h3.term_carry (X := X.swap) hc hX.isIdentification_right h hb'' hVr'
      (h'' V' hVr b'' hb'') hA (neg_nonpos.2 hy)

/-- **Glued data commute with automorphisms** if the data on the halves do. -/
theorem JoinsEnds.mem_commutingData {P : Family F (Unit × Unit)} {P' : Family F' Unit}
    {P'' : Family F'' Unit} (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W)
    (hP : X.IsGluedProblem (P.problem fun _ _ => ((), ())) (P'.problem fun _ _ => ())
      (P''.problem fun _ _ => ())) (hGK : ∀ k, (K k).bundle.innerAutomorphisms ≤ GK k)
    (hUK : ∀ U ∈ W.symmetries (Sum.rec G G'), ∀ k, ∀ t ∈ Ioo 0 (2 * r),
      (fun y => U (X.left ((W'.endAt (.inl k)).map (t, y)))) ∈ GK k)
    (h' : (P'.metric (), P'.term ()) ∈ F'.commutingData (W'.symmetries (Sum.rec GK G)))
    (h'' : (P''.metric (), P''.term ()) ∈ F''.commutingData (W''.symmetries (Sum.rec GK G'))) :
    (P.metric ((), ()), P.term ((), ())) ∈ F.commutingData (W.symmetries (Sum.rec G G')) :=
  fun U hU b h => by
    have hr := X.pos
    have hP' : X.IsJoinedAt P ((), ()) P' () P'' () := ⟨0, le_rfl, hr,
      ⟨fun hx => hP.left.metric_eq _ (by linarith), fun hA hA' hx =>
        hP.left.term_eq _ hA hA' (by linarith)⟩,
      ⟨fun hx => hP.right.metric_eq _ (by linarith), fun hA hA' hx =>
        hP.right.term_eq _ hA hA' (by linarith)⟩⟩
    exact hP'.keeps hX hW hU h hGK (fun k => ⟨r, ⟨hr, by linarith⟩, hUK U hU k r ⟨hr, by linarith⟩⟩)
      h' h''

/-- **Data joined in a longer neck commute with automorphisms** if the data on both halves do. -/
theorem JoinsEnds.IsJoinedAt.mem_commutingData {E' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ κ' : Type}
    {K : SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
    {W' : F'.Ends (Sum.elim (fun _ : Fin 1 => K) N) (Sum.elim (fun _ => 1) ε)}
    {W'' : F''.Ends (Sum.elim (fun _ : Fin 1 => K) N') (Sum.elim (fun _ => -1) ε')}
    {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {Q' : Family F' Unit} {Q'' : Family F'' Unit}
    {GK : Subgroup (K.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
    {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
    {G' : ∀ k, Subgroup ((N' k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {hX : X.JoinsEnds F W' W''}
    {hW : X.HasOuterEnds W' W'' W} {S : Slab r} {a : ℝ} {ha : 0 ≤ a} {P : Family F Unit}
    (hP : hX.IsJoinedAt hW S ha P () Q' () Q'' ()) (hGK : K.bundle.innerAutomorphisms ≤ GK)
    (hUK : ∀ U ∈ W.symmetries (Sum.rec G G'), ∀ t ∈ Ioo 0 (2 * r),
      (fun y => U (X.left ((W'.endAt (.inl 0)).map (t, y)))) ∈ GK)
    (hQ' : (Q'.metric (), Q'.term ()) ∈ F'.commutingData (W'.symmetries (Sum.rec (fun _ => GK) G)))
    (hQ'' : (Q''.metric (), Q''.term ()) ∈
      F''.commutingData (W''.symmetries (Sum.rec (fun _ => GK) G'))) :
    (P.metric (), P.term ()) ∈ F.commutingData (W.symmetries (Sum.rec G G')) := fun U hU b h => by
  have hr := X.pos
  have hC := W.isEndSystem.isCompact_le 0
  have hG (x) (hx : x ∉ {x | W.time x ≤ 0}) : (X.longer S a).toFun x = 1 :=
    hX.longer_eq_one_of_time_pos S ha hW x (not_le.1 hx)
  have hU₁ : U ∈ (hX.longerEnds hW S ha).symmetries (Sum.rec G G') := by
    obtain ⟨-, R₀, hR₀⟩ := hU
    refine ⟨⟨_, (h.stretch hC hG).isBundleMap⟩, R₀, fun k t ht => ?_⟩
    have h2 (y : (Sum.elim N N' k).Slice) : (t, y) = (t + Sum.elim ε ε' k * 0, y) :=
      Prod.ext (by simp) rfl
    exact (funext fun y => congrArg (fun p => U ((W.endAt k).map p)) (h2 y) : _ = _) ▸ hR₀ k t ht
  intro A hA y
  have h2 := hP.keeps (GK := fun _ => GK) (hX.joinsEnds_lengthened S ha)
    (hX.hasOuterEnds_lengthened S ha hW) hU₁ (h.stretch hC hG) (fun _ => hGK) (fun k => by
      obtain rfl := Subsingleton.elim 0 k
      have h3 : 0 < min 1 r := lt_min one_pos hr
      refine ⟨min 1 r, ⟨h3, by linarith [min_le_right 1 r]⟩, ?_⟩
      refine (funext fun y => congrArg (fun x => U (X.left x)) (moveEnds_of_neg W'.disjoint_inl _
        hX.isEndTime_left ?_).symm : _ = _) ▸ hUK U hU _ ⟨h3, by linarith [min_le_right 1 r]⟩
      refine (hX.isEndTime_left.apply_map 0 (min 1 r, y) (((W'.endAt (.inl 0)).mem_source_map _).2
        (h3.trans_eq (one_mul _).symm))).trans_le (lateTime_nonpos ?_)
      show 1 * min 1 r - 1 ≤ 2
      linarith [min_le_left 1 r]) hQ' hQ'' _ ((F.isConnection_components (X.longer S a)).2 hA) y
  rwa [h.stretch_carry hC hG, Family.term_stretch, Family.term_stretch] at h2

end LongNeck

end FurtherProofs.Orbifold
