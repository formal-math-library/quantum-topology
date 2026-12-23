/-
The number of solutions on a composite as a number of pairs of solutions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.CommonWeight
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.SmallWeights
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CorrespondingPairs
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.JoinedOrbits
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.JoinedWeights
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.CarriedComparison
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.NeckGroups
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ReindexedEnds

/-!
# Solutions on a composite

A four-orbifold with ends may consist of two parts with a neck between them.  Regular data on it and
on the two parts have the same numbers of solutions modulo automorphisms, up to a boundary: those on
the parts are counted in pairs with the same limit on the neck.

## Main result

* `FurtherProofs.Orbifold.ModTwoSlice.exists_orbitBoundary_eq_orbitPairs`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (Slab)

noncomputable section

namespace FurtherProofs.Orbifold

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {T T₁ : MetricFrame I M 4} {F : QuaternionBundle T} {F₁ : QuaternionBundle T₁} {W : F.Ends N ε}
  {W₁ : F₁.Ends N ε}

/-- Bundles which agree and have the same ends are equivalent. -/
private theorem QuaternionBundle.isEquivalence_of_endAt_eq
    (h : F₁.toMetricBundle.AgreesAlong F.toMetricBundle (.refl M)) (hW : ∀ k p, 0 < ε k * p.1 →
      (W₁.endAt k).map p = (W.endAt k).map p) :
    F₁.IsEquivalence F (.refl M) (fun _ => .refl ℝ ℍ[ℝ]) {x | W₁.time x ≤ 0} where
  source_eq := rfl
  target_eq := rfl
  isPositive := h.isPositive
  isCovered := h.isCovered
  map_mul _ _ _ := rfl
  isCompact := W₁.isEndSystem.isCompact_le 0
  isIdentification := by
    have hc : IsOpen {x | W₁.time x ≤ 0}ᶜ :=
      (isClosed_le W₁.isEndSystem.contMDiff.continuous continuous_const).isOpen_compl
    refine .of_forall_exists fun x hx => ?_
    have hx' : 0 < W₁.time x := by
      have h1 : x ∈ interior {x | W₁.time x ≤ 0}ᶜ := hx.2
      exact not_le.1 (interior_subset h1)
    obtain ⟨k, p, hp, rfl⟩ : ∃ k, ∃ p : ℝ × (N k).Slice, p ∈ (W₁.endAt k).map.source ∧
        (W₁.endAt k).map p = x := W₁.isEndSystem.exists_map_eq hx'
    have hp0 : 0 < ε k * p.1 := ((W₁.endAt k).mem_source_map p).1 hp
    refine ⟨(W₁.endAt k).map.symm.trans (W.endAt k).map,
      (W₁.endAt k).isIdentification.symm.trans (W.endAt k).isIdentification, ⟨?_, ?_⟩, ?_⟩
    · exact (W₁.endAt k).map.map_source hp
    · show (W₁.endAt k).map.symm _ ∈ (W.endAt k).map.source
      rw [(W₁.endAt k).map.left_inv hp]
      exact ((W.endAt k).mem_source_map p).2 hp0
    · filter_upwards [(W₁.endAt k).map.open_target.mem_nhds ((W₁.endAt k).map.map_source hp)]
        with y hy
      show y = (W.endAt k).map ((W₁.endAt k).map.symm y)
      rw [← hW k _ (((W₁.endAt k).mem_source_map _).1 ((W₁.endAt k).map.map_target hy)),
        (W₁.endAt k).map.right_inv hy]
  lift_eq _ := rfl

/-- The automorphisms of bundles which agree and have the same ends. -/
private theorem QuaternionBundle.Ends.mem_symmetries_of_endAt_eq [I.Boundaryless]
    (h : F.toMetricBundle.AgreesAlong F₁.toMetricBundle (.refl M)) (hW : ∀ k p, 0 < ε k * p.1 →
      (W₁.endAt k).map p = (W.endAt k).map p)
    {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : U ∈ W₁.symmetries G) : U ∈ W.symmetries G := by
  obtain ⟨hU, R, hR⟩ := hU
  refine ⟨QuaternionBundle.conj_mem_automorphisms h.isCovered rfl (fun _ _ _ => rfl) hU, max R 0,
    fun k t ht => ?_⟩
  have h1 := hR k t ((le_max_left _ _).trans_lt ht)
  rwa [funext fun y => congrArg U (hW k (t, y) ((le_max_right _ _).trans_lt ht))] at h1

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ κ' : Type}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {N' : κ' → SliceDatum J} {ε' : κ' → ℝ} {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {W : F.Ends N ε} {W' : F.Ends N' ε'} {e : κ' ≃ κ}

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [J.Boundaryless] in
/-- **Sliced data** for the ends in another order. -/
theorem QuaternionBundle.Ends.IsReindexed.mem_slicedData (h : W'.IsReindexed W e) {R : ℝ}
    {z : T.Stretch × ((M → FormSpace) → M → FormSpace)} (hz : z ∈ W.slicedData R) :
    z ∈ W'.slicedData R := by
  refine h.elim (motive := fun W' => z ∈ W'.slicedData R) ?_
  obtain ⟨r, r', hr, hrr', hr', η, Ω, t, N', J', h1, h2⟩ := hz
  exact ⟨r, r', hr, hrr', hr', η, Ω, t, N', J',
    ⟨h1.toIsProductSystem, h1.eq_one, h1.mem, fun k => h1.exists_eq (e k)⟩, h2⟩

omit [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [T2Space M] [MeasurableSpace M]
  [BorelSpace M] [J.Boundaryless] in
/-- **Late terms** for the ends in another order. -/
theorem QuaternionBundle.Ends.IsReindexed.isLate (h : W'.IsReindexed W e) {R : ℝ}
    {q : (M → FormSpace) → M → FormSpace} (hq : W.IsLate q R) : W'.IsLate q R :=
  h.elim (motive := fun W' => W'.IsLate q R) ⟨hq.eq_zero, fun k => hq.eq_of_slice (e k)⟩

/-- **Regular data** for the ends in another order. -/
theorem QuaternionBundle.Ends.IsReindexed.isRegularBelow (h : W'.IsReindexed W e) {Λ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {C : Set M} {K : Set Λ} {k : ℤ}
    (hP : P.IsRegularBelow W C K k) : P.IsRegularBelow W' C K k := by
  refine h.elim (motive := fun W' => P.IsRegularBelow W' C K k)
    ⟨hP.isClosed, hP.mem, hP.isWithin, fun h' x => ?_⟩
  have h1 : (h'.ends (W.comp e) hP.mem).IsReindexed (h'.ends W hP.mem) e :=
    ⟨fun _ => rfl, fun _ => rfl, rfl, fun _ => .rfl⟩
  exact h1.withLimits_eq (h1.heq_limits x) ▸ hP.isRegularTo h' (h1.limits x)

end

namespace ModTwoSlice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {E₁ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*}
  [TopologicalSpace L] [OrbifoldSpace I₁ L] [T2Space L] [SigmaCompactSpace L] [MeasurableSpace L]
  [BorelSpace L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [OrbifoldSpace I₂ R] [T2Space R] [SigmaCompactSpace R] [MeasurableSpace R] [BorelSpace R]
  {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {κ κ' : Type}
  [Fintype κ] [Fintype κ'] {N : κ ⊕ κ' → ModTwoSlice} {K : ModTwoSlice} {ε : κ ⊕ κ' → ℝ}
  {G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {GK Z : Subgroup (K.datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {W : F.Ends (fun k => (N k).datum) ε}
  {W' : F'.Ends (Sum.elim (fun _ : Fin 1 => K.datum) fun k => (N (.inl k)).datum)
    (Sum.elim (fun _ => 1) fun k => ε (.inl k))}
  {W'' : F''.Ends (Sum.elim (fun _ : Fin 1 => K.datum) fun k => (N (.inr k)).datum)
    (Sum.elim (fun _ => -1) fun k => ε (.inr k))}
  {a : OpenPartialHomeomorph L M} {a' : OpenPartialHomeomorph R M}
  {c : Fin 1 → OpenPartialHomeomorph (ℝ × K.datum.Slice) M} {C : Set M} {C' : Set L} {C'' : Set R}
  {ν ν' ν'' : ℕ} {R₀ : ℝ}

/-- **The number of solutions on a composite** is homotopic to the number of pairs of solutions on
the two parts. -/
theorem exists_orbitBoundary_eq_orbitPairs (h : IsJoin F W' W'' a a' c)
    (hWa : ∀ k t y, 0 < ε (.inl k) * t →
      (W.endAt (.inl k)).map (t, y) = a ((W'.endAt (.inr k)).map (t, y)))
    (hWa' : ∀ k t y, 0 < ε (.inr k) * t →
      (W.endAt (.inr k)).map (t, y) = a' ((W''.endAt (.inr k)).map (t, y)))
    (hν : 1 < ν) (hν' : 0 < ν') (hν'' : 0 < ν'') (hM : HasIndexStep ν I M)
    (hL : HasIndexStep ν' I₁ L) (hR : HasIndexStep ν'' I₂ R) (hMs : OrbifoldSpace.IsSharp I M)
    (hLs : OrbifoldSpace.IsSharp I₁ L) (hRs : OrbifoldSpace.IsSharp I₂ R)
    (hMc : ∀ x : M, HasSignChart 4 I x) (hLc : ∀ x : L, HasSignChart 4 I₁ x)
    (hRc : ∀ x : R, HasSignChart 4 I₂ x) (hMi : ∀ x : M, ¬IsClopenOnStrata I {x})
    (hLi : ∀ x : L, ¬IsClopenOnStrata I₁ {x}) (hRi : ∀ x : R, ¬IsClopenOnStrata I₂ {x})
    (hMe : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ k, (N k).datum.IsSymmetryGroup (G k) ∧
      (N k).datum.IsDetected (G k) ∧ ∃ p, 0 < ε k * p.1 ∧ (W.endAt k).map p ∈ U)
    (hLe : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hRe : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
    (hMC : ∀ U, IsClopenOnStrata I U → (U ∩ C).Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hLC : ∀ U, IsClopenOnStrata I₁ U → (U ∩ C').Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hRC : ∀ U, IsClopenOnStrata I₂ U → (U ∩ C'').Nonempty → ∃ y ∈ U, 0 < W''.time y)
    (hG : ∀ k, (N k).datum.IsUniformGroup (G k)) (hN : ∀ k, IsSlight (𝓡 3)
      (OrbifoldSpace.regular : Set (OrbifoldSpace.Cover (𝓡 3) (N k).datum.Slice))ᶜ)
    (hGK : K.datum.IsUniformGroup GK) (hZ : K.datum.IsStabilizer GK Z)
    (hU : ∀ U ∈ W.symmetries G,
      (fun x => U (a x)) ∈ W'.symmetries (Sum.rec (fun _ => GK) fun k => G (.inl k)))
    {B : Set K.datum.Slice}
    (hCB : ∀ φ ∈ neckSlices W' W'' a a' (fun k => c k) 0, φ ⁻¹' C = B) (hR₀ : 0 < R₀)
    {P : Family F Unit} (hP : IsRegularDatum P W G C) (hP1 : P.metric () = 1)
    (hPR : P.IsWithin {x | R₀ ≤ W.time x}) (hPl : W.IsLate (P.term ()) R₀)
    {Q' : Family F' Unit} (hQ' : Q'.IsCylindrical W') (hQ'1 : Q'.metric () = 1)
    (hQ'R : Q'.IsWithin {x | R₀ ≤ W'.time x}) (hQ'l : W'.IsLate (Q'.term ()) R₀)
    (hQ'C : Q'.IsWithin (a ⁻¹' C)) (hQ'G : (Q'.metric (), Q'.term ()) ∈
      F'.commutingData (W'.symmetries (Sum.rec (fun _ => GK) fun k => G (.inl k))))
    (hQ'r : Q'.IsRegularBelow W' C' univ 0)
    {Q'' : Family F'' Unit} (hQ'' : Q''.IsCylindrical W'') (hQ''1 : Q''.metric () = 1)
    (hQ''R : Q''.IsWithin {x | R₀ ≤ W''.time x}) (hQ''l : W''.IsLate (Q''.term ()) R₀)
    (hQ''C : Q''.IsWithin (a' ⁻¹' C)) (hQ''G : (Q''.metric (), Q''.term ()) ∈
      F''.commutingData (W''.symmetries (Sum.rec (fun _ => GK) fun k => G (.inr k))))
    (hQ''r : Q''.IsRegularBelow W'' C'' univ 0)
    (hQZ : Q''.LiftsStabilizers W'' (Sum.rec (fun _ => GK) fun k => G (.inr k)) (.inl 0) Z) :
    ∃ f, ∀ s, (F.orbitNumber (W.symmetries G) (P.problem fun _ _ => ())
          {z | z.2 ∈ W.withOrbits G s} 1 : ZMod 2) +
        (LongNeck.orbitPairs W' W'' Q' Q'' GK (fun k => G (.inl k)) (fun k => G (.inr k))
          (fun k => s (.inl k)) fun k => s (.inr k)).ncard = orbitBoundary G ε f s := by
  have hKc : ConnectedSpace K.datum.Slice := K.isMorse.connectedSpace
  obtain ⟨y₀⟩ := hKc.toNonempty
  have : Nonempty L := ⟨(W'.endAt (.inl 0)).map (1, y₀)⟩
  have : Nonempty R := ⟨(W''.endAt (.inl 0)).map (-1, y₀)⟩
  -- the long neck
  obtain ⟨s, hs⟩ := W'.isEndSystem.exists_isEndTime (.inl : Fin 1 → Fin 1 ⊕ κ)
  obtain ⟨s', hs'⟩ := W''.isEndSystem.exists_isEndTime (.inl : Fin 1 → Fin 1 ⊕ κ')
  obtain ⟨T₁, F₁, X, hX, hF, hXa⟩ := h.exists_joinsEnds hs hs' one_pos
  obtain ⟨W₁, hW₁⟩ := hX.exists_hasOuterEnds
  let S : Slab 1 := ⟨0, 2, le_rfl, two_pos, by norm_num⟩
  have hW (k) (p : ℝ × _) (hp : 0 < ε (.inl k) * p.1) :
      (W₁.endAt (.inl k)).map p = (W.endAt (.inl k)).map p :=
    (hXa.map_inl hW₁ hp).trans (hWa k p.1 p.2 hp).symm
  have hW' (k) (p : ℝ × _) (hp : 0 < ε (.inr k) * p.1) :
      (W₁.endAt (.inr k)).map p = (W.endAt (.inr k)).map p :=
    (hXa.map_inr hW₁ hp).trans (hWa' k p.1 p.2 hp).symm
  obtain ⟨W₂, hW₂⟩ := W₁.exists_isReindexed (.refl _) (N' := fun k => (N k).datum) (ε' := ε)
    (Sum.rec (fun _ => rfl) fun _ => rfl) (Sum.rec (fun _ => rfl) fun _ => rfl)
  have hW₂' (k) (p : ℝ × (N k).datum.Slice) (hp : 0 < ε k * p.1) :
      (W₂.endAt k).map p = (W.endAt k).map p := by
    have h1 := hW₂.endAt_heq k
    rcases k with k | k
    · exact (congrArg (fun e => e.map p) (eq_of_heq h1)).trans (hW k p hp)
    · exact (congrArg (fun e => e.map p) (eq_of_heq h1)).trans (hW' k p hp)
  let N₁ : κ ⊕ κ' → SliceDatum (𝓡 3) :=
    Sum.elim (fun k => (N (.inl k)).datum) fun k => (N (.inr k)).datum
  let G₁ : ∀ k, Subgroup ((N₁ k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :=
    Sum.rec (fun k => G (.inl k)) fun k => G (.inr k)
  have hG₁ (k) : HEq (G k) (G₁ k) := by
    rcases k with k | k <;> rfl
  have hsym : W₂.symmetries G = W₁.symmetries G₁ := hW₂.symmetries_eq hG₁
  have hUK (U) (hU' : U ∈ W₁.symmetries G₁) (t : ℝ) (ht : t ∈ Ioo 0 (2 * (1 : ℝ))) :
      (fun y => U (X.left ((W'.endAt (.inl 0)).map (t, y)))) ∈ GK := by
    have h1 : U ∈ W.symmetries G := QuaternionBundle.Ends.mem_symmetries_of_endAt_eq hF hW₂'
      (hsym.symm ▸ hU')
    refine h.comp_mem_of_mem_neckSlices (k := 0) hGK.innerAutomorphisms_le h1.1 (hU U h1)
      (hXa.left_mem (y := y₀) ht.1 ?_)
    refine X.isNeckHalf_left.source_eq.superset ?_
    have h2 : s ((W'.endAt (.inl 0)).map (t, y₀)) = PropertyP.lateTime (t - 1) :=
      (hs.apply_map 0 (t, y₀) (((W'.endAt (.inl 0)).mem_source_map _).2
        (ht.1.trans_eq (one_mul t).symm))).trans (congrArg (fun t => PropertyP.lateTime (t - 1))
          (one_mul t))
    exact h2.trans_lt ((PropertyP.lateTime_lt_iff (by norm_num)).2 (by linarith [ht.2]))
  have hWt (x) (hx : 0 < W₁.time x) : 0 < W.time x := by
    obtain ⟨k, p, hp, rfl⟩ : ∃ k, ∃ p : ℝ × (N k).datum.Slice, p ∈ (W₂.endAt k).map.source ∧
      (W₂.endAt k).map p = x := W₂.isEndSystem.exists_map_eq (hW₂.time_eq ▸ hx)
    have h1 : 0 < ε k * p.1 := ((W₂.endAt k).mem_source_map p).1 hp
    rw [hW₂' k p h1]
    exact h1.trans_eq (W.time_map k h1).symm
  have hWt' (x) (hx : 0 < W.time x) : 0 < W₁.time x := by
    obtain ⟨k, p, hp, rfl⟩ : ∃ k, ∃ p : ℝ × (N k).datum.Slice, p ∈ (W.endAt k).map.source ∧
      (W.endAt k).map p = x := W.isEndSystem.exists_map_eq hx
    have h1 : 0 < ε k * p.1 := ((W.endAt k).mem_source_map p).1 hp
    rw [← hW₂' k p h1, ← hW₂.time_eq]
    exact h1.trans_eq (W₂.time_map k h1).symm
  -- joined data
  have hC := hP.isRegularBelow.isClosed
  have ha : Continuous a := continuousOn_univ.1 (h.source_left ▸ a.continuousOn)
  have ha' : Continuous a' := continuousOn_univ.1 (h.source_right ▸ a'.continuousOn)
  have hB (t : ℝ) (ht : 0 < t) (y) : a ((W'.endAt (.inl 0)).map (t, y)) ∈ C ↔ y ∈ B := by
    rw [← hCB _ (.inr ⟨t, ht, .inl rfl⟩)]
    rfl
  have hB' (t : ℝ) (ht : 0 < t) (y) : a' ((W''.endAt (.inl 0)).map (-t, y)) ∈ C ↔ y ∈ B := by
    rw [← hCB _ (.inr ⟨t, ht, .inr rfl⟩)]
    rfl
  obtain ⟨Q, R₁, a₀, hR₁, hP₁⟩ := hX.exists_isWithin hW₁ S K.isMorse (fun k => (N (.inl k)).isMorse)
    (fun k => (N (.inr k)).isMorse) hR₀ hQ' hQ'' hQ'1 hQ''1 hQ'l hQ''l
    (fun x hx => hP.isRegularBelow.mem x (hWt x hx)) (hC.preimage ha) (hC.preimage ha') hQ'C hQ''C
    (fun t ht t' ht' y hy => (hB t' ht' y).2 ((hB t ht y).1 hy))
    (fun t ht t' ht' y hy => by
      have h1 := hB' (-t) (neg_pos.2 ht) y
      have h2 := hB' (-t') (neg_pos.2 ht') y
      rw [neg_neg] at h1 h2
      exact h2.2 (h1.1 hy))
    (fun x hx hx' => by
      by_cases hxe : x ∈ ⋃ k, (W'.endAt (.inl k)).map.target
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hxe
        obtain rfl := Subsingleton.elim k 0
        obtain ⟨p, hp, rfl⟩ : ∃ p, p ∈ (W'.endAt (.inl 0)).map.source ∧
          (W'.endAt (.inl 0)).map p = x := ⟨_, (W'.endAt (.inl 0)).map.map_target hk,
            (W'.endAt (.inl 0)).map.right_inv hk⟩
        have h0 : 0 < p.1 := (((W'.endAt (.inl 0)).mem_source_map p).1 hp).trans_eq (one_mul _)
        have h1 := hCB _ (hXa.left_mem (y := p.2) h0 (X.isNeckHalf_left.source_eq.superset hx'))
        exact h1.superset ((hB p.1 h0 p.2).1 hx)
      · exact (hXa.left_eq fun k hk => (hxe (mem_iUnion.2 ⟨k, hk⟩)).elim).symm ▸ hx)
    (fun x hx hx' => by
      by_cases hxe : x ∈ ⋃ k, (W''.endAt (.inl k)).map.target
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hxe
        obtain rfl := Subsingleton.elim k 0
        obtain ⟨⟨t, y⟩, hp, rfl⟩ : ∃ p, p ∈ (W''.endAt (.inl 0)).map.source ∧
          (W''.endAt (.inl 0)).map p = x := ⟨_, (W''.endAt (.inl 0)).map.map_target hk,
            (W''.endAt (.inl 0)).map.right_inv hk⟩
        have h0 : 0 < -t :=
          (((W''.endAt (.inl 0)).mem_source_map (t, y)).1 hp).trans_eq (neg_one_mul _)
        obtain ⟨u, rfl⟩ : ∃ u, t = -u := ⟨-t, (neg_neg t).symm⟩
        rw [neg_neg] at h0
        have h1 := hCB _ (hXa.right_mem (y := y) h0 (X.isNeckHalf_right.source_eq.superset hx'))
        exact h1.superset ((hB' u h0 y).1 hx)
      · exact (hXa.right_eq fun k hk => (hxe (mem_iUnion.2 ⟨k, hk⟩)).elim).symm ▸ hx)
  -- longer and longer necks
  have ha₀ (i : ℕ) : 0 ≤ max a₀ 0 + i := add_nonneg (le_max_right _ _) i.cast_nonneg
  choose P₁ hP₁ hP₁t hP₁C hP₁J using fun i : ℕ => hP₁ (max a₀ 0 + i)
    ((le_max_left _ _).trans (le_add_of_nonneg_right i.cast_nonneg)) (ha₀ i)
  have hP₁G (i : ℕ) := (hP₁J i).mem_commutingData hGK.innerAutomorphisms_le hUK hQ'G hQ''G
  -- one weight for all lengths
  have hN₁ : ∀ k, (N₁ k).IsMorse :=
    Sum.rec (fun k => (N (.inl k)).isMorse) fun k => (N (.inr k)).isMorse
  obtain ⟨τ, q, R₂, hq, hτ, hP₂⟩ := Family.exists_isWeight_isRegularBelow (W := W₁) (G := G₁)
    (Sum.rec (fun k => hG (.inl k)) fun k => hG (.inr k)) hN₁ (fun U hU hne => by
      obtain ⟨k | k, h1, h2, p, hp, h3⟩ := hMe U hU hne
      exacts [⟨.inl k, h1, h2, p, hp, (hW k p hp).symm ▸ h3⟩,
        ⟨.inr k, h1, h2, p, hp, (hW' k p hp).symm ▸ h3⟩])
    (lt_max_of_lt_left hR₁) (fun i => ⟨(hP₁ i).toIsOver, fun l =>
      ⟨QuaternionBundle.Ends.slicedData_mono (le_max_left R₁ R₀) ((hP₁ i).mem l), hP₁G i⟩⟩) hP₁t hC
    (fun x hx => hP.isRegularBelow.mem x (hWt x hx)) hP₁C
  choose P₂ hP₂ hP₂m hP₂t hP₂r using hP₂
  obtain ⟨⟨q', hq'⟩, q'', hq''⟩ := LongNeck.exists_isWeight_halves hq W' W''
  -- small multiples of the weight on the halves
  have hNL : ∀ k, ((Sum.elim (fun _ : Fin 1 => K.datum) fun k => (N (.inl k)).datum) k).IsMorse :=
    Sum.rec (fun _ => K.isMorse) fun k => (N (.inl k)).isMorse
  have hNR : ∀ k, ((Sum.elim (fun _ : Fin 1 => K.datum) fun k => (N (.inr k)).datum) k).IsMorse :=
    Sum.rec (fun _ => K.isMorse) fun k => (N (.inr k)).isMorse
  obtain ⟨PL, hPL, hPLm, hPLt, hPLG, hPL'⟩ := hq'.exists_eventually_corresponds hL hν' hLs hLc
    hLi hLe hLC hNL
    (Sum.rec (fun _ => hGK.innerAutomorphisms_le) fun k => (hG (.inl k)).innerAutomorphisms_le)
    (Sum.rec (fun _ => hGK.le_automorphisms) fun k => (hG (.inl k)).le_automorphisms)
    (Sum.rec (fun _ _ _ _ _ _ _ _ _ => (map_zero _).symm) fun k => hτ (.inl k)) hQ' hR₀
    (le_max_right _ _) hQ'R hQ'G hQ'r
  obtain ⟨PR, hPR', hPRm, hPRt, hPRG, hPR''⟩ := hq''.exists_eventually_corresponds hR hν'' hRs
    hRc hRi hRe hRC hNR
    (Sum.rec (fun _ => hGK.innerAutomorphisms_le) fun k => (hG (.inr k)).innerAutomorphisms_le)
    (Sum.rec (fun _ => hGK.le_automorphisms) fun k => (hG (.inr k)).le_automorphisms)
    (Sum.rec (fun _ _ _ _ _ _ _ _ _ => (map_zero _).symm) fun k => hτ (.inr k)) hQ'' hR₀
    (le_max_right _ _) hQ''R hQ''G hQ''r
  obtain ⟨n, ⟨hLr, rL, hLc'⟩, hRr, rR, hRc'⟩ : ∃ n : ℕ,
      ((PL.member (n + 1 : ℝ)⁻¹).IsRegularBelow W' C' univ 0 ∧ ∃ r,
        Q'.Corresponds (PL.member (n + 1 : ℝ)⁻¹) W' (Sum.rec (fun _ => GK) fun k => G (.inl k)) r) ∧
      (PR.member (n + 1 : ℝ)⁻¹).IsRegularBelow W'' C'' univ 0 ∧ ∃ r,
        Q''.Corresponds (PR.member (n + 1 : ℝ)⁻¹) W''
          (Sum.rec (fun _ => GK) fun k => G (.inr k)) r := by
    have h1 : Tendsto (fun n : ℕ => (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    exact (h1.eventually (hPL'.and hPR'')).exists
  have hPLc : (PL.member (n + 1 : ℝ)⁻¹).IsCylindrical W' :=
    ⟨fun _ => hPL.isStraight _, hPL.isAdapted, hPL.exists_isLocalOver⟩
  have hPRc : (PR.member (n + 1 : ℝ)⁻¹).IsCylindrical W'' :=
    ⟨fun _ => hPR'.isStraight _, hPR'.isAdapted, hPR'.exists_isLocalOver⟩
  -- the number of solutions on a long neck
  obtain ⟨i, hi⟩ := (hX.eventually_orbitNumber_eq hW₁ S ha₀
    (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop) K.isMorse
    (fun k => (N (.inl k)).isMorse) (fun k => (N (.inr k)).isMorse) hLe hRe hGK hZ
    (hRc'.liftsStabilizers hQZ) (fun k => hG (.inl k)) (fun k => hG (.inr k))
    (hLr.isRegularOver hPLc) (hRr.isRegularOver hPRc)
    (fun x _ => congrArg (fun g => MetricFrame.Stretch.toFun g x) ((hPLm _).trans hQ'1))
    (fun x _ => congrArg (fun g => MetricFrame.Stretch.toFun g x) ((hPRm _).trans hQ''1))
    hν' hν''
    (hLr.hasInnerLimits_univ hPLc hL hLs hLc hLi hLe hLC hNL)
    (hRr.hasInnerLimits_univ hPRc hR hRs hRc hRi hRe hRC hNR) (hPLG _) (hPRG _) hUK).exists
  have h2 := hi (P₂ i n) ((hP₁J i).add_weight hq hq' hq'' (n + 1 : ℝ)⁻¹
    (hP₂m i n) (hPLm _) (hPRm _) (hP₂t i n) (hPLt _) (hPRt _))
  -- it is that of the given data
  have hd : IsRegularDatum (P₂ i n) W₂ G C :=
    ⟨hW₂.isCylindrical (hP₂ i n).toIsCylindrical, ⟨_, hW₂.mem_slicedData ((hP₂ i n).mem ()).1⟩,
      hsym.symm ▸ ((hP₂ i n).mem ()).2, hW₂.isRegularBelow (hP₂r i n)⟩
  have e := QuaternionBundle.isEquivalence_of_endAt_eq (W₁ := W₂) (W := W) hF.symm hW₂'
  obtain ⟨f, hf⟩ := exists_orbitBoundary_eq_of_isEquivalence hM hν hMs (fun x _ => hMc x)
    (fun U hU hne => (hMe U hU hne).imp fun k ⟨h1, h2, p, hp, h3⟩ =>
      ⟨h1, h2, p, hp, (hW₂' k p hp).symm ▸ h3⟩)
    (fun x hx => W₁.isEndSystem.hasOuterExtension_of_mem (fun U hU hxU =>
      let ⟨y, hy, h1⟩ := hMC U hU ⟨x, hxU, hx⟩; ⟨y, hy, hWt' y h1⟩) fun k =>
        (W₁.endAt k).isIdentification) hMi hG hN hP hd e (fun k t y ht => hW₂' k (t, y) ht)
    (fun x hx => hx) hR₀ hPR hP1 hPl
  refine ⟨f, fun s => Eq.trans (congrArg (_ + ·) ?_) (hf s)⟩
  have h3 : W₂.withOrbits G s =
      W₁.withOrbits G₁ (Sum.rec (fun k => s (.inl k)) fun k => s (.inr k)) :=
    hW₂.withOrbits_eq hG₁ fun k => by rcases k with k | k <;> rfl
  rw [hsym, h3]
  refine Eq.trans ?_ (congrArg (Int.cast : ℤ → ZMod 2) (h2 _ _)).symm
  rw [Int.cast_natCast, LongNeck.ncard_orbitPairs_eq hLc' hRc']

end ModTwoSlice

end FurtherProofs.Orbifold
