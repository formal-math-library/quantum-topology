/-
Copies of families of equations on the parts between walls.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.CopiedData
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.CopiedFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.CopiedNumbers
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.DataOff
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.ReplicaParts

/-!
# Copies on the parts between walls

Parts between walls in two four-orbifolds correspond to each other, up to a compact set.  Families
of equations on the one part which are the given equations on this set have copies on the other
part.  The copies have the same solutions, and their numbers are the same up to one sign.

## Main definitions

* `FurtherProofs.Orbifold.WallPart.IsReplica X' X i K`: parts between walls which correspond.
* `FurtherProofs.Orbifold.WallPart.IsCopy i V' V`: copies of data without parameters.

## Main results

* `FurtherProofs.Orbifold.WallPart.IsReplica.exists_isCopyAt`: **copies of families**.
* `FurtherProofs.Orbifold.WallPart.IsReplica.exists_number_eq`: **their numbers of solutions**.
* `FurtherProofs.Orbifold.WallPart.IsReplica.exists_isCopy`,
  `FurtherProofs.Orbifold.WallPart.IsCopy.hasDimensionsAlong`,
  `FurtherProofs.Orbifold.WallPart.IsCopy.trans`: copies of complete data.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

section Dimensions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [OrbifoldSpace I' N]
  [MeasurableSpace N] [BorelSpace N] {T' : MetricFrame I' N 4} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [I.Boundaryless] [I'.Boundaryless] [T2Space M] [T2Space N] {E₀ : Type*}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀] [MeasurableSpace E₀]
  [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀] {J : ModelWithCorners ℝ E₀ H₀} [J.Boundaryless]
  {κ : Type*} {S : κ → SliceDatum J} {ε : κ → ℝ} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N}
  {h : F'.IsEquivalence F j U K} {P : Family F Λ} {P' : Family F' Λ} {W : F.Ends S ε}
  {W' : F'.Ends S ε} {R : ℝ}

/-- **Images of families** have solutions of the same dimensions. -/
theorem QuaternionBundle.IsEquivalence.IsImage.hasDimensionsFrom
    (hP : h.IsImage (P.problem fun _ _ => ()) (P'.problem fun _ _ => ()))
    (hj : ∀ k t y, R < ε k * t → j ((W'.endAt k).map (t, y)) = (W.endAt k).map (t, y)) {V : Set Λ}
    {m : ℤ} (hm : P.HasDimensionsFrom W V m) : P'.HasDimensionsFrom W' V m := by
  intro x d z hz hzV
  let e := (hP.transfer P.continuous_metric P'.continuous_metric).isomorphism
  obtain ⟨w, rfl⟩ := e.pairs.surjective z
  have hw := (e.isSolution_iff w.1 w.2).1 hz.1
  exact hm w ⟨hw, (h.carry_mem_withLimits hj).1 hz.2.1, (e.hasDimension_iff hw).1 hz.2.2⟩ hzV

end Dimensions

namespace WallPart

open QuaternionBundle.Ends

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {M' : Type} [TopologicalSpace M'] [T2Space M'] [MeasurableSpace M']
  [BorelSpace M'] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M']
  {T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M' 4} {F' : QuaternionBundle T'} {r c : ℝ}
  {i : OpenPartialHomeomorph M' M} {U : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set M'} {G : T'.Stretch}
  {κ : Type} {N : κ → SliceDatum (𝓡 3)} {ε : κ → ℝ} {w : ∀ k, Wall F (N k) r}
  {w' : ∀ k, Wall F' (N k) r} {X : WallPart w ε} {X' : WallPart w' ε} {O : Set M} {Λ : Type}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- The part `X'` of one four-orbifold **corresponds** to the part `X` of another one. -/
structure IsReplica (X' : WallPart w' ε) (X : WallPart w ε) (i : OpenPartialHomeomorph M' M)
    (K : Set M') : Prop where
  isReplica (k : κ) : (w' k).IsReplica (w k) i K
  mem_source (x : X'.part) : (x : M') ∈ i.source
  mem_target (x : X.part) : (x : M) ∈ i.target

/-- The data `V'` on a part of one four-orbifold are **a copy** of the data `V` on the part of
another one which corresponds to it along `i`. -/
def IsCopy (i : M' → M) (V' : Family X'.bundle Unit) (V : Family X.bundle Unit) : Prop :=
  ∃ j : X'.part ≃ X.part, (∀ x, (j x : M) = i x) ∧ V'.IsCopyAt () V () j univ fun _ => 1

omit [T2Space M] [T2Space M'] in
/-- The data `V` are a copy of `V'` as well. -/
theorem IsCopy.symm {V' : Family X'.bundle Unit} {V : Family X.bundle Unit} (h : IsCopy i V' V)
    (hi : ∀ x : X'.part, (x : M') ∈ i.source) : IsCopy i.symm V V' := by
  obtain ⟨j, hj, h1⟩ := h
  refine ⟨j.symm, fun y => ?_, fun y => ?_, fun _ hy => (hy (mem_univ _)).elim,
    fun {A A'} y hA hA' hAA' => ?_⟩
  · obtain ⟨x, rfl⟩ := j.surjective y
    rw [j.symm_apply_apply, hj, i.left_inv (hi x)]
  · rw [h1.metric_eq, j.apply_symm_apply, mul_one, mul_one]
  · rw [h1.term_eq (j.symm y) hA' hA fun x _ => ?_, j.apply_symm_apply]
    rw [hAA' (j x) (mem_univ _), j.symm_apply_apply]

variable [Finite κ]

/-- **Families are copied** to a part which corresponds, if they are the given equations on the set
`O`, where the parts are different. -/
theorem IsReplica.exists_isCopyAt (hX : X'.IsReplica X i K) (hF : F'.IsReplica F i U K G)
    (hr : 0 ≤ r) (hO : IsOpen O) (hKO : ∀ x ∈ K, x ∈ X'.part → i x ∈ O)
    (hOw : ∀ x ∈ O, ∀ k, x ∉ (w k).core) (hc : 3 ≤ c) {P : Family X.bundle Λ}
    (hP : P.IsIn X.ends X.late (X.dataOff O)) (hPc : P.IsCylindricalAfter X.ends c) :
    ∃ P' : Family X'.bundle Λ, P'.IsIn X'.ends X'.late X'.data ∧ P'.IsCylindricalAfter X'.ends c ∧
      ∀ {j : X'.part → X.part}, (∀ x, (j x : M) = i x) →
        ∀ l, P'.IsCopyAt l P l j {x | (x : M) ∉ O} fun x => G.toFun x := by
  obtain ⟨j, G', h, hji, hG', hG, hj⟩ := X'.exists_isEquivalence X hF hX.isReplica hX.mem_source
    hX.mem_target hr
  -- the points late on the ends lie in the cores
  have h1 {x : X.part} (hx : 0 < X.ends.time x) : ∃ k, (x : M) ∈ (w k).core := by
    obtain ⟨k, q, hq, rfl⟩ := X.ends.isEndSystem.exists_map_eq hx
    exact ⟨k, X.isPiece.mem_core k hr ((X.ends.endAt k).map.map_source hq)⟩
  have h1' {x : X'.part} (hx : 0 < X'.ends.time x) : ∃ k, (x : M') ∈ (w' k).core := by
    obtain ⟨k, q, hq, rfl⟩ := X'.ends.isEndSystem.exists_map_eq hx
    exact ⟨k, X'.isPiece.mem_core k hr ((X'.ends.endAt k).map.map_source hq)⟩
  have h2 {x : X'.part} (hx : ∃ k, (x : M') ∈ (w' k).core) : (x : M') ∉ K := fun h =>
    let ⟨k, hk⟩ := hx
    disjoint_left.1 (hX.isReplica k).disjoint_core h hk
  have hK (x : X'.part) (hx : (x : M') ∈ K) : j x ∉ {x : X.part | (x : M) ∉ O} ∧
      X'.ends.time x ≤ 0 :=
    ⟨not_not.2 ((hji x).symm ▸ hKO x hx x.2), not_lt.1 fun h => h2 (h1' h) hx⟩
  have hO' : IsOpen {x : X.part | (x : M) ∈ O} := hO.preimage continuous_subtype_val
  have hL : (1, X.late.toFun) ∈ X.ends.lateData 1 := ⟨fun _ _ => rfl, fun A x hx =>
    X.late.eq_zero fun h => (X.isLateTerm.le_time x h).not_gt hx, X.isLateTerm.isLate⟩
  obtain ⟨P', h3, h4, h5⟩ := h.exists_isOver (R := 2) (R' := 1) (Q' := X'.late) hO'.isClosed_compl
    hK hj (G := G') (fun x hx => (hG' x).trans (hF.metric_eq_one hx))
    (fun x => (hG' x).symm ▸ hF.isStraight x) hPc
    (fun x hx => mem_of_superset (hO'.mem_nhds (not_not.1 (hK x hx).1)) fun y hy l =>
      (hP.mem l).1.2 y (.inr hy)) (fun l => (hP.mem l).2)
    (hP.fixedTerm_eq ▸ (livesOn_of_mem_lateData hL one_pos).mono fun x hx =>
      X.notMem_of_le_time hr hOw hx) zero_le_two (by linarith)
    (hP.fixedTerm_eq ▸ X.isSliceTermAfter)
    (hP.fixedTerm_eq ▸ X.isLateTerm.isLocalOver.mono fun x y h => by rw [h]) X'.isSliceTermAfter
    X'.isLateTerm.isLocalOver X'.isLateTerm.le_time fun {x} hx => by
      have h3 := h.max_time_eq hj le_rfl le_rfl x
      have h4 : 0 < X.ends.time (j x) := not_le.1 fun h => by
        rw [max_eq_left h, max_eq_right (by linarith)] at h3
        linarith
      refine ⟨h2 (h1' (one_pos.trans_le hx)), ?_⟩
      filter_upwards [X.ends.isEndSystem.contMDiff.continuous.continuousAt.eventually_const_lt h4]
        with y hy l using (hP.mem l).1.2 y (.inl (h1 hy))
  refine ⟨P', ⟨h3, fun l => h.mem_wallData one_pos hK hj
    (fun x hx => (hG' x).trans (hF.metric_eq_one hx)) (h5 l) (fun x hx => ?_) (hP.mem l).1⟩, h4,
      fun {j'} hj' l => ?_⟩
  · obtain ⟨k, hk⟩ := hx
    exact ⟨h2 ⟨k, hk⟩, .inl ⟨k, (congrArg (· ∈ (w k).core) (hji x)).mpr
      (((hX.isReplica k).mem_core_iff (hX.mem_source x)).2 hk)⟩⟩
  · obtain rfl : j' = j := funext fun x => Subtype.ext ((hj' x).trans (hji x).symm)
    have h6 : (fun x : X'.part => G.toFun x) = G'.toFun := funext fun x => (hG' x).symm
    exact h6 ▸ h5 l

section Copies

variable (hX : X'.IsReplica X i K) (hF : F'.IsReplica F i U K G) (hr : 0 ≤ r) (hO : IsOpen O)
  (hKO : ∀ x ∈ K, x ∈ X'.part → i x ∈ O) {P : Family X.bundle Λ} {P' : Family X'.bundle Λ}
  (hP : ∀ l, (P.metric l, P.term l) ∈ X.dataOff O)
  (hPP' : ∀ {j : X'.part → X.part}, (∀ x, (j x : M) = i x) →
    ∀ l, P'.IsCopyAt l P l j {x | (x : M) ∉ O} fun x => G.toFun x)
include hX hF hr hO hKO hP hPP'

/-- **Copies of families** are images. -/
theorem IsReplica.exists_isImage : ∃ (j : OpenPartialHomeomorph X'.part X.part)
    (h : X'.bundle.IsEquivalence X.bundle j (fun x => U x) {x | (x : M') ∈ K}),
    h.IsImage (P.problem fun _ _ => ()) (P'.problem fun _ _ => ()) ∧ (∀ x, (j x : M) = i x) ∧
      ∀ k t y, 0 < ε k * t → j ((X'.ends.endAt k).map (t, y)) = (X.ends.endAt k).map (t, y) := by
  obtain ⟨j, G', h, hji, hG', hG, hj⟩ := X'.exists_isEquivalence X hF hX.isReplica hX.mem_source
    hX.mem_target hr
  have hO' : IsOpen {x : X.part | (x : M) ∈ O} := hO.preimage continuous_subtype_val
  have hK (x : X'.part) (hx : (x : M') ∈ K) : (j x : M) ∈ O := (hji x).symm ▸ hKO x hx x.2
  have h1 : (fun x : X'.part => G.toFun x) = G'.toFun := funext fun x => (hG' x).symm
  exact ⟨j, h, h.isImage_of_isCopyAt hG (fun x hx => (hG' x).trans (hF.metric_eq_one hx))
    (fun x hx => mem_of_superset (hO'.mem_nhds (hK x hx)) fun y hy l => (hP l).1.2 y (.inr hy))
    (fun l => h1 ▸ hPP' hji l) fun x hx => not_not.2 (hK x hx), hji, hj⟩

/-- **The numbers of solutions of copies** are the same, up to one sign. -/
theorem IsReplica.exists_number_eq [FiniteDimensional ℝ Λ] (hN : ∀ k, (N k).IsMorse)
    {ρ : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2} {o : ∀ k, (N k).Signs}
    (σ : X.ends.SignSystem X.late ρ d o) (σ' : X'.ends.SignSystem X'.late ρ d o)
    (hP₀ : P.IsOver X.ends X.late) (hP₀' : P'.IsOver X'.ends X'.late) :
    ∃ e : ℤˣ, ∀ (V : Set Λ) x, σ'.number hP₀' V x = e * σ.number hP₀ V x := by
  obtain ⟨j, G', h, hji, hG', hG, hj⟩ := X'.exists_isEquivalence X hF hX.isReplica hX.mem_source
    hX.mem_target hr
  have hO' : IsOpen {x : X.part | (x : M) ∈ O} := hO.preimage continuous_subtype_val
  have hK (x : X'.part) (hx : (x : M') ∈ K) : (j x : M) ∈ O := (hji x).symm ▸ hKO x hx x.2
  have h1 : (fun x : X'.part => G.toFun x) = G'.toFun := funext fun x => (hG' x).symm
  exact h.exists_number_eq hj hG (fun x hx => (hG' x).trans (hF.metric_eq_one hx))
    (fun x hx => mem_of_superset (hO'.mem_nhds (hK x hx)) fun y hy l => (hP l).1.2 y (.inr hy))
    (fun x hx => not_not.2 (hK x hx)) (fun l => h1 ▸ hPP' hji l) (fun k => (hN k).isRegular) σ σ'
    hP₀ hP₀'

end Copies

/-- **Complete data have complete copies**, if they are the given equations on the set `O`. -/
theorem IsReplica.exists_isComplete (hX : X'.IsReplica X i K) (hF : F'.IsReplica F i U K G)
    (hM' : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M') (hN : ∀ k, (N k).IsMorse) (hr : 0 ≤ r)
    (hO : IsOpen O) (hKO : ∀ x ∈ K, x ∈ X'.part → i x ∈ O) (hOw : ∀ x ∈ O, ∀ k, x ∉ (w k).core)
    (hc : 3 ≤ c) {V : Family X.bundle Unit} (hV : X.IsComplete V c)
    (hVO : ∀ l, (V.metric l, V.term l) ∈ X.dataOff O) :
    ∃ V' : Family X'.bundle Unit, X'.IsComplete V' c ∧ (∀ {m}, V.HasDimensionsAlong X.ends ⊤ m →
      V'.HasDimensionsAlong X'.ends ⊤ m) ∧ ∀ {j : X'.part → X.part}, (∀ x, (j x : M) = i x) →
        ∀ l, V'.IsCopyAt l V l j {x | (x : M) ∉ O} fun x => G.toFun x := by
  obtain ⟨V', h1, h2, h3⟩ := hX.exists_isCopyAt hF hr hO hKO hOw hc ⟨hV.isIn.toIsOver, hVO⟩
    hV.isCylindricalAfter
  obtain ⟨j, h, h4, -, hj⟩ := hX.exists_isImage hF hr hO hKO hVO h3
  have := OrbifoldSpace.sigmaCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) X'.part
  refine ⟨V', ⟨h1, h2, fun x => (h4.isRegularTo_iff V.continuous_metric V'.continuous_metric hj).2
    (hV.isComplete.isRegularTo x), fun ι l z hz => ?_⟩, fun {m} hm => ?_, h3⟩
  · rw [cocompact_eq_bot] at hz
    exact (l.neBot.ne (map_eq_bot_iff.1 (le_bot_iff.1 hz))).elim
  · exact ((h4.hasDimensionsFrom hj (eventually_top.1 (hm.eventually hN hV.isIn.toIsCylindrical)
      ())).hasDimensionsAlong (hM'.hasIndexStep.openPart X'.part) hN h1.toIsCylindrical
        X'.exists_time_pos).mono (fun s hs =>
          mem_top.2 (eq_univ_of_forall fun _ => mem_of_mem_nhds hs)) le_rfl

/-- **Copies of complete data** have solutions of the same dimensions. -/
theorem IsCopy.hasDimensionsAlong {V' : Family X'.bundle Unit} {V : Family X.bundle Unit}
    (h : IsCopy i V' V) (hX : X'.IsReplica X i K) (hF : F'.IsReplica F i U K G)
    (hM' : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M') (hN : ∀ k, (N k).IsMorse) (hr : 0 ≤ r)
    (hK : ∀ x ∈ K, x ∉ X'.part) (hV : X.IsComplete V c) (hV' : X'.IsComplete V' c) {m : ℤ}
    (hm : V.HasDimensionsAlong X.ends ⊤ m) : V'.HasDimensionsAlong X'.ends ⊤ m := by
  have h1 (l) : (V.metric l, V.term l) ∈ X.dataOff ∅ :=
    ⟨⟨(hV.isIn.mem l).1, fun x hx => (hV.isIn.mem l).2 x (hx.resolve_right id)⟩,
      fun _ hx => (hx id).elim, fun _ _ hAB => congrArg _ (funext fun x => hAB id)⟩
  have h2 : (fun x : X'.part => G.toFun x) = fun _ => 1 := funext fun x =>
    hF.metric_eq_one fun hx => hK x hx x.2
  obtain ⟨j₀, hj₀, h3⟩ := h
  obtain ⟨j, h, h4, -, hj⟩ := hX.exists_isImage hF hr isOpen_empty
    (fun x hx hx' => (hK x hx hx').elim) h1 (P' := V') fun {j} hj _ => by
      rw [h2, show {x : X.part | (x : M) ∉ (∅ : Set M)} = univ from eq_univ_of_forall fun _ => id,
        show j = j₀ from funext fun x => Subtype.ext ((hj x).trans (hj₀ x).symm)]
      exact h3
  have := OrbifoldSpace.sigmaCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) X'.part
  exact ((h4.hasDimensionsFrom hj (eventually_top.1 (hm.eventually hN hV.isIn.toIsCylindrical)
    ())).hasDimensionsAlong (hM'.hasIndexStep.openPart X'.part) hN hV'.isIn.toIsCylindrical
      X'.exists_time_pos).mono (fun s hs =>
        mem_top.2 (eq_univ_of_forall fun _ => mem_of_mem_nhds hs)) le_rfl

/-- **Complete data have complete copies** on parts which are the same. -/
theorem IsReplica.exists_isCopy (hX : X'.IsReplica X i K) (hF : F'.IsReplica F i U K G)
    (hM' : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M') (hN : ∀ k, (N k).IsMorse) (hr : 0 ≤ r)
    (hK : ∀ x ∈ K, x ∉ X'.part) (hc : 3 ≤ c) {V : Family X.bundle Unit} (hV : X.IsComplete V c) :
    ∃ V' : Family X'.bundle Unit, X'.IsComplete V' c ∧ IsCopy i V' V := by
  have h1 : V.IsIn X.ends X.late (X.dataOff ∅) := ⟨hV.isIn.toIsOver, fun l =>
    ⟨⟨(hV.isIn.mem l).1, fun x hx => (hV.isIn.mem l).2 x (hx.resolve_right id)⟩,
      fun _ hx => (hx id).elim, fun _ _ hAB => congrArg _ (funext fun x => hAB id)⟩⟩
  have h2 : ∀ x ∈ K, x ∈ X'.part → i x ∈ (∅ : Set M) := fun x hx hx' => hK x hx hx'
  obtain ⟨V', h3, -, h5⟩ := hX.exists_isComplete hF hM' hN hr isOpen_empty h2
    (fun _ h => h.elim) hc hV h1.mem
  obtain ⟨j, h, -, hj, -⟩ := hX.exists_isImage hF hr isOpen_empty h2 h1.mem h5
  have h6 : (fun x : X'.part => G.toFun x) = fun _ => 1 := funext fun x =>
    hF.metric_eq_one fun hx => hK x hx x.2
  have h7 := h5 hj ()
  rw [h6, show {x : X.part | (x : M) ∉ (∅ : Set M)} = univ from eq_univ_of_forall fun _ => id] at h7
  exact ⟨V', h3, h.homeomorph.toEquiv, hj, h7⟩

/-- **Copies of copies.** -/
theorem IsCopy.trans {M₁ : Type} [TopologicalSpace M₁] [T2Space M₁] [MeasurableSpace M₁]
    [BorelSpace M₁] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M₁]
    {T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M₁ 4} {F₁ : QuaternionBundle T₁}
    {w₁ : ∀ k, Wall F₁ (N k) r} {X₁ : WallPart w₁ ε} {V' : Family X'.bundle Unit}
    {V : Family X.bundle Unit} {V₁ : Family X₁.bundle Unit} {j : M → M₁} (h : IsCopy i V' V)
    (h' : IsCopy j V V₁) (hX : X'.IsReplica X i K) (hF : F'.IsReplica F i U K G) (hr : 0 ≤ r)
    (hK : ∀ x ∈ K, x ∉ X'.part) {l : M' → M₁} (hl : ∀ x ∈ X'.part, l x = j (i x)) :
    IsCopy l V' V₁ := by
  obtain ⟨e, he, h1⟩ := h
  obtain ⟨e', he', h2⟩ := h'
  obtain ⟨g, -, h3, hg, -⟩ :=
    X'.exists_isEquivalence X hF hX.isReplica hX.mem_source hX.mem_target hr
  refine ⟨e.trans e', fun x => (he' _).trans ((congrArg j (he x)).trans (hl x x.2).symm),
    fun x => ?_, fun _ hy => (hy (mem_univ _)).elim, fun {A' A₁} x hA' hA₁ hAA => ?_⟩
  · rw [h1.metric_eq, h2.metric_eq, mul_one]
    rfl
  · obtain ⟨A, hA, h4⟩ := h3.exists_eq_comp (C := univ) (fun x hx => (hK x hx x.2).elim) hA'
    have h5 (x) : A' x = A (e x) := (h4 x trivial).trans (congrArg A (Subtype.ext
      ((hg x).trans (he x).symm)))
    refine (h1.term_eq x hA' hA fun x _ => h5 x).trans (h2.term_eq _ hA hA₁ fun y _ => ?_)
    have h6 := hAA (e.symm y) trivial
    rwa [h5, Equiv.trans_apply, e.apply_symm_apply] at h6

end WallPart

end FurtherProofs.Orbifold
