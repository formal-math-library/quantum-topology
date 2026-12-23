/-
Numbers of solutions modulo automorphisms for data joined in longer and longer necks.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.OtherInnerLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CoordinateChange
import Canon.Lemmas.FurtherProofs.Orbifold.Count.FiniteZero
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.InnerPairs
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.OrbitNeck
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.ShiftedJumps
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.JoinedData
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ShiftedEnds

/-!
# Numbers of solutions modulo automorphisms on longer necks

If the neck of a four-orbifold is long, all data which are joined from regular data on both halves
have the same number of solutions modulo automorphisms.

## Main result

* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.eventually_orbitNumber_eq`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (Slab)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

open QuaternionBundle

section Frames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {G₀ : T.Stretch} {C : Set M}
  (hC : IsCompact C) (hG₀ : ∀ x ∉ C, G₀.toFun x = 1) (hW : ∀ x, 0 < W.time x → G₀.toFun x = 1)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [J.Boundaryless] in
/-- The ends are the same in other frames. -/
private theorem map_eq (k t y) (_ : 0 < ε k * t) : OpenPartialHomeomorph.refl M
    (((W.stretch le_rfl hW).endAt k).map (t, y)) = (W.endAt k).map (t, y) :=
  (W.stretch_map le_rfl hW k (t, y)).trans (by rw [mul_zero, add_zero])

omit [J.Boundaryless] in
/-- **Terms which commute with automorphisms** do so in other frames. -/
private theorem mem_commutingData_stretch {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {P : Family F Λ} {l : Λ} (h : (P.metric l, P.term l) ∈ F.commutingData (W.symmetries G)) :
    ((P.stretch hC hG₀).metric l, (P.stretch hC hG₀).term l) ∈
      (F.stretch G₀).commutingData ((W.stretch le_rfl hW).symmetries G) := by
  intro U₁ hU₁ b₁ h₁ A hA x
  have e := F.isEquivalence_stretch hC hG₀
  obtain ⟨U, hU, ⟨b, hb⟩, h2⟩ := e.exists_isTurn_symm (map_eq hW) hU₁ h₁
  obtain rfl : U₁ = U := funext fun x => LinearIsometryEquiv.ext fun q => h2 x q
  obtain ⟨A, rfl⟩ := e.carry.surjective A
  rw [e.isConnection_carry] at hA
  show (P.stretch hC hG₀).term l _ x = InstantonKnot.formMap 1 _ ((P.stretch hC hG₀).term l _ x)
  rw [e.carry_carry h2 hA hb h₁, F.carry_stretch hC hG₀ (hb.isConnection_carry.2 hA),
    F.carry_stretch hC hG₀ hA, P.term_stretch, P.term_stretch]
  exact h U₁ hU b hb A hA x

/-- **The number of solutions** modulo automorphisms in other coordinates of the parameters. -/
private theorem orbitNumber_comp (hG : ∀ k, (N k).bundle.innerAutomorphisms ≤ G k)
    {P : Family F (Unit × Unit)} (e : Unit ≃L[ℝ] Unit × Unit)
    (h : ∀ l, (P.metric l, P.term l) ∈ F.commutingData (W.symmetries G))
    (S : Set (M → FormSpace)) :
    F.orbitNumber (W.symmetries G) ((P.comp e.contDiff).problem fun _ _ => ()) {z | z.2 ∈ S} 1 =
      F.orbitNumber (W.symmetries G) (P.problem fun _ _ => ((), ())) {z | z.2 ∈ S} 1 := by
  have h1 := Problem.number_change
    (P := (P.problem fun _ _ => ((), ())).coarsen (F.AreSymmetric (W.symmetries G))) e e.symm
    (K := {z | z.2 ∈ S}) (sgn := 1) (sgn' := 1) (s := 1) ?_ fun _ _ _ _ _ => rfl
  · exact h1.trans (one_mul _)
  · rintro ⟨l, A⟩ hz ⟨l', B⟩ hw hl h2 hr
    obtain rfl : l = l' := hl
    have h3 := (isGaugeEquivalent_coarsen_iff (innerAutomorphisms_le_symmetries hG) hz.1.1
      hw.1.1).1 h2
    exact ⟨(h3.isSolution (c := fun _ => ((), ())) h ⟨hz.1.1, hz.1.2, hz.1.3⟩).2.2 hr, rfl⟩

/-- **The number of solutions** modulo automorphisms in other frames with later ends. -/
private theorem orbitNumber_late_stretch [Finite κ]
    (hG : ∀ k, (N k).bundle.innerAutomorphisms ≤ G k) {P : Family F Unit}
    {P₀ : Family F (Unit × Unit)} (hP : P.CoincidesAt () P₀ ((), ()))
    (h : (P₀.metric ((), ()), P₀.term ((), ())) ∈ F.commutingData (W.symmetries G)) {c : ℝ}
    (hc : 0 ≤ c) (s : ∀ k, (N k).Orbit (G k)) :
    (F.stretch G₀).orbitNumber (((W.stretch le_rfl hW).late hc).symmetries G)
        ((P₀.stretch hC hG₀).problem fun _ _ => ((), ()))
        {z | z.2 ∈ ((W.stretch le_rfl hW).late hc).withOrbits G s} 1 =
      F.orbitNumber (W.symmetries G) (P.problem fun _ _ => ()) {z | z.2 ∈ W.withOrbits G s} 1 := by
  have hS := (W.stretch le_rfl hW).isShift_late hc
  have h1 : ((W.stretch le_rfl hW).late hc).withOrbits G s = (W.stretch le_rfl hW).withOrbits G s :=
    ext fun A => exists_congr fun x => and_congr_right' (by rw [hS.withLimits_eq])
  let e : Unit ≃L[ℝ] Unit × Unit := (ContinuousLinearEquiv.prodUnique ℝ Unit Unit).symm
  rw [hS.symmetries_eq, h1, ← orbitNumber_comp hG e fun _ => mem_commutingData_stretch hC hG₀ hW h]
  refine (Family.orbitNumber_of_isImage hG _ (map_eq hW)
    ((P₀.comp e.contDiff).isImage_stretch hC hG₀) h s).trans ?_
  have h4 := Family.coincides (P := P) (P' := P₀.comp e.contDiff) fun _ => hP.symm
  exact Problem.Coincides.number_eq (P := (P.problem fun _ _ => ()).coarsen (F.AreSymmetric
    (W.symmetries G))) (P' := ((P₀.comp e.contDiff).problem fun _ _ => ()).coarsen (F.AreSymmetric
      (W.symmetries G))) ⟨h4.metric_eq, h4.condition_eq, h4.term_eq⟩ 1

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [J.Boundaryless] in
include hC hG₀ in
/-- Automorphisms of the bundle in other frames. -/
private theorem mem_symmetries_of_stretch {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : U ∈ (W.stretch le_rfl hW).symmetries G) : U ∈ W.symmetries G :=
  (F.isEquivalence_stretch hC hG₀).symm.conj_mem_symmetries (W := W.stretch le_rfl hW) (W₁ := W)
    (R := 0) (fun k t y ht => (map_eq hW k t y ht).symm) hU

end Frames

section Pairs

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] {E₂ : Type*} [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*}
  [TopologicalSpace R] [OrbifoldSpace I₂ R] [MeasurableSpace R] [BorelSpace R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ κ' : Type*} [Finite κ] [Finite κ']
  {K : SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' W₁' : F'.Ends (Sum.elim (fun _ : Fin 1 => K) N) (Sum.elim (fun _ => 1) ε)}
  {W'' W₁'' : F''.Ends (Sum.elim (fun _ : Fin 1 => K) N') (Sum.elim (fun _ => -1) ε')}
  {Q' : Family F' Unit} {Q'' : Family F'' Unit} {GK : Subgroup (K.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {G' : ∀ k, Subgroup ((N' k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}

/-- Pairs of regular solutions if the ends begin at other times. -/
private theorem isRegularPair_of_isShift (h' : W'.IsShift W₁') (h'' : W''.IsShift W₁'') {x y u p}
    (h : IsRegularPair W' W'' (Q'.problem fun _ _ => ()) (Q''.problem fun _ _ => ()) univ univ
      x y u p) : IsRegularPair W₁' W₁'' (Q'.problem fun _ _ => ()) (Q''.problem fun _ _ => ())
        univ univ x y u p :=
  ⟨⟨h.mem_left.1, (h'.withLimits_eq _).superset h.mem_left.2.1, trivial⟩,
    ⟨h.mem_right.1, (h''.withLimits_eq _).superset h.mem_right.2.1, trivial⟩,
    h.isRegular_left, h.isRegular_right, let ⟨B, B', h1, h2, h3⟩ := h.areMatched
    ⟨B, B', h'.isAsymptotic h1, h''.isAsymptotic h2, h3⟩⟩

/-- **The number of pairs** if the ends begin at other times. -/
private theorem ncard_orbitPairs_of_isShift (h' : W'.IsShift W₁') (h'' : W''.IsShift W₁'') (s t) :
    (orbitPairs W₁' W₁'' Q' Q'' GK G G' s t).ncard =
      (orbitPairs W' W'' Q' Q'' GK G G' s t).ncard := by
  let e₁ : Quot (F'.AreSymmetric (W₁'.symmetries (Sum.rec (fun _ => GK) G))) ≃
      Quot (F'.AreSymmetric (W'.symmetries (Sum.rec (fun _ => GK) G))) :=
    Quot.congrRight fun A B => by rw [h'.symmetries_eq]
  let e₂ : Quot (F''.AreSymmetric (W₁''.symmetries (Sum.rec (fun _ => GK) G'))) ≃
      Quot (F''.AreSymmetric (W''.symmetries (Sum.rec (fun _ => GK) G'))) :=
    Quot.congrRight fun A B => by rw [h''.symmetries_eq]
  rw [← ncard_image_of_injective _ (e₁.prodCongr e₂).injective]
  congr 1
  ext p
  constructor
  · rintro ⟨_, ⟨x, y, u, A, B, hx, hy, h, rfl⟩, rfl⟩
    exact ⟨x, y, u, A, B, hx, hy, isRegularPair_of_isShift h'.symm h''.symm h, rfl⟩
  · rintro ⟨x, y, u, A, B, hx, hy, h, rfl⟩
    exact ⟨_, ⟨x, y, u, A, B, hx, hy, isRegularPair_of_isShift h' h'' h, rfl⟩, rfl⟩

end Pairs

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
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {E' : Type} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ κ' : Type}
  {K : SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {X : LongNeck T' s T'' s' T r}
  {W' : F'.Ends (Sum.elim (fun _ : Fin 1 => K) N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim (fun _ : Fin 1 => K) N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {Q' : Family F' Unit} {Q'' : Family F'' Unit}
  {GK Z : Subgroup (K.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {G' : ∀ k, Subgroup ((N' k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L] [BorelSpace L] [T2Space L]
  [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R] [BorelSpace R] [T2Space R] in
/-- The slices of a longer neck are slices of the given one. -/
private theorem exists_lengthened_left_eq (hX : X.JoinsEnds F W' W'') (S : Slab r) {a : ℝ}
    (ha : 0 ≤ a) {t : ℝ} (ht : t ∈ Ioo 0 (2 * r + a + 3)) : ∃ u ∈ Ioo 0 (2 * r + 3), ∀ y,
      (hX.lengthened S ha).left ((W'.endAt (.inl 0)).map (t, y)) =
        X.left ((W'.endAt (.inl 0)).map (u, y)) := by
  have h1 : S.flow (-a) (t - 3) < 2 * r := by
    rw [← (S.left a).strictMono.lt_iff_lt]
    simp only [Slab.left_toFun]
    rw [S.flow_flow_neg, S.flow_of_ge ha S.le]
    linarith [ht.2]
  have h2 : -3 < S.flow (-a) (t - 3) :=
    (S.left a).symm.lt_toFun (c := -3) (t := t - 3) (by norm_num) (by linarith [ht.1])
  refine ⟨S.flow (-a) (t - 3) + 3, ⟨by linarith, by linarith⟩, fun y => congrArg X.left ?_⟩
  refine (moveEnds_map W'.disjoint_inl (S.left a).symm 0 (p := (t, y))
    (((W'.endAt (.inl 0)).mem_source_map _).2 (ht.1.trans_eq (one_mul t).symm))).trans
      (congrArg _ (Prod.ext ?_ rfl))
  show 1 * (S.flow (-a) (1 * t - 3) + 3) = _
  rw [one_mul, one_mul]

/-- **Numbers of solutions on long necks**: if the neck is long, all data which are joined from
regular data on both halves have the same number of solutions modulo automorphisms.  It is the
number of pairs of solutions with the same limit on the neck. -/
theorem JoinsEnds.eventually_orbitNumber_eq [SigmaCompactSpace L] [SigmaCompactSpace R]
    [SigmaCompactSpace M] [Finite κ] [Finite κ'] (hX : X.JoinsEnds F W' W'')
    (hW : X.HasOuterEnds W' W'' W) (S : Slab r) {ι : Type} {l : Filter ι} {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hl : Tendsto a l atTop) (hK : K.IsMorse) (hN : ∀ k, (N k).IsMorse)
    (hN' : ∀ k, (N' k).IsMorse)
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
    (hGK : K.IsUniformGroup GK) (hZ : K.IsStabilizer GK Z)
    (hQZ : Q''.LiftsStabilizers W'' (Sum.rec (fun _ => GK) G') (.inl 0) Z)
    (hG : ∀ k, (N k).IsUniformGroup (G k)) (hG' : ∀ k, (N' k).IsUniformGroup (G' k))
    (hQ' : Q'.IsRegularOver W' (fun _ _ => ()) univ 0)
    (hQ'' : Q''.IsRegularOver W'' (fun _ _ => ()) univ 0)
    (h1' : ∀ x, 0 < W'.time x → (Q'.metric ()).toFun x = 1)
    (h1'' : ∀ x, 0 < W''.time x → (Q''.metric ()).toFun x = 1) {ν ν' : ℕ} (hν : 0 < ν)
    (hν' : 0 < ν') (hQL : Q'.HasInnerLimits W' univ ν) (hQR : Q''.HasInnerLimits W'' univ ν')
    (hU' : (Q'.metric (), Q'.term ()) ∈ F'.commutingData (W'.symmetries (Sum.rec (fun _ => GK) G)))
    (hU'' : (Q''.metric (), Q''.term ()) ∈
      F''.commutingData (W''.symmetries (Sum.rec (fun _ => GK) G')))
    (hUK : ∀ U ∈ W.symmetries (Sum.rec G G'), ∀ t ∈ Ioo 0 (2 * r),
      (fun y => U (X.left ((W'.endAt (.inl 0)).map (t, y)))) ∈ GK) :
    ∀ᶠ i in l, ∀ P : Family F Unit, hX.IsJoinedAt hW S (ha i) P () Q' () Q'' () → ∀ s t,
      F.orbitNumber (W.symmetries (Sum.rec G G')) (P.problem fun _ _ => ())
        {z | z.2 ∈ W.withOrbits (Sum.rec G G') (Sum.rec s t)} 1 =
          ((orbitPairs W' W'' Q' Q'' GK G G' s t).ncard : ℤ) := by
  have := hK.connectedSpace
  have hinn : ∀ k, (Sum.elim N N' k).bundle.innerAutomorphisms ≤
      (Sum.rec G G' : ∀ k, Subgroup ((Sum.elim N N' k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) k :=
    Sum.rec (fun k => (hG k).innerAutomorphisms_le) fun k => (hG' k).innerAutomorphisms_le
  obtain ⟨Q, hQ, hQl, -, hQ₁⟩ := W.exists_isLate one_pos
  obtain ⟨b, c, hc, s₁, s₁', P₀, r', Y, h, -, hj, hY, -⟩ :=
    hX.exists_isStretching_lengthened hW S ha hl one_pos hQ hQl hQ₁ hQ'.isCylindrical
      hQ''.isCylindrical (fun _ => h1') fun _ => h1''
  have hW' := W'.isShift_late hc
  have hW'' := W''.isShift_late hc
  have hC := W.isEndSystem.isCompact_le 0
  have hT (i : {i // b ≤ a i}) := hX.longer_eq_one_of_time_pos S (ha i) hW
  have hT' (i : {i // b ≤ a i}) (x) (hx : x ∉ {x | W.time x ≤ 0}) := hT i x (not_le.1 hx)
  have hP₀ (i : {i // b ≤ a i}) : ((P₀ i).metric ((), ()), (P₀ i).term ((), ())) ∈
      F.commutingData (W.symmetries (Sum.rec G G')) := by
    obtain ⟨b, hb, hb', h1, h2⟩ := hj i () ()
    let P := (P₀ i).comp (f := fun _ : Unit => ((), ())) contDiff_const
    have h3 : (hX.longerFrames hW S (ha i) (P₀ i)).CoincidesAt ((), ())
      (hX.longerFrames hW S (ha i) P) () := ⟨rfl, fun _ _ => rfl⟩
    have h4 : hX.IsJoinedAt hW S (ha i) P () Q' () Q'' () :=
      ⟨b, hb, hb', h1.congr_whole h3, h2.congr_whole h3⟩
    exact h4.mem_commutingData hGK.innerAutomorphisms_le hUK hU' hU''
  have hL' (U : Set L) (hU : IsClopen U) (hne : U.Nonempty) : ∃ y ∈ U, 0 < (W'.late hc).time y :=
    (W'.isEndSystem.exists_lt_of_isClopenOnStrata (isClopenOnStrata hU) (hL U hU hne) c).imp
      fun y h => h.imp_right sub_pos.2
  have hR' (U : Set R) (hU : IsClopen U) (hne : U.Nonempty) : ∃ y ∈ U, 0 < (W''.late hc).time y :=
    (W''.isEndSystem.exists_lt_of_isClopenOnStrata (isClopenOnStrata hU) (hR U hU hne) c).imp
      fun y h => h.imp_right sub_pos.2
  have hQ₁' := hQ'.of_withLimits h.isCylindrical_left fun x => ⟨x, hW'.withLimits_eq x⟩
  have hQ₁'' := hQ''.of_withLimits h.isCylindrical_right fun x => ⟨x, hW''.withLimits_eq x⟩
  have hS (i : {i // b ≤ a i}) := (hX.longerEnds hW S (ha i)).isShift_late hc
  have hQL' : Q'.HasInnerLimits (W'.late hc) (closure univ) ν := by
    rw [closure_univ]
    exact hQL.late hc
  have hQR' : Q''.HasInnerLimits (W''.late hc) (closure univ) ν' := by
    rw [closure_univ]
    exact hQR.late hc
  have hν₀ : Module.finrank ℝ Unit < ν := Module.finrank_zero_of_subsingleton.trans_lt hν
  have hν₀' : Module.finrank ℝ Unit < ν' := Module.finrank_zero_of_subsingleton.trans_lt hν'
  have h1 := h.eventually_orbitNumber_eq hK hN hN' hL' hR' hGK hZ (hQZ.late hc) hG hG' hQ₁' hQ₁''
    (hW'.symmetries_eq _ ▸ hU') (hW''.symmetries_eq _ ▸ hU'')
    (fun i => (hS i).symmetries_eq _ ▸ mem_commutingData_stretch hC (hT' i) (hT i) (hP₀ i))
    (fun i U hU t ht => ?_) (fun x y => ?_) (fun x => ?_) fun x => ?_
  rotate_left
  · obtain ⟨u, hu, h2⟩ := exists_lengthened_left_eq hX S (ha i) (t := t + 1 * c) (by
      have h3 := (hY i).1
      constructor <;> linarith [ht.1, ht.2])
    have h3 := mem_symmetries_of_stretch hC (hT' i) (hT i) ((hS i).symmetries_eq _ ▸ hU)
    have hr := X.pos
    exact (funext fun y => congrArg U (((hY i).2 _).trans (h2 y)) : _ = _) ▸
      hX.slice_mem (GK := fun _ => GK) h3.1 hGK.innerAutomorphisms_le
        ⟨r, ⟨hr, by linarith⟩, hUK U h3 r ⟨hr, by linarith⟩⟩ hu
  · have h2 := h.hasPairLimits_of_hasInnerLimits (fun _ => hK) hN hN' hQL' hQR' hν₀ hν₀' hQ₁' hQ₁''
      (x := x) (y := y) (.inl inferInstance)
    rwa [closure_univ, univ_prod_univ] at h2
  · simpa using hQ₁'.isCounted_one_of_hasInnerLimits le_rfl (Sum.rec (fun _ => hK) hN) hQL' hL' hν₀
      (x := x)
  · simpa using hQ₁''.isCounted_one_of_hasInnerLimits le_rfl (Sum.rec (fun _ => hK) hN') hQR' hR'
      hν₀' (x := x)
  filter_upwards [eventually_comap.1 h1, hl.eventually_ge_atTop b] with i h5 hi P hP s t
  have h8 : P.CoincidesAt () (P₀ ⟨i, hi⟩) ((), ()) := Family.CoincidesAt.of_stretch
    (hP.coincidesAt (hX.joinsEnds_lengthened S (ha i)).isIdentification_left
      (hX.joinsEnds_lengthened S (ha i)).isIdentification_right (hj ⟨i, hi⟩ () ()))
  exact (orbitNumber_late_stretch hC (hT' ⟨i, hi⟩) (hT ⟨i, hi⟩) hinn h8 (hP₀ _) hc _).symm.trans
    ((h5 ⟨i, hi⟩ rfl s t).trans (congrArg Nat.cast (ncard_orbitPairs_of_isShift hW' hW'' s t)))

end FurtherProofs.Orbifold.LongNeck
