/-
The signs of long necks of orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SwappedHalves
import Canon.Lemmas.FurtherProofs.Orbifold.Count.TrivialConditions
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CompositionNumber
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.JoinedStretching
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.ShiftedJumps
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.LimitParity
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.StretchedSigns

/-!
# The signs of long necks of orbifolds

The neck of a four-orbifold becomes longer and longer, and coherent orientations are given on the
orbifold and on both halves.  Then the signs of the linearised equations on the neck are the
products of the signs on the halves, up to one more sign for each length of the neck.  This sign is
the same for all families of metrics and perturbations.  So the numbers of solutions on the neck are
sums of products of the numbers on the halves, up to this sign.

## Main definition

* `FurtherProofs.Orbifold.LongNeck.IsNeckSign`: **the signs of longer and longer necks**.

## Main result

* `FurtherProofs.Orbifold.LongNeck.IsNeckSign.eventually_number_eq`: **the numbers of
  solutions** of joined families.
-/

open scoped Topology
open Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

open QuaternionBundle
open FurtherProofs.InstantonKnot (Orientation Slab productSign)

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
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type}
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {X : LongNeck T' s T'' s' T r} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {Q : Perturbation F} {Q' : Perturbation F'}
  {Q'' : Perturbation F''} {q : κ ⊕ κ' → ℕ} {q' : η ⊕ κ → ℕ} {q'' : η ⊕ κ' → ℕ}
  {d : ∀ k, (Sum.elim N N' k).CriticalClass → ZMod 2}
  {d' : ∀ k, (Sum.elim K N k).CriticalClass → ZMod 2}
  {d'' : ∀ k, (Sum.elim K N' k).CriticalClass → ZMod 2} {o : ∀ k, (Sum.elim N N' k).Signs}
  {o' : ∀ k, (Sum.elim K N k).Signs} {o'' : ∀ k, (Sum.elim K N' k).Signs}

/-- The signs in the frames of the metric for which the neck is longer by `a`. -/
abbrev JoinsEnds.longerSigns (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W) (S : Slab r)
    {a : ℝ} (ha : 0 ≤ a) (σ : W.SignSystem Q q d o) {Λ : Type} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ} (hP : P.IsOver W Q)
    (x : ∀ k, (Sum.elim N N' k).CriticalClass) :
    (hX.longerFrames hW S ha P).Signs ((hX.longerEnds hW S ha).withLimits x) :=
  σ.stretch hP (W.isEndSystem.isCompact_le 0)
    (fun x hx => hX.longer_eq_one_of_time_pos S ha hW x (not_le.1 hx))
    (hX.longer_eq_one_of_time_pos S ha hW) x

section Signs

variable (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W) (S : Slab r) {ι : Type*}
  (l : Filter ι) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (σ : W.SignSystem Q q d o)
  (σ' : W'.SignSystem Q' q' d' o') (σ'' : W''.SignSystem Q'' q'' d'' o'')

/-- On longer and longer necks the signs for families which are joined from `P'` and `P''` are the
products of the signs on the halves, with the right half first, and of `χ i`. -/
def IsNeckSignFor {Λ' Λ'' : Type} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
    [FiniteDimensional ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [FiniteDimensional ℝ Λ'']
    {P' : Family F' Λ'} {P'' : Family F'' Λ''} (hP' : P'.IsOver W' Q') (hP'' : P''.IsOver W'' Q'')
    (χ : ι → ℤ) : Prop :=
  ∀ {P : ι → Family F (Λ' × Λ'')} (hP : ∀ i, (P i).IsOver W Q),
    (∀ᶠ i in l, ∀ l' l'', (hX.lengthened S (ha i)).IsJoinedAt (hX.longerFrames hW S (ha i) (P i))
      (l', l'') P' l' P'' l'') →
    ∀ (l' : Λ') (l'' : Λ'') (B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B})
      (B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}), (∀ k, B (.inl k) = B' (.inl k)) →
      ∃ U' ∈ 𝓝 l', ∃ U'' ∈ 𝓝 l'', Orientation.IsGlued l
        (fun i => (hX.longerPieces (a := a i) S (ha i)).swap) (fun i _ _ => χ i)
        (fun i => (hX.longerEnds hW S (ha i)).nearSigns (hX.longerSigns hW S (ha i) σ (hP i))
          (U' ×ˢ U'') (outerLimits B B'))
        (W''.nearSigns (σ''.signs hP'') U'' B') (W'.nearSigns (σ'.signs hP') U' B)

/-- **The signs `χ i` of longer and longer necks**, for all families on the halves whose metrics do
not change on the ends. -/
def IsNeckSign (χ : ι → ℤ) : Prop :=
  ∀ {Λ' Λ'' : Type} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ']
    [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [FiniteDimensional ℝ Λ''] {P' : Family F' Λ'}
    {P'' : Family F'' Λ''} (hP' : P'.IsOver W' Q') (hP'' : P''.IsOver W'' Q''),
    (∀ l x, 0 < W'.time x → (P'.metric l).toFun x = 1) →
    (∀ l x, 0 < W''.time x → (P''.metric l).toFun x = 1) →
      IsNeckSignFor hX hW S l ha σ σ' σ'' hP' hP'' χ

end Signs

omit [T2Space M] in
/-- Connections with given limits have the same signs if the ends begin at other times. -/
private theorem exists_sameAt [Finite κ] {ε : κ → ℝ} {W W' : F.Ends N ε} (h : W.IsShift W')
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}
    (o : ∀ x, P.Signs (W.withLimits x)) {U : Set Λ} {B : ∀ k, {B // (N k).term.IsCritical B}}
    (z' : T.FieldSpace {z : Λ × (M → FormSpace) | z.1 ∈ U ∧ z.2 ∈ W'.near B}) :
    ∃ z, (W'.nearSigns (h.signs o) U B).SameAt z' (W.nearSigns o U B) z :=
  ⟨⟨z'.1, z'.2.1, (h.near_eq B).subset z'.2.2⟩, rfl, fun _ _ _ _ _ => rfl⟩

section

variable {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {Q : Perturbation F} {q : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2} {o : ∀ k, (N k).Signs}
  (σ : W.SignSystem Q q d o) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {P : Family F Λ} (hP : P.IsOver W Q) {G : T.Stretch} {K : Set M}
  (hK : IsCompact K) (hG : ∀ x ∉ K, G.toFun x = 1) (hW : ∀ x, 0 < W.time x → G.toFun x = 1) {c : ℝ}
  (hc : 0 ≤ c) {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [Subsingleton Φ]
  {C : Λ → (M → FormSpace) → Φ} {x : ∀ k, (N k).CriticalClass}

/-- The numbers of solutions in other frames with later ends. -/
theorem number_late_stretch (U : Set Λ) : ((P.stretch hK hG).problem C).number
      {z | z.2 ∈ ((W.stretch le_rfl hW).late hc).withLimits x ∧ z.1 ∈ U}
      (((W.stretch le_rfl hW).isShift_late hc).signs (σ.stretch hP hK hG hW) x).sgn =
    σ.number hP U x :=
  ((((σ.isCoherent_stretch hP hK hG hW).late hc).isInvariant x).number_eq_of_subsingleton C U).trans
    (((W.stretch le_rfl hW).isShift_late hc).number_signs.trans
      (σ.number_stretch hP hK hG hW U x))

omit [FiniteDimensional ℝ Λ] in
/-- Regular solutions in other frames with later ends. -/
private theorem isRegularTo_late_stretch {U : Set Λ} {k : ℤ}
    (h : ((P.stretch hK hG).problem C).IsRegularTo
      {z | z.2 ∈ ((W.stretch le_rfl hW).late hc).withLimits x ∧ z.1 ∈ U} k) :
    (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U} k := by
  have h1 := Family.isRegularTo_of_subsingleton h
  rw [((W.stretch le_rfl hW).isShift_late hc).withLimits_eq] at h1
  exact (P.isRegularTo_stretch_iff hK hG hW).1 h1

end

omit [MeasurableSpace E₁] [BorelSpace E₁] [I₁.Boundaryless] [MeasurableSpace L] [BorelSpace L]
  [T2Space L] [MeasurableSpace E₂] [BorelSpace E₂] [I₂.Boundaryless] [MeasurableSpace R]
  [BorelSpace R] [T2Space R] in
/-- Families in the frames of a longer neck are cylindrical from a later time on. -/
theorem JoinsEnds.isCylindrical_longerFrames (hX : X.JoinsEnds F W' W'')
    (hW : X.HasOuterEnds W' W'' W) (S : Slab r) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) {Λ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} (hP : P.IsCylindrical W)
    (h : ∀ l x, IsStraight (((hX.longerFrames hW S ha P).metric l).toFun x))
    (h' : (hX.longerFrames hW S ha P).IsAdapted ((hX.longerEnds hW S ha).late hc)) :
    (hX.longerFrames hW S ha P).IsCylindrical ((hX.longerEnds hW S ha).late hc) := by
  obtain ⟨ρ, h2, h3⟩ := hP.exists_isLocalOver
  have h0 : (hX.longerEnds hW S ha).time = W.time := funext fun x => sub_zero _
  have h4 (x y : M) (hxy : max ρ (W.time y) = max ρ (W.time x)) :
      max (ρ - c) (((hX.longerEnds hW S ha).late hc).time y) =
        max (ρ - c) (((hX.longerEnds hW S ha).late hc).time x) := by
    rw [Ends.time_late, Ends.time_late, max_sub_sub_right, max_sub_sub_right, h0, hxy]
  have hG (x) (hx : x ∉ {x | W.time x ≤ 0}) :=
    hX.longer_eq_one_of_time_pos S ha hW x (not_le.1 hx)
  exact ⟨h, h', ρ - c, (h2.stretch (W.isEndSystem.isCompact_le 0) hG).mono h4,
    fun m => ((h3 m).stretch (W.isEndSystem.isCompact_le 0) hG).mono h4⟩

/-- **The numbers of solutions of joined families.** -/
theorem IsNeckSign.eventually_number_eq [Unique η] [Finite κ] [Finite κ']
    [∀ k, ConnectedSpace (K k).Slice]
    {hX : X.JoinsEnds F W' W''} {hW : X.HasOuterEnds W' W'' W} {S : Slab r} {ι : Type}
    {l : Filter ι} {a : ι → ℝ} {ha : ∀ i, 0 ≤ a i} {σ : W.SignSystem Q q d o}
    {σ' : W'.SignSystem Q' q' d' o'} {σ'' : W''.SignSystem Q'' q'' d'' o''} {χ : ι → ℤ}
    (hχ : IsNeckSign hX hW S l ha σ σ' σ'' χ) (hl : Tendsto a l atTop) {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀)
    (hQ : ∀ x ∈ Q.support, ρ₀ ≤ W.time x) (hQl : Q.IsLocalOver W.time)
    (hQ₁ : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun ρ₁) (hK : ∀ k, (K k).IsMorse)
    (hN : ∀ k, (N k).IsMorse) (hN' : ∀ k, (N' k).IsMorse)
    {ν ν' : ℕ} (hL : HasIndexStep ν I₁ L) (hR : HasIndexStep ν' I₂ R)
    (hLW : ∀ U : Set L, IsClopenOnStrata I₁ U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hRW : ∀ U : Set R, IsClopenOnStrata I₂ U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
    (hJ : ∀ a b, W'.CanBeJoined W'' a b) {Λ' Λ'' : Type} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
    [FiniteDimensional ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [FiniteDimensional ℝ Λ'']
    {P' : Family F' Λ'} {P'' : Family F'' Λ''} (hP' : P'.IsOver W' Q') (hP'' : P''.IsOver W'' Q'')
    (h1' : ∀ l x, 0 < W'.time x → (P'.metric l).toFun x = 1)
    (h1'' : ∀ l x, 0 < W''.time x → (P''.metric l).toFun x = 1) {U' : Set Λ'} {U'' : Set Λ''}
    (hU' : P'.IsRegularOver W' (fun _ _ => ()) U' 0)
    (hU'' : P''.IsRegularOver W'' (fun _ _ => ()) U'' 0) :
    ∀ᶠ i in l, ∀ (P : Family F (Λ' × Λ'')) (hP : P.IsOver W Q),
      (∀ l' l'', (hX.lengthened S (ha i)).IsJoinedAt (hX.longerFrames hW S (ha i) P) (l', l'')
        P' l' P'' l'') →
      ∀ (x : ∀ k, (N k).CriticalClass) (y : ∀ k, (N' k).CriticalClass),
        (P.problem fun _ _ => ()).IsRegularTo
          {z | z.2 ∈ W.withLimits (Sum.rec x y) ∧ z.1 ∈ closure U' ×ˢ closure U''} 0 ∧
        σ.number hP (U' ×ˢ U'') (Sum.rec x y) =
          productSign Λ' Λ'' * (χ i * ∑ᶠ u : ∀ k, (K k).CriticalClass,
            σ'.number hP' U' (Sum.rec u x) * σ''.number hP'' U'' (Sum.rec u y)) := by
  classical
  rcases l.eq_or_neBot with rfl | hl0
  · exact eventually_bot
  obtain ⟨b, c, hc, s₁, s₁', P₀, r', Y, h, hP₀, hj, hY⟩ := hX.exists_isStretching hW S ha hl hρ₀ hQ
    hQl hQ₁ hU'.isCylindrical hU''.isCylindrical h1' h1''
  have hKN : ∀ k, (Sum.elim K N k).IsMorse := Sum.rec hK hN
  have hKN' : ∀ k, (Sum.elim K N' k).IsMorse := Sum.rec hK hN'
  obtain ⟨a', ha'⟩ := (W'.late hc).exists_hasParity (fun k => (hKN k).isRegular)
    h.isCylindrical_left.isAdapted h.isCylindrical_left.isStraight
  obtain ⟨a'', ha''⟩ := (W''.late hc).exists_hasParity (fun k => (hKN' k).isRegular)
    h.isCylindrical_right.isAdapted h.isCylindrical_right.isStraight
  -- families for all lengths
  obtain ⟨i₀, hi₀⟩ := (hl.eventually_ge_atTop b).exists
  let e (i : ι) : {i // b ≤ a i} := if hi : b ≤ a i then ⟨i, hi⟩ else ⟨i₀, hi₀⟩
  have he (i : {i // b ≤ a i}) : e i = i := dif_pos i.2
  have h3 := hχ hP' hP'' h1' h1'' (fun i => hP₀ (e i)) ((hl.eventually_ge_atTop b).mono
    fun i hi l' l'' => by
      rw [congrArg P₀ (he ⟨i, hi⟩)]
      exact hj ⟨i, hi⟩ l' l'')
  have hs (i : {i // b ≤ a i}) {j} (hij : j = i) {U B} (z') :
      ∃ z, (((hX.longerEnds hW S (ha i)).late hc).nearSigns
        (((hX.longerEnds hW S (ha i)).isShift_late hc).signs (hX.longerSigns hW S (ha i) σ (hP₀ i)))
          U B).SameAt z' ((hX.longerEnds hW S (ha i)).nearSigns
            (hX.longerSigns hW S (ha i) σ (hP₀ j)) U B) z := by
    subst hij
    exact exists_sameAt _ _ z'
  have h4 := h.eventually_number_eq_of_parity hK hN hN' hL hR
    ((W'.isShift_late hc).exists_time_pos hLW) ((W''.isShift_late hc).exists_time_pos hRW)
    (fun a b => (hJ a b).of_isShift (W'.isShift_late hc) (W''.isShift_late hc))
    (hU'.of_withLimits h.isCylindrical_left fun x => ⟨x, (W'.isShift_late hc).withLimits_eq x⟩)
    (hU''.of_withLimits h.isCylindrical_right fun x => ⟨x, (W''.isShift_late hc).withLimits_eq x⟩)
    ((σ'.isCoherent hP').late hc).isInvariant ((σ''.isCoherent hP'').late hc).isInvariant
    (fun i => ((σ.isCoherent_stretch (hP₀ i) _ _ _).late hc).isInvariant) ha' ha''
    (χ := fun i => χ i) fun l₁ l₂ B B' hB => by
      obtain ⟨U₁, hU₁, U₂, hU₂, h5⟩ := h3 l₁ l₂ B B' hB
      exact ⟨U₁, hU₁, U₂, hU₂, h5.of_swap tendsto_comap
        (hX.isExhausting_longerPieces S _ (hl.comp tendsto_comap)) (fun i => hs i (he i))
        (exists_sameAt _ _) (exists_sameAt _ _)
        (fun z p q S hS hi => ha' (Ends.near_subset _ _ z.2.2) hS hi)
        (fun z p q S hS hi => ha'' (Ends.near_subset _ _ z.2.2) hS hi) hY⟩
  filter_upwards [eventually_comap.1 h4, hl.eventually_ge_atTop b] with i h5 hi P hP hPj x y
  obtain ⟨h6, h7⟩ := h5 ⟨i, hi⟩ rfl x y
  have h8 (m) : P.CoincidesAt m (P₀ ⟨i, hi⟩) m := Family.CoincidesAt.of_stretch
    ((hPj m.1 m.2).coincidesAt (hX.joinsEnds_lengthened S (ha i)).isIdentification_left
      (hX.joinsEnds_lengthened S (ha i)).isIdentification_right (hj ⟨i, hi⟩ m.1 m.2))
  refine ⟨(Family.coincides h8).isRegularTo_iff.2 (isRegularTo_late_stretch _ _ _ hc h6), ?_⟩
  rw [number_late_stretch] at h7
  refine (σ.number_eq_of_coincidesAt hP (hP₀ ⟨i, hi⟩) (fun m => (h8 m).symm) _ _).trans
    (h7.trans (congrArg (fun n => productSign Λ' Λ'' * (χ i * n)) (finsum_congr fun u => ?_)))
  exact congrArg₂ (· * ·) (W'.isShift_late hc).number_signs (W''.isShift_late hc).number_signs

end FurtherProofs.Orbifold.LongNeck
