/-
The signs of long necks for one pair of families.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.FormerFrames
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.OuterFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SignLaw
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.UniversalSign

/-!
# Signs of long necks for one pair of families

Families of metrics and perturbations are given on both halves of a four-manifold with a long neck,
with coherent orientations.  By the union law the signs on longer and longer necks are products of
the signs on the halves, up to one more sign for each length of the neck.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.ChangesBy`: functions of the limits which change like the
  degrees.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.exists_isNeckSignFor`: **the signs of longer and longer
  necks** for one pair of families.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

open QuaternionBundle

/-- The function `a` of the limits changes with each limit `x k` like `d k`. -/
def ChangesBy {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {κ : Type*} [DecidableEq κ] {N : κ → SliceDatum J}
    (d : ∀ k, (N k).CriticalClass → ZMod 2) (a : (∀ k, (N k).CriticalClass) → ZMod 2) : Prop :=
  ∀ x k t, a (Function.update x k t) + a x = d k (x k) + d k t

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  [T2Space L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R]
  [T2Space R] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type}
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ} {X : LongNeck T' s T'' s' T r}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {Q : Perturbation F} {Q' : Perturbation F'}
  {Q'' : Perturbation F''} {q : κ ⊕ κ' → ℕ} {q' : η ⊕ κ → ℕ} {q'' : η ⊕ κ' → ℕ}
  {Λ' Λ'' : Type} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ']
  [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [FiniteDimensional ℝ Λ'']

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [J.Boundaryless] [FiniteDimensional ℝ Λ'] in
/-- Connections with given limits have the same signs if the ends begin at other times. -/
private theorem exists_sameAt {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ}
    {W W' : F.Ends N ε} (h : W.IsShift W') {P : Family F Λ'} (o : ∀ x, P.Signs (W.withLimits x))
    {U : Set Λ'} {B : ∀ k, {B // (N k).term.IsCritical B}}
    (z : T.FieldSpace {z : Λ' × (M → FormSpace) | z.1 ∈ U ∧ z.2 ∈ W.near B}) :
    ∃ z', (W.nearSigns o U B).SameAt z (W'.nearSigns (h.signs o) U B) z' :=
  ⟨⟨z.1, z.2.1, (h.near_eq B).superset z.2.2⟩, rfl, fun _ _ _ _ _ => rfl⟩

/-- The parities of the indices change with the limits like their degrees. -/
private theorem changesBy {κ : Type*} [Fintype κ] [DecidableEq κ] {N : κ → SliceDatum J} {ε : κ → ℝ}
    {W : F.Ends N ε} {P : Family F Λ'} (hP : P.IsCylindrical W) (hN : ∀ k, (N k).term.IsRegular)
    (hd : ∀ m x, ((P.metric m).toFun x).PosDef) {a : (∀ k, (N k).CriticalClass) → ZMod 2}
    (ha : W.HasParity P a) {d : ∀ k, (N k).CriticalClass → ZMod 2}
    (hN' : ∀ k, (N k).cylinder.HasParity ((N k).family Unit) fun x =>
      d k (x (.inl 0)) + d k (x (.inr 0))) : ChangesBy d a := fun x k t => by
  have h1 := Ends.parity_update_add hP hN (hd 0) ha hN' (fun j => (x j).out) k t.out
  have h2 : (fun j => (⟦Function.update (fun j => (x j).out) k t.out j⟧ : (N j).CriticalClass)) =
      Function.update x k t := by
    funext j
    rcases eq_or_ne j k with rfl | hj
    · rw [Function.update_self, Function.update_self, Quotient.out_eq]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj, Quotient.out_eq]
  rw [h2] at h1
  simpa only [Quotient.out_eq] using h1

open Classical in
/-- Orientations which are glued for one choice of the joined families are so for all. -/
private theorem isNeckSignFor_of_isGlued [Finite η] [Finite κ] [Finite κ']
    {d : ∀ k, (Sum.elim N N' k).CriticalClass → ZMod 2}
    {d' : ∀ k, (Sum.elim K N k).CriticalClass → ZMod 2}
    {d'' : ∀ k, (Sum.elim K N' k).CriticalClass → ZMod 2} {o : ∀ k, (Sum.elim N N' k).Signs}
    {o' : ∀ k, (Sum.elim K N k).Signs} {o'' : ∀ k, (Sum.elim K N' k).Signs}
    {hX : X.JoinsEnds F W' W''} {hW : X.HasOuterEnds W' W'' W} {S : Slab r} {ι : Type*}
    {l : Filter ι} {a : ι → ℝ} {ha : ∀ i, 0 ≤ a i} (hl : Tendsto a l atTop)
    {σ : W.SignSystem Q q d o} {σ' : W'.SignSystem Q' q' d' o'}
    {σ'' : W''.SignSystem Q'' q'' d'' o''} {P' : Family F' Λ'} {P'' : Family F'' Λ''}
    {hP' : P'.IsOver W' Q'} {hP'' : P''.IsOver W'' Q''}
    {b c : ℝ} (hc : 0 ≤ c) {P₀ : {i // b ≤ a i} → Family F (Λ' × Λ'')}
    (hP₀ : ∀ i, (P₀ i).IsOver W Q)
    (hj : ∀ (i : {i // b ≤ a i}) l' l'', (hX.lengthened S (ha i)).IsJoinedAt
      (hX.longerFrames hW S (ha i) (P₀ i)) (l', l'') P' l' P'' l'') {χ : {i // b ≤ a i} → ℤ}
    (h : ∀ (l' : Λ') (l'' : Λ'') (B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B})
      (B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}), (∀ k, B (.inl k) = B' (.inl k)) →
      ∃ U' ∈ 𝓝 l', ∃ U'' ∈ 𝓝 l'', Orientation.IsGlued (comap Subtype.val l)
        (fun i : {i // b ≤ a i} => (hX.longerPieces (a := a i) S (ha i)).swap) (fun i _ _ => χ i)
        (fun i => ((hX.longerEnds hW S (ha i)).late hc).nearSigns
          (((hX.longerEnds hW S (ha i)).isShift_late hc).signs
            (hX.longerSigns hW S (ha i) σ (hP₀ i))) (U' ×ˢ U'') (outerLimits B B'))
        ((W''.late hc).nearSigns ((W''.isShift_late hc).signs (σ''.signs hP'')) U'' B')
        ((W'.late hc).nearSigns ((W'.isShift_late hc).signs (σ'.signs hP')) U' B)) :
    IsNeckSignFor hX hW S l ha σ σ' σ'' hP' hP''
      fun i => if hi : b ≤ a i then χ ⟨i, hi⟩ else 1 := by
  intro P hP hjP l' l'' B B' hB
  obtain ⟨U', hU', U'', hU'', h1⟩ := h l' l'' B B' hB
  refine ⟨U', hU', U'', hU'', ?_⟩
  have h2 := h1.of_sameAt (hX.isExhausting_longerPieces S _ (hl.comp tendsto_comap)).swap
    (exists_sameAt _ _) (exists_sameAt _ _) (o' := fun i : {i // b ≤ a i} =>
      (hX.longerEnds hW S (ha i)).nearSigns (hX.longerSigns hW S (ha i) σ (hP i)) (U' ×ˢ U'')
        (outerLimits B B')) (by
    filter_upwards [hjP.comap _] with i h3 z
    obtain ⟨C, hC⟩ := (hX.longerEnds hW S (ha i)).isEndSystem.exists_isSobolevPiece_univ
    have h4 := (h3 z.1.1.1 z.1.1.2).coincidesAt
      (hX.joinsEnds_lengthened S (ha i)).isIdentification_left
      (hX.joinsEnds_lengthened S (ha i)).isIdentification_right (hj i _ _)
    exact ⟨⟨z.1, z.2.1, (((hX.longerEnds hW S (ha i)).isShift_late hc).near_eq _).superset z.2.2⟩,
      h4.operator_eq ((F.stretch _).imaginaryForms.isEmbedded hC) _, fun _ _ _ hS hi =>
        σ.sign_stretch_eq (hP i) _ _ _ (hP₀ i) h4.of_stretch
          ((hX.longerEnds hW S (ha i)).near_subset _ z.2.2) hS hi⟩)
  intro z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂
  refine (h2 z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂).imp fun δ h3 => ⟨h3.1, ?_⟩
  filter_upwards [eventually_comap.1 h3.2, hl.eventually_ge_atTop b] with i h4 hi
  rw [dif_pos hi]
  exact h4 ⟨i, hi⟩ rfl

/-- **One pair of families** has signs on longer and longer necks. -/
theorem exists_isNeckSignFor [Finite η] [Finite κ] [Finite κ'] [∀ k, ConnectedSpace (K k).Slice]
    [DecidableEq η] [DecidableEq κ] [DecidableEq κ'] (hX : X.JoinsEnds F W' W'')
    (hW : X.HasOuterEnds W' W'' W) (S : Slab r) {ι : Type*} {l : Filter ι} {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hl : Tendsto a l atTop) {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀)
    (hQ : ∀ x ∈ Q.support, ρ₀ ≤ W.time x) (hQl : Q.IsLocalOver W.time)
    (hQ₁ : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun ρ₁) (hK : ∀ k, (K k).term.IsRegular)
    (hN : ∀ k, (N k).term.IsRegular) (hN' : ∀ k, (N' k).term.IsRegular) (hE₁ : finrank ℝ E₁ = 4)
    (hE₂ : finrank ℝ E₂ = 4) (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3)
    {dK : ∀ k, (K k).CriticalClass → ZMod 2} {dN : ∀ k, (N k).CriticalClass → ZMod 2}
    {dN' : ∀ k, (N' k).CriticalClass → ZMod 2}
    (hdK : ∀ k, (K k).cylinder.HasParity ((K k).family Unit) fun x =>
      dK k (x (.inl 0)) + dK k (x (.inr 0)))
    (hdN : ∀ k, (N k).cylinder.HasParity ((N k).family Unit) fun x =>
      dN k (x (.inl 0)) + dN k (x (.inr 0)))
    (hdN' : ∀ k, (N' k).cylinder.HasParity ((N' k).family Unit) fun x =>
      dN' k (x (.inl 0)) + dN' k (x (.inr 0)))
    (hq : ∀ (a' : (∀ k, (Sum.elim K N k).CriticalClass) → ZMod 2)
      (a'' : (∀ k, (Sum.elim K N' k).CriticalClass) → ZMod 2), ChangesBy (Sum.rec dK dN) a' →
        ChangesBy (Sum.rec dK dN') a'' → IsUnionDegree ε ε' q' q'' q dK dN dN' a' a''
          fun z x y => a' (Sum.rec z x) * a'' (Sum.rec z y))
    {oK : ∀ k, (K k).Signs} {oN : ∀ k, (N k).Signs} {oN' : ∀ k, (N' k).Signs}
    (σ : W.SignSystem Q q (Sum.rec dN dN') (Sum.rec oN oN'))
    (σ' : W'.SignSystem Q' q' (Sum.rec dK dN) (Sum.rec oK oN))
    (σ'' : W''.SignSystem Q'' q'' (Sum.rec dK dN') (Sum.rec oK oN')) {P' : Family F' Λ'}
    {P'' : Family F'' Λ''} (hP' : P'.IsOver W' Q') (hP'' : P''.IsOver W'' Q'')
    (h1' : ∀ m x, 0 < W'.time x → (P'.metric m).toFun x = 1)
    (h1'' : ∀ m x, 0 < W''.time x → (P''.metric m).toFun x = 1) :
    ∃ χ : ι → ℤ, (∀ i, χ i * χ i = 1) ∧ IsNeckSignFor hX hW S l ha σ σ' σ'' hP' hP'' χ := by
  classical
  have := Fintype.ofFinite η
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite κ'
  rcases l.eq_or_neBot with rfl | hl0
  · exact ⟨1, fun _ => rfl, fun _ _ _ _ _ _ _ => ⟨univ, univ_mem, univ, univ_mem,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => ⟨1, one_pos, eventually_bot⟩⟩⟩
  obtain ⟨b, c, hc, s₁, s₁', P₀, r', Y, h, hP₀, hj, hY⟩ := hX.exists_isStretching hW S ha hl hρ₀ hQ
    hQl hQ₁ hP'.toIsCylindrical hP''.toIsCylindrical h1' h1''
  have hb := hl.eventually_ge_atTop b
  have hl1 : (comap (Subtype.val : {i // b ≤ a i} → ι) l).NeBot :=
    hl0.comap_of_range_mem (hb.mono fun i hi => ⟨⟨i, hi⟩, rfl⟩)
  have hcyl (i : {i // b ≤ a i}) :
      (hX.longerFrames hW S (ha i) (P₀ i)).IsCylindrical ((hX.longerEnds hW S (ha i)).late hc) := by
    obtain ⟨ρ, h2, h3⟩ := (hP₀ i).exists_isLocalOver
    have h0 : (hX.longerEnds hW S (ha i)).time = W.time := funext fun x => sub_zero _
    have h4 (x y : M) (hxy : max ρ (W.time y) = max ρ (W.time x)) :
        max (ρ - c) (((hX.longerEnds hW S (ha i)).late hc).time y) =
          max (ρ - c) (((hX.longerEnds hW S (ha i)).late hc).time x) := by
      rw [Ends.time_late, Ends.time_late, max_sub_sub_right, max_sub_sub_right, h0, hxy]
    have hG (x) (hx : x ∉ {x | W.time x ≤ 0}) :=
      hX.longer_eq_one_of_time_pos S (ha i) hW x (not_le.1 hx)
    exact ⟨h.posDef i, h.isAdapted i, ρ - c, (h2.stretch (W.isEndSystem.isCompact_le 0) hG).mono h4,
      fun m => ((h3 m).stretch (W.isEndSystem.isCompact_le 0) hG).mono h4⟩
  obtain ⟨a', ha'⟩ := Ends.exists_hasParity hE₁ hE' (W'.late hc) (Sum.rec hK hN)
    h.isCylindrical_left.isAdapted h.isCylindrical_left.posDef
  obtain ⟨a'', ha''⟩ := Ends.exists_hasParity hE₂ hE' (W''.late hc) (Sum.rec hK hN')
    h.isCylindrical_right.isAdapted h.isCylindrical_right.posDef
  have hc' : ChangesBy (Sum.rec dK dN) a' := changesBy h.isCylindrical_left (Sum.rec hK hN)
    h.isCylindrical_left.posDef ha' (Sum.rec hdK hdN)
  have hc'' : ChangesBy (Sum.rec dK dN') a'' := changesBy h.isCylindrical_right (Sum.rec hK hN')
    h.isCylindrical_right.posDef ha'' (Sum.rec hdK hdN')
  obtain ⟨χ, hχ, h2⟩ := h.exists_isGlued hcyl hE hE' hK hN hN' h.isCylindrical_left.posDef
    h.isCylindrical_right.posDef h.posDef hdK hdN hdN' ((σ'.isCoherent hP').late hc)
    ((σ''.isCoherent hP'').late hc) (fun i => (σ.isCoherent_stretch (hP₀ i) _ _ _).late hc) ha' ha''
    (hq a' a'' hc' hc'')
  refine ⟨fun i => if hi : b ≤ a i then χ ⟨i, hi⟩ else 1, fun i => ?_,
    isNeckSignFor_of_isGlued hl hc hP₀ hj fun l' l'' B B' hB => ?_⟩
  · dsimp only
    split_ifs
    exacts [hχ _, rfl]
  obtain ⟨U', hU', U'', hU'', h3⟩ := h2 l' l'' B B' hB
  obtain ⟨i₀⟩ : Nonempty {i // b ≤ a i} := (comap Subtype.val l).nonempty_of_neBot
  have h4 := (h3.of_isClose (isExhausting_pieces (ImaginaryForm 4) Y h.tendsto
    (Y i₀).isNeckTime_left.contMDiff.continuous.measurable
    (Y i₀).isNeckTime_right.contMDiff.continuous.measurable _ _)
    fun δ hδ => (hY δ hδ).mono fun _ h => h.symm).swap
      (hX.isExhausting_longerPieces S _ (hl.comp tendsto_comap))
      (a := fun _ => a' fun k => ⟦B k⟧) (b := fun _ => a'' fun k => ⟦B' k⟧)
      (fun z p q S hS hi => ha' (Ends.near_subset _ _ z.2.2) hS hi)
      (fun z p q S hS hi => ha'' (Ends.near_subset _ _ z.2.2) hS hi)
  have h5 : (Sum.rec (fun k => ⟦B (.inl k)⟧) fun k => ⟦B (.inr k)⟧ :
      ∀ k, (Sum.elim K N k).CriticalClass) = fun k => ⟦B k⟧ :=
    funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have h6 : (Sum.rec (fun k => ⟦B (.inl k)⟧) fun k => ⟦B' (.inr k)⟧ :
      ∀ k, (Sum.elim K N' k).CriticalClass) = fun k => ⟦B' k⟧ :=
    funext (Sum.rec (fun k => congrArg _ (hB k)) fun _ => rfl)
  exact ⟨U', hU', U'', hU'', h4.of_eq rfl (funext fun i => funext₂ fun _ _ =>
    (congrArg₂ (fun u v => (-1) ^ ((a' fun k => ⟦B k⟧) * a'' fun k => ⟦B' k⟧).val *
      (χ i * (-1) ^ (a' u * a'' v).val)) h5 h6).trans (by
        rw [mul_left_comm, neg_one_pow_mul_self, mul_one]))⟩

end FurtherProofs.InstantonKnot.LongNeck
