/-
The ends of a four-dimensional orbifold in another order.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CylindricalAfter
import Canon.Lemmas.FurtherProofs.Orbifold.Count.RegularFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.SlicedFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Ends

/-!
# Ends of orbifolds in another order

The ends of a four-dimensional orbifold may be listed in another way.  The equations, their
solutions and the signs stay the same.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsReindexed W' W e`: the ends `W'` are the
  ends `W` in another order.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsReindexed.signs`: the orientations.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isReindexed`: every order is possible.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsReindexed.withLimits_eq`: the connections
  with given limits.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsReindexed.isCoherent`: coherent signs.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm Orientation)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ κ' : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {N' : κ' → SliceDatum J} {ε' : κ' → ℝ}

namespace QuaternionBundle.Ends

/-- The ends `W'` are the ends `W` in another order. -/
structure IsReindexed (W' : F.Ends N' ε') (W : F.Ends N ε) (e : κ' ≃ κ) : Prop where
  slice_eq (k : κ') : N' k = N (e k)
  sign_eq (k : κ') : ε' k = ε (e k)
  time_eq : W'.time = W.time
  endAt_heq (k : κ') : HEq (W'.endAt k) (W.endAt (e k))

/-- The ends in the order given by `e`. -/
def comp (W : F.Ends N ε) (e : κ' ≃ κ) : F.Ends (fun k => N (e k)) fun k => ε (e k) where
  endAt k := W.endAt (e k)
  sign_mul_self k := W.sign_mul_self (e k)
  time := W.time
  isEndSystem := W.isEndSystem.comp e.bijective

theorem isReindexed_comp (W : F.Ends N ε) (e : κ' ≃ κ) : (W.comp e).IsReindexed W e :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, fun _ => .rfl⟩

/-- **Every order of the ends** is possible. -/
theorem exists_isReindexed (W : F.Ends N ε) (e : κ' ≃ κ) (hN : ∀ k, N' k = N (e k))
    (hε : ∀ k, ε' k = ε (e k)) : ∃ W' : F.Ends N' ε', W'.IsReindexed W e := by
  obtain rfl : N' = fun k => N (e k) := funext hN
  obtain rfl : ε' = fun k => ε (e k) := funext hε
  exact ⟨_, W.isReindexed_comp e⟩

section Pieces

/-- Necks with the same halves and the same time are the same. -/
private theorem heq_neck {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {L : Type*} [TopologicalSpace L] [OrbifoldSpace I₁ L] [I₁.Boundaryless]
    {T₁ : MetricFrame I₁ L 4} {s s₁ : M → ℝ} {s' : L → ℝ} {r : ℝ} (hs : s = s₁)
    {X : LongNeck T s T₁ s' T r} {X₁ : LongNeck T s₁ T₁ s' T r}
    (hl : X.left = X₁.left) (hr : X.right = X₁.right) (ht : X.time = X₁.time) : HEq X X₁ := by
  subst hs
  cases X
  cases X₁
  cases hl
  cases hr
  cases ht
  rfl

variable (W : F.Ends N ε) (e : κ' ≃ κ) (k : κ')

private theorem lateTimeOn_comp :
    lateTimeOn (W.comp e).time (fun k => ((W.comp e).toEnd k).toEnd) {k} =
      lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {e k} := by
  unfold lateTimeOn
  rw [biUnion_singleton, biUnion_singleton]
  rfl

/-- The neck at an end does not depend on the order of the ends. -/
private theorem neck_comp [J.Boundaryless] {r : ℝ} (hr : 0 < r) :
    HEq ((W.comp e).isEndSystem.neck k hr) (W.isEndSystem.neck (e k) hr) := by
  have h1 := W.lateTimeOn_comp e k
  refine heq_neck h1 ?_ rfl ?_
  · show OpenPartialHomeomorph.ofSet {x | lateTimeOn (W.comp e).time
      (fun k => ((W.comp e).toEnd k).toEnd) {k} x < 2 * r} _ = .ofSet
        {x | lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {e k} x < 2 * r} _
    simp only [h1]
  · exact congrArg (fun s : M → ℝ => fun x => s x - r) h1

variable [J.Boundaryless] [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [T2Space M]

/-- **Forms are cut** at an end in the same way for every order of the ends. -/
theorem pieces_comp : (W.comp e).pieces k = W.pieces (e k) ∧
    (W.comp e).piecesSwap k = W.piecesSwap (e k) := by
  have h1 {s s₁ : M → ℝ} (hs : s = s₁) {s' : ℝ × (N (e k)).Slice → ℝ} {r : ℝ}
      {X : LongNeck T s (N (e k)).frame.cylinder s' T r}
      {X₁ : LongNeck T s₁ (N (e k)).frame.cylinder s' T r} (h : HEq X X₁) (h₁ h₂ h₁' h₂') :
      X.pieces (ImaginaryForm 4) (F := F.imaginaryForms) (F' := F.imaginaryForms)
          (F'' := (N (e k)).bundle.cylinder.imaginaryForms) h₁ h₂ =
        X₁.pieces (ImaginaryForm 4) h₁' h₂' ∧
      X.swap.pieces (ImaginaryForm 4) (F := F.imaginaryForms) (F'' := F.imaginaryForms)
          (F' := (N (e k)).bundle.cylinder.imaginaryForms) h₂ h₁ =
        X₁.swap.pieces (ImaginaryForm 4) h₂' h₁' := by
    subst hs
    obtain rfl := eq_of_heq h
    exact ⟨rfl, rfl⟩
  exact ⟨funext fun r => (h1 (W.lateTimeOn_comp e k) (W.neck_comp e k r.2) _ _ _ _).1,
    funext fun r => (h1 (W.lateTimeOn_comp e k) (W.neck_comp e k r.2) _ _ _ _).2⟩

end Pieces

namespace IsReindexed

variable {W : F.Ends N ε} {W' : F.Ends N' ε'} {e : κ' ≃ κ}

/-- What holds for the ends in the order given by `e` holds for `W'`. -/
theorem elim {motive : ∀ {N' : κ' → SliceDatum J} {ε' : κ' → ℝ}, F.Ends N' ε' → Prop}
    (h : W'.IsReindexed W e) (H : motive (W.comp e)) : motive W' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain rfl : N' = fun k => N (e k) := funext h1
  obtain rfl : ε' = fun k => ε (e k) := funext h2
  have h5 : W' = W.comp e := by
    obtain ⟨w, h5, t, h6⟩ := W'
    obtain rfl : w = fun k => W.endAt (e k) := funext fun k => eq_of_heq (h4 k)
    obtain rfl : t = W.time := h3
    rfl
  exact h5 ▸ H

/-- The first order again. -/
theorem symm (h : W'.IsReindexed W e) : W.IsReindexed W' e.symm where
  slice_eq := e.forall_congr_right.1 fun k =>
    (h.slice_eq k).symm.trans (congrArg N' (e.symm_apply_apply k).symm)
  sign_eq := e.forall_congr_right.1 fun k =>
    (h.sign_eq k).symm.trans (congrArg ε' (e.symm_apply_apply k).symm)
  time_eq := h.time_eq.symm
  endAt_heq := e.forall_congr_right.1 fun k =>
    (h.endAt_heq k).symm.trans (by rw [e.symm_apply_apply])

section Limits

variable [J.Boundaryless]

/-- The limits at the ends in the given order. -/
def limits (h : W'.IsReindexed W e) (x : ∀ k, (N' k).CriticalClass) (k : κ) :
    (N k).CriticalClass :=
  cast (congrArg (fun S => S.CriticalClass) ((h.slice_eq (e.symm k)).trans
    (congrArg N (e.apply_symm_apply k)))) (x (e.symm k))

theorem limits_eq (h : W'.IsReindexed W e) {x : ∀ k, (N k).CriticalClass}
    {x' : ∀ k, (N' k).CriticalClass} (hx : ∀ k, HEq (x' k) (x (e k))) : h.limits x' = x :=
  funext fun k => eq_of_heq <| (cast_heq _ _).trans <| (hx (e.symm k)).trans <| by
    rw [e.apply_symm_apply]

theorem heq_limits (h : W'.IsReindexed W e) (x : ∀ k, (N' k).CriticalClass) (k : κ') :
    HEq (x k) (h.limits x (e k)) :=
  .symm <| (cast_heq _ _).trans <| by rw [e.symm_apply_apply]

private theorem changeSign_comp {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2}
    {x : ∀ k, (N k).CriticalClass} {k : κ'} {s : (N (e k)).CriticalClass} :
    (W.comp e).changeSign (fun k => r (e k)) (fun k => d (e k)) (fun k => x (e k)) k s =
      W.changeSign r d x (e k) s :=
  congrArg (fun a : ZMod 2 => (-1 : ℤ) ^ ((d (e k) (x (e k)) + d (e k) s) * a).val)
    (finsum_comp_equiv e (f := fun j => ∑ᶠ _ : ε j = ε (e k) ∧ r (e k) < r j, d j (x j)))

end Limits

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Family F Λ}

/-- **Cylindrical families.** -/
theorem isCylindrical (h : W'.IsReindexed W e) (hP : P.IsCylindrical W) : P.IsCylindrical W' :=
  h.elim (motive := fun W' => P.IsCylindrical W')
    ⟨hP.isStraight, hP.isAdapted.imp fun _ h k => h (e k), hP.exists_isLocalOver⟩

/-- **Cylindrical families** after a given time. -/
theorem isCylindricalAfter (h : W'.IsReindexed W e) {R : ℝ} (hP : P.IsCylindricalAfter W R) :
    P.IsCylindricalAfter W' R :=
  h.elim (motive := fun W' => P.IsCylindricalAfter W' R) ⟨hP.isStraight, hP.time_le,
    fun k => hP.isSliceTermAfter (e k), hP.isLocalOver, hP.isLocalOver_localTerm⟩

/-- **Sliced families.** -/
theorem isSlicedAfter [I.Boundaryless] (h : W'.IsReindexed W e) {R R' : ℝ}
    (hP : P.IsSlicedAfter W R R') : P.IsSlicedAfter W' R R' := by
  refine h.elim (motive := fun W' => P.IsSlicedAfter W' R R') fun l => ?_
  obtain ⟨η, Ω, t, N', J', h1, h2⟩ := hP l
  exact ⟨η, Ω, t, N', J', ⟨h1.toIsProductSystem, h1.eq_one, h1.mem, fun k => h1.exists_eq (e k)⟩,
    h2⟩

private theorem near_comp {B : ∀ k, {B // (N k).term.IsCritical B}}
    {B' : ∀ k, {B // (N (e k)).term.IsCritical B}} (hB : B' = fun k => B (e k)) :
    (W.comp e).near B' = W.near B := by
  subst hB
  ext A
  refine exists_congr fun A₀ => exists_congr fun R => and_congr_right fun _ => and_congr_right
    fun _ => ⟨fun h k => ?_, fun h k => h (e k)⟩
  obtain ⟨k, rfl⟩ := e.surjective k
  exact h k

variable [J.Boundaryless]

/-- **The connections with given limits** stay the same. -/
theorem withLimits_eq (h : W'.IsReindexed W e) {x : ∀ k, (N k).CriticalClass}
    {x' : ∀ k, (N' k).CriticalClass} (hx : ∀ k, HEq (x' k) (x (e k))) :
    W'.withLimits x' = W.withLimits x := by
  refine h.elim (motive := fun {N' ε'} W' => ∀ x' : ∀ k, (N' k).CriticalClass,
    (∀ k, HEq (x' k) (x (e k))) → W'.withLimits x' = W.withLimits x) (fun x' hx => ?_) x' hx
  obtain rfl : x' = fun k => x (e k) := funext fun k => eq_of_heq (hx k)
  ext A
  refine exists_congr fun A₀ => exists_congr fun R => and_congr_right fun _ => and_congr_right
    fun _ => ⟨fun h k => ?_, fun h k => h (e k)⟩
  obtain ⟨k, rfl⟩ := e.surjective k
  exact h k

variable [I.Boundaryless]

/-- **Regular families.** -/
theorem isRegularOver (h : W'.IsReindexed W e) {c : Λ → (M → FormSpace) → Φ} {U : Set Λ} {d : ℤ}
    (hP : P.IsRegularOver W c U d) : P.IsRegularOver W' c U d where
  isCylindrical := h.isCylindrical hP.isCylindrical
  isCondition := hP.isCondition
  isOpen := hP.isOpen
  isCompact_closure := hP.isCompact_closure
  isRegularTo x := h.withLimits_eq (h.heq_limits x) ▸ hP.isRegularTo (h.limits x)
  isRegularTo_neg x := h.withLimits_eq (h.heq_limits x) ▸ hP.isRegularTo_neg (h.limits x)
  notMem_frontier x z hz := hP.notMem_frontier (h.limits x) z
    ⟨hz.1, (h.withLimits_eq (h.heq_limits x)).subset hz.2.1, hz.2.2⟩

/-- The orientations. -/
def signs (h : W'.IsReindexed W e) (o : ∀ x, P.Signs (W.withLimits x))
    (x : ∀ k, (N' k).CriticalClass) : P.Signs (W'.withLimits x) :=
  (o (h.limits x)).mono fun _ hz => (h.withLimits_eq (h.heq_limits x)).subset hz

/-- **The numbers of solutions.** -/
theorem number_signs [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ] (h : W'.IsReindexed W e)
    {o : ∀ x, P.Signs (W.withLimits x)} {c : Λ → (M → FormSpace) → Φ} {U : Set Λ}
    {x : ∀ k, (N k).CriticalClass} {x' : ∀ k, (N' k).CriticalClass}
    (hx : ∀ k, HEq (x' k) (x (e k))) :
    (P.problem c).number {z | z.2 ∈ W'.withLimits x' ∧ z.1 ∈ U} (h.signs o x').sgn =
      (P.problem c).number {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U} (o x).sgn := by
  obtain rfl := h.limits_eq hx
  have h1 := h.withLimits_eq hx
  have h2 : (h.signs o x').sgn (Ψ := Φ) = (o (h.limits x')).sgn := by
    funext z L
    by_cases hz : z.2 ∈ W'.withLimits x'
    · exact Problem.Signs.sgn_mono _ _ hz _
    · rw [Problem.Signs.sgn, Problem.Signs.sgn, dif_neg (by exact hz), dif_neg (by exact h1 ▸ hz)]
  exact congrArg₂ (fun S f => (P.problem c).number {z | z.2 ∈ S ∧ z.1 ∈ U} f) h1 h2

private theorem sign_nearSigns (h : (W.comp e).IsReindexed W e)
    (o : ∀ x, P.Signs (W.withLimits x)) {U : Set Λ} {B : ∀ k, {B // (N k).term.IsCritical B}}
    {B' : ∀ k, {B // (N (e k)).term.IsCritical B}} (hB : B' = fun k => B (e k)) {p q : ℕ}
    (S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ))
    (z : T.FieldSpace {z : Λ × (M → FormSpace) | z.1 ∈ U ∧ z.2 ∈ (W.comp e).near B'}) :
    ((W.comp e).nearSigns (h.signs o) U B').sign z S =
      (W.nearSigns o U B).sign ⟨z.1, z.2.1, (near_comp hB).subset z.2.2⟩ S := by
  have h1 := h.limits_eq (x := fun k => ⟦B k⟧) (x' := fun k => ⟦B' k⟧) fun k => by rw [hB]
  have h2 {x x' : ∀ k, (N k).CriticalClass} (hx : x = x') (h : z.1.2 ∈ W.withLimits x)
      (h' : z.1.2 ∈ W.withLimits x') : (o x).sign ⟨z.1, h⟩ S = (o x').sign ⟨z.1, h'⟩ S := by
    subst hx
    rfl
  exact h2 h1 _ _

variable [T2Space M]

open Classical in
/-- **Coherent signs.** -/
theorem isCoherent (h : W'.IsReindexed W e) {r : κ → ℕ} {r' : κ' → ℕ} (hr : ∀ k, r' k = r (e k))
    {d : ∀ k, (N k).CriticalClass → ZMod 2} {d' : ∀ k, (N' k).CriticalClass → ZMod 2}
    (hd : ∀ k, HEq (d' k) (d (e k))) {o₀ : ∀ k, (N k).Signs} {o₀' : ∀ k, (N' k).Signs}
    (ho₀ : ∀ k, HEq (o₀' k) (o₀ (e k))) {o : ∀ x, P.Signs (W.withLimits x)}
    (ho : W.IsCoherent r d o₀ P o) : W'.IsCoherent r' d' o₀' P (h.signs o) := by
  refine h.elim (motive := fun {N' ε'} W' => ∀ (h : W'.IsReindexed W e)
    (d' : ∀ k, (N' k).CriticalClass → ZMod 2) (o₀' : ∀ k, (N' k).Signs),
      (∀ k, HEq (d' k) (d (e k))) → (∀ k, HEq (o₀' k) (o₀ (e k))) →
        W'.IsCoherent r' d' o₀' P (h.signs o))
        (fun h d' o₀' hd ho₀ => ?_) h d' o₀' hd ho₀
  obtain rfl : r' = fun k => r (e k) := funext hr
  obtain rfl : d' = fun k => d (e k) := funext fun k => eq_of_heq (hd k)
  obtain rfl : o₀' = fun k => o₀ (e k) := funext fun k => eq_of_heq (ho₀ k)
  have h0 (B : ∀ k, {B // (N (e k)).term.IsCritical B}) :
      ∃ B' : ∀ k, {B // (N k).term.IsCritical B}, B = fun k => B' (e k) :=
    ⟨e.piCongrLeft (fun k => {B // (N k).term.IsCritical B}) B, funext fun k =>
      (e.piCongrLeft_apply_apply (fun k => {B // (N k).term.IsCritical B}) B k).symm⟩
  have h1 (B : ∀ k, {B // (N k).term.IsCritical B}) (k : κ') (C) :
      update (fun k => B (e k)) k C = fun j => update B (e k) C (e j) :=
    (update_comp_eq_of_injective' B e.injective k C).symm
  refine ⟨fun x g z z' hz hz' => ?_, fun l B k C hk => ?_, fun l B k C hk => ?_⟩
  · exact ho.isInvariant (h.limits x) g ⟨z.1, (h.withLimits_eq (h.heq_limits x)).subset z.2⟩
      ⟨z'.1, (h.withLimits_eq (h.heq_limits x)).subset z'.2⟩ hz hz'
  · obtain ⟨B, rfl⟩ := h0 B
    obtain ⟨U, hU, h2⟩ := ho.incoming l B C hk
    refine ⟨U, hU, (congrArg (fun P => Orientation.IsGlued atTop P _ _ _ _)
      (W.pieces_comp e k).1).mpr fun z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ hS₁ hS₂ => ?_⟩
    refine (h2 ⟨z₁.1, z₁.2.1, (near_comp rfl).subset z₁.2.2⟩ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ hS₁
      hS₂).imp fun _ h3 => ⟨h3.1, h3.2.mono fun i h3 z hz => ?_⟩
    refine (sign_nearSigns h o (h1 B k C) _ z).trans ((h3 ⟨z.1, z.2.1,
      (near_comp (h1 B k C)).subset z.2.2⟩ hz).trans ?_)
    exact congrArg₂ (· * ·) (congrArg _ changeSign_comp.symm)
      (congrArg (· * _) (sign_nearSigns h o rfl S₁ z₁).symm)
  · obtain ⟨B, rfl⟩ := h0 B
    obtain ⟨U, hU, h2⟩ := ho.outgoing l B C hk
    refine ⟨U, hU, (congrArg (fun P => Orientation.IsGlued atTop P _ _ _ _)
      (W.pieces_comp e k).2).mpr fun z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ hS₁ hS₂ => ?_⟩
    refine (h2 z₁ ⟨z₂.1, z₂.2.1, (near_comp rfl).subset z₂.2.2⟩ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ hS₁
      hS₂).imp fun _ h3 => ⟨h3.1, h3.2.mono fun i h3 z hz => ?_⟩
    refine (sign_nearSigns h o (h1 B k C) _ z).trans ((h3 ⟨z.1, z.2.1,
      (near_comp (h1 B k C)).subset z.2.2⟩ hz).trans ?_)
    exact congrArg₂ (· * ·) (congrArg _ changeSign_comp.symm)
      (congrArg₂ (· * ·) rfl (sign_nearSigns h o rfl S₂ z₂).symm)

end IsReindexed

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
