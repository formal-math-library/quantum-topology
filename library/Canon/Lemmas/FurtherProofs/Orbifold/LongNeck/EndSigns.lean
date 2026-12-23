/-
The signs at a long neck in an end of a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.EndSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CoordinateChange
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.EndCuts
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.EndStretching
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.OuterLimits
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.SplitLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.LimitParity

/-!
# Signs at a neck in an end

A far part of an end of a four-orbifold is a long neck between the orbifold and the cylinder over
the end.  Coherent signs on the orbifold are glued there from those on the two halves.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.splitSigns`: the signs with one end first.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.outerSigns`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.outerSignsSwap`: the signs at the outer ends
  of the neck.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsCoherent.isGlued_endNeck`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsCoherent.isGlued_swap_endNeck`: coherent
  signs are glued.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Filter Manifold MeasureTheory
open FurtherProofs.InstantonKnot
  (ImaginaryForm Orientation Pieces joinAt joinAt_eq_self joinAt_eq_update joinAt_of_ne
  joinAt_self)
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.Orbifold.SliceDatum (limits)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The limits of a connection on a cylinder. -/
private theorem limits_eq {N : SliceDatum J} (B C : {B // N.term.IsCritical B}) :
    limits ⟦B⟧ ⟦C⟧ = fun i => ⟦(fun | .inl _ => B | .inr _ => C : ∀ i, {B //
      (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) i).term.IsCritical B}) i⟧ := by
  funext i
  rcases i with i | i <;> rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

open Classical in
/-- The sign of a change of the limit is that of the change back. -/
private theorem changeSign_update (W : F.Ends N ε) (r : κ → ℕ)
    (d : ∀ k, (N k).CriticalClass → ZMod 2) (x : ∀ k, (N k).CriticalClass) {k : κ}
    (s : (N k).CriticalClass) :
    W.changeSign r d (update x k s) k (x k) = W.changeSign r d x k s := by
  have h1 : (∑ᶠ (j) (_ : ε j = ε k ∧ r k < r j), d j (update x k s j)) =
      ∑ᶠ (j) (_ : ε j = ε k ∧ r k < r j), d j (x j) := by
    refine finsum_congr fun j => finsum_congr fun hj => ?_
    rw [update_of_ne]
    rintro rfl
    exact hj.2.false
  rw [QuaternionBundle.Ends.changeSign, QuaternionBundle.Ends.changeSign, update_self, add_comm, h1]

variable [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

namespace QuaternionBundle.Ends

variable (W : F.Ends N ε) {k : κ} {σ : ℝ} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {P : Family F Λ}

/-- The orientations, the end `k` first. -/
def splitSigns (hσ : ε k = σ) (o : ∀ x, P.Signs (W.withLimits x)) (x : ∀ i, (Sum.elim
    (fun _ : Fin 1 => N k) (fun j : {j // j ≠ k} => N j) i).CriticalClass) :
    P.Signs ((W.split k hσ).withLimits x) :=
  (o _).mono fun _ hz => (W.withLimits_split hσ x).subset hz

variable {W}

/-- The orientations depend on the limits only. -/
private theorem sign_congr {o : ∀ x, P.Signs (W.withLimits x)} {x y : ∀ k, (N k).CriticalClass}
    (h : x = y) {z : Λ × (M → FormSpace)} (hx : z.2 ∈ W.withLimits x) (hy : z.2 ∈ W.withLimits y)
    {p q : ℕ} (S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)) :
    (o x).sign ⟨z, hx⟩ S = (o y).sign ⟨z, hy⟩ S := by
  subst h
  rfl

variable [Finite κ] {Λ' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] (e : Λ' ≃L[ℝ] Λ)
  {hσ : ε k = σ}

/-- The orientations at the outer ends of the neck at an outgoing end. -/
def outerSigns {W₁ : F.Ends (Sum.elim (fun j : {j // j ≠ k} => N j) fun _ : Fin 1 => N k)
    (Sum.elim (fun j => ε j) fun _ => σ)} (h : (W.split k hσ).swap.IsShift W₁)
    (o : ∀ x, P.Signs (W.withLimits x)) (x : ∀ i, (Sum.elim (fun j : {j // j ≠ k} => N j)
      (fun _ : Fin 1 => N k) i).CriticalClass) : (P.comp e.contDiff).Signs (W₁.withLimits x) :=
  ((W.splitSigns hσ o (Sum.rec (fun i => x (.inr i)) fun j => x (.inl j))).change e).mono
    fun _ hz => (withLimits_swap _ x).subset ((h.withLimits_eq x).subset hz)

/-- The orientations at the outer ends of the neck at an incoming end. -/
def outerSignsSwap {W₁ : F.Ends (Sum.elim (fun _ : Fin 1 => N k) fun j : {j // j ≠ k} => N j)
    (Sum.elim (fun _ => σ) fun j => ε j)} (h : (W.split k hσ).IsShift W₁)
    (o : ∀ x, P.Signs (W.withLimits x)) (x : ∀ i, (Sum.elim (fun _ : Fin 1 => N k)
      (fun j : {j // j ≠ k} => N j) i).CriticalClass) :
    (P.comp e.contDiff).Signs (W₁.withLimits x) :=
  ((W.splitSigns hσ o x).change e).mono fun _ hz => (h.withLimits_eq x).subset hz

/-- The orientations, the two kinds of ends in the other order. -/
def swapSigns {κ' : Type*} {N' : κ' → SliceDatum J} {ε' : κ' → ℝ}
    {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} (o : ∀ x, P.Signs (W.withLimits x))
    (x : ∀ k, (Sum.elim N' N k).CriticalClass) : P.Signs (W.swap.withLimits x) :=
  (o (Sum.rec (fun k => x (.inr k)) fun k => x (.inl k))).mono
    fun _ hz => (withLimits_swap W x).subset hz

variable [T2Space M]

omit [Finite κ] in
/-- The pieces of a neck at an end. -/
theorem pieces_endNeck {r : ℝ} (hr : 0 < r)
    (h' : F.imaginaryForms.IsIdentification F.imaginaryForms (W.endNeck k hr).left)
    (h'' : (N k).bundle.cylinder.imaginaryForms.IsIdentification F.imaginaryForms
      (W.endNeck k hr).right) :
    (W.endNeck k hr).pieces (ImaginaryForm 4) h' h'' = W.pieces k ⟨r, hr⟩ :=
  (W.isEndSystem.neck k hr).pieces_late (ImaginaryForm 4) _ _

omit [Finite κ] in
/-- The pieces in the other order. -/
private theorem swap_piecesSwap (r : Ioi (0 : ℝ)) : (W.piecesSwap k r).swap = W.pieces k r :=
  (congrArg Pieces.swap (W.isEndSystem.piecesSwap_eq (ImaginaryForm 4) _ _ r)).trans
    (Pieces.swap_swap _)

variable {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}
  {o : ∀ x, P.Signs (W.withLimits x)} {a : (∀ k, (N k).CriticalClass) → ZMod 2}
  {a₀ : (∀ i, (Sum.elim (fun _ : Fin 1 => N k) (fun _ : Fin 1 => N k) i).CriticalClass) → ZMod 2}

/-- Coherent signs at a neck in an outgoing end. -/
private theorem IsCoherent.isGlued_piecesSwap (ho : W.IsCoherent r d o₀ P o) (ha : W.HasParity P a)
    (ha₀ : (N k).cylinder.HasParity ((N k).family Unit) a₀) (hk : ε k = 1) {r₀ : ℝ} (h₀ : 0 ≤ r₀)
    {W₁ : Ioi r₀ → F.Ends (Sum.elim (fun j : {j // j ≠ k} => N j) fun _ : Fin 1 => N k)
      (Sum.elim (fun j => ε j) fun _ => 1)} (hW₁ : ∀ r, (W.split k hk).swap.IsShift (W₁ r))
    {P' : Ioi r₀ → Pieces _ _ _ _} (hP' : ∀ r, P' r = W.pieces k ⟨r, h₀.trans_lt r.2⟩) (l : Λ)
    (B : ∀ j, {B // (N j).term.IsCritical B}) (C : {B // (N k).term.IsCritical B}) :
    let B' : ∀ i, {B // (Sum.elim (fun _ : Fin 1 => N k) (fun j : {j // j ≠ k} => N j)
      i).term.IsCritical B} := Sum.rec (fun _ => B k) fun j => B j
    let C' : ∀ i, {B // (Sum.elim (fun _ : Fin 1 => N k) (fun _ : Fin 1 => N k)
      i).term.IsCritical B} := Sum.rec (fun _ => B k) fun _ => C
    ∃ U ∈ 𝓝 l, Orientation.IsGlued atTop P'
      (fun _ _ _ => (-1) ^ (a₀ (limits ⟦B k⟧ ⟦C⟧) * a fun j => ⟦B j⟧).val *
        W.changeSign r d (fun j => ⟦B j⟧) k ⟦C⟧)
      (fun r => (W₁ r).nearSigns (outerSigns (.prodUnique ℝ Λ Unit) (hW₁ r) o) (U ×ˢ univ)
        (LongNeck.outerLimits B' C'))
      ((W.split k hk).nearSigns (W.splitSigns hk o) U B')
      (((N k).laterCylinder 4).nearSigns (((N k).isShift_laterCylinder 4).signs (o₀ k)) univ
        C') := by
  classical
  intro B' C'
  obtain ⟨U, hU, h1⟩ := ho.outgoing l B C hk
  have h2 := h1.swap (W.isEndSystem.isExhausting_piecesSwap k _ _ _)
    (fun z _ _ S hS hi => ha₀ ((N k).cylinder.near_subset _ z.2.2) hS hi)
    (fun z _ _ S hS hi => ha (W.near_subset _ z.2.2) hS hi)
  have e2 : (W.split k hk).near B' = W.near B :=
    (near_split _ _ _).trans (congrArg W.near (joinAt_eq_self B))
  have e3 (r : Ioi r₀) : (W₁ r).near (LongNeck.outerLimits B' C') = W.near (update B k C) :=
    ((hW₁ r).near_eq _).trans ((near_swap _ _).trans ((near_split _ _ _).trans
      (congrArg W.near (joinAt_eq_update (X := fun j => {B // (N j).term.IsCritical B}) C B))))
  have e4 : (fun | .inl _ => B k | .inr _ => C) = C' := by
    funext i
    rcases i with i | i <;> rfl
  have e5 := (congrArg (N k).cylinder.near e4).trans
    (((N k).isShift_laterCylinder 4).near_eq C').symm
  have hφ : Tendsto (fun r : Ioi r₀ => (⟨r, h₀.trans_lt r.2⟩ : Ioi (0 : ℝ))) atTop atTop :=
    tendsto_Ioi_atTop.2 (map_val_Ioi_atTop r₀).le
  refine ⟨U, hU, h2.comap (f := fun r z => ⟨(z.1.1.1, z.1.2), z.2.1.1, (e3 r).subset z.2.2⟩)
    (f₁ := fun z => ⟨z.1, z.2.1, e2.subset z.2.2⟩)
    (f₂ := fun z => ⟨z.1, trivial, e5.symm.subset z.2.2⟩) hφ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact fun r => (hP' r).trans (swap_piecesSwap _).symm
  · exact fun _ _ _ => congrArg (fun x => (-1) ^ (a₀ x * _).val * _) (limits_eq (B k) C)
  · exact fun r z => Problem.fieldOperator_change (P := P.problem fun _ _ => ())
      (.prodUnique ℝ Λ Unit) (.refl ℝ Unit)
  · exact fun _ => rfl
  · exact fun _ => rfl
  · refine fun r z _ _ S => sign_congr ?_ _ _ S
    refine (joinAt_eq_update (X := fun j => (N j).CriticalClass) ⟦C⟧ fun j => ⟦B j⟧).trans ?_
    exact funext fun j => (apply_update (fun _ B => ⟦B⟧) B k C j).symm
  · exact fun z _ _ S => sign_congr (joinAt_eq_self fun j => (⟦B j⟧ : (N j).CriticalClass)) _ _ S
  · refine fun z _ _ S => sign_congr (W := (N k).cylinder) ?_ _ _ S
    rw [← e4]
    rfl

/-- Coherent signs at a neck in an incoming end. -/
private theorem IsCoherent.isGlued_pieces (ho : W.IsCoherent r d o₀ P o) (ha : W.HasParity P a)
    (ha₀ : (N k).cylinder.HasParity ((N k).family Unit) a₀) (hk : ε k = -1) {r₀ : ℝ} (h₀ : 0 ≤ r₀)
    {W₁ : Ioi r₀ → F.Ends (Sum.elim (fun _ : Fin 1 => N k) fun j : {j // j ≠ k} => N j)
      (Sum.elim (fun _ => -1) fun j => ε j)} (hW₁ : ∀ r, (W.split k hk).IsShift (W₁ r))
    {P' : Ioi r₀ → Pieces _ _ _ _} (hP' : ∀ r, P' r = (W.pieces k ⟨r, h₀.trans_lt r.2⟩).swap)
    (l : Λ) (B : ∀ j, {B // (N j).term.IsCritical B}) (C : {B // (N k).term.IsCritical B}) :
    let B' : ∀ i, {B // (Sum.elim (fun _ : Fin 1 => N k) (fun j : {j // j ≠ k} => N j)
      i).term.IsCritical B} := Sum.rec (fun _ => B k) fun j => B j
    let C' : ∀ i, {B // (Sum.elim (fun _ : Fin 1 => N k) (fun _ : Fin 1 => N k)
      i).term.IsCritical B} := Sum.rec (fun _ => B k) fun _ => C
    ∃ U ∈ 𝓝 l, Orientation.IsGlued atTop P'
      (fun _ _ _ => (-1) ^ (a (fun j => ⟦B j⟧) * a₀ (limits ⟦C⟧ ⟦B k⟧)).val *
        W.changeSign r d (fun j => ⟦B j⟧) k ⟦C⟧)
      (fun r => (W₁ r).nearSigns (outerSignsSwap (.uniqueProd ℝ Λ Unit) (hW₁ r) o) (univ ×ˢ U)
        (LongNeck.outerLimits C' B'))
      (((N k).laterCylinder (-4)).swap.nearSigns
        (swapSigns (((N k).isShift_laterCylinder (-4)).signs (o₀ k))) univ C')
      ((W.split k hk).nearSigns (W.splitSigns hk o) U B') := by
  classical
  intro B' C'
  obtain ⟨U, hU, h1⟩ := ho.incoming l B C hk
  have h2 := h1.swap (W.isEndSystem.isExhausting_pieces k _ _ _)
    (fun z _ _ S hS hi => ha (W.near_subset _ z.2.2) hS hi)
    (fun z _ _ S hS hi => ha₀ ((N k).cylinder.near_subset _ z.2.2) hS hi)
  have e2 : (W.split k hk).near B' = W.near B :=
    (near_split _ _ _).trans (congrArg W.near (joinAt_eq_self B))
  have e3 (r : Ioi r₀) : (W₁ r).near (LongNeck.outerLimits C' B') = W.near (update B k C) :=
    ((hW₁ r).near_eq _).trans ((near_split _ _ _).trans
      (congrArg W.near (joinAt_eq_update (X := fun j => {B // (N j).term.IsCritical B}) C B)))
  have e5 : (N k).cylinder.near (fun | .inl _ => C | .inr _ => B k) =
      ((N k).laterCylinder (-4)).swap.near C' := by
    rw [near_swap, ((N k).isShift_laterCylinder (-4)).near_eq]
    congr 1
    funext i
    rcases i with i | i <;> rfl
  have hφ : Tendsto (fun r : Ioi r₀ => (⟨r, h₀.trans_lt r.2⟩ : Ioi (0 : ℝ))) atTop atTop :=
    tendsto_Ioi_atTop.2 (map_val_Ioi_atTop r₀).le
  refine ⟨U, hU, h2.comap (f := fun r z => ⟨(z.1.1.2, z.1.2), z.2.1.2, (e3 r).subset z.2.2⟩)
    (f₁ := fun z => ⟨z.1, trivial, e5.symm.subset z.2.2⟩)
    (f₂ := fun z => ⟨z.1, z.2.1, e2.subset z.2.2⟩) hφ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact hP'
  · exact fun _ _ _ => congrArg (fun x => (-1) ^ (_ * a₀ x).val * _) (limits_eq C (B k))
  · exact fun r z => Problem.fieldOperator_change (P := P.problem fun _ _ => ())
      (.uniqueProd ℝ Λ Unit) (.refl ℝ Unit)
  · exact fun _ => rfl
  · exact fun _ => rfl
  · refine fun r z _ _ S => sign_congr ?_ _ _ S
    refine (joinAt_eq_update (X := fun j => (N j).CriticalClass) ⟦C⟧ fun j => ⟦B j⟧).trans ?_
    exact funext fun j => (apply_update (fun _ B => ⟦B⟧) B k C j).symm
  · refine fun z _ _ S => sign_congr (W := (N k).cylinder) ?_ _ _ S
    funext i
    rcases i with i | i <;> rfl
  · exact fun z _ _ S => sign_congr (joinAt_eq_self fun j => (⟦B j⟧ : (N j).CriticalClass)) _ _ S

omit [J.Boundaryless] [Finite κ] in
/-- Connections of the slices at the halves of a neck in the end `k` which agree on the neck. -/
private theorem exists_eq_sumRec (B : ∀ i, {B // (Sum.elim (fun _ : Fin 1 => N k)
    (fun j : {j // j ≠ k} => N j) i).term.IsCritical B}) (B' : ∀ i, {B // (Sum.elim
      (fun _ : Fin 1 => N k) (fun _ : Fin 1 => N k) i).term.IsCritical B})
    (h : ∀ i, B (.inl i) = B' (.inl i)) : ∃ (B₀ : ∀ j, {B // (N j).term.IsCritical B})
      (C : {B // (N k).term.IsCritical B}),
      B = Sum.rec (fun _ => B₀ k) (fun j => B₀ j) ∧ B' = Sum.rec (fun _ => B₀ k) fun _ => C := by
  let B₀ := joinAt (X := fun j => {B // (N j).term.IsCritical B}) k (B (.inl 0)) fun j => B (.inr j)
  have h1 : B₀ k = B (.inl 0) := joinAt_self _ _
  have h2 (i : {j // j ≠ k}) : B₀ i = B (.inr i) := joinAt_of_ne _ _ i
  refine ⟨B₀, B' (.inr 0), funext fun i => ?_, funext fun i => ?_⟩
  · rcases i with i | i
    · obtain rfl := Subsingleton.elim i 0
      exact h1.symm
    · exact (h2 i).symm
  · rcases i with i | i <;> obtain rfl := Subsingleton.elim i 0
    · exact (h1.trans (h 0)).symm
    · rfl

open Classical in
/-- **Coherent signs at a neck in an outgoing end.** -/
theorem IsCoherent.isGlued_endNeck (ho : W.IsCoherent r d o₀ P o) (ha : W.HasParity P a)
    (ha₀ : (N k).cylinder.HasParity ((N k).family Unit) a₀) (hk : ε k = 1) {r₀ : ℝ} (h₀ : 0 ≤ r₀)
    {W₁ : Ioi r₀ → F.Ends (Sum.elim (fun j : {j // j ≠ k} => N j) fun _ : Fin 1 => N k)
      (Sum.elim (fun j => ε j) fun _ => 1)} (hW₁ : ∀ r, (W.split k hk).swap.IsShift (W₁ r))
    (h' : ∀ r : Ioi r₀, F.imaginaryForms.IsIdentification F.imaginaryForms
      (W.endNeck k (h₀.trans_lt r.2)).left)
    (h'' : ∀ r : Ioi r₀, (N k).bundle.cylinder.imaginaryForms.IsIdentification F.imaginaryForms
      (W.endNeck k (h₀.trans_lt r.2)).right)
    (x : ∀ j, (N j).CriticalClass) (l : Λ) (B : ∀ i, {B // (Sum.elim (fun _ : Fin 1 => N k)
      (fun j : {j // j ≠ k} => N j) i).term.IsCritical B}) (B' : ∀ i, {B // (Sum.elim
        (fun _ : Fin 1 => N k) (fun _ : Fin 1 => N k) i).term.IsCritical B})
    (h : ∀ i, B (.inl i) = B' (.inl i))
    (hx : ∀ j : {j // j ≠ k}, (⟦B (.inr j)⟧ : (N j).CriticalClass) = x j)
    (hx' : ∀ i, (⟦B' (.inr i)⟧ : (N k).CriticalClass) = x k) :
    ∃ U ∈ 𝓝 l, Orientation.IsGlued atTop
      (fun r => (W.endNeck k (h₀.trans_lt r.2)).pieces (ImaginaryForm 4) (h' r) (h'' r))
      (fun _ _ _ => (-1) ^ (a₀ (limits ⟦B (.inl 0)⟧ (x k)) * a (update x k ⟦B (.inl 0)⟧)).val *
        W.changeSign r d x k ⟦B (.inl 0)⟧)
      (fun r => (W₁ r).nearSigns (outerSigns (.prodUnique ℝ Λ Unit) (hW₁ r) o) (U ×ˢ univ)
        (LongNeck.outerLimits B B'))
      ((W.split k hk).nearSigns (W.splitSigns hk o) U B)
      (((N k).laterCylinder 4).nearSigns (((N k).isShift_laterCylinder 4).signs (o₀ k)) univ
        B') := by
  obtain ⟨B, C, rfl, rfl⟩ := exists_eq_sumRec B B' h
  obtain ⟨U, hU, h1⟩ := ho.isGlued_piecesSwap ha ha₀ hk h₀ hW₁
    (fun r => pieces_endNeck (h₀.trans_lt r.2) (h' r) (h'' r)) l B C
  have h2 : (fun j => (⟦B j⟧ : (N j).CriticalClass)) = update x k ⟦B k⟧ :=
    eq_update_iff.2 ⟨rfl, fun j hj => hx ⟨j, hj⟩⟩
  have h3 : ⟦C⟧ = x k := hx' 0
  exact ⟨U, hU, h1.of_eq rfl (by rw [h2, h3, changeSign_update])⟩

open Classical in
/-- **Coherent signs at a neck in an incoming end.** -/
theorem IsCoherent.isGlued_swap_endNeck (ho : W.IsCoherent r d o₀ P o) (ha : W.HasParity P a)
    (ha₀ : (N k).cylinder.HasParity ((N k).family Unit) a₀) (hk : ε k = -1) {r₀ : ℝ} (h₀ : 0 ≤ r₀)
    {W₁ : Ioi r₀ → F.Ends (Sum.elim (fun _ : Fin 1 => N k) fun j : {j // j ≠ k} => N j)
      (Sum.elim (fun _ => -1) fun j => ε j)} (hW₁ : ∀ r, (W.split k hk).IsShift (W₁ r))
    (h' : ∀ r : Ioi r₀, (N k).bundle.cylinder.imaginaryForms.IsIdentification F.imaginaryForms
      (W.endNeck k (h₀.trans_lt r.2)).swap.left)
    (h'' : ∀ r : Ioi r₀, F.imaginaryForms.IsIdentification F.imaginaryForms
      (W.endNeck k (h₀.trans_lt r.2)).swap.right)
    (x : ∀ j, (N j).CriticalClass) (l : Λ) (B : ∀ i, {B // (Sum.elim (fun _ : Fin 1 => N k)
      (fun _ : Fin 1 => N k) i).term.IsCritical B}) (B' : ∀ i, {B // (Sum.elim
        (fun _ : Fin 1 => N k) (fun j : {j // j ≠ k} => N j) i).term.IsCritical B})
    (h : ∀ i, B (.inl i) = B' (.inl i)) (hx : ∀ i, (⟦B (.inr i)⟧ : (N k).CriticalClass) = x k)
    (hx' : ∀ j : {j // j ≠ k}, (⟦B' (.inr j)⟧ : (N j).CriticalClass) = x j) :
    ∃ U ∈ 𝓝 l, Orientation.IsGlued atTop
      (fun r => (W.endNeck k (h₀.trans_lt r.2)).swap.pieces (ImaginaryForm 4) (h' r) (h'' r))
      (fun _ _ _ => (-1) ^ (a (update x k ⟦B (.inl 0)⟧) * a₀ (limits (x k) ⟦B (.inl 0)⟧)).val *
        W.changeSign r d x k ⟦B (.inl 0)⟧)
      (fun r => (W₁ r).nearSigns (outerSignsSwap (.uniqueProd ℝ Λ Unit) (hW₁ r) o) (univ ×ˢ U)
        (LongNeck.outerLimits B B'))
      (((N k).laterCylinder (-4)).swap.nearSigns
        (swapSigns (((N k).isShift_laterCylinder (-4)).signs (o₀ k))) univ B)
      ((W.split k hk).nearSigns (W.splitSigns hk o) U B') := by
  obtain ⟨B', C, rfl, rfl⟩ := exists_eq_sumRec B' B fun i => (h i).symm
  obtain ⟨U, hU, h1⟩ := ho.isGlued_pieces ha ha₀ hk h₀ hW₁ (fun r =>
    ((W.endNeck k (h₀.trans_lt r.2)).pieces_swap (ImaginaryForm 4) (h'' r) (h' r)).trans
      (congrArg Pieces.swap (pieces_endNeck (h₀.trans_lt r.2) (h'' r) (h' r)))) l B' C
  have h2 : (fun j => (⟦B' j⟧ : (N j).CriticalClass)) = update x k ⟦B' k⟧ :=
    eq_update_iff.2 ⟨rfl, fun j hj => hx' ⟨j, hj⟩⟩
  have h3 : ⟦C⟧ = x k := hx 0
  exact ⟨U, hU, h1.of_eq rfl (by rw [h2, h3, changeSign_update])⟩

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
