/-
Numbers of solutions modulo two on composites, for data which automorphisms keep.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Marks
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.RegularComposite
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.StretchedComposite
import Canon.Lemmas.FurtherProofs.Orbifold.Count.FiniteZero
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.KeptCount
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OtherCoordinates
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.GluedPerturbations
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.LongNecks
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Model

/-!
# Numbers of solutions modulo two on composites

A bordism is cut along one slice.  On a composite with a long neck the solutions are pairs of
solutions on the two parts whose limits on the neck agree.  So the numbers of solutions modulo two
are sums of products of the numbers on the parts.  Automorphisms of the bundle which keep the data
on the parts keep those on the composite.

## Main results

* `FurtherProofs.Orbifold.Bordism.IsComposite.isKeptCount`: **composites**.
-/

open scoped Manifold Quaternion
open Filter Module Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open Bordism ModTwoSlice

section Numbers

variable {ι κ : Type} {N : ι → ModTwoSlice} {N' : κ → ModTwoSlice} {X : Bordism N N'} {m : X.Model}

/-- Numbers of solutions modulo two, if all parameters are allowed. -/
private theorem cast_number {Λ Φ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] (P : Family m.bundle Λ)
    (C : Λ → (X.Space → FormSpace) → Φ) {S S' : Set (X.Space → FormSpace)} {V : Set Λ}
    (hV : V = univ) (h : S = S') :
    (((P.problem C).number {z | z.2 ∈ S ∧ z.1 ∈ V} 1 : ℤ) : ZMod 2) =
      (P.problem C).parity {z | z.2 ∈ S'} := by
  subst hV h
  simp only [mem_univ, and_true]
  rfl

/-- Numbers of solutions modulo two in other coordinates of the parameters. -/
private theorem parity_comp (P : Family m.bundle (Unit × Unit)) (e : Unit ≃L[ℝ] Unit × Unit)
    (S : Set (X.Space → FormSpace)) :
    ((P.comp e.contDiff).problem fun _ _ => ()).parity {z | z.2 ∈ S} =
      (P.problem fun _ _ => ((), ())).parity {z | z.2 ∈ S} := by
  have hC := m.bundle.theory.isCondition_of_subsingleton fun (_ : Unit × Unit) _ => ((), ())
  have h1 := Problem.number_change (P := P.problem fun _ _ => ((), ())) e e.symm
    (K := {z | z.2 ∈ S}) (sgn := 1) (sgn' := 1) (s := 1) (fun z hz w hw h h' hr =>
      ⟨(Prod.ext h rfl : (z.1, w.2) = w) ▸ hr.of_isGaugeEquivalent (P.isGaugeInvariant_problem hC)
        hz.1.isField hw.1.isField h', rfl⟩) fun _ _ _ _ _ => rfl
  exact congrArg (Int.cast (R := ZMod 2)) (h1.trans (one_mul _))

end Numbers

variable {ι₁ ι₂ κ₁ κ₂ : Type} {N₁ : ι₁ → ModTwoSlice} {N₂ : ι₂ → ModTwoSlice}
  {N₁' : κ₁ → ModTwoSlice} {N₂' : κ₂ → ModTwoSlice} {K : ModTwoSlice}
  {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')}
  {L : Bordism (Sum.elim N₁ noSlice) (Sum.elim N₁' fun _ : Unit => K)}
  {R : Bordism (Sum.elim N₂ fun _ : Unit => K) (Sum.elim N₂' noSlice)} {m₁ : L.Model} {m₂ : R.Model}
  {s : L.Space → ℝ} {s' : R.Space → ℝ} {P' : Family m₁.bundle Unit} {P'' : Family m₂.bundle Unit}

/-- **Automorphisms** which keep the data on the parts keep those on a long neck. -/
private theorem isKept {Γ : Type*} {U : Γ → X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {left right c c'}
    (h : X.IsComposite L R left right c c')
    (hU : ∀ g, ∃ b, X.bundle.IsBundleMap X.bundle (.refl X.Space) (U g) 1 b) {m : X.Model} {r : ℝ}
    {Y : LongNeck m₁.frame s m₂.frame s' m.frame r}
    (hY : Y.HasOuterEnds m₁.leftEnds m₂.rightEnds m.outerEnds)
    (hYc : Y.LiesAlong m₁.leftEnds m₂.rightEnds left right fun k => c k)
    {Q : Family m.bundle (Unit × Unit)} (hQ : Y.IsGluedProblem (Q.problem fun _ _ => ((), ()))
      (P'.problem fun _ _ => ()) (P''.problem fun _ _ => ()))
    (h' : m₁.IsKept (fun g x => U g (left x)) (P'.term ()))
    (h'' : m₂.IsKept (fun g x => U g (right x)) (P''.term ())) : m.IsKept U (Q.term ((), ())) := by
  -- the ends of the composite are ends of the parts
  have h1 (g : Γ) (e : (ι₁ ⊕ ι₂) ⊕ κ₁ ⊕ κ₂) {s t : ℝ}
      (y : (slice (Sum.elim N₁ N₂) (Sum.elim N₁' N₂') e).Slice) (hs : 0 < endSign _ _ e * s)
      (ht : 0 < endSign _ _ e * t) :
      U g ((m.ends.endAt e).map (s, y)) = U g ((m.ends.endAt e).map (t, y)) := by
    obtain (i | i) | (k | k) := e
    · exact (congrArg (U g) (hYc.map_inl hY (k := .inl i) (p := (s, y)) hs)).trans
        ((h'.apply_map g (.inl (.inl i)) y hs ht).trans
          (congrArg (U g) (hYc.map_inl hY (k := .inl i) (p := (t, y)) ht)).symm)
    · exact (congrArg (U g) (hYc.map_inr hY (k := .inl i) (p := (s, y)) hs)).trans
        ((h''.apply_map g (.inl (.inl i)) y hs ht).trans
          (congrArg (U g) (hYc.map_inr hY (k := .inl i) (p := (t, y)) ht)).symm)
    · exact (congrArg (U g) (hYc.map_inl hY (k := .inr k) (p := (s, y)) hs)).trans
        ((h'.apply_map g (.inr (.inl k)) y hs ht).trans
          (congrArg (U g) (hYc.map_inl hY (k := .inr k) (p := (t, y)) ht)).symm)
    · exact (congrArg (U g) (hYc.map_inr hY (k := .inr k) (p := (s, y)) hs)).trans
        ((h''.apply_map g (.inr (.inl k)) y hs ht).trans
          (congrArg (U g) (hYc.map_inr hY (k := .inr k) (p := (t, y)) ht)).symm)
  refine ⟨fun g => ?_, h1⟩
  obtain ⟨b, hb⟩ := m.exists_isTurn (hU g) (R := 0) fun e y =>
    ⟨_, fun t ht => h1 g e y ht (one_pos.trans_eq (m.ends.sign_mul_self e).symm)⟩
  obtain ⟨b', hb', h2⟩ := h'.exists_keeps g
  obtain ⟨b'', hb'', h3⟩ := h''.exists_keeps g
  obtain ⟨b₀, h4⟩ := hU g
  have h5 (k : Unit) (y : (SliceType.datum K).Slice) : ∃ v, ∀ t > 0,
      U g (left ((m₁.leftEnds.endAt (.inl k)).map (t, y))) = v :=
    ⟨_, fun t ht => h'.apply_map g (.inr (.inr k)) (t := 1) y (by simpa [endSign] using ht)
      (by simp [endSign])⟩
  have h6 (k : Unit) (y : (SliceType.datum K).Slice) : ∃ v, ∀ t > 0,
      U g (right ((m₂.rightEnds.endAt (.inl k)).map (-t, y))) = v :=
    ⟨_, fun t ht => h''.apply_map g (.inl (.inr k)) (t := -1) y (by simpa [endSign] using ht)
      (by simp [endSign])⟩
  exact ⟨b, hb, hQ.keeps hb hb'
    (fun x hx hx' => (h.isJoin m₁ m₂).apply_left_eq h4 h5 h6 hYc hx hx') hb''
    (fun x hx hx' => (h.isJoin m₁ m₂).apply_right_eq h4 h5 h6 hYc hx hx') h2 h3⟩

variable [Finite ι₁] [Finite ι₂] [Finite κ₁] [Finite κ₂]

/-- The limits at the later ends of the first part. -/
private theorem withLimits_leftEnds (m : L.Model) {a : ℝ} (ha : 0 ≤ a)
    (x : ∀ i, (N₁ i).Generator) (y : ∀ k, (N₁' k).Generator) (s : Unit → K.Generator) :
    (m.leftEnds.late ha).withLimits (Sum.rec s (Sum.rec x y)) =
      m.ends.withLimits (Sum.rec (Sum.rec x isEmptyElim) (Sum.rec y fun _ => s ())) :=
  ((m.leftEnds.isShift_late ha).withLimits_eq _).trans
    (m.isReindexed_leftEnds.withLimits_eq (by rintro (k | k | k) <;> rfl))

/-- The limits at the later ends of the second part. -/
private theorem withLimits_rightEnds (m : R.Model) {a : ℝ} (ha : 0 ≤ a)
    (x : ∀ i, (N₂ i).Generator) (y : ∀ k, (N₂' k).Generator) (s : Unit → K.Generator) :
    (m.rightEnds.late ha).withLimits (Sum.rec s (Sum.rec x y)) =
      m.ends.withLimits (Sum.rec (Sum.rec x fun _ => s ()) (Sum.rec y isEmptyElim)) :=
  ((m.rightEnds.isShift_late ha).withLimits_eq _).trans
    (m.isReindexed_rightEnds.withLimits_eq (by rintro (k | k | k) <;> rfl))

/-- The limits at the later ends of a composite. -/
private theorem withLimits_outerEnds (m : X.Model) {a : ℝ} (ha : 0 ≤ a)
    (x : ∀ e, (Sum.elim (Sum.elim N₁ N₂) (Sum.elim N₁' N₂') e).Generator) :
    (m.outerEnds.late ha).withLimits
      (Sum.rec (Sum.rec (fun i => x (.inl (.inl i))) fun k => x (.inr (.inl k)))
        (Sum.rec (fun i => x (.inl (.inr i))) fun k => x (.inr (.inr k)))) = m.ends.withLimits x :=
  ((m.outerEnds.isShift_late ha).withLimits_eq _).trans
    (m.isReindexed_outerEnds.withLimits_eq (by rintro ((k | k) | (k | k)) <;> rfl))

/-- **The numbers of solutions on composites with long necks** modulo two. -/
private theorem eventually_parity_eq {ρ : ℕ → ℝ} {m : ℕ → X.Model}
    {Y : ∀ i, LongNeck m₁.frame s m₂.frame s' (m i).frame (ρ i)}
    {Q : ∀ i, Family (m i).bundle (Unit × Unit)} {a : ℝ} {ha : 0 ≤ a}
    (h : LongNeck.IsStretching atTop Y (m₁.leftEnds.late ha) (m₂.rightEnds.late ha)
      (fun i => (m i).outerEnds.late ha) P' P'' Q (fun _ _ => ()) (fun _ _ => ())
        fun _ _ _ => ((), ()))
    (hP' : P'.IsRegularOver m₁.ends (fun _ _ => ()) univ 0)
    (hP'' : P''.IsRegularOver m₂.ends (fun _ _ => ()) univ 0)
    (x : ∀ e, (Sum.elim (Sum.elim N₁ N₂) (Sum.elim N₁' N₂') e).Generator) :
    ∀ᶠ i in atTop, ((Q i).problem fun _ _ => ((), ())).parity {z | z.2 ∈ (m i).ends.withLimits x} =
      ∑ s : K.Generator,
        (P'.problem fun _ _ => ()).parity {z | z.2 ∈ m₁.ends.withLimits
          (Sum.rec (Sum.rec (fun i => x (.inl (.inl i))) isEmptyElim)
            (Sum.rec (fun k => x (.inr (.inl k))) fun _ => s))} *
        (P''.problem fun _ _ => ()).parity {z | z.2 ∈ m₂.ends.withLimits
          (Sum.rec (Sum.rec (fun i => x (.inl (.inr i))) fun _ => s)
            (Sum.rec (fun k => x (.inr (.inr k))) isEmptyElim))} := by
  have hK (k : Unit) := K.isMorse
  have hN (k : ι₁ ⊕ κ₁) := (Sum.elim N₁ N₁' k).isMorse
  have hN' (k : ι₂ ⊕ κ₂) := (Sum.elim N₂ N₂' k).isMorse
  have h1 : finrank ℝ Unit < 2 := finrank_zero_of_subsingleton.trans_lt two_pos
  have h2 := isRegularOver_leftEnds h hP'
  have h3 := isRegularOver_rightEnds h hP''
  have h4 := m₁.exists_late_time_pos (W := m₁.leftEnds) rfl ha
  have h5 := m₂.exists_late_time_pos (W := m₂.rightEnds) rfl ha
  filter_upwards [h.eventually_number_one_eq hK hN hN' (fun U hU => h4 U (isClopenOnStrata hU))
    (fun U hU => h5 U (isClopenOnStrata hU)) (canBeJoined_of_isStretching h) h2 h3
    (x := Sum.rec (fun i => x (.inl (.inl i))) fun k => x (.inr (.inl k)))
    (y := Sum.rec (fun i => x (.inl (.inr i))) fun k => x (.inr (.inr k)))
    (h.hasPairLimits hK hN hN' L.hasIndexStep R.hasIndexStep h4 h5 h1 h1 h2 h3
      (canBeJoined_of_isStretching h))
    (fun x => h2.isCounted_one le_rfl (Sum.rec hK hN) L.hasIndexStep h4 h1)
    (fun x => h3.isCounted_one le_rfl (Sum.rec hK hN') R.hasIndexStep h5 h1)] with i hi
  have h6 := hi.2.2
  rw [QuaternionBundle.Ends.card_neckSigns, Nat.cast_one, one_mul] at h6
  refine (cast_number (Q i) _ univ_prod_univ (withLimits_outerEnds (m i) ha x)).symm.trans ?_
  refine (congrArg (Int.cast (R := ZMod 2)) (h6.trans ((finsum_comp_equiv
    (Equiv.funUnique Unit K.Generator).symm).symm.trans (finsum_eq_sum_of_fintype _)))).trans ?_
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Int.cast_mul]
  exact congr_arg₂ _ (cast_number P' _ rfl (withLimits_leftEnds m₁ ha _ _ fun _ => t))
    (cast_number P'' _ rfl (withLimits_rightEnds m₂ ha _ _ fun _ => t))

/-- **Composites**: the numbers on the parts are multiplied, and added for all generators of the
slice in the middle. -/
theorem Bordism.IsComposite.isKeptCount {Γ : Type*} {U : Γ → X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {left right c c'} (h : X.IsComposite L R left right c c')
    (hU : ∀ g, ∃ b, X.bundle.IsBundleMap X.bundle (.refl X.Space) (U g) 1 b)
    {a : EndFunction (Sum.elim (Sum.elim N₁ noSlice) (Sum.elim N₁' fun _ : Unit => K))}
    {b : EndFunction (Sum.elim (Sum.elim N₂ fun _ : Unit => K) (Sum.elim N₂' noSlice))}
    (ha : L.IsKeptCount (fun g x => U g (left x)) a)
    (hb : R.IsKeptCount (fun g x => U g (right x)) b) :
    X.IsKeptCount U fun x => ∑ s : K.Generator,
      a (Sum.rec (Sum.rec (fun i => x (.inl (.inl i))) isEmptyElim)
          (Sum.rec (fun k => x (.inr (.inl k))) fun _ => s)) *
        b (Sum.rec (Sum.rec (fun i => x (.inl (.inr i))) fun _ => s)
          (Sum.rec (fun k => x (.inr (.inr k))) isEmptyElim)) := by
  obtain ⟨m₁, P', h1', ⟨R', hR', hs'⟩, hP', hk', rfl⟩ := ha
  obtain ⟨m₂, P'', h1'', ⟨R'', hR'', hs''⟩, hP'', hk'', rfl⟩ := hb
  have hK : ConnectedSpace (SliceType.datum K).Slice := K.connectedSpace
  obtain ⟨y⟩ := hK.toNonempty
  have : Nonempty L.Space := ⟨(m₁.ends.endAt (.inr (.inr ()))).map (1, y)⟩
  have : Nonempty R.Space := ⟨(m₂.ends.endAt (.inl (.inr ()))).map (1, y)⟩
  obtain ⟨r, hr, s, s', ρ, m, Y, Q, hst, hQ, hY⟩ := h.exists_isStretching hP'.isCylindrical
    hP''.isCylindrical h1' h1'' hR' hR'' hs' hs''
  obtain ⟨n, h1, h2⟩ := ((eventually_isRegularOver hst hP' hP'' (fun N => N.isMorse) two_pos
    fun n => (hQ n).2.1).and (eventually_all.2 (eventually_parity_eq hst hP' hP''))).exists
  let e : Unit ≃L[ℝ] Unit × Unit := (ContinuousLinearEquiv.prodUnique ℝ Unit Unit).symm
  obtain ⟨q, hq, hs⟩ := (hQ n).2.2
  exact ⟨m n, (Q n).comp e.contDiff, (hQ n).1,
    ⟨q, hq, ((m n).isReindexed_ends.isSlicedAfter hs).comp e.contDiff⟩,
    h1.change e e.symm ((m n).bundle.theory.isCondition_of_subsingleton fun _ _ => _),
    isKept h hU (hY n).1 (hY n).2 (hst.isGluedProblem n) hk' hk'',
    funext fun x => (h2 x).symm.trans (parity_comp (Q n) e _).symm⟩

end FurtherProofs.Orbifold
