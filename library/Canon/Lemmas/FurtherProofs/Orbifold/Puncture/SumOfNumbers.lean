/-
The number of solutions over a punctured four-orbifold as a sum.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.CarriedDimensions
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Cylindrical
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.CarriedPulls
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.OuterTerms

/-!
# The number of solutions over a punctured four-orbifold

Near some points a four-orbifold is a cone, and without these points it has further ends.  Bundles
which differ at the points may be isomorphic without them.  So the number of solutions on a bundle
without the points is the sum of the numbers of solutions on several bundles.

## Main results

* `FurtherProofs.Orbifold.ModTwoSlice.IsConical.outerNumber_eq_sum`
* `FurtherProofs.Orbifold.ModTwoSlice.IsConical.outerNumber_eq_sum_of_nonempty`
-/

open scoped Quaternion
open Set TopologicalSpace
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open QuaternionBundle.Ends

/-- The classes in `S'` correspond to those in the sets `S i`. -/
private theorem natCard_quotient_eq_sum {β S' : Type*} [Fintype β] {S : β → Type*}
    {R : ∀ i, Setoid (S i)} {R' : Setoid S'} [Finite (Quotient R')] {ρ : ∀ i, S i → S' → Prop}
    (h1 : ∀ i a, ∃ b, ρ i a b) (h2 : ∀ b, ∃ i a, ρ i a b)
    (h3 : ∀ {i l a a' b b'}, ρ i a b → ρ l a' b' →
      (R' b b' ↔ (⟨i, ⟦a⟧⟩ : Σ i, Quotient (R i)) = ⟨l, ⟦a'⟧⟩)) :
    Nat.card (Quotient R') = ∑ i, Nat.card (Quotient (R i)) := by
  choose i a h2 using h2
  let f : Quotient R' → Σ i, Quotient (R i) :=
    Quotient.lift (fun b => ⟨i b, ⟦a b⟧⟩) fun b b' h => (h3 (h2 b) (h2 b')).1 h
  have hf : f.Bijective := by
    refine ⟨fun c c' => Quotient.inductionOn₂ c c' fun b b' h =>
      Quotient.sound ((h3 (h2 b) (h2 b')).2 h), ?_⟩
    rintro ⟨l, ⟨a'⟩⟩
    obtain ⟨b, hb⟩ := h1 l a'
    exact ⟨⟦b⟧, (h3 (h2 b) hb).1 (R'.refl b)⟩
  have : Finite (Σ i, Quotient (R i)) := .of_surjective f hf.2
  have (i : β) : Finite (Quotient (R i)) := .of_injective (fun c => (⟨i, c⟩ : Σ i, Quotient (R i)))
    fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.1 h).2
  exact (Nat.card_congr (Equiv.ofBijective f hf)).trans Nat.card_sigma

/-- There are finitely many classes if `S` lies in finitely many sets with finitely many classes. -/
private theorem finite_quotient {X S Z : Type*} [Finite X] {K : X → Set Z} {R : ∀ x, Setoid (K x)}
    (hR : ∀ x, Finite (Quotient (R x))) {R' : Setoid S} {φ : S → Z} (h1 : ∀ a, ∃ x, φ a ∈ K x)
    (h2 : ∀ {x a b} (ha : φ a ∈ K x) (hb : φ b ∈ K x), R x ⟨_, ha⟩ ⟨_, hb⟩ → R' a b) :
    Finite (Quotient R') := by
  choose x hx using h1
  have key {y y' a b} (ha : φ a ∈ K y) (hb : φ b ∈ K y')
      (h : (⟨y, ⟦⟨_, ha⟩⟧⟩ : Σ x, Quotient (R x)) = ⟨y', ⟦⟨_, hb⟩⟧⟩) : R' a b := by
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    exact h2 ha hb (Quotient.exact (eq_of_heq h))
  refine .of_injective (fun c => (⟨x c.out, ⟦⟨_, hx c.out⟩⟧⟩ : Σ x, Quotient (R x)))
    fun c c' h => ?_
  rw [← c.out_eq, ← c'.out_eq]
  exact Quotient.sound (key _ _ h)

section Classes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- Regular solutions with limits in the orbits `s`, up to automorphisms in `G` far out. -/
private def classes (W : F.Ends N ε) (G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]))
    (hG : ∀ k, (N k).bundle.innerAutomorphisms ≤ G k) (P : Family F Unit)
    (s : ∀ k, (N k).Orbit (G k)) : Setoid {A : M → FormSpace //
      ((), A) ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withOrbits G s} ∧
        (P.problem fun _ _ => ()).IsRegular ((), A)} where
  r A B := W.AreCarried W G A.1 B.1
  iseqv := ⟨fun A => areCarried_of_isGaugeEquivalent hG (.refl A.1), .symm, .trans⟩

variable {W : F.Ends N ε} {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {P : Family F Unit}

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [J.Boundaryless] in
private theorem sigmaCompactSpace (W : F.Ends N ε) : SigmaCompactSpace M :=
  ⟨⟨fun n => {x | W.time x ≤ n}, fun n => W.isEndSystem.isCompact_le n,
    eq_univ_of_forall fun x => mem_iUnion.2 (exists_nat_ge (W.time x))⟩⟩

private theorem orbitNumber_eq_natCard_classes [T2Space M] [SigmaCompactSpace M]
    (hG : ∀ k, (N k).bundle.innerAutomorphisms ≤ G k)
    (h : W.AreSlicewise W G (P.term ()) (P.term ())) (s) :
    F.orbitNumber (W.symmetries G) (P.problem fun _ _ => ()) {z | z.2 ∈ W.withOrbits G s} 1 =
      Nat.card (Quotient (classes W G hG P s)) :=
  orbitNumber_one_eq_natCard h hG Quotient.mk_surjective (φ := Subtype.val) Subtype.prop
    (fun A hA hr => ⟨⟨A, hA, hr⟩, rfl⟩) fun _ _ => Quotient.eq

/-- There are finitely many classes if each set of limits has finitely many gauge classes. -/
private theorem finite_classes [Finite κ] [∀ k, Finite (N k).CriticalClass]
    (hG : ∀ k, (N k).bundle.innerAutomorphisms ≤ G k)
    (hf : ∀ x, Finite (Quotient ((P.problem fun _ _ => ()).setoid
      (W.ofDimension (P.problem fun _ _ => ()) x 0)))) (s) :
    Finite (Quotient (classes W G hG P s)) :=
  finite_quotient hf (φ := fun B => ((), B.1))
    (fun B => B.2.1.2.imp fun _ hx => ⟨B.2.1.1, hx.2, B.2.2.hasDimension⟩)
      fun _ _ h => areCarried_of_isGaugeEquivalent hG h.2.symm

end Classes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ ι : Type} [Fintype κ] [Fintype ι] {N : κ → ModTwoSlice}
  {G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {ε : κ → ℝ}
  {W : F.Ends (fun k => (N k).datum) ε} {N₀ : ModTwoSlice} {q : ι → M}
  {c : ι → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) M} {r : ι → ℝ} {O : Opens M} {C K : Set M}
  {ν : ℕ} {P : Family F Unit} {j : OpenPartialHomeomorph O M}

namespace ModTwoSlice

variable {T₀ : MetricFrame I M 4} {F₀ : QuaternionBundle T₀} {h₀ : F₀.IsRelative F C}
  {T' : MetricFrame I O 4} {F' : QuaternionBundle T'}
  {W' : F'.Ends (Sum.elim (fun k => (N k).datum) fun _ => N₀.datum) (Sum.elim ε fun _ => 1)}
  {P' : Family F' Unit}

/-- Solutions which correspond without the points are regular at the same time. -/
private theorem IsConical.isSolution_and_isRegular_iff {T₁ : MetricFrame I M 4}
    {F₁ : QuaternionBundle T₁} {h₁ : F₁.IsRelative F C} {T₁' : MetricFrame I O 4}
    {F₁' : QuaternionBundle T₁'} {W₁' : F₁'.Ends (Sum.elim (fun k => (N k).datum) fun _ => N₀.datum)
      (Sum.elim ε fun _ => 1)} {P₁' : Family F₁' Unit} (h : IsConical F W G N₀ q c r O C ν)
    (hP : P.IsCylindrical W) (hPs : W.IsSlicewise G (P.term ())) (hPC : P.IsWithin C)
    {p : Puncture W' (h₀.ends W h.mem) j q K}
    (hP' : p.IsPulled P' (h₀.carryFamily h.isClosed hPC))
    {p₁ : Puncture W₁' (h₁.ends W h.mem) j q K}
    (hP₁ : p₁.IsPulled P₁' (h₁.carryFamily h.isClosed hPC)) (hPc₁ : P₁'.IsCylindrical W₁')
    (hT' : T₁'.IsIdentification T' (.refl O)) (hW' : ∀ k, (W₁'.endAt k).map = (W'.endAt k).map)
    {s} {A : M → FormSpace} {B : O → FormSpace} (hA : F₁.theory.IsField A)
    (hs : A ∈ (h₁.ends W h.mem).withOrbits G s) (hB : F'.theory.IsField B)
    (hBA : W'.AreCarried W₁' (outerGroups _ G) B (p₁.pull A)) :
    ((P'.problem fun _ _ => ()).IsSolution ((), B) ∧
        (P'.problem fun _ _ => ()).IsRegular ((), B)) ↔
      ((h₁.carryFamily h.isClosed hPC).problem fun _ _ => ()).IsSolution ((), A) ∧
        ((h₁.carryFamily h.isClosed hPC).problem fun _ _ => ()).IsRegular ((), A) := by
  have hG (k) : (Sum.elim (fun k => (N k).datum) (fun _ : ι => N₀.datum) k).IsUniformGroup
      (outerGroups (fun _ : ι => N₀.datum) G k) :=
    k.rec (fun k => (h.isSymmetryGroup k).isUniformGroup) fun _ => h.isLink.isUniformGroup
  have := sigmaCompactSpace W'
  have hA' : F₁'.theory.IsField (p₁.pull A) :=
    ⟨p₁.isConnection_pull hA.1, (p₁.exists_norm_pull_le_iff hA.1).2 hA.2⟩
  obtain ⟨e, he⟩ := hBA.exists_isomorphism
    (fun _ => hPs.areSlicewise_outer h.isClosed h.mem hPC (fun k => (hW' k).symm) hP' hP₁)
      (fun k => (hG k).innerAutomorphisms_le) (by simpa using hT'.symm)
        (fun l y => (hP'.metric_eq l y).trans (hP₁.metric_eq l y).symm) hA' hB
  have h1 : (P'.problem fun _ _ => ()).IsSolution ((), B) ↔
      ((h₁.carryFamily h.isClosed hPC).problem fun _ _ => ()).IsSolution ((), A) := by
    rw [← he]
    exact (e.isSolution_iff () _).trans (hP₁.isSolution_iff hA.1 (f := fun _ => ()))
  refine (and_congr_right fun h2 => ?_).trans (and_congr_left' h1)
  obtain ⟨x, -, hx⟩ := hs
  rw [← hP₁.isRegular_iff (fun _ => h.isLink.term_eq_zero) (fun k => (N k).isMorse.isRegular)
    (fun _ => N₀.isMorse.isRegular) h.exists_time_pos
      (hP.carry_of_isRelative h₁ h.isClosed hPC h.mem) hPc₁ (h1.1 h2) hx, ← he]
  exact e.isRegular_iff (z := ((), p₁.pull A)) ((e.isSolution_iff () _).1 (he ▸ h2))

variable {β : Type} [Fintype β] {T₁ : β → MetricFrame I M 4} {F₁ : ∀ i, QuaternionBundle (T₁ i)}
  {hF : ∀ i, (F₁ i).IsRelative F C} {T₁' : β → MetricFrame I O 4}
  {F₁' : ∀ i, QuaternionBundle (T₁' i)}
  {W₁' : ∀ i, (F₁' i).Ends (Sum.elim (fun k => (N k).datum) fun _ => N₀.datum)
    (Sum.elim ε fun _ => 1)} {P₁' : ∀ i, Family (F₁' i) Unit}

/-- The number of solutions is the sum over bundles which are isomorphic without the points. -/
private theorem IsConical.outerNumber_eq_sum_of_forall (h : IsConical F W G N₀ q c r O C ν)
    (hP : P.IsCylindrical W) (hPs : W.IsSlicewise G (P.term ())) (hPC : P.IsWithin C)
    (hCK : Disjoint C K) {p : Puncture W' (h₀.ends W h.mem) j q K}
    (hP' : p.IsPulled P' (h₀.carryFamily h.isClosed hPC)) (hPc : P'.IsCylindrical W')
    {p₁ : ∀ i, Puncture (W₁' i) ((hF i).ends W h.mem) j q K}
    (hP₁ : ∀ i, (p₁ i).IsPulled (P₁' i) ((hF i).carryFamily h.isClosed hPC))
    (hPc₁ : ∀ i, (P₁' i).IsCylindrical (W₁' i)) (hT' : ∀ i, (T₁' i).IsIdentification T' (.refl O))
    (hW' : ∀ i k, ((W₁' i).endAt k).map = (W'.endAt k).map)
    (hi : ∀ i, W'.AreIsomorphic (W₁' i) (outerGroups _ G))
    (hinj : ∀ i l, ((hF i).ends W h.mem).AreIsomorphic ((hF l).ends W h.mem) G → i = l)
    (hall : ∀ {T₂ : MetricFrame I M 4} {F₂ : QuaternionBundle T₂} (h₂ : F₂.IsRelative F C),
      Nonempty (Puncture W' (h₂.ends W h.mem) j q K) → ∀ {x z},
        z ∈ ((h₂.carryFamily h.isClosed hPC).problem fun _ _ => ()).solutions
          ((h₂.ends W h.mem).ofDimension
            ((h₂.carryFamily h.isClosed hPC).problem fun _ _ => ()) x 0) →
          ∃ i, (h₂.ends W h.mem).AreIsomorphic ((hF i).ends W h.mem) G)
    (hf : ∀ x, Finite (Quotient ((P'.problem fun _ _ => ()).setoid
      (W'.ofDimension (P'.problem fun _ _ => ()) x 0)))) (s t) :
    W'.outerNumber G P' s t = ∑ i, (F₁ i).orbitNumber (((hF i).ends W h.mem).symmetries G)
      (((hF i).carryFamily h.isClosed hPC).problem fun _ _ => ())
        {z | z.2 ∈ ((hF i).ends W h.mem).withOrbits G s} 1 := by
  have hG (k) : (N k).datum.IsUniformGroup (G k) := (h.isSymmetryGroup k).isUniformGroup
  have hG' (k) : (Sum.elim (fun k => (N k).datum) (fun _ : ι => N₀.datum) k).IsUniformGroup
      (outerGroups (fun _ : ι => N₀.datum) G k) := k.rec hG fun _ => h.isLink.isUniformGroup
  have hin (k) := (hG k).innerAutomorphisms_le
  have hin' (k) := (hG' k).innerAutomorphisms_le
  have hT (i l) : (T₁ i).IsIdentification (T₁ l) (.refl M) := by
    simpa using (hF i).isIdentification_frame.trans (hF l).isIdentification_frame.symm
  have h0 (i : ι) := h.isLink.term_eq_zero
  have hN (k) : (N k).datum.term.IsRegular := (N k).isMorse.isRegular
  have (k : κ ⊕ ι) : Finite
      (Sum.elim (fun k => (N k).datum) (fun _ : ι => N₀.datum) k).CriticalClass :=
    k.rec (fun k => (N k).isMorse.finite) fun _ => N₀.isMorse.finite
  have := finite_classes hin' hf fun k => k.rec s t
  have := sigmaCompactSpace W'
  have key : Nat.card (Quotient (classes W' (outerGroups _ G) hin' P' fun k => k.rec s t)) =
      ∑ i, Nat.card (Quotient
        (classes ((hF i).ends W h.mem) G hin ((hF i).carryFamily h.isClosed hPC) s)) := by
    refine natCard_quotient_eq_sum (ρ := fun i A B => W'.AreCarried (W₁' i) (outerGroups _ G) B.1
      ((p₁ i).pull A.1)) (fun i A => ?_) (fun B => ?_) ?_
    · have hA := A.2.1.1.isField
      have hA' := (p₁ i).isConnection_pull hA.1
      have hs : (p₁ i).pull A ∈ (W₁' i).withOrbits (outerGroups _ G) fun k => k.rec s t := by
        obtain ⟨r, hr⟩ := (p₁ i).exists_pull_mem_withLimits h0
        obtain ⟨x, hx, hxA⟩ := A.2.1.2
        exact ⟨_, Sum.rec hx fun _ => h.isLink.subsingleton.elim _ _, (hr x A hA.1).1 hxA⟩
      obtain ⟨B, hB, hBA⟩ := (hi i).exists_areCarried hG' (fun k => (hW' i k).symm) hA' hs
      obtain ⟨h1, h2⟩ := (h.isSolution_and_isRegular_iff hP hPs hPC hP' (hP₁ i) (hPc₁ i) (hT' i)
        (hW' i) hA A.2.1.2 hB hBA).2 ⟨A.2.1.1, A.2.2⟩
      exact ⟨⟨B, ⟨h1, hBA.mem_withOrbits hG' (fun k => (hW' i k).symm) hA' hs⟩, h2⟩, hBA⟩
    · have := fun k => (N k).isMorse.connectedSpace
      have := N₀.isMorse.connectedSpace
      have hB := B.2.1.1.isField
      obtain ⟨x, hx, hxB⟩ := B.2.1.2
      obtain ⟨T₂, F₂, h₂, p₂, A₂, hp₂, hA₂, hxA₂, hg⟩ := hP'.exists_isSolution h0 hN
        (fun _ => N₀.isMorse.isRegular) (fun _ => h.isLink.subsingleton) hPc h.isClosed h.mem hCK
          (h₀.isWithin_carryFamily h.isClosed hPC) B.2.1.1 hxB
      -- the dimension is zero
      have h1 := Problem.HasDimension.of_isGaugeEquivalent (P'.isGaugeInvariant_problem
        (F'.theory.isCondition_of_subsingleton fun _ _ => ())) hB
          ((hp₂.isSolution_iff hA₂.isField.1 (f := fun _ => ())).2 hA₂).isField hg.symm
            B.2.2.hasDimension
      obtain ⟨L, hL, hLd⟩ := (hp₂.hasDimension_iff h0 hN (fun _ => N₀.isMorse.isRegular)
        h.exists_time_pos ((hP.carry_of_isRelative h₀ h.isClosed hPC h.mem).carry_of_isRelative h₂
          h.isClosed _ h.mem) hPc (f := fun _ => ()) contDiff_const hA₂ hxA₂).1 h1
      have h2 := Family.coincides_carryFamily h₂ h₀ h.isClosed hPC
      -- a bundle of the list
      obtain ⟨i, hi⟩ := hall (h₂.trans h₀ subset_rfl) ⟨p₂⟩
        ⟨h2.isSolution_iff.1 hA₂, hxA₂, L, (h2.isLinearization_iff hA₂.isField).1 hL, hLd⟩
      have hs : A₂ ∈ (h₂.ends (h₀.ends W h.mem) h.mem).withOrbits G s :=
        ⟨_, fun k => hx (.inl k), hxA₂⟩
      obtain ⟨A, hA, hAA⟩ := hi.symm.exists_areCarried hG (fun _ => rfl) hA₂.isField.1 hs
      have hT₂ : T₂.IsIdentification (T₁ i) (.refl M) := by
        simpa using (h₂.trans h₀ subset_rfl).isIdentification_frame.trans
          (hF i).isIdentification_frame.symm
      have h3 := (areCarried_of_isGaugeEquivalent (W := W') hin' hg).trans
        ((p₂.areCarried_pull_iff (p₁ i) (fun _ => rfl) (fun k => (hW' i k).symm) hT₂
          (by simpa using (hT' i).symm) hA₂.isField.1 hA.1).2 hAA.symm)
      have hsA := hAA.mem_withOrbits hG (fun _ => by rfl) hA₂.isField.1 hs
      obtain ⟨h4, h5⟩ := (h.isSolution_and_isRegular_iff hP hPs hPC hP' (hP₁ i) (hPc₁ i) (hT' i)
        (hW' i) hA hsA hB h3).1 ⟨B.2.1.1, B.2.2⟩
      exact ⟨i, ⟨A, ⟨h4, hsA⟩, h5⟩, h3⟩
    · intro i l A A' B B' hBA hBA'
      have h1 : W'.AreCarried W' (outerGroups _ G) B.1 B'.1 ↔
          ((hF i).ends W h.mem).AreCarried ((hF l).ends W h.mem) G A.1 A'.1 := by
        rw [← (p₁ i).areCarried_pull_iff (p₁ l) (fun _ => rfl)
          (fun k => (hW' i k).trans (hW' l k).symm) (hT i l)
            (by simpa using (hT' i).trans (hT' l).symm) A.2.1.1.isField.1 A'.2.1.1.isField.1]
        exact ⟨fun h => hBA.symm.trans (h.trans hBA'), fun h => hBA.trans (h.trans hBA'.symm)⟩
      refine h1.trans ⟨fun h => ?_, fun h => ?_⟩
      · obtain rfl := hinj i l h.areIsomorphic
        exact congrArg (Sigma.mk i) (Quotient.sound h)
      · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
        exact Quotient.exact (eq_of_heq h)
  refine (orbitNumber_eq_natCard_classes hin'
    (hPs.areSlicewise_outer h.isClosed h.mem hPC (fun _ => rfl) hP' hP') _).trans
      ((congrArg Nat.cast key).trans ?_)
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => (orbitNumber_eq_natCard_classes hin
    (hPs.carryFamily (hF i) h.isClosed hPC h.mem).areSlicewise s).symm

/-- **The number of solutions without the points** is the sum of the numbers of solutions on the
bundles which are isomorphic without them. -/
theorem IsConical.outerNumber_eq_sum (h : IsConical F W G N₀ q c r O C ν)
    (hP : P.IsCylindrical W) (hPs : W.IsSlicewise G (P.term ())) (hPC : P.IsWithin C)
    (hF' : AreAllBundles W G P h.isClosed h.mem hPC hF) {p : Puncture W' W j q K}
    (hCK : Disjoint C K) {hF₁ : ∀ i, (F₁' i).IsRelative F' (p.outer C)}
    {p₁ : ∀ i, Puncture ((hF₁ i).ends W' (p.mem_outer h.mem)) ((hF i).ends W h.mem) j q K}
    (hP₁ : ∀ i, (p₁ i).IsPulled (P₁' i) ((hF i).carryFamily h.isClosed hPC))
    (hPc : ∀ i, (P₁' i).IsCylindrical ((hF₁ i).ends W' (p.mem_outer h.mem)))
    {T₀' : MetricFrame I O 4} {F₀' : QuaternionBundle T₀'} {h₀' : F₀'.IsRelative F' (p.outer C)}
    {p₀ : Puncture (h₀'.ends W' (p.mem_outer h.mem)) (h₀.ends W h.mem) j q K}
    {P₀ : Family F₀' Unit} (hP₀ : p₀.IsPulled P₀ (h₀.carryFamily h.isClosed hPC))
    (hPc₀ : P₀.IsCylindrical (h₀'.ends W' (p.mem_outer h.mem)))
    (hf : ∀ x, Finite (Quotient ((P₀.problem fun _ _ => ()).setoid
      ((h₀'.ends W' (p.mem_outer h.mem)).ofDimension (P₀.problem fun _ _ => ()) x 0)))) (s t) :
    open scoped Classical in
    (h₀'.ends W' (p.mem_outer h.mem)).outerNumber G P₀ s t =
      ∑ i with ((hF₁ i).ends W' (p.mem_outer h.mem)).AreIsomorphic
          (h₀'.ends W' (p.mem_outer h.mem)) (outerGroups _ G),
        (F₁ i).orbitNumber (((hF i).ends W h.mem).symmetries G)
          (((hF i).carryFamily h.isClosed hPC).problem fun _ _ => ())
            {z | z.2 ∈ ((hF i).ends W h.mem).withOrbits G s} 1 := by
  classical
  have hG (k) : (N k).datum.IsUniformGroup (G k) := (h.isSymmetryGroup k).isUniformGroup
  have hT (i) : (T₁' i).IsIdentification T₀' (.refl O) := by
    simpa using (hF₁ i).isIdentification_frame.trans h₀'.isIdentification_frame.symm
  rw [Finset.sum_subtype _ (fun i => Finset.mem_filter_univ i)]
  refine h.outerNumber_eq_sum_of_forall hP hPs hPC hCK hP₀ hPc₀ (fun i => hP₁ i.1)
    (fun i => hPc i.1) (fun i => hT i.1) (fun _ _ => rfl) (fun i => i.2.symm)
      (fun i l h => Subtype.ext (hF'.eq_of_areIsomorphic h)) (fun {T₂ F₂} h₂ => ?_) hf s t
  rintro ⟨p₂⟩ x z hz
  obtain ⟨i, hi⟩ := hF'.exists_areIsomorphic h₂ hz
  have hz' := hz.1.isField.1
  obtain ⟨A, hA, hAz⟩ := hi.symm.exists_areCarried hG (fun _ => rfl) hz' ⟨x, fun _ => rfl, hz.2.1⟩
  have hT₂ : T₂.IsIdentification (T₁ i) (.refl M) := by
    simpa using h₂.isIdentification_frame.trans (hF i).isIdentification_frame.symm
  exact ⟨⟨i, ((p₂.areCarried_pull_iff (p₁ i) (fun _ => rfl) (fun _ => rfl) hT₂
    (by simpa using (hT i).symm) hz' hA.1).2 hAz.symm).areIsomorphic.symm⟩, hi⟩

/-- **The number of solutions without the points**, for bundles which are the same without them. -/
theorem IsConical.outerNumber_eq_sum_of_nonempty (h : IsConical F W G N₀ q c r O C ν)
    (hP : P.IsCylindrical W) (hPs : W.IsSlicewise G (P.term ())) (hPC : P.IsWithin C)
    {p : Puncture W' W j q K} (hCK : Disjoint C K) (hP' : p.IsPulled P' P)
    (hPc : P'.IsCylindrical W') (hp : ∀ i, Nonempty (Puncture W' ((hF i).ends W h.mem) j q K))
    (hinj : ∀ i l, ((hF i).ends W h.mem).AreIsomorphic ((hF l).ends W h.mem) G → i = l)
    (hall : ∀ {T₂ : MetricFrame I M 4} {F₂ : QuaternionBundle T₂} (h₂ : F₂.IsRelative F C),
      Nonempty (Puncture W' (h₂.ends W h.mem) j q K) → ∀ {x z},
        z ∈ ((h₂.carryFamily h.isClosed hPC).problem fun _ _ => ()).solutions
          ((h₂.ends W h.mem).ofDimension
            ((h₂.carryFamily h.isClosed hPC).problem fun _ _ => ()) x 0) →
          ∃ i, (h₂.ends W h.mem).AreIsomorphic ((hF i).ends W h.mem) G)
    (hf : ∀ x, Finite (Quotient ((P'.problem fun _ _ => ()).setoid
      (W'.ofDimension (P'.problem fun _ _ => ()) x 0)))) (s t) :
    W'.outerNumber G P' s t = ∑ i, (F₁ i).orbitNumber (((hF i).ends W h.mem).symmetries G)
      (((hF i).carryFamily h.isClosed hPC).problem fun _ _ => ())
        {z | z.2 ∈ ((hF i).ends W h.mem).withOrbits G s} 1 := by
  have hT := (QuaternionBundle.IsRelative.refl F' univ).isIdentification_frame
  exact h.outerNumber_eq_sum_of_forall (h₀ := .refl F C) hP hPs hPC hCK
    (hP'.carry_of_isRelative (.refl F C) h.isClosed h.mem hCK hPC p) hPc
      (fun i => hP'.carry_of_isRelative (hF i) h.isClosed h.mem hCK hPC (hp i).some) (fun _ => hPc)
        (fun _ => hT) (fun _ _ => rfl) (fun _ => areIsomorphic_refl) hinj hall hf s t

end ModTwoSlice

end FurtherProofs.Orbifold
