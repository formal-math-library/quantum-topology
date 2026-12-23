/-
Sums over the twists of one half of a four-manifold with a neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Parts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.RegularFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.FiniteClasses
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.PairSystem
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.TwistedPairs

/-!
# Sums over twists

One half of a four-manifold with a neck is twisted by gauge transformations of the slices.  Two
monopoles on the halves with limits of the same classes on the neck are matched for one of the
twists.  There are finitely many twists, up to those which extend over the halves, for which some
monopoles of dimension zero are matched.  So the sum over these twists is the sum over the classes
on the neck of the products of the numbers of monopoles on the halves.

## Main definition

* `FurtherProofs.MonopoleKnot.HasPairSums`: the sum over the matched pairs for some twists.

## Main result

* `FurtherProofs.MonopoleKnot.exists_hasPairSums`: **the sum over all twists**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {L : Type} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L] [MeasurableSpace L]
  [BorelSpace L] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {R : Type} [TopologicalSpace R] [ChartedSpace H' R]
  [IsManifold I' ∞ R] [MeasurableSpace R] [BorelSpace R] {T : MetricFrame I L 4}
  {T' T'' : MetricFrame I' R 4} {S : SpincBundle T} {S' : SpincBundle T'} {S'' : SpincBundle T''}
  {K : Type} {κ κ' : Type*} {N : K → SliceDatum} {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum}
  {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}

variable {W : S.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)}
  {W' : S'.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}
  {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)} {v : ∀ k, (N k).Slice → ℂ}
  {c : ∀ k, (N₁ k).CriticalClass} {c' : ∀ k, (N₂ k).CriticalClass}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace L] [BorelSpace L] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace R] [BorelSpace R] in
theorem IsMatchedBy.of_isGaugeEquivalent {a a' : L → PairSpace} {b b' : R → PairSpace}
    (h : IsMatchedBy W W' v c c' a b) (ha : IsGaugeEquivalent T a a')
    (hb : IsGaugeEquivalent T' b b') : IsMatchedBy W W' v c c' a' b' := by
  obtain ⟨a₁, b₁, x, y, z, h1, h2, h3⟩ := h
  exact ⟨a₁, b₁, x, y, z, (equivalence_isGaugeEquivalent T).trans
    ((equivalence_isGaugeEquivalent T).symm ha) h1, (equivalence_isGaugeEquivalent T').trans
      ((equivalence_isGaugeEquivalent T').symm hb) h2, h3⟩

variable (W W') in
/-- For all limits `c` and `c'` at the ends which are not joined, the pairs `w a j` are the pairs of
monopoles of dimension zero which are matched on the neck after the twist `F a` of the second half.
The sum of their signs is the sum over the limits on the neck of the products of the numbers of
monopoles, also with weights `f` which depend on these limits. -/
def HasPairSums (P : S.Family Unit) (P' : S'.Family Unit)
    (σ : (∀ k, (N₁ k).CriticalClass) → (∀ k, (N k).CriticalClass) → Unit × (L → PairSpace) → ℤ)
    (σ' : (∀ k, (N₂ k).CriticalClass) → (∀ k, (N k).CriticalClass) → Unit × (R → PairSpace) → ℤ)
    {n : ℕ} {T'' : Fin n → MetricFrame I' R 4} {S'' : ∀ a, SpincBundle (T'' a)}
    (W'' : ∀ a, (S'' a).Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)) (F : ∀ a, S'.Transport (S'' a))
    (P'' : ∀ a, (S'' a).Family Unit) : Prop :=
  ∀ c c', ∃ (γ : Fin n → Type) (_ : ∀ a, Fintype (γ a))
    (w : ∀ a, γ a → (Unit × (L → PairSpace)) × (Unit × (R → PairSpace)))
    (u : ∀ a, γ a → ∀ k, (N k).CriticalClass),
    (∀ a, IsPairSystem W (W'' a) (P.problem fun _ _ => ()) ((P'' a).problem fun _ _ => ()) univ univ
      c c' (w a)) ∧
    (∀ a j, (w a j).1.2 ∈ withLimits W.toEnd (Sum.rec (u a j) c) ∧
      (w a j).2.2 ∈ withLimits (W'' a).toEnd (Sum.rec (u a j) c')) ∧
    ∀ f : (∀ k, (N k).CriticalClass) → ℤ, ∑ a, ∑ j, f (u a j) * (σ c (u a j) (w a j).1 *
      σ' c' (u a j) ((w a j).2.1, (F a).carry (w a j).2.2)) =
        ∑ᶠ u, f u * ((P.problem fun _ _ => ()).count {z | z.2 ∈ withLimits W.toEnd (Sum.rec u c) ∧
          z.1 ∈ univ} (σ c u) * (P'.problem fun _ _ => ()).count {z | z.2 ∈ withLimits W'.toEnd
            (Sum.rec u c') ∧ z.1 ∈ univ} (σ' c' u))

variable [BoundarylessManifold I L] [SigmaCompactSpace L] [T2Space L] [BoundarylessManifold I' R]
  [SigmaCompactSpace R] [T2Space R] [Finite K] [Finite κ] [Finite κ']

/-- **Matched pairs on a twisted half** are pairs of monopoles which are matched after the twist. -/
private theorem exists_isPairSystem {F : S'.Transport S''}
    {η : ∀ k, (Sum.elim N N₂ k).Slice → Circle} (hF : F.IsFlat W' W'' η)
    {P : S.Family Unit} {P' : S'.Family Unit} {P'' : S''.Family Unit}
    (hP : P.IsRegularOver W (fun _ _ => ()) univ 0)
    (hP' : P'.IsRegularOver W' (fun _ _ => ()) univ 0)
    (h : F.Carries P' P'') {A : (∀ k, (N k).CriticalClass) → Finset (Unit × (L → PairSpace))}
    {B : (∀ k, (N k).CriticalClass) → Finset (Unit × (R → PairSpace))}
    (hA : ∀ u, ∀ z ∈ A u, z ∈ (P.problem fun _ _ => ()).solutions
      {z | z.2 ∈ withLimits W.toEnd (Sum.rec u c) ∧ z.1 ∈ univ} ∧
        (P.problem fun _ _ => ()).IsRegular z)
    (hA' : ∀ u, ∀ z ∈ (P.problem fun _ _ => ()).solutions
      {z | z.2 ∈ withLimits W.toEnd (Sum.rec u c) ∧ z.1 ∈ univ},
        (P.problem fun _ _ => ()).IsRegular z →
          ∃! r, r ∈ A u ∧ r.1 = z.1 ∧ S.theory.IsGaugeEquivalent r.2 z.2)
    (hB : ∀ u, ∀ z ∈ B u, z ∈ (P'.problem fun _ _ => ()).solutions
      {z | z.2 ∈ withLimits W'.toEnd (Sum.rec u c') ∧ z.1 ∈ univ} ∧
        (P'.problem fun _ _ => ()).IsRegular z)
    (hB' : ∀ u, ∀ z ∈ (P'.problem fun _ _ => ()).solutions
      {z | z.2 ∈ withLimits W'.toEnd (Sum.rec u c') ∧ z.1 ∈ univ},
        (P'.problem fun _ _ => ()).IsRegular z →
          ∃! r, r ∈ B u ∧ r.1 = z.1 ∧ S'.theory.IsGaugeEquivalent r.2 z.2) :
    ∃ w : {p : Σ u, A u × B u //
        IsMatchedBy W W' (fun k y => (η (.inl k) y : ℂ)) c c' p.2.1.1.2 p.2.2.1.2} →
        (Unit × (L → PairSpace)) × (Unit × (R → PairSpace)),
      IsPairSystem W W'' (P.problem fun _ _ => ()) (P''.problem fun _ _ => ()) univ univ c c' w ∧
        ∀ p, IsGaugeEquivalent T p.1.2.1.1.2 (w p).1.2 ∧
          IsGaugeEquivalent T' p.1.2.2.1.2 (F.carry (w p).2.2) := by
  have hC := hP.hasRegularEnds.isCondition
  let e := h.transfer.isomorphism
  choose a b hga hgb hab using fun p : {p : Σ u, A u × B u //
      IsMatchedBy W W' (fun k y => (η (.inl k) y : ℂ)) c c' p.2.1.1.2 p.2.2.1.2} =>
    p.2.exists_isMatched hF (fun _ _ => rfl) hC h (hA p.1.1 _ p.1.2.1.2).1.1
      (hB p.1.1 _ p.1.2.2.2).1.1
  refine ⟨fun p => (((), a p), ((), b p)), ⟨fun p => ?_, fun w hw => ?_⟩, fun p => ⟨hga p, hgb p⟩⟩
  · obtain ⟨⟨h1, -⟩, h3⟩ := hA p.1.1 _ p.1.2.1.2
    obtain ⟨⟨h4, -⟩, h6⟩ := hB p.1.1 _ p.1.2.2.2
    exact ⟨hab p, (P.isGaugeInvariant_problem hC).hasDimension h1.isField (hab p).left.isField
      (hga p) h3.hasDimension, (e.hasDimension_iff (hab p).right).1
        ((P'.isGaugeInvariant_problem
          (S'.theory.isCondition_of_contDiff contDiff_const)).hasDimension h4.isField
            ((e.isField_iff _).2 (hab p).right.isField) (hgb p) h6.hasDimension), trivial, trivial⟩
  · obtain ⟨x, y, z, hx, hy, hz, h1, h2⟩ := hw.exists_limits
    choose u hu using fun k => (hx k).exists_isRepresentedBy
    have h3 : w.1.2 ∈ withLimits W.toEnd (Sum.rec u c) :=
      h1.mem_withLimits W.isEndSystem (Sum.rec hu hy)
    have h4 : F.carry w.2.2 ∈ withLimits W'.toEnd (Sum.rec u c') :=
      (hF.carry_mem_withLimits_iff hw.right.isField.1).2 <|
        h2.mem_withLimits W''.isEndSystem (Sum.rec hu hz)
    have h5 := (e.isSolution_iff w.2.1 w.2.2).2 hw.right
    obtain ⟨r, ⟨hr, hr1, hr2⟩, hr3⟩ := hA' u w.1 ⟨hw.left, h3, trivial⟩
      ((hP.isRegularTo _).isRegular ⟨hw.left, h3, subset_closure trivial⟩ hw.hasDimension_left
        le_rfl)
    obtain ⟨q, ⟨hq, hq1, hq2⟩, hq3⟩ := hB' u (w.2.1, F.carry w.2.2) ⟨h5, h4, trivial⟩
      ((hP'.isRegularTo _).isRegular ⟨h5, h4, subset_closure trivial⟩
        ((e.hasDimension_iff hw.right).2 hw.hasDimension_right) le_rfl)
    have ht := equivalence_isGaugeEquivalent T
    have ht' := equivalence_isGaugeEquivalent T'
    refine ⟨⟨⟨u, ⟨r, hr⟩, ⟨q, hq⟩⟩, (hw.toIsMatched.isMatchedBy hF
      fun _ _ => rfl).of_isGaugeEquivalent (ht.symm hr2) (ht'.symm hq2)⟩,
        ⟨⟨rfl, ht.trans (ht.symm (hga _)) hr2⟩, rfl,
          F.isGaugeEquivalent_carry_iff.1 (ht'.trans (ht'.symm (hgb _)) hq2)⟩, ?_⟩
    rintro ⟨⟨u', ⟨r', hr'⟩, ⟨q', hq'⟩⟩, h6⟩ ⟨⟨-, h7⟩, -, h8⟩
    have h9 : S.theory.IsGaugeEquivalent r'.2 w.1.2 :=
      ht.trans (hga ⟨⟨u', ⟨r', hr'⟩, ⟨q', hq'⟩⟩, h6⟩) h7
    have h10 : S'.theory.IsGaugeEquivalent q'.2 (F.carry w.2.2) :=
      ht'.trans (hgb ⟨⟨u', ⟨r', hr'⟩, ⟨q', hq'⟩⟩, h6⟩) (F.isGaugeEquivalent_carry_iff.2 h8)
    have h11 := hP.hasRegularEnds.eq_of_mem_withLimits hw.left h3
      (IsGaugeEquivalent.mem_withLimits h9 (hA u' r' hr').1.2.1)
    obtain rfl : u = u' := funext fun k => congrFun h11 (.inl k)
    obtain rfl := hr3 r' ⟨hr', rfl, h9⟩
    obtain rfl := hq3 q' ⟨hq', rfl, h10⟩
    rfl

/-- **The sum over all twists.** -/
theorem exists_hasPairSums {P : S.Family Unit} {P' : S'.Family Unit}
    (hP : P.IsRegularOver W (fun _ _ => ()) univ 0)
    (hP' : P'.IsRegularOver W' (fun _ _ => ()) univ 0)
    {σ : (∀ k, (N₁ k).CriticalClass) → (∀ k, (N k).CriticalClass) → Unit × (L → PairSpace) → ℤ}
    {σ' : (∀ k, (N₂ k).CriticalClass) → (∀ k, (N k).CriticalClass) → Unit × (R → PairSpace) → ℤ}
    (hσ : ∀ c u, (P.problem fun _ _ => ()).IsCounted
      {z | z.2 ∈ withLimits W.toEnd (Sum.rec u c) ∧ z.1 ∈ univ} (σ c u))
    (hσ' : ∀ c u, (P'.problem fun _ _ => ()).IsCounted
      {z | z.2 ∈ withLimits W'.toEnd (Sum.rec u c) ∧ z.1 ∈ univ} (σ' c u))
    {ι : Type*} {T'' : ι → MetricFrame I' R 4} {S'' : ∀ i, SpincBundle (T'' i)}
    {W'' : ∀ i, (S'' i).Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)} {F : ∀ i, S'.Transport (S'' i)}
    {η : ι → ∀ k, (Sum.elim N N₂ k).Slice → Circle} (hF : ∀ i, (F i).IsFlat W' (W'' i) (η i))
    {P'' : ∀ i, (S'' i).Family Unit} (h : ∀ i, (F i).Carries P' (P'' i)) (r : Setoid ι)
    (hη : ∀ v : ∀ k, (N k).Slice → ℂ, (∀ k, v k ∈ gaugeGroup (N k).Slice) →
      ∃ i, ∀ k y, (η i (.inl k) y : ℂ) = v k y)
    (hr : ∀ i i' c c' a b, IsMatchedBy W W' (fun k y => (η i (.inl k) y : ℂ)) c c' a b →
      (IsMatchedBy W W' (fun k y => (η i' (.inl k) y : ℂ)) c c' a b ↔ r i i')) :
    ∃ (n : ℕ) (i : Fin n → ι), (Pairwise fun a b => ¬r (i a) (i b)) ∧
      (∀ i', (∀ a, ¬r i' (i a)) → ∀ c c' w, ¬IsZeroPair W (W'' i') (P.problem fun _ _ => ())
        ((P'' i').problem fun _ _ => ()) univ univ c c' w) ∧
      HasPairSums W W' P P' σ σ' (fun a => W'' (i a)) (fun a => F (i a)) fun a => P'' (i a) := by
  classical
  have hf (k : K) : Finite (N k).CriticalClass :=
    (hP.hasRegularEnds.isRegular (.inl k)).finite_criticalClass
  have hf₁ (k : κ) : Finite (N₁ k).CriticalClass :=
    (hP.hasRegularEnds.isRegular (.inr k)).finite_criticalClass
  have hf₂ (k : κ') : Finite (N₂ k).CriticalClass :=
    (hP'.hasRegularEnds.isRegular (.inr k)).finite_criticalClass
  have := Fintype.ofFinite (∀ k, (N k).CriticalClass)
  choose A hA hA' using fun c u => (hσ c u).exists_finset
  choose B hB hB' using fun c u => (hσ' c u).exists_finset
  -- each pair is matched by some twist
  have h1 (c c') (p : Σ u, A c u × B c' u) : ∃ i, IsMatchedBy W W' (fun k y => (η i (.inl k) y : ℂ))
      c c' p.2.1.1.2 p.2.2.1.2 := by
    obtain ⟨v, hv, h2⟩ := exists_isMatchedBy (c := c) (c' := c') (s := p.1)
      hP.hasRegularEnds.toHasRegularSlices hP'.hasRegularEnds.toHasRegularSlices
      (hA c p.1 _ p.2.1.2).1.1 (hB c' p.1 _ p.2.2.2).1.1
      (hA c p.1 _ p.2.1.2).1.2.1 (hB c' p.1 _ p.2.2.2).1.2.1
    obtain ⟨i, hi⟩ := hη v hv
    exact ⟨i, (funext fun k => funext (hi k) : (fun k y => (η i (.inl k) y : ℂ)) = v) ▸ h2⟩
  choose g hg using h1
  let q (p : Σ (c : ∀ k, (N₁ k).CriticalClass) (c' : ∀ k, (N₂ k).CriticalClass) (u : _),
    A c u × B c' u) : Quotient r := ⟦g p.1 p.2.1 p.2.2⟧
  have hq : Finite (range q) := inferInstance
  let e := Finite.equivFin (range q)
  let i (a : Fin (Nat.card (range q))) : ι := (e.symm a).1.out
  have hi (p) : r (g p.1 p.2.1 p.2.2) (i (e ⟨q p, p, rfl⟩)) := by
    simp only [i, Equiv.symm_apply_apply]
    exact r.symm (Quotient.mk_out _)
  have h2 {c c'} {p : Σ u, A c u × B c' u} {j : ι} :
      IsMatchedBy W W' (fun k y => (η j (.inl k) y : ℂ)) c c' p.2.1.1.2 p.2.2.1.2 ↔
        r (g c c' p) j := hr _ _ _ _ _ _ (hg c c' p)
  have h3 (j c c') := exists_isPairSystem (c := c) (c' := c') (hF j) hP hP' (h j) (hA c) (hA' c)
    (hB c') (hB' c')
  refine ⟨_, i, fun a b hab h4 =>
    hab (e.symm.injective (Subtype.ext (Quotient.out_equiv_out.1 h4))), fun j hj c c' w hw => ?_,
      fun c c' => ?_⟩
  · obtain ⟨w', hw', -⟩ := h3 j c c'
    obtain ⟨p, -, -⟩ := hw'.existsUnique w hw
    exact hj _ (r.trans (r.symm (h2.1 p.2)) (hi ⟨c, c', p.1⟩))
  choose w hw hw' using fun a => h3 (i a) c c'
  have h4 (a j) : (w a j).1.2 ∈ withLimits W.toEnd (Sum.rec j.1.1 c) :=
    IsGaugeEquivalent.mem_withLimits (hw' a j).1 (hA c j.1.1 _ j.1.2.1.2).1.2.1
  have h5 (a j) : (F (i a)).carry (w a j).2.2 ∈ withLimits W'.toEnd (Sum.rec j.1.1 c') :=
    IsGaugeEquivalent.mem_withLimits (hw' a j).2 (hB c' j.1.1 _ j.1.2.2.2).1.2.1
  have hγ (a) : Fintype {p : Σ u, A c u × B c' u // IsMatchedBy W W'
    (fun k y => (η (i a) (.inl k) y : ℂ)) c c' p.2.1.1.2 p.2.2.1.2} := .ofFinite _
  refine ⟨_, hγ, w, fun a j => j.1.1, hw, fun a j => ⟨h4 a j, ((hF (i a)).carry_mem_withLimits_iff
    ((hw a).isZeroPair j).right.isField.1).1 (h5 a j)⟩, fun f => ?_⟩
  have h7 (a j) : f j.1.1 * (σ c j.1.1 (w a j).1 * σ' c' j.1.1 ((w a j).2.1,
      (F (i a)).carry (w a j).2.2)) = f j.1.1 * (σ c j.1.1 j.1.2.1.1 * σ' c' j.1.1 j.1.2.2.1) :=
    (congrArg (f j.1.1 * ·) (congrArg₂ (· * ·)
      ((hσ c j.1.1).eq_of_isGaugeEquivalent _ (hA c j.1.1 _ j.1.2.1.2).1 _
        ⟨((hw a).isZeroPair j).left, h4 a j, trivial⟩ rfl (hw' a j).1 (hA c j.1.1 _ j.1.2.1.2).2).2
      ((hσ' c' j.1.1).eq_of_isGaugeEquivalent _ (hB c' j.1.1 _ j.1.2.2.2).1 _
        ⟨((h (i a)).transfer.isomorphism.isSolution_iff _ _).2 ((hw a).isZeroPair j).right, h5 a j,
          trivial⟩ rfl (hw' a j).2 (hB c' j.1.1 _ j.1.2.2.2).2).2)).symm
  have h8 : (fun p => p.2.1 : (Σ a, {p : Σ u, A c u × B c' u // IsMatchedBy W W'
      (fun k y => (η (i a) (.inl k) y : ℂ)) c c' p.2.1.1.2 p.2.2.1.2}) → _).Bijective := by
    refine ⟨?_, fun p => ⟨⟨_, p, h2.2 (hi ⟨c, c', p⟩)⟩, rfl⟩⟩
    rintro ⟨a, p, hp⟩ ⟨b, _, hp'⟩ rfl
    obtain rfl : a = b := e.symm.injective
      (Subtype.ext (Quotient.out_equiv_out.1 (r.trans (r.symm (h2.1 hp)) (h2.1 hp'))))
    rfl
  rw [finsum_eq_sum_of_fintype, ← Fintype.sum_sigma', Fintype.sum_bijective _ h8 _
    (fun p => f p.1 * (σ c p.1 p.2.1 * σ' c' p.1 p.2.2)) fun x => h7 x.1 x.2, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun u _ => ?_
  dsimp only
  rw [(P.problem fun _ _ => ()).count_eq_sum (hσ c u).eq_of_isGaugeEquivalent (hA c u) (hA' c u),
    (P'.problem fun _ _ => ()).count_eq_sum (hσ' c' u).eq_of_isGaugeEquivalent (hB c' u) (hB' c' u),
    ← Finset.sum_coe_sort (A c u), ← Finset.sum_coe_sort (B c' u), Finset.sum_mul_sum,
    ← Finset.mul_sum, Fintype.sum_prod_type]

end FurtherProofs.MonopoleKnot
