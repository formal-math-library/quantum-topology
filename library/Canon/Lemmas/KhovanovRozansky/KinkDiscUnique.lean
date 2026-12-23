import Canon.Lemmas.KhovanovRozansky.CrossinglessHomology
import Canon.Lemmas.KhovanovRozansky.HomotopyInverse
import Canon.Lemmas.KhovanovRozansky.KinkStep
import Canon.Lemmas.KhovanovRozansky.KinkUnique

/-!
# The kink has one step map, whatever the disc and the marks

On a matching of the circle with the kink that a first Reidemeister move makes, a map inside the
disc is linear over a mark of the kink.  So the map that it induces is told by the image of the
class of `1`, and that image lies in a line.  It is not zero for an isomorphism in the homotopy
category, as that induces an injective map.  The mark lies on one of the two lobes of the kink,
the one outside the disc; the two lobes act alike on homology, so the choice of the lobe does not
matter.

## Main results

* `KhovanovRozansky.KinkMove.exists_induces_assigned_isMadeBy`: the map of the move on the
  matching with two marks is the one induced on every matching that the move makes.
-/

noncomputable section

open MatrixFactorization MvPolynomial
open scoped DirectSum

namespace KhovanovRozansky

/-- The value of an induced map at the class over a cycle. -/
theorem DiscMatching.Induces.exists_apply {X Y : Σ P : Diagram.PD, P.Orientation}
    {L : DiscMatching X Y} {n : ℕ} {p : ZMod 2}
    {g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}
    {φ : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
      ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2)}
    (hφ : L.Induces n p 0 0 g φ) {ε : ZMod 2} {i j : ℤ} {v : L.marking.Chain n}
    {z : linkHomology n X.1 X.2 i j} (hv : L.IsCycleOver n ε i j v z) :
    ∃ z' : linkHomology n Y.1 Y.2 i j,
      φ (DirectSum.lof ℚ (ℤ × ℤ) (fun a => ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2))
          (i, j) z) =
        DirectSum.lof ℚ (ℤ × ℤ) (fun a => ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2))
          (i, j) z' ∧
      KhovanovRozansky.Represents n Y (ε + p) i j (L.marking'.forget n (g v)) z' := by
  have h := (DiscMatching.induces_zero_iff.1 hφ).2 ε i j v z hv
  rwa [add_zero] at h

namespace KinkMove

variable {n : ℕ}

/-- The circle has no crossing. -/
instance isEmpty_crossing_circle : IsEmpty circle.1.Crossing :=
  ⟨fun c => c.elim0⟩

/-- The minimal marking of the kink has no arcs. -/
instance isEmpty_linkArcs_kink : IsEmpty (Fin (minimalMarking kink).linkArcs.length) := by
  rw [LinkMarking.linkArcs_minimalMarking]
  exact Fin.isEmpty'

/-- The basis element of the minimal marking of the kink that carries the homology of the
unknot. -/
def peakIndex : (minimalMarking kink).Index n
  | .inl _ => ((false, Sum.inl 1) : Bool × (Fin 2 ⊕ Fin 2))
  | .inr (.inl a) => isEmptyElim a
  | .inr (.inr q) => Fin.elim0 (α := Fin n) (Fin.cast (by decide +kernel) q)

/-- The crossing of the kink has not the positive sign of the complex. -/
theorem isPositive_kink :
    complex.isPositive _ (linkOrientation kink.1 kink.2) crossing = false := by
  decide +kernel

/-- The mark of the loop of the kink when the marks are erased. -/
def loopVariable : (minimalMarking kink).MarkVar :=
  (minimalMarking kink).arcMark _ ⟨.inl (crossing, 0), by decide +kernel⟩
    ⟨0, minimalMarking_marks_pos kink ⟨.inl (crossing, 0), by decide +kernel⟩⟩

/-- The minimal marking of the kink has the crossing as its only factor. -/
theorem sum_minimal_kink {M : Type*} [AddCommMonoid M] (F : (minimalMarking kink).Position → M) :
    ∑ r, F r = F (.inl crossing) := by
  have : IsEmpty (Fin (minimalMarking kink).marklessLoops.length) :=
    LinkMarking.isEmpty_marklessLoops fun l => l.elim0
  refine Fintype.sum_eq_single _ fun r hr => ?_
  rcases r with c | a | q
  · exact absurd (congrArg Sum.inl (Subsingleton.elim (α := Fin 1) c crossing)) hr
  · exact isEmptyElim a
  · exact isEmptyElim q

/-- A basis element of the minimal marking of the kink is told by its choice at the crossing. -/
theorem minimal_kink_ext {γ γ' : (minimalMarking kink).Index n}
    (h : (show Bool × (Fin 2 ⊕ Fin 2) from γ (.inl crossing)) = γ' (.inl crossing)) : γ = γ' := by
  have : IsEmpty (Fin (minimalMarking kink).marklessLoops.length) :=
    LinkMarking.isEmpty_marklessLoops fun l => l.elim0
  funext r
  rcases r with c | a | q
  · obtain rfl : c = crossing := Subsingleton.elim (α := Fin 1) _ _
    exact h
  · exact isEmptyElim a
  · exact isEmptyElim q

/-- On a marking of the kink, in the degrees of the class of `1`, a coefficient without odd
generators on the arcs is a number, and it is zero but at two elements of the oriented
resolution. -/
theorem apply_eq_C_of_arcs (hn : 0 < n) {m : LinkMarking kink} {w : m.Chain n}
    (hw : m.HasTridegree n 0 0 (1 - n) w) {γ : m.Index n}
    (h0 : ∀ a, (show Fin 2 from γ (.inr (.inl a))) = 0) :
    w γ = C (constantCoeff (w γ)) ∧
      (w γ ≠ 0 → (show Bool × (Fin 2 ⊕ Fin 2) from γ (.inl crossing)) = (false, .inl 0) ∨
        (show Bool × (Fin 2 ⊕ Fin 2) from γ (.inl crossing)) = (false, .inl 1)) := by
  classical
  have : IsEmpty (Fin m.marklessLoops.length) :=
    LinkMarking.isEmpty_marklessLoops fun l => l.elim0
  have hsum : ∀ {A : Type} [AddCommMonoid A] (F : ∀ r : m.Position, FactorGen n (m.kind r) → A),
      (∀ a : Fin m.linkArcs.length, F (.inr (.inl a)) (0 : Fin 2) = 0) →
      ∑ r, F r (γ r) = F (.inl crossing) (γ (.inl crossing)) := by
    intro A _ F hF
    refine Fintype.sum_eq_single _ fun r hr => ?_
    rcases r with c | a | q
    · exact absurd (congrArg Sum.inl (Subsingleton.elim (α := Fin 1) c crossing)) hr
    · rw [show γ (.inr (.inl a)) = (0 : Fin 2) from h0 a]
      exact hF a
    · exact isEmptyElim q
  obtain ⟨h₁, h₂⟩ := (hasTridegree_iff n m 0 0 (1 - n) w).1 hw γ
  rw [hsum (fun r => LinkMarking.genParity n (m.kind r)) (fun a => rfl),
    hsum (fun r => LinkMarking.genHeight n (m.kind r)) (fun a => rfl)] at h₁
  rw [hsum (fun r => LinkMarking.genDeg n (m.kind r)) (fun a => rfl)] at h₂
  have hk : m.kind (.inl crossing) = .inl false := congrArg Sum.inl isPositive_kink
  by_cases hne : w γ = 0
  · exact ⟨by simp [hne], fun h => absurd hne h⟩
  obtain ⟨hp, hh⟩ := h₁ hne
  rcases hy : (show Bool × (Fin 2 ⊕ Fin 2) from γ (.inl crossing)) with ⟨b, y⟩
  replace hy : γ (.inl crossing) = ((b, y) : Bool × (Fin 2 ⊕ Fin 2)) := hy
  rw [hy] at hp hh h₂
  change Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) y = 0 at hp
  change crossingHeight false b = 0 at hh
  change HasDegree (w γ) (1 - n - factorGenDeg n false (b, y)) at h₂
  obtain rfl : b = false := by
    cases b
    · rfl
    · simp [crossingHeight] at hh
  rcases y with y | y
  swap
  · simp at hp
  refine ⟨eq_C_of_hasDegree h₂ ?_, fun _ => ?_⟩
  · fin_cases y <;> simp [factorGenDeg] <;> omega
  · fin_cases y
    · exact .inl rfl
    · exact .inr rfl

/-- A cycle of the minimal marking of the kink in the degrees of the class of `1` lies in one
line. -/
theorem exists_eq_smul_peakIndex (hn : 0 < n) {w : (minimalMarking kink).Chain n}
    (hw : (minimalMarking kink).HasTridegree n 0 0 (1 - n) w)
    (hd : (minimalMarking kink).factorDifferential n w = 0) :
    ∃ b : ℚ, w = b • Finsupp.single peakIndex 1 := by
  classical
  have harc : ∀ γ : (minimalMarking kink).Index n,
      w γ = C (constantCoeff (w γ)) ∧ (w γ ≠ 0 →
        (show Bool × (Fin 2 ⊕ Fin 2) from γ (.inl crossing)) = (false, .inl 0) ∨
        (show Bool × (Fin 2 ⊕ Fin 2) from γ (.inl crossing)) = (false, .inl 1)) :=
    fun γ => apply_eq_C_of_arcs hn hw fun a => isEmptyElim a
  let ρ : (minimalMarking kink).Index n :=
    Function.update peakIndex (.inl crossing) ((false, .inr 1) : Bool × (Fin 2 ⊕ Fin 2))
  let σ : (minimalMarking kink).Index n :=
    Function.update peakIndex (.inl crossing) ((false, .inl 0) : Bool × (Fin 2 ⊕ Fin 2))
  have hmarks : complex.crossingMarks _ (linkOrientation kink.1 kink.2) (minimalMarking kink)
      crossing = (loopVariable, outerVariable, outerVariable, loopVariable) := rfl
  have hρ : ρ (.inl crossing) = ((false, .inr 1) : Bool × (Fin 2 ⊕ Fin 2)) :=
    Function.update_self _ _ _
  have hσ' : σ (.inl crossing) = ((false, .inl 0) : Bool × (Fin 2 ⊕ Fin 2)) :=
    Function.update_self _ _ _
  have hσ : w σ = 0 := by
    have h := DFunLike.congr_fun hd ρ
    rw [LinkMarking.factorDifferential_apply, Finsupp.zero_apply, sum_minimal_kink] at h
    rw [smul_eq_zero] at h
    have hs : ∀ x, MatrixFactorization.paritySign x ≠ 0 := fun x => by
      simp only [MatrixFactorization.paritySign]
      split_ifs <;> norm_num
    replace h := h.resolve_left (hs _)
    rw [Finset.sum_eq_single (((false, .inl 0) : Bool × (Fin 2 ⊕ Fin 2)))] at h
    · rw [hρ, show Function.update ρ (.inl crossing)
          ((false, .inl 0) : Bool × (Fin 2 ⊕ Fin 2)) = σ from Function.update_idem _ _ _] at h
      refine (mul_eq_zero.1 h).resolve_left ?_
      simp only [LinkMarking.dEntry, hmarks]
      simp [resolutionBlocks, resolutionZeroMatrices, arcPoly_diagonal,
        Nat.cast_add_one_ne_zero]
    · intro z _ hz
      obtain ⟨b, y⟩ := (z : Bool × (Fin 2 ⊕ Fin 2))
      rw [hρ]
      by_cases he : w (Function.update ρ (.inl crossing) ((b, y) : Bool × (Fin 2 ⊕ Fin 2))) = 0
      · rw [he, mul_zero]
      · rcases (harc _).2 he with h' | h' <;>
          simp only [Function.update_self, Prod.mk.injEq] at h' <;> obtain ⟨rfl, rfl⟩ := h'
        · exact absurd rfl hz
        · simp only [LinkMarking.dEntry, hmarks]
          simp [resolutionBlocks, resolutionZeroMatrices]
    · exact fun h' => absurd (LinkMarking.mem_genFinset n _) h'
  refine ⟨constantCoeff (w peakIndex), Finsupp.ext fun γ => ?_⟩
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs with he
  · subst he
    rw [smul_eq_C_mul, mul_one]
    exact (harc peakIndex).1
  · rw [smul_zero]
    by_contra hne
    rcases (harc γ).2 hne with h | h
    · exact hne (minimal_kink_ext (h.trans hσ'.symm) ▸ hσ)
    · exact he (minimal_kink_ext h).symm

/-! ### The two lobes -/

/-- The basis element of the wide edge over the one that carries the homology. -/
def wideIndex : (minimalMarking kink).Index n :=
  Function.update peakIndex (.inl crossing) ((true, .inl 1) : Bool × (Fin 2 ⊕ Fin 2))

/-- It is a cycle of the factorizations. -/
theorem factorDifferential_wideIndex :
    (minimalMarking kink).factorDifferential n (Finsupp.single wideIndex 1) = 0 := by
  refine (LinkMarking.factorDifferential_single _ n wideIndex).trans
    ((sum_minimal_kink _).trans (smul_eq_zero_of_right _ (Finset.sum_eq_zero fun h _ => ?_)))
  obtain ⟨b, y⟩ := (h : Bool × (Fin 2 ⊕ Fin 2))
  refine Finsupp.single_eq_zero.2 ?_
  change (if b = true then resolutionBlocks n true loopVariable outerVariable outerVariable
    loopVariable y (.inl 1) else 0) = 0
  generalize loopVariable = x
  generalize outerVariable = x'
  rcases y with y | y <;> fin_cases y <;> simp [resolutionBlocks, resolutionOneMatrices]
  all_goals intros; ring

/-- The map `χ₁` takes it to the difference of the marks of the two lobes. -/
theorem edgeDifferential_wideIndex :
    (minimalMarking kink).edgeDifferential n (Finsupp.single wideIndex 1) =
      (X loopVariable - X outerVariable : MvPolynomial (minimalMarking kink).MarkVar ℚ) •
        Finsupp.single peakIndex 1 := by
  classical
  refine (LinkMarking.edgeDifferential_single _ n wideIndex).trans ((sum_minimal_kink _).trans ?_)
  rw [sum_minimal_kink, if_neg (lt_irrefl _), Int.negOnePow_zero, Units.val_one, one_smul]
  refine (Finset.sum_eq_single ((false, .inl 1) : Bool × (Fin 2 ⊕ Fin 2)) (fun h _ hh => ?_)
    fun h => absurd (LinkMarking.mem_genFinset n _) h).trans ?_
  · refine Finsupp.single_eq_zero.2 ?_
    obtain ⟨b, y⟩ := (h : Bool × (Fin 2 ⊕ Fin 2))
    change (if true = !complex.isPositive _ (linkOrientation kink.1 kink.2) crossing ∧
      b = complex.isPositive _ (linkOrientation kink.1 kink.2) crossing then
        chiBlocks n true loopVariable outerVariable outerVariable loopVariable y (.inl 1)
          else 0) = 0
    rw [isPositive_kink]
    generalize loopVariable = x
    generalize outerVariable = x'
    cases b <;> rcases y with y | y <;> fin_cases y <;> simp [chiBlocks, chiOneMatrices] at hh ⊢
  · rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    refine congrArg₂ Finsupp.single (minimal_kink_ext (Function.update_self _ _ _)) ?_
    change (if true = !complex.isPositive _ (linkOrientation kink.1 kink.2) crossing ∧
      false = complex.isPositive _ (linkOrientation kink.1 kink.2) crossing then
        chiBlocks n true loopVariable outerVariable outerVariable loopVariable (.inl 1) (.inl 1)
          else 0) = _
    rw [isPositive_kink]
    generalize loopVariable = x
    generalize outerVariable = x'
    simp [chiBlocks, chiOneMatrices]

/-- On homology the mark of the loop acts as that of the outer segment. -/
theorem represents_outerVariable_pow {b : ℚ} {k : ℕ}
    {z : linkHomology n kink.1 kink.2 0 (1 - (n : ℤ) + 2 * (k : ℕ))}
    (h : Represents n kink 0 0 (1 - (n : ℤ) + 2 * (k : ℕ))
      (b • ((X loopVariable ^ k : MvPolynomial (minimalMarking kink).MarkVar ℚ) •
        Finsupp.single peakIndex 1)) z) :
    Represents n kink 0 0 (1 - (n : ℤ) + 2 * (k : ℕ))
      (b • ((X outerVariable ^ k : MvPolynomial (minimalMarking kink).MarkVar ℚ) •
        Finsupp.single peakIndex 1)) z := by
  classical
  set S : MvPolynomial (minimalMarking kink).MarkVar ℚ :=
    ∑ i ∈ Finset.range k, X loopVariable ^ i * X outerVariable ^ (k - 1 - i)
  have hgeom : S * (X loopVariable - X outerVariable) =
      X loopVariable ^ k - X outerVariable ^ k := (Commute.all _ _).geom_sum₂_mul k
  have ht : (minimalMarking kink).HasTridegree n 0 (0 - 1) (1 - (n : ℤ) + 2 * (k : ℕ))
      (S • Finsupp.single wideIndex 1) := by
    refine (hasTridegree_iff n _ _ _ _ _).2 fun γ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
    split_ifs with hγ
    · subst hγ
      rw [sum_minimal_kink fun r => LinkMarking.genParity n _ (wideIndex r),
        sum_minimal_kink fun r => LinkMarking.genHeight n _ (wideIndex r),
        sum_minimal_kink fun r => LinkMarking.genDeg n _ (wideIndex r)]
      change (S ≠ 0 → (0 : ZMod 2) = 0 ∧ crossingHeight
          (complex.isPositive _ (linkOrientation kink.1 kink.2) crossing) true = 0 - 1) ∧
        HasDegree S (1 - (n : ℤ) + 2 * (k : ℕ) - factorGenDeg n
          (complex.isPositive _ (linkOrientation kink.1 kink.2) crossing) (true, .inl 1))
      rw [isPositive_kink]
      refine ⟨fun _ => ⟨rfl, rfl⟩, IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_⟩
      convert ((isWeightedHomogeneous_X ℚ (fun _ => (2 : ℤ)) loopVariable).pow i).mul
        ((isWeightedHomogeneous_X ℚ (fun _ => (2 : ℤ)) outerVariable).pow (k - 1 - i)) using 1
      have := Finset.mem_range.1 hi
      simp only [factorGenDeg, nsmul_eq_mul]
      simp
      omega
    · exact ⟨fun h => absurd rfl h, isWeightedHomogeneous_zero _ _ _⟩
  have hz : Represents n kink 0 0 (1 - (n : ℤ) + 2 * (k : ℕ))
      ((minimalMarking kink).edgeDifferential n (S • Finsupp.single wideIndex 1)) 0 := by
    refine represents_zero_of_eq (x := 0) (z := S • Finsupp.single wideIndex 1)
      ht.edgeDifferential ?_ ht ?_ (by rw [map_zero, zero_add])
    · rw [← LinkMarking.edgeDifferential_factorDifferential, map_smul,
        factorDifferential_wideIndex, smul_zero, map_zero]
    · rw [map_smul, factorDifferential_wideIndex, smul_zero]
  have h' := h.add (hz.smul (-b))
  rw [smul_zero, add_zero, map_smul, edgeDifferential_wideIndex, smul_smul S, hgeom] at h'
  convert h' using 1
  rw [sub_smul, smul_sub, neg_smul, neg_smul]
  abel

/-! ### The map of the move -/

/-- The parity, degree and class of a power on the circle. -/
theorem hasTridegree_powerIndex (k : Fin n) :
    (minimalMarking circle).HasTridegree n 1 0 (1 - (n : ℤ) + 2 * (k : ℕ))
      (Finsupp.single (powerIndex k) 1) := by
  have h := LinkMarking.hasTridegree_single_crossingless (n := n) (powerIndex k)
  rw [loopExponent_circle, Finsupp.degree_single] at h
  convert h using 1
  · simp
  · show _ = (1 : ℕ) * (1 - (n : ℤ)) + _
    simp [show power (powerIndex k) = k from rfl]

/-- Over the class of `1` there is on every marking of the circle a cycle that is `1` at the odd
generator of the closing arc. -/
theorem exists_cycle_one (hn : 0 < n) {m : LinkMarking circle} (hm : ∀ l, 0 < m.loopMarks l) :
    ∃ v : m.Chain n, m.IsCycle n 1 0 (1 - n) v ∧ v (m.onesIndex hm m.closingArcs) = 1 := by
  have ht := hasTridegree_powerIndex (n := n) ⟨0, hn⟩
  rw [Nat.cast_zero, mul_zero, add_zero] at ht
  obtain ⟨v, hv, hf⟩ := LinkMarking.exists_isCycle_forget_eq hm (LinkMarking.isCycle_single ht)
  refine ⟨v, hv, ?_⟩
  have h := hv.1.isHomogeneous_apply m hm m.closingArcs (k := 0)
    (by rw [m.card_closingArcs hm]; simp)
  have h' := totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 h.totalDegree_le)
  have hμ := DFunLike.congr_fun hf (powerIndex ⟨0, hn⟩)
  rw [LinkMarking.forget_apply_crossingless m hm, h', Finsupp.single_eq_same, rename_C,
    loopExponent_circle, show power (powerIndex ⟨0, hn⟩ : (minimalMarking circle).Index n) =
      ⟨0, hn⟩ from rfl, Finsupp.single_zero, coeff_zero_C, ← C_1] at hμ
  rw [h', C_injective _ _ hμ, C_1]

/-- A map inside the disc of the move that induces an injective map takes the class of each power
to the class of that power of the mark of the outer segment, times one number that is not zero. -/
theorem exists_forall_represents (hn : 0 < n) {L : DiscMatching circle kink}
    (hm : ∀ l, 0 < L.marking.loopMarks l) {x : L.marking.MarkVar} {x' : L.marking'.MarkVar}
    (hx : x' ∈ L.marks x) {g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}
    (hg : L.IsInsideMap n 1 0 0 g)
    {φ : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n circle.1 circle.2 a.1 a.2)) →ₗ[ℚ]
      ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n kink.1 kink.2 a.1 a.2)}
    (hφ : L.Induces n 1 0 0 g φ) (hinj : Function.Injective φ) :
    ∃ b : ℚ, b ≠ 0 ∧ ∀ (k : Fin n) (z : linkHomology n circle.1 circle.2 0
        (1 - (n : ℤ) + 2 * (k : ℕ))),
      Represents n circle 1 0 _ (Finsupp.single (powerIndex k) 1) z →
      ∃ z', φ (DirectSum.lof ℚ (ℤ × ℤ)
            (fun a => ModuleCat.of ℚ (linkHomology n circle.1 circle.2 a.1 a.2))
            (0, 1 - (n : ℤ) + 2 * (k : ℕ)) z) =
          DirectSum.lof ℚ (ℤ × ℤ) (fun a => ModuleCat.of ℚ (linkHomology n kink.1 kink.2 a.1 a.2))
            (0, 1 - (n : ℤ) + 2 * (k : ℕ)) z' ∧
        Represents n kink 0 0 (1 - (n : ℤ) + 2 * (k : ℕ))
          (b • ((X outerVariable ^ (k : ℕ) : MvPolynomial (minimalMarking kink).MarkVar ℚ) •
            Finsupp.single peakIndex 1)) z' := by
  classical
  have hm' : ∀ l, 0 < L.marking'.loopMarks l := fun l => l.elim0
  obtain ⟨v, hv, hva⟩ := exists_cycle_one hn hm
  obtain ⟨ht, hd, -⟩ := DiscMatching.isCycle_map hg.isChainMap hv
  rw [show (1 : ZMod 2) + 1 = 0 by decide, add_zero] at ht
  obtain ⟨b, hb⟩ := exists_eq_smul_peakIndex hn (ht.forget hm')
    (by rw [← LinkMarking.forget_factorDifferential hm', hd, map_zero])
  have hall : ∀ (k : Fin n) (z : linkHomology n circle.1 circle.2 0 (1 - (n : ℤ) + 2 * (k : ℕ))),
      Represents n circle 1 0 _ (Finsupp.single (powerIndex k) 1) z →
      ∃ z', φ (DirectSum.lof ℚ (ℤ × ℤ)
            (fun a => ModuleCat.of ℚ (linkHomology n circle.1 circle.2 a.1 a.2))
            (0, 1 - (n : ℤ) + 2 * (k : ℕ)) z) =
          DirectSum.lof ℚ (ℤ × ℤ) (fun a => ModuleCat.of ℚ (linkHomology n kink.1 kink.2 a.1 a.2))
            (0, 1 - (n : ℤ) + 2 * (k : ℕ)) z' ∧
        Represents n kink 0 0 (1 - (n : ℤ) + 2 * (k : ℕ))
          (b • ((X outerVariable ^ (k : ℕ) : MvPolynomial (minimalMarking kink).MarkVar ℚ) •
            Finsupp.single peakIndex 1)) z' := by
    intro k z hz
    set u : L.marking.Chain n := (X x ^ (k : ℕ) : MvPolynomial L.marking.MarkVar ℚ) • v with hu
    have hfu : L.marking.forget n u = Finsupp.single (powerIndex k) 1 := by
      refine Finsupp.ext fun μ => ?_
      rw [hu, LinkMarking.forget_apply_crossingless L.marking hm, Finsupp.smul_apply, smul_eq_mul,
        hva, mul_one, map_pow, rename_X, loopExponent_circle,
        show L.marking.markLoop x = 0 from Subsingleton.elim (α := Fin 1) _ _, coeff_X_pow,
        Finsupp.single_apply]
      have hiff : Finsupp.single (0 : Fin 1) (k : ℕ) = Finsupp.single 0 (power μ : ℕ) ↔
          powerIndex k = μ := by
        rw [(Finsupp.single_injective _).eq_iff, Fin.val_inj]
        exact ⟨fun e => e ▸ powerEquiv.symm_apply_apply μ, fun e => e ▸ rfl⟩
      by_cases e : powerIndex k = μ
      · rw [if_pos (hiff.2 e), if_pos e, C_1]
      · rw [if_neg (mt hiff.1 e), if_neg e, C_0]
    obtain ⟨z', e, r⟩ := hφ.exists_apply (v := u) (z := z) ⟨hv.1.pow_smul L.marking x k,
      by rw [hu, map_smul, hv.2.1, smul_zero],
      by rw [LinkMarking.edgeDifferential_of_isEmpty (X := circle)]; exact zero_mem _, hfu ▸ hz⟩
    refine ⟨z', e, ?_⟩
    have hpow : ∀ (t : ℕ) (w : L.marking.Chain n),
        g ((X x ^ t : MvPolynomial L.marking.MarkVar ℚ) • w) =
          (X x' ^ t : MvPolynomial L.marking'.MarkVar ℚ) • g w := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        intro w
        rw [pow_succ, mul_smul, ih, hg.1.1 x x' hx, smul_smul, ← pow_succ]
    obtain ⟨y, hy, hcol⟩ : ∃ y, (y = loopVariable ∨ y = outerVariable) ∧
        L.marking'.collapse (X x') = C (X y) := by
      rcases x' with p | ⟨⟨⟨c, j⟩ | p, hd⟩, t⟩ | ⟨l, t⟩
      · exact isEmptyElim p
      · obtain rfl : c = crossing := Subsingleton.elim (α := Fin 1) _ _
        rcases (by decide +kernel : ∀ j : ZMod 4, (linkOrientation kink.1 kink.2).out
          (Sum.inl (crossing, j)) = true → j = 0 ∨ j = 3) j hd with rfl | rfl
        · exact ⟨_, .inl rfl, by simp [LinkMarking.collapse, loopVariable]⟩
        · exact ⟨_, .inr rfl, by simp [LinkMarking.collapse, outerVariable]⟩
      · exact (IsEmpty.false p).elim
      · exact l.elim0
    have hsm : ∀ w, L.marking'.forget n ((X x' ^ (k : ℕ) : MvPolynomial L.marking'.MarkVar ℚ) • w) =
        (X y ^ (k : ℕ) : MvPolynomial (minimalMarking kink).MarkVar ℚ) •
          L.marking'.forget n w := fun w => Finsupp.ext fun μ => by
      rw [LinkMarking.forget_apply hm', Finsupp.smul_apply, smul_eq_mul, map_mul, map_pow, hcol,
        ← map_pow, coeff_C_mul, Finsupp.smul_apply, smul_eq_mul, LinkMarking.forget_apply hm']
    rw [hu, hpow, hsm, hb, smul_comm _ b, show (1 : ZMod 2) + 1 = 0 by decide] at r
    rcases hy with rfl | rfl
    · exact represents_outerVariable_pow r
    · exact r
  refine ⟨b, ?_, hall⟩
  rintro rfl
  -- the class of `1` would go to zero
  obtain ⟨z, hz⟩ := exists_represents
    (LinkMarking.isCycle_single (hasTridegree_powerIndex (⟨0, hn⟩ : Fin n)))
  obtain ⟨z', e, r⟩ := hall _ z hz
  rw [zero_smul] at r
  have h0 := r.smul 0
  rw [smul_zero, zero_smul] at h0
  rw [r.eq h0, map_zero, map_eq_zero_iff φ hinj] at e
  obtain rfl : z = 0 := DirectSum.of_injective
    (β := fun a : ℤ × ℤ => ModuleCat.of ℚ (linkHomology n circle.1 circle.2 a.1 a.2))
    (0, 1 - (n : ℤ) + 2 * ((⟨0, hn⟩ : Fin n) : ℕ)) (e.trans (map_zero _).symm)
  exact one_ne_zero (Finsupp.single_eq_zero.1
    (LinkMarking.eq_zero_of_represents_zero_crossingless hz))

/-- Two maps that send the class of each power to that of the same power of the outer mark, up to
one number each, differ by a factor. -/
theorem eq_smul_of_forall_represents {b b' : ℚ} (hb : b ≠ 0)
    {φ φ' : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n circle.1 circle.2 a.1 a.2)) →ₗ[ℚ]
      ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n kink.1 kink.2 a.1 a.2)}
    (h : ∀ (k : Fin n) (z : linkHomology n circle.1 circle.2 0 (1 - (n : ℤ) + 2 * (k : ℕ))),
      Represents n circle 1 0 _ (Finsupp.single (powerIndex k) 1) z →
      ∃ z', φ (DirectSum.lof ℚ (ℤ × ℤ)
            (fun a => ModuleCat.of ℚ (linkHomology n circle.1 circle.2 a.1 a.2))
            (0, 1 - (n : ℤ) + 2 * (k : ℕ)) z) =
          DirectSum.lof ℚ (ℤ × ℤ) (fun a => ModuleCat.of ℚ (linkHomology n kink.1 kink.2 a.1 a.2))
            (0, 1 - (n : ℤ) + 2 * (k : ℕ)) z' ∧
        Represents n kink 0 0 (1 - (n : ℤ) + 2 * (k : ℕ))
          (b • ((X outerVariable ^ (k : ℕ) : MvPolynomial (minimalMarking kink).MarkVar ℚ) •
            Finsupp.single peakIndex 1)) z')
    (h' : ∀ (k : Fin n) (z : linkHomology n circle.1 circle.2 0 (1 - (n : ℤ) + 2 * (k : ℕ))),
      Represents n circle 1 0 _ (Finsupp.single (powerIndex k) 1) z →
      ∃ z', φ' (DirectSum.lof ℚ (ℤ × ℤ)
            (fun a => ModuleCat.of ℚ (linkHomology n circle.1 circle.2 a.1 a.2))
            (0, 1 - (n : ℤ) + 2 * (k : ℕ)) z) =
          DirectSum.lof ℚ (ℤ × ℤ) (fun a => ModuleCat.of ℚ (linkHomology n kink.1 kink.2 a.1 a.2))
            (0, 1 - (n : ℤ) + 2 * (k : ℕ)) z' ∧
        Represents n kink 0 0 (1 - (n : ℤ) + 2 * (k : ℕ))
          (b' • ((X outerVariable ^ (k : ℕ) : MvPolynomial (minimalMarking kink).MarkVar ℚ) •
            Finsupp.single peakIndex 1)) z') :
    φ' = (b' / b) • φ := by
  classical
  refine DirectSum.linearMap_ext ℚ fun ⟨i, j⟩ => LinearMap.ext fun z => ?_
  have : IsEmpty (minimalMarking circle).MarkVar := LinkMarking.isEmpty_markVar_minimal
  suffices key : ∀ ε y, φ' (DirectSum.lof ℚ (ℤ × ℤ) _ (i, j) (parityInclusion n circle i j ε y)) =
      (b' / b) • φ (DirectSum.lof ℚ (ℤ × ℤ) _ (i, j) (parityInclusion n circle i j ε y)) by
    rw [show z = parityInclusion n circle i j 0 z.1 + parityInclusion n circle i j 1 z.2 from
      Prod.ext (add_zero _).symm (zero_add _).symm]
    simp only [LinearMap.comp_apply, map_add, LinearMap.smul_apply, key]
  intro ε y
  obtain ⟨v, hv, hy⟩ := exists_isCycle_represents y
  by_cases h0 : v = 0
  · subst h0
    have h1 := hy.smul 0
    rw [zero_smul, zero_smul] at h1
    rw [hy.eq h1, map_zero, map_zero, map_zero, smul_zero]
  obtain ⟨μ, hμ⟩ := Finsupp.ne_iff.1 h0
  rw [Finsupp.zero_apply] at hμ
  obtain ⟨k, rfl⟩ := powerEquiv.symm.surjective μ
  change v (powerIndex k) ≠ 0 at hμ
  have hs := hv.1.single_of_ne_zero hμ
  obtain ⟨s₁, s₂, s₃⟩ := hs _ 0 (mem_support_iff.2 (by simp) :
    (0 : (minimalMarking circle).MarkVar →₀ ℕ) ∈ ((Finsupp.single (powerIndex k) (1 : MvPolynomial
      (minimalMarking circle).MarkVar ℚ)) (powerIndex k)).support)
  obtain ⟨t₁, t₂, t₃⟩ := hasTridegree_powerIndex k _ 0 (mem_support_iff.2 (by simp) :
    (0 : (minimalMarking circle).MarkVar →₀ ℕ) ∈ ((Finsupp.single (powerIndex k) (1 : MvPolynomial
      (minimalMarking circle).MarkVar ℚ)) (powerIndex k)).support)
  obtain rfl : ε = 1 := s₁.symm.trans t₁
  obtain rfl : i = 0 := s₂.symm.trans t₂
  obtain rfl : j = 1 - (n : ℤ) + 2 * (k : ℕ) := s₃.symm.trans t₃
  have hsingle : v = constantCoeff (v (powerIndex k)) • Finsupp.single (powerIndex k) 1 := by
    refine Finsupp.ext fun μ => ?_
    obtain ⟨k', rfl⟩ := powerEquiv.symm.surjective μ
    change v (powerIndex k') =
      (constantCoeff (v (powerIndex k)) • Finsupp.single (powerIndex k) 1) (powerIndex k')
    rw [Finsupp.smul_apply, Finsupp.single_apply]
    by_cases e : powerIndex k = powerIndex k'
    · rw [if_pos e, ← e, smul_eq_C_mul, mul_one, constantCoeff_eq]
      exact eq_C_of_isEmpty _
    · rw [if_neg e, smul_zero]
      by_contra hk'
      obtain ⟨u₁, u₂, u₃⟩ := hv.1.single_of_ne_zero hk' _ 0 (mem_support_iff.2 (by simp) :
        (0 : (minimalMarking circle).MarkVar →₀ ℕ) ∈ ((Finsupp.single (powerIndex k')
          (1 : MvPolynomial (minimalMarking circle).MarkVar ℚ)) (powerIndex k')).support)
      obtain ⟨w₁, w₂, w₃⟩ := hasTridegree_powerIndex k' _ 0 (mem_support_iff.2 (by simp) :
        (0 : (minimalMarking circle).MarkVar →₀ ℕ) ∈ ((Finsupp.single (powerIndex k')
          (1 : MvPolynomial (minimalMarking circle).MarkVar ℚ)) (powerIndex k')).support)
      exact e (congrArg powerIndex (Fin.ext (by linarith [u₃.symm.trans w₃] : (k : ℕ) = k')))
  obtain ⟨z₀, hz₀⟩ := exists_represents (LinkMarking.isCycle_single (hasTridegree_powerIndex k))
  rw [hy.eq (hsingle ▸ hz₀.smul _), map_smul, map_smul, map_smul]
  obtain ⟨w, e₁, r₁⟩ := h k z₀ hz₀
  obtain ⟨w', e₂, r₂⟩ := h' k z₀ hz₀
  have r₃ := r₁.smul (b' / b)
  rw [smul_smul, div_mul_cancel₀ _ hb] at r₃
  rw [e₁, e₂, r₂.eq r₃, map_smul, smul_comm]

/-- For a Reidemeister step from the circle to the kink an isomorphism inside the disc of the move
induces a morphism of degree zero, and every map assigned on a matching that the step makes,
whatever its marks and whichever lobe of the kink is its disc, induces that one. -/
theorem exists_induces_assigned_isMadeBy (hn : 0 < n) {s : Knot.MovieStep circle kink}
    (hs : s.kind = .reidemeister) :
    ∃ f : {f : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n circle.1 circle.2 a.1 a.2)) →ₗ[ℚ]
        ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n kink.1 kink.2 a.1 a.2) //
          ∃ d, GradedModule.IsHomogeneous f d},
      GradedModule.IsHomogeneous f.1 ((0 : ℤ), (0 : ℤ)) ∧
      (∃ g, matching.IsLocalEquivalence n 1 g ∧ matching.Induces n 1 0 0 g f.1) ∧
      ∀ L : DiscMatching circle kink, L.IsMadeBy s →
        ∀ g f', L.IsAssignedMap n .reidemeister g → L.Induces n 1 0 0 g f'.1 →
          (Quot.mk _ f : homologyObject n circle ⟶ homologyObject n kink) = Quot.mk _ f' := by
  have hp : stepParity circle kink .reidemeister = 1 := by decide
  obtain ⟨f, hh, g₀, hg₀, hi₀⟩ := exists_induces_assigned (n := n)
  refine ⟨f, hh, ⟨g₀, hg₀, hi₀⟩, fun L hL g f' hg hi => ?_⟩
  rw [DiscMatching.IsAssignedMap, hp] at hg
  obtain ⟨hm, -, -, -, -, -, -, hshape⟩ := hL
  rw [hs] at hshape
  have hno : Nat.card {c : circle.1.Crossing // L.positions (.inl c) = none} = 0 :=
    Nat.card_of_isEmpty
  have hmark : Nat.card {y // L.marks y = none} = 0 := by
    rcases hshape with h | ⟨k, hk, h | h⟩
    · exact absurd (hno.symm.trans h.1.1.1) (by decide)
    · exact h.1.2.2
    · have : k = 0 := h.1.1.1.symm.trans hno
      rcases hk with rfl | rfl <;> exact absurd this (by decide)
  obtain ⟨x', hx⟩ : ∃ x', L.marks (L.marking.loopMark _ (0 : Fin 1) ⟨0, hm _⟩) = some x' := by
    refine Option.ne_none_iff_exists'.1 fun hy => ?_
    rcases Nat.card_eq_zero.1 hmark with h | h
    · exact h.false ⟨_, hy⟩
    · exact absurd h (not_infinite_iff_finite.2 inferInstance).elim
  have hL₀ : ∀ l, 0 < matching.marking.loopMarks l := fun _ => two_pos
  have hk : ∀ l, 0 < matching.marking'.loopMarks l := fun l => l.elim0
  obtain ⟨b, hb, hfb⟩ := exists_forall_represents hn (L := matching) hL₀
    (x := circleMark 0) (x' := outerMark 0)
    (congrArg (fun r => some (outerMark r)) (circleMarkNumber_eq 0)) hg₀.1 hi₀
    (hg₀.isHomotopyEquivalence.bijective hL₀ hk hi₀).1
  obtain ⟨b', hb', hfb'⟩ := exists_forall_represents hn hm hx hg.1.2.2.2.1 hi
    (hg.2.bijective hm (fun l => l.elim0) hi).1
  exact Quot.sound ⟨Units.mk0 (b' / b) (div_ne_zero hb' hb),
    eq_smul_of_forall_represents hb hfb hfb'⟩

/-- A first Reidemeister move from the circle to the kink has at most one map, whichever lobe of the
kink is taken for its disc. -/
theorem eq_of_isStepMap (hn : 0 < n) {s : Knot.MovieStep circle kink}
    (hs : s.kind = .reidemeister) {φ φ' : homologyObject n circle ⟶ homologyObject n kink}
    (h : IsStepMap n s φ) (h' : IsStepMap n s φ') : φ = φ' := by
  obtain ⟨f, -, -, hu⟩ := exists_induces_assigned_isMadeBy hn hs
  have key : ∀ {ψ}, IsStepMap n s ψ → ψ = Quot.mk _ f := by
    rintro _ ⟨-, L, hL, ⟨g, f', hg, rfl, -, hi⟩, -⟩
    rw [hs] at hg hi
    rw [show (1 - (n : ℤ)) * stepEulerCharacteristic .reidemeister = 0 from mul_zero _,
      show stepParity circle kink .reidemeister = 1 by decide] at hi
    exact (hu L hL g f' hg hi).symm
  exact (key h).trans (key h').symm

end KinkMove

end KhovanovRozansky

end
