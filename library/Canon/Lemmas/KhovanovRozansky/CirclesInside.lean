import Canon.Lemmas.KhovanovRozansky.EndPower
import Canon.Lemmas.KhovanovRozansky.EquivalenceUnique

/-!
# Endomorphisms over the outside of a disc that contains strands and circles

All that one side of a disc contains are at most two strands, with distinct end marks on the
boundary, and circles with one mark each.  A morphism of complexes inside the disc from this side
to itself then multiplies by one number all basis elements that have the odd generator on every
circle inside.  Here `n` is at least `2`.

## Main results

* `KhovanovRozansky.CirclesInside.exists_apply_single_eq`: the number.
* `KhovanovRozansky.CirclesInside.of_matching`: a disc with such an inside.
-/

noncomputable section

open MatrixFactorization MvPolynomial

namespace KhovanovRozansky

variable {X : Σ P : Diagram.PD, P.Orientation} {n : ℕ}

/-- The arc is inside the disc and its end marks are distinct. -/
def IsStrand (m : LinkMarking X) (Q : m.Position ≃. m.Position) (a : Fin m.linkArcs.length) :
    Prop :=
  Q (.inr (.inl a)) = none ∧ (m.linkArcs.get a).1 ≠ (m.linkArcs.get a).2

/-- All that the disc contains of the diagram are strands, with distinct end marks on its boundary,
and circles with one mark: the matching of the diagram with itself keeps the other factors, and
exactly the marks that are not on these circles. -/
structure CirclesInside (m : LinkMarking X) (Q : m.Position ≃. m.Position)
    (N : m.MarkVar ≃. m.MarkVar) : Prop where
  self_or_none : ∀ r, r ∈ Q r ∨ Q r = none
  exists_arc : ∀ r, Q r = none → ∃ a, r = .inr (.inl a)
  marks_self : ∀ r, r ∈ Q r → ∀ x ∈ m.ends r, x ∈ N x
  strand_marks_self : ∀ a, IsStrand m Q a → ∀ x ∈ m.ends (.inr (.inl a)), x ∈ N x
  circle_marks : ∀ a, Q (.inr (.inl a)) = none → ∀ x, m.linkArcs.get a = (x, x) → x ∉ N x
  ends_eq : ∀ a a', IsStrand m Q a → IsStrand m Q a' → ∀ (i i' : ℕ) x,
    (m.ends (.inr (.inl a)))[i]? = some x → (m.ends (.inr (.inl a')))[i']? = some x →
      a = a' ∧ i = i'

namespace CirclesInside

open ArcsInside

variable {m : LinkMarking X} {Q : m.Position ≃. m.Position} {N : m.MarkVar ≃. m.MarkVar}

/-- The basis element has the odd generator on every circle inside. -/
def IsOdd (Q : m.Position ≃. m.Position) (γ : m.Index n) : Prop :=
  ∀ a, Q (.inr (.inl a)) = none → ¬ IsStrand m Q a → γ (.inr (.inl a)) = (1 : Fin 2)

/-- Exchanging a strand keeps the odd generators on the circles. -/
theorem IsOdd.flipArc {γ : m.Index n} (hγ : IsOdd Q γ) {a : Fin m.linkArcs.length}
    (ha : IsStrand m Q a) : IsOdd Q (flipArc γ a) := fun b hb hb' => by
  rw [flipArc_of_ne _ _ fun e => ?_]
  · exact hγ b hb hb'
  · obtain rfl : b = a := by simpa using e
    exact hb' ha

/-- The matrix of an arc from a mark to itself takes the odd generator to zero. -/
theorem dEntry_circle {a : Fin m.linkArcs.length}
    (ha : (m.linkArcs.get a).1 = (m.linkArcs.get a).2) (i : Fin 2) :
    m.dEntry n (.inr (.inl a)) i (1 : Fin 2) = 0 := by
  fin_cases i
  · show (MvPolynomial.X (m.linkArcs.get a).2 - MvPolynomial.X (m.linkArcs.get a).1 :
      MvPolynomial m.MarkVar ℚ) = 0
    rw [ha, sub_self]
  · rfl

section

variable {T : m.Chain n →ₗ[ℚ] m.Chain n} (hA : CirclesInside m Q N)
  (hTl : DiscMatching.IsOutsideLinear (X := X) (Y := X) ⟨m, m, Q, N⟩ n 0 0 T)
  (hh : DiscMatching.IsHomogeneous (X := X) (Y := X) ⟨m, m, Q, N⟩ n 0 0 0 T)
  (hd : ∀ v, m.factorDifferential n (T v) = T (m.factorDifferential n v))

/-- What a map does to a basis element besides multiplying it by a number. -/
abbrev defect (T : m.Chain n →ₗ[ℚ] m.Chain n) (c : ℚ) (γ : m.Index n) : m.Chain n :=
  T (Finsupp.single γ 1) - c • Finsupp.single γ 1

include hTl in
/-- Outside the disc the defect changes nothing. -/
theorem defect_apply_eq_zero (c : ℚ) {γ δ : m.Index n} {r : m.Position} (hr : r ∈ Q r)
    (hne : δ r ≠ γ r) : defect T c γ δ = 0 := by
  rw [defect, Finsupp.sub_apply, apply_eq_zero hTl hr hne, Finsupp.smul_apply,
    Finsupp.single_eq_of_ne fun e => hne (by rw [e]), smul_zero, sub_zero]

include hA hTl hd in
/-- If the map multiplies a basis element by a number, its defects after exchanges on the strands
satisfy a linear relation; a functional that sees one strand alone gives the defect there. -/
theorem defect_relation {c : ℚ} {γ δ : m.Index n} (hγ : IsOdd Q γ) (hc : defect T c γ = 0)
    (hag : ∀ r, r ∈ Q r → δ r = γ r) {a : Fin m.linkArcs.length} {A : Type} [AddCommGroup A]
    (Λ : MvPolynomial m.MarkVar ℚ →+ A)
    (hΛ : ∀ b, IsStrand m Q b → b ≠ a →
      Λ (m.dEntry n (.inr (.inl b)) (1 - (γ (.inr (.inl b)) : Fin 2) : Fin 2)
        (γ (.inr (.inl b))) * defect T c (flipArc γ b) δ) = 0) :
    Λ (m.dEntry n (.inr (.inl a)) (1 - (γ (.inr (.inl a)) : Fin 2) : Fin 2)
      (γ (.inr (.inl a))) * defect T c (flipArc γ a) δ) = 0 := by
  classical
  have key : ∑ r, factorSign γ r • ∑ x ∈ LinkMarking.genFinset n (m.kind r),
      m.dEntry n r x (γ r) * defect T c (Function.update γ r x) δ = 0 := by
    have h := hd (Finsupp.single γ 1)
    rw [sub_eq_zero.1 hc, LinearMap.map_smul_of_tower] at h
    have h' := DFunLike.congr_fun (sub_eq_zero.2 h.symm) δ
    rw [m.factorDifferential_single n γ, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
      Finsupp.finsetSum_apply, Finsupp.zero_apply] at h'
    refine (Finset.sum_congr rfl fun r _ => ?_).trans h'
    suffices e : ∑ x ∈ LinkMarking.genFinset n (m.kind r), m.dEntry n r x (γ r) *
        defect T c (Function.update γ r x) δ =
      (T (∑ x ∈ LinkMarking.genFinset n (m.kind r), Finsupp.single (Function.update γ r x)
          (m.dEntry n r x (γ r))) - c • ∑ x ∈ LinkMarking.genFinset n (m.kind r),
            Finsupp.single (Function.update γ r x) (m.dEntry n r x (γ r))) δ by
      rw [e]
      rcases DiscMatching.paritySign_eq_one_or (∑ s, if m.positionEquiv s < m.positionEquiv r then
        LinkMarking.genParity n (m.kind s) (γ s) else 0) with h | h
      · rw [factorSign, h, one_smul, one_smul]
      · rw [factorSign, h, neg_smul, neg_smul, one_smul, one_smul, map_neg, smul_neg, ← neg_sub',
          Finsupp.neg_apply]
    rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hmul : T (m.dEntry n r x (γ r) • Finsupp.single (Function.update γ r x) 1) =
        m.dEntry n r x (γ r) • T (Finsupp.single (Function.update γ r x) 1) := by
      rcases hA.self_or_none r with hr | hr
      · exact m.map_dEntry_smul n (fun y hy v => hTl.1 y y (hA.marks_self r hr y hy) v) _ _ _
      · obtain ⟨b, rfl⟩ := hA.exists_arc r hr
        by_cases hb : IsStrand m Q b
        · exact m.map_dEntry_smul n
            (fun y hy v => hTl.1 y y (hA.strand_marks_self b hb y hy) v) _ _ _
        · have hb' : (m.linkArcs.get b).1 = (m.linkArcs.get b).2 :=
            by_contra fun h => hb ⟨hr, h⟩
          rw [hγ b hr hb]
          erw [dEntry_circle hb']
          rw [zero_smul, zero_smul, map_zero]
    rw [Finsupp.smul_single, smul_eq_mul, mul_one] at hmul
    rw [hmul, defect, ← smul_eq_mul, ← Finsupp.smul_apply, smul_sub, smul_comm _ c,
      Finsupp.smul_single, smul_eq_mul, mul_one]
  have e := congrArg Λ key
  rw [map_sum, map_zero, Fintype.sum_eq_single (Sum.inr (Sum.inl a) : m.Position)
    fun r hr => ?_] at e
  · rw [map_zsmul, sum_genFinset_arc a _ (γ (.inr (.inl a))) (by rw [dEntry_self, zero_mul])] at e
    rcases DiscMatching.paritySign_eq_one_or (∑ s, if m.positionEquiv s <
      m.positionEquiv (.inr (.inl a)) then LinkMarking.genParity n (m.kind s) (γ s) else 0)
      with h | h <;> simpa only [factorSign, h, neg_smul, one_smul, neg_eq_zero, flipArc] using e
  · rw [map_zsmul]
    refine (congrArg _ ?_).trans (smul_zero _)
    rcases hA.self_or_none r with h | h
    · refine (congrArg Λ (Finset.sum_eq_zero fun x _ => ?_)).trans (map_zero Λ)
      by_cases hx : x = γ r
      · rw [hx, dEntry_self, zero_mul]
      · rw [defect_apply_eq_zero hTl c h (by rw [Function.update_self, hag r h]; exact Ne.symm hx),
          mul_zero]
    · obtain ⟨b, rfl⟩ := hA.exists_arc r h
      rw [sum_genFinset_arc b _ (γ (.inr (.inl b))) (by rw [dEntry_self, zero_mul])]
      by_cases hb : IsStrand m Q b
      · exact hΛ b hb fun e => hr (by rw [e])
      · have hb' : (m.linkArcs.get b).1 = (m.linkArcs.get b).2 := by_contra fun h' => hb ⟨h, h'⟩
        rw [hγ b h hb]
        erw [dEntry_circle hb']
        rw [zero_mul, map_zero]

/-- Among the basis elements that agree outside, the one with the odd generator on everything
inside has the least degree, and the others differ from it by at least `n - 1`. -/
theorem genDeg_add_le (hA : CirclesInside m Q N) (hn : 1 < n) {γ δ : m.Index n}
    (hγ : ∀ a, Q (.inr (.inl a)) = none → γ (.inr (.inl a)) = (1 : Fin 2))
    (hag : ∀ r, r ∈ Q r → δ r = γ r) (hne : δ ≠ γ) :
    ∑ r, LinkMarking.genDeg n (m.kind r) (γ r) + ((n : ℤ) - 1) ≤
      ∑ r, LinkMarking.genDeg n (m.kind r) (δ r) := by
  have key : ∀ r, δ r ≠ γ r → LinkMarking.genDeg n (m.kind r) (δ r) -
      LinkMarking.genDeg n (m.kind r) (γ r) = (n : ℤ) - 1 := fun r hr => by
    have h := (hA.self_or_none r).resolve_left fun h => hr (hag r h)
    obtain ⟨a, rfl⟩ := hA.exists_arc r h
    rw [hγ a h] at hr ⊢
    rw [(show ∀ x : Fin 2, x ≠ 1 → x = 0 by decide) _ hr]
    erw [(genDeg_arc a).1, (genDeg_arc a).2]
    ring
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hne
  rw [← le_sub_iff_add_le', ← Finset.sum_sub_distrib, ← key r hr]
  refine Finset.single_le_sum (f := fun r => LinkMarking.genDeg n (m.kind r) (δ r) -
    LinkMarking.genDeg n (m.kind r) (γ r)) (fun s _ => ?_) (Finset.mem_univ r)
  by_cases hs : δ s = γ s
  · simp only [hs, sub_self, le_refl]
  · simp only [key s hs]
    omega

include hTl hh in
/-- A basis element with the odd generator on everything inside is multiplied by a number. -/
theorem apply_single_of_odd (hA : CirclesInside m Q N) (hn : 1 < n) {γ : m.Index n}
    (hγ : ∀ a, Q (.inr (.inl a)) = none → γ (.inr (.inl a)) = (1 : Fin 2)) :
    T (Finsupp.single γ 1) = constantCoeff (T (Finsupp.single γ 1) γ) • Finsupp.single γ 1 := by
  ext1 δ
  rw [Finsupp.smul_apply]
  by_cases hδ : δ = γ
  · subst hδ
    rw [Finsupp.single_eq_same, smul_eq_C_mul, mul_one]
    exact eq_C_of_genDeg_le hh le_rfl
  rw [Finsupp.single_eq_of_ne hδ, smul_zero]
  by_cases hag : ∀ r, r ∈ Q r → δ r = γ r
  · by_contra h0
    obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.2 h0
    have h1 := (degrees_of_mem_support hh hd).2.2
    have h2 := genDeg_add_le hA hn hγ hag hδ
    omega
  · push Not at hag
    obtain ⟨r, hr, hne⟩ := hag
    exact apply_eq_zero hTl hr hne

include hTl in
/-- Exchanges outside the disc do not change a diagonal entry. -/
theorem apply_self_eq (hA : CirclesInside m Q N) {γ γ₀ : m.Index n}
    (h : ∀ r, Q r = none → γ r = γ₀ r) :
    T (Finsupp.single γ 1) γ = T (Finsupp.single γ₀ 1) γ₀ := by
  classical
  suffices H : ∀ (S : Finset m.Position) (γ : m.Index n), (∀ r ∉ S, γ r = γ₀ r) →
      (∀ r, Q r = none → γ r = γ₀ r) → T (Finsupp.single γ 1) γ = T (Finsupp.single γ₀ 1) γ₀ from
    H Finset.univ γ (fun r hr => absurd (Finset.mem_univ r) hr) h
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro γ h _
    obtain rfl : γ = γ₀ := funext fun r => h r (Finset.notMem_empty r)
    rfl
  | insert r S hrS ih =>
    intro γ h h'
    by_cases hr : r ∈ Q r
    · rw [← apply_self_update hTl γ hr (γ₀ r)]
      refine ih _ (fun s hs => ?_) fun s hs => ?_
      all_goals by_cases e : s = r
      · subst e; rw [Function.update_self]
      · rw [Function.update_of_ne e, h s (by simp [hs, e])]
      · subst e; rw [Function.update_self]
      · rw [Function.update_of_ne e, h' s hs]
    · refine ih γ (fun s hs => ?_) h'
      by_cases e : s = r
      · subst e; exact h' s ((hA.self_or_none s).resolve_left hr)
      · exact h s (by simp [hs, e])

end

/-- The matching that keeps all marks and all factors but the strands. -/
theorem arcsInside (hA : CirclesInside m Q N) :
    ArcsInside m (open Classical in PEquiv.ofSet {r | ∀ a, r = .inr (.inl a) → ¬ IsStrand m Q a})
      (PEquiv.refl _) := by
  classical
  have key : ∀ r, (PEquiv.ofSet {r : m.Position | ∀ a, r = .inr (.inl a) → ¬ IsStrand m Q a}) r =
      none → ∃ a, r = .inr (.inl a) ∧ IsStrand m Q a := fun r hr => by
    by_contra! h
    have := PEquiv.mem_ofSet_self_iff.2 (show r ∈ {r : m.Position | ∀ a, r = .inr (.inl a) →
      ¬ IsStrand m Q a} from h)
    rw [hr] at this
    cases this
  refine ⟨fun x => rfl, fun r => ?_, fun r hr => ?_, fun r r' hr hr' i i' x hx hx' => ?_⟩
  · by_cases h : r ∈ {r : m.Position | ∀ a, r = .inr (.inl a) → ¬ IsStrand m Q a}
    · exact .inl (PEquiv.mem_ofSet_self_iff.2 h)
    · exact .inr (if_neg h)
  · obtain ⟨a, rfl, -⟩ := key r hr
    exact ⟨a, rfl⟩
  · obtain ⟨a, rfl, ha⟩ := key r hr
    obtain ⟨a', rfl, ha'⟩ := key r' hr'
    obtain ⟨rfl, rfl⟩ := hA.ends_eq a a' ha ha' i i' x hx hx'
    exact ⟨rfl, rfl⟩

/-- The detector of a strand on the matrices of the strands. -/
theorem arcTerm_strand (hA : CirclesInside m Q N) {a b : Fin m.linkArcs.length}
    (ha : IsStrand m Q a) (hb : IsStrand m Q b) :
    arcTerm m (-1) a (m.dEntry n (.inr (.inl b)) (0 : Fin 2) (1 : Fin 2)) =
      if b = a then 2 else 0 := by
  classical
  exact arcTerm_dEntry_up hA.arcsInside (if_neg fun h => h a rfl ha) (if_neg fun h => h b rfl hb)

section

variable {T : m.Chain n →ₗ[ℚ] m.Chain n} (hA : CirclesInside m Q N)
  (hTl : DiscMatching.IsOutsideLinear (X := X) (Y := X) ⟨m, m, Q, N⟩ n 0 0 T)
  (hh : DiscMatching.IsHomogeneous (X := X) (Y := X) ⟨m, m, Q, N⟩ n 0 0 0 T)
  (hd : ∀ v, m.factorDifferential n (T v) = T (m.factorDifferential n v))

include hA hTl hh hd

/-- After one exchange on a strand the defect is still zero. -/
theorem defect_flipArc (hn : 1 < n) {c : ℚ} {γ : m.Index n}
    (hγ : ∀ a, Q (.inr (.inl a)) = none → γ (.inr (.inl a)) = (1 : Fin 2))
    (hc : defect T c γ = 0) {a : Fin m.linkArcs.length} (ha : IsStrand m Q a) :
    defect T c (flipArc γ a) = 0 := by
  classical
  ext1 δ
  by_cases hag : ∀ r, r ∈ Q r → δ r = γ r
  swap
  · push Not at hag
    obtain ⟨r, hr, hne⟩ := hag
    refine defect_apply_eq_zero hTl c hr ?_
    rwa [flipArc_of_ne _ _ fun e => ?_]
    subst e
    rw [ha.1] at hr
    cases hr
  have hrel := defect_relation hA hTl hd (fun b hb _ => hγ b hb) hc hag (arcTerm m (-1) a)
    fun b hb hne => by
      rw [linearTerm_mul _ _ _ (constantCoeff_dEntry (by omega) _ _ _), hγ b hb.1]
      erw [hA.arcTerm_strand ha hb]
      rw [if_neg hne, zero_mul]
  rw [linearTerm_mul _ _ _ (constantCoeff_dEntry (by omega) _ _ _), hγ a ha.1] at hrel
  erw [hA.arcTerm_strand ha ha] at hrel
  rw [if_pos rfl] at hrel
  have h0 : constantCoeff (defect T c (flipArc γ a) δ) = 0 :=
    (mul_eq_zero.1 hrel).resolve_left two_ne_zero
  have hT : T (Finsupp.single (flipArc γ a) 1) δ =
      C (constantCoeff (T (Finsupp.single (flipArc γ a) 1) δ)) := by
    by_cases hδ : δ = γ
    · subst hδ
      rw [apply_eq_zero_of_parity hh, map_zero, map_zero]
      rw [sum_flipArc (fun r g => LinkMarking.genParity n (m.kind r) g), add_zero, ne_eq,
        left_eq_add]
      exact (show ∀ x : Fin 2, (((1 - x : Fin 2) : ℕ) : ZMod 2) - ((x : ℕ) : ZMod 2) ≠ 0 by
        decide) _
    · refine eq_C_of_genDeg_le hh ((Eq.le ?_).trans (genDeg_add_le hA hn hγ hag hδ))
      rw [sum_flipArc (fun r g => LinkMarking.genDeg n (m.kind r) g), hγ a ha.1]
      refine congrArg _ ?_
      erw [(genDeg_arc a).1, (genDeg_arc a).2]
      ring
  have hS : (c • Finsupp.single (flipArc γ a) (1 : MvPolynomial m.MarkVar ℚ)) δ =
      C (constantCoeff ((c • Finsupp.single (flipArc γ a)
        (1 : MvPolynomial m.MarkVar ℚ)) δ)) := by
    rw [Finsupp.smul_apply, Finsupp.single_apply]
    split_ifs <;> simp [smul_eq_C_mul]
  rw [defect, Finsupp.sub_apply, Finsupp.zero_apply, hT, hS, ← map_sub, ← map_sub]
  rw [defect, Finsupp.sub_apply] at h0
  rw [h0, map_zero]

/-- After exchanges on both strands the defect is still zero. -/
theorem defect_flipArc_flipArc (hn : 1 < n)
    (h2 : ∀ a b c, IsStrand m Q a → IsStrand m Q b → IsStrand m Q c → a = b ∨ a = c ∨ b = c)
    {c : ℚ} {γ : m.Index n}
    (hγ : ∀ a, Q (.inr (.inl a)) = none → γ (.inr (.inl a)) = (1 : Fin 2))
    (hc : defect T c γ = 0) {a b : Fin m.linkArcs.length} (ha : IsStrand m Q a)
    (hb : IsStrand m Q b) (hab : b ≠ a) : defect T c (flipArc (flipArc γ a) b) = 0 := by
  classical
  have hba : (.inr (.inl b) : m.Position) ≠ .inr (.inl a) := fun e => hab (by simpa using e)
  ext1 δ
  by_cases hag : ∀ r, r ∈ Q r → δ r = flipArc γ a r
  swap
  · push Not at hag
    obtain ⟨r, hr, hne⟩ := hag
    refine defect_apply_eq_zero hTl c hr ?_
    rwa [flipArc_of_ne _ _ fun e => ?_]
    subst e
    rw [hb.1] at hr
    cases hr
  have hrel := defect_relation hA hTl hd (IsOdd.flipArc (fun b hb _ => hγ b hb) ha)
    (defect_flipArc hA hTl hh hd hn hγ hc ha) hag (a := b) (AddMonoidHom.id _) fun b' hb' hne => by
      obtain rfl : a = b' := by
        rcases h2 a b b' ha hb hb' with e | e | e
        exacts [absurd e.symm hab, e, absurd e.symm hne]
      rw [flipArc_flipArc, hc, Finsupp.zero_apply, mul_zero, map_zero]
  rw [AddMonoidHom.id_apply, flipArc_of_ne _ _ hba, hγ b hb.1] at hrel
  refine (mul_eq_zero.1 hrel).resolve_left fun e => ?_
  have := congrArg (arcTerm m (-1) b) e
  erw [map_zero, hA.arcTerm_strand hb hb] at this
  simp at this

/-- A morphism over the outside of a disc that contains at most two strands, and circles with one
mark, multiplies by one number all basis elements with the odd generator on these circles. -/
theorem exists_apply_single_eq (hn : 1 < n)
    (h2 : ∀ a b c, IsStrand m Q a → IsStrand m Q b → IsStrand m Q c → a = b ∨ a = c ∨ b = c) :
    ∃ c : ℚ, ∀ γ : m.Index n, IsOdd Q γ → T (Finsupp.single γ 1) = c • Finsupp.single γ 1 := by
  classical
  obtain ⟨γ₀⟩ := nonempty_index (m := m) (n := n) (by omega)
  -- the basis element with the odd generator on everything inside
  let up (γ : m.Index n) : m.Index n := fun r => match r with
    | .inl c => γ (.inl c)
    | .inr (.inl a) => if Q (.inr (.inl a)) = none then (1 : Fin 2) else γ (.inr (.inl a))
    | .inr (.inr q) => γ (.inr (.inr q))
  have hup : ∀ γ a, Q (.inr (.inl a)) = none → up γ (.inr (.inl a)) = (1 : Fin 2) :=
    fun γ a ha => if_pos ha
  set c := constantCoeff (T (Finsupp.single (up γ₀) 1) (up γ₀)) with hcdef
  have h0 : ∀ γ : m.Index n, (∀ a, Q (.inr (.inl a)) = none → γ (.inr (.inl a)) = (1 : Fin 2)) →
      defect T c γ = 0 := fun γ hγ => by
    rw [defect, apply_single_of_odd hTl hh hA hn hγ, apply_self_eq hTl hA (γ₀ := up γ₀)
      fun r hr => ?_, ← hcdef, sub_self]
    obtain ⟨a, rfl⟩ := hA.exists_arc r hr
    rw [hγ a hr, hup _ a hr]
  have h1 : ∀ x : Fin 2, x ≠ 1 → 1 - x = 1 := by decide
  refine ⟨c, fun γ hγ => sub_eq_zero.1 (show defect T c γ = 0 from ?_)⟩
  have hodd : ∀ γ : m.Index n, IsOdd Q γ → (∀ a, IsStrand m Q a → γ (.inr (.inl a)) = (1 : Fin 2)) →
      ∀ a, Q (.inr (.inl a)) = none → γ (.inr (.inl a)) = (1 : Fin 2) := fun γ hγ h a ha => by
    by_cases hs : IsStrand m Q a
    exacts [h a hs, hγ a ha hs]
  by_cases ha : ∀ a, IsStrand m Q a → γ (.inr (.inl a)) = (1 : Fin 2)
  · exact h0 γ (hodd γ hγ ha)
  push Not at ha
  obtain ⟨a, ha, hγa⟩ := ha
  by_cases hb : ∀ b, IsStrand m Q b → flipArc γ a (.inr (.inl b)) = (1 : Fin 2)
  · have h := hodd _ (hγ.flipArc ha) hb
    rw [← flipArc_flipArc γ a]
    exact defect_flipArc hA hTl hh hd hn h (h0 _ h) ha
  push Not at hb
  obtain ⟨b, hb, hγb⟩ := hb
  have hab : b ≠ a := by
    rintro rfl
    exact hγb (by rw [flipArc_same, h1 _ hγa])
  have h := hodd _ ((hγ.flipArc ha).flipArc hb) fun d hd => by
    by_cases hdb : d = b
    · subst hdb
      rw [flipArc_same, h1 _ hγb]
    · obtain rfl : a = d := by
        rcases h2 a b d ha hb hd with e | e | e
        exacts [absurd e.symm hab, e, absurd e.symm hdb]
      rw [flipArc_of_ne _ _ fun e => hdb (by simpa using e), flipArc_same, h1 _ hγa]
  rw [← flipArc_flipArc γ a, ← flipArc_flipArc (flipArc γ a) b]
  exact defect_flipArc_flipArc hA hTl hh hd hn h2 h (h0 _ h) hb ha hab.symm

end

/-- A matching of two marked diagrams that matches all crossings of the first has only strands and
circles inside there if every arc inside with an unmatched end mark goes from that mark to
itself. -/
theorem of_matching {Y : Σ P : Diagram.PD, P.Orientation} {m' : LinkMarking Y}
    {P : m.Position ≃. m'.Position} {M : m.MarkVar ≃. m'.MarkVar} (hm : ∀ l, 0 < m.loopMarks l)
    (hP : ∀ r r', r' ∈ P r →
      List.Forall₂ (fun x x' => x' ∈ M x) (m.ends r) (m'.ends r'))
    (hends : DiscMatching.HasDistinctBoundary (X := X) (Y := Y) ⟨m, m', P, M⟩)
    (hcross : ∀ c, P (.inl c) ≠ none)
    (hcirc : ∀ a, P (.inr (.inl a)) = none → ∀ x ∈ m.ends (.inr (.inl a)), M x = none →
      m.linkArcs.get a = (x, x)) :
    CirclesInside m (P.trans P.symm) (M.trans M.symm) := by
  have hself : ∀ x, M x ≠ none → x ∈ (M.trans M.symm) x := fun x hx => by
    obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.1 hx
    exact (PEquiv.mem_trans _ _ _ _).2 ⟨x', hx', M.mem_iff_mem.2 hx'⟩
  have hstrand : ∀ a, IsStrand m (P.trans P.symm) a → ∀ x ∈ m.ends (.inr (.inl a)), M x ≠ none :=
    fun a ha x hx h => ha.2 (by
      rw [hcirc a (DiscMatching.trans_symm_eq_none_iff.1 ha.1) x hx h])
  refine ⟨fun r => ?_, fun r hr => ?_, fun r hr x hx => hself x ?_,
    fun a ha x hx => hself x (hstrand a ha x hx), fun a ha x hx hN => ?_,
    fun a a' ha ha' i i' x hx hx' => ?_⟩
  · by_cases h : P r = none
    · exact .inr (DiscMatching.trans_symm_eq_none_iff.2 h)
    · exact .inl (DiscMatching.mem_trans_symm h)
  · rcases r with c | a | q
    · exact absurd (DiscMatching.trans_symm_eq_none_iff.1 hr) (hcross c)
    · exact ⟨a, rfl⟩
    · have h0 : m.marklessLoops = [] := List.filter_eq_nil_iff.2 fun l _ => by
        simpa using (hm l).ne'
      exact (Fin.elim0 (α := ∃ a, Sum.inr (Sum.inr q) = Sum.inr (Sum.inl a))
        (Fin.cast (congrArg List.length h0) q))
  · obtain ⟨r', hr', -⟩ := (PEquiv.mem_trans _ _ _ _).1 hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have h := hP r r' hr'
    have := (List.forall₂_iff_get.1 h).2 i hi (h.length_eq ▸ hi)
    intro h0
    rw [List.get_eq_getElem, h0] at this
    cases this
  · obtain ⟨x', hx', -⟩ := (PEquiv.mem_trans _ _ _ _).1 hN
    have h := DiscMatching.trans_symm_eq_none_iff.1 ha
    exact absurd (hends x (fun e => by rw [e] at hx'; cases hx') _ _ h h 0 1
      (congrArg some (congrArg Prod.fst hx)) (congrArg some (congrArg Prod.snd hx))).2 (by decide)
  · have h := hends x (hstrand a ha x (List.mem_of_getElem? hx)) _ _
      (DiscMatching.trans_symm_eq_none_iff.1 ha.1) (DiscMatching.trans_symm_eq_none_iff.1 ha'.1)
      i i' hx hx'
    exact ⟨Sum.inl_injective (Sum.inr_injective h.1), h.2⟩

end CirclesInside

end KhovanovRozansky
