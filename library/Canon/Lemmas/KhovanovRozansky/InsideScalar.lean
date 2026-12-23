import Canon.Lemmas.KhovanovRozansky.CircleCoefficients
import Canon.Lemmas.KhovanovRozansky.SlOneLine

/-!
# Maps of link homology that a disc with strands and circles induces

A morphism from the complex of a marked link diagram to itself is linear over the outside of a disc
that contains at most two strands and circles with one mark.  If the map of link homology that it
induces commutes with multiplication by the marks of these circles, it is a multiple of the
identity.

## Main results

* `KhovanovRozansky.CirclesInside.exists_eq_smul_id`: the multiple.
-/

noncomputable section

open MatrixFactorization MvPolynomial
open scoped DirectSum

namespace KhovanovRozansky.CirclesInside

variable {X : Σ P : Diagram.PD, P.Orientation} {n : ℕ} {m : LinkMarking X}
  {Q : m.Position ≃. m.Position} {N : m.MarkVar ≃. m.MarkVar}

/-- A mark that is not kept lies on a circle inside. -/
theorem exists_circle (hA : CirclesInside m Q N) {x : m.MarkVar} (hx : x ∉ N x) {r : m.Position}
    (hr : x ∈ m.ends r) : ∃ a, r = .inr (.inl a) ∧ m.linkArcs.get a = (x, x) := by
  have h := (hA.self_or_none r).resolve_left fun h => hx (hA.marks_self r h x hr)
  obtain ⟨a, rfl⟩ := hA.exists_arc r h
  refine ⟨a, rfl, ?_⟩
  have he : (m.linkArcs.get a).1 = (m.linkArcs.get a).2 :=
    by_contra fun e => hx (hA.strand_marks_self a ⟨h, e⟩ x hr)
  have hr' : x ∈ [(m.linkArcs.get a).1, (m.linkArcs.get a).2] := hr
  rw [← he, List.mem_cons, List.mem_singleton, or_self] at hr'
  exact Prod.ext hr'.symm (he.symm.trans hr'.symm)

/-- A map that is linear over the outside is linear over the polynomials in the kept marks. -/
theorem map_smul_of_mem_supported {T : m.Chain n →ₗ[ℚ] m.Chain n}
    (hT : DiscMatching.IsOutsideLinear (X := X) (Y := X) ⟨m, m, Q, N⟩ n 0 0 T)
    {q : MvPolynomial m.MarkVar ℚ} (hq : q ∈ supported ℚ {x | x ∈ N x}) (v : m.Chain n) :
    T (q • v) = q • T v := by
  induction hq using Algebra.adjoin_induction generalizing v with
  | mem q hq =>
    obtain ⟨x, hx, rfl⟩ := hq
    exact hT.1 x x hx v
  | algebraMap r => rw [algebraMap_smul, algebraMap_smul, map_smul]
  | add q q' _ _ hq hq' => rw [add_smul, add_smul, map_add, hq, hq']
  | mul q q' _ _ hq hq' => rw [mul_smul, mul_smul, hq, hq']

/-- A map that multiplies the basis elements with the odd generator on the circles by a number
does so with their combinations over the kept marks. -/
theorem apply_eq_smul {T : m.Chain n →ₗ[ℚ] m.Chain n}
    (hT : DiscMatching.IsOutsideLinear (X := X) (Y := X) ⟨m, m, Q, N⟩ n 0 0 T) {c : ℚ}
    (hc : ∀ γ : m.Index n, IsOdd Q γ → T (Finsupp.single γ 1) = c • Finsupp.single γ 1)
    {v : m.Chain n} (hv : ∀ γ, v γ ≠ 0 → IsOdd Q γ) (hv' : ∀ γ, v γ ∈ supported ℚ {x | x ∈ N x}) :
    T v = c • v := by
  rw [← Finsupp.sum_single v, Finsupp.sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  rw [show Finsupp.single γ (v γ) = v γ • (Finsupp.single γ 1 : m.Chain n) by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul_of_mem_supported hT (hv' γ),
    hc γ (hv γ (Finsupp.mem_support_iff.1 hγ)), smul_comm]

/-- A multiple of a cycle by a monomial in the marks is a cycle. -/
theorem isCycle_monomial_smul {ε : ZMod 2} {i j : ℤ} {v : m.Chain n} (hv : m.IsCycle n ε i j v)
    (κ : m.MarkVar →₀ ℕ) :
    m.IsCycle n ε i (j + 2 * (κ.degree : ℕ)) ((monomial κ (1 : ℚ)) • v) := by
  classical
  obtain ⟨ht, hd, u, hu⟩ := hv
  refine ⟨fun γ a ha => ?_, by rw [map_smul, hd, smul_zero], monomial κ (1 : ℚ) • u,
    by rw [map_smul, map_smul, hu]⟩
  rw [Finsupp.smul_apply, smul_eq_mul] at ha
  obtain ⟨b, hb, b', hb', rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ ha)
  obtain rfl : b = κ := Finset.mem_singleton.1 (support_monomial_subset hb)
  obtain ⟨h₁, h₂, h₃⟩ := ht γ b' hb'
  refine ⟨h₁, h₂, ?_⟩
  rw [map_add, Nat.cast_add, mul_add, ← h₃]
  ring

/-- The map of link homology that a morphism over the outside of a disc with at most two strands
and with circles induces is a multiple of the identity if it commutes with multiplication by the
marks of the circles. -/
theorem exists_eq_smul_id (hA : CirclesInside m Q N) (hn : 0 < n) (hm : ∀ l, 0 < m.loopMarks l)
    (h2 : ∀ a b c, IsStrand m Q a → IsStrand m Q b → IsStrand m Q c → a = b ∨ a = c ∨ b = c)
    {T : m.Chain n →ₗ[ℚ] m.Chain n}
    (hT : DiscMatching.IsInsideMap (X := X) (Y := X) ⟨m, m, Q, N⟩ n 0 0 0 T)
    {φ : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
      ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)}
    (hφ : DiscMatching.Induces (X := X) (Y := X) ⟨m, m, Q, N⟩ n 0 0 0 T φ)
    {A : m.MarkVar → (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
      ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)}
    (hmul : ∀ x, x ∉ N x → ∀ ε i j v z, m.IsCycle n ε i j v →
      Represents n X ε i j (m.forget n v) z → ∃ z' : linkHomology n X.1 X.2 i (j + 2),
        A x (DirectSum.lof ℚ (ℤ × ℤ) (fun a => ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2))
            (i, j) z) =
          DirectSum.lof ℚ (ℤ × ℤ) (fun a => ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2))
            (i, j + 2) z' ∧
        Represents n X ε i (j + 2)
          (m.forget n ((MvPolynomial.X x : MvPolynomial m.MarkVar ℚ) • v)) z')
    (hcomm : ∀ x, x ∉ N x → φ ∘ₗ A x = A x ∘ₗ φ) : ∃ c : ℚ, φ = c • LinearMap.id := by
  classical
  obtain rfl | hn : 1 = n ∨ 1 < n := Nat.eq_or_lt_of_le hn
  · exact exists_eq_smul_id_one X.1 X.2 φ
  obtain ⟨hTl, hh, hd, -⟩ := DiscMatching.isInsideMap_zero_iff.1 hT
  obtain ⟨c, hc⟩ := hA.exists_apply_single_eq hTl hh
    (fun v => (hd v).trans (one_smul ℤ _)) hn h2
  let lof (i j : ℤ) := DirectSum.lof ℚ (ℤ × ℤ)
    (fun a => ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) (i, j)
  -- the cycles on whose classes `φ` is multiplication by `c`
  let P (ε : ZMod 2) (i j : ℤ) (w : m.Chain n) : Prop := m.IsCycle n ε i j w ∧
    ∀ z, Represents n X ε i j (m.forget n w) z → φ (lof i j z) = c • lof i j z
  have hind : ∀ ε i j v z, m.IsCycle n ε i j v → Represents n X ε i j (m.forget n v) z →
      ∃ z', φ (lof i j z) = lof i j z' ∧ Represents n X ε i j (m.forget n (T v)) z' :=
    fun ε i j v z hv hz => by
      have h := (DiscMatching.induces_zero_iff.1 hφ).2 ε i j v z ⟨hv.1, hv.2.1, hv.2.2, hz⟩
      rw [add_zero, add_zero] at h
      exact h
  have hX : ∀ x, x ∉ N x → ∀ ε i j w, P ε i j w →
      P ε i (j + 2) ((MvPolynomial.X x : MvPolynomial m.MarkVar ℚ) • w) :=
    fun x hx ε i j w ⟨hw, hP⟩ => by
      have hcyc := isCycle_monomial_smul hw (Finsupp.single x 1)
      rw [Finsupp.degree_single, Nat.cast_one, mul_one] at hcyc
      refine ⟨hcyc, fun z hz => ?_⟩
      obtain ⟨y, hy⟩ := exists_represents (hw.forget hm)
      obtain ⟨y', e, hy'⟩ := hmul x hx ε i j w y hw hy
      obtain rfl := hz.eq hy'
      have := LinearMap.congr_fun (hcomm x hx) (lof i j y)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hP y hy, map_smul, e] at this
      exact this
  have hmon : ∀ (d : ℕ) (κ : m.MarkVar →₀ ℕ), κ.degree = d → (∀ x ∈ κ.support, x ∉ N x) →
      ∀ ε i j w, P ε i j w → P ε i (j + 2 * (κ.degree : ℕ)) (monomial κ (1 : ℚ) • w) := by
    intro d
    induction d with
    | zero =>
      intro κ hκ _ ε i j w hw
      obtain rfl := (Finsupp.degree_eq_zero_iff κ).1 hκ
      rw [map_zero, Nat.cast_zero, mul_zero, add_zero, show (monomial 0 (1 : ℚ)) = 1 from rfl,
        one_smul]
      exact hw
    | succ d ih =>
      intro κ hκ hN ε i j w hw
      obtain ⟨x, hx⟩ : ∃ x, x ∈ κ.support := by
        by_contra! h
        rw [(Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem h)), map_zero] at hκ
        omega
      obtain ⟨κ', rfl⟩ : ∃ κ', κ = κ' + Finsupp.single x 1 :=
        ⟨κ - Finsupp.single x 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2
          (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hx)))).symm⟩
      rw [map_add, Finsupp.degree_single] at hκ
      have h := hX x (hN x hx) _ _ _ _ (ih κ' (by omega)
        (fun y hy => hN y (Finsupp.support_mono le_self_add hy)) ε i j w hw)
      rw [smul_smul, MvPolynomial.X, monomial_mul, one_mul, add_comm (Finsupp.single x 1)] at h
      rw [map_add, Finsupp.degree_single, Nat.cast_add, mul_add, ← add_assoc]
      exact h
  refine ⟨c, DirectSum.linearMap_ext ℚ fun ⟨i, j⟩ => LinearMap.ext_on
    (DiscMatching.span_isCycleOver_of_marked (L := (⟨m, m, Q, N⟩ : DiscMatching X X)) hm i j) ?_⟩
  rintro z ⟨ε, v, hv, hvd, hve, hz⟩
  have hcyc : m.IsCycle n ε i j v := ⟨hv, hvd, hve⟩
  show φ (lof i j z) = c • lof i j z
  have hfin : {x : m.MarkVar | x ∉ N x}.Finite := Set.toFinite _
  set U := hfin.toFinset with hUdef
  have hU : ∀ x ∈ U, ∀ r, x ∈ m.ends r → ∃ a, r = .inr (.inl a) ∧ m.linkArcs.get a = (x, x) :=
    fun x hx r hr => hA.exists_circle (hfin.mem_toFinset.1 hx) hr
  -- the class of `v` is a sum of such classes
  have key : ∃ z', Represents n X ε i j (m.forget n v) z' ∧ φ (lof i j z') = c • lof i j z' := by
    rw [LinkMarking.forget_eq_sum_circleCoeff hU hm v]
    refine Finset.sum_induction _ (fun u => ∃ z', Represents n X ε i j u z' ∧
      φ (lof i j z') = c • lof i j z') ?_ ?_ fun κ hκ => ?_
    · rintro u u' ⟨y, hy, e⟩ ⟨y', hy', e'⟩
      exact ⟨y + y', hy.add hy', by rw [map_add, map_add, e, e', smul_add]⟩
    · exact ⟨0, by simpa using hz.smul 0, by rw [map_zero, map_zero, smul_zero]⟩
    · obtain ⟨hκU, hκn⟩ := Finset.mem_finsupp_iff.1 hκ
      have hw := hcyc.circleCoeff hU fun x hx => Finset.mem_range.1 (hκn x hx)
      have hTw : T (LinkMarking.circleCoeff U κ v) = c • LinkMarking.circleCoeff U κ v := by
        refine apply_eq_smul hTl hc (fun γ hγ a ha hs => ?_) fun γ => ?_
        · rw [LinkMarking.circleCoeff_apply] at hγ
          have he : (m.linkArcs.get a).1 = (m.linkArcs.get a).2 := by_contra fun e => hs ⟨ha, e⟩
          refine (ite_ne_right_iff.1 hγ).1 a (hfin.mem_toFinset.2 (hA.circle_marks a ha _ ?_))
          exact Prod.ext rfl he.symm
        · rw [LinkMarking.circleCoeff_apply]
          split_ifs
          · refine supported_mono (fun x hx => ?_) (partialCoeff_mem_supported U κ (v γ))
            by_contra h
            exact hx (hfin.mem_toFinset.2 h)
          · exact zero_mem _
      have hPκ := hmon _ κ rfl (fun x hx => hfin.mem_toFinset.1 (hκU hx)) ε i _ _
        ⟨hw, fun y hy => by
          obtain ⟨y', e, hy'⟩ := hind _ _ _ _ y hw hy
          rw [hTw, map_smul] at hy'
          rw [e, hy'.eq (hy.smul c), map_smul]⟩
      rw [sub_add_cancel] at hPκ
      obtain ⟨y, hy⟩ := exists_represents (hPκ.1.forget hm)
      exact ⟨y, hy, hPκ.2 y hy⟩
  obtain ⟨z', hz', e⟩ := key
  obtain rfl := hz.eq hz'
  exact e

end KhovanovRozansky.CirclesInside
