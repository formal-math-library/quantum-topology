import Canon.Lemmas.KhovanovRozansky.ArcsInside
import Canon.Lemmas.KhovanovRozansky.InducedMap

/-!
# The isomorphism inside the disc of a Reidemeister move is unique up to a factor

For a matching whose first diagram has inside the disc nothing but at most two arcs with distinct
end marks, as before a first or second Reidemeister move, two homotopy equivalences inside the
disc have the same parity, differ by a nonzero rational factor up to a null homotopic map and so
induce, up to nonzero factors, one morphism of link homology.  This is the uniqueness of
Khovanov and Rozansky's Proposition 37 for these moves.

## Main results

* `KhovanovRozansky.DiscMatching.exists_smul_of_arcs_inside`: the factor.
* `KhovanovRozansky.DiscMatching.homologyMap_eq_of_isMadeBy`: one morphism of link homology on the
  matching of a first or second Reidemeister move.
-/

noncomputable section

open MatrixFactorization MvPolynomial
open scoped DirectSum

namespace KhovanovRozansky.DiscMatching

variable {X Y : Σ P : Diagram.PD, P.Orientation} {n : ℕ} {m : LinkMarking X} {m' : LinkMarking Y}
  {P : m.Position ≃. m'.Position} {M : m.MarkVar ≃. m'.MarkVar}

/-- A factor is kept by a matching and back when it is outside. -/
theorem mem_trans_symm {r : m.Position} (h : P r ≠ none) : r ∈ (P.trans P.symm) r := by
  obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1 h
  exact (PEquiv.mem_trans _ _ _ _).2 ⟨r', hr', P.mem_iff_mem.2 hr'⟩

/-- What a matching and back sends nowhere is inside. -/
theorem trans_symm_eq_none_iff {r : m.Position} : (P.trans P.symm) r = none ↔ P r = none := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra h'
    rw [mem_trans_symm h'] at h
    cases h
  · change (P r).bind P.symm = none
    rw [h]; rfl

/-- A matching with no mark and no crossing inside on one side, all components marked, has only
arcs inside there. -/
theorem arcsInside_source (hm : ∀ l, 0 < m.loopMarks l) (hmarks : ∀ x, M x ≠ none)
    (hcross : ∀ c, P (.inl c) ≠ none)
    (hends : HasDistinctBoundary (X := X) (Y := Y) ⟨m, m', P, M⟩) :
    ArcsInside m (P.trans P.symm) (M.trans M.symm) := by
  refine ⟨fun x => ?_, fun r => ?_, fun r hr => ?_,
    fun r r' hr hr' i i' x hx hx' => hends x (hmarks x) r r'
      (trans_symm_eq_none_iff.1 hr) (trans_symm_eq_none_iff.1 hr') i i' hx hx'⟩
  · obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.1 (hmarks x)
    exact (PEquiv.mem_trans _ _ _ _).2 ⟨x', hx', M.mem_iff_mem.2 hx'⟩
  · by_cases h : P r = none
    · exact .inr (trans_symm_eq_none_iff.2 h)
    · exact .inl (mem_trans_symm h)
  · rcases r with c | a | q
    · exact absurd (trans_symm_eq_none_iff.1 hr) (hcross c)
    · exact ⟨a, rfl⟩
    · have h0 : m.marklessLoops = [] := List.filter_eq_nil_iff.2 fun l _ => by
        simpa using (hm l).ne'
      exact (Fin.elim0 (α := ∃ a, Sum.inr (Sum.inr q) = Sum.inr (Sum.inl a))
        (Fin.cast (congrArg List.length h0) q))

/-- Pairs of the composite of a matching with its reverse pass through the other diagram. -/
theorem passesThrough_symm (hk : ∀ r r', r' ∈ P r → m.kind r = m'.kind r') :
    PassesThrough P M P.symm M.symm (P.trans P.symm) (M.trans M.symm) := by
  refine ⟨fun x x'' h => (PEquiv.mem_trans _ _ _ _).1 h, fun r r'' h => ?_⟩
  obtain ⟨r', h₁, h₂⟩ := (PEquiv.mem_trans _ _ _ _).1 h
  exact ⟨r', h₁, h₂, hk r r' h₁⟩

/-- Pairs of a matching pass through its first diagram. -/
theorem passesThrough_source :
    PassesThrough (P.trans P.symm) (M.trans M.symm) P M P M := by
  refine ⟨fun x x' h => ⟨x, ?_, h⟩, fun r r' h => ⟨r, ?_, h, rfl⟩⟩
  · exact (PEquiv.mem_trans _ _ _ _).2 ⟨x', h, M.mem_iff_mem.2 h⟩
  · exact (PEquiv.mem_trans _ _ _ _).2 ⟨r', h, P.mem_iff_mem.2 h⟩

/-- Pairs of a matching pass through its second diagram. -/
theorem passesThrough_target (hk : ∀ r r', r' ∈ P r → m.kind r = m'.kind r') :
    PassesThrough P M (P.symm.trans P.symm.symm) (M.symm.trans M.symm.symm) P M := by
  refine ⟨fun x x' h => ⟨x', h, ?_⟩, fun r r' h => ⟨r', h, ?_, hk r r' h⟩⟩
  · exact (PEquiv.mem_trans _ _ _ _).2 ⟨x, M.mem_iff_mem.2 h, h⟩
  · exact (PEquiv.mem_trans _ _ _ _).2 ⟨r, P.mem_iff_mem.2 h, h⟩

/-- A composite of morphisms of complexes inside the disc is one. -/
theorem isInsideMap_comp {Z : Σ P : Diagram.PD, P.Orientation} {m'' : LinkMarking Z}
    {P' : m'.Position ≃. m''.Position} {M' : m'.MarkVar ≃. m''.MarkVar}
    {P'' : m.Position ≃. m''.Position} {M'' : m.MarkVar ≃. m''.MarkVar}
    (hT : PassesThrough P M P' M' P'' M'') {p p' : ZMod 2}
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} {g : m'.Chain n →ₗ[ℚ] m''.Chain n}
    (hf : IsInsideMap (X := X) (Y := Y) ⟨m, m', P, M⟩ n p 0 0 f)
    (hg : IsInsideMap (X := Y) (Y := Z) ⟨m', m'', P', M'⟩ n p' 0 0 g) :
    IsInsideMap (X := X) (Y := Z) ⟨m, m'', P'', M''⟩ n (p + p') 0 0 (g ∘ₗ f) := by
  obtain ⟨f₁, f₂, f₃, K, K₁, K₂, K₃⟩ := isInsideMap_zero_iff.1 hf
  obtain ⟨g₁, g₂, g₃, J, J₁, J₂, J₃⟩ := isInsideMap_zero_iff.1 hg
  refine isInsideMap_zero_iff.2
    ⟨?_, ?_, fun v => ?_, paritySign p' • (g ∘ₗ K) + J ∘ₗ f, ?_, ?_, fun v => ?_⟩
  · simpa only [add_zero] using isOutsideLinear_comp hT f₁ g₁
  · simpa only [add_zero] using isHomogeneous_comp (P'' := P'') (M'' := M'') f₂ g₂
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, g₃, f₃, map_zsmul, smul_smul,
      paritySign_add, mul_comm]
  · refine isOutsideLinear_add (isOutsideLinear_zsmul _ ?_) ?_
    · have := isOutsideLinear_comp hT K₁ g₁
      rwa [show p + 1 + p' = p + p' + 1 by ring, add_zero] at this
    · have := isOutsideLinear_comp hT f₁ J₁
      rwa [← add_assoc, zero_add] at this
  · refine isHomogeneous_add (isHomogeneous_zsmul _ ?_) ?_
    · have := isHomogeneous_comp (P'' := P'') (M'' := M'') K₂ g₂
      rwa [show p + 1 + p' = p + p' + 1 by ring, add_zero, add_zero] at this
    · have := isHomogeneous_comp (P'' := P'') (M'' := M'') f₂ J₂
      rwa [← add_assoc, zero_add, zero_add] at this
  · simp only [marking, marking'] at f₃ g₃ K₃ J₃ v ⊢
    have hK := congrArg g (K₃ v)
    have hJ := J₃ (f v)
    rw [sub_eq_iff_eq_add] at hJ
    have hd : g (m'.factorDifferential n (K v)) =
        paritySign p' • m''.factorDifferential n (g (K v)) := by
      rw [g₃, smul_smul]
      rcases paritySign_eq_one_or p' with hs | hs <;> simp [hs]
    rw [map_sub, map_add, hd, map_zsmul, sub_eq_iff_eq_add] at hK
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, hJ, hK, map_add,
      map_zsmul, f₃, smul_add, smul_smul, paritySign_add]
    rcases paritySign_eq_one_or p with hs | hs <;> rcases paritySign_eq_one_or p' with hs' | hs' <;>
      simp only [hs, hs', one_smul, neg_smul, mul_one, mul_neg, neg_neg] <;> abel

/-- A homotopy equivalence inside the disc with an inverse, spelled out. -/
theorem exists_inverse {p : ZMod 2} {g : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hg : IsLocalEquivalence (X := X) (Y := Y) ⟨m, m', P, M⟩ n p g) :
    IsInsideMap (X := X) (Y := Y) ⟨m, m', P, M⟩ n p 0 0 g ∧ ∃ h : m'.Chain n →ₗ[ℚ] m.Chain n,
      IsInsideMap (X := Y) (Y := X) ⟨m', m, P.symm, M.symm⟩ n p 0 0 h ∧
      IsNullHomotopic (X := X) (Y := X) ⟨m, m, P.trans P.symm, M.trans M.symm⟩ n 0
        (h ∘ₗ g - LinearMap.id) ∧
      IsNullHomotopic (X := Y) (Y := Y)
        ⟨m', m', P.symm.trans P.symm.symm, M.symm.trans M.symm.symm⟩ n 0
        (g ∘ₗ h - LinearMap.id) :=
  hg

/-- Two homotopy equivalences inside a disc with at most two arcs in the first diagram have one
parity and differ, up to a null homotopic map, by a nonzero rational factor. -/
theorem exists_smul_of_arcs_inside (hn : 0 < n) (hm : ∀ l, 0 < m.loopMarks l)
    (hk : ∀ r r', r' ∈ P r → m.kind r = m'.kind r')
    (hends : HasDistinctBoundary (X := X) (Y := Y) ⟨m, m', P, M⟩)
    (hcross : ∀ c, P (.inl c) ≠ none) (hmarks : ∀ x, M x ≠ none)
    (h2 : ∀ r s t, P r = none → P s = none → P t = none → r = s ∨ r = t ∨ s = t)
    {p p' : ZMod 2} {g g' : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hg : IsLocalEquivalence (X := X) (Y := Y) ⟨m, m', P, M⟩ n p g)
    (hg' : IsLocalEquivalence (X := X) (Y := Y) ⟨m, m', P, M⟩ n p' g') :
    p = p' ∧ ∃ c : ℚ, c ≠ 0 ∧
      IsNullHomotopic (X := X) (Y := Y) ⟨m, m', P, M⟩ n p (g' - c • g) := by
  classical
  have hA := arcsInside_source hm hmarks hcross hends
  obtain ⟨hgc, h, hhc, hhg, hgh⟩ := exists_inverse hg
  obtain ⟨hgc', h', hhc', hhg', -⟩ := exists_inverse hg'
  have hT : IsInsideMap (X := X) (Y := X) ⟨m, m, P.trans P.symm, M.trans M.symm⟩ n (p' + p) 0 0
      (h ∘ₗ g') := isInsideMap_comp (passesThrough_symm hk) hgc' hhc
  obtain ⟨c, hodd, hc⟩ := hA.exists_constantCoeff_eq hn hT
  have hc0 : c ≠ 0 := by
    intro e
    subst e
    obtain ⟨γ⟩ := ArcsInside.nonempty_index (m := m) hn
    -- `h' ∘ g ∘ h ∘ g'` has no constant terms, and differs from the identity by null maps
    have hhg₁ : IsInsideMap (X := X) (Y := X) ⟨m, m, P.trans P.symm, M.trans M.symm⟩ n (p + p') 0 0
        (h' ∘ₗ g) := isInsideMap_comp (passesThrough_symm hk) hgc hhc'
    have h1 := isNullHomotopic_isInsideMap_comp (passesThrough_symm hk)
      (isNullHomotopic_comp_isInsideMap (passesThrough_target hk) hgc' hgh) hhc'
    rw [show p' + 0 + p' = 0 by rw [add_zero, CharTwo.add_self_eq_zero]] at h1
    have h3 := hA.constantCoeff_eq_zero_of_isNullHomotopic hn (isNullHomotopic_add h1 hhg') γ
    have hU : constantCoeff (h' (g (h (g' (Finsupp.single γ 1)))) γ) = 0 := by
      refine (congrArg constantCoeff
        (hA.apply_eq_sum hhg₁.1 (h (g' (Finsupp.single γ 1))) γ)).trans ?_
      rw [map_finsuppSum]
      refine Finset.sum_eq_zero fun δ _ => ?_
      show constantCoeff (_ * _) = 0
      rw [map_mul]
      refine mul_eq_zero_of_left ?_ _
      simpa using hc γ δ
    change constantCoeff ((h' (g (h (g' (Finsupp.single γ 1))) - g' (Finsupp.single γ 1)) +
      (h' (g' (Finsupp.single γ 1)) - Finsupp.single γ 1) : m.Chain n) γ) = 0 at h3
    rw [map_sub, sub_add_sub_cancel, Finsupp.sub_apply, map_sub, hU, Finsupp.single_eq_same,
      map_one] at h3
    norm_num at h3
  have hπ : p' + p = 0 := by_contra fun hπ => hc0 (hodd hπ)
  obtain rfl : p = p' := (CharTwo.add_eq_zero.1 hπ).symm
  rw [CharTwo.add_self_eq_zero] at hT
  have h2' : ∀ r s t, (P.trans P.symm) r = none → (P.trans P.symm) s = none →
      (P.trans P.symm) t = none → r = s ∨ r = t ∨ s = t := fun r s t hr hs ht =>
    h2 r s t (trans_symm_eq_none_iff.1 hr) (trans_symm_eq_none_iff.1 hs)
      (trans_symm_eq_none_iff.1 ht)
  have hTeq := hA.eq_smul_id hn h2' hT hc
  refine ⟨rfl, c, hc0, ?_⟩
  have hnull := isNullHomotopic_neg
    (isNullHomotopic_comp_isInsideMap (passesThrough_target hk) hgc' hgh)
  rw [add_zero] at hnull
  convert hnull using 1
  refine LinearMap.ext fun v => ?_
  have hv : h (g' v) = c • v := LinearMap.congr_fun hTeq v
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.comp_apply,
    LinearMap.id_apply, hv, map_smul]
  abel

/-- A rational multiple of a null homotopic map is null homotopic. -/
theorem isNullHomotopic_smul {p : ZMod 2} (c : ℚ) {f : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hf : IsNullHomotopic (X := X) (Y := Y) ⟨m, m', P, M⟩ n p f) :
    IsNullHomotopic (X := X) (Y := Y) ⟨m, m', P, M⟩ n p (c • f) := by
  obtain ⟨η, K, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hf
  refine ⟨c • η, c • K, ⟨fun x x' hx v => ?_, fun r r' hr e a b v => ?_⟩,
    fun ε i j v hv γ a ha => h₂ ε i j v hv γ a ?_, fun v => ?_,
    ⟨fun x x' hx v => ?_, fun r r' hr e a b v => ?_⟩,
    fun ε i j v hv γ a ha => h₅ ε i j v hv γ a ?_, fun v => ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, h₁.1 x x' hx v, smul_comm]
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, h₁.2 r r' hr e a b v, smul_comm,
      LinearMap.map_smul_of_tower]
  · change a ∈ (c • η v γ).support at ha
    exact MvPolynomial.support_smul ha
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.map_smul_of_tower, h₃, smul_comm]
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, h₄.1 x x' hx v, smul_comm]
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, h₄.2 r r' hr e a b v, smul_comm,
      LinearMap.map_smul_of_tower]
  · change a ∈ (c • K v γ).support at ha
    exact MvPolynomial.support_smul ha
  · simp only [LinearMap.smul_apply, LinearMap.map_smul_of_tower, h₆, smul_add, smul_comm c]

/-- As `exists_smul_of_arcs_inside`, with the arcs in the second diagram, as when a kink or a
bigon is removed. -/
theorem exists_smul_of_arcs_inside_symm (hn : 0 < n) (hm' : ∀ l, 0 < m'.loopMarks l)
    (hk : ∀ r r', r' ∈ P r → m.kind r = m'.kind r')
    (hends : HasDistinctBoundary (X := Y) (Y := X) ⟨m', m, P.symm, M.symm⟩)
    (hcross : ∀ c, P.symm (.inl c) ≠ none) (hmarks : ∀ x, M.symm x ≠ none)
    (h2 : ∀ r s t, P.symm r = none → P.symm s = none → P.symm t = none → r = s ∨ r = t ∨ s = t)
    {p p' : ZMod 2} {g g' : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hg : IsLocalEquivalence (X := X) (Y := Y) ⟨m, m', P, M⟩ n p g)
    (hg' : IsLocalEquivalence (X := X) (Y := Y) ⟨m, m', P, M⟩ n p' g') :
    p = p' ∧ ∃ c : ℚ, c ≠ 0 ∧
      IsNullHomotopic (X := X) (Y := Y) ⟨m, m', P, M⟩ n p (g' - c • g) := by
  obtain ⟨hgc, h, hhc, hhg, hgh⟩ := exists_inverse hg
  obtain ⟨hgc', h', hhc', hhg', hgh'⟩ := exists_inverse hg'
  have hk' : ∀ r r', r' ∈ P.symm r → m'.kind r = m.kind r' := fun r r' hr =>
    (hk r' r (P.mem_iff_mem.1 hr)).symm
  have inv : ∀ {q : ZMod 2} {e : m'.Chain n →ₗ[ℚ] m.Chain n} {e' : m.Chain n →ₗ[ℚ] m'.Chain n},
      IsInsideMap (X := Y) (Y := X) ⟨m', m, P.symm, M.symm⟩ n q 0 0 e →
      IsInsideMap (X := X) (Y := Y) ⟨m, m', P, M⟩ n q 0 0 e' →
      IsNullHomotopic (X := Y) (Y := Y)
        ⟨m', m', P.symm.trans P.symm.symm, M.symm.trans M.symm.symm⟩ n 0
        (e' ∘ₗ e - LinearMap.id) →
      IsNullHomotopic (X := X) (Y := X) ⟨m, m, P.trans P.symm, M.trans M.symm⟩ n 0
        (e ∘ₗ e' - LinearMap.id) →
      IsLocalEquivalence (X := Y) (Y := X) ⟨m', m, P.symm, M.symm⟩ n q e := by
    intro q e e' he he' h₁ h₂
    refine ⟨he, e', ?_, h₁, ?_⟩
    · show IsInsideMap (X := X) (Y := Y) ⟨m, m', P.symm.symm, M.symm.symm⟩ n q 0 0 e'
      rwa [PEquiv.symm_symm, PEquiv.symm_symm]
    · show IsNullHomotopic (X := X) (Y := X)
        ⟨m, m, P.symm.symm.trans P.symm.symm.symm, M.symm.symm.trans M.symm.symm.symm⟩ n 0 _
      rwa [PEquiv.symm_symm, PEquiv.symm_symm]
  obtain ⟨rfl, c, hc, hN⟩ := exists_smul_of_arcs_inside hn hm' hk' hends hcross hmarks h2
    (inv hhc' hgc' hgh' hhg') (inv hhc hgc hgh hhg)
  refine ⟨rfl, c, hc, ?_⟩
  -- `hN` compares `h` and `c • h'`
  have h1 : IsNullHomotopic (X := X) (Y := Y) ⟨m, m', P, M⟩ n p'
      (g ∘ₗ ((h - c • h') ∘ₗ g')) := by
    have e := isNullHomotopic_comp_isInsideMap (passesThrough_symm hk) hgc' hN
    rw [CharTwo.add_self_eq_zero] at e
    simpa using isNullHomotopic_isInsideMap_comp passesThrough_source e hgc
  have h2' : IsNullHomotopic (X := X) (Y := Y) ⟨m, m', P, M⟩ n p'
      ((g ∘ₗ h - LinearMap.id) ∘ₗ g') := by
    simpa using isNullHomotopic_comp_isInsideMap (passesThrough_target hk) hgc' hgh
  have h3 : IsNullHomotopic (X := X) (Y := Y) ⟨m, m', P, M⟩ n p'
      (g ∘ₗ (h' ∘ₗ g' - LinearMap.id)) := by
    simpa using isNullHomotopic_isInsideMap_comp passesThrough_source hhg' hgc
  convert isNullHomotopic_add (isNullHomotopic_add h1 (isNullHomotopic_neg h2'))
    (isNullHomotopic_smul c h3) using 1
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.comp_apply,
    LinearMap.add_apply, LinearMap.id_apply, map_sub, map_smul]
  module

/-- Morphisms inside the disc that differ by a nonzero factor up to a null homotopic map induce
one morphism of link homology, up to nonzero factors. -/
theorem homologyMap_eq_of_smul (hm : ∀ l, 0 < m.loopMarks l) (hm' : ∀ l, 0 < m'.loopMarks l)
    {p : ZMod 2} {g g' : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hg : IsInsideMap (X := X) (Y := Y) ⟨m, m', P, M⟩ n p 0 0 g)
    (hg' : IsInsideMap (X := X) (Y := Y) ⟨m, m', P, M⟩ n p 0 0 g') {c : ℚ} (hc : c ≠ 0)
    (hN : IsNullHomotopic (X := X) (Y := Y) ⟨m, m', P, M⟩ n p (g' - c • g))
    {f f' : {f : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
        ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2) //
          ∃ d, GradedModule.IsHomogeneous f d}}
    (hf : Induces (X := X) (Y := Y) ⟨m, m', P, M⟩ n p 0 0 g f.1)
    (hf' : Induces (X := X) (Y := Y) ⟨m, m', P, M⟩ n p 0 0 g' f'.1) :
    (Quot.mk _ f : homologyObject n X ⟶ homologyObject n Y) = Quot.mk _ f' :=
  Quot.sound ⟨Units.mk0 c hc,
    (Induces.eq hm (hf.of_isNullHomotopic hm' hg'.isChainMap hg.isChainMap hN) hf').symm⟩

/-- A finite type with at most two elements has two of every three equal. -/
theorem eq_or_eq_or_eq_of_card_le_two {α : Type} [Finite α] (h : Nat.card α ≤ 2) (a b c : α) :
    a = b ∨ a = c ∨ b = c := by
  classical
  have := Fintype.ofFinite α
  by_contra! hne
  have := Finset.card_le_univ ({a, b, c} : Finset α)
  rw [Finset.card_insert_of_notMem (by simp [hne.1, hne.2.1]),
    Finset.card_insert_of_notMem (by simp [hne.2.2]), Finset.card_singleton,
    ← Nat.card_eq_fintype_card] at this
  omega

/-- What a diagram has inside when that is `a ≤ 2` arcs and no crossing or mark. -/
theorem arcs_of_hasInside {a : ℕ} (ha : a ≤ 2) (hm : ∀ l, 0 < m.loopMarks l)
    (h : HasInside (X := X) (Y := Y) ⟨m, m', P, M⟩ 0 a 0) :
    (∀ c, P (.inl c) ≠ none) ∧ (∀ x, M x ≠ none) ∧
      ∀ r s t, P r = none → P s = none → P t = none → r = s ∨ r = t ∨ s = t := by
  obtain ⟨hc, harcs, hk⟩ := h
  have hcross : ∀ c, P (.inl c) ≠ none := fun c e => by
    have : Nonempty {x : X.1.Crossing // P (.inl x) = none} := ⟨⟨c, e⟩⟩
    exact (Nat.card_pos).ne' hc
  have hmarks : ∀ x, M x ≠ none := fun x e => by
    have : Nonempty {x // M x = none} := ⟨⟨x, e⟩⟩
    exact (Nat.card_pos).ne' hk
  refine ⟨hcross, hmarks, ?_⟩
  have harc : ∀ r, P r = none → ∃ x : {x // P (.inr (.inl x)) = none}, r = .inr (.inl x.1) := by
    rintro (c | x | q) hr
    · exact absurd hr (hcross c)
    · exact ⟨⟨x, hr⟩, rfl⟩
    · have h0 : m.marklessLoops = [] := List.filter_eq_nil_iff.2 fun l _ => by
        simpa using (hm l).ne'
      exact Fin.elim0 (Fin.cast (congrArg List.length h0) q)
  intro r s t hr hs ht
  obtain ⟨x, rfl⟩ := harc r hr
  obtain ⟨y, rfl⟩ := harc s hs
  obtain ⟨z, rfl⟩ := harc t ht
  rcases eq_or_eq_or_eq_of_card_le_two (harcs.le.trans ha) x y z with rfl | rfl | rfl
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]

/-- On a matching of a step that has `a ≤ 2` arcs inside on one of its sides, as those of the
first and second Reidemeister moves do, all homotopy equivalences inside the disc induce one
morphism of link homology, up to nonzero factors. -/
theorem homologyMap_eq_of_isMadeBy {L : DiscMatching X Y} {s : Knot.MovieStep X Y} (hn : 0 < n)
    (hL : L.IsMadeBy s) {a : ℕ} (ha : a ≤ 2) (h : L.HasInside 0 a 0 ∨ L.symm.HasInside 0 a 0)
    {p p' : ZMod 2} {g g' : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}
    (hg : L.IsLocalEquivalence n p g) (hg' : L.IsLocalEquivalence n p' g')
    {f f' : {f : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
        ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2) //
          ∃ d, GradedModule.IsHomogeneous f d}}
    (hf : L.Induces n p 0 0 g f.1) (hf' : L.Induces n p' 0 0 g' f'.1) :
    (Quot.mk _ f : homologyObject n X ⟶ homologyObject n Y) = Quot.mk _ f' := by
  obtain ⟨m, m', P, M⟩ := L
  obtain ⟨hm, hm', hk, hd, hd', -⟩ := hL
  have hk' : ∀ r r', r' ∈ P r → m.kind r = m'.kind r' := fun r r' h => (hk r r' h).1
  obtain ⟨rfl, c, hc, hN⟩ : p = p' ∧ ∃ c : ℚ, c ≠ 0 ∧
      IsNullHomotopic (X := X) (Y := Y) ⟨m, m', P, M⟩ n p (g' - c • g) := by
    rcases h with h | h
    · obtain ⟨h₁, h₂, h₃⟩ := arcs_of_hasInside ha hm h
      exact exists_smul_of_arcs_inside hn hm hk' hd h₁ h₂ h₃ hg hg'
    · obtain ⟨h₁, h₂, h₃⟩ := arcs_of_hasInside (m := m') (P := P.symm) (M := M.symm) ha hm' h
      exact exists_smul_of_arcs_inside_symm hn hm' hk' hd' h₁ h₂ h₃ hg hg'
  exact homologyMap_eq_of_smul hm hm' hg.1 hg'.1 hc hN hf hf'

end KhovanovRozansky.DiscMatching
