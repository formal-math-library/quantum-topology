/-
Lemmas on the parametrized links of `Canon.Knot.Basic`: isotopy and the two equivalences of links
are equivalence relations, and they are compatible with sublinks, relabellings, reversals and
smooth injective immersions of the ambient manifold.
-/
import Canon.Knot.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Isotopy of links is an equivalence relation

## Main results

* `Knot.Link.isotopic_equivalence`: isotopy of parametrized links is reflexive, symmetric and
  transitive.  Transitivity glues two isotopies after slowing them down near their ends with
  `Real.smoothTransition`.
* `Knot.Link.isotopic_of_isSmoothFamily`: the members of a smooth family of links are isotopic,
  whatever the interval of parameters.
* `Knot.Link.equivalent_equivalence`, `Knot.Link.unorientedEquivalent_equivalence`: equivalence
  of oriented and of unoriented links are equivalence relations.
* `Knot.Link.equivalent_iff_isotopic`, `Knot.Link.unorientedEquivalent_iff`: what the two
  equivalences say for knots.
* `Knot.Link.IsotopicB.sublink`, `.component`, `.reindex`, `.reorient`, `.reverse`, `.map`,
  `.mapDiffeo`: isotopy is preserved by the operations on links.
* `Knot.Link.mapDiffeo`: the image of a link under a diffeomorphism of the ambient manifold.
-/

open scoped Manifold ContDiff

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

namespace Link

/-! ### Components of the derived links -/

/-- The components of a sublink. -/
@[simp] theorem sublink_apply {m : ℕ} (L : Link I M n) (f : Fin m ↪ Fin n) (j : Fin m) (t : ℝ) :
    L.sublink f j t = L (f j) t := rfl

/-- The curve of a component, seen as a knot. -/
@[simp] theorem component_apply (L : Link I M n) (i : Fin n) (j : Fin 1) (t : ℝ) :
    L.component i j t = L i t := rfl

/-- The components of a relabelled link. -/
@[simp] theorem reindex_apply (L : Link I M n) (σ : Equiv.Perm (Fin n)) (j : Fin n) (t : ℝ) :
    L.reindex σ j t = L (σ j) t := rfl

/-- The components of a link with some components reversed. -/
@[simp] theorem reorient_apply (L : Link I M n) (ε : Fin n → Bool) (i : Fin n) (t : ℝ) :
    L.reorient ε i t = L i (flip (ε i) t) := rfl

/-- The components of the reverse of a link. -/
@[simp] theorem reverse_apply (L : Link I M n) (i : Fin n) (t : ℝ) :
    L.reverse i t = L i (-t) := rfl

/-- Relabelling by the identity permutation changes nothing. -/
@[simp] theorem reindex_one (L : Link I M n) : L.reindex 1 = L := rfl

/-- Relabelling twice is relabelling by the product. -/
theorem reindex_reindex (L : Link I M n) (σ τ : Equiv.Perm (Fin n)) :
    (L.reindex σ).reindex τ = L.reindex (σ * τ) := rfl

/-- Reversing no component changes nothing. -/
@[simp] theorem reorient_false (L : Link I M n) : (L.reorient fun _ => false) = L := rfl

/-- Two successive reversals reverse the components on which the two choices differ. -/
theorem reorient_reorient (L : Link I M n) (ε ε' : Fin n → Bool) :
    (L.reorient ε).reorient ε' = L.reorient fun i => xor (ε i) (ε' i) := by
  ext i t
  simp only [reorient_apply]
  cases ε i <;> cases ε' i <;> simp [flip]

/-- Reversing the same components twice gives the link back. -/
@[simp] theorem reorient_reorient_self (L : Link I M n) (ε : Fin n → Bool) :
    (L.reorient ε).reorient ε = L := by
  rw [reorient_reorient]
  ext i t
  simp

/-- The reverse of the reverse of a link is the link. -/
@[simp] theorem reverse_reverse (L : Link I M n) : L.reverse.reverse = L :=
  reorient_reorient_self L _

/-- Reversal of components after a relabelling is a relabelling after the reversal of the
corresponding components. -/
theorem reindex_reorient (L : Link I M n) (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) :
    (L.reindex σ).reorient ε = (L.reorient fun i => ε (σ.symm i)).reindex σ := by
  ext i t
  simp

/-! ### The image -/

/-- A point lies on a link exactly when it is a value of one of the components. -/
theorem mem_carrier {L : Link I M n} {x : M} : x ∈ L.carrier ↔ ∃ i t, L i t = x := by
  simp [carrier]

/-- Every point of a component lies on the link. -/
theorem apply_mem_carrier (L : Link I M n) (i : Fin n) (t : ℝ) : L i t ∈ L.carrier :=
  mem_carrier.2 ⟨i, t, rfl⟩

/-- The empty link has empty image. -/
theorem carrier_eq_empty (L : Link I M 0) : L.carrier = ∅ := by
  ext x
  simp only [mem_carrier, Set.mem_empty_iff_false, iff_false]
  rintro ⟨i, -⟩
  exact i.elim0

/-- The image of a sublink lies in the image of the link. -/
theorem carrier_sublink_subset {m : ℕ} (L : Link I M n) (f : Fin m ↪ Fin n) :
    (L.sublink f).carrier ⊆ L.carrier := by
  intro x hx
  obtain ⟨j, t, rfl⟩ := mem_carrier.1 hx
  exact apply_mem_carrier L (f j) t

/-- The image of a component is the image of the corresponding curve. -/
theorem carrier_component (L : Link I M n) (i : Fin n) :
    (L.component i).carrier = Set.range (L i) := by
  ext x
  simp only [mem_carrier, component_apply, Set.mem_range]
  exact ⟨fun ⟨_, t, h⟩ => ⟨t, h⟩, fun ⟨t, h⟩ => ⟨0, t, h⟩⟩

/-- The image of a link is the union of the images of its components. -/
theorem carrier_eq_iUnion_component (L : Link I M n) :
    L.carrier = ⋃ i, (L.component i).carrier := by
  simp only [carrier_component]
  rfl

/-- Distinct components of a link have disjoint images. -/
theorem disjoint_carrier_component (L : Link I M n) {i j : Fin n} (h : i ≠ j) :
    Disjoint (L.component i).carrier (L.component j).carrier := by
  rw [Set.disjoint_left]
  intro x hx hx'
  rw [carrier_component] at hx hx'
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨t, ht⟩ := hx'
  exact h (L.injective ht.symm).1

/-- The image of a component of a link is compact. -/
theorem isCompact_range_component (L : Link I M n) (i : Fin n) : IsCompact (Set.range (L i)) := by
  rw [← (L.periodic i).image_Icc Real.two_pi_pos 0]
  exact isCompact_Icc.image (L.contMDiff i).continuous

/-- A connected set inside the image of a link in a Hausdorff manifold lies in the image of one
component: the images of the components are finitely many disjoint closed sets. -/
theorem exists_subset_range_of_subset_carrier [T2Space M] (L : Link I M n) {S : Set M}
    (hS : IsPreconnected S) (hne : S.Nonempty) (hsub : S ⊆ L.carrier) :
    ∃ j, S ⊆ Set.range (L j) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨j, t, rfl⟩ := mem_carrier.1 (hsub hx)
  refine ⟨j, ?_⟩
  have hu : IsClosed (Set.range (L j)) := (L.isCompact_range_component j).isClosed
  have hv : IsClosed (⋃ k ∈ {k : Fin n | k ≠ j}, Set.range (L k)) :=
    (Set.toFinite _).isClosed_biUnion fun k _ => (L.isCompact_range_component k).isClosed
  have hcover : S ⊆ Set.range (L j) ∪ ⋃ k ∈ {k : Fin n | k ≠ j}, Set.range (L k) := by
    intro y hy
    obtain ⟨k, s, rfl⟩ := mem_carrier.1 (hsub hy)
    by_cases hk : k = j
    · subst hk
      exact Or.inl ⟨s, rfl⟩
    · exact Or.inr (Set.mem_biUnion (show k ∈ {k : Fin n | k ≠ j} from hk) ⟨s, rfl⟩)
  have hdisj : S ∩ (Set.range (L j) ∩ ⋃ k ∈ {k : Fin n | k ≠ j}, Set.range (L k)) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro y ⟨-, ⟨s, rfl⟩, hy⟩
    obtain ⟨k, hk, s', hs'⟩ := Set.mem_iUnion₂.1 hy
    exact hk (L.injective hs').1
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hS _ _ hu hv hcover hdisj with h | h
  · exact h
  · exfalso
    obtain ⟨k, hk, s', hs'⟩ := Set.mem_iUnion₂.1 (h hx)
    exact hk (L.injective hs').1

/-- Two links with the same image in a Hausdorff manifold have the same components up to a
relabelling: every component of the second runs inside exactly one component of the first. -/
theorem exists_perm_range_subset_of_carrier_eq [T2Space M] (L L' : Link I M n)
    (h : L.carrier = L'.carrier) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, Set.range (L' i) ⊆ Set.range (L (σ i)) := by
  have h1 : ∀ i, ∃ j, Set.range (L' i) ⊆ Set.range (L j) := fun i =>
    L.exists_subset_range_of_subset_carrier (isPreconnected_range (L'.contMDiff i).continuous)
      (Set.range_nonempty _) (by
        rw [h]
        rintro x ⟨t, rfl⟩
        exact apply_mem_carrier L' i t)
  have h2 : ∀ j, ∃ i, Set.range (L j) ⊆ Set.range (L' i) := fun j =>
    L'.exists_subset_range_of_subset_carrier (isPreconnected_range (L.contMDiff j).continuous)
      (Set.range_nonempty _) (by
        rw [← h]
        rintro x ⟨t, rfl⟩
        exact apply_mem_carrier L j t)
  choose τ hτ using h1
  choose τ' hτ' using h2
  have hleft : Function.LeftInverse τ' τ := by
    intro i
    obtain ⟨t, ht⟩ := hτ' (τ i) (hτ i ⟨0, rfl⟩)
    exact (L'.injective ht).1
  exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hleft.injective), hτ⟩

/-- Relabelling the components does not change the image. -/
@[simp] theorem carrier_reindex (L : Link I M n) (σ : Equiv.Perm (Fin n)) :
    (L.reindex σ).carrier = L.carrier := by
  ext x
  simp only [mem_carrier, reindex_apply]
  exact ⟨fun ⟨j, t, h⟩ => ⟨σ j, t, h⟩, fun ⟨i, t, h⟩ => ⟨σ.symm i, t, by simpa using h⟩⟩

/-- Reversing components does not change the image. -/
@[simp] theorem carrier_reorient (L : Link I M n) (ε : Fin n → Bool) :
    (L.reorient ε).carrier = L.carrier := by
  ext x
  simp only [mem_carrier, reorient_apply]
  exact ⟨fun ⟨i, t, h⟩ => ⟨i, flip (ε i) t, h⟩,
    fun ⟨i, t, h⟩ => ⟨i, flip (ε i) t, by rw [flip_flip]; exact h⟩⟩

/-- A link and its reverse have the same image. -/
@[simp] theorem carrier_reverse (L : Link I M n) : L.reverse.carrier = L.carrier :=
  carrier_reorient L _

/-! ### Smooth families of links -/

/-- A smooth family of links, jointly smooth in the parameter of the family and the parameter of
the circles. -/
def IsSmoothFamily (F : ℝ → Link I M n) : Prop :=
  ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun p : ℝ × ℝ => F p.1 i p.2

/-- Two links are isotopic exactly when a smooth family of links joins them. -/
theorem isotopic_iff {L L' : Link I M n} :
    L.IsotopicB L' ↔ ∃ F : ℝ → Link I M n, IsSmoothFamily F ∧ F 0 = L ∧ F 1 = L' := Iff.rfl

/-- The constant family is smooth. -/
theorem isSmoothFamily_const (L : Link I M n) : IsSmoothFamily fun _ : ℝ => L := fun i =>
  (L.contMDiff i).comp contMDiff_snd

/-- A smooth family of links reparametrised by a smooth function is a smooth family. -/
theorem IsSmoothFamily.comp {F : ℝ → Link I M n} (hF : IsSmoothFamily F) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : IsSmoothFamily fun u => F (φ u) := fun i => by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      fun p : ℝ × ℝ => (φ p.1, p.2) :=
    (hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  exact (hF i).comp h

/-- Two smooth families of links that agree on an open interval of parameters glue to a smooth
family: the first is used below `b`, the second from `b` on, where `a < b < c` and the families
agree on `(a, c)`. -/
theorem IsSmoothFamily.glue {F G : ℝ → Link I M n} (hF : IsSmoothFamily F) (hG : IsSmoothFamily G)
    {a b c : ℝ} (hab : a < b) (hbc : b < c) (h : ∀ u, a < u → u < c → F u = G u) :
    IsSmoothFamily fun u => if u < b then F u else G u := fun i => by
  intro p
  by_cases hp : p.1 < c
  · refine ((hF i) p).congr_of_eventuallyEq ?_
    have hopen : IsOpen {q : ℝ × ℝ | q.1 < c} := isOpen_lt continuous_fst continuous_const
    filter_upwards [hopen.mem_nhds hp] with q hq
    by_cases hqb : q.1 < b
    · simp [hqb]
    · simp only [hqb, if_false]
      rw [h q.1 (lt_of_lt_of_le hab (not_lt.1 hqb)) hq]
  · refine ((hG i) p).congr_of_eventuallyEq ?_
    have hopen : IsOpen {q : ℝ × ℝ | b < q.1} := isOpen_lt continuous_const continuous_fst
    have hp' : b < p.1 := lt_of_lt_of_le hbc (not_lt.1 hp)
    filter_upwards [hopen.mem_nhds hp'] with q hq
    have hqb : ¬ q.1 < b := not_lt.2 hq.le
    simp [hqb]

/-- The sublinks of a smooth family form a smooth family. -/
theorem IsSmoothFamily.sublink {m : ℕ} {F : ℝ → Link I M n} (hF : IsSmoothFamily F)
    (f : Fin m ↪ Fin n) : IsSmoothFamily fun u => (F u).sublink f := fun j => hF (f j)

/-- Reversing components in a smooth family gives a smooth family. -/
theorem IsSmoothFamily.reorient {F : ℝ → Link I M n} (hF : IsSmoothFamily F)
    (ε : Fin n → Bool) : IsSmoothFamily fun u => (F u).reorient ε := fun i => by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      fun p : ℝ × ℝ => (p.1, flip (ε i) p.2) :=
    contMDiff_fst.prodMk ((contMDiff_flip (ε i)).comp contMDiff_snd)
  exact (hF i).comp h

/-! ### Isotopy is an equivalence relation -/

/-- Isotopy of links is reflexive. -/
theorem IsotopicB.refl (L : Link I M n) : L.IsotopicB L :=
  ⟨fun _ => L, isSmoothFamily_const L, rfl, rfl⟩

/-- Equal links are isotopic. -/
theorem IsotopicB.of_eq {L L' : Link I M n} (h : L = L') : L.IsotopicB L' := h ▸ IsotopicB.refl L

/-- Isotopy of links is symmetric. -/
theorem IsotopicB.symm {L L' : Link I M n} (h : L.IsotopicB L') : L'.IsotopicB L := by
  obtain ⟨F, hF, h0, h1⟩ := h
  refine ⟨fun u => F (1 - u),
    IsSmoothFamily.comp hF (φ := fun u => 1 - u) (contDiff_const.sub contDiff_id), ?_, ?_⟩
  · simpa using h1
  · simpa using h0

/-- Isotopy of links is transitive: two isotopies, slowed down near their ends by a smooth
transition function, are run one after the other. -/
theorem IsotopicB.trans {L L' L'' : Link I M n} (h : L.IsotopicB L') (h' : L'.IsotopicB L'') :
    L.IsotopicB L'' := by
  obtain ⟨F, hF, hF0, hF1⟩ := h
  obtain ⟨G, hG, hG0, hG1⟩ := h'
  have hF' : IsSmoothFamily fun u => F (Real.smoothTransition (3 * u)) :=
    IsSmoothFamily.comp hF (φ := fun u => Real.smoothTransition (3 * u))
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))
  have hG' : IsSmoothFamily fun u => G (Real.smoothTransition (3 * u - 2)) :=
    IsSmoothFamily.comp hG (φ := fun u => Real.smoothTransition (3 * u - 2))
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  refine ⟨fun u => if u < 1 / 2 then F (Real.smoothTransition (3 * u))
      else G (Real.smoothTransition (3 * u - 2)),
    IsSmoothFamily.glue hF' hG' (a := 1 / 3) (b := 1 / 2) (c := 2 / 3) (by norm_num) (by norm_num)
      ?_, ?_, ?_⟩
  · intro u hu hu'
    have h1 : Real.smoothTransition (3 * u) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    have h2 : Real.smoothTransition (3 * u - 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [h1, h2, hF1, hG0]
  · simp [hF0]
  · have h1 : ¬ ((1 : ℝ) < 1 / 2) := by norm_num
    have h2 : Real.smoothTransition (3 * 1 - 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [h1, if_false, h2, hG1]

/-- Isotopy is an equivalence relation on the parametrized links with `n` components. -/
theorem isotopic_equivalence : Equivalence (IsotopicB (I := I) (M := M) (n := n)) :=
  ⟨IsotopicB.refl, IsotopicB.symm, IsotopicB.trans⟩

/-- A smooth family of links over any interval of parameters gives an isotopy between its
members at the two ends. -/
theorem isotopic_of_isSmoothFamily {F : ℝ → Link I M n} (hF : IsSmoothFamily F) (a b : ℝ) :
    (F a).IsotopicB (F b) := by
  refine ⟨fun u => F (a + u * (b - a)),
    IsSmoothFamily.comp hF (φ := fun u => a + u * (b - a))
      (contDiff_const.add (contDiff_id.mul contDiff_const)), ?_, ?_⟩
  · simp
  · simp

/-- A family of links `F u` that depends smoothly on `(u, t)` for `u` in an interval `J` of the
real line (open, closed or half-open, bounded or not; nothing is asked of the members with `u`
outside `J`) gives an isotopy between any two of its members with parameters in `J`: the family
is run through from `a` to `b` by a smooth monotone function. -/
theorem isotopic_of_contMDiffOn_family {J : Set ℝ} (hJ : J.OrdConnected) {F : ℝ → Link I M n}
    (hF : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (fun p : ℝ × ℝ => F p.1 i p.2)
      (J ×ˢ Set.univ)) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) : (F a).IsotopicB (F b) := by
  have hmem : ∀ u : ℝ, a + Real.smoothTransition u * (b - a) ∈ J := by
    intro u
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    refine hJ.uIcc_subset ha hb ?_
    rw [Set.mem_uIcc]
    rcases le_total a b with hab | hab
    · left
      constructor <;> nlinarith
    · right
      constructor <;> nlinarith
  refine ⟨fun u => F (a + Real.smoothTransition u * (b - a)), fun i => ?_, ?_, ?_⟩
  · have h : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        fun p : ℝ × ℝ => (a + Real.smoothTransition p.1 * (b - a), p.2) :=
      ((contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)).contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd
    exact (hF i).comp_contMDiff h fun p => ⟨hmem p.1, Set.mem_univ _⟩
  · simp [Real.smoothTransition.zero]
  · simp [Real.smoothTransition.one]

/-- Isotopic links have isotopic sublinks. -/
theorem IsotopicB.sublink {m : ℕ} {L L' : Link I M n} (h : L.IsotopicB L') (f : Fin m ↪ Fin n) :
    (L.sublink f).IsotopicB (L'.sublink f) := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  exact ⟨fun u => (F u).sublink f, IsSmoothFamily.sublink hF f, rfl, rfl⟩

/-- Isotopic links have isotopic components. -/
theorem IsotopicB.component {L L' : Link I M n} (h : L.IsotopicB L') (i : Fin n) :
    (L.component i).IsotopicB (L'.component i) := h.sublink _

/-- Isotopic links stay isotopic after the same relabelling of their components. -/
theorem IsotopicB.reindex {L L' : Link I M n} (h : L.IsotopicB L') (σ : Equiv.Perm (Fin n)) :
    (L.reindex σ).IsotopicB (L'.reindex σ) := h.sublink _

/-- Isotopic links stay isotopic after reversal of the same components. -/
theorem IsotopicB.reorient {L L' : Link I M n} (h : L.IsotopicB L') (ε : Fin n → Bool) :
    (L.reorient ε).IsotopicB (L'.reorient ε) := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  exact ⟨fun u => (F u).reorient ε, IsSmoothFamily.reorient hF ε, rfl, rfl⟩

/-- The reverses of isotopic links are isotopic. -/
theorem IsotopicB.reverse {L L' : Link I M n} (h : L.IsotopicB L') :
    L.reverse.IsotopicB L'.reverse := h.reorient _

/-- Any two links without components are equal, hence isotopic. -/
theorem isotopic_of_zero (L L' : Link I M 0) : L.IsotopicB L' :=
  IsotopicB.of_eq (Link.ext fun i => i.elim0)

/-! ### Equivalence of oriented links -/

/-- Isotopic links are equivalent as oriented links. -/
theorem IsotopicB.equivalent {L L' : Link I M n} (h : L.IsotopicB L') : L.Equivalent L' :=
  ⟨1, h⟩

/-- Equivalence of oriented links is reflexive. -/
theorem Equivalent.refl (L : Link I M n) : L.Equivalent L := (IsotopicB.refl L).equivalent

/-- A link is equivalent, as an oriented link, to each of its relabellings. -/
theorem equivalent_reindex (L : Link I M n) (σ : Equiv.Perm (Fin n)) :
    L.Equivalent (L.reindex σ) := ⟨σ, IsotopicB.refl _⟩

/-- Equivalence of oriented links is symmetric. -/
theorem Equivalent.symm {L L' : Link I M n} (h : L.Equivalent L') : L'.Equivalent L := by
  obtain ⟨σ, h⟩ := h
  refine ⟨σ⁻¹, ?_⟩
  have h' := (h.reindex σ⁻¹).symm
  rwa [reindex_reindex, mul_inv_cancel, reindex_one] at h'

/-- Equivalence of oriented links is transitive. -/
theorem Equivalent.trans {L L' L'' : Link I M n} (h : L.Equivalent L') (h' : L'.Equivalent L'') :
    L.Equivalent L'' := by
  obtain ⟨σ, h⟩ := h
  obtain ⟨τ, h'⟩ := h'
  refine ⟨σ * τ, ?_⟩
  rw [← reindex_reindex]
  exact (h.reindex τ).trans h'

/-- Equivalence of oriented links is an equivalence relation. -/
theorem equivalent_equivalence : Equivalence (Equivalent (I := I) (M := M) (n := n)) :=
  ⟨Equivalent.refl, Equivalent.symm, Equivalent.trans⟩

/-- For knots, equivalence as oriented links is isotopy: one component cannot be relabelled. -/
theorem equivalent_iff_isotopic {K K' : Link I M 1} : K.Equivalent K' ↔ K.IsotopicB K' := by
  refine ⟨?_, IsotopicB.equivalent⟩
  rintro ⟨σ, h⟩
  have hσ : σ = 1 := Subsingleton.elim _ _
  rwa [hσ, reindex_one] at h

/-! ### Equivalence of unoriented links -/

/-- Links equivalent as oriented links are equivalent as unoriented links. -/
theorem Equivalent.unorientedEquivalent {L L' : Link I M n} (h : L.Equivalent L') :
    L.UnorientedEquivalent L' := by
  obtain ⟨σ, h⟩ := h
  exact ⟨σ, fun _ => false, by rwa [reorient_false]⟩

/-- Equivalence of unoriented links is reflexive. -/
theorem UnorientedEquivalent.refl (L : Link I M n) : L.UnorientedEquivalent L :=
  (Equivalent.refl L).unorientedEquivalent

/-- A link is equivalent, as an unoriented link, to the link with some components reversed. -/
theorem unorientedEquivalent_reorient (L : Link I M n) (ε : Fin n → Bool) :
    L.UnorientedEquivalent (L.reorient ε) := ⟨1, ε, IsotopicB.refl _⟩

/-- A link is equivalent, as an unoriented link, to its reverse. -/
theorem unorientedEquivalent_reverse (L : Link I M n) : L.UnorientedEquivalent L.reverse :=
  unorientedEquivalent_reorient L _

/-- Equivalence of unoriented links is symmetric. -/
theorem UnorientedEquivalent.symm {L L' : Link I M n} (h : L.UnorientedEquivalent L') :
    L'.UnorientedEquivalent L := by
  obtain ⟨σ, ε, h⟩ := h
  refine ⟨σ⁻¹, fun i => ε (σ⁻¹ i), ?_⟩
  have h' := ((h.reorient ε).reindex σ⁻¹).symm
  rw [reorient_reorient_self, reindex_reindex, mul_inv_cancel, reindex_one] at h'
  have h2 : (L'.reindex σ⁻¹).reorient (fun i => ε (σ⁻¹ i)) = (L'.reorient ε).reindex σ⁻¹ := by
    ext i t
    simp
  rw [h2]
  exact h'

/-- Equivalence of unoriented links is transitive. -/
theorem UnorientedEquivalent.trans {L L' L'' : Link I M n} (h : L.UnorientedEquivalent L')
    (h' : L'.UnorientedEquivalent L'') : L.UnorientedEquivalent L'' := by
  obtain ⟨σ, ε, h⟩ := h
  obtain ⟨τ, ε', h'⟩ := h'
  refine ⟨σ * τ, fun i => xor (ε (τ i)) (ε' i), ?_⟩
  have h1 := ((h.reindex τ).reorient ε').trans h'
  have h2 : ((L.reindex (σ * τ)).reorient fun i => xor (ε (τ i)) (ε' i)) =
      (((L.reindex σ).reorient ε).reindex τ).reorient ε' := by
    ext i t
    simp only [reorient_apply, reindex_apply, Equiv.Perm.coe_mul, Function.comp_apply]
    cases ε (τ i) <;> cases ε' i <;> simp [flip]
  rw [h2]
  exact h1

/-- Equivalence of unoriented links is an equivalence relation. -/
theorem unorientedEquivalent_equivalence :
    Equivalence (UnorientedEquivalent (I := I) (M := M) (n := n)) :=
  ⟨UnorientedEquivalent.refl, UnorientedEquivalent.symm, UnorientedEquivalent.trans⟩

/-- For knots, equivalence as unoriented links is isotopy to the knot or to its reverse. -/
theorem unorientedEquivalent_iff {K K' : Link I M 1} :
    K.UnorientedEquivalent K' ↔ K.IsotopicB K' ∨ K.reverse.IsotopicB K' := by
  constructor
  · rintro ⟨σ, ε, h⟩
    have hσ : σ = 1 := Subsingleton.elim _ _
    rw [hσ, reindex_one] at h
    cases hε : ε 0
    · left
      have : ε = fun _ => false := by
        funext i
        rw [Subsingleton.elim i 0, hε]
      rwa [this, reorient_false] at h
    · right
      have : ε = fun _ => true := by
        funext i
        rw [Subsingleton.elim i 0, hε]
      rwa [this] at h
  · rintro (h | h)
    · exact h.equivalent.unorientedEquivalent
    · exact (unorientedEquivalent_reverse K).trans h.equivalent.unorientedEquivalent

/-! ### Images of links under maps of the ambient manifold -/

section Map

variable [IsManifold I' ∞ M'] [T2Space M']

/-- The images of a smooth family of links under a smooth injective immersion form a smooth
family. -/
theorem IsSmoothFamily.map {F : ℝ → Link I M n} (hF : IsSmoothFamily F) (f : M → M')
    (hf : ContMDiff I I' ∞ f) (hinj : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv I I' f x)) :
    IsSmoothFamily fun u => (F u).map f hf hinj hd := fun i => hf.comp (hF i)

/-- The images of isotopic links under a smooth injective immersion are isotopic. -/
theorem IsotopicB.map {L L' : Link I M n} (h : L.IsotopicB L') (f : M → M')
    (hf : ContMDiff I I' ∞ f) (hinj : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv I I' f x)) :
    (L.map f hf hinj hd).IsotopicB (L'.map f hf hinj hd) := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  exact ⟨fun u => (F u).map f hf hinj hd, IsSmoothFamily.map hF f hf hinj hd, rfl, rfl⟩

/-- The image of a relabelled link is the relabelled image. -/
theorem map_reindex (L : Link I M n) (f : M → M') (hf : ContMDiff I I' ∞ f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv I I' f x))
    (σ : Equiv.Perm (Fin n)) : (L.reindex σ).map f hf hinj hd = (L.map f hf hinj hd).reindex σ :=
  rfl

/-- A smooth injective immersion carries equivalent oriented links to equivalent oriented
links. -/
theorem Equivalent.map {L L' : Link I M n} (h : L.Equivalent L') (f : M → M')
    (hf : ContMDiff I I' ∞ f) (hinj : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv I I' f x)) :
    (L.map f hf hinj hd).Equivalent (L'.map f hf hinj hd) := by
  obtain ⟨σ, h⟩ := h
  exact ⟨σ, h.map f hf hinj hd⟩

/-- A smooth injective immersion carries equivalent unoriented links to equivalent unoriented
links. -/
theorem UnorientedEquivalent.map {L L' : Link I M n} (h : L.UnorientedEquivalent L') (f : M → M')
    (hf : ContMDiff I I' ∞ f) (hinj : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv I I' f x)) :
    (L.map f hf hinj hd).UnorientedEquivalent (L'.map f hf hinj hd) := by
  obtain ⟨σ, ε, h⟩ := h
  exact ⟨σ, ε, h.map f hf hinj hd⟩

/-- The image of a link under a diffeomorphism of the ambient manifold onto another manifold. -/
noncomputable def mapDiffeo (L : Link I M n) (Φ : M ≃ₘ^∞⟮I, I'⟯ M') : Link I' M' n :=
  L.map Φ Φ.contMDiff Φ.injective fun x =>
    (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective

/-- The components of the image of a link under a diffeomorphism. -/
@[simp] theorem mapDiffeo_apply (L : Link I M n) (Φ : M ≃ₘ^∞⟮I, I'⟯ M') (i : Fin n) (t : ℝ) :
    L.mapDiffeo Φ i t = Φ (L i t) := rfl

/-- The image of the link `L` under a diffeomorphism `Φ` is the image under `Φ` of the image
of `L`. -/
theorem carrier_mapDiffeo (L : Link I M n) (Φ : M ≃ₘ^∞⟮I, I'⟯ M') :
    (L.mapDiffeo Φ).carrier = Φ '' L.carrier := carrier_map L _ _ _ _

/-- A diffeomorphism of the ambient manifolds carries isotopic links to isotopic links. -/
theorem IsotopicB.mapDiffeo {L L' : Link I M n} (h : L.IsotopicB L') (Φ : M ≃ₘ^∞⟮I, I'⟯ M') :
    (L.mapDiffeo Φ).IsotopicB (L'.mapDiffeo Φ) := h.map _ _ _ _

/-- Mapping a link by a diffeomorphism and then by its inverse gives the link back. -/
@[simp] theorem mapDiffeo_mapDiffeo_symm [IsManifold I ∞ M] [T2Space M] (L : Link I M n)
    (Φ : M ≃ₘ^∞⟮I, I'⟯ M') :
    (L.mapDiffeo Φ).mapDiffeo Φ.symm = L := by
  ext i t
  simp

end Map

end Link

end Knot
