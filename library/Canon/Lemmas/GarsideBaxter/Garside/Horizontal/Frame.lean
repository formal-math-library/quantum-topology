import Canon.Lemmas.GarsideBaxter.AffineKPiOne.Complement
import Canon.Lemmas.GarsideBaxter.Artin.Affine.EllipticSubspace
import Canon.Lemmas.GarsideBaxter.Artin.Affine.VerticalOrbit
import Canon.Lemmas.GarsideBaxter.Artin.Elliptic
import Canon.Lemmas.GarsideBaxter.Garside.Horizontal.Arc

/-!
# Horizontal elements of the interval below an affine Coxeter element

Let `c` be the product of an ordering `l` of the indices of an irreducible affine matrix. An
element of `[1, c]` is *horizontal* when `E δ` vanishes on its subspace. A coordinate of a
rotation then vanishes on the subspace, and the subspace on which one vanishes is that of a
coatom. So a triangular list of horizontal roots with a common vanishing coordinate is a shortest
word of a horizontal element.

* `GarsideBaxter.IsHorizontalElement`: the horizontal elements.
* `GarsideBaxter.exists_coordAt_eq_zero_of_not_isHorizontalElement`,
  `GarsideBaxter.IsHorizontalElement.exists_coordAt_eq_zero`: the vanishing coordinate.
* `GarsideBaxter.isHorizontalElement_rootProd`: products of triangular horizontal lists.
* `GarsideBaxter.isHorizontalElement_mul_iff`, `GarsideBaxter.isHorizontalElement_conj_iff`,
  `GarsideBaxter.IsHorizontalElement.not_complement`: closure properties.
-/

namespace GarsideBaxter

open Module Submodule

variable {B : Type*} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (l : List B)

/-- An element of the interval on whose subspace `E δ` vanishes. -/
def IsHorizontalElement (u : M.Group) : Prop :=
  u ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) ∧
    intervalSpace M u ≤ LinearMap.ker (eulerForm M l (nullVector M))

variable {M}

/-- The subspace of a conjugate is the image of the subspace. -/
theorem intervalSpace_conj (g u : M.Group) :
    intervalSpace M (g * u * g⁻¹) = (intervalSpace M u).map (M.titsRepresentation g) := by
  have hlen : ∀ β, IsRoot M β →
      reflectionLength M.toCoxeterSystem
          (reflectionOf M (M.titsRepresentation g β) * (g * u * g⁻¹)) =
        reflectionLength M.toCoxeterSystem (reflectionOf M β * u) := fun β hβ => by
    rw [reflectionOf_titsRepresentation hβ, ← reflectionLength_conj _ g (reflectionOf M β * u)]
    congr 1
    group
  rw [intervalSpace, intervalSpace, map_span]
  refine congrArg _ (Set.ext fun α => ⟨fun hα => ?_, ?_⟩)
  · refine ⟨M.titsRepresentation g⁻¹ α, ⟨hα.1.apply _, ?_⟩, M.titsRepresentation.self_inv_apply g α⟩
    rw [← hlen _ (hα.1.apply _), Representation.self_inv_apply, ← reflectionLength_conj _ g u]
    exact hα.2
  · rintro ⟨β, ⟨hβ, hlt⟩, rfl⟩
    exact ⟨hβ.apply g, by rwa [hlen β hβ, reflectionLength_conj]⟩

variable {l} (hl : l.Nodup) (hmem : ∀ b, b ∈ l)

include hl hmem in
/-- The Euler form of a translated projective root is minus a coordinate of a rotation. -/
theorem eulerForm_orbitRoot (m : ℤ) (s : B) (x : B → ℝ) :
    eulerForm M l (orbitRoot M l m s) x = -coordAt M l (-m - 1) s x := by
  have h := eulerForm_coxeter_right M hl hmem (projectiveRoot M l s)
    (M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ (-m - 1)) x)
  rw [← End.mul_apply, ← map_mul, ← zpow_one_add, eulerForm_projectiveRoot M hl hmem,
    ← eulerForm_coxeter_zpow hl hmem m, ← End.mul_apply (M.titsRepresentation _), ← map_mul,
    ← zpow_add, show m + (1 + (-m - 1)) = 0 by ring, zpow_zero, map_one, End.one_apply] at h
  exact h

/-- A coordinate of a rotation at `δ`. -/
theorem coordAt_nullVector (n : ℤ) (s : B) : coordAt M l n s (nullVector M) = nullVector M s := by
  simp [coordAt, titsRepresentation_nullVector]

omit [Fintype B] [DecidableEq B] in
/-- The left factor of an additive product in the interval lies in it. -/
theorem mem_reflectionInterval_left {a b w : M.Group}
    (hab : a * b ∈ reflectionInterval M.toCoxeterSystem w)
    (h : reflectionLength M.toCoxeterSystem a + reflectionLength M.toCoxeterSystem b =
      reflectionLength M.toCoxeterSystem (a * b)) :
    a ∈ reflectionInterval M.toCoxeterSystem w :=
  mem_reflectionInterval_of_le (v := a * b) (by simpa using h) hab

omit [Fintype B] [DecidableEq B] in
/-- The right factor of an additive product in the interval lies in it. -/
theorem mem_reflectionInterval_right {a b w : M.Group}
    (hab : a * b ∈ reflectionInterval M.toCoxeterSystem w)
    (h : reflectionLength M.toCoxeterSystem a + reflectionLength M.toCoxeterSystem b =
      reflectionLength M.toCoxeterSystem (a * b)) :
    b ∈ reflectionInterval M.toCoxeterSystem w :=
  mem_reflectionInterval_of_mul M.toCoxeterSystem (a := a) (b := b) (c := 1) (by simpa using hab)
    (by simp [h])

variable (hker : finrank ℝ (LinearMap.ker (cartanForm M)) ≤ 1)

include hl hmem hker in
/-- A shortest word of an element of the interval is triangular. -/
theorem pairwise_of_mem {u : M.Group}
    (hu : u ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l))
    {as : List (B → ℝ)} (has : ∀ a ∈ as, IsRoot M a) (hp : rootProd M as = u)
    (hla : as.length = reflectionLength M.toCoxeterSystem u) :
    as.Pairwise fun a b => eulerForm M l b a = 0 := by
  obtain ⟨bs, hbs, hlb, hq⟩ := exists_minimal_rootList (u⁻¹ * M.toCoxeterSystem.wordProd l)
  exact (List.pairwise_append.1 (pairwise_append_of_mem hl hmem hker hu has
    (fun b hb => (hbs b hb).1) hp hq hla hlb).1).1

include hl hmem hker in
/-- The subspace of an additive product is the sum of those of the factors. -/
theorem intervalSpace_mul {a b : M.Group}
    (hab : a * b ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l))
    (h : reflectionLength M.toCoxeterSystem a + reflectionLength M.toCoxeterSystem b =
      reflectionLength M.toCoxeterSystem (a * b)) :
    intervalSpace M (a * b) = intervalSpace M a ⊔ intervalSpace M b := by
  obtain ⟨as, has, hla, hp⟩ := exists_minimal_rootList a
  obtain ⟨bs, hbs, hlb, hq⟩ := exists_minimal_rootList b
  rw [intervalSpace_eq_span hl hmem hker (mem_reflectionInterval_left hab h)
      (fun x hx => (has x hx).1) hp hla,
    intervalSpace_eq_span hl hmem hker (mem_reflectionInterval_right hab h)
      (fun x hx => (hbs x hx).1) hq hlb,
    intervalSpace_eq_span hl hmem hker hab (as := as ++ bs)
      (fun x hx => (List.mem_append.1 hx).elim (fun hx => (has x hx).1) fun hx => (hbs x hx).1)
      (by rw [rootProd_append, hp, hq]) (by rw [List.length_append, hla, hlb, h]),
    ← span_union]
  congr 1
  ext x
  simp

include hl hmem hker in
/-- In an additive product the right factor is orthogonal to the left one. -/
theorem eulerForm_eq_zero_of_mul {a b : M.Group}
    (hab : a * b ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l))
    (h : reflectionLength M.toCoxeterSystem a + reflectionLength M.toCoxeterSystem b =
      reflectionLength M.toCoxeterSystem (a * b)) {x y : B → ℝ} (hx : x ∈ intervalSpace M a)
    (hy : y ∈ intervalSpace M b) : eulerForm M l y x = 0 := by
  obtain ⟨as, has, hla, hp⟩ := exists_minimal_rootList a
  obtain ⟨bs, hbs, hlb, hq⟩ := exists_minimal_rootList b
  rw [intervalSpace_eq_span hl hmem hker (mem_reflectionInterval_left hab h)
    (fun x hx => (has x hx).1) hp hla] at hx
  rw [intervalSpace_eq_span hl hmem hker (mem_reflectionInterval_right hab h)
    (fun x hx => (hbs x hx).1) hq hlb] at hy
  have htri := (List.pairwise_append.1 (pairwise_of_mem hl hmem hker hab (as := as ++ bs)
    (fun x hx => (List.mem_append.1 hx).elim (fun hx => (has x hx).1) fun hx => (hbs x hx).1)
    (by rw [rootProd_append, hp, hq]) (by rw [List.length_append, hla, hlb, h]))).2.2
  exact Triangular.apply_eq_zero_of_forall_mem (φ := (eulerForm M l).flip x) (fun q hq =>
    Triangular.apply_eq_zero_of_forall_mem (φ := eulerForm M l q) (fun p hp => htri p hp q hq) hx)
    hy

include hl hmem hker in
/-- An additive product is horizontal exactly when both factors are. -/
theorem isHorizontalElement_mul_iff {a b : M.Group}
    (hab : a * b ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l))
    (h : reflectionLength M.toCoxeterSystem a + reflectionLength M.toCoxeterSystem b =
      reflectionLength M.toCoxeterSystem (a * b)) :
    IsHorizontalElement M l (a * b) ↔
      IsHorizontalElement M l a ∧ IsHorizontalElement M l b := by
  simp only [IsHorizontalElement, intervalSpace_mul hl hmem hker hab h, sup_le_iff, hab,
    mem_reflectionInterval_left hab h, mem_reflectionInterval_right hab h, true_and]

omit hl hmem hker in
/-- The identity is horizontal. -/
theorem isHorizontalElement_one : IsHorizontalElement M l 1 :=
  ⟨one_mem_reflectionInterval _ _, span_le.2 fun α hα => absurd hα.2 (by simp)⟩

include hl hmem in
/-- Conjugation by the Coxeter element preserves horizontal elements. -/
theorem isHorizontalElement_conj_iff {u : M.Group}
    (hu : u ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)) :
    IsHorizontalElement M l
        ((M.toCoxeterSystem.wordProd l)⁻¹ * u * M.toCoxeterSystem.wordProd l) ↔
      IsHorizontalElement M l u := by
  set c := M.toCoxeterSystem.wordProd l with hc
  have hmem' : c⁻¹ * u * c ∈ reflectionInterval M.toCoxeterSystem c := by
    have := complement_mem_reflectionInterval (complement_mem_reflectionInterval hu)
    rwa [show (u⁻¹ * c)⁻¹ * c = c⁻¹ * u * c by group] at this
  have hd : ∀ x, eulerForm M l (nullVector M) (M.titsRepresentation c⁻¹ x) =
      eulerForm M l (nullVector M) x := fun x => by
    rw [← zpow_neg_one, hc]
    exact defect_coxeter_zpow hl hmem _ x
  simp only [IsHorizontalElement, ← hc, hmem', hu, true_and]
  rw [show c⁻¹ * u * c = c⁻¹ * u * c⁻¹⁻¹ by rw [inv_inv], intervalSpace_conj, map_le_iff_le_comap,
    show (LinearMap.ker (eulerForm M l (nullVector M))).comap (M.titsRepresentation c⁻¹) =
      LinearMap.ker (eulerForm M l (nullVector M)) from
      Submodule.ext fun x => by simp [hd]]

variable (hM : M.IsIrreducibleAffine)

include hl hmem hM in
/-- A horizontal element has, in every shortest word of its complement, a root that is not
horizontal. -/
theorem IsHorizontalElement.exists_defect_ne_zero {u : M.Group} (hu : IsHorizontalElement M l u) :
    ∃ b, IsRoot M b ∧ b ∈ intervalSpace M (u⁻¹ * M.toCoxeterSystem.wordProd l) ∧
      eulerForm M l (nullVector M) b ≠ 0 := by
  have hker := finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM
  obtain ⟨as, has, hla, hp⟩ := exists_minimal_rootList u
  obtain ⟨bs, hbs, hlb, hq⟩ := exists_minimal_rootList (u⁻¹ * M.toCoxeterSystem.wordProd l)
  have has' : ∀ a ∈ as, IsRoot M a := fun a ha => (has a ha).1
  have hbs' : ∀ b ∈ bs, IsRoot M b := fun b hb => (hbs b hb).1
  obtain ⟨-, hspan⟩ := pairwise_append_of_mem hl hmem hker hu.1 has' hbs' hp hq hla hlb
  by_contra! hcon
  obtain ⟨s⟩ := hM.1.nonempty
  have h : eulerForm M l (nullVector M) (projectiveRoot M l s) = 0 :=
    Triangular.apply_eq_zero_of_forall_mem (φ := eulerForm M l (nullVector M)) (fun a ha => by
      rcases List.mem_append.1 ha with ha | ha
      · exact hu.2 (intervalSpace_eq_span hl hmem hker hu.1 has' hp hla ▸ subset_span ha)
      · exact hcon a (hbs' a ha) (intervalSpace_eq_span hl hmem hker
          (complement_mem_reflectionInterval hu.1) hbs' hq hlb ▸ subset_span ha))
      (hspan.ge mem_top)
  rw [eulerForm_projectiveRoot M hl hmem] at h
  exact (nullVector_pos hM s).ne' h

include hl hmem hM in
/-- The complement of a horizontal element is not horizontal. -/
theorem IsHorizontalElement.not_complement {u : M.Group} (hu : IsHorizontalElement M l u) :
    ¬IsHorizontalElement M l (u⁻¹ * M.toCoxeterSystem.wordProd l) := fun h => by
  obtain ⟨b, -, hb, hd⟩ := hu.exists_defect_ne_zero hl hmem hM
  exact hd (h.2 hb)

include hl hmem hM in
/-- If the complement of an element of the interval is not horizontal, a coordinate of a rotation
vanishes on the subspace of the element. -/
theorem exists_coordAt_eq_zero_of_not_isHorizontalElement {u : M.Group}
    (hu : u ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l))
    (h : ¬IsHorizontalElement M l (u⁻¹ * M.toCoxeterSystem.wordProd l)) :
    ∃ (n : ℤ) (s : B), ∀ x ∈ intervalSpace M u, coordAt M l n s x = 0 := by
  have hker := finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM
  have hv := complement_mem_reflectionInterval hu
  obtain ⟨bs, hbs, hlb, hq⟩ := exists_minimal_rootList (u⁻¹ * M.toCoxeterSystem.wordProd l)
  have hs := intervalSpace_eq_span hl hmem hker hv (fun b hb => (hbs b hb).1) hq hlb
  obtain ⟨b, hb, hd⟩ : ∃ b ∈ bs, eulerForm M l (nullVector M) b ≠ 0 := by
    by_contra! hcon
    exact h ⟨hv, hs ▸ span_le.2 fun b hb => LinearMap.mem_ker.2 (hcon b hb)⟩
  have hbu : b ∈ intervalSpace M (u⁻¹ * M.toCoxeterSystem.wordProd l) := hs ▸ subset_span hb
  obtain ⟨b', hb', hd', hbc'⟩ : ∃ b', IsRoot M b' ∧ 0 < eulerForm M l (nullVector M) b' ∧
      b' ∈ intervalSpace M (u⁻¹ * M.toCoxeterSystem.wordProd l) := by
    rcases hd.lt_or_gt with h | h
    · exact ⟨-b, (hbs b hb).1.neg, by simpa using h, neg_mem hbu⟩
    · exact ⟨b, (hbs b hb).1, h, hbu⟩
  obtain ⟨m, s, rfl⟩ := exists_orbitRoot_eq hM hl hmem hb' hd'
  refine ⟨-m - 1, s, fun x hx => neg_eq_zero.1 ?_⟩
  rw [← eulerForm_orbitRoot hl hmem]
  exact (mem_intervalSpace_iff hl hmem hker hu).1 hx _ hbc'

include hl hmem hM in
/-- A coordinate of a rotation vanishes on the subspace of a horizontal element. -/
theorem IsHorizontalElement.exists_coordAt_eq_zero {u : M.Group}
    (hu : IsHorizontalElement M l u) :
    ∃ (n : ℤ) (s : B), ∀ x ∈ intervalSpace M u, coordAt M l n s x = 0 :=
  exists_coordAt_eq_zero_of_not_isHorizontalElement hl hmem hM hu.1
    (hu.not_complement hl hmem hM)

include hl hmem hker in
/-- The kernel of a coordinate of a rotation is the subspace of an element of the interval. -/
theorem exists_intervalSpace_eq_ker (n : ℤ) (s : B) :
    ∃ v ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l),
      intervalSpace M v = LinearMap.ker (coordAt M l n s) := by
  set c := M.toCoxeterSystem.wordProd l with hc
  set γ := orbitRoot M l (-n - 1) s with hγ
  set r := reflectionOf M γ with hr
  have hγr := isRoot_orbitRoot M l (-n - 1) s
  have hr' : r = c ^ (-n - 1) * windowReflection M l s * (c ^ (-n - 1))⁻¹ :=
    reflectionOf_titsRepresentation (isRoot_projectiveRoot M l s) _
  have hinv : r⁻¹ = r := inv_eq_of_mul_eq_one_left (reflectionOf_mul_self hγr)
  have hcr : reflectionLength M.toCoxeterSystem (c * r) + 1 = Fintype.card B := by
    rw [hr', ← mul_assoc, ← mul_assoc, (Commute.self_zpow c (-n - 1)).eq, mul_assoc _ c,
      reflectionLength_conj,
      ← reflectionLength_conj _ (windowReflection M l s) (c * windowReflection M l s),
      ← mul_assoc, mul_inv_cancel_right, windowReflection_mul_wordProd hmem,
      reflectionLength_wordProd_erase hl hmem hker]
  have h1 : reflectionLength M.toCoxeterSystem r = 1 :=
    reflectionLength_of_isReflection (isReflection_reflectionOf hγr)
  have hv : c * r ∈ reflectionInterval M.toCoxeterSystem c := by
    rw [mem_reflectionInterval, show (c * r)⁻¹ * c = r by rw [mul_inv_rev, inv_mul_cancel_right,
      hinv], h1, hcr, hc, reflectionLength_coxeter hl hmem hker]
  refine ⟨c * r, hv, Submodule.ext fun x => ?_⟩
  have hcomp := complement_mem_reflectionInterval hv
  rw [mem_intervalSpace_iff hl hmem hker hv, intervalSpace_eq_span hl hmem hker hcomp (as := [γ])
    (by simpa using hγr) (by simp [mul_inv_rev, hinv, ← hr])
    (by simp [mul_inv_rev, hinv, h1])]
  have hE : eulerForm M l γ x = -coordAt M l n s x := by
    rw [hγ, eulerForm_orbitRoot hl hmem, show -(-n - 1) - 1 = n by ring]
  refine ⟨fun h => ?_, fun h b hb => ?_⟩
  · simpa [hE] using h γ (subset_span (by simp))
  · exact Triangular.apply_eq_zero_of_forall_mem (φ := (eulerForm M l).flip x)
      (fun a ha => by
        obtain rfl : a = γ := by simpa using ha
        simpa [hE] using h) hb

include hl hmem hM in
/-- A triangular list of horizontal roots with a common vanishing coordinate of a rotation is a
shortest word of a horizontal element. -/
theorem isHorizontalElement_rootProd {n : ℤ} {s : B} {as : List (B → ℝ)}
    (has : ∀ a ∈ as, IsRoot M a) (hd : ∀ a ∈ as, eulerForm M l (nullVector M) a = 0)
    (hz : ∀ a ∈ as, coordAt M l n s a = 0)
    (htri : as.Pairwise fun a b => eulerForm M l b a = 0) :
    IsHorizontalElement M l (rootProd M as) ∧
      reflectionLength M.toCoxeterSystem (rootProd M as) = as.length ∧
      intervalSpace M (rootProd M as) = span ℝ {x | x ∈ as} := by
  have hker := finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM
  obtain ⟨v, hv, hspace⟩ := exists_intervalSpace_eq_ker hl hmem hker n s
  have hsum : ∀ x : B → ℝ, ∑ r, x r * coordAt M l n s (Pi.single r 1) = coordAt M l n s x :=
    fun x => by
      conv_rhs => rw [pi_eq_sum_univ' x]
      simp [map_sum]
  have hξ : (fun r => coordAt M l n s (Pi.single r 1)) ∈ interior M.titsCone := by
    refine (mem_interior_titsCone_iff_pos hM).2 ?_
    rw [dotProduct, Finset.sum_congr rfl fun r _ => mul_comm _ _, hsum, coordAt_nullVector]
    exact nullVector_pos hM s
  obtain ⟨h1, h2⟩ := rootProd_le_of_forall_mem hl hmem hker hv hξ
    (fun x hx => by rw [hsum]; exact LinearMap.mem_ker.1 (hspace ▸ hx)) has htri
    fun a ha => hspace ▸ LinearMap.mem_ker.2 (hz a ha)
  have hu := mem_reflectionInterval_of_le h2 hv
  have hs := intervalSpace_eq_span hl hmem hker hu has rfl h1.symm
  exact ⟨⟨hu, hs ▸ span_le.2 fun a ha => LinearMap.mem_ker.2 (hd a ha)⟩, h1, hs⟩

end GarsideBaxter
