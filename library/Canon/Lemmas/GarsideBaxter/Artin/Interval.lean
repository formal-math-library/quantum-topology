import Canon.GarsideBaxter.CoxeterInterval
import Canon.Lemmas.GarsideBaxter.Artin.Euler
import Canon.Lemmas.GarsideBaxter.Artin.TriangularProduct

/-!
# The interval below a Coxeter element as subspaces

Let `c` be the product of an ordering `l` of the index set of a Coxeter matrix `M` whose form has
a radical of dimension at most one. The roots of a shortest word for `c` form a triangular basis
for the Euler form of `l`. An element `u` of `[1, c]` has a subspace, the span of the roots of any
shortest word for it, which determines it.

* `GarsideBaxter.reflectionLength_coxeter`: the reflection length of `c`.
* `GarsideBaxter.pairwise_of_rootProd_eq`: shortest words for `c` are triangular.
* `GarsideBaxter.intervalSpace`: the subspace of an element.
* `GarsideBaxter.eq_of_intervalSpace_eq`: it determines the element.
-/

namespace GarsideBaxter

open Module Submodule

variable {B : Type*} (M : CoxeterMatrix B) [Fintype B] [DecidableEq B]

/-- The product of the reflections of a list of roots. -/
noncomputable def rootProd (as : List (B → ℝ)) : M.Group :=
  (as.map (reflectionOf M)).prod

/-- The subspace of an element `u`: the span of the roots whose reflections shorten `u`. -/
noncomputable def intervalSpace (u : M.Group) : Submodule ℝ (B → ℝ) :=
  span ℝ {α | IsRoot M α ∧
    reflectionLength M.toCoxeterSystem (reflectionOf M α * u) <
      reflectionLength M.toCoxeterSystem u}

/-- The product of the empty list. -/
@[simp] theorem rootProd_nil : rootProd M [] = 1 := rfl

/-- The product of a list with a head. -/
@[simp] theorem rootProd_cons (α : B → ℝ) (as : List (B → ℝ)) :
    rootProd M (α :: as) = reflectionOf M α * rootProd M as := rfl

/-- The product of a concatenation. -/
theorem rootProd_append (as bs : List (B → ℝ)) :
    rootProd M (as ++ bs) = rootProd M as * rootProd M bs := by
  simp [rootProd]

variable {M}

/-- The reflection length of a product is at most the number of roots. -/
theorem reflectionLength_rootProd_le {as : List (B → ℝ)} (has : ∀ a ∈ as, IsRoot M a) :
    reflectionLength M.toCoxeterSystem (rootProd M as) ≤ as.length := by
  refine (reflectionLength_prod_le _ (l := as.map (reflectionOf M)) fun t ht => ?_).trans_eq
    (List.length_map _)
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
  exact isReflection_reflectionOf (has a ha)

/-- The roots have square length two for the whole list. -/
theorem cartanForm_self_of_forall_isRoot {as : List (B → ℝ)} (has : ∀ a ∈ as, IsRoot M a) :
    ∀ a ∈ as, cartanForm M a a = 2 := fun a ha => (has a ha).cartanForm_self

/-- The product of the reflections acts by the product of the reflection maps. -/
theorem titsRepresentation_rootProd {as : List (B → ℝ)} (has : ∀ a ∈ as, IsRoot M a) :
    M.titsRepresentation (rootProd M as) = Triangular.reflectionProd (cartanForm M) as := by
  induction as with
  | nil => simp [Triangular.reflectionProd_nil]
  | cons a as ih =>
    rw [rootProd_cons, map_mul, ih fun b hb => has b (List.mem_cons_of_mem a hb),
      titsRepresentation_reflectionOf (has a List.mem_cons_self)]
    rfl

/-- Every element has a shortest word in reflections of positive roots. -/
theorem exists_minimal_rootList (u : M.Group) :
    ∃ as : List (B → ℝ), (∀ a ∈ as, IsRoot M a ∧ 0 ≤ a) ∧
      as.length = reflectionLength M.toCoxeterSystem u ∧ rootProd M as = u := by
  obtain ⟨ts, hlen, hts, rfl⟩ := exists_minimal_reflection_word M.toCoxeterSystem u
  rw [← hlen]
  clear hlen
  induction ts with
  | nil => exact ⟨[], by simp, rfl, by simp⟩
  | cons t ts ih =>
    obtain ⟨as, has, hl, hp⟩ := ih fun x hx => hts x (List.mem_cons_of_mem t hx)
    obtain ⟨a, ha, ha', hat⟩ := isReflection_iff.1 (hts t List.mem_cons_self)
    refine ⟨a :: as, fun b hb => ?_, by simp [hl], by simp [hp, hat]⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨ha, ha'⟩
    · exact has b hb

/-- A member of a list can be split off at the left of its product, leaving one root fewer. -/
theorem reflectionLength_reflectionOf_mul_rootProd {as : List (B → ℝ)}
    (has : ∀ a ∈ as, IsRoot M a) {a : B → ℝ} (ha : a ∈ as) :
    reflectionLength M.toCoxeterSystem (reflectionOf M a * rootProd M as) < as.length := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem ha
  have hr := has a ha
  have hinv : (reflectionOf M a)⁻¹ = reflectionOf M a :=
    inv_eq_of_mul_eq_one_left (reflectionOf_mul_self hr)
  have e : reflectionOf M a * rootProd M (p ++ a :: q) =
      reflectionOf M a * rootProd M p * (reflectionOf M a)⁻¹ * rootProd M q := by
    rw [hinv, rootProd_append, rootProd_cons]
    group
  rw [e]
  refine Nat.lt_of_le_of_lt (reflectionLength_mul_le _ _ _) ?_
  rw [reflectionLength_conj]
  have h1 := reflectionLength_rootProd_le (M := M) (as := p)
    fun b hb => has b (List.mem_append_left _ hb)
  have h2 := reflectionLength_rootProd_le (M := M) (as := q)
    fun b hb => has b (List.mem_append_right _ (List.mem_cons_of_mem a hb))
  simp only [List.length_append, List.length_cons]
  omega

omit [Fintype B] [DecidableEq B] in
/-- A lower element of an element of the interval lies in the interval. -/
theorem mem_reflectionInterval_of_le {u v c : M.Group}
    (huv : reflectionLength M.toCoxeterSystem u + reflectionLength M.toCoxeterSystem (u⁻¹ * v) =
      reflectionLength M.toCoxeterSystem v)
    (hv : v ∈ reflectionInterval M.toCoxeterSystem c) :
    u ∈ reflectionInterval M.toCoxeterSystem c := by
  refine mem_reflectionInterval_of_mul M.toCoxeterSystem (a := 1) (b := u) (c := u⁻¹ * v) ?_ ?_
  · simpa using hv
  · simp [huv]

omit [Fintype B] [DecidableEq B] in
/-- The complement of an element of the interval lies in it. -/
theorem complement_mem_reflectionInterval {u c : M.Group}
    (hu : u ∈ reflectionInterval M.toCoxeterSystem c) :
    u⁻¹ * c ∈ reflectionInterval M.toCoxeterSystem c := by
  refine mem_reflectionInterval_of_mul M.toCoxeterSystem (a := u) (b := u⁻¹ * c) (c := 1) ?_ ?_
  · simp [self_mem_reflectionInterval]
  · simp [(mem_reflectionInterval _).1 hu]

/-- A lower element has a smaller subspace. -/
theorem intervalSpace_le {u v : M.Group}
    (huv : reflectionLength M.toCoxeterSystem u + reflectionLength M.toCoxeterSystem (u⁻¹ * v) =
      reflectionLength M.toCoxeterSystem v) :
    intervalSpace M u ≤ intervalSpace M v := by
  refine span_mono fun α hα => ⟨hα.1, ?_⟩
  obtain ⟨hα, hlt⟩ := hα
  have := reflectionLength_mul_le M.toCoxeterSystem (reflectionOf M α * u) (u⁻¹ * v)
  rw [show reflectionOf M α * u * (u⁻¹ * v) = reflectionOf M α * v by group] at this
  omega

section Coxeter

variable {l : List B} (hl : l.Nodup) (hmem : ∀ b, b ∈ l)
variable (hker : finrank ℝ (LinearMap.ker (cartanForm M)) ≤ 1)

include hl hmem in
/-- An ordering of the index set has as many letters as there are indices. -/
theorem length_eq_card : l.length = Fintype.card B :=
  (Fintype.card_fin _).symm.trans
    (Fintype.card_congr (List.Nodup.getEquivOfForallMemList l hl hmem))

include hl hmem in
/-- The Euler form is non-degenerate. -/
theorem eulerForm_eq_zero_of_forall {z : B → ℝ} (h : ∀ x, eulerForm M l x z = 0) : z = 0 := by
  refine funext fun s => ?_
  set c := M.toCoxeterSystem.wordProd l
  have h1 := eulerForm_coxeter_right M hl hmem z (M.titsRepresentation c⁻¹ (projectiveRoot M l s))
  rw [Representation.self_inv_apply, eulerForm_projectiveRoot M hl hmem, h, neg_zero] at h1
  exact h1

include hl hmem in
/-- The defining identity of the Coxeter element for the Euler form. -/
theorem eulerForm_sub_coxeter (x y : B → ℝ) :
    eulerForm M l x (y - M.titsRepresentation (M.toCoxeterSystem.wordProd l) y) =
      cartanForm M x y := by
  rw [← neg_sub, map_neg, eulerForm_coxeter_sub M hl hmem, neg_neg]

include hl hmem hker in
/-- The roots of a word for the Coxeter element span. -/
theorem span_eq_top_of_rootProd_eq {as : List (B → ℝ)} (has : ∀ a ∈ as, IsRoot M a)
    (hprod : rootProd M as = M.toCoxeterSystem.wordProd l) :
    span ℝ {x | x ∈ as} = ⊤ :=
  Triangular.span_eq_top_of_prod_eq (eulerForm_add_flip M hmem)
    (fun _ h => eulerForm_eq_zero_of_forall hl hmem h) (eulerForm_sub_coxeter hl hmem) hker
    (by rw [← titsRepresentation_rootProd has, hprod])

include hl hmem hker in
/-- A Coxeter element has as reflection length the number of generators. -/
theorem reflectionLength_coxeter :
    reflectionLength M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) = Fintype.card B := by
  refine le_antisymm ?_ ?_
  · rw [← length_eq_card hl hmem, CoxeterSystem.wordProd,
      ← List.length_map (f := M.toCoxeterSystem.simple) (as := l)]
    refine reflectionLength_prod_le _ fun t ht => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ht
    exact M.toCoxeterSystem.isReflection_simple i
  · obtain ⟨as, has, hlen, hprod⟩ := exists_minimal_rootList (M.toCoxeterSystem.wordProd l)
    rw [← hlen, ← Module.finrank_fintype_fun_eq_card ℝ, ← finrank_top ℝ (B → ℝ),
      ← span_eq_top_of_rootProd_eq hl hmem hker (fun a ha => (has a ha).1) hprod,
      show {x | x ∈ as} = ((as.toFinset : Finset (B → ℝ)) : Set (B → ℝ)) by ext; simp]
    exact (finrank_span_finset_le_card _).trans as.toFinset_card_le

include hl hmem hker in
/-- The roots of a shortest word for the Coxeter element are triangular for the Euler form. -/
theorem pairwise_of_rootProd_eq {as : List (B → ℝ)} (has : ∀ a ∈ as, IsRoot M a)
    (hlen : as.length = Fintype.card B) (hprod : rootProd M as = M.toCoxeterSystem.wordProd l) :
    as.Pairwise fun a b => eulerForm M l b a = 0 :=
  Triangular.pairwise_of_prod_eq (eulerForm_add_flip M hmem)
    (fun _ h => eulerForm_eq_zero_of_forall hl hmem h) (eulerForm_sub_coxeter hl hmem) hker
    (cartanForm_self_of_forall_isRoot has)
    (by rw [hlen, Module.finrank_fintype_fun_eq_card])
    (by rw [← titsRepresentation_rootProd has, hprod])

include hl hmem hker in
/-- A shortest word for an element of the interval and one for its complement make a triangular
basis. -/
theorem pairwise_append_of_mem {u : M.Group}
    (hu : u ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l))
    {as bs : List (B → ℝ)} (has : ∀ a ∈ as, IsRoot M a) (hbs : ∀ b ∈ bs, IsRoot M b)
    (hp : rootProd M as = u) (hq : rootProd M bs = u⁻¹ * M.toCoxeterSystem.wordProd l)
    (hla : as.length = reflectionLength M.toCoxeterSystem u)
    (hlb : bs.length =
      reflectionLength M.toCoxeterSystem (u⁻¹ * M.toCoxeterSystem.wordProd l)) :
    (as ++ bs).Pairwise (fun a b => eulerForm M l b a = 0) ∧
      span ℝ {x | x ∈ as ++ bs} = ⊤ := by
  have hroot : ∀ a ∈ as ++ bs, IsRoot M a := fun a ha =>
    (List.mem_append.1 ha).elim (has a) (hbs a)
  have hprod : rootProd M (as ++ bs) = M.toCoxeterSystem.wordProd l := by
    rw [rootProd_append, hp, hq, mul_inv_cancel_left]
  refine ⟨pairwise_of_rootProd_eq hl hmem hker hroot ?_ hprod,
    span_eq_top_of_rootProd_eq hl hmem hker hroot hprod⟩
  rw [List.length_append, hla, hlb, (mem_reflectionInterval _).1 hu,
    reflectionLength_coxeter hl hmem hker]

variable {u v : M.Group}
variable (hu : u ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l))
variable (hv : v ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l))

include hl hmem hker hu in
/-- The subspace of an element is spanned by the roots of every shortest word for it. -/
theorem intervalSpace_eq_span {as : List (B → ℝ)} (has : ∀ a ∈ as, IsRoot M a)
    (hp : rootProd M as = u) (hla : as.length = reflectionLength M.toCoxeterSystem u) :
    intervalSpace M u = span ℝ {x | x ∈ as} := by
  refine le_antisymm (span_le.2 fun α hα => ?_) (span_mono fun a ha => ?_)
  · obtain ⟨hα, hlt⟩ := hα
    obtain ⟨bs, hbs, hlb, hq⟩ :=
      exists_minimal_rootList (u⁻¹ * M.toCoxeterSystem.wordProd l)
    have hbs' : ∀ b ∈ bs, IsRoot M b := fun b hb => (hbs b hb).1
    obtain ⟨cs, hcs, hlc, hr⟩ := exists_minimal_rootList (reflectionOf M α * u)
    have hroot : ∀ a ∈ α :: cs, IsRoot M a := fun a ha => by
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hα
      · exact (hcs a ha).1
    have hp' : rootProd M (α :: cs) = u := by
      rw [rootProd_cons, hr, ← mul_assoc, reflectionOf_mul_self hα, one_mul]
    have hlc' : (α :: cs).length = reflectionLength M.toCoxeterSystem u := by
      have h1 := reflectionLength_rootProd_le hroot
      rw [hp'] at h1
      simp only [List.length_cons] at h1 ⊢
      omega
    obtain ⟨htri, hspan⟩ := pairwise_append_of_mem hl hmem hker hu hroot hbs' hp' hq hlc' hlb
    obtain ⟨htri', hspan'⟩ := pairwise_append_of_mem hl hmem hker hu has hbs' hp hq hla hlb
    have hsq : ∀ {cs : List (B → ℝ)}, (∀ a ∈ cs, IsRoot M a) →
        ∀ a ∈ cs ++ bs, cartanForm M a a = 2 := fun h a ha =>
      ((List.mem_append.1 ha).elim (h a) (hbs' a)).cartanForm_self
    exact (Triangular.mem_span_left_iff (eulerForm_add_flip M hmem) (hsq has) htri' hspan').2
      ((Triangular.mem_span_left_iff (eulerForm_add_flip M hmem) (hsq hroot) htri hspan).1
        (subset_span List.mem_cons_self))
  · refine ⟨has a ha, ?_⟩
    rw [← hla, ← hp]
    exact reflectionLength_reflectionOf_mul_rootProd has ha

include hl hmem hker hu in
/-- The dimension of the subspace of an element is its reflection length. -/
theorem finrank_intervalSpace :
    finrank ℝ (intervalSpace M u) = reflectionLength M.toCoxeterSystem u := by
  obtain ⟨as, has, hla, hp⟩ := exists_minimal_rootList u
  obtain ⟨bs, hbs, hlb, hq⟩ := exists_minimal_rootList (u⁻¹ * M.toCoxeterSystem.wordProd l)
  have has' : ∀ a ∈ as, IsRoot M a := fun a ha => (has a ha).1
  rw [intervalSpace_eq_span hl hmem hker hu has' hp hla,
    Triangular.finrank_span (eulerForm_add_flip M hmem) (cartanForm_self_of_forall_isRoot has')
      (List.pairwise_append.1 (pairwise_append_of_mem hl hmem hker hu has'
        (fun b hb => (hbs b hb).1) hp hq hla hlb).1).1, hla]

include hl hmem hker hu in
/-- An element moves every vector inside its subspace. -/
theorem sub_titsRepresentation_mem_intervalSpace (y : B → ℝ) :
    y - M.titsRepresentation u y ∈ intervalSpace M u := by
  obtain ⟨as, has, hla, hp⟩ := exists_minimal_rootList u
  have has' : ∀ a ∈ as, IsRoot M a := fun a ha => (has a ha).1
  rw [intervalSpace_eq_span hl hmem hker hu has' hp hla, ← hp, titsRepresentation_rootProd has']
  exact Triangular.sub_prod_mem_span as y

include hl hmem hker hu in
/-- On its subspace an element is the Coxeter element of the restricted Euler form. -/
theorem eulerForm_sub_titsRepresentation {x : B → ℝ} (hx : x ∈ intervalSpace M u) (y : B → ℝ) :
    eulerForm M l x (y - M.titsRepresentation u y) = cartanForm M x y := by
  obtain ⟨as, has, hla, hp⟩ := exists_minimal_rootList u
  obtain ⟨bs, hbs, hlb, hq⟩ := exists_minimal_rootList (u⁻¹ * M.toCoxeterSystem.wordProd l)
  have has' : ∀ a ∈ as, IsRoot M a := fun a ha => (has a ha).1
  rw [intervalSpace_eq_span hl hmem hker hu has' hp hla] at hx
  rw [← hp, titsRepresentation_rootProd has']
  exact Triangular.apply_sub_prod (eulerForm_add_flip M hmem)
    (cartanForm_self_of_forall_isRoot has')
    (List.pairwise_append.1 (pairwise_append_of_mem hl hmem hker hu has'
      (fun b hb => (hbs b hb).1) hp hq hla hlb).1).1 hx y

include hl hmem hker hu in
/-- The Euler form is non-degenerate on the subspace of an element. -/
theorem eq_zero_of_mem_intervalSpace {x : B → ℝ} (hx : x ∈ intervalSpace M u)
    (h : ∀ a ∈ intervalSpace M u, eulerForm M l a x = 0) : x = 0 := by
  obtain ⟨as, has, hla, hp⟩ := exists_minimal_rootList u
  obtain ⟨bs, hbs, hlb, hq⟩ := exists_minimal_rootList (u⁻¹ * M.toCoxeterSystem.wordProd l)
  have has' : ∀ a ∈ as, IsRoot M a := fun a ha => (has a ha).1
  rw [intervalSpace_eq_span hl hmem hker hu has' hp hla] at hx h
  exact Triangular.eq_zero_of_forall_left (eulerForm_add_flip M hmem)
    (cartanForm_self_of_forall_isRoot has')
    (List.pairwise_append.1 (pairwise_append_of_mem hl hmem hker hu has'
      (fun b hb => (hbs b hb).1) hp hq hla hlb).1).1 hx fun b hb => h b (subset_span hb)

include hl hmem hker hu hv in
/-- The subspace determines the element of the interval. -/
theorem eq_of_intervalSpace_eq (h : intervalSpace M u = intervalSpace M v) : u = v := by
  refine titsRepresentation_injective M (LinearMap.ext fun y => sub_eq_zero.1 ?_)
  have hmem' : M.titsRepresentation u y - M.titsRepresentation v y ∈ intervalSpace M u := by
    have h1 := sub_titsRepresentation_mem_intervalSpace hl hmem hker hu y
    have h2 := h ▸ sub_titsRepresentation_mem_intervalSpace hl hmem hker hv y
    simpa using sub_mem h2 h1
  refine eq_zero_of_mem_intervalSpace hl hmem hker hu hmem' fun a ha => ?_
  have h1 := eulerForm_sub_titsRepresentation hl hmem hker hu ha y
  have h2 := eulerForm_sub_titsRepresentation hl hmem hker hv (h ▸ ha) y
  rw [map_sub] at h1 h2 ⊢
  linarith

include hl hmem hker hu in
/-- The subspace of an element is the right orthogonal of that of its complement. -/
theorem mem_intervalSpace_iff {x : B → ℝ} :
    x ∈ intervalSpace M u ↔ ∀ b ∈ intervalSpace M (u⁻¹ * M.toCoxeterSystem.wordProd l),
      eulerForm M l b x = 0 := by
  obtain ⟨as, has, hla, hp⟩ := exists_minimal_rootList u
  obtain ⟨bs, hbs, hlb, hq⟩ := exists_minimal_rootList (u⁻¹ * M.toCoxeterSystem.wordProd l)
  have has' : ∀ a ∈ as, IsRoot M a := fun a ha => (has a ha).1
  have hbs' : ∀ b ∈ bs, IsRoot M b := fun b hb => (hbs b hb).1
  obtain ⟨htri, hspan⟩ := pairwise_append_of_mem hl hmem hker hu has' hbs' hp hq hla hlb
  have hu' := complement_mem_reflectionInterval hu
  rw [intervalSpace_eq_span hl hmem hker hu has' hp hla,
    intervalSpace_eq_span hl hmem hker hu' hbs' hq hlb,
    Triangular.mem_span_left_iff (eulerForm_add_flip M hmem)
      (fun a ha => ((List.mem_append.1 ha).elim (has' a) (hbs' a)).cartanForm_self) htri hspan]
  exact ⟨fun h b hb => Triangular.apply_eq_zero_of_forall_mem
    (φ := (eulerForm M l).flip x) h hb, fun h b hb => h b (subset_span hb)⟩

end Coxeter

end GarsideBaxter
