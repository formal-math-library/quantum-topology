import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Reflection
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Module
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Triangular bases of a bilinear form and products of reflections

For a symmetric form `A` split as `A x y = E x y + E y x`, the product of the reflections in a
list of vectors `a` with `A a a = 2` that is triangular for `E` (a later vector is `E`-orthogonal
to an earlier one from the left) satisfies `E x (y - P y) = A x y` on the span, and a product
equal to the isometry `c` with `E x (y - c y) = A x y` forces the list to span and to be
triangular.

## Main results

* `GarsideBaxter.Triangular.apply_sub_prod`: `E x (y - P y) = A x y` on the span of a list.
* `GarsideBaxter.Triangular.eq_zero_of_forall_left`, `eq_zero_of_forall_right`: `E` is
  non-degenerate on the span of a list.
* `GarsideBaxter.Triangular.span_eq_top_of_prod_eq`: a list with product `c` spans.
* `GarsideBaxter.Triangular.pairwise_of_prod_eq`: a linearly independent one is triangular.
-/

namespace GarsideBaxter.Triangular

open Module Submodule

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {A E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

/-- The product of the reflections `x ↦ x - A a x • a` along a list of vectors. -/
noncomputable def reflectionProd (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (l : List V) : Module.End ℝ V :=
  (l.map fun a => preReflection a (A a)).prod

/-- The product along the empty list is the identity. -/
theorem reflectionProd_nil : reflectionProd A [] = 1 := rfl

/-- The product along `a :: l` is the reflection in `a` after the product along `l`. -/
theorem reflectionProd_cons_apply (a : V) (l : List V) (y : V) :
    reflectionProd A (a :: l) y =
      reflectionProd A l y - A a (reflectionProd A l y) • a := by
  simp [reflectionProd, preReflection_apply]

/-- The product of reflections moves every vector inside the span of the list. -/
theorem sub_prod_mem_span (l : List V) (y : V) :
    y - reflectionProd A l y ∈ span ℝ {x | x ∈ l} := by
  induction l with
  | nil => simp [reflectionProd_nil]
  | cons a l ih =>
    rw [reflectionProd_cons_apply, ← sub_add]
    exact add_mem (span_mono (fun x hx => List.mem_cons_of_mem a hx) ih)
      (smul_mem _ _ (subset_span List.mem_cons_self))

/-- A vector of norm two has `E a a = 1`. -/
theorem apply_self (hE : ∀ x y, E x y + E y x = A x y) {a : V} (ha : A a a = 2) :
    E a a = 1 := by
  linarith [hE a a]

/-- A functional that vanishes on a list vanishes on its span. -/
theorem apply_eq_zero_of_forall_mem {φ : V →ₗ[ℝ] ℝ} {s : Set V} (h : ∀ a ∈ s, φ a = 0) {x : V}
    (hx : x ∈ span ℝ s) : φ x = 0 :=
  LinearMap.mem_ker.1 (span_le.2 (fun a ha => LinearMap.mem_ker.2 (h a ha)) hx)

/-- On the span of a triangular list the product `P` of reflections satisfies
`E x (y - P y) = A x y`. -/
theorem apply_sub_prod (hE : ∀ x y, E x y + E y x = A x y) {l : List V}
    (hl : ∀ a ∈ l, A a a = 2) (htri : l.Pairwise fun a b => E b a = 0) {x : V}
    (hx : x ∈ span ℝ {x | x ∈ l}) (y : V) :
    E x (y - reflectionProd A l y) = A x y := by
  induction l generalizing x with
  | nil =>
    have : x = 0 := by simpa using hx
    simp [this]
  | cons a l ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.1 htri
    have ih' := fun {z : V} (hz : z ∈ span ℝ {z | z ∈ l}) =>
      ih (fun b hb => hl b (List.mem_cons_of_mem a hb)) htail hz
    refine sub_eq_zero.1 (apply_eq_zero_of_forall_mem
      (φ := E.flip (y - reflectionProd A (a :: l) y) - A.flip y) (fun z hz => ?_) hx)
    rw [LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.flip_apply,
      reflectionProd_cons_apply, ← sub_add, map_add, map_smul, smul_eq_mul]
    rcases List.mem_cons.1 hz with rfl | hz
    · have h0 : E (y - reflectionProd A l y) z = 0 :=
        apply_eq_zero_of_forall_mem (φ := E.flip z) (fun b hb => hhead b hb)
          (sub_prod_mem_span l y)
      have h1 := hE z (y - reflectionProd A l y)
      rw [h0, add_zero] at h1
      rw [h1, apply_self hE (hl z List.mem_cons_self), map_sub]
      ring
    · rw [hhead z hz, mul_zero, add_zero, ih' (subset_span hz), sub_self]

/-- A vector in the span of a triangular list that is `E`-orthogonal from the right to the list
is zero. -/
theorem eq_zero_of_forall_left (hE : ∀ x y, E x y + E y x = A x y) {l : List V}
    (hl : ∀ a ∈ l, A a a = 2) (htri : l.Pairwise fun a b => E b a = 0) {x : V}
    (hx : x ∈ span ℝ {x | x ∈ l}) (h : ∀ b ∈ l, E b x = 0) : x = 0 := by
  induction l generalizing x with
  | nil => simpa using hx
  | cons a l ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.1 htri
    have hset : {x | x ∈ a :: l} = insert a {x | x ∈ l} := by ext z; simp
    rw [hset] at hx
    obtain ⟨r, z, hz, rfl⟩ := mem_span_insert.1 hx
    have hz0 : z = 0 := ih (fun b hb => hl b (List.mem_cons_of_mem a hb)) htail hz fun b hb => by
      simpa [hhead b hb] using h b (List.mem_cons_of_mem a hb)
    subst hz0
    have := h a List.mem_cons_self
    simp [apply_self hE (hl a List.mem_cons_self)] at this
    simp [this]

/-- A vector in the span of a triangular list that is `E`-orthogonal from the left to the list
is zero. -/
theorem eq_zero_of_forall_right (hE : ∀ x y, E x y + E y x = A x y) {l : List V}
    (hl : ∀ a ∈ l, A a a = 2) (htri : l.Pairwise fun a b => E b a = 0) {x : V}
    (hx : x ∈ span ℝ {x | x ∈ l}) (h : ∀ b ∈ l, E x b = 0) : x = 0 := by
  refine eq_zero_of_forall_left (A := A) (E := E.flip) (l := l.reverse)
    (fun x y => by simp [add_comm, hE]) (fun a ha => hl a (List.mem_reverse.1 ha))
    (List.pairwise_reverse.2 (htri.imp fun h => h)) (by simpa using hx)
    fun b hb => h b (List.mem_reverse.1 hb)

/-- A triangular list is linearly independent. -/
theorem linearIndependent (hE : ∀ x y, E x y + E y x = A x y) {l : List V}
    (hl : ∀ a ∈ l, A a a = 2) (htri : l.Pairwise fun a b => E b a = 0) :
    LinearIndependent ℝ fun i : Fin l.length => l[i] := by
  induction l with
  | nil =>
    have : IsEmpty (Fin ([] : List V).length) := Fin.isEmpty
    exact linearIndependent_empty_type
  | cons a l ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.1 htri
    have hfun : (fun i : Fin (a :: l).length => (a :: l)[i]) =
        Fin.cons a fun i : Fin l.length => l[i] := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [hfun, linearIndependent_finCons]
    refine ⟨ih (fun b hb => hl b (List.mem_cons_of_mem a hb)) htail, fun ha => ?_⟩
    have hsub : Set.range (fun i : Fin l.length => l[i]) ⊆ {x | x ∈ l} := by
      rintro _ ⟨i, rfl⟩
      exact List.getElem_mem _
    have hmem : a ∈ span ℝ {x | x ∈ l} := span_mono hsub ha
    have h0 : E a a = 0 :=
      apply_eq_zero_of_forall_mem (φ := E.flip a) (fun b hb => hhead b hb) hmem
    rw [apply_self hE (hl a List.mem_cons_self)] at h0
    exact one_ne_zero h0

/-- The span of a triangular list has as dimension the number of its members. -/
theorem finrank_span (hE : ∀ x y, E x y + E y x = A x y) {l : List V}
    (hl : ∀ a ∈ l, A a a = 2) (htri : l.Pairwise fun a b => E b a = 0) :
    finrank ℝ (span ℝ {x | x ∈ l}) = l.length := by
  have hset : Set.range (fun i : Fin l.length => l[i]) = {x | x ∈ l} := by
    ext x
    simp [List.mem_iff_getElem, Fin.exists_iff]
  rw [← hset, finrank_span_eq_card (linearIndependent hE hl htri), Fintype.card_fin]

/-- For a concatenated triangular list that spans, the span of the first part consists of the
vectors that are `E`-orthogonal from the right to the second part. -/
theorem mem_span_left_iff (hE : ∀ x y, E x y + E y x = A x y) {l m : List V}
    (hl : ∀ a ∈ l ++ m, A a a = 2) (htri : (l ++ m).Pairwise fun a b => E b a = 0)
    (hspan : span ℝ {x | x ∈ l ++ m} = ⊤) {x : V} :
    x ∈ span ℝ {x | x ∈ l} ↔ ∀ b ∈ m, E b x = 0 := by
  obtain ⟨-, hm, hlm⟩ := List.pairwise_append.1 htri
  refine ⟨fun hx b hb => apply_eq_zero_of_forall_mem (φ := E b) (fun a ha => hlm a ha b hb) hx,
    fun h => ?_⟩
  have hset : {x | x ∈ l ++ m} = {x | x ∈ l} ∪ {x | x ∈ m} := by ext z; simp
  rw [hset, span_union] at hspan
  obtain ⟨s, hs, t, ht, rfl⟩ := mem_sup.1 (hspan.ge (mem_top : x ∈ ⊤))
  have ht0 : t = 0 := eq_zero_of_forall_left hE (fun a ha => hl a (List.mem_append_right l ha)) hm
    ht fun b hb => by
      have hs0 : E b s = 0 :=
        apply_eq_zero_of_forall_mem (φ := E b) (fun a ha => hlm a ha b hb) hs
      simpa [hs0] using h b hb
  simpa [ht0] using hs

section Finite

variable [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- The fixed space of `c` is the radical of `A`. -/
theorem ker_one_sub_eq (hnd : ∀ z, (∀ x, E x z = 0) → z = 0) {c : Module.End ℝ V}
    (hc : ∀ x y, E x (y - c y) = A x y) (hA : ∀ x y, A x y = A y x) :
    LinearMap.ker (1 - c) = LinearMap.ker A := by
  refine Submodule.ext fun z => ⟨fun hz => LinearMap.ext fun x => ?_, fun hz => ?_⟩
  · rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply] at hz
    rw [hA, ← hc, hz, map_zero, LinearMap.zero_apply]
  · refine LinearMap.mem_ker.2 (hnd _ fun x => ?_)
    rw [LinearMap.sub_apply, Module.End.one_apply, hc, hA, LinearMap.mem_ker.1 hz]
    rfl

/-- If the radical of `A` is at most a line, a list of vectors whose product of reflections is
`c` spans `V`. -/
theorem span_eq_top_of_prod_eq (hE : ∀ x y, E x y + E y x = A x y)
    (hnd : ∀ z, (∀ x, E x z = 0) → z = 0) {c : Module.End ℝ V}
    (hc : ∀ x y, E x (y - c y) = A x y) (hker : finrank ℝ (LinearMap.ker A) ≤ 1)
    {l : List V} (hprod : reflectionProd A l = c) : span ℝ {x | x ∈ l} = ⊤ := by
  set S : Submodule ℝ V := span ℝ {x | x ∈ l}
  have hA : ∀ x y, A x y = A y x := fun x y => by rw [← hE x y, ← hE y x, add_comm]
  have horth : ∀ z, (∀ s ∈ S, A z s = 0) → A z = 0 := fun z hz => by
    have hfix : ∀ m : List V, (∀ a ∈ m, a ∈ l) → reflectionProd A m z = z := fun m hm => by
      induction m with
      | nil => rfl
      | cons a m ih =>
        rw [reflectionProd_cons_apply, ih fun b hb => hm b (List.mem_cons_of_mem a hb), hA,
          hz a (subset_span (hm a List.mem_cons_self)), zero_smul, sub_zero]
    refine LinearMap.ext fun x => ?_
    rw [hA, ← hc, ← hprod, hfix l fun a ha => ha, sub_self, map_zero, LinearMap.zero_apply]
  by_contra hne
  obtain ⟨φ, hφ, hφS⟩ := S.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
  have hφ0 : ∀ s ∈ S, φ s = 0 := fun s hs =>
    (Submodule.eq_bot_iff _).1 hφS _ (mem_map_of_mem hs)
  -- `φ = E z` for a vector `z` of the radical
  have hinj : Function.Injective E.flip := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun z hz => hnd z fun x => LinearMap.congr_fun hz x
  have hinj' : Function.Injective E := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq).symm).1 hinj
    refine (Module.forall_dual_apply_eq_zero_iff ℝ z).1 fun f => ?_
    obtain ⟨w, rfl⟩ := hsurj f
    exact LinearMap.congr_fun hz w
  obtain ⟨z, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq).symm).1 hinj' φ
  have hzA : A z = 0 := LinearMap.ext fun y => by
    rw [← hc, ← hprod]
    exact hφ0 _ (sub_prod_mem_span l y)
  have hz0 : z ≠ 0 := fun h => hφ (by rw [h, map_zero])
  have hkerA : LinearMap.ker A = span ℝ {z} := by
    refine (eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).2 hzA) ?_).symm
    rwa [finrank_span_singleton hz0]
  have hEzz : E z z = 0 := by
    have := hE z z
    rw [hzA, LinearMap.zero_apply] at this
    linarith
  have hker' : LinearMap.ker (E z) < ⊤ := lt_top_iff_ne_top.2 fun h =>
    hφ (LinearMap.ext fun x => LinearMap.mem_ker.1 (h ▸ mem_top))
  have hSle : S ≤ LinearMap.ker (E z) := fun s hs => hφ0 s hs
  -- the map `V → Dual S` has kernel the radical
  let f : V →ₗ[ℝ] Module.Dual ℝ S := S.subtype.dualMap ∘ₗ A
  have hfker : LinearMap.ker f = LinearMap.ker A := by
    refine Submodule.ext fun w => ⟨fun hw => horth w fun s hs => ?_, fun hw => ?_⟩
    · exact LinearMap.congr_fun hw ⟨s, hs⟩
    · simp [f, LinearMap.mem_ker.1 hw]
  have h1 := f.finrank_range_add_finrank_ker
  rw [hfker, hkerA, finrank_span_singleton hz0] at h1
  have h2 := Submodule.finrank_lt hker'.ne
  have h3 := Submodule.finrank_mono hSle
  have h4 := Subspace.dual_finrank_eq (K := ℝ) (V := S)
  have h5 := Submodule.finrank_le (LinearMap.range f)
  have hSeq : S = LinearMap.ker (E z) := eq_of_le_of_finrank_le hSle (by omega)
  -- `z` lies in `S`, so the range of `f` kills a non-zero vector of `S`
  have hzS : z ∈ S := hSeq ▸ hEzz
  have h6 : LinearMap.range f ≤ (span ℝ {(⟨z, hzS⟩ : S)}).dualAnnihilator := by
    rintro _ ⟨w, rfl⟩
    refine (mem_dualAnnihilator _).2 fun s hs => ?_
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 hs
    simp [f, hA w z, hzA]
  have h7 := Submodule.finrank_mono h6
  have h8 := Subspace.finrank_add_finrank_dualAnnihilator_eq
    (K := ℝ) (V := S) (span ℝ {(⟨z, hzS⟩ : S)})
  rw [finrank_span_singleton (show (⟨z, hzS⟩ : S) ≠ 0 from fun h =>
    hz0 (congrArg Subtype.val h))] at h8
  omega

/-- If the radical of `A` is at most a line, a basis of vectors whose product of reflections is
`c` is triangular. -/
theorem pairwise_of_prod_eq (hE : ∀ x y, E x y + E y x = A x y)
    (hnd : ∀ z, (∀ x, E x z = 0) → z = 0) {c : Module.End ℝ V}
    (hc : ∀ x y, E x (y - c y) = A x y) (hker : finrank ℝ (LinearMap.ker A) ≤ 1)
    {l : List V} (hl : ∀ a ∈ l, A a a = 2) (hlen : l.length = finrank ℝ V)
    (hprod : reflectionProd A l = c) : l.Pairwise fun a b => E b a = 0 := by
  have hA : ∀ x y, A x y = A y x := fun x y => by rw [← hE x y, ← hE y x, add_comm]
  have hspan := span_eq_top_of_prod_eq hE hnd hc hker hprod
  have hrange : Set.range (fun i : Fin l.length => l[i]) = {x | x ∈ l} := by
    ext x
    simp [List.mem_iff_getElem, Fin.exists_iff]
  let b : Basis (Fin l.length) ℝ V := basisOfTopLeSpanOfCardEqFinrank (fun i => l[i])
    (by rw [hrange, hspan]) (by simpa using hlen)
  have hb : ∀ i, b i = l[i] := fun i => by simp [b]
  let T : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := b.constr ℝ fun i => b.constr ℝ fun j =>
    if i < j then A (b i) (b j) else if i = j then 1 else 0
  have hT : ∀ i j, T (b i) (b j) =
      if i < j then A (b i) (b j) else if i = j then 1 else 0 := fun i j => by
    simp only [T, Basis.constr_basis]
  have hTE : ∀ x y, T x y + T y x = A x y := by
    have h : T + T.flip = A := LinearMap.ext_basis b b fun i j => by
      simp only [LinearMap.add_apply, LinearMap.flip_apply, hT]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, h.not_gt, h.ne']
      · simp only [lt_irrefl, if_false, if_true]
        rw [hb i]
        erw [hl _ (List.getElem_mem _)]
        norm_num
      · simp [h, h.not_gt, h.ne', hA (b j)]
    intro x y
    exact LinearMap.congr_fun (LinearMap.congr_fun h x) y
  have hTtri : l.Pairwise fun a b => T b a = 0 := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have := hT ⟨j, hj⟩ ⟨i, hi⟩
    rw [hb, hb] at this
    simpa [hij.not_gt, hij.ne', Fin.lt_def, Fin.ext_iff] using this
  have hD : ∀ x y, E x (y - c y) = T x (y - c y) := fun x y => by
    have h := apply_sub_prod hTE hl hTtri (x := x) (hspan ▸ mem_top) y
    rw [hprod] at h
    rw [h, hc]
  have hQ : finrank ℝ (V ⧸ LinearMap.range (1 - c)) ≤ 1 := by
    have h1 := (1 - c).finrank_range_add_finrank_ker
    have h2 := (LinearMap.range (1 - c)).finrank_quotient_add_finrank
    rw [ker_one_sub_eq hnd hc hA] at h1
    omega
  obtain ⟨q, hq⟩ := finrank_le_one_iff.1 hQ
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hsplit : ∀ x, ∃ (r : ℝ) (y : V), x = (y - c y) + r • w := fun x => by
    obtain ⟨r, hr⟩ := hq (Submodule.Quotient.mk x)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hr
    obtain ⟨y, hy⟩ := hr
    refine ⟨r, -y, ?_⟩
    rw [map_neg, LinearMap.sub_apply, Module.End.one_apply] at *
    rw [neg_sub_neg, ← neg_sub y, hy]
    abel
  have hanti : ∀ x y, (E - T) x y = -(E - T) y x := fun x y => by
    simp only [LinearMap.sub_apply]
    linarith [hE x y, hTE x y]
  have hzero : ∀ x y, (E - T) x (y - c y) = 0 := fun x y => by
    simp only [LinearMap.sub_apply]
    linarith [hD x y]
  have hEw : ∀ x, (E - T) x w = 0 := fun x => by
    obtain ⟨r, y, rfl⟩ := hsplit x
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    have := hanti w w
    have := hanti (y - c y) w
    have := hzero w y
    have hw : (E - T) w w = 0 := by linarith
    rw [hw, mul_zero, add_zero]
    linarith
  have hEq : E = T := LinearMap.ext fun x => LinearMap.ext fun y => sub_eq_zero.1 (by
    obtain ⟨r, y', rfl⟩ := hsplit y
    rw [← LinearMap.sub_apply, ← LinearMap.sub_apply, map_add, map_smul, hzero, hEw, smul_zero,
      add_zero])
  exact hEq ▸ hTtri

end Finite

end GarsideBaxter.Triangular
