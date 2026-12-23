/-
A triangular complex over a field is homotopy equivalent to one without differential in the blocks.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Module

/-!
# Minimal models of triangular complexes

Let the elements of a finite set be sorted into blocks that are partially ordered, and let the
differential of a complex on the functions on the set go from a block to larger blocks only. Over a
field the complex is homotopy equivalent to one on the cohomology of the blocks, with a differential
that goes to strictly larger blocks, and all maps respect the order. This is the perturbation lemma.

## Main definitions

* `FurtherProofs.SymplecticKhovanov.HasEntries`: the entries of a map of functions on graded sets
  are restricted by a relation of the grades.
* `FurtherProofs.SymplecticKhovanov.shiftPart`: the entries of a map that shift the grades in a
  given way.
* `FurtherProofs.SymplecticKhovanov.IsCohomologyBasis`: a basis of the cohomology of a complex.
* `FurtherProofs.SymplecticKhovanov.IsBlockMap`: a map that goes from every block to larger
  blocks, and its part inside the blocks.

## Main results

* `FurtherProofs.SymplecticKhovanov.exists_splitting`: a complex of vector spaces splits, and the
  splitting respects the grades.
* `FurtherProofs.SymplecticKhovanov.exists_minimalModel`: the minimal model.
-/

namespace FurtherProofs.SymplecticKhovanov

section Perturbation

variable {R A H : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup H] [Module R H]
  {d₀ d h V : Module.End R A} {i : H →ₗ[R] A} {p : A →ₗ[R] H}
  (hd₀ : ∀ v, d₀ (d₀ v) = 0) (hd : ∀ v, d (d v) = 0) (hh : ∀ v, h (h v) = 0)
  (hpi : ∀ c, p (i c) = c) (hip : ∀ v, i (p v) = v - d₀ (h v) - h (d₀ v))
  (hdi : ∀ c, d₀ (i c) = 0) (hhi : ∀ c, h (i c) = 0) (hph : ∀ v, p (h v) = 0)
  (hV : ∀ v, V v + h (d (V v) - d₀ (V v)) = v) (hV' : ∀ v, V (v + h (d v - d₀ v)) = v)

include hd₀ hd hip hdi hV hV' in
/-- The perturbed inclusion is a chain map. -/
theorem perturbed_inclusion (c : H) : d (V (i c)) = V (i (p (d (V (i c)) - d₀ (V (i c))))) := by
  have h1 := eq_sub_of_add_eq' (hV (i c))
  conv_lhs => rw [← hV' (d (V (i c))), hd]
  rw [hip, h1]
  congr 1
  simp only [map_sub, map_zero, hd₀, hdi]
  abel

include hh hpi hhi hph hV in
/-- The perturbed projection is a left inverse of the perturbed inclusion. -/
theorem perturbed_projection (c : H) :
    p (V (i c) - (d (V (h (V (i c)))) - d₀ (V (h (V (i c)))))) = c := by
  have h1 := eq_sub_of_add_eq (hV (i c))
  have h2 : h (V (i c)) = 0 := by rw [h1, map_sub, hhi, hh, sub_zero]
  rw [h2]
  simp only [map_zero, sub_zero]
  rw [h1, map_sub, hpi, hph, sub_zero]

include hd₀ hd hip hV hV' in
/-- The perturbed homotopy. -/
theorem perturbed_homotopy (v : A) :
    V (i (p (v - (d (V (h v)) - d₀ (V (h v)))))) = v - d (V (h v)) - V (h (d v)) := by
  have h1 := eq_sub_of_add_eq' (hV (h v))
  conv_rhs => rw [← hV' (v - d (V (h v))), ← map_sub]
  rw [hip]
  congr 1
  have h2 : h (v - (d (V (h v)) - d₀ (V (h v)))) = V (h v) := by
    rw [map_sub, h1, sub_sub_cancel]
  rw [h2]
  simp only [map_sub, hd₀, hd]
  abel

/-- If an inclusion is a chain map and a homotopy equivalence, then so is a left inverse. -/
theorem projection_comm {j : H →ₗ[R] A} {q : A →ₗ[R] H} {D : Module.End R H}
    (hd : ∀ v, d (d v) = 0) (hj : ∀ c, d (j c) = j (D c)) (hqj : ∀ c, q (j c) = c)
    (hjq : ∀ v, j (q v) = v - d (h v) - h (d v)) (v : A) : q (d v) = D (q v) := by
  rw [← hqj (D (q v)), ← hj, hjq, ← hqj (q (d v)), hjq]
  simp only [map_sub, hd, map_zero, sub_zero]

end Perturbation

section Entries

variable {K α β γ G S : Type*} [Field K] [DecidableEq α] {σ : α → G} {τ : β → G} {υ : γ → G}
  {r r' r'' : G → G → Prop}

/-- A map of functions is given by its entries. -/
theorem apply_eq_sum [Fintype α] (f : (α → K) →ₗ[K] (γ → K)) (v : α → K) (y : γ) :
    f v y = ∑ x, v x * f (Pi.single x 1) y := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← smul_eq_mul, ← Pi.smul_apply, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

/-- The entries of a map of functions vanish unless the grades are related. -/
def HasEntries (σ : α → G) (τ : γ → G) (r : G → G → Prop) (f : (α → K) →ₗ[K] (γ → K)) : Prop :=
  ∀ x y, f (Pi.single x 1) y ≠ 0 → r (σ x) (τ y)

/-- Where the image of a function can be different from zero. -/
theorem HasEntries.exists_ne_zero [Finite α] {f : (α → K) →ₗ[K] (γ → K)} (hf : HasEntries σ υ r f)
    {v : α → K} {y : γ} (h : f v y ≠ 0) : ∃ x, v x ≠ 0 ∧ r (σ x) (υ y) := by
  have := Fintype.ofFinite α
  rw [apply_eq_sum] at h
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨x, left_ne_zero_of_mul hx, hf x y (right_ne_zero_of_mul hx)⟩

/-- The entries of a composition. -/
theorem HasEntries.comp [Finite β] [DecidableEq β] {f : (α → K) →ₗ[K] (β → K)}
    {g : (β → K) →ₗ[K] (γ → K)}
    (hf : HasEntries σ τ r f) (hg : HasEntries τ υ r' g) (h : ∀ a b c, r a b → r' b c → r'' a c) :
    HasEntries σ υ r'' (g ∘ₗ f) := fun x z hz => by
  obtain ⟨y, hy, hyz⟩ := hg.exists_ne_zero hz
  exact h _ _ _ (hf x y hy) hyz

/-- The entries of the identity. -/
theorem hasEntries_id : HasEntries σ σ (fun a b => a = b) (LinearMap.id : Module.End K (α → K)) :=
  fun _ _ h => congrArg σ (by_contra fun h0 => h (Pi.single_eq_of_ne (Ne.symm h0) _))

/-- The entries of a difference. -/
theorem HasEntries.sub {f g : (α → K) →ₗ[K] (γ → K)} (hf : HasEntries σ υ r f)
    (hg : HasEntries σ υ r g) : HasEntries σ υ r (f - g) := fun x y h => by
  by_cases h' : f (Pi.single x 1) y = 0
  · refine hg x y fun h0 => h ?_
    rw [LinearMap.sub_apply, Pi.sub_apply, h', h0, sub_zero]
  · exact hf x y h'

/-- The entries of a map of functions for which `φ` takes the grade of the source to that of the
target. -/
noncomputable def shiftPart (σ : α → G) (τ : γ → G) (φ : G → G) (f : (α → K) →ₗ[K] (γ → K)) :
    (α → K) →ₗ[K] (γ → K) where
  toFun v y := f ({x | φ (σ x) = τ y}.indicator v) y
  map_add' v w := funext fun y => by
    rw [Set.indicator_add', map_add, Pi.add_apply, Pi.add_apply]
  map_smul' c v := funext fun y => by
    have h : {x | φ (σ x) = τ y}.indicator (c • v) = c • {x | φ (σ x) = τ y}.indicator v :=
      Set.indicator_const_smul _ c v
    rw [h, map_smul, Pi.smul_apply, Pi.smul_apply, RingHom.id_apply]

/-- A map of functions takes the part in a set to the part in another set, if its entries go from
the first to the second. -/
theorem map_indicator [Finite α] {f : (α → K) →ₗ[K] (γ → K)} {A : Set α} {B : Set γ}
    (h : ∀ x y, f (Pi.single x 1) y ≠ 0 → (x ∈ A ↔ y ∈ B)) (v : α → K) :
    f (A.indicator v) = B.indicator (f v) := funext fun y => by
  have := Fintype.ofFinite α
  classical
  rw [apply_eq_sum, Set.indicator_apply]
  split_ifs with hy
  · rw [apply_eq_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h0 : f (Pi.single x 1) y = 0
    · rw [h0, mul_zero, mul_zero]
    · rw [Set.indicator_of_mem ((h x y h0).2 hy)]
  · refine Finset.sum_eq_zero fun x _ => by_contra fun h0 => ?_
    exact left_ne_zero_of_mul h0 (Set.indicator_of_notMem (fun hx =>
      hy ((h x y (right_ne_zero_of_mul h0)).1 hx)) v)

/-- The part of a map with a shift has that shift. -/
theorem hasEntries_shiftPart (φ : G → G) (f : (α → K) →ₗ[K] (γ → K)) :
    HasEntries σ υ (fun a b => φ a = b) (shiftPart σ υ φ f) := fun x y h => by
  by_contra hxy
  refine h ?_
  have h1 : {x | φ (σ x) = υ y}.indicator (Pi.single x 1 : α → K) = 0 :=
    Set.indicator_eq_zero.2 (Set.disjoint_left.2 fun z hz hz' => by
      obtain rfl : z = x := by_contra fun h0 => hz (Pi.single_eq_of_ne h0 _)
      exact hxy hz')
  change f _ y = 0
  rw [h1, map_zero, Pi.zero_apply]

/-- Parts and maps with a shift before them. -/
theorem shiftPart_apply_map [Finite α] {φ ψ : G → G} {f : (α → K) →ₗ[K] (β → K)}
    (hf : HasEntries σ τ (fun a b => φ a = b) f) (g : (β → K) →ₗ[K] (γ → K)) (v : α → K) :
    shiftPart τ υ ψ g (f v) = shiftPart σ υ (ψ ∘ φ) (g ∘ₗ f) v := funext fun z => by
  change g _ z = g (f _) z
  rw [map_indicator (f := f) (B := {y | ψ (τ y) = υ z}) fun x y h => ?_]
  simp only [Set.mem_ofPred_eq, Function.comp_apply, hf x y h]

omit [DecidableEq α] in
/-- Parts and maps with a shift after them. -/
theorem map_shiftPart [Finite β] [DecidableEq β] {φ ψ : G → G} (hφ : Function.Injective φ)
    {f : (β → K) →ₗ[K] (γ → K)} (hf : HasEntries τ υ (fun a b => φ a = b) f)
    (g : (α → K) →ₗ[K] (β → K)) (v : α → K) :
    f (shiftPart σ τ ψ g v) = shiftPart σ υ (φ ∘ ψ) (f ∘ₗ g) v := funext fun z => by
  have := Fintype.ofFinite β
  change _ = f (g _) z
  rw [apply_eq_sum f, apply_eq_sum f (g _)]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h0 : f (Pi.single y 1) z = 0
  · rw [h0, mul_zero, mul_zero]
  · congr 1
    change g _ y = _
    simp only [← hf y z h0, Function.comp_apply, hφ.eq_iff]

/-- A map with a shift is its part with this shift. -/
theorem shiftPart_eq_self [Finite α] {φ : G → G} {f : (α → K) →ₗ[K] (γ → K)}
    (hf : HasEntries σ υ (fun a b => φ a = b) f) : shiftPart σ υ φ f = f :=
  LinearMap.ext fun v => funext fun y => by
    change f _ y = _
    rw [map_indicator (B := {z | υ z = υ y}) fun x z h => by simp [hf x z h],
      Set.indicator_of_mem (by rfl)]

/-- A map that keeps the grades has degree zero and stays inside the blocks. -/
theorem HasEntries.diagonal {σ : α → S × ℤ} {υ : γ → S × ℤ} {f : (α → K) →ₗ[K] (γ → K)}
    (h : HasEntries σ υ (fun a b => a = b) f) :
    HasEntries σ υ (fun a b => a.1 = b.1 ∧ b.2 = a.2 + 0) f := fun x y hxy => by
  have h1 : σ x = υ y := h x y hxy
  exact ⟨congrArg Prod.fst h1, by rw [h1, add_zero]⟩

/-- The map `i` is a basis of the cohomology of the complex `d`. -/
structure IsCohomologyBasis (σ : α → G) (υ : γ → G) (d : Module.End K (α → K))
    (i : (γ → K) →ₗ[K] (α → K)) [DecidableEq γ] : Prop where
  /-- The basis respects the grades. -/
  hasEntries : HasEntries υ σ (fun a b => a = b) i
  /-- The basis consists of cocycles. -/
  map_eq_zero : ∀ c, d (i c) = 0
  /-- The basis spans the cohomology. -/
  exists_eq : ∀ v, d v = 0 → ∃ c u, v = i c + d u
  /-- The basis is linearly independent in the cohomology. -/
  eq_zero : ∀ c u, i c = d u → c = 0

/-- The map `f` of degree `r` goes from every block to larger blocks, and `f₀` is its part inside
the blocks. -/
structure IsBlockMap [PartialOrder S] (σ : α → S × ℤ) (υ : γ → S × ℤ) (r : ℤ)
    (f f₀ : (α → K) →ₗ[K] (γ → K)) : Prop where
  /-- The entries inside the blocks. -/
  diagonal : HasEntries σ υ (fun a b => a.1 = b.1 ∧ b.2 = a.2 + r) f₀
  /-- The other entries. -/
  strict : HasEntries σ υ (fun a b => a.1 < b.1 ∧ b.2 = a.2 + r) (f - f₀)

namespace IsBlockMap

variable [PartialOrder S] {σ : α → S × ℤ} {τ : β → S × ℤ} {υ : γ → S × ℤ} {m n : ℤ}
  {f f₀ : (α → K) →ₗ[K] (γ → K)}

/-- A map that keeps the grades stays inside the blocks. -/
theorem _root_.FurtherProofs.SymplecticKhovanov.HasEntries.isBlockMap
    (h : HasEntries σ υ (fun a b => a = b) f) : IsBlockMap σ υ 0 f f :=
  ⟨h.diagonal, by rw [sub_self]; exact fun _ _ h => absurd rfl h⟩

/-- Inside the blocks the two maps have the same entries. -/
theorem apply_eq (h : IsBlockMap σ υ n f f₀) {x : α} {y : γ} (hxy : (σ x).1 = (υ y).1) :
    f (Pi.single x 1) y = f₀ (Pi.single x 1) y :=
  by_contra fun h0 => (h.strict x y (sub_ne_zero.2 h0)).1.ne hxy

/-- All entries of the map. -/
theorem hasEntries (h : IsBlockMap σ υ n f f₀) :
    HasEntries σ υ (fun a b => a.1 ≤ b.1 ∧ b.2 = a.2 + n) f := fun x y hxy => by
  by_cases h0 : f₀ (Pi.single x 1) y = 0
  · exact (h.strict x y (by rwa [LinearMap.sub_apply, Pi.sub_apply, h0, sub_zero])).imp_left
      le_of_lt
  · exact (h.diagonal x y h0).imp_left le_of_eq

/-- A map has only one part inside the blocks. -/
theorem unique [Finite α] {f₁ : (α → K) →ₗ[K] (γ → K)} (h : IsBlockMap σ υ n f f₀)
    (h' : IsBlockMap σ υ n f f₁) : f₀ = f₁ := LinearMap.pi_ext' fun x => by
  ext y
  change f₀ (Pi.single x 1) y = f₁ (Pi.single x 1) y
  by_cases hxy : (σ x).1 = (υ y).1
  · rw [← h.apply_eq hxy, h'.apply_eq hxy]
  · rw [not_ne_iff.1 fun h0 => hxy (h.diagonal x y h0).1,
      not_ne_iff.1 fun h0 => hxy (h'.diagonal x y h0).1]

/-- The part of a composition inside the blocks. -/
theorem comp [Finite β] [DecidableEq β] {f f₀ : (α → K) →ₗ[K] (β → K)}
    {g g₀ : (β → K) →ₗ[K] (γ → K)} (hf : IsBlockMap σ τ m f f₀) (hg : IsBlockMap τ υ n g g₀) :
    IsBlockMap σ υ (m + n) (g ∘ₗ f) (g₀ ∘ₗ f₀) where
  diagonal := hf.diagonal.comp hg.diagonal fun _ _ _ h h' =>
    ⟨h.1.trans h'.1, by rw [h'.2, h.2, add_assoc]⟩
  strict x z hxz := by
    have := Fintype.ofFinite β
    rw [LinearMap.sub_apply, Pi.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      apply_eq_sum g, apply_eq_sum g₀, ← Finset.sum_sub_distrib] at hxz
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxz
    have h1 : (σ x).1 ≤ (τ y).1 ∧ (τ y).2 = (σ x).2 + m := by
      by_cases h0 : f₀ (Pi.single x 1) y = 0
      · exact hf.hasEntries x y fun h => hy (by rw [h, h0, zero_mul, zero_mul, sub_zero])
      · exact (hf.diagonal x y h0).imp_left le_of_eq
    have h2 : (τ y).1 ≤ (υ z).1 ∧ (υ z).2 = (τ y).2 + n := by
      by_cases h0 : g₀ (Pi.single y 1) z = 0
      · exact hg.hasEntries y z fun h => hy (by rw [h, h0, mul_zero, mul_zero, sub_zero])
      · exact (hg.diagonal y z h0).imp_left le_of_eq
    refine ⟨lt_of_le_of_ne (h1.1.trans h2.1) fun h3 => hy ?_, by rw [h2.2, h1.2, add_assoc]⟩
    rw [hf.apply_eq (h1.1.antisymm (h2.1.trans h3.ge)),
      hg.apply_eq (h2.1.antisymm (h3.ge.trans h1.1)), sub_self]

/-- The part of a difference inside the blocks. -/
theorem sub {g g₀ : (α → K) →ₗ[K] (γ → K)} (hf : IsBlockMap σ υ n f f₀)
    (hg : IsBlockMap σ υ n g g₀) : IsBlockMap σ υ n (f - g) (f₀ - g₀) where
  diagonal := hf.diagonal.sub hg.diagonal
  strict := by
    rw [sub_sub_sub_comm]
    exact hf.strict.sub hg.strict

/-- A map that is the identity inside the blocks has such an inverse. -/
theorem exists_inverse [Finite α] [WellFoundedLT S] {U : Module.End K (α → K)}
    (hU : IsBlockMap σ σ 0 U LinearMap.id) : ∃ V : Module.End K (α → K),
      IsBlockMap σ σ 0 V LinearMap.id ∧ (∀ v, U (V v) = v) ∧ ∀ v, V (U v) = v := by
  have := Fintype.ofFinite α
  have hN : ∀ v y, U v y = v y + (U - LinearMap.id : Module.End K (α → K)) v y := fun v y => by
    simp
  have hinj : Function.Injective U := (injective_iff_map_eq_zero _).2 fun v hv => by
    have h : ∀ s y, (σ y).1 = s → v y = 0 := fun s => by
      induction s using WellFoundedLT.induction with
      | ind s ih =>
        rintro y rfl
        have h1 := hN v y
        rw [hv, Pi.zero_apply, eq_comm] at h1
        rw [eq_neg_of_add_eq_zero_left h1, neg_eq_zero, apply_eq_sum]
        refine Finset.sum_eq_zero fun x _ => by_contra fun h0 => ?_
        exact left_ne_zero_of_mul h0 (ih _ (hU.strict x y (right_ne_zero_of_mul h0)).1 x rfl)
    exact funext fun y => h _ y rfl
  let e := LinearEquiv.ofInjectiveEndo _ hinj
  have h1 : ∀ v y, v y = e.symm v y + (U - LinearMap.id : Module.End K (α → K)) (e.symm v) y :=
    fun v y => (congrFun (e.apply_symm_apply v).symm y).trans (hN _ y)
  have h : ∀ x s y, (σ y).1 = s → e.symm (Pi.single x 1) y ≠ 0 →
      (σ x).1 ≤ (σ y).1 ∧ (σ y).2 = (σ x).2 + 0 := fun x s => by
    induction s using WellFoundedLT.induction with
    | ind s ih =>
      rintro y rfl hy
      by_cases hxy : y = x
      · exact hxy ▸ ⟨le_rfl, (add_zero _).symm⟩
      have h2 := h1 (Pi.single x 1) y
      rw [Pi.single_eq_of_ne hxy] at h2
      obtain ⟨z, hz, h3⟩ := hU.strict.exists_ne_zero fun h0 => hy (by rw [h2, h0, add_zero])
      have h4 := ih _ h3.1 z rfl hz
      exact ⟨h4.1.trans h3.1.le, by rw [h3.2, h4.2, add_zero]⟩
  refine ⟨e.symm, ⟨hasEntries_id.diagonal, fun x y hxy => ?_⟩, e.apply_symm_apply,
    e.symm_apply_apply⟩
  obtain ⟨z, hz, h3⟩ := hU.strict.exists_ne_zero (v := e.symm (Pi.single x 1)) (y := y) fun h0 =>
    hxy (by
      have h2 := h1 (Pi.single x 1) y
      rw [h0, add_zero] at h2
      exact sub_eq_zero.2 h2.symm)
  have h4 := h x _ z rfl hz
  exact ⟨h4.1.trans_lt h3.1, by rw [h3.2, h4.2, add_zero]⟩

end IsBlockMap

/-- A graded complex of vector spaces is homotopy equivalent to its cohomology `i`, with a homotopy
that respects the grades and vanishes on the cohomology and on itself. -/
theorem exists_splitting [Finite α] [Finite β] [DecidableEq β] {σ : α → S × ℤ} {τ : β → S × ℤ}
    {d : Module.End K (α → K)} {i : (β → K) →ₗ[K] (α → K)}
    (hdσ : HasEntries σ σ (fun a b => (a.1, a.2 + 1) = b) d)
    (hiσ : HasEntries τ σ (fun a b => a = b) i) (hd : ∀ v, d (d v) = 0) (hdi : ∀ c, d (i c) = 0)
    (hker : ∀ v, d v = 0 → ∃ c u, v = i c + d u) (hinj : ∀ c u, i c = d u → c = 0) :
    ∃ (h : Module.End K (α → K)) (p : (α → K) →ₗ[K] (β → K)),
      HasEntries σ σ (fun a b => (a.1, a.2 - 1) = b) h ∧ HasEntries σ τ (fun a b => a = b) p ∧
      (∀ c, p (i c) = c) ∧ (∀ v, p (d v) = 0) ∧ (∀ v, i (p v) = v - d (h v) - h (d v)) ∧
      (∀ v, h (h v) = 0) ∧ (∀ c, h (i c) = 0) ∧ ∀ v, p (h v) = 0 := by
  -- a projection that kills the boundaries, and a section of the differential
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective
    ((LinearMap.range d).mkQ ∘ₗ i) (LinearMap.ker_eq_bot'.2 fun c hc => by
      obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero _).1 hc
      exact hinj c u hu.symm)
  obtain ⟨r, hr⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨g, hg⟩ := LinearMap.exists_extend r
  let p := shiftPart σ τ id (L ∘ₗ (LinearMap.range d).mkQ)
  let g' := shiftPart σ σ (fun a => (a.1, a.2 - 1)) g
  have hpi : ∀ c, p (i c) = c := fun c => by
    have h1 : (L ∘ₗ (LinearMap.range d).mkQ) ∘ₗ i = LinearMap.id := hL
    refine (shiftPart_apply_map (φ := id) hiσ _ c).trans ?_
    rw [h1, Function.comp_id, shiftPart_eq_self (φ := id) hasEntries_id, LinearMap.id_apply]
  have hpd : ∀ v, p (d v) = 0 := fun v => by
    have h1 : (L ∘ₗ (LinearMap.range d).mkQ) ∘ₗ d = 0 := by
      rw [LinearMap.comp_assoc, LinearMap.range_mkQ_comp, LinearMap.comp_zero]
    refine (shiftPart_apply_map hdσ _ v).trans ?_
    rw [h1]
    rfl
  have hg' : ∀ v, d (g' (d v)) = d v := fun v => by
    have h1 : d ∘ₗ g ∘ₗ d = d := LinearMap.ext fun v => by
      have h2 : g (d v) = r ⟨d v, v, rfl⟩ := LinearMap.congr_fun hg ⟨d v, v, rfl⟩
      rw [LinearMap.comp_apply, LinearMap.comp_apply, h2]
      exact congrArg Subtype.val (LinearMap.congr_fun hr ⟨d v, v, rfl⟩)
    rw [shiftPart_apply_map hdσ, map_shiftPart (φ := fun a => (a.1, a.2 + 1)) ?_ hdσ, h1]
    · refine (congrArg (fun φ => shiftPart σ σ φ d v) (funext fun a => ?_)).trans
        (LinearMap.congr_fun (shiftPart_eq_self hdσ) v)
      simp
    · exact fun a b h => Prod.ext (Prod.ext_iff.1 h).1 (add_right_cancel (Prod.ext_iff.1 h).2)
  let g₁ : Module.End K (α → K) := g' - i ∘ₗ p ∘ₗ g'
  let h₁ : Module.End K (α → K) := g₁ ∘ₗ (LinearMap.id - i ∘ₗ p - g₁ ∘ₗ d)
  have hpg : ∀ v, p (g₁ v) = 0 := fun v => by simp [g₁, hpi]
  have hdg : ∀ v, d (g₁ (d v)) = d v := fun v => by simp [g₁, hdi, hg']
  have hh₁ : ∀ v, h₁ v = g₁ (v - i (p v) - g₁ (d v)) := fun v => rfl
  have hdh : ∀ v, d (h₁ v) = v - i (p v) - g₁ (d v) := fun v => by
    obtain ⟨c, u, hcu⟩ := hker (v - i (p v) - g₁ (d v)) (by simp [hdi, hdg])
    have hc : c = 0 := by
      have h1 := congrArg p hcu
      simpa [hpi, hpg, hpd, eq_comm] using h1
    rw [hh₁, hcu, hc, map_zero, zero_add, hdg]
  have hhd : ∀ v, h₁ (d v) = g₁ (d v) := fun v => by simp [hh₁, hpd, hd]
  have hhi : ∀ c, h₁ (i c) = 0 := fun c => by simp [hh₁, hpi, hdi]
  have hph : ∀ v, p (h₁ v) = 0 := fun v => by rw [hh₁, hpg]
  have hdhd : ∀ v, d (h₁ (d v)) = d v := fun v => by rw [hhd, hdg]
  refine ⟨h₁ ∘ₗ d ∘ₗ h₁, p, ?_, ?_, hpi, hpd, fun v => ?_, fun v => ?_, fun c => ?_, fun v => ?_⟩
  · have h1 : HasEntries σ σ (fun a b => (a.1, a.2 - 1) = b) g₁ :=
      (hasEntries_shiftPart _ g).sub (((hasEntries_shiftPart _ g).comp (hasEntries_shiftPart id _)
        (r'' := fun a b => (a.1, a.2 - 1) = b) fun a b c h h' => h.trans h').comp hiσ
        fun a b c h h' => h.trans h')
    have h2 : HasEntries σ σ (fun a b => a = b) (LinearMap.id - i ∘ₗ p - g₁ ∘ₗ d) :=
      (hasEntries_id.sub ((hasEntries_shiftPart id _).comp hiσ fun a b c h h' => h.trans h')).sub
        (hdσ.comp h1 fun a b c h h' => by rw [← h', ← h]; simp)
    have h3 : HasEntries σ σ (fun a b => (a.1, a.2 - 1) = b) h₁ :=
      h2.comp h1 fun a b c h h' => h ▸ h'
    exact (h3.comp hdσ (r'' := fun a b => a = b) fun a b c h h' => by
      rw [← h', ← h]; simp).comp h3 fun a b c h h' => h ▸ h'
  · exact hasEntries_shiftPart id _
  · change i (p v) = v - d (h₁ (d (h₁ v))) - h₁ (d (h₁ (d v)))
    rw [hdhd, hdhd, hdh, hhd]
    abel
  · have h1 := hdh (h₁ (d (h₁ v)))
    rw [hph, map_zero, sub_zero, ← hhd, hdhd, sub_self] at h1
    simp only [LinearMap.comp_apply, h1, map_zero]
  · simp only [LinearMap.comp_apply, hhi, map_zero]
  · simp only [LinearMap.comp_apply, hph]

/-- **Minimal models of triangular complexes.** Let `d₀` be the part inside the blocks of the
triangular differential `d`, and `i` a basis of the cohomology of `d₀`. Then `d` is homotopy
equivalent, by triangular maps, to a differential `D` on this cohomology that goes to strictly
larger blocks. -/
theorem exists_minimalModel [Finite α] [Finite β] [DecidableEq β] [PartialOrder S]
    [WellFoundedLT S] {σ : α → S × ℤ} {τ : β → S × ℤ} {d₀ d : Module.End K (α → K)}
    {i : (β → K) →ₗ[K] (α → K)} (hσ : IsBlockMap σ σ 1 d d₀) (hd : ∀ v, d (d v) = 0)
    (hi : IsCohomologyBasis σ τ d₀ i) :
    ∃ (p q : (α → K) →ₗ[K] (β → K)) (j : (β → K) →ₗ[K] (α → K)) (h : Module.End K (α → K))
      (D : Module.End K (β → K)), IsBlockMap σ τ 0 q p ∧ IsBlockMap τ σ 0 j i ∧
      HasEntries σ σ (fun a b => b.2 = a.2 - 1) h ∧ (∀ c, p (i c) = c) ∧ (∀ v, p (d₀ v) = 0) ∧
      (∀ c, D c = p ((d - d₀) (j c))) ∧ (∀ c, d (j c) = j (D c)) ∧ (∀ c, q (j c) = c) ∧
      (∀ v, q (d v) = D (q v)) ∧ ∀ v, j (q v) = v - d (h v) - h (d v) := by
  have hdd₀ : d₀ ∘ₗ d₀ = 0 := by
    have h := hσ.comp hσ
    rw [show d ∘ₗ d = 0 from LinearMap.ext hd] at h
    exact h.unique ⟨fun _ _ h => absurd rfl h, by rw [sub_zero]; exact fun _ _ h => absurd rfl h⟩
  have hd₀ : ∀ v, d₀ (d₀ v) = 0 := LinearMap.congr_fun hdd₀
  obtain ⟨h, p, hh, hp, hpi, hpd, hip, hhh, hhi, hph⟩ := exists_splitting (fun x y h =>
    Prod.ext (hσ.diagonal x y h).1 (hσ.diagonal x y h).2.symm) hi.hasEntries hd₀ hi.map_eq_zero
      hi.exists_eq hi.eq_zero
  have hN : HasEntries σ σ (fun a b => a.1 < b.1 ∧ b.2 = a.2 + 0) (h ∘ₗ (d - d₀)) :=
    hσ.strict.comp hh fun a b c h h' => by
      rw [← h']
      exact ⟨h.1, by rw [h.2, add_sub_cancel_right, add_zero]⟩
  obtain ⟨V, hV, hV₁, hV₂⟩ := IsBlockMap.exists_inverse (U := LinearMap.id + h ∘ₗ (d - d₀))
    ⟨hasEntries_id.diagonal, by rwa [add_sub_cancel_left]⟩
  have h₁ := perturbed_inclusion hd₀ hd hip hi.map_eq_zero hV₁ hV₂
  have h₂ := perturbed_projection hhh hpi hhi hph hV₁
  have h₃ := perturbed_homotopy hd₀ hd hip hV₁ hV₂
  have hVi : IsBlockMap τ σ (0 + 0) (V ∘ₗ i) i := hi.hasEntries.isBlockMap.comp hV
  have hVh : HasEntries σ σ (fun a b => a.1 ≤ b.1 ∧ b.2 = a.2 - 1) (V ∘ₗ h) :=
    hh.comp hV.hasEntries fun a b c h h' => by rw [← h, add_zero] at h'; exact h'
  have hdVh : HasEntries σ σ (fun a b => a.1 < b.1 ∧ b.2 = a.2 + 0) ((d - d₀) ∘ₗ V ∘ₗ h) :=
    hVh.comp hσ.strict fun a b c h h' =>
      ⟨h.1.trans_lt h'.1, by rw [h'.2, h.2, sub_add_cancel, add_zero]⟩
  refine ⟨p, p ∘ₗ (LinearMap.id - (d - d₀) ∘ₗ V ∘ₗ h), V ∘ₗ i, V ∘ₗ h,
    p ∘ₗ (d - d₀) ∘ₗ V ∘ₗ i, ⟨hp.diagonal, fun x y hxy => ?_⟩, hVi,
    fun x y hxy => (hVh x y hxy).2, hpi, hpd, fun c => rfl, h₁, h₂, fun v => ?_, h₃⟩
  · refine hdVh.comp hp (r'' := fun a b => a.1 < b.1 ∧ b.2 = a.2 + 0) (fun a b c h h' => h' ▸ h) x y
      fun h0 => hxy ?_
    rw [LinearMap.comp_sub, LinearMap.comp_id, sub_sub_cancel_left, LinearMap.neg_apply,
      Pi.neg_apply, neg_eq_zero]
    exact h0
  · exact projection_comm (q := p ∘ₗ (LinearMap.id - (d - d₀) ∘ₗ V ∘ₗ h)) (j := V ∘ₗ i)
      (h := V ∘ₗ h) (D := p ∘ₗ (d - d₀) ∘ₗ V ∘ₗ i) hd h₁ h₂ h₃ v

end Entries

end FurtherProofs.SymplecticKhovanov
