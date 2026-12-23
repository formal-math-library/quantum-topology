/-
Subgroups of index two in free products of cyclic groups with one element amalgamated.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.BlockGroup
import Mathlib.GroupTheory.RegularWreathProduct

/-!
# Doubling a block at a crosscap

The base orbifold of a block may contain a crosscap.  It has a covering of degree two in which the
crosscap disappears: two copies of the rest of the block, glued along one torus.  Its group is of
the same form.

## Main results

* `GraphManifold.IsFreeList.double`: the group of the covering.
-/

open Function

noncomputable section

universe u

namespace FurtherProofs.GraphManifold

variable {G : Type u} [Group G] {z n : G} {x y : List G}

/-- The places of the double: those of the block without the crosscap `n`, their conjugates by `n`,
and the conjugate of the last one. -/
def doubleList (x : List G) (n : G) (y : List G) : List G :=
  x ++ ((x.map fun g => n * g⁻¹ * n⁻¹).reverse ++
    n * (x.prod * n ^ 2 * y.prod) * n⁻¹ :: ((y.map fun g => n * g⁻¹ * n⁻¹).reverse ++ y))

/-- Conjugates of the inverse elements in the opposite order. -/
theorem prod_reverse_conj (x : List G) :
    (x.map fun g => n * g⁻¹ * n⁻¹).reverse.prod = n * x.prod⁻¹ * n⁻¹ := by
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [List.map_cons, List.reverse_cons, List.prod_append, ih]
    simp

/-- The last place of the double. -/
theorem prod_doubleList : (doubleList x n y).prod = x.prod * n ^ 2 * y.prod := by
  simp only [doubleList, List.prod_append, List.prod_cons, prod_reverse_conj, pow_two]
  group

/-- Homomorphisms preserve the double. -/
theorem map_doubleList {H : Type*} [Group H] (f : G →* H) :
    (doubleList x n y).map f = doubleList (x.map f) (f n) (y.map f) := by
  simp [doubleList, Function.comp_def, map_list_prod]

/-- The square of the crosscap lies in the group of the double. -/
theorem sq_mem_closure_doubleList : n ^ 2 ∈ Subgroup.closure {g | g ∈ doubleList x n y} := by
  have h {r : List G} (hr : r ⊆ doubleList x n y) := list_prod_mem (l := r)
    (S := Subgroup.closure {g | g ∈ doubleList x n y}) fun g hg => Subgroup.subset_closure (hr hg)
  have h1 := mul_mem (mul_mem (inv_mem (h (r := x) (by simp [doubleList]))) (h (.refl _)))
    (inv_mem (h (r := y) fun g hg => by simp [doubleList, hg]))
  rw [prod_doubleList] at h1
  simpa [mul_assoc] using h1

section Commute

variable (hz : n * z * n⁻¹ = z⁻¹)

include hz in
/-- Conjugation by the crosscap keeps the centraliser of the fibre. -/
theorem commute_conj {g : G} (hg : Commute g z) : Commute (n * g * n⁻¹) z := by
  have h1 : n * z⁻¹ * n⁻¹ = z := by rw [← conj_inv, hz, inv_inv]
  have h2 := hg.inv_right.map (MulAut.conj n)
  rwa [MulAut.conj_apply, MulAut.conj_apply, h1] at h2

include hz in
/-- The places of the double commute with the fibre. -/
theorem commute_of_mem_doubleList (h : ∀ g ∈ x ++ y, Commute g z) {g : G}
    (hg : g ∈ doubleList x n y) : Commute g z := by
  have h1 : Commute (n ^ 2) z := by
    have h2 : n ^ 2 * z * (n ^ 2)⁻¹ = z := by
      calc n ^ 2 * z * (n ^ 2)⁻¹ = n * (n * z * n⁻¹) * n⁻¹ := by simp [pow_two, mul_assoc]
        _ = z := by rw [hz, ← conj_inv, hz, inv_inv]
    exact mul_inv_eq_iff_eq_mul.1 h2
  have h2 : Commute (x.prod * n ^ 2 * y.prod) z :=
    ((Commute.list_prod_left _ _ fun g hg => h g (by simp [hg])).mul_left h1).mul_left
      (Commute.list_prod_left _ _ fun g hg => h g (by simp [hg]))
  simp only [doubleList, List.mem_append, List.mem_cons, List.mem_reverse, List.mem_map] at hg
  rcases hg with hg | ⟨g, hg, rfl⟩ | rfl | ⟨g, hg, rfl⟩ | hg
  · exact h g (by simp [hg])
  · exact commute_conj hz (h g (by simp [hg])).inv_left
  · exact commute_conj hz h2
  · exact commute_conj hz (h g (by simp [hg])).inv_left
  · exact h g (by simp [hg])

end Commute

/-- The last place of the double is that of the block, up to a power of the fibre. -/
theorem prod_doubleList_mul_zpow (h : ∀ g ∈ y, Commute g z) (b : ℤ) :
    (doubleList x n y).prod * z ^ b = (x ++ n ^ 2 * z ^ b :: y).prod := by
  have h1 : Commute y.prod (z ^ b) := (Commute.list_prod_left _ _ h).zpow_right b
  rw [prod_doubleList, List.prod_append, List.prod_cons, mul_assoc, h1.eq]
  simp only [mul_assoc]

/-- A relation with a list of pairs. -/
theorem forall₂_zip {α β γ : Type*} {R : α → β → Prop} {S : α → γ → Prop} {x : List α} {a : List β}
    {b : List γ} (h : List.Forall₂ R x a) (h' : List.Forall₂ S x b) :
    List.Forall₂ (fun s p => R s p.1 ∧ S s p.2) x (a.zip b) := by
  induction h generalizing b with
  | nil => simp
  | cons h1 _ ih =>
    obtain ⟨c, b, h2, h3, rfl⟩ := List.forall₂_cons_left_iff.1 h'
    exact .cons ⟨h1, h2⟩ (ih h3)

section Wreath

variable {Q : Type*} [Group Q]

/-- The pairs in the wreath product with the group of order two. -/
def pairHom : Q × Q →* RegularWreathProduct Q ℤˣ where
  toFun p := ⟨fun i => if i = 1 then p.1 else p.2, 1⟩
  map_one' := by ext i <;> simp
  map_mul' p q := by
    ext i
    · by_cases h : i = 1 <;> simp [h]
    · simp

end Wreath

/-- **The double.**  The crosscap `n` has infinite order modulo `z`. -/
theorem IsFreeList.double (h : IsFreeList z (x ++ n :: y)) (hz : n * z * n⁻¹ = z⁻¹)
    (hn : ∀ m : ℕ, n ^ m ∈ Subgroup.zpowers z → m = 0) : IsFreeList z (doubleList x n y) := by
  obtain ⟨K, _, κ, w, r, hκ, rfl, hr, h1, h2⟩ := h
  obtain ⟨x, r, rfl, rfl, hr'⟩ := List.map_eq_append_iff.1 hr
  obtain ⟨n, y, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hr'
  rw [← map_doubleList]
  refine IsFreeList.map ?_ hκ
  have hw : n * w * n⁻¹ = w⁻¹ := hκ (by simpa using hz)
  set D := doubleList x n y with hD
  let H := Subgroup.closure (insert w {g | g ∈ D})
  have hDH : ∀ g ∈ D, g ∈ H := fun g hg => Subgroup.subset_closure (.inr hg)
  obtain ⟨D', hD'⟩ : ∃ D' : List H, D'.map Subtype.val = D :=
    ⟨D.attachWith (· ∈ H) hDH, List.attachWith_map_subtype_val hDH⟩
  refine ⟨H, inferInstance, H.subtype, ⟨w, Subgroup.subset_closure (.inl rfl)⟩, D',
    Subtype.val_injective, rfl, hD', ?_, fun Q _ q hq => ?_⟩
  · rw [← Subgroup.closure_closure_coe_preimage (k := insert w {g | g ∈ D})]
    congr 1
    ext g
    simp [← hD', Subtype.ext_iff]
  -- the values at the places
  have hq' : List.Forall₂ (fun s a => ∀ m : ℕ, s ^ m ∈ Subgroup.zpowers w → a ^ m = 1) D q := by
    rw [← hD', List.forall₂_map_left_iff]
    exact hq.imp fun s a h m ⟨i, hi⟩ => h m ⟨i, Subtype.ext hi⟩
  obtain ⟨q₁, q, rfl, hq₁, hq'⟩ := exists_eq_append_of_forall₂ hq'
  obtain ⟨q₂, q, rfl, hq₂, hq'⟩ := exists_eq_append_of_forall₂ hq'
  obtain ⟨p, q, -, hq₅, rfl⟩ := List.forall₂_cons_left_iff.1 hq'
  obtain ⟨q₃, q₄, rfl, hq₃, hq₄⟩ := exists_eq_append_of_forall₂ hq₅
  set u := (q₂.prod * p * q₃.prod)⁻¹ with hu
  have hconj {x : List K} {q : List Q} (h : List.Forall₂ (fun s a => ∀ m : ℕ,
      s ^ m ∈ Subgroup.zpowers w → a ^ m = 1) (x.map fun g => n * g⁻¹ * n⁻¹).reverse q) :
      List.Forall₂ (fun s a => ∀ m : ℕ, s ^ m ∈ Subgroup.zpowers w → a ^ m = 1) x
        (q.map fun g => u * g⁻¹ * u⁻¹).reverse := by
    rw [← List.forall₂_reverse_iff, List.reverse_reverse, List.forall₂_map_right_iff]
    rw [← List.forall₂_reverse_iff, List.reverse_reverse, List.forall₂_map_left_iff] at h
    rw [← List.forall₂_reverse_iff, List.reverse_reverse]
    refine h.imp fun s a h m ⟨i, hi⟩ => ?_
    have h3 : a ^ m = 1 := h m ⟨i, by
      rw [conj_pow, inv_pow, ← hi, ← zpow_neg, ← conj_zpow, hw, inv_zpow', neg_neg]⟩
    rw [conj_pow, inv_pow, h3, inv_one, mul_one, mul_inv_cancel]
  set b₁ := (q₂.map fun g => u * g⁻¹ * u⁻¹).reverse with hb₁
  set b₂ := (q₃.map fun g => u * g⁻¹ * u⁻¹).reverse with hb₂
  let N : RegularWreathProduct Q ℤˣ := ⟨fun i => if i = 1 then u⁻¹ else 1, -1⟩
  have hpair {x : List K} {a b : List Q} (h : List.Forall₂ (fun s a => ∀ m : ℕ,
      s ^ m ∈ Subgroup.zpowers w → a ^ m = 1) x a) (h' : List.Forall₂ (fun s a => ∀ m : ℕ,
        s ^ m ∈ Subgroup.zpowers w → a ^ m = 1) x b) :
      List.Forall₂ (fun s a => ∀ m : ℕ, s ^ m ∈ Subgroup.zpowers w → a ^ m = 1) x
        ((a.zip b).map pairHom) := by
    rw [List.forall₂_map_right_iff]
    refine (forall₂_zip h h').imp fun s p hp m hm => ?_
    have h3 : p ^ m = 1 := Prod.ext (hp.1 m hm) (hp.2 m hm)
    rw [← map_pow, h3, map_one]
  obtain ⟨f, hf, hf'⟩ := h2 (RegularWreathProduct Q ℤˣ)
    ((q₁.zip b₁).map pairHom ++ N :: (q₄.zip b₂).map pairHom)
    (List.rel_append (hpair hq₁ (hconj hq₂)) (.cons (fun m ⟨i, hi⟩ => by
      rw [hn m ⟨i, by simpa using congrArg κ hi⟩, pow_zero]) (hpair hq₄ (hconj hq₃))))
  have hl₁ : q₁.length = b₁.length := hq₁.length_eq.symm.trans (hconj hq₂).length_eq
  have hl₂ : q₄.length = b₂.length := hq₄.length_eq.symm.trans (hconj hq₃).length_eq
  rw [List.map_append, List.map_cons] at hf'
  obtain ⟨hx, hf'⟩ := List.append_inj hf' (by simp [← hl₁, hq₁.length_eq])
  obtain ⟨hN, hy⟩ := List.cons_eq_cons.1 hf'
  -- the first component is a homomorphism on the subgroup
  have hprod {x : List K} {a b : List Q} (h : x.map f = (a.zip b).map pairHom) :
      f x.prod = pairHom (a.zip b).prod := by
    rw [map_list_prod, h, map_list_prod]
  have hright {x : List K} {a b : List Q} (h : x.map f = (a.zip b).map pairHom) (g) (hg : g ∈ x) :
      (f g).right = 1 := by
    obtain ⟨p, -, hp⟩ := List.mem_map.1 (h ▸ List.mem_map_of_mem hg : f g ∈ _)
    rw [← hp]
    rfl
  have hH : H ≤ (RegularWreathProduct.rightHom.comp f).ker := by
    rw [Subgroup.closure_le]
    rintro g (rfl | hg)
    · exact congrArg RegularWreathProduct.right hf
    · change (f g).right = 1
      simp only [hD, doubleList, List.mem_append, List.mem_cons, List.mem_reverse, List.mem_map,
        Set.mem_ofPred_eq] at hg
      rcases hg with hg | ⟨g, hg, rfl⟩ | rfl | ⟨g, hg, rfl⟩ | hg
      · exact hright hx g hg
      · simp [hright hx g hg]
      · rw [map_mul, map_mul, map_mul, map_mul, hprod hx, hprod hy]
        simp [pairHom, pow_two, hN, N]
      · simp [hright hy g hg]
      · exact hright hy g hg
  let F : H →* Q :=
    { toFun g := (f g).left 1
      map_one' := by simp
      map_mul' g h := by
        have h3 : (f g).right = 1 := hH g.2
        simp [h3] }
  refine ⟨F, by simp [F, hf], ?_⟩
  have h3 : D'.map F = D.map fun g => (f g).left 1 := by
    rw [← hD', List.map_map]
    rfl
  have hfst {x : List K} {a b : List Q} (h : x.map f = (a.zip b).map pairHom)
      (hl : a.length = b.length) : (x.map fun g => (f g).left 1) = a := by
    have h4 := congrArg (List.map fun g => g.left 1) h
    simp only [List.map_map] at h4
    refine h4.trans ((List.map_congr_left fun p _ => ?_).trans (List.map_fst_zip hl.le))
    simp [pairHom]
  have hsnd {x : List K} {a c : List Q} (h : x.map f =
      (a.zip (c.map fun g => u * g⁻¹ * u⁻¹).reverse).map pairHom) (hl : a.length = c.length) :
      ((x.map fun g => n * g⁻¹ * n⁻¹).reverse.map fun g => (f g).left 1) = c := by
    have h4 := congrArg (List.map fun g => (N * g⁻¹ * N⁻¹).left 1) h
    have h5 : (a.zip (c.map fun g => u * g⁻¹ * u⁻¹).reverse).map (fun p => u⁻¹ * p.2⁻¹ * u) =
        c.reverse := by
      have h6 := congrArg (List.map fun g => u⁻¹ * g⁻¹ * u)
        (List.map_snd_zip (l₁ := a) (l₂ := (c.map fun g => u * g⁻¹ * u⁻¹).reverse) (by simp [hl]))
      rw [List.map_map] at h6
      refine h6.trans ?_
      simp [mul_assoc, Function.comp_def]
    rw [List.map_reverse, List.map_map, ← List.reverse_reverse c, ← h5]
    congr 1
    rw [List.map_map, List.map_map] at h4
    refine Eq.trans ?_ (h4.trans (List.map_congr_left fun p _ => ?_))
    · refine List.map_congr_left fun g _ => ?_
      simp [hN]
    · simp [pairHom, N]
  rw [h3, hD, doubleList]
  simp only [List.map_append, List.map_cons]
  rw [hfst hx hl₁, hfst hy hl₂, hsnd hx (by simpa [hb₁] using hl₁),
    hsnd hy (by simpa [hb₂] using hl₂)]
  congr 3
  rw [map_mul, map_mul, map_mul, map_mul, hprod hx, hprod hy, map_inv, map_pow, hN]
  have h4 {a b : List Q} (h : a.length = b.length) : (a.zip b).prod.2 = b.prod :=
    (map_list_prod (MonoidHom.snd Q Q) (a.zip b)).trans
      (congrArg List.prod (List.map_snd_zip h.ge))
  have h5 : u⁻¹ * (b₁.prod * u⁻¹ * b₂.prod) * u = p := by
    rw [hb₁, hb₂, prod_reverse_conj, prod_reverse_conj, hu]
    group
  simpa [pairHom, N, pow_two, h4 hl₁, h4 hl₂] using h5

end FurtherProofs.GraphManifold
