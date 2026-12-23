import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# Towers of split surjections

A group with a surjection that has a section is the semidirect product of the kernel by the
image. In a tower of such surjections `P (m + 1) → P m` over a trivial group, every element is in
exactly one way a product of elements of the kernels, carried up by the sections, the top one
first.

## Main results

* `MonoidHom.exists_semidirectProduct_mulEquiv`: the semidirect product.
* `MonoidHom.existsUnique_prod_of_split`: the unique factorisation in a tower.
-/

namespace MonoidHom

/-- A group with a split surjection is the semidirect product of the kernel by the image, which
acts on the kernel by conjugation through the section. -/
theorem exists_semidirectProduct_mulEquiv {G Q : Type*} [Group G] [Group Q] (r : G →* Q)
    (s : Q →* G) (h : ∀ q, r (s q) = q) :
    ∃ (φ : Q →* MulAut r.ker) (e : r.ker ⋊[φ] Q ≃* G),
      (∀ q (k : r.ker), (φ q k : G) = s q * k * (s q)⁻¹) ∧
        ∀ x, e x = x.left * s x.right := by
  let φ : Q →* MulAut r.ker := MulAut.conjNormal.comp s
  let f : r.ker ⋊[φ] Q →* G := SemidirectProduct.lift r.ker.subtype s fun q => by
    ext k
    simp [φ, MulAut.conj_apply]
  have hf : ∀ x, f x = x.left * s x.right := fun _ => rfl
  refine ⟨φ, MulEquiv.ofBijective f ⟨?_, fun g => ?_⟩, fun q k => MulAut.conjNormal_apply _ _, hf⟩
  · refine (injective_iff_map_eq_one f).2 fun x hx => ?_
    rw [hf] at hx
    have h1 : x.right = 1 := by
      simpa [map_mul, h, (MonoidHom.mem_ker).1 x.left.2] using congrArg r hx
    rw [h1, map_one, mul_one] at hx
    exact SemidirectProduct.ext (Subtype.ext hx) h1
  · exact ⟨⟨⟨g * (s (r g))⁻¹, by simp [MonoidHom.mem_ker, h]⟩, r g⟩, by simp [hf]⟩

/-- A product over `Fin (m + 1)` in decreasing order starts with the last factor. -/
theorem prod_map_reverse_finRange_succ {M : Type*} [Monoid M] {m : ℕ} (f : Fin (m + 1) → M) :
    ((List.finRange (m + 1)).reverse.map f).prod =
      f (Fin.last m) * ((List.finRange m).reverse.map fun j => f j.castSucc).prod := by
  rw [List.finRange_succ_last, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.map_cons, List.prod_cons, ← List.map_reverse, List.map_map]
  rfl

/-- **Unique factorisation in a tower of split surjections.** If `S (m + 1)` consists of the
kernel of `r m` at the top and of the images of the `S m` under the section below it, every
element is the product, in decreasing order, of exactly one family from `S m`. -/
theorem existsUnique_prod_of_split {P : ℕ → Type*} [∀ m, Group (P m)]
    (r : ∀ m, P (m + 1) →* P m) (s : ∀ m, P m →* P (m + 1)) (h : ∀ m q, r m (s m q) = q)
    [Subsingleton (P 0)] (S : ∀ m, Fin m → Subgroup (P m))
    (hlast : ∀ m, S (m + 1) (Fin.last m) = (r m).ker)
    (hcast : ∀ m j, S (m + 1) (Fin.castSucc j) = (S m j).map (s m)) :
    ∀ (m : ℕ) (g : P m), ∃! c : Fin m → P m,
      (∀ j, c j ∈ S m j) ∧ ((List.finRange m).reverse.map c).prod = g
  | 0, g => ⟨Fin.elim0, ⟨fun j => j.elim0, Subsingleton.elim _ _⟩,
      fun _ _ => funext fun j => j.elim0⟩
  | m + 1, g => by
    obtain ⟨c, ⟨hc, hg⟩, huniq⟩ := existsUnique_prod_of_split r s h S hlast hcast m (r m g)
    have hprod : ∀ c' : Fin m → P m, ((List.finRange m).reverse.map fun j => s m (c' j)).prod =
        s m ((List.finRange m).reverse.map c').prod := fun c' => by
      rw [map_list_prod, List.map_map]
      rfl
    refine ⟨Fin.snoc (fun j => s m (c j)) (g * (s m (r m g))⁻¹), ⟨fun j => ?_, ?_⟩,
      fun d ⟨hd, hdg⟩ => ?_⟩
    · induction j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, hlast]
        simp [MonoidHom.mem_ker, h]
      | cast j =>
        rw [Fin.snoc_castSucc, hcast]
        exact Subgroup.mem_map_of_mem _ (hc j)
    · rw [prod_map_reverse_finRange_succ, Fin.snoc_last]
      simp only [Fin.snoc_castSucc]
      rw [hprod, hg]
      simp
    · have hex : ∀ j : Fin m, ∃ e ∈ S m j, s m e = d j.castSucc := fun j => by
        have := hd j.castSucc
        rwa [hcast] at this
      choose e he hde using hex
      rw [prod_map_reverse_finRange_succ, show (fun j : Fin m => d j.castSucc) =
        fun j => s m (e j) from funext fun j => (hde j).symm, hprod] at hdg
      have hker : r m (d (Fin.last m)) = 1 := by
        have := hd (Fin.last m)
        rwa [hlast, MonoidHom.mem_ker] at this
      have he' : e = c := huniq e ⟨he, by rw [← hdg, map_mul, hker, one_mul, h]⟩
      subst he'
      funext j
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        rw [hg] at hdg
        exact eq_mul_inv_of_mul_eq hdg
      | cast j => rw [Fin.snoc_castSucc, hde]

end MonoidHom
