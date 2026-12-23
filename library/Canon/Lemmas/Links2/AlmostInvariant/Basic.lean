import Canon.Published2.AlmostInvariant.Nontrivial
import Mathlib.Data.Set.Finite.Lattice

/-!
# Almost invariant sets and sets that are finite over a subgroup

Complements and translates of nontrivial almost invariant sets, and the calculus of the small sets:
subsets, finite unions, translates, and the small sets over the trivial subgroup and over a kernel.

## Main results

* `Published2.AlmostInvariant.IsNontrivial.compl`, `Published2.AlmostInvariant.IsNontrivial.smul`
* `Published2.AlmostInvariant.isHFinite_ker_iff`
-/

open Set
open scoped Pointwise

namespace Published2.AlmostInvariant

open RelativeEnds

variable {G X : Type*} [Group G] [MulAction G X] {H : Subgroup G} {A : Set X} {S T : Set G}

/-- A subset of an `H`-finite set is `H`-finite. -/
theorem _root_.Published2.RelativeEnds.IsHFinite.mono (hT : IsHFinite H T) (h : S ⊆ T) :
    IsHFinite H S :=
  hT.imp fun _ hF => ⟨hF.1, h.trans hF.2⟩

/-- The union of two `H`-finite sets is `H`-finite. -/
theorem _root_.Published2.RelativeEnds.IsHFinite.union (hS : IsHFinite H S) (hT : IsHFinite H T) :
    IsHFinite H (S ∪ T) := by
  obtain ⟨E, hE, hSE⟩ := hS
  obtain ⟨F, hF, hTF⟩ := hT
  exact ⟨E ∪ F, hE.union hF, by rw [mul_union]; exact union_subset_union hSE hTF⟩

/-- A union of finitely many `H`-finite sets is `H`-finite. -/
theorem _root_.Published2.RelativeEnds.IsHFinite.biUnion {ι : Type*} {I : Set ι} (hI : I.Finite)
    {S : ι → Set G} (hS : ∀ i ∈ I, IsHFinite H (S i)) : IsHFinite H (⋃ i ∈ I, S i) := by
  induction I, hI using Set.Finite.induction_on with
  | empty => exact ⟨∅, finite_empty, by simp⟩
  | insert _ _ ih =>
    rw [biUnion_insert]
    exact (hS _ (mem_insert _ _)).union (ih fun i hi => hS i (mem_insert_of_mem _ hi))

/-- The complement of an almost invariant set is almost invariant. -/
theorem IsAlmostInvariant.compl (h : IsAlmostInvariant H A) : IsAlmostInvariant H Aᶜ :=
  ⟨fun k hk => by rw [smul_set_compl, h.smul_eq k hk], fun x y =>
    (h.isHFinite y x).mono fun _ hg => ⟨not_not.1 hg.2, hg.1⟩⟩

/-- The complement of a nontrivial almost invariant set is one. -/
theorem IsNontrivial.compl (h : IsNontrivial H A) : IsNontrivial H Aᶜ := by
  obtain ⟨x, h₁, h₂⟩ := h.exists_not_isHFinite
  exact ⟨h.toIsAlmostInvariant.compl, x, h₂, by simpa using h₁⟩

/-- The elements that carry a point into a nontrivial almost invariant set do not form an `H`-finite
set, for every point. -/
theorem IsNontrivial.not_isHFinite (h : IsNontrivial H A) (x : X) :
    ¬ IsHFinite H {g : G | g • x ∈ A} := by
  obtain ⟨y, hy, -⟩ := h.exists_not_isHFinite
  refine fun hx => hy ((hx.union (h.isHFinite y x)).mono fun g hg => ?_)
  by_cases hgx : g • x ∈ A
  exacts [.inl hgx, .inr ⟨hg, hgx⟩]

/-- Over the trivial subgroup the small sets are the finite ones. -/
theorem isHFinite_bot {G : Type*} [Group G] {S : Set G} : IsHFinite ⊥ S ↔ S.Finite :=
  ⟨fun ⟨_, hF, hS⟩ => hF.subset (by simpa using hS), fun h => ⟨S, h, by simp⟩⟩

/-- A set is finite over the kernel of a homomorphism exactly if its image is finite. -/
theorem isHFinite_ker_iff {Q : Type*} [Group Q] (f : G →* Q) {S : Set G} :
    IsHFinite f.ker S ↔ (f '' S).Finite := by
  constructor
  · rintro ⟨F, hF, hS⟩
    refine (hF.image f).subset ?_
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨k, hk, a, ha, rfl⟩ := hS hg
    exact ⟨a, ha, by rw [map_mul, show f k = 1 from hk, one_mul]⟩
  · intro h
    obtain ⟨F, -, hF⟩ := exists_subset_bijOn S f
    refine ⟨F, hF.finite_iff_finite.2 h, fun g hg => ?_⟩
    obtain ⟨a, ha, e⟩ := hF.surjOn (mem_image_of_mem f hg)
    exact ⟨g * a⁻¹, by simp [MonoidHom.mem_ker, e], a, ha, inv_mul_cancel_right g a⟩

/-- A translate `g S` is finite over the conjugate subgroup `g H g⁻¹` exactly if `S` is
`H`-finite. -/
theorem isHFinite_map_conj_iff (g : G) :
    IsHFinite (H.map (MulAut.conj g).toMonoidHom) (g • S) ↔ IsHFinite H S := by
  constructor
  · rintro ⟨F, hF, hS⟩
    refine ⟨(g⁻¹ * ·) '' F, hF.image _, fun s hs => ?_⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, f, hf, e⟩ := hS (smul_mem_smul_set hs)
    have e' : g * a * g⁻¹ * f = g * s := e
    exact ⟨a, ha, g⁻¹ * f, ⟨f, hf, rfl⟩, mul_left_cancel (a := g) (by simpa [mul_assoc] using e')⟩
  · rintro ⟨F, hF, hS⟩
    refine ⟨(g * ·) '' F, hF.image _, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨a, ha, f, hf, rfl⟩ := hS hs
    exact ⟨g * a * g⁻¹, ⟨a, ha, rfl⟩, g * f, ⟨f, hf, rfl⟩, by simp [mul_assoc]⟩

/-- The elements that carry a point into the translate `g C`. -/
theorem setOf_smul_mem_smul (g : G) (C : Set X) (x : X) :
    {k : G | k • x ∈ g • C} = g • {k : G | k • x ∈ C} := by
  ext k
  rw [mem_smul_set_iff_inv_smul_mem, mem_ofPred, mem_smul_set_iff_inv_smul_mem, smul_eq_mul,
    mem_ofPred, mul_smul]

/-- The translate of a nontrivial almost invariant set is one over the conjugate subgroup. -/
theorem IsNontrivial.smul (h : IsNontrivial H A) (g : G) :
    IsNontrivial (H.map (MulAut.conj g).toMonoidHom) (g • A) := by
  obtain ⟨x, h₁, h₂⟩ := h.exists_not_isHFinite
  refine ⟨⟨?_, fun x y => ?_⟩, x, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    conv_rhs => rw [← h.smul_eq a ha]
    simp [smul_smul]
  · refine ((isHFinite_map_conj_iff g).2 (h.isHFinite x y)).mono fun k hk => ?_
    rw [mem_smul_set_iff_inv_smul_mem]
    simpa [mem_smul_set_iff_inv_smul_mem, mul_smul] using hk
  · rwa [setOf_smul_mem_smul, isHFinite_map_conj_iff]
  · have e : {k : G | k • x ∉ g • A} = g • {k : G | k • x ∉ A} := by
      simpa [smul_set_compl] using setOf_smul_mem_smul g Aᶜ x
    rwa [e, isHFinite_map_conj_iff]

end Published2.AlmostInvariant
