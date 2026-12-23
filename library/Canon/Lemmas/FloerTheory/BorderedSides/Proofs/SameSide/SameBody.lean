/-
Two families of sets with the same body below a point.
-/
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide.LoopValues
import Canon.Lemmas.FloerAnalysis.ISO.Fingers
import Canon.Lemmas.Sutured.Slides.Systems

/-!
# The same body below a point

Two families of curves of a surface bound the same body below a point off both when off the
point each kills the other, and the loops at the point off the first family are, for the cocycles
that these curves kill, loops off the second.

## Main definitions

* `FloerTheory.BorderedSides.HaveSameBody`.

## Main results

* `FloerTheory.BorderedSides.isKilledBy_of_compl_singleton`: killing off a point is killing.
* `FloerTheory.BorderedSides.HaveSameBody.trans`, `FloerTheory.BorderedSides.HaveSameBody.image`.
-/

open Set Filter Topology FloerAnalysis
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FloerTheory.BorderedSides

open Sutured.Slides

variable {X : Type} [TopologicalSpace X] {κ κ' κ'' : Type}

/-- What a family kills off a point it kills. -/
theorem isKilledBy_of_compl_singleton {p : X} {A : κ → Set X} {S : Set X} (hS : p ∉ S)
    (h : IsKilledBy (fun i => (Subtype.val ⁻¹' A i : Set ({p}ᶜ : Set X))) (Subtype.val ⁻¹' S)) :
    IsKilledBy A S := by
  classical
  intro G _ φ hφ hA
  obtain ⟨u, hu⟩ := h G _ (isLocalCocycle_comap hφ continuous_subtype_val) fun i =>
    Killed.comap continuous_subtype_val ((hA i).mono (image_preimage_subset _ _))
  refine ⟨fun x => if hx : x ∈ ({p}ᶜ : Set X) then u ⟨x, hx⟩ else 1, fun x hx => ?_⟩
  have hsub : S ⊆ ({p}ᶜ : Set X) := fun y hy h => hS (h ▸ hy)
  have him : Subtype.val '' (Subtype.val ⁻¹' S : Set ({p}ᶜ : Set X)) = S := by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]
  have hmap := Topology.IsEmbedding.subtypeVal.map_nhdsWithin_eq
    (Subtype.val ⁻¹' S : Set ({p}ᶜ : Set X)) ⟨x, hsub hx⟩
  rw [him] at hmap
  rw [← hmap, eventually_map]
  filter_upwards [hu ⟨x, hsub hx⟩ hx] with y hy
  rw [dif_pos (hsub hx), dif_pos y.2]
  exact hy

/-- The families `A` and `B` have *the same body below* `p`: off `p` each kills the other, and
every loop at `p` off `A` takes the value of one off `B` in the cocycles that `B` kills. -/
structure HaveSameBody (p : X) (A : κ → Set X) (B : κ' → Set X) : Prop where
  /-- The point is off the first family. -/
  notMem_left : ∀ i, p ∉ A i
  /-- The point is off the second family. -/
  notMem_right : ∀ j, p ∉ B j
  /-- Off the point the second family kills the first. -/
  killed_left : ∀ i, IsKilledBy (fun j => (Subtype.val ⁻¹' B j : Set ({p}ᶜ : Set X)))
    (Subtype.val ⁻¹' A i)
  /-- Off the point the first family kills the second. -/
  killed_right : ∀ j, IsKilledBy (fun i => (Subtype.val ⁻¹' A i : Set ({p}ᶜ : Set X)))
    (Subtype.val ⁻¹' B j)
  /-- Loops off the first family are loops off the second. -/
  exists_loop : ∀ c : Path p p, (∀ t, c t ∉ ⋃ i, A i) → ∃ c' : Path p p, (∀ t, c' t ∉ ⋃ j, B j) ∧
    ∀ (G : Type) [Group G] (φ : X → X → G) (hφ : IsLocalCocycle φ), (∀ j, Killed φ (B j)) →
      hφ.holonomy p (Path.Homotopic.Quotient.mk c) = hφ.holonomy p (Path.Homotopic.Quotient.mk c')

variable {p : X} {A : κ → Set X} {B : κ' → Set X} {C : κ'' → Set X}

/-- The first family is killed by the second. -/
theorem HaveSameBody.isKilledBy_left (h : HaveSameBody p A B) (i : κ) : IsKilledBy B (A i) :=
  isKilledBy_of_compl_singleton (h.notMem_left i) (h.killed_left i)

/-- Having the same body is transitive. -/
theorem HaveSameBody.trans (h : HaveSameBody p A B) (h' : HaveSameBody p B C) :
    HaveSameBody p A C where
  notMem_left := h.notMem_left
  notMem_right := h'.notMem_right
  killed_left i := (h.killed_left i).trans h'.killed_left
  killed_right j := (h'.killed_right j).trans h.killed_right
  exists_loop c hc := by
    obtain ⟨c', hc', hv⟩ := h.exists_loop c hc
    obtain ⟨c'', hc'', hv'⟩ := h'.exists_loop c' hc'
    exact ⟨c'', hc'', fun G _ φ hφ hC =>
      (hv G φ hφ fun j => h'.isKilledBy_left j G φ hφ hC).trans (hv' G φ hφ hC)⟩

/-- Families with the same members have the same body below every point off them. -/
theorem HaveSameBody.of_forall_exists_eq (hA : ∀ i, p ∉ A i) (h : ∀ i, ∃ j, B j = A i)
    (h' : ∀ j, ∃ i, A i = B j) : HaveSameBody p A B where
  notMem_left := hA
  notMem_right j hj := let ⟨i, hi⟩ := h' j; hA i (hi ▸ hj)
  killed_left i := let ⟨j, hj⟩ := h i; hj ▸ isKilledBy_self _ j
  killed_right j := let ⟨i, hi⟩ := h' j; hi ▸ isKilledBy_self _ i
  exists_loop c hc := ⟨c, fun t ht =>
    let ⟨j, hj⟩ := mem_iUnion.1 ht
    let ⟨i, hi⟩ := h' j
    hc t (mem_iUnion.2 ⟨i, hi ▸ hj⟩), fun _ _ _ _ _ => rfl⟩

/-- A homeomorphism carries the same body below a point to the same body below its image. -/
theorem HaveSameBody.image (h : HaveSameBody p A B) (e : X ≃ₜ X) :
    HaveSameBody (e p) (fun i => e '' A i) fun j => e '' B j := by
  set r : ({p}ᶜ : Set X) ≃ₜ ({e p}ᶜ : Set X) :=
    e.sets (Set.ext fun x => by simp) with hr
  have hre : ∀ x, (r x : X) = e x := fun x => rfl
  have himg : ∀ S : Set X, r '' (Subtype.val ⁻¹' S) = Subtype.val ⁻¹' (e '' S) := fun S =>
    Set.ext fun y => ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ ⟨x, hx, (hre x).symm⟩, fun ⟨x, hx, hxy⟩ =>
      ⟨⟨x, fun hxp : x = p => y.2 (by rw [mem_singleton_iff, ← hxy, hxp])⟩, hx,
        Subtype.ext hxy⟩⟩
  have htrans : ∀ {μ : Type} {S : μ → Set X} {T : Set X},
      IsKilledBy (fun j : μ => (Subtype.val ⁻¹' S j : Set ({p}ᶜ : Set X))) (Subtype.val ⁻¹' T) →
      IsKilledBy (fun j : μ => (Subtype.val ⁻¹' (e '' S j) : Set ({e p}ᶜ : Set X)))
        (Subtype.val ⁻¹' (e '' T)) := fun {μ S T} hk G _ φ hφ hA => by
    rw [← himg]
    exact Killed.map_homeomorph r (hk G _ (isLocalCocycle_comap hφ r.continuous) fun j =>
      Killed.comap r.continuous (by rw [himg]; exact hA j))
  refine ⟨fun i => e.injective.mem_set_image.not.2 (h.notMem_left i),
    fun j => e.injective.mem_set_image.not.2 (h.notMem_right j),
    fun i => htrans (h.killed_left i), fun j => htrans (h.killed_right j),
    fun c hc => ?_⟩
  set c₀ : Path p p :=
    (c.map e.symm.continuous).cast (e.symm_apply_apply p).symm (e.symm_apply_apply p).symm
  have hc₀ : c₀.map e.continuous = c := Path.ext (funext fun t => e.apply_symm_apply (c t))
  obtain ⟨c', hc', hv⟩ := h.exists_loop c₀ fun t ht => hc t (by
    obtain ⟨i, hi⟩ := mem_iUnion.1 ht
    exact mem_iUnion.2 ⟨i, c₀ t, hi, e.apply_symm_apply (c t)⟩)
  refine ⟨c'.map e.continuous, fun t ht => hc' t ?_, fun G _ φ hφ hB => ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 ht
    exact mem_iUnion.2 ⟨j, e.injective.mem_set_image.1 hj⟩
  · rw [← hc₀, hφ.holonomy_map e.continuous, hφ.holonomy_map e.continuous]
    exact hv G _ (isLocalCocycle_comap hφ e.continuous) fun j => Killed.comap e.continuous (hB j)

end FloerTheory.BorderedSides

end
