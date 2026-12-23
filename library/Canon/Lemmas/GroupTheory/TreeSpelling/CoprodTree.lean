/-
The tree of a free product of two groups.
-/
import Canon.Lemmas.GroupTheory.TreeSpelling.FreeProduct
import Mathlib.Algebra.Group.Action.Sum

/-!
# The tree of a free product of two groups

In `A * B` the elements are the edges of a tree and the cosets of `A` and of `B` its vertices,
an element joining its two cosets.  So when `A` and `B` are locally indicable and an element is
conjugate into neither, its normal closure meets neither factor: the Freiheitssatz for free
products of locally indicable groups.

## Main results

* `TreeSpelling.CoprodTree.tree`: the tree.
* `TreeSpelling.CoprodTree.eq_one_of_inr_mem_normalClosure`: the Freiheitssatz for a factor.

This file contains lemmas and auxiliary definitions only.
-/

namespace TreeSpelling.CoprodTree

open NormalSurfaces.Haken Monoid

variable (A B : Type*) [Group A] [Group B]

/-- The vertices: cosets of the two factors. -/
abbrev Vertex :=
  (Coprod A B ⧸ (Coprod.inl : A →* Coprod A B).range) ⊕
    (Coprod A B ⧸ (Coprod.inr : B →* Coprod A B).range)

variable {A B}

/-- The ends of the edge `g`. -/
def edgeEnds (g : Coprod A B) (b : Bool) : Vertex A B :=
  if b then .inr (QuotientGroup.mk g) else .inl (QuotientGroup.mk g)

open scoped Classical in
/-- The indicator of one element, modulo two. -/
noncomputable def mark (y : Coprod A B) : Coprod A B → ZMod 2 := fun e => if e = y then 1 else 0

theorem mark_inv_mul (x y e : Coprod A B) : mark y (x⁻¹ * e) = mark (x * y) e := by
  by_cases h : e = x * y <;> simp [mark, inv_mul_eq_iff_eq_mul, h]

/-- The crossed homomorphism that counts, modulo two, the edges on the way from the coset of `A`
at `1` to that at the element. -/
noncomputable def crossedHom :
    Coprod A B →*
      Multiplicative (Coprod A B → ZMod 2) ⋊[CoprodInt.shiftHom (Coprod A B)] Coprod A B :=
  Coprod.lift (SemidirectProduct.inr.comp Coprod.inl)
    (MonoidHom.mk' (fun b => ⟨Multiplicative.ofAdd (mark 1 + mark (Coprod.inr b)), Coprod.inr b⟩)
      fun b b' => SemidirectProduct.ext (by
        refine Multiplicative.toAdd.injective (funext fun e => ?_)
        show mark 1 e + mark (Coprod.inr (b * b')) e = mark 1 e + mark (Coprod.inr b) e +
          (mark 1 ((Coprod.inr b)⁻¹ * e) + mark (Coprod.inr b') ((Coprod.inr b)⁻¹ * e))
        rw [mark_inv_mul, mark_inv_mul, mul_one, ← map_mul, add_assoc, ← add_assoc (mark (Coprod.inr b) e), CharTwo.add_self_eq_zero,
          zero_add]) (map_mul _ _ _))

theorem crossedHom_right (g : Coprod A B) : (crossedHom g).right = g := by
  have h : SemidirectProduct.rightHom.comp crossedHom = MonoidHom.id (Coprod A B) := by
    refine Coprod.hom_ext (MonoidHom.ext fun a => ?_) (MonoidHom.ext fun b => ?_)
    · show ((crossedHom (Coprod.inl a)).right) = Coprod.inl a
      simp [crossedHom]
    · show ((crossedHom (Coprod.inr b)).right) = Coprod.inr b
      simp [crossedHom]
  exact DFunLike.congr_fun h g

/-- The number of crossings of the edge `e`, modulo two. -/
noncomputable def parity (g e : Coprod A B) : ZMod 2 := (crossedHom g).left.toAdd e

theorem parity_mul_inl (g : Coprod A B) (a : A) (e : Coprod A B) :
    parity (g * Coprod.inl a) e = parity g e := by
  have h : (crossedHom (Coprod.inl a : Coprod A B)).left = 1 := by simp [crossedHom]
  simp [parity, map_mul, SemidirectProduct.mul_left, h]

theorem parity_mul_inr (g : Coprod A B) (b : B) (e : Coprod A B) :
    parity (g * Coprod.inr b) e = parity g e + (mark g e + mark (g * Coprod.inr b) e) := by
  have h : (crossedHom (Coprod.inr b : Coprod A B)).left =
      Multiplicative.ofAdd (mark 1 + mark (Coprod.inr b)) := by simp [crossedHom]
  simp only [parity, map_mul, SemidirectProduct.mul_left, crossedHom_right, h]
  rw [toAdd_mul, Pi.add_apply]
  congr 1
  show mark 1 (g⁻¹ * e) + mark (Coprod.inr b) (g⁻¹ * e) = _
  rw [mark_inv_mul, mark_inv_mul, mul_one]

/-- The side of a vertex on an edge. -/
noncomputable def side (e : Coprod A B) : Vertex A B → Bool :=
  Sum.elim
    (Quotient.lift (fun g => decide (parity g e + parity e e = 1)) fun g g' h => by
      obtain ⟨a, ha⟩ := QuotientGroup.leftRel_apply.1 h
      rw [show g' = g * Coprod.inl a by rw [ha, mul_inv_cancel_left], parity_mul_inl])
    (Quotient.lift (fun g => decide (parity g e + mark g e + parity e e = 1)) fun g g' h => by
      obtain ⟨b, hb⟩ := QuotientGroup.leftRel_apply.1 h
      rw [show g' = g * Coprod.inr b by rw [hb, mul_inv_cancel_left], parity_mul_inr,
        ← add_assoc (parity g e), add_assoc (parity g e + mark g e),
        CharTwo.add_self_eq_zero, add_zero])

variable (A B) in
/-- **The tree of the free product.** -/
noncomputable def tree : FreeTree (Coprod A B) (Coprod A B) (Vertex A B) where
  ends := edgeEnds
  colour := side
  colour_self e b := by
    cases b
    · show decide (parity e e + parity e e = 1) = false
      simp [CharTwo.add_self_eq_zero]
    · show decide (parity e e + mark e e + parity e e = 1) = true
      simp [mark, add_comm (parity e e) 1, add_assoc, CharTwo.add_self_eq_zero]
  colour_other e f hf b := by
    have h : ∀ c : Bool, side e (edgeEnds f c) = decide (parity f e + parity e e = 1) := fun c => by
      cases c
      · rfl
      · show decide (parity f e + mark f e + parity e e = 1) = _
        simp [mark, Ne.symm hf]
    exact (h b).trans (h (!b)).symm
  ends_smul g e b := by cases b <;> rfl
  connected x y := by
    let ends : Coprod A B → Bool → Vertex A B := edgeEnds
    have hwalk : ∀ (g h : Coprod A B),
        ∃ l, IsEdgeWalk ends (.inl (QuotientGroup.mk h)) l (.inl (QuotientGroup.mk (h * g))) := by
      intro g
      induction g using Coprod.induction_on with
      | inl a => exact fun h => ⟨[], by simp⟩
      | inr b => exact fun h => ⟨[(h, true), (h * Coprod.inr b, false)], rfl, by
          show Sum.inr (QuotientGroup.mk (h * Coprod.inr b)) = Sum.inr (QuotientGroup.mk h)
          simp, rfl⟩
      | mul u v hu hv =>
        intro h
        obtain ⟨l, hl⟩ := hu h
        obtain ⟨m, hm⟩ := hv (h * u)
        exact ⟨l ++ m, hl.append (by rwa [← mul_assoc])⟩
    have hall : ∀ g h : Coprod A B,
        ∃ l, IsEdgeWalk ends (.inl (QuotientGroup.mk g)) l (.inl (QuotientGroup.mk h)) :=
      fun g h => by simpa using hwalk (g⁻¹ * h) g
    rcases x with x | x <;> rcases y with y | y <;>
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x <;>
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y <;> obtain ⟨l, hl⟩ := hall g h
    · exact ⟨l, hl⟩
    · exact ⟨l ++ [(h, true)], hl.append ⟨rfl, rfl⟩⟩
    · exact ⟨(g, false) :: l, rfl, hl⟩
    · exact ⟨(g, false) :: (l ++ [(h, true)]), rfl, hl.append ⟨rfl, rfl⟩⟩
  free g e h := mul_eq_right.1 h

/-- A subgroup conjugate into the image of a locally indicable group is locally indicable. -/
theorem isLocallyIndicable_of_conj_mem {G D : Type*} [Group G] [Group D]
    (hD : IsLocallyIndicable D) {f : D →* G} (hf : Function.Injective f) (S : Subgroup G) (g : G)
    (h : ∀ x ∈ S, g⁻¹ * x * g ∈ f.range) : IsLocallyIndicable S := by
  let φ := (MulAut.conj g⁻¹).toMonoidHom.comp S.subtype
  have hφ : ∀ x, φ x ∈ f.range := fun x => by simpa [φ, mul_assoc] using h x x.2
  refine hD.of_injective ((MonoidHom.ofInjective hf).symm.toMonoidHom.comp
    (φ.codRestrict _ hφ)) fun x y hxy => Subtype.ext ?_
  simpa [φ] using congrArg Subtype.val ((MonoidHom.ofInjective hf).symm.injective hxy)

theorem stabilizer_isLocallyIndicable (hA : IsLocallyIndicable A) (hB : IsLocallyIndicable B)
    (v : Vertex A B) : IsLocallyIndicable ↥(MulAction.stabilizer (Coprod A B) v) := by
  rcases v with v | v <;> obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v
  · refine isLocallyIndicable_of_conj_mem hA Coprod.inl_injective _ g fun x hx => ?_
    simpa [mul_assoc] using
      QuotientGroup.eq.1 (Sum.inl.inj (MulAction.mem_stabilizer_iff.1 hx)).symm
  · refine isLocallyIndicable_of_conj_mem hB Coprod.inr_injective _ g fun x hx => ?_
    simpa [mul_assoc] using
      QuotientGroup.eq.1 (Sum.inr.inj (MulAction.mem_stabilizer_iff.1 hx)).symm

/-- **The Freiheitssatz for a factor.** The normal closure of an element conjugate into neither
factor meets the second factor trivially. -/
theorem eq_one_of_inr_mem_normalClosure (hA : IsLocallyIndicable A) (hB : IsLocallyIndicable B)
    {r : Coprod A B} (hrA : ∀ g, g⁻¹ * r * g ∉ (Coprod.inl : A →* Coprod A B).range)
    (hrB : ∀ g, g⁻¹ * r * g ∉ (Coprod.inr : B →* Coprod A B).range) {b : B}
    (hb : Coprod.inr b ∈ Subgroup.normalClosure ({r} : Set (Coprod A B))) : b = 1 := by
  have hfix : ∀ v : Vertex A B, r • v ≠ v := by
    rintro (v | v) h <;> obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v
    · exact hrA g (by simpa [mul_assoc] using QuotientGroup.eq.1 (Sum.inl.inj h).symm)
    · exact hrB g (by simpa [mul_assoc] using QuotientGroup.eq.1 (Sum.inr.inj h).symm)
  have h := (tree A B).stabilizer_inf_normalClosure (stabilizer_isLocallyIndicable hA hB) hfix
    (.inr ((1 : Coprod A B) : _ ⧸ _))
  have hb' : (Coprod.inr b : Coprod A B) ∈ (⊥ : Subgroup (Coprod A B)) :=
    h ▸ Subgroup.mem_inf.2 ⟨MulAction.mem_stabilizer_iff.2 (congrArg Sum.inr (QuotientGroup.eq.2
      (by simp))), hb⟩
  exact (map_eq_one_iff _ Coprod.inr_injective).1 (Subgroup.mem_bot.1 hb')

end TreeSpelling.CoprodTree
