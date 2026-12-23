import Canon.Lemmas.ModularExtension.SVecSquare
import Canon.TensorCat.VecG.TwistedGroupAlgebra

/-!
# The algebra `δ_1 ⊕ δ_x` as a twisted group algebra

Let `x` be an element of order two of a group `G` and let `ω` be a 3-cocycle of `G` with trivial
values.  In the category of `G`-graded vector spaces the object `δ_1 ⊕ δ_x` with the algebra
structure `TensorCat.VecG.lineAlgMonObj`, whose multiplication is `TensorCat.VecG.lineAlgMul`, is
the twisted group algebra `TensorCat.VecG.twistedGroupAlgebra` of the subgroup `{1, x}` with the
cochain `1`.

The structure `lineAlgMonObj` is also defined for `x = 1`.  Then its object `δ_1 ⊕ δ_1` is not the
object of any twisted group algebra.

## Main definitions

* `Published.Links.LineAlgebra.algebraIso`: the isomorphism of algebras.

## Main statements

* `Published.Links.LineAlgebra.lineAlgMonObj`: the two algebras are isomorphic, by the map that
  sends the basis vector of degree `1` to that of `1` and the one of degree `x` to that of `x`.
* `Published.Links.LineAlgebra.lineAlgMul`: this map carries one multiplication to the other.
* `Published.Links.LineAlgebra.isEmpty_iso_subgroupObj`: the case `x = 1`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory
open scoped MonObj

namespace Published.Links.LineAlgebra

open TensorCat.VecG

variable {k : Type u} [Field k] {G : Type} [Group G] {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- If the cocycle has trivial values, the constant cochain `1` is admissible on every
subgroup. -/
theorem isTwistedCochain_one (hω : ∀ a b c, ω.1 a b c = 1) (L : Subgroup G) :
    IsTwistedCochain ω L fun _ _ => 1 := fun a b c => by simp [hω]

section Bijection

variable {x : G} (hx1 : x ≠ 1) (L : Subgroup G) (hL : (L : Set G) = {1, x})

/-- The two elements of the subgroup `{1, x}`: `false` stands for `1` and `true` for `x`. -/
def boolEquiv : Bool ≃ L :=
  Equiv.ofBijective (fun b => ⟨bif b then x else 1, by
    rw [← SetLike.mem_coe, hL]
    cases b <;> simp⟩) (by
    constructor
    · intro a b h
      have h' := congrArg Subtype.val h
      cases a <;> cases b
      · rfl
      · exact absurd h'.symm hx1
      · exact absurd h' hx1
      · rfl
    · rintro ⟨g, hg⟩
      rw [← SetLike.mem_coe, hL] at hg
      rcases hg with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩)

/-- The element of the subgroup that a truth value stands for. -/
theorem coe_boolEquiv (b : Bool) : (boolEquiv hx1 L hL b : G) = bif b then x else 1 := rfl

/-- The product of the subgroup `{1, x}` is the exclusive or of the truth values. -/
theorem boolEquiv_xor (hx : x * x = 1) (a b : Bool) :
    boolEquiv hx1 L hL (xor a b) = boolEquiv hx1 L hL a * boolEquiv hx1 L hL b := by
  apply Subtype.ext
  rw [Subgroup.coe_mul]
  simp only [coe_boolEquiv]
  cases a <;> cases b <;> simp [hx]

variable [Finite L]

/-- The bijection of basis vectors preserves the degree. -/
theorem degPreserving_boolEquiv :
    Obj.DegPreserving (lineAlg ω x) (subgroupObj ω L) (boolEquiv hx1 L hL) := fun _ => rfl

/-- The isomorphism from `δ_1 ⊕ δ_x` to `⊕_{a ∈ L} δ_a` for `L = {1, x}`, which sends basis vectors
to basis vectors. -/
def objIso : lineAlg ω x ≅ subgroupObj ω L :=
  monoIso (boolEquiv hx1 L hL) (degPreserving_boolEquiv hx1 L hL) fun _ => 1

/-- The isomorphism carries the unit of `δ_1 ⊕ δ_x` to the unit of the group algebra. -/
theorem lineAlgOne : TensorCat.VecG.lineAlgOne x ≫ (objIso (k := k) (ω := ω) hx1 L hL).hom =
    twistedOne ω L fun _ _ => 1 := by
  apply hom_ext
  intro i c
  classical
  refine (mat_comp_mono (TensorCat.VecG.lineAlgOne x) _ (degPreserving_boolEquiv hx1 L hL) _ i
    c).trans ?_
  rw [mat_lineAlgOne, mat_twistedOne]
  have h : (boolEquiv hx1 L hL).symm c = false ↔ c = 1 := by
    rw [Equiv.symm_apply_eq]
    rfl
  simp [h]

/-- **The multiplication of `δ_1 ⊕ δ_x`.**  For an element `x` of order two, the isomorphism
`δ_1 ⊕ δ_x ≅ ⊕_{a ∈ L} δ_a`, `L = {1, x}`, carries the multiplication `TensorCat.VecG.lineAlgMul`
to the multiplication of the twisted group algebra `TensorCat.VecG.twistedGroupAlgebra` with the
cochain `1`. -/
theorem lineAlgMul (hω : ∀ a b c, ω.1 a b c = 1) (hx : x * x = 1) :
    TensorCat.VecG.lineAlgMul x hx ≫ (objIso (k := k) (ω := ω) hx1 L hL).hom =
      ((objIso hx1 L hL).hom ⊗ₘ (objIso hx1 L hL).hom) ≫
        (twistedGroupAlgebra ω L _ (isTwistedCochain_one hω L)).mon.mul := by
  apply hom_ext
  rintro ⟨a, b⟩ c
  classical
  refine (mat_comp_mono (TensorCat.VecG.lineAlgMul x hx) _ (degPreserving_boolEquiv hx1 L hL) _
    (a, b) c).trans ?_
  rw [objIso, monoIso_hom, tensorHom_mono]
  refine Eq.trans ?_ (mat_mono_comp (X := lineAlg ω x ⊗ lineAlg ω x)
    (Y := subgroupObj ω L ⊗ subgroupObj ω L) _ _ _ (twistedMul ω L fun _ _ => 1) (a, b) c).symm
  rw [mat_lineAlgMul, mat_twistedMul]
  have h : xor a b = (boolEquiv hx1 L hL).symm c ↔
      boolEquiv hx1 L hL a * boolEquiv hx1 L hL b = c := by
    rw [Equiv.eq_symm_apply, boolEquiv_xor hx1 L hL hx]
  simp only [h, Units.val_one, mul_one, one_mul]
  rfl

/-- The isomorphism of algebras from `δ_1 ⊕ δ_x` to the twisted group algebra of the subgroup
`L = {1, x}` with the cochain `1`. -/
def algebraIso (hω : ∀ a b c, ω.1 a b c = 1) (hx : x * x = 1) :
    ({ X := lineAlg ω x, mon := TensorCat.VecG.lineAlgMonObj hω x hx } :
        Mon (TensorCat.VecG k ω)) ≅ twistedGroupAlgebra ω L _ (isTwistedCochain_one hω L) :=
  letI := TensorCat.VecG.lineAlgMonObj hω x hx
  Mon.mkIso (objIso hx1 L hL) (lineAlgOne hx1 L hL) (lineAlgMul hx1 L hL hω hx)

include hx1 hL in
open scoped Classical in
/-- **The algebra `δ_1 ⊕ δ_x`.**  Let the 3-cocycle `ω` have trivial values and let `x ≠ 1` satisfy
`x * x = 1`.  Then the algebra `δ_1 ⊕ δ_x` with the structure `TensorCat.VecG.lineAlgMonObj` is
isomorphic to the twisted group algebra `TensorCat.VecG.twistedGroupAlgebra` of the subgroup
`L = {1, x}` with the cochain `1`, by an isomorphism of algebras that sends the first basis vector
to that of `1` and the second one to that of `x`. -/
theorem lineAlgMonObj (hω : ∀ a b c, ω.1 a b c = 1) (hx : x * x = 1) :
    ∃ e : ({ X := lineAlg ω x, mon := TensorCat.VecG.lineAlgMonObj hω x hx } :
        Mon (TensorCat.VecG k ω)) ≅ twistedGroupAlgebra ω L _ (isTwistedCochain_one hω L),
      ∀ (b : Bool) (a : L), mat e.hom.hom b a = if (bif b then x else 1) = (a : G) then 1 else 0 :=
  ⟨algebraIso hx1 L hL hω hx, fun b a => by
    refine (mat_mono_apply (X := lineAlg ω x) (Y := subgroupObj ω L) (boolEquiv hx1 L hL)
      (degPreserving_boolEquiv hx1 L hL) _ b a).trans ?_
    refine if_congr (Subtype.ext_iff.trans ?_) rfl rfl
    rw [coe_boolEquiv]⟩

end Bijection

/-- For `x = 1` the object `δ_1 ⊕ δ_1` is not isomorphic to the underlying object of a twisted
group algebra: the basis vectors of the latter have different degrees. -/
theorem isEmpty_iso_subgroupObj (L : Subgroup G) [Finite L] :
    IsEmpty (lineAlg (k := k) ω 1 ≅ subgroupObj ω L) := by
  refine ⟨fun f => ?_⟩
  let o : (subgroupObj (k := k) ω L).ι := (1 : L)
  -- a basis vector of degree other than `1` would be sent to zero
  have hL : ∀ a : (subgroupObj (k := k) ω L).ι, a = o := fun a => by
    by_contra ha
    have h : mat (f.inv ≫ f.hom) a a = 1 := by rw [f.inv_hom_id, mat_id_apply_self]
    rw [mat_comp_apply, Finset.sum_eq_zero fun b _ => ?_] at h
    · exact zero_ne_one h
    · rw [mat_eq_zero f.hom (i := b) (j := a) fun e => ha ?_, mul_zero]
      refine Subtype.ext (e.symm.trans ?_)
      cases b <;> rfl
  -- so the two basis vectors of degree `1` have proportional images
  have hsum : ∀ b b' : (lineAlg (k := k) ω 1).ι,
      mat f.hom b o * mat f.inv o b' = mat (𝟙 (lineAlg (k := k) ω 1)) b b' := by
    intro b b'
    rw [← f.hom_inv_id, mat_comp_apply]
    symm
    refine Finset.sum_eq_single (f := fun a => mat f.hom b a * mat f.inv a b') o ?_ ?_
    · exact fun a _ ha => absurd (hL a) ha
    · intro h
      simp at h
  have h00 := hsum false false
  have h01 := hsum false true
  have h11 := hsum true true
  rw [mat_id_apply_self] at h00 h11
  rw [mat_id_apply_ne _ Bool.false_ne_true] at h01
  rcases mul_eq_zero.1 h01 with h | h
  · rw [h, zero_mul] at h00
    exact zero_ne_one h00
  · rw [h, mul_zero] at h11
    exact zero_ne_one h11

end Published.Links.LineAlgebra
