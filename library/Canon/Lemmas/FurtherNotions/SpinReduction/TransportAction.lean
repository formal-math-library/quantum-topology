/-
A group action on the double covering of a path transport.
-/
import Canon.Lemmas.Covering.Existence
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Data.Int.Order.Units
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.MulAction

/-!
# Lifting a group action to a double covering

Let a topological group `S` act from the right on a space `X`, and let `τ` be a path transport on
`X` with values in `{1, -1}`, so that `τ.Cover` is a double covering of `X`.  Let `κ` embed
`{1, -1}` in the centre of `S`, in the kernel of the action, such that every element of `S` is
joined to an element of the image of `κ`.  If the transport along `t ↦ x · δ t` is `ε * ε'` for
every path `δ` of `S` from `κ ε` to `κ ε'`, then the action of `S` lifts to the double covering,
and `κ (-1)` acts there by exchanging the two points of each fibre.

## Main definitions

* `FurtherNotions.SpinReduction.IsSpinTransport κ τ`: the condition on the path transport.
* `FurtherNotions.SpinReduction.IsSpinTransport.mulAction`: the action on the double covering.

## Main results

* `FurtherNotions.SpinReduction.IsSpinTransport.continuousSMul`: the action is continuous.
* `FurtherNotions.SpinReduction.IsSpinTransport.smul_centre`: the centre acts by the exchange.
-/

open Set Topology unitInterval MulOpposite

universe u v

namespace FurtherNotions.SpinReduction

section Transport

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G] (τ : PathTransport X G)

/-- The transport of a path depends only on its points. -/
theorem toFun_congr {x y x' y' : X} (γ : Path x y) (γ' : Path x' y') (h : ∀ t, γ t = γ' t) :
    τ.toFun γ = τ.toFun γ' := by
  obtain rfl : x = x' := by rw [← γ.source, ← γ'.source, h]
  obtain rfl : y = y' := by rw [← γ.target, ← γ'.target, h]
  rw [Path.ext (funext h)]

/-- The transport of a path that does not move is trivial. -/
theorem toFun_eq_one {x y : X} (γ : Path x y) (h : ∀ t, γ t = x) : τ.toFun γ = 1 := by
  rw [toFun_congr τ γ (Path.refl x) h, τ.map_refl]

/-- Transport around a square: along the bottom and then up the right side it is the same as up
the left side and then along the top. -/
theorem toFun_mul_of_square (F : I × I → X) (hF : Continuous F) {a b c d : X}
    (bottom : Path a b) (right : Path b d) (left : Path a c) (top : Path c d)
    (hb : ∀ t, bottom t = F (t, 0)) (hr : ∀ t, right t = F (1, t))
    (hl : ∀ t, left t = F (0, t)) (ht : ∀ t, top t = F (t, 1)) :
    τ.toFun bottom * τ.toFun right = τ.toFun left * τ.toFun top := by
  let f : C(I, X) := ⟨fun s => F (s, 0), by fun_prop⟩
  let g : C(I, X) := ⟨fun s => F (s, 1), by fun_prop⟩
  let H : f.Homotopy g :=
    { toFun := fun p => F (p.2, p.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  let p : Path (0 : I) 1 := ⟨⟨fun t => t, continuous_id⟩, rfl, rfl⟩
  have h := τ.map_homotopic (Path.Homotopic.map_trans_evalAt H p)
  rw [τ.map_trans, τ.map_trans] at h
  rw [toFun_congr τ bottom (p.map (map_continuous f)) hb,
    toFun_congr τ right (H.evalAt 1) hr, toFun_congr τ left (H.evalAt 0) hl,
    toFun_congr τ top (p.map (map_continuous g)) ht]
  exact h

end Transport

section Orbit

variable {X : Type u} [TopologicalSpace X] {S : Type v} [Group S] [TopologicalSpace S]
  [MulAction Sᵐᵒᵖ X] [ContinuousSMul Sᵐᵒᵖ X]

/-- The path `t ↦ x · δ t` of translates of the point `x` along a path `δ` of the group. -/
def orbitPath (x : X) {a b : S} (δ : Path a b) : Path (op a • x) (op b • x) :=
  δ.map (f := fun g => op g • x) (by fun_prop)

/-- The points of the path of translates. -/
@[simp]
theorem orbitPath_apply (x : X) {a b : S} (δ : Path a b) (t : I) :
    orbitPath x δ t = op (δ t) • x := rfl

variable (κ : ℤˣ →* S) (τ : PathTransport X ℤˣ)

/-- The condition under which the right action of `S` on `X` lifts to the double covering of the
path transport `τ` on `X`: the homomorphism `κ` from `{1, -1}` to `S` has central values that act
trivially on `X`, every element of `S` is joined to a value of `κ`, and the transport along the
path of translates of a point by a path of `S` from `κ ε` to `κ ε'` is `ε * ε'`. -/
structure IsSpinTransport : Prop where
  /-- The values of `κ` are central. -/
  comm : ∀ (ε : ℤˣ) (g : S), κ ε * g = g * κ ε
  /-- The values of `κ` act trivially. -/
  smul_eq : ∀ (ε : ℤˣ) (x : X), op (κ ε) • x = x
  /-- Every element is joined to a value of `κ`. -/
  joined : ∀ g : S, ∃ ε, Joined (κ ε) g
  /-- The transport along translates by a path between values of `κ`. -/
  transport : ∀ (ε ε' : ℤˣ) (δ : Path (κ ε) (κ ε')) (x : X),
    τ.toFun (orbitPath x δ) = ε * ε'

namespace IsSpinTransport

variable {κ τ} (hτ : IsSpinTransport κ τ)
include hτ

/-- The sign by which the element `g` of `S` moves the fibre of the double covering over `x`. -/
noncomputable def sign (x : X) (g : S) : ℤˣ :=
  (hτ.joined g).choose * τ.toFun (orbitPath x (hτ.joined g).choose_spec.somePath)

/-- The sign of `g` can be computed with any path from a value of `κ` to `g`. -/
theorem sign_eq (x : X) {g : S} (ε : ℤˣ) (δ : Path (κ ε) g) :
    hτ.sign x g = ε * τ.toFun (orbitPath x δ) := by
  set ε' := (hτ.joined g).choose
  set δ' : Path (κ ε') g := (hτ.joined g).choose_spec.somePath
  have h := hτ.transport ε ε' (δ.trans δ'.symm) x
  have h1 : τ.toFun (orbitPath x (δ.trans δ'.symm)) * τ.toFun (orbitPath x δ') =
      τ.toFun (orbitPath x δ) := by
    have h2 : orbitPath x (δ.trans δ'.symm) = (orbitPath x δ).trans (orbitPath x δ').symm := by
      rw [orbitPath, Path.map_trans, ← Path.map_symm]
      rfl
    rw [h2, τ.map_trans, mul_assoc, ← τ.map_trans,
      τ.map_homotopic ⟨(Path.Homotopy.reflSymmTrans (orbitPath x δ')).symm⟩, τ.map_refl, mul_one]
  rw [← h1, h, mul_assoc ε ε', ← mul_assoc ε ε, Int.units_mul_self, one_mul]
  rfl

/-- The sign of a central element. -/
theorem sign_centre (x : X) (ε : ℤˣ) : hτ.sign x (κ ε) = ε := by
  rw [hτ.sign_eq x ε (Path.refl _), toFun_eq_one τ _ fun _ => rfl, mul_one]

/-- The sign along a path of the group. -/
theorem sign_trans (x : X) {g h : S} (β : Path g h) :
    hτ.sign x h = hτ.sign x g * τ.toFun (orbitPath x β) := by
  obtain ⟨ε, ⟨δ⟩⟩ := hτ.joined g
  have h2 : orbitPath x (δ.trans β) = (orbitPath x δ).trans (orbitPath x β) := by
    rw [orbitPath, Path.map_trans]
    rfl
  rw [hτ.sign_eq x ε δ, hτ.sign_eq x ε (δ.trans β), h2, τ.map_trans, mul_assoc]

/-- The sign is a cocycle for the action. -/
theorem sign_mul [ContinuousMul S] (x : X) (g h : S) :
    hτ.sign x (g * h) = hτ.sign x g * hτ.sign (op g • x) h := by
  obtain ⟨ε, ⟨δ⟩⟩ := hτ.joined h
  have h1 : hτ.sign x (g * κ ε) = hτ.sign x g * ε := by
    obtain ⟨ε', ⟨δ'⟩⟩ := hτ.joined g
    let δ'' : Path (κ (ε' * ε)) (g * κ ε) :=
      (δ'.map (f := fun a => a * κ ε) (by fun_prop)).cast (map_mul κ ε' ε) rfl
    rw [hτ.sign_eq x (ε' * ε) δ'', hτ.sign_eq x ε' δ', toFun_congr τ (orbitPath x δ'')
      (orbitPath x δ') fun t => ?_, mul_assoc, mul_assoc, mul_comm ε]
    change op (δ' t * κ ε) • x = op (δ' t) • x
    rw [op_mul, mul_smul, hτ.smul_eq]
  let β : Path (g * κ ε) (g * h) := δ.map (f := fun a => g * a) (by fun_prop)
  rw [hτ.sign_trans x β, h1, hτ.sign_eq (op g • x) ε δ, mul_assoc]
  congr 2
  refine toFun_congr τ _ _ fun t => ?_
  change op (g * δ t) • x = op (δ t) • op g • x
  rw [op_mul, mul_smul]

/-- The sign along a path of the space. -/
theorem transport_mul_sign {x y : X} (α : Path x y) (g : S) :
    τ.toFun α * hτ.sign y g =
      hτ.sign x g * τ.toFun (α.map (f := fun z => op g • z) (by fun_prop)) := by
  obtain ⟨ε, ⟨δ⟩⟩ := hτ.joined g
  have h := toFun_mul_of_square τ (fun p : I × I => op (δ p.2) • α p.1) (by fun_prop)
    α ((orbitPath y δ).cast (hτ.smul_eq ε y).symm rfl)
    ((orbitPath x δ).cast (hτ.smul_eq ε x).symm rfl)
    (α.map (f := fun z => op g • z) (by fun_prop))
    (fun t => by simp [hτ.smul_eq]) (fun t => by simp) (fun t => by simp) (fun t => by simp)
  rw [τ.map_cast, τ.map_cast] at h
  rw [hτ.sign_eq y ε δ, hτ.sign_eq x ε δ, mul_left_comm, h, mul_assoc]

/-- The right action of `S` on the double covering of the path transport. -/
@[reducible]
noncomputable def mulAction [ContinuousMul S] : MulAction Sᵐᵒᵖ τ.Cover where
  smul a e := ⟨a • e.base, e.fiber * hτ.sign e.base a.unop⟩
  one_smul e := by
    have h1 : hτ.sign e.base (1 : S) = 1 := by
      rw [← map_one κ]
      exact hτ.sign_centre e.base 1
    refine PathTransport.Cover.ext (one_smul _ _) ?_
    change e.fiber * hτ.sign e.base (1 : S) = e.fiber
    rw [h1, mul_one]
  mul_smul a b e := by
    refine PathTransport.Cover.ext (mul_smul _ _ _) ?_
    change e.fiber * hτ.sign e.base (b.unop * a.unop) =
      e.fiber * hτ.sign e.base b.unop * hτ.sign (b • e.base) a.unop
    rw [hτ.sign_mul, mul_assoc]
    rfl

/-- The action lies over the action on the base. -/
theorem base_smul [ContinuousMul S] (a : Sᵐᵒᵖ) (e : τ.Cover) :
    letI := hτ.mulAction
    (a • e).base = a • e.base :=
  rfl

/-- A value of `κ` acts on the double covering as the sign. -/
theorem smul_centre [ContinuousMul S] (ε : ℤˣ) (e : τ.Cover) :
    letI := hτ.mulAction
    op (κ ε) • e = ε • e := by
  refine PathTransport.Cover.ext (hτ.smul_eq ε _) ?_
  change e.fiber * hτ.sign e.base (κ ε) = ε * e.fiber
  rw [hτ.sign_centre, mul_comm]

/-- The action on the double covering is continuous. -/
theorem continuousSMul [ContinuousMul S] [LocallyPathConnectedSpace S] :
    letI := hτ.mulAction
    ContinuousSMul Sᵐᵒᵖ τ.Cover := by
  let _ := hτ.mulAction
  refine ⟨continuous_def.2 fun W hW => isOpen_iff_mem_nhds.2 ?_⟩
  rintro ⟨a₀, e₀⟩ h0
  obtain ⟨U, hU, hxU, hs⟩ := hW (a₀ • e₀) h0
  have hmem : (fun p : Sᵐᵒᵖ × X => p.1 • p.2) ⁻¹' U ∈ 𝓝 (a₀, e₀.base) :=
    (hU.preimage continuous_smul).mem_nhds hxU
  obtain ⟨B, A, hBo, haB, hAo, hxA, hBA⟩ := mem_nhds_prod_iff'.1 hmem
  have hB' : IsOpen (op ⁻¹' B) := hBo.preimage continuous_op
  have hN : unop ⁻¹' pathComponentIn (op ⁻¹' B) a₀.unop ∈ 𝓝 a₀ :=
    ((hB'.pathComponentIn a₀.unop).preimage continuous_unop).mem_nhds
      (mem_pathComponentIn_self haB)
  refine Filter.mem_of_superset (prod_mem_nhds hN
    ((PathTransport.Cover.isOpen_sheet hAo e₀).mem_nhds
      (PathTransport.Cover.mem_sheet_self hxA))) ?_
  rintro ⟨a, e⟩ ⟨hβ, hα⟩
  obtain ⟨β, hβ⟩ : JoinedIn (op ⁻¹' B) a₀.unop a.unop := hβ
  obtain ⟨α, hα, he⟩ : ∃ δ : Path e₀.base e.base, range δ ⊆ A ∧ e.fiber = e₀.fiber * τ.toFun δ :=
    hα
  have hβ1 := hβ 1
  rw [β.target] at hβ1
  obtain ⟨δ, hδ, hτδ⟩ : ∃ δ : Path (a₀ • e₀.base) (a • e.base), range δ ⊆ U ∧
      τ.toFun δ = τ.toFun (orbitPath e₀.base β) *
        τ.toFun (α.map (f := fun z => op a.unop • z) (by fun_prop)) := by
    refine ⟨(orbitPath e₀.base β).trans (α.map (f := fun z => op a.unop • z) (by fun_prop)),
      ?_, τ.map_trans _ _⟩
    refine (Path.trans_range _ _).trans_subset (union_subset ?_ ?_)
    · rintro _ ⟨t, rfl⟩
      exact hBA (mk_mem_prod (hβ t) hxA)
    · rintro _ ⟨t, rfl⟩
      exact hBA (mk_mem_prod hβ1 (hα ⟨t, rfl⟩))
  refine hs ⟨δ, hδ, ?_⟩
  change e.fiber * hτ.sign e.base a.unop =
    e₀.fiber * hτ.sign e₀.base a₀.unop * τ.toFun δ
  rw [he, hτδ, mul_assoc, hτ.transport_mul_sign α a.unop, hτ.sign_trans e₀.base β]
  simp only [mul_assoc]

end IsSpinTransport

end Orbit

end FurtherNotions.SpinReduction
