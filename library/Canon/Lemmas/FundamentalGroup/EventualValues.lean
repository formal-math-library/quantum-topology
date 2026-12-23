/-
The values of homomorphisms on the groups of spaces that eventually contain a given space.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Algebra.Group.Opposite

/-!
# Eventual values on the loops of a limit space

Let spaces `Y z`, for a parameter `z`, eventually contain every compact part of a space `X`, and
let a homomorphism be given on the group of each of them.  Then every class of loops of `X` has
values under these homomorphisms for large `z`, and these multiply for large `z`: no homomorphism
on the group of `X` is needed.

## Main result

* `VanKampen.exists_eventual_values`: the statement above.
-/

open Set Filter unitInterval

namespace VanKampen

/-- The values of homomorphisms on the groups of spaces that eventually contain every compact
part of `X`, on the classes of loops of `X`: eventually multiplicative, and eventually equal to
the value on any loop with the same points. -/
theorem exists_eventual_values {E : Type*} [TopologicalSpace E] {X : Set E} {o : X} {Z : Type*}
    {l : Filter Z} {Y : Z → Set E} {o' : ∀ z, Y z} {H : Type*} [Group H]
    (ho : ∀ z, (o' z : E) = o) (hY : ∀ C, IsCompact C → C ⊆ X → ∀ᶠ z in l, C ⊆ Y z)
    (φ : ∀ z, (FundamentalGroup (Y z) (o' z))ᵐᵒᵖ →* H) :
    ∃ f : (FundamentalGroup X o)ᵐᵒᵖ → Z → H, (∀ g z, f g z ∈ (φ z).range) ∧
      (∀ g g', ∀ᶠ z in l, f (g * g') z = f g z * f g' z) ∧
      ∀ γ : Path o o, ∀ᶠ z in l, ∀ γ' : Path (o' z) (o' z), (∀ t, (γ' t : E) = γ t) →
        f (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) z =
          φ z (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ'))) := by
  classical
  choose rep hrep using fun g : (FundamentalGroup X o)ᵐᵒᵖ =>
    Quotient.exists_rep (FundamentalGroup.toPath g.unop)
  let move : ∀ (γ : Path o o) (z : Z), (∀ t, (γ t : E) ∈ Y z) → Path (o' z) (o' z) :=
    fun γ z h =>
      ⟨⟨fun t => ⟨γ t, h t⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩,
        Subtype.ext (by simp [ho]), Subtype.ext (by simp [ho])⟩
  let f : (FundamentalGroup X o)ᵐᵒᵖ → Z → H := fun g z =>
    if h : ∀ t, (rep g t : E) ∈ Y z then
      φ z (MulOpposite.op (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (move (rep g) z h))))
    else 1
  have key : ∀ γ : Path o o, ∀ᶠ z in l, ∀ γ' : Path (o' z) (o' z), (∀ t, (γ' t : E) = γ t) →
      f (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) z =
        φ z (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ'))) := by
    intro γ
    set g := MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) with hg
    obtain ⟨F⟩ : (rep g).Homotopic γ := Path.Homotopic.Quotient.eq.1 (hrep g)
    have hF : Continuous fun x => (F x : E) := continuous_subtype_val.comp F.continuous
    filter_upwards [hY _ (isCompact_range hF) (range_subset_iff.2 fun x => (F x).2)]
      with z hz γ' hγ'
    have hm : ∀ x, (F x : E) ∈ Y z := fun x => hz (mem_range_self x)
    have hr : ∀ t, (rep g t : E) ∈ Y z := fun t => by simpa using hm (0, t)
    simp only [f, dif_pos hr]
    refine congrArg (fun q => φ z (MulOpposite.op (FundamentalGroup.fromPath q)))
      (Path.Homotopic.Quotient.eq.2 ⟨{
        toFun := fun x => ⟨(F x : E), hm x⟩
        continuous_toFun := hF.subtype_mk _
        map_zero_left := fun t => Subtype.ext (by simp [move])
        map_one_left := fun t => Subtype.ext (by simp [hγ' t])
        prop' := fun s t ht => Subtype.ext (by
          rcases ht with rfl | rfl <;> simp [move]) }⟩)
  refine ⟨f, fun g z => ?_, fun g g' => ?_, key⟩
  · by_cases h : ∀ t, (rep g t : E) ∈ Y z
    · exact ⟨_, (dif_pos h : f g z = _).symm⟩
    · exact ⟨1, (map_one _).trans (dif_neg h : f g z = _).symm⟩
  · have e : MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((rep g).trans (rep g')))) = g * g' := by
      have h1 : MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (rep g))) =
          g := (congrArg (fun q => MulOpposite.op (FundamentalGroup.fromPath q)) (hrep g)).trans rfl
      have h2 : MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (rep g'))) =
          g' :=
        (congrArg (fun q => MulOpposite.op (FundamentalGroup.fromPath q)) (hrep g')).trans rfl
      conv_rhs => rw [← h1, ← h2]
      rfl
    filter_upwards [key ((rep g).trans (rep g')),
      hY _ (isCompact_range (continuous_subtype_val.comp (rep g).continuous))
        (range_subset_iff.2 fun t => (rep g t).2),
      hY _ (isCompact_range (continuous_subtype_val.comp (rep g').continuous))
        (range_subset_iff.2 fun t => (rep g' t).2)] with z h h₁ h₂
    have hr : ∀ t, (rep g t : E) ∈ Y z := fun t => h₁ (mem_range_self t)
    have hr' : ∀ t, (rep g' t : E) ∈ Y z := fun t => h₂ (mem_range_self t)
    rw [← e, h ((move (rep g) z hr).trans (move (rep g') z hr')) (fun t => by
      simp only [Path.trans_apply]
      split_ifs <;> rfl)]
    simp only [f, dif_pos hr, dif_pos hr', ← map_mul]
    rfl

end VanKampen
