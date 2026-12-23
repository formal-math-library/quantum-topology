/-
The division map of a principal bundle.
-/
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle

/-!
# The division map of a principal bundle

Let `P` be a principal `G`-bundle with projection `π`, the group acting on the right.  Two points
`p` and `q` of the total space over the same point of the base differ by exactly one element of
the group, the quotient `p⁻¹ q`.  For a topological group this quotient depends continuously on
the pair `(p, q)`, a point of the fibre product `{(p, q) | π p = π q}`.

## Main results

* `PrincipalBundle.smul_left_injective`: the action is free, so `p · g = p · g'` gives `g = g'`.
* `PrincipalBundle.continuous_of_smul_eq`: a map `d` on the fibre product with `p · d (p, q) = q`
  is continuous.
* `PrincipalBundle.continuous_fiberProduct_mk_smul`: the map `(p, g) ↦ (p, p · g)` to the fibre
  product is continuous.
-/

open Bundle MulOpposite Set

universe u

namespace PrincipalBundle

variable {G : Type*} [Group G] [TopologicalSpace G] {B : Type*} [TopologicalSpace B]
  (P : PrincipalBundle.{u} G B)

/-- The group acts freely on the total space of a principal bundle: an element is determined by
where it moves a point. -/
theorem smul_left_injective (p : P.E) : Function.Injective fun g : G ↦ op g • p := by
  intro g g' h
  have h1 : op (g * g'⁻¹) • p = p := by
    have h2 := congrArg (fun q : P.E ↦ op g'⁻¹ • q) h
    simp only [smul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul] at h2
    exact h2
  have h3 := P.eq_one_of_smul_eq h1
  rwa [mul_inv_eq_one] at h3

/-- The map `(p, g) ↦ (p, p · g)` from the product of the total space of a principal bundle and
the group to the fibre product of the total space with itself is continuous. -/
theorem continuous_fiberProduct_mk_smul :
    Continuous fun y : P.E × G ↦
      (⟨(y.1, op y.2 • y.1), (P.proj_smul _ _).symm⟩ :
        {x : P.E × P.E // P.proj x.1 = P.proj x.2}) :=
  (continuous_fst.prodMk ((continuous_op.comp continuous_snd).smul continuous_fst)).subtype_mk _

variable [IsTopologicalGroup G]

/-- The division map of a principal bundle of a topological group is continuous: a map `d` on the
fibre product of the total space with itself for which `p · d (p, q) = q` is continuous.  In a
local trivialisation that carries the action to right multiplication it is the quotient of the
coordinates in the group. -/
theorem continuous_of_smul_eq {d : {x : P.E × P.E // P.proj x.1 = P.proj x.2} → G}
    (hd : ∀ x, op (d x) • x.1.1 = x.1.2) : Continuous d := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨e, hb, he⟩ := P.exists_trivialization (P.proj x₀.1.1)
  have h1 : x₀.1.1 ∈ e.source := e.mem_source.mpr hb
  have h2 : x₀.1.2 ∈ e.source := e.mem_source.mpr (x₀.2 ▸ hb)
  have hc1 : ContinuousAt (fun x : {x : P.E × P.E // P.proj x.1 = P.proj x.2} ↦ (e x.1.1).2) x₀ :=
    ContinuousAt.comp (g := fun p : P.E ↦ (e p).2)
      (f := fun x : {x : P.E × P.E // P.proj x.1 = P.proj x.2} ↦ x.1.1)
      (continuous_snd.continuousAt.comp (e.continuousAt h1))
      (continuous_fst.comp continuous_subtype_val).continuousAt
  have hc2 : ContinuousAt (fun x : {x : P.E × P.E // P.proj x.1 = P.proj x.2} ↦ (e x.1.2).2) x₀ :=
    ContinuousAt.comp (g := fun p : P.E ↦ (e p).2)
      (f := fun x : {x : P.E × P.E // P.proj x.1 = P.proj x.2} ↦ x.1.2)
      (continuous_snd.continuousAt.comp (e.continuousAt h2))
      (continuous_snd.comp continuous_subtype_val).continuousAt
  refine (hc1.inv.mul hc2).congr ?_
  have hopen : ∀ᶠ x : {x : P.E × P.E // P.proj x.1 = P.proj x.2} in nhds x₀, x.1.1 ∈ e.source :=
    (continuous_fst.comp continuous_subtype_val).continuousAt.eventually
      (e.open_source.mem_nhds h1)
  filter_upwards [hopen] with x hx
  have h3 := he x.1.1 hx (d x)
  rw [hd x] at h3
  show ((e x.1.1).2)⁻¹ * (e x.1.2).2 = d x
  rw [h3, inv_mul_cancel_left]

end PrincipalBundle
