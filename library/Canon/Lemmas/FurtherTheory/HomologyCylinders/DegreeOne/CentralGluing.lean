/-
Adding the central differences of path transports.
-/
import Canon.Lemmas.Covering.TransportGluing

/-!
# Adding central differences of path transports

Let two path transports `r` and `s` of a space differ from a third one `t` by central elements, `r`
on the paths in one open set and `s` on the paths in another one, where the two sets cover the
space.  Then the values `r * t⁻¹ * s` on the paths in one of the sets belong to a path transport.

## Main results

* `PathTransport.exists_of_central`
-/

open Set

noncomputable section

namespace PathTransport

variable {X : Type*} [TopologicalSpace X] {H : Type*} [Group H]

/-- The product of two values `a * c⁻¹ * e` and `b * d⁻¹ * f`, when `c` and `e` differ by a central
element. -/
theorem mul_inv_mul_of_left_central {a b c d e f : H} (h : c⁻¹ * e ∈ Subgroup.center H) :
    a * b * (c * d)⁻¹ * (e * f) = a * c⁻¹ * e * (b * d⁻¹ * f) := by
  have h' := Subgroup.mem_center_iff.1 h (b * d⁻¹)
  calc a * b * (c * d)⁻¹ * (e * f) = a * (b * d⁻¹ * (c⁻¹ * e)) * f := by group
    _ = a * c⁻¹ * e * (b * d⁻¹ * f) := by rw [h']; group

/-- The same when `b` and `d` differ by a central element. -/
theorem mul_inv_mul_of_right_central {a b c d e f : H} (h : b * d⁻¹ ∈ Subgroup.center H) :
    a * b * (c * d)⁻¹ * (e * f) = a * c⁻¹ * e * (b * d⁻¹ * f) := by
  have h' := Subgroup.mem_center_iff.1 h (c⁻¹ * e)
  calc a * b * (c * d)⁻¹ * (e * f) = a * (b * d⁻¹ * (c⁻¹ * e)) * f := by group
    _ = a * c⁻¹ * e * (b * d⁻¹ * f) := by rw [← h']; group

/-- **Adding the differences of path transports**: if `s` differs from `t` by central elements on
the paths in one open set and `r` does so on the paths in another, and these two sets cover the
space, then some path transport is `r`, corrected by the difference between `s` and `t`. -/
theorem exists_of_central {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (r s t : PathTransport X H)
    (hs : ∀ {x y : X} (p : Path x y), (∀ i, p i ∈ U) →
      (t.toFun p)⁻¹ * s.toFun p ∈ Subgroup.center H)
    (hr : ∀ {x y : X} (p : Path x y), (∀ i, p i ∈ V) →
      r.toFun p * (t.toFun p)⁻¹ ∈ Subgroup.center H) :
    ∃ ρ : PathTransport X H, ∀ {x y : X} (p : Path x y), ((∀ i, p i ∈ U) ∨ ∀ i, p i ∈ V) →
      ρ.toFun p = r.toFun p * (t.toFun p)⁻¹ * s.toFun p := by
  have hom : ∀ {x y : X} {p q : Path x y}, p.Homotopic q →
      r.toFun p * (t.toFun p)⁻¹ * s.toFun p = r.toFun q * (t.toFun q)⁻¹ * s.toFun q := fun h => by
    rw [r.map_homotopic h, s.map_homotopic h, t.map_homotopic h]
  let σ : PathTransport U H :=
    { toFun := fun p => r.toFun (p.map continuous_subtype_val) *
        (t.toFun (p.map continuous_subtype_val))⁻¹ * s.toFun (p.map continuous_subtype_val)
      map_trans := fun p q => by
        rw [Path.map_trans, map_trans, map_trans, map_trans]
        exact mul_inv_mul_of_left_central (hs (p.map continuous_subtype_val) fun i => (p i).2)
      map_homotopic := fun h => hom (h.map ⟨_, continuous_subtype_val⟩) }
  let σ' : PathTransport V H :=
    { toFun := fun p => r.toFun (p.map continuous_subtype_val) *
        (t.toFun (p.map continuous_subtype_val))⁻¹ * s.toFun (p.map continuous_subtype_val)
      map_trans := fun p q => by
        rw [Path.map_trans, map_trans, map_trans, map_trans]
        exact mul_inv_mul_of_right_central (hr (q.map continuous_subtype_val) fun i => (q i).2)
      map_homotopic := fun h => hom (h.map ⟨_, continuous_subtype_val⟩) }
  obtain ⟨ρ, ⟨h1, h2⟩, -⟩ := existsUnique_of_isOpen_union hU hV hUV σ σ' fun p hp hp' => rfl
  refine ⟨ρ, fun p hp => ?_⟩
  rcases hp with hp | hp
  · exact congrArg (fun θ : PathTransport U H => θ.toFun (p.subtypeMk hp)) h1
  · exact congrArg (fun θ : PathTransport V H => θ.toFun (p.subtypeMk hp)) h2

end PathTransport

end
