/-
The universal property of the fundamental group of a graph of groups.
-/
import Canon.Published3.BassSerre.FundamentalGroup

/-!
# The universal property of the fundamental group of a graph of groups

* `Published3.BassSerre.stableLetter_mul`, `Published3.BassSerre.stableLetter_of_mem`: the
  relations.
* `Published3.BassSerre.lift`: the homomorphism given by homomorphisms from the vertex groups and
  the images of the letters.
* `Published3.BassSerre.hom_ext`: a homomorphism is determined by these.
-/

universe u

namespace Published3.BassSerre

variable {Γ : BassSerre.GraphOfGroups.{u}} (T : Set Γ.E)

/-- The letter of an edge run backwards is the inverse. -/
@[simp]
theorem stableLetter_false (e : Γ.E) : stableLetter T (e, false) = (stableLetter T (e, true))⁻¹ :=
  rfl

/-- The letter of an edge conjugates one copy of the edge group to the other. -/
theorem stableLetter_mul (e : Γ.E) (c : Γ.edgeGroup e) :
    stableLetter T (e, true) * ofVertex T (Γ.head e) (Γ.ω e c) * (stableLetter T (e, true))⁻¹ =
      ofVertex T (Γ.tail e) (Γ.α e c) :=
  mul_inv_eq_one.1 (PresentedGroup.one_of_mem (rels := relations Γ T) (Or.inl (Or.inr ⟨e, c, rfl⟩)))

/-- The letter of an edge of the tree is trivial. -/
theorem stableLetter_of_mem {e : Γ.E} (he : e ∈ T) (b : Bool) : stableLetter T (e, b) = 1 := by
  have h : stableLetter T (e, true) = 1 :=
    PresentedGroup.one_of_mem (rels := relations Γ T) (Or.inr ⟨e, he, rfl⟩)
  cases b
  · rw [stableLetter_false, h, inv_one]
  · exact h

variable {T} {H : Type*} [Group H]

/-- The homomorphism from the fundamental group given by its values at the generators. -/
def lift (f : ∀ v, Γ.vertexGroup v →* H) (t : Γ.E → H)
    (h : ∀ e c, t e * f (Γ.head e) (Γ.ω e c) * (t e)⁻¹ = f (Γ.tail e) (Γ.α e c))
    (hT : ∀ e ∈ T, t e = 1) : FundamentalGroup Γ T →* H :=
  PresentedGroup.toGroup (rels := relations Γ T) (f := Sum.elim (fun p => f p.1 p.2) t) (by
    rintro r ((⟨v, g, h', rfl⟩ | ⟨e, c, rfl⟩) | ⟨e, he, rfl⟩)
    · simp
    · simp [h]
    · simp [hT e he])

section lift

variable (f : ∀ v, Γ.vertexGroup v →* H) (t : Γ.E → H)
  (h : ∀ e c, t e * f (Γ.head e) (Γ.ω e c) * (t e)⁻¹ = f (Γ.tail e) (Γ.α e c))
  (hT : ∀ e ∈ T, t e = 1)

@[simp]
theorem lift_ofVertex (v : Γ.V) (g : Γ.vertexGroup v) :
    lift f t h hT (ofVertex T v g) = f v g :=
  PresentedGroup.toGroup.of _

@[simp]
theorem lift_stableLetter (e : Γ.E) : lift f t h hT (stableLetter T (e, true)) = t e :=
  PresentedGroup.toGroup.of _

end lift

/-- A homomorphism from the fundamental group is determined by its values at the generators. -/
theorem hom_ext {φ ψ : FundamentalGroup Γ T →* H}
    (h : ∀ v g, φ (ofVertex T v g) = ψ (ofVertex T v g))
    (h' : ∀ e, φ (stableLetter T (e, true)) = ψ (stableLetter T (e, true))) : φ = ψ :=
  PresentedGroup.ext (rels := relations Γ T) fun
    | .inl ⟨v, g⟩ => h v g
    | .inr e => h' e

end Published3.BassSerre
