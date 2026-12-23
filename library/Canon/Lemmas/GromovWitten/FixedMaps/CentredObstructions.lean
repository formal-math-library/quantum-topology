/-
The obstructions to deformations with given values at the discs.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.CentredForms
import Canon.Lemmas.GromovWitten.FixedMaps.DiscResidues

/-!
# The obstructions with given values at the discs

Let discs be joined to the domain `C` of a fixed stable map `f` to the resolved conifold `X`, and
let `E` be the sheaf of the sections of `f^*TX` whose values at the discs lie in a space `V`.  The
spaces `H¹(C, E)` are the duals of the spaces of the differentials whose residues at the discs
vanish on `V`.  They are a natural representation of the torus.

## Main definition

* `GromovWitten.FixedMaps.NaturalRepresentation.centredObstructions`
-/

open Filter Module Topology GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

namespace AssembledMap

/-- The torus on the differentials with values in `f^*T^*X`. -/
def discAction (A : AssembledMap Γ m) (t : ℂ) (α : Fin 3 → ℂ) : Module.End ℂ A.map.DiscForms :=
  LinearMap.pi fun i => A.markAction t (-α i) (-lineDegree i) ∘ₗ LinearMap.proj i

theorem discResidue_discAction (A : AssembledMap Γ m) (t : ℂ) (α : Fin 3 → ℂ) (j : Fin h)
    (θ : A.map.DiscForms) (i : Fin 3) :
    A.map.discResidue j (A.discAction t α θ) i = -α i.rev * A.map.discResidue j θ i :=
  A.discResidue_markAction t (-α i.rev) (θ i.rev) j

/-- The residues of the image of a differential under the torus. -/
theorem discResidue_discAction_dotProduct (A : AssembledMap Γ m) (t : ℂ) (α : Fin 3 → ℂ)
    (j : Fin h) (θ : A.map.DiscForms) (w : Fin 3 → ℂ) :
    A.map.discResidue j (A.discAction t α θ) ⬝ᵥ w =
      -(A.map.discResidue j θ ⬝ᵥ fun i => α i.rev * w i) := by
  simp only [dotProduct, discResidue_discAction, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem discAction_mem_centredForms (A : AssembledMap Γ m) (t : ℂ) {α : Fin 3 → ℂ}
    {V : Submodule ℂ (Fin 3 → ℂ)} (hV : ∀ v ∈ V, (fun i => α i.rev * v i) ∈ V)
    {θ : A.map.DiscForms} (hθ : θ ∈ A.map.centredForms V) :
    A.discAction t α θ ∈ A.map.centredForms V :=
  StableMap.mem_centredForms.2 fun j w hw => by
    rw [A.discResidue_discAction_dotProduct, StableMap.mem_centredForms.1 hθ j _ (hV w hw),
      neg_zero]

/-- The pull-back of differentials with values in `f^*T^*X`. -/
def Iso.pullDiscForms {A A' : AssembledMap Γ m} (I : A.Iso A') :
    A'.map.DiscForms →ₗ[ℂ] A.map.DiscForms :=
  LinearMap.pi fun i => I.isIso.pullMarkForms (-lineDegree i) ∘ₗ LinearMap.proj i

theorem Iso.discResidue_pullDiscForms {A A' : AssembledMap Γ m} (I : A.Iso A') (j : Fin h)
    (θ : A'.map.DiscForms) : A.map.discResidue j (I.pullDiscForms θ) = A'.map.discResidue j θ :=
  funext fun i => I.discResidue_pullMarkForms (θ i.rev) j

theorem Iso.pullDiscForms_mem_centredForms {A A' : AssembledMap Γ m} (I : A.Iso A')
    {V : Submodule ℂ (Fin 3 → ℂ)} {θ : A'.map.DiscForms} (hθ : θ ∈ A'.map.centredForms V) :
    I.pullDiscForms θ ∈ A.map.centredForms V :=
  StableMap.mem_centredForms.2 fun j w hw => by
    rw [I.discResidue_pullDiscForms, StableMap.mem_centredForms.1 hθ j w hw]

end AssembledMap

/-- Differentials on assembled maps with values in `f^*T^*X` and poles at the discs **tend to** the
differential `θ₀`. -/
def TendsToDiscForm {A : AssembledMap Γ m} {D : ℕ → AssembledMap Γ m}
    (φ : ∀ v k, (A.part v).carrier → ((D k).part v).carrier) (θ : ∀ k, (D k).map.DiscForms)
    (θ₀ : A.map.DiscForms) : Prop :=
  ∀ i, TendsToMarkForm φ (fun k => θ k i) (θ₀ i)

variable (Γ m) in
/-- The **obstructions with values in `V` at the discs**, for a space `V` that the torus preserves:
the duals of the spaces of the differentials whose residues at the discs vanish on `V`. -/
def NaturalRepresentation.centredObstructions (t : ℂ) (α : Fin 3 → ℂ) (V : Submodule ℂ (Fin 3 → ℂ))
    (hV : ∀ v ∈ V, (fun i => α i.rev * v i) ∈ V) : NaturalRepresentation Γ m where
  space A := Dual ℂ (A.map.centredForms V)
  action A := -((A.discAction t α).restrict fun _ => A.discAction_mem_centredForms t hV).dualMap
  map I := (I.pullDiscForms.restrict fun _ => I.pullDiscForms_mem_centredForms).dualMap
  map_action I x := LinearMap.ext fun θ => congrArg (-x ·) (Subtype.ext (funext fun i =>
    I.markAction_pullMarkForms t (-α i) (-lineDegree i) (θ.1 i)))
  TendsTo {A D} φ x x₀ := ∀ ψ : ℕ → ℕ, StrictMono ψ →
    ∀ (θ : ∀ k, (D (ψ k)).map.centredForms V) (θ₀ : A.map.centredForms V),
      TendsToDiscForm (fun v k => φ v (ψ k)) (fun k => (θ k).1) θ₀.1 →
        Tendsto (fun k => x (ψ k) (θ k)) atTop (𝓝 (x₀ θ₀))

end GromovWitten.FixedMaps
