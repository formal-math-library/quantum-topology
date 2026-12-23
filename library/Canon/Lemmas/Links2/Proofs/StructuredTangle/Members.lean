import Canon.Lemmas.Links2.Proofs.HigherBordism.Selection
import Canon.Lemmas.Links2.Proofs.StructuredTangle.Labelled
import Canon.TangleGeneral.Continuous.Proofs.Simplex

/-!
# Members of continuous families of labelled tangles

For a space `X` with a map `π` to the `k`-planes of `ℝ^k × ℝ^n`, the proofs consider tangles whose
points carry a point of `X` and a path of planes from the normal plane to its image, in families
that vary continuously over any space of parameters. Officially these are tangles with a structure
for the space of such pairs, in families that vary smoothly over an extended simplex. The tangles
are the same, and the official families are the continuous ones with smooth underlying bordisms.

## Main definitions

* `Published2.Links.StructuredTangle.members`: the members of an official family.

## Main results

* `Published2.Links.StructuredTangle.existsUnique_members_eq_of_isTangFamily`: each member of a
  continuous family is an official tangle with a structure.
* `Published2.Links.StructuredTangle.existsUnique_members_eq_iff`: which families are official.
-/

open Canon.Bordism HigherBord HigherTangle TangleGeneral.Continuous
open TangleGeneral.Labels (pathStart)
open Published2.StructuredTangle (Simplex)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace Published2.Links.StructuredTangle

variable {k n l : ℕ} {X P : Type} [TopologicalSpace X] [TopologicalSpace P] {π : C(X, Plane k n)}
  {K : Fin (k + n) → ℕ}

/-- The members of an official family of tangles whose structure records, for each point, a point of
`X` and a path from the normal plane to its image. -/
def members (σ : Simplex (r := 0) (pathStart π) K l) : ExtSimplex l → TangMember π K :=
  simplexMembers (simplexEquiv.symm σ)

/-- The points of a member are those of the official tangle. -/
theorem mem_union_members {σ : Simplex (r := 0) (pathStart π) K l} {s : ExtSimplex l}
    {e : Canon.Bordism.Ambient (k + n)} :
    e ∈ (members σ s).base.union ↔ e.1 = 0 ∧ toEuclid (k + n) e ∈ fibre σ.M s :=
  mem_union_stableTuple

/-- The label of a point of a member is the value of the official structure. -/
theorem label_members {σ : Simplex (r := 0) (pathStart π) K l} {s : ExtSimplex l}
    {e : Canon.Bordism.Ambient (k + n)} (h : e ∈ (members σ s).base.union) :
    (members σ s).label e =
      some ((σ.struct s).lift ⟨toEuclid (k + n) e, (mem_union_members.1 h).2⟩) :=
  label_simplexMembers_of_mem (simplexEquiv.symm σ) h

/-- **Families of labelled tangles.** Over an extended simplex the official families of tangles with
a structure are those continuous families of labelled tangles whose underlying bordisms vary
smoothly. -/
theorem existsUnique_members_eq_iff {v : ExtSimplex l → TangMember π K} :
    (∃! σ : Simplex (r := 0) (pathStart π) K l, members σ = v) ↔
      IsTangFamily v ∧ ∃ p : StablePBordTuple n (k + n) 1 K l,
        p.toFamily.member = fun s => (v s).base := by
  constructor
  · rintro ⟨σ, rfl, -⟩
    exact ⟨isTangFamily_simplexMembers _, stableTuple σ.toPBordSimplex, rfl⟩
  · rintro ⟨hv, hp⟩
    obtain ⟨σ, rfl⟩ := exists_simplexMembers_eq hv hp
    exact ⟨simplexEquiv σ, rfl, fun τ hτ =>
      simplexEquiv.symm.injective (simplexMembers_injective hτ)⟩

/-- **Labelled tangles.** Each member of a continuous family of labelled tangles, over any space of
parameters, is an official tangle with a structure. -/
theorem existsUnique_members_eq_of_isTangFamily {v : P → TangMember π K} (hv : IsTangFamily v)
    (s : P) : ∃! σ : Simplex (r := 0) (pathStart π) K 0, members σ (ExtSimplex.vertex 0) = v s := by
  have h := existsUnique_members_eq_iff.2 ⟨hv.comp (.const (ExtSimplex 0) s), ?_⟩
  · obtain ⟨σ, hσ, hu⟩ := h
    refine ⟨σ, congrFun hσ _, fun τ hτ => hu τ (funext fun t => ?_)⟩
    rw [ExtSimplex.eq_vertex_zero t]
    exact hτ
  · obtain ⟨F, hF⟩ := hv.isMemberFamily
    obtain ⟨r, σ, hσ, -⟩ := HigherBordism.exists_entry_selectMember F s 0
    refine ⟨⟨(σ.I, fun _ => Total.toInf '' σ.M), ⟨⟨r, fun _ => ⟨σ, rfl, rfl⟩⟩,
      fun β β' h => absurd (Subsingleton.elim β β') h⟩⟩, funext fun t => ?_⟩
    rw [ExtSimplex.eq_vertex_zero t]
    refine hσ.symm.trans (Eq.trans ?_ (congrFun hF s))
    exact FamilyMember.ext rfl rfl
      (funext fun β => congrArg (F.member s).part (Subsingleton.elim 0 β))

end Published2.Links.StructuredTangle
