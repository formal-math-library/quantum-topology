import Canon.Lemmas.InfinityCat.CatTransfer.DescendedSegal
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal

/-!
# Full parts that meet the fibres

A set of objects of a coCartesian fibration that meets every class of objects of every fibre spans
a full part with an equivalent inclusion, which is a coCartesian fibration again, and symmetric
monoidal if the fibration is.

## Main definitions and results

* `InfinityCat.MeetsFibres q P`
* `InfinityCat.MeetsFibres.isSymmetricMonoidal`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- A set `P` of objects *meets the fibres of* `q` if every object has a coCartesian edge over an
identity, that is an equivalence in its fibre, to an object in `P`. -/
def MeetsFibres {X B : SSet.{u}} (q : X ⟶ B) (P : Set (X _⦋0⦌)) : Prop :=
  ∀ x, ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ X.δ 0 e ∈ P ∧ IsCoCartesianEdge q e ∧
    q.app _ e = B.σ 0 (q.app _ x)

namespace MeetsFibres

variable {X B : SSet.{u}} [Quasicategory B] {q : X ⟶ B} {P : Set (X _⦋0⦌)}

/-- The full part on objects that meet the fibres is a coCartesian fibration. -/
theorem isCoCartesianFibration (hP : MeetsFibres q P) (hq : IsCoCartesianFibration q) :
    IsCoCartesianFibration ((fullSubcomplex X P).ι ≫ q) := by
  refine ⟨⟨innerFibrations.comp_mem _ _ (innerFibration_fullSubcomplex_ι P).mem hq.1.mem⟩,
    fun x f hf => ?_⟩
  obtain ⟨e, he₁, he, hce⟩ := hq.2 x.1 f hf
  obtain ⟨g, hg₁, hgP, hcg, hg⟩ := hP (X.δ 0 e)
  have hσ₀ : B.δ 0 (B.σ 1 f) = q.app _ g := by
    rw [hg, δ_naturality_apply, he]
    exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl _
  obtain ⟨σ, h₂, h₀, hσ⟩ := exists_two_simplex_of_innerFibration hq.1 e g hg₁.symm (B.σ 1 f)
    ((δ_comp_σ_succ_apply (i := (1 : Fin 2)) f).trans he.symm) hσ₀
  have h₁ : X.δ 1 (X.δ 1 σ) = x.1 :=
    (δ_comp_δ_apply (S := X) (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl σ).symm.trans
      ((congrArg (X.δ 1) h₂).trans he₁)
  have h₁' : X.δ 0 (X.δ 1 σ) ∈ P :=
    ((δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl σ).trans
      (congrArg (X.δ 0) h₀)) ▸ hgP
  refine ⟨⟨X.δ 1 σ, mem_fullSubcomplex_of_edge (Edge.mk' _)
    (h₁ ▸ (vertex_mem_fullSubcomplex_iff _).1 x.2) h₁'⟩, Subtype.ext h₁, ?_,
    isCoCartesianEdge_fullSubcomplex_ι_comp q P _
      (IsCoCartesianEdge.long_of_triangle hq.1 σ (h₂ ▸ hce) (h₀ ▸ hcg))⟩
  exact (δ_naturality_apply q 1 σ).trans
    ((congrArg (B.δ 1) hσ).trans (δ_comp_σ_self_apply (i := (1 : Fin 2)) f))

/-- The inclusion of the full part is an equivalence. -/
theorem isEquivalence_ι (hP : MeetsFibres q P) (hq : IsCoCartesianFibration q) :
    IsEquivalence (fullSubcomplex X P).ι := by
  have := hq.1
  have : Quasicategory X := quasicategory_of_innerFibration q
  refine isEquivalence_fullSubcomplex_ι fun x => ?_
  obtain ⟨e, rfl, heP, hce, he⟩ := hP x
  obtain ⟨I⟩ := hce.invStruct_of_degenerate he
  exact ⟨_, heP, I.inv, ⟨_, _, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩⟩

/-- **The full part on objects that meet the fibres of a symmetric monoidal infinity-category is
a symmetric monoidal infinity-category.** -/
theorem isSymmetricMonoidal {q : X ⟶ NFin.{u}} (hP : MeetsFibres q P)
    (hq : IsSymmetricMonoidal q) : IsSymmetricMonoidal ((fullSubcomplex X P).ι ≫ q) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have h := hP.isCoCartesianFibration hq.isCoCartesianFibration
  obtain ⟨-, -, g, hg, -, h₁, h₂⟩ := CatTransfer.exists_inverse_preserving h
    hq.isCoCartesianFibration ((hP.isEquivalence_ι hq.isCoCartesianFibration).isEquivalenceOver h
      hq.isCoCartesianFibration rfl)
  exact hq.of_isEquivalenceOver h (e := g) ⟨hg, (fullSubcomplex X P).ι, rfl,
    CatTransfer.areNaturallyEquivalentOver_symm hq.isCoCartesianFibration h₂,
    CatTransfer.areNaturallyEquivalentOver_symm h h₁⟩

end MeetsFibres

end InfinityCat
