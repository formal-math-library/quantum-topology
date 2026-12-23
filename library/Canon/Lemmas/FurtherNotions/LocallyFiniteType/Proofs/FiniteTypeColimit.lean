import Canon.Bridge.Proofs.InfinityCat.PointwiseColimit.FullPart
import Canon.Lemmas.InfinityCat.ColimitVertexMove
import Canon.Lemmas.FurtherNotions.LocallyFiniteType.FiniteHomology
import Canon.Lemmas.FurtherNotions.LocallyFiniteType.FiniteSubalgebras
import Canon.Lemmas.FurtherNotions.LocallyFiniteType.Proofs.FiniteExtension
import Canon.Lemmas.FurtherNotions.LocallyFiniteType.Proofs.SpecLaft
import Canon.Lemmas.FurtherNotions.LocallyFiniteType.Proofs.StrictValues

/-!
# Truncated algebras are filtered colimits of algebras almost of finite type

Let `k` be a Noetherian `ℚ`-algebra.  An `n`-truncated animated algebra over `k` has a model `B` by
a connective dg algebra that is zero above degree `n`: the stage `n` of a semifree model.  The
finitely generated dg subalgebras of `B` have finitely generated homology and vanish above degree
`n`, and `B` is their filtered union.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry I*, Chapter 2, Section 1.5.

## Main results

* `FurtherNotions.LocallyFiniteType.isFilteredColimitOfFinite`: the theorem.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat DerivedGeometry DerivedGeometry.animatedAlgebras

noncomputable section

namespace FurtherNotions.LocallyFiniteType

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The dg subalgebras of a connective algebra that is zero above degree `n` are `n`-truncated. -/
theorem isTruncated_subalgebras {B : CommDGAlgCat.{u} k} {n : ℕ} (hB : ∀ i < 0, B.obj.deg i = ⊥)
    (hn : ∀ i : ℤ, n < i → B.obj.deg i = ⊥) (C : DGSubalgebra B) :
    IsTruncated n ((ofDGAlgebras k).app (op ⦋0⦌) (nerveEquiv.symm ((subalgebras B).obj C))) :=
  isTruncated_ofDGAlgebras (fun i hi => deg_subalgebras_eq_bot B C (hB i hi))
    fun i hi => deg_subalgebras_eq_bot B C (hn i hi)

/-- The finitely generated dg subalgebras of a connective algebra are almost of finite type. -/
theorem isAlmostFiniteType_generated [IsNoetherianRing k] {B : CommDGAlgCat.{u} k}
    (hB : ∀ i < 0, B.obj.deg i = ⊥) (S : FiniteSets B) : IsAlmostFiniteType
      ((ofDGAlgebras k).app (op ⦋0⦌) (nerveEquiv.symm ((subalgebras B).obj (generated S)))) := by
  have hS : ∀ i < 0, ((subalgebras B).obj (generated S)).obj.deg i = ⊥ := fun i hi =>
    deg_subalgebras_eq_bot B (generated S) (hB i hi)
  have hS' : ∀ i : ℤ, i < 0 → ∀ a ∈ ((subalgebras B).obj (generated S)).obj.deg i, a = 0 :=
    fun i hi => (Submodule.eq_bot_iff _).1 (hS i hi)
  exact isAlmostFiniteType_ofDGAlgebras hS (finiteType_zeroHomology hS' (finiteType_generated B S))
    (hasFiniteHomology_of_finiteType hS' (finiteType_generated B S))

/-- **Every `n`-truncated animated algebra is a filtered colimit of `n`-truncated algebras almost
of finite type.** -/
theorem isFilteredColimitOfFinite [IsNoetherianRing k] {n : ℕ}
    (x : (truncated (k := k) n : SSet.{u + 1}) _⦋0⦌) : IsFilteredColimitOfFinite x := by
  have := animatedAlgebras.quasicategory k
  let P : Set ((animatedAlgebras k) _⦋0⦌) := {A | IsTruncated n A}
  have := InfinityCat.quasicategory_fullSubcomplex P
  have hi : SSet.IsFullInclusion (truncated (k := k) n).ι :=
    SSet.isFullInclusion_infinityCat_fullSubcomplex _
  -- a model that is zero above degree `n`
  obtain ⟨R, ε, hε⟩ := exists_semifreeModel x.1
  replace hε := (isInvertibleEdge_iff_edge ε).2 hε
  have hR := (isTruncated_iff_of_isInvertibleEdge ε hε).2
    ((vertex_mem_fullSubcomplex_iff (P := P) x.1).1 x.2)
  let B := postnikov R.2.deg_eq_bot n
  have hB : ∀ i < 0, B.obj.deg i = ⊥ := postnikov_connective _ n
  have hn : ∀ i : ℤ, n < i → B.obj.deg i = ⊥ := fun i hi =>
    (Submodule.eq_bot_iff _).2 fun _ ha => eq_zero_of_lt_deg _ hi ha
  obtain ⟨ε', hε'⟩ := exists_isInvertibleEdge_ofDGAlgebras R.2.deg_eq_bot hB
    (isHomologyBijective_postnikovMap hR)
  -- the colimit among all animated algebras
  obtain ⟨c, hc, hc'⟩ := (isColimitCocone_strictCocone
    (isElementColimit_generatedCocone B)).exists_of_invertible_edge ε' hε'
  replace hc' : InfinityCat.IsColimitCocone c ((toAnimated k).app (op ⦋0⦌) (algebraVertex R)) :=
    (toAnimated_algebraVertex R).symm ▸ hc'
  obtain ⟨h, hh, hh'⟩ := hc'.exists_of_invertible_edge ε hε
  have val : ∀ j, ∃ S : FiniteSets B, (ι₀ ≫ h).app (op ⦋0⦌) j =
      (ofDGAlgebras k).app (op ⦋0⦌) (nerveEquiv.symm ((subalgebras B).obj (generated S))) := by
    intro j
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective j
    rw [hh, hc]
    exact ⟨AsSmall.down.obj a, ι₀_strictCocone_app _ a⟩
  -- the colimit among the truncated ones
  obtain ⟨p, hp⟩ := hi.exists_lift (ι₀ ≫ h) fun v => by
    obtain ⟨S, hS⟩ := val v
    exact ⟨⟨_, (vertex_mem_fullSubcomplex_iff (P := P) _).2
      (isTruncated_subalgebras hB hn (generated S))⟩, hS.symm⟩
  obtain ⟨g, rfl⟩ := hi.exists_lift_cylinder h (a := p) (b := SSet.const x) hp.symm
    (hh'.1.trans (SSet.const_comp x (truncated (k := k) n).ι).symm)
  refine ⟨FiniteSets B, inferInstance, inferInstance, g, IsColimitCocone.of_fullInclusion hi hh',
    fun j => ?_⟩
  obtain ⟨S, hS⟩ := val j
  have hS' : ((ι₀ ≫ g).app (op ⦋0⦌) j).1 = _ := hS
  rw [hS']
  exact isAlmostFiniteType_generated hB S

end FurtherNotions.LocallyFiniteType
