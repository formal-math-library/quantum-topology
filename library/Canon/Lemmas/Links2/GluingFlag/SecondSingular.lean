/-
The second barycentric subdivision of a gluing of tetrahedra is a singular manifold.
-/
import Canon.Lemmas.Links2.GluingFlag.SecondSubdivision
import Canon.Lemmas.SimplicialComplex.Gluing

/-!
# The second barycentric subdivision is a singular manifold

The second barycentric subdivision of a gluing of finitely many tetrahedra is a simplicial complex
in which every triangle lies on two tetrahedra and the tetrahedra around an edge form a cycle.

## Main results

* `Published2.GluingFlag.secondTetrahedron`: the tetrahedra of the second subdivision.
* `Published2.GluingFlag.isSingularManifold_secondComplex`: it is a singular manifold.
-/

noncomputable section

namespace Published2.GluingFlag

universe u

open Equiv

variable {τ : Type u} {g : TetrahedralGluing τ}

/-- The vertices of the tetrahedron of the second subdivision that is the flag `Φ` of the first. -/
def secondTetrahedron (g : TetrahedralGluing τ) (Φ : Flag (Flag τ)) :
    Finset (simplices (barycentricSubdivision g)) :=
  Finset.univ.map ⟨secondVertex g Φ, (strictMono_secondVertex Φ).injective⟩

theorem secondVertex_mem {Φ Ψ : Flag (Flag τ)} {i : Fin 4} :
    secondVertex g Φ i ∈ secondTetrahedron g Ψ ↔ secondVertex g Φ i = secondVertex g Ψ i := by
  refine Finset.mem_map.trans ⟨fun ⟨j, _, h⟩ => ?_, fun h => ⟨i, Finset.mem_univ i, h.symm⟩⟩
  obtain rfl := eq_of_secondVertex_eq h
  exact h.symm

theorem card_secondTetrahedron (Φ : Flag (Flag τ)) : (secondTetrahedron g Φ).card = 4 := by
  rw [secondTetrahedron, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem secondTetrahedron_mem (Φ : Flag (Flag τ)) :
    secondTetrahedron g Φ ∈ (secondComplex g).faces :=
  mem_secondComplex_iff.2 ⟨Φ, _, Finset.univ_nonempty, rfl⟩

/-- The simplices with four vertices are the tetrahedra. -/
theorem exists_secondTetrahedron_eq {c : Finset (simplices (barycentricSubdivision g))}
    (hc : c ∈ (secondComplex g).faces) (h4 : c.card = 4) : ∃ Φ, secondTetrahedron g Φ = c := by
  obtain ⟨Φ, J, -, rfl⟩ := mem_secondComplex_iff.1 hc
  rw [Finset.card_map] at h4
  obtain rfl := Finset.eq_univ_of_card J (h4.trans (Fintype.card_fin 4).symm)
  exact ⟨Φ, rfl⟩

/-- A tetrahedron and its neighbour do not have the vertex in common at which they differ. -/
theorem secondVertex_adjacent_ne (j : Fin 4) (Φ : Flag (Flag τ)) :
    secondVertex g (adjacent (barycentricSubdivision g) j Φ) j ≠ secondVertex g Φ j := by
  intro h
  refine adjacent_ne (g := barycentricSubdivision g) j Φ
    (eq_of_mk_eq (g := barycentricSubdivision g) (J := ∅) (f := id) (fun _ h => h.elim)
      (mk_eq_of_secondVertex_eq (by simp) fun i _ => ?_))
  rcases eq_or_ne i j with rfl | hij
  · exact h
  · exact secondVertex_adjacent hij Φ

/-- The tetrahedra of the second subdivision with a given triangle are neighbours. -/
theorem eq_or_eq_adjacent {Φ Ψ : Flag (Flag τ)} {j : Fin 4}
    (h : ∀ i ≠ j, secondVertex g Φ i = secondVertex g Ψ i) :
    Ψ = Φ ∨ Ψ = adjacent (barycentricSubdivision g) j Φ := by
  have key := eq_of_mk_eq (g := barycentricSubdivision g) (J := {j})
    (f := fun Ψ => Ψ = Φ ∨ Ψ = adjacent (barycentricSubdivision g) j Φ) (fun i hi Ψ => ?_)
    (mk_eq_of_secondVertex_eq (Set.nonempty_compl_of_nontrivial j) fun i hi => h i hi)
  · exact key.mp (Or.inl rfl)
  · obtain rfl : i = j := hi
    have hinv : ∀ Ψ, adjacent (barycentricSubdivision g) i
        (adjacent (barycentricSubdivision g) i Ψ) = Ψ :=
      (adjacent (barycentricSubdivision g) i).symm_apply_apply
    refine propext ⟨?_, ?_⟩
    · rintro (h | h)
      · exact Or.inr ((hinv Ψ).symm.trans (congrArg _ h))
      · exact Or.inl ((Equiv.injective _) h)
    · rintro (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl (hinv Φ)

theorem finite_simplices [Finite τ] : (simplices (barycentricSubdivision g)).Finite :=
  (Set.finite_range fun x : Flag τ × Finset (Fin 4) =>
    EdgeDegree.simplex (barycentricSubdivision g) x.1 x.2).subset
      fun _ ⟨F, s, _, h⟩ => ⟨(F, s), h⟩

/-- Every triangle of the second subdivision lies on exactly two tetrahedra. -/
theorem ncard_secondTetrahedron {c : Finset (simplices (barycentricSubdivision g))}
    (hc : c ∈ (secondComplex g).faces) (h3 : c.card = 3) :
    {t | t ∈ (secondComplex g).faces ∧ c ⊆ t ∧ t.card = 4}.ncard = 2 := by
  obtain ⟨Φ, J, -, rfl⟩ := mem_secondComplex_iff.1 hc
  rw [Finset.card_map] at h3
  obtain ⟨j, hj⟩ : ∃ j, Jᶜ = {j} := Finset.card_eq_one.1 (by rw [Finset.card_compl, h3]; rfl)
  have hJ : ∀ i, i ∈ J ↔ i ≠ j := fun i => by
    rw [← not_iff_not, ← Finset.mem_compl, hj, Finset.mem_singleton, not_not]
  refine Set.ncard_eq_two.2 ⟨secondTetrahedron g Φ,
    secondTetrahedron g (adjacent (barycentricSubdivision g) j Φ), fun h => ?_, ?_⟩
  · have hm := secondVertex_mem.2 (rfl : secondVertex g Φ j = _)
    rw [h, secondVertex_mem] at hm
    exact secondVertex_adjacent_ne j Φ hm.symm
  · ext t
    constructor
    · rintro ⟨ht, hs, h4⟩
      obtain ⟨Ψ, rfl⟩ := exists_secondTetrahedron_eq ht h4
      refine (eq_or_eq_adjacent fun i hi => secondVertex_mem.1 (hs ?_)).imp
        (congrArg _) (congrArg _)
      exact Finset.mem_map_of_mem _ ((hJ i).2 hi)
    · rintro (rfl | rfl)
      · exact ⟨secondTetrahedron_mem Φ, Finset.map_subset_map.2 J.subset_univ,
          card_secondTetrahedron Φ⟩
      · refine ⟨secondTetrahedron_mem _, fun x hx => ?_, card_secondTetrahedron _⟩
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx
        exact secondVertex_mem.2 (secondVertex_adjacent ((hJ i).1 hi) Φ).symm

/-- A tetrahedron of the second subdivision and its neighbour have a triangle in common. -/
theorem card_inter_adjacent [DecidableEq (simplices (barycentricSubdivision g))] (j : Fin 4)
    (Φ : Flag (Flag τ)) : (secondTetrahedron g Φ ∩
      secondTetrahedron g (adjacent (barycentricSubdivision g) j Φ)).card = 3 := by
  have : secondTetrahedron g Φ ∩ secondTetrahedron g (adjacent (barycentricSubdivision g) j Φ) =
      (Finset.univ.erase j).map ⟨secondVertex g Φ, (strictMono_secondVertex Φ).injective⟩ := by
    ext x
    rw [Finset.mem_inter]
    constructor
    · rintro ⟨hx, hx'⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx
      refine Finset.mem_map_of_mem _ (Finset.mem_erase.2 ⟨?_, Finset.mem_univ i⟩)
      rintro rfl
      exact secondVertex_adjacent_ne i Φ (secondVertex_mem.1 hx').symm
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx
      exact ⟨secondVertex_mem.2 rfl,
        secondVertex_mem.2 (secondVertex_adjacent (Finset.ne_of_mem_erase hi) Φ).symm⟩
  rw [this, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ j)]
  rfl

/-- Two tetrahedra of the second subdivision that have the vertices with numbers in `J` in common
are joined by a chain of neighbours that all have these vertices. -/
theorem reflTransGen_secondTetrahedron {Φ Ψ : Flag (Flag τ)} {J : Finset (Fin 4)} (hJ : J.Nonempty)
    (h : ∀ i ∈ J, secondVertex g Φ i = secondVertex g Ψ i)
    {R : Finset (simplices (barycentricSubdivision g)) →
      Finset (simplices (barycentricSubdivision g)) → Prop}
    (hR : ∀ j ∉ J, ∀ Ω, (∀ i ∈ J, secondVertex g Φ i = secondVertex g Ω i) →
      R (secondTetrahedron g Ω) (secondTetrahedron g (adjacent (barycentricSubdivision g) j Ω))) :
    Relation.ReflTransGen R (secondTetrahedron g Φ) (secondTetrahedron g Ψ) := by
  let f : Flag (Flag τ) → Prop := fun Ω => (∀ i ∈ J, secondVertex g Φ i = secondVertex g Ω i) ∧
    Relation.ReflTransGen R (secondTetrahedron g Φ) (secondTetrahedron g Ω)
  have step : ∀ j ∉ J, ∀ Ω, f Ω → f (adjacent (barycentricSubdivision g) j Ω) := fun j hj Ω h =>
    ⟨fun i hi => (h.1 i hi).trans (secondVertex_adjacent (ne_of_mem_of_not_mem hi hj) Ω).symm,
      h.2.tail (hR j hj Ω h.1)⟩
  have key : f Φ = f Ψ := eq_of_mk_eq (J := (J : Set (Fin 4))ᶜ)
    (fun j hj Ω => propext ⟨fun h => (adjacent (barycentricSubdivision g) j).symm_apply_apply Ω ▸
      step j hj _ h, step j hj Ω⟩)
    (mk_eq_of_secondVertex_eq (by simpa using hJ) fun i hi => h i (not_not.1 hi))
  exact (key.mp ⟨fun _ _ => rfl, .refl⟩).2

/-- **The second barycentric subdivision of a gluing of finitely many tetrahedra is a singular
manifold.** -/
theorem isSingularManifold_secondComplex [Finite τ]
    [DecidableEq (simplices (barycentricSubdivision g))] :
    (secondComplex g).toPreAbstractSimplicialComplex.IsSingularManifold := by
  have := (finite_simplices (g := g)).to_subtype
  have hfin : (secondComplex g).faces.Finite := Set.toFinite _
  have hcard : ∀ c ∈ (secondComplex g).faces, c.card ≤ 4 := fun c hc => by
    obtain ⟨Φ, J, -, rfl⟩ := mem_secondComplex_iff.1 hc
    exact (Finset.card_map _).trans_le J.card_le_univ
  refine ⟨hfin, hcard, fun e he he2 => ?_, fun c hc hc3 =>
    PreAbstractSimplicialComplex.isTwoPoints_link_of_ncard hcard hc3
      (ncard_secondTetrahedron hc hc3)⟩
  refine PreAbstractSimplicialComplex.isCircle_link_of_glued hfin hcard (fun c hc => ?_)
    (fun c hc hc3 => ncard_secondTetrahedron hc hc3) he he2 fun t t' ht ht' h4 h4' het het' => ?_
  · obtain ⟨Φ, J, -, rfl⟩ := mem_secondComplex_iff.1 hc
    exact ⟨_, secondTetrahedron_mem Φ, card_secondTetrahedron Φ,
      Finset.map_subset_map.2 J.subset_univ⟩
  · obtain ⟨Φ, J, hJ, rfl⟩ := mem_secondComplex_iff.1 he
    obtain ⟨Ψ, rfl⟩ := exists_secondTetrahedron_eq ht h4
    obtain ⟨Ψ', rfl⟩ := exists_secondTetrahedron_eq ht' h4'
    have hmem : ∀ Ω, J.map ⟨secondVertex g Φ, (strictMono_secondVertex Φ).injective⟩ ⊆
        secondTetrahedron g Ω ↔ ∀ i ∈ J, secondVertex g Φ i = secondVertex g Ω i := fun Ω =>
      ⟨fun h i hi => secondVertex_mem.1 (h (Finset.mem_map_of_mem _ hi)), fun h x hx => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx
        exact secondVertex_mem.2 (h i hi)⟩
    refine reflTransGen_secondTetrahedron hJ (fun i hi => ((hmem Ψ).1 het i hi).symm.trans
      ((hmem Ψ').1 het' i hi)) fun j hj Ω hΩ => ?_
    have hΩ' : ∀ i ∈ J, secondVertex g Φ i = secondVertex g Ω i := fun i hi =>
      ((hmem Ψ).1 het i hi).trans (hΩ i hi)
    exact ⟨secondTetrahedron_mem Ω, secondTetrahedron_mem _, card_secondTetrahedron Ω,
      card_secondTetrahedron _, (hmem Ω).2 hΩ', (hmem _).2 fun i hi =>
        (hΩ' i hi).trans (secondVertex_adjacent (ne_of_mem_of_not_mem hi hj) Ω).symm,
      card_inter_adjacent j Ω⟩

end Published2.GluingFlag
