/-
The number of kept tetrahedra of a drilling up to symmetry.
-/
import Canon.Lemmas.Hyperbolic.SiteCells.Drilling.Gluing

/-!
# Counting the kept tetrahedra

If every cell of several sites with an outer member has a member in the orbit of a finite set of
sites, and the cells at each of these sites lie in a set of bounded size, then the kept tetrahedra
fall into boundedly many orbits for each of these sites.

## Main results

* `Drilling.card_keptOrbit_le`
-/

noncomputable section

open Set
open scoped Pointwise

namespace Hyperbolic.SiteCells.Sites.Action.Drilling

variable {ι G : Type*} [Group G] [MulAction G ι] [DecidableEq ι] {S : Sites ι} {ρ : S.Action G}
  (D : Drilling ρ)

/-- **Boundedly many kept tetrahedra per representative**: one has a translate whose last vertex
contains a representative, and then all its vertices lie in the set of that representative. -/
theorem card_keptOrbit_le (R : Finset ι) (N : ℕ)
    (hR : ∀ A, S.IsCell A → 1 < A.card → (∃ q ∈ A, q ∈ D.outer) → ∃ a ∈ A, ∃ g : G, g • a ∈ R)
    (hN : ∀ a ∈ R, ∃ T : Finset ι, T.card ≤ N ∧ ∀ A, S.IsCell A → a ∈ A → A ⊆ T) :
    Nat.card D.KeptOrbit ≤ R.card * (2 ^ N) ^ 4 := by
  classical
  choose B hB hBsub using hN
  set F : Finset (Fin 4 → Finset ι) :=
    R.attach.biUnion fun a => Fintype.piFinset fun _ : Fin 4 => (B a.1 a.2).powerset
  have hF : F.card ≤ R.card * (2 ^ N) ^ 4 := by
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun a _ => ?_).trans_eq
      (by rw [Finset.card_attach])
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_powerset]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_right two_pos (hB a.1 a.2)) 4
  have hex : ∀ q : D.KeptOrbit, ∃ T : S.Tetrahedron, ρ.tetrahedronOrbit T = q.1 ∧ T.vertex ∈ F := by
    rintro ⟨q, b, hbo, hb⟩
    set T := ρ.orbitRep q
    obtain ⟨a, ha, g, hg⟩ := hR _ (T.isCell_vertex 3) (T.one_lt_card_vertex (i := 3) (by decide))
      ⟨b, T.strictMono_vertex.monotone (Fin.zero_le 3) (hb ▸ Finset.mem_singleton_self b), hbo⟩
    refine ⟨ρ.smulFlag g T, by rw [tetrahedronOrbit_smulFlag, tetrahedronOrbit_orbitRep],
      Finset.mem_biUnion.2 ⟨⟨g • a, hg⟩, Finset.mem_attach R _, Fintype.mem_piFinset.2 fun i => ?_⟩⟩
    refine Finset.mem_powerset.2 (((ρ.smulFlag g T).strictMono_vertex.monotone
      (show i ≤ 3 from Fin.le_last i)).trans (hBsub _ hg _ ((ρ.smulFlag g T).isCell_vertex 3) ?_))
    exact Finset.smul_mem_smul_finset ha
  choose T hT hTF using hex
  refine le_trans ?_ hF
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective (fun q => (⟨(T q).vertex, hTF q⟩ : F)) fun q q' h => ?_
  refine Subtype.ext ?_
  rw [← hT q, ← hT q', Flag.ext (congrArg Subtype.val h)]

end Hyperbolic.SiteCells.Sites.Action.Drilling
