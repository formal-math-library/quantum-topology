import Canon.Lemmas.InfinityCat.Straightening.Basic

/-!
# The part of a family over the boundary of the simplex

For a family over `S × Δ[m]` the part over `S × ∂Δ[m]` is a simplicial subset of the total object.
A transport carries the chains on the boundary of the cube into it: if the top of a chain misses
`c` the chain misses the vertex `c + 1`, and if the bottom is nonempty it misses the vertex `0`.

## Main definitions and results

* `InfinityCat.Straightening.boundaryPart`
* `InfinityCat.Straightening.CubeTransport.map_mem_boundaryPart`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.Straightening

open LeftStraighten

variable {S X : SSet.{u}} {p : X ⟶ S} {m : ℕ}

/-- The part of a family over `S × Δ[m]` over `S × ∂Δ[m]`. -/
def boundaryPart (e : Family (S ⊗ Δ[m])) : e.total.Subcomplex :=
  (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).preimage (e.proj ≫ snd S Δ[m])

/-- The boundary of the cube lies over the boundary of the simplex. -/
theorem cubeMax_mem_boundary {d : SimplexCategoryᵒᵖ} {x : (subsetCube.{u} m).obj d}
    (hx : x ∈ (subsetCube.boundary m).obj d) :
    (cubeMax m).app d x ∈ (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).obj d := by
  induction d using Opposite.rec with | _ d =>
  induction d using SimplexCategory.rec with | _ n =>
  rw [mem_boundary_iff_notMem_range]
  rcases subsetCube.mem_faces_iff.1 hx with ⟨c, -, hc⟩ | ⟨c, -, hc⟩
  · refine ⟨c.succ, ?_⟩
    rintro ⟨j, hj⟩
    change vertexMax (subsetCube.chain x j) = c.succ at hj
    rcases (subsetCube.chain x j).eq_empty_or_nonempty with he | he
    · rw [vertexMax, he, Finset.sup_empty] at hj
      exact absurd hj (Fin.succ_ne_zero c).symm
    · obtain ⟨a, ha, hav⟩ := Finset.exists_mem_eq_sup _ he Fin.succ
      obtain rfl : c = a := Fin.succ_injective _ (hj.symm.trans hav)
      exact hc (subsetCube.chain_mono x (Fin.le_last j) ha)
  · refine ⟨0, ?_⟩
    rintro ⟨j, hj⟩
    change vertexMax (subsetCube.chain x j) = 0 at hj
    have := Finset.le_sup (f := Fin.succ) (subsetCube.chain_mono x (Fin.zero_le j) hc)
    exact absurd (le_antisymm (this.trans hj.le) (Fin.zero_le _)) (Fin.succ_ne_zero c)

/-- A transport carries the boundary of the cube to the part over the boundary. -/
theorem CubeTransport.map_mem_boundaryPart {e : Family (S ⊗ Δ[m])} (ζ : CubeTransport p e)
    {d : SimplexCategoryᵒᵖ} (x : (X ⊗ subsetCube.{u} m).obj d)
    (hx : x.2 ∈ (subsetCube.boundary m).obj d) : ζ.map.app d x ∈ (boundaryPart e).obj d := by
  change (e.proj.app d (ζ.map.app d x)).2 ∈ (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).obj d
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app ζ.map_proj d) x
  exact (congrArg (fun z : (S ⊗ (Δ[m] : SSet.{u})).obj d ↦
    z.2 ∈ (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).obj d) h).mpr (cubeMax_mem_boundary hx)

end InfinityCat.Straightening
