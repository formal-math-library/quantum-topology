/-
Empty embedded polygons on the torus of a grid diagram, as 2-chains.
-/
import Canon.Lemmas.Links3.HeegaardDiagram.GridPolygons
import Canon.Lemmas.Links3.HeegaardDiagram.TwoChain

/-!
# Empty polygons on a grid as 2-chains

The curves of a grid diagram cut the torus into finitely many squares.  The empty embedded bigons
and squares between two grid states, as 2-chains, correspond to the empty rectangles between these
states.

## Main results

* `Published3.HeegaardDiagram.not_isEmptyPolygon_one_grid`: there is no empty bigon.
* `Published3.HeegaardDiagram.ncard_isEmptyPolygon_grid`: the number of the empty squares.
-/

namespace Published3.HeegaardDiagram

open FloerAnalysis FloerAnalysis.Grid HeegaardFloer SymmetricProductSpace Set

variable {n k : ℕ}

/-- The curves of a grid diagram cut the torus into finitely many regions. -/
theorem finite_region_grid (hn : n ≠ 0) :
    Finite (Region (range ∘ horizontal n) (range ∘ vertical n)) := by
  refine Set.Finite.to_subtype ((finite_range fun p : Fin n × Fin n =>
    openSquare n p.1 p.2).subset ?_)
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨i, j, hij⟩ := exists_mem_openSquare hn hp
  exact ⟨(i, j), (connectedComponentIn_eq_openSquare hn hij).symm⟩

/-- The multiplicity of a 2-chain is the same at all points of a square. -/
theorem multiplicity_eq_cellValue (φ : TwoChain (range ∘ horizontal n) (range ∘ vertical n))
    (i j : Fin n) {p : AngleTorus} (hp : p ∈ openSquare n i j) :
    φ.multiplicity p = cellValue n φ.multiplicity (i, j) := by
  have hn : n ≠ 0 := fun e => (e ▸ i).elim0
  refine φ.multiplicity_eq_of_mem_component (squareCentre_notMem i j) ?_
  exact (connectedComponentIn_eq_openSquare hn (squareCentre_mem_openSquare i j)).symm ▸ hp

/-- The multiplicities at the centres of the squares determine a 2-chain. -/
theorem injective_cellValue_multiplicity (hn : n ≠ 0) : Function.Injective
    fun φ : TwoChain (range ∘ horizontal n) (range ∘ vertical n) => cellValue n φ.multiplicity :=
  fun φ ψ h => TwoChain.ext_multiplicity fun p hp => by
    obtain ⟨i, j, hij⟩ := exists_mem_openSquare hn hp
    rw [multiplicity_eq_cellValue φ i j hij, multiplicity_eq_cellValue ψ i j hij]
    exact congrFun h (i, j)

/-- There is no empty embedded bigon on a grid. -/
theorem not_isEmptyPolygon_one_grid {w : Fin k → AngleTorus} {x y : Grid.State n}
    {f : AngleTorus → ℤ} : ¬ IsEmptyPolygon (range ∘ horizontal n) (range ∘ vertical n) w 1
      (mk (stateTuple n x)) (mk (stateTuple n y)) f := fun h =>
  absurd (exists_emptyRectB_of_isPolygonDomain (Or.inl rfl) h.1).1 (by decide)

/-- The empty embedded squares on a grid, as 2-chains, correspond to the empty rectangles without a
basepoint. -/
theorem ncard_isEmptyPolygon_grid (hn : n ≠ 0) (q : Fin k → Fin n × Fin n) (x y : Grid.State n) :
    {φ : TwoChain (range ∘ horizontal n) (range ∘ vertical n) |
      IsEmptyPolygon (range ∘ horizontal n) (range ∘ vertical n)
        (fun m => squareCentre n (q m).1 (q m).2) 2 (mk (stateTuple n x)) (mk (stateTuple n y))
        φ.multiplicity}.ncard =
      (Finset.univ.filter fun r : Grid.EmptyRectB n =>
        r.src = x ∧ r.tgt = y ∧ ∀ m, r.rect.chain (q m) = 0).card := by
  have hw : ∀ m, squareCentre n (q m).1 (q m).2 ∈
      offCurves (range ∘ horizontal n) (range ∘ vertical n) := fun m => squareCentre_notMem _ _
  rw [← ncard_image_of_injective _ (injective_cellValue_multiplicity hn), ← ncard_coe_finset,
    ← InjOn.ncard_image (f := fun r : Grid.EmptyRectB n => r.rect.chain)]
  · congr 1
    ext D
    constructor
    · rintro ⟨φ, ⟨hφ, u, hu, hw'⟩, rfl⟩
      obtain ⟨-, r, hs, ht, hr⟩ := exists_emptyRectB_of_isPolygonDomain (Or.inr rfl) hφ
      refine ⟨r, Finset.mem_coe.2 (Finset.mem_filter.2
        ⟨Finset.mem_univ _, hs, ht, fun m => ?_⟩), hr⟩
      rw [hr]
      exact (hu.isWFree_iff hw).1 hw' m
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨-, rfl, rfl, hq⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hr)
      obtain ⟨u, hu⟩ := exists_class_cellValue_eq_chain r
      obtain ⟨f, hf⟩ := exists_isDomain u
      have := finite_region_grid hn
      obtain ⟨φ, hφ⟩ := TwoChain.exists_multiplicity_eq (a := range ∘ horizontal n)
        (b := range ∘ vertical n) (f := f) fun p hp q hq => by
          obtain ⟨i, j, hij⟩ := exists_mem_openSquare hn hp
          rw [eq_cellValue_of_isDomain hf i j p hij, eq_cellValue_of_isDomain hf i j q
            (connectedComponentIn_eq_openSquare hn hij ▸ hq)]
      have hφu : IsDomain (range ∘ horizontal n) (range ∘ vertical n) u φ.multiplicity :=
        fun p hp m => by rw [hφ p hp, hf p hp m]
      have hval := hu _ hφu
      exact ⟨φ, ⟨isEmptyPolygon_of_cellValue_eq_chain r hφu hval, u, hφu,
        (hφu.isWFree_iff hw).2 fun m => (congrFun hval (q m)).trans (hq m)⟩, hval⟩
  · intro r hr r' hr' h
    exact eq_of_src_eq_of_chain_eq
      ((Finset.mem_filter.1 hr).2.1.trans (Finset.mem_filter.1 hr').2.1.symm) h

end Published3.HeegaardDiagram
