/-
The simplices of a gluing of tetrahedra, as subsets of its space, are the cells of flags.
-/
import Canon.Lemmas.Links2.GluingFlag.SecondSubdivision

/-!
# Simplices of a gluing and cells of flags

## Main results

* `Published2.GluingFlag.simplexEquiv`: the simplices of a gluing correspond to the cells of its
  flags of dimensions `0`, `1`, `2` and `3`.
* `Published2.GluingFlag.chainEquiv`: the simplices of the barycentric subdivision correspond to the
  nonempty sets of dimensions with a cell of flags for the other ones.
-/

noncomputable section

namespace Published2.GluingFlag

universe u

open Equiv

variable {τ : Type u} (g : TetrahedralGluing τ)

/-- The simplex of dimension `j` of a flag, as a subset of the glued space. -/
def flagSimplex (F : Flag τ) (j : Fin 4) : simplices g :=
  ⟨EdgeDegree.simplex g F.1 ((Finset.Iic j).map F.2.toEmbedding), F.1, _,
    Finset.nonempty_Iic.map, rfl⟩

private theorem map_mul (σ π : Perm (Fin 4)) (s : Finset (Fin 4)) :
    s.map (σ * π).toEmbedding = (s.map π.toEmbedding).map σ.toEmbedding := by
  rw [Finset.map_map]
  rfl

variable {g}

/-- The simplices of two flags agree exactly when they have the same dimension `j` and the flags lie
in the same cell of dimension `j`. -/
theorem flagSimplex_eq_iff {F F' : Flag τ} {j : Fin 4} :
    flagSimplex g F j = flagSimplex g F' j ↔ Cell.mk g {j}ᶜ F = Cell.mk g {j}ᶜ F' := by
  have hswap : ∀ i k : Fin 4, i ≠ k → i ≠ 3 →
      (Finset.Iic k).map (swap i (i + 1)).toEmbedding = Finset.Iic k := by decide
  rw [← quot_mk_eq_iff (r := EdgeDegree.FaceGlued g)
    (p := fun F => (F.1, (Finset.Iic j).map F.2.toEmbedding)), Quot.eq,
    ← EdgeDegree.simplex_eq_simplex_iff Finset.nonempty_Iic.map Finset.nonempty_Iic.map]
  · exact Subtype.ext_iff
  · rintro ⟨t, σ⟩ ⟨t', σ'⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    obtain ⟨π, rfl⟩ : ∃ π, σ = σ' * π := ⟨σ'⁻¹ * σ, by simp⟩
    refine Cell.mk_mul t σ' π fun i hi k hk => ?_
    obtain rfl : i = j := not_not.1 hi
    have hm := Finset.mem_map_of_mem (σ' * π).toEmbedding (Finset.mem_Iic.2 hk)
    rw [h] at hm
    simpa using hm
  · intro i hi F
    by_cases h3 : i = 3
    · subst h3
      refine (Quot.sound ⟨F.2 3, fun h => ?_, rfl, ?_⟩).symm
      · obtain ⟨k, hk, hk'⟩ := Finset.mem_map.1 h
        obtain rfl : k = 3 := F.2.injective hk'
        exact hi (le_antisymm (Finset.mem_Iic.1 hk) (Fin.le_last j))
      · exact map_mul _ _ _
    · rw [adjacent_of_ne h3]
      refine congrArg (fun s => Quot.mk _ (F.1, s)) ?_
      conv_rhs => rw [← hswap i j hi h3]
      exact map_mul _ _ _
  · exact fun _ _ => EdgeDegree.FaceGlued.symm
  · rintro ⟨t, σ⟩ ⟨t', s⟩ ⟨a, ha, rfl, rfl⟩
    obtain ⟨i, rfl⟩ := σ.surjective a
    have hi : j < i := not_le.1 fun h => ha (Finset.mem_map_of_mem _ (Finset.mem_Iic.2 h))
    refine ⟨((g.partner (t, σ i)).1, g.vertexMap (t, σ i) * σ),
      Prod.ext rfl (map_mul _ _ _), Cell.mk_cross ?_ (fun t σ => ?_) t σ⟩
    · exact (hi.trans_le (Fin.le_last i)).ne'
    · refine Cell.mk_mul t σ _ fun k hk l hl => ?_
      obtain rfl : k = j := not_not.1 hk
      have h3 : l < 3 := (hl.trans_lt hi).trans_le (Fin.le_last i)
      rwa [swap_apply_of_ne_of_ne (hl.trans_lt hi).ne h3.ne]

theorem eq_of_flagSimplex_eq {F F' : Flag τ} {j j' : Fin 4}
    (h : flagSimplex g F j = flagSimplex g F' j') : j = j' := by
  have := EdgeDegree.card_eq_of_eqvGen ((EdgeDegree.simplex_eq_simplex_iff
    (x := (F.1, (Finset.Iic j).map F.2.toEmbedding))
    (y := (F'.1, (Finset.Iic j').map F'.2.toEmbedding))
    Finset.nonempty_Iic.map Finset.nonempty_Iic.map).1 (congrArg Subtype.val h))
  simp only [Finset.card_map, Fin.card_Iic] at this
  exact Fin.ext (by omega)

variable (g) in
/-- **The simplices of a gluing of tetrahedra** correspond to the cells of its flags of dimensions
`0`, `1`, `2` and `3`. -/
def simplexEquiv : (Σ j : Fin 4, Cell g {j}ᶜ) ≃ simplices g :=
  Equiv.ofBijective
    (fun c => c.2.lift (fun F => flagSimplex g F c.1) fun _ _ h =>
      flagSimplex_eq_iff.2 (Quotient.sound h))
    ⟨by
      rintro ⟨j, c⟩ ⟨j', c'⟩ h
      obtain ⟨F, rfl⟩ := c.exists_mk
      obtain ⟨F', rfl⟩ := c'.exists_mk
      obtain rfl := eq_of_flagSimplex_eq h
      exact congrArg _ (flagSimplex_eq_iff.1 h), by
      rintro ⟨_, t, s, hs, rfl⟩
      have : ∀ s : Finset (Fin 4), s.Nonempty → ∃ (σ : Perm (Fin 4)) (j : Fin 4),
        (Finset.Iic j).map σ.toEmbedding = s := by decide
      obtain ⟨σ, j, rfl⟩ := this s hs
      exact ⟨⟨j, Cell.mk g _ (t, σ)⟩, rfl⟩⟩

theorem simplexEquiv_mk (F : Flag τ) (j : Fin 4) :
    simplexEquiv g ⟨j, Cell.mk g _ F⟩ = flagSimplex g F j := rfl

variable (g) in
/-- **The simplices of the barycentric subdivision** correspond to the nonempty sets of dimensions
with a cell of flags for the other dimensions.  A flag of the cell is a small tetrahedron that has
the simplex as the face with the vertices numbered in the set. -/
def chainEquiv : {c : Σ J : Finset (Fin 4), Cell g (J : Set (Fin 4))ᶜ // c.1.Nonempty} ≃
    simplices (barycentricSubdivision g) :=
  Equiv.ofBijective
    (fun c => c.1.2.lift (fun F => ⟨EdgeDegree.simplex (barycentricSubdivision g) F c.1.1,
      F, _, c.2, rfl⟩) fun _ _ h => Subtype.ext
        (((simplex_subset_iff c.2).2 ⟨subset_rfl, Quotient.sound h⟩).antisymm
          ((simplex_subset_iff c.2).2 ⟨subset_rfl, (Quotient.sound h).symm⟩)))
    ⟨by
      rintro ⟨⟨J, c⟩, hJ⟩ ⟨⟨J', c'⟩, hJ'⟩ h
      obtain ⟨F, rfl⟩ := c.exists_mk
      obtain ⟨F', rfl⟩ := c'.exists_mk
      have h := congrArg Subtype.val h
      obtain rfl := ((simplex_subset_iff hJ).1 h.subset).1.antisymm
        ((simplex_subset_iff hJ').1 h.symm.subset).1
      exact Subtype.ext (congrArg (Sigma.mk J) ((simplex_subset_iff hJ).1 h.subset).2),
    fun ⟨_, F, J, hJ, h⟩ => ⟨⟨⟨J, Cell.mk g _ F⟩, hJ⟩, Subtype.ext h⟩⟩

/-- A simplex of the barycentric subdivision is a face of another one exactly when its dimensions
occur there and a flag belongs to both cells. -/
theorem chainEquiv_le_iff
    {c c' : {c : Σ J : Finset (Fin 4), Cell g (J : Set (Fin 4))ᶜ // c.1.Nonempty}} :
    chainEquiv g c ≤ chainEquiv g c' ↔
      c.1.1 ⊆ c'.1.1 ∧ ∃ F, Cell.mk g _ F = c.1.2 ∧ Cell.mk g _ F = c'.1.2 := by
  obtain ⟨⟨J, c⟩, hJ⟩ := c
  obtain ⟨⟨J', c'⟩, hJ'⟩ := c'
  obtain ⟨F, rfl⟩ := c.exists_mk
  obtain ⟨F', rfl⟩ := c'.exists_mk
  refine (simplex_subset_iff (F := F) (F' := F') hJ).trans (and_congr_right fun h =>
    ⟨fun h' => ⟨F', h'.symm, rfl⟩, fun ⟨G, h1, h2⟩ => h1.symm.trans ?_⟩)
  exact eq_of_mk_eq (J := (J' : Set (Fin 4))ᶜ) (f := Cell.mk g (J : Set (Fin 4))ᶜ)
    (fun j hj F => Cell.mk_adjacent (Set.mem_compl fun hj' => hj (h hj')) F) h2

end Published2.GluingFlag
