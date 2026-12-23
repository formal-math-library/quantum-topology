import Canon.Lemmas.Links2.DouglasReutter.Halves
import Canon.Lemmas.Links2.Proofs.DouglasReutter.BoundaryVectors

/-!
# The two halves of a bistellar move

A bistellar move of dimension four exchanges the facets of the 5-simplex opposite to the vertices in
a set `A` for the other facets.  The two sets of facets have a common boundary.

## Main results

* `Published2.Links.LocalStateSum.exists_toFun_eq`,
  `Published2.Links.LocalStateSum.orderSign_restrict`: the 4-simplices of a half and their signs.
* `Published2.Links.LocalStateSum.exists_hasRole`: a tetrahedron of the common boundary lies on one
  4-simplex of each half, in the same role.
-/

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex CraneYetter
open Geometry.SimplicialComplex DouglasReutter DouglasReutter.Locality
open Published2.DouglasReutter (OrdSimplex faceAt orderSign IsBoundaryPair)

namespace Published2.Links.LocalStateSum

variable {A : Finset (Fin 6)}

/-- The vertices of the facet opposite to a vertex. -/
theorem support_eq_erase {K : PreAbstractSimplicialComplex (Fin 6)} {ξ : K.OrdFourSimplex}
    {a : Fin 6} (ha : ξ.toFun = a.succAbove) :
    (OrdSimplex.fourSimplex ξ).support = Finset.univ.erase a := by
  rw [Published2.DouglasReutter.support_fourSimplex, ha, Fin.image_succAbove_univ,
    Finset.compl_singleton]

/-- The 4-simplices of a half are the facets opposite to the vertices in `A`. -/
theorem exists_toFun_eq (ξ : (omittingFaces Finset.univ A).OrdFourSimplex) :
    ∃ a ∈ A, ξ.toFun = a.succAbove := by
  obtain ⟨-, -, a, ha, haξ⟩ := (OrdSimplex.fourSimplex ξ).support_mem
  have hs : (OrdSimplex.fourSimplex ξ).support = {a}ᶜ :=
    Finset.eq_of_subset_of_card_le
      (fun x hx => Finset.mem_compl.2 fun h => haξ (Finset.mem_singleton.1 h ▸ hx)) (by
        rw [Published2.DouglasReutter.card_support_fourSimplex, Finset.card_compl]; rfl)
  refine ⟨a, ha, ((Published2.DouglasReutter.strictMono_toFun ξ).range_inj
    (Fin.strictMono_succAbove a)).1 ?_⟩
  rw [Published2.DouglasReutter.support_fourSimplex] at hs
  rw [Fin.range_succAbove, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, hs,
    Finset.coe_compl, Finset.coe_singleton]

variable (A) in
/-- The orientation of a half as a part of the boundary of the 5-simplex. -/
noncomputable abbrev halfOrientation : (omittingFaces Finset.univ A).realization.Orientation 4 :=
  (stdSimplexBoundary.orientation 4).restrict (faces_onFinsupp_omittingFaces_subset A)

/-- The sign of a facet in the boundary of the 5-simplex. -/
theorem orderSign_restrict {ξ : (omittingFaces Finset.univ A).OrdFourSimplex} {a : Fin 6}
    (ha : ξ.toFun = a.succAbove) : orderSign (halfOrientation A) ξ = (-1) ^ (a : ℕ) := by
  have h := Published2.DouglasReutter.orderSign_eq_one_or (halfOrientation A) ξ
  refine (if_pos (by_contra fun hn => ?_)).trans ((congrArg _ (by rw [ha])).trans
    (stdSimplexBoundary.orientation_toFun_succAbove a))
  rw [orderSign, Orientation.toFun_eq_zero _ _ hn] at h
  simp at h

/-- Every face with five vertices is a 4-simplex. -/
theorem exists_support_fourSimplex_eq {K : PreAbstractSimplicialComplex (Fin 6)}
    {s : Finset (Fin 6)} (hs : s ∈ K.faces) (h5 : s.card = 5) :
    ∃ ξ : K.OrdFourSimplex, (OrdSimplex.fourSimplex ξ).support = s := by
  obtain ⟨σ, rfl⟩ := OrdSimplex.exists_support_eq hs h5.le
  cases σ with
  | vertex v => exact absurd h5 (by simp [OrdSimplex.support])
  | edge e => exact absurd h5 (Finset.card_le_two.trans_lt (by norm_num)).ne
  | triangle t => exact absurd h5 (Finset.card_le_three.trans_lt (by norm_num)).ne
  | tetrahedron κ => exact absurd h5 (by simp [Published2.DouglasReutter.card_support_tetrahedron])
  | fourSimplex ξ => exact ⟨ξ, rfl⟩

/-- A tetrahedron that omits one vertex `a` in `A` and one vertex `b` outside `A` lies on exactly
one 4-simplex of the half, the facet opposite to `a`. -/
theorem exists_faceAt_eq {κ : (omittingFaces Finset.univ A).OrdTetrahedron} {a b : Fin 6}
    (ha : a ∈ A) (hb : b ∉ A) (hκ : (OrdSimplex.tetrahedron κ).support = {a, b}ᶜ) :
    ∃ ξ : (omittingFaces Finset.univ A).OrdFourSimplex, ξ.toFun = a.succAbove ∧
      (∃ i, faceAt ξ i = κ ∧ a.succAbove i = b) ∧ ∀ ν, IsFaceOf κ ν → ν = ξ := by
  have hu (ν : (omittingFaces Finset.univ A).OrdFourSimplex)
      (hν : (OrdSimplex.tetrahedron κ).support ⊆ (OrdSimplex.fourSimplex ν).support) :
      ν.toFun = a.succAbove := by
    obtain ⟨c, hc, hcν⟩ := exists_toFun_eq ν
    rw [hκ, support_eq_erase hcν] at hν
    have hcab : c ∈ ({a, b} : Finset (Fin 6)) := by
      by_contra hn
      exact Finset.notMem_erase c _ (hν (Finset.mem_compl.2 hn))
    rcases Finset.mem_insert.1 hcab with rfl | hcb
    · exact hcν
    · exact absurd (Finset.mem_singleton.1 hcb ▸ hc) hb
  obtain ⟨ξ, hξ⟩ := exists_support_fourSimplex_eq
    ((erase_mem_faces_omittingFaces_iff A a).2 ha) (card_univ_erase a)
  have hκξ : (OrdSimplex.tetrahedron κ).support ⊆ (OrdSimplex.fourSimplex ξ).support := by
    rw [hκ, hξ]
    exact fun x hx => Finset.mem_erase.2
      ⟨fun h => Finset.mem_compl.1 hx (Finset.mem_insert.2 (Or.inl h)), Finset.mem_univ x⟩
  obtain ⟨i, hi⟩ := Published2.DouglasReutter.isFaceOf_iff_exists.1
    (Published2.DouglasReutter.isFaceOf_iff.2 hκξ)
  refine ⟨ξ, hu ξ hκξ, ⟨i, hi, ?_⟩, fun ν hν => ?_⟩
  · have hn : a.succAbove i ∉ (OrdSimplex.tetrahedron κ).support := by
      rw [← hi, Published2.DouglasReutter.support_tetrahedron, ← hu ξ hκξ]
      intro h
      obtain ⟨l, -, hl⟩ := Finset.mem_image.1 h
      rw [Published2.DouglasReutter.toFun_faceAt] at hl
      exact Fin.succAbove_ne i l ((Published2.DouglasReutter.strictMono_toFun ξ).injective hl)
    rw [hκ, Finset.notMem_compl, Finset.mem_insert, Finset.mem_singleton] at hn
    exact hn.resolve_left (Fin.succAbove_ne a i)
  · have h := Published2.DouglasReutter.isFaceOf_iff.1 hν
    have : OrdSimplex.fourSimplex ν = OrdSimplex.fourSimplex ξ := OrdSimplex.support_injective
      ((support_eq_erase (hu ν h)).trans (support_eq_erase (hu ξ hκξ)).symm)
    simpa using this

/-- The two halves share no 4-simplex. -/
theorem notMem_faces_inf {s : Finset (Fin 6)} (h5 : s.card = 5) :
    s ∉ (omittingFaces Finset.univ A ⊓ omittingFaces Finset.univ Aᶜ).faces := by
  rintro ⟨⟨-, -, a, ha, has⟩, -, -, b, hb, hbs⟩
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1
    (show sᶜ.card = 1 by rw [Finset.card_compl, h5]; rfl)
  have h (x) (hx : x ∉ s) : x = c := Finset.mem_singleton.1 (hc ▸ Finset.mem_compl.2 hx)
  exact Finset.mem_compl.1 hb (h b hbs ▸ h a has ▸ ha)

/-- **The roles of the boundary tetrahedra.** A tetrahedron of the common boundary of the two halves
lies on exactly one 4-simplex of each half.  These two 4-simplices induce the same orientation on
it, when the second half has the orientation opposite to that of the boundary of the 5-simplex. -/
theorem exists_hasRole
    (κ : (omittingFaces Finset.univ A ⊓ omittingFaces Finset.univ Aᶜ).OrdTetrahedron) :
    ∃ s, (∃ ξ, HasRole (halfOrientation A) (inclusion inf_le_left κ) ξ s ∧
        ∀ ν, IsFaceOf (inclusion inf_le_left κ) ν → ν = ξ) ∧
      ∃ ξ, HasRole (halfOrientation Aᶜ).reverse (inclusion inf_le_right κ) ξ s ∧
        ∀ ν, IsFaceOf (inclusion inf_le_right κ) ν → ν = ξ := by
  obtain ⟨⟨-, -, a, ha, haκ⟩, -, -, b, hb, hbκ⟩ := κ.2.2.2.2
  have hab : a ≠ b := fun h => Finset.mem_compl.1 hb (h ▸ ha)
  have hκ : (OrdSimplex.tetrahedron κ).support = {a, b}ᶜ := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_compl.2 fun h => ?_) ?_
    · rcases Finset.mem_insert.1 h with rfl | h
      · exact haκ hx
      · exact hbκ (Finset.mem_singleton.1 h ▸ hx)
    · rw [Published2.DouglasReutter.card_support_tetrahedron, Finset.card_compl,
        Finset.card_pair hab]
      rfl
  obtain ⟨ξ, hξ, ⟨i, hi, hib⟩, hu⟩ := exists_faceAt_eq (κ := inclusion inf_le_left κ) ha
    (Finset.mem_compl.1 hb) hκ
  obtain ⟨ν, hν, ⟨j, hj, hja⟩, hu'⟩ := exists_faceAt_eq (κ := inclusion inf_le_right κ) hb
    (Finset.notMem_compl.2 ha) (hκ.trans (by rw [Finset.pair_comm]))
  have key : ∀ (a : Fin 6) (i j : Fin 5), (a.succAbove i).succAbove j = a →
      (-1 : ℤ) ^ (j : ℕ) * -(-1) ^ (a.succAbove i : ℕ) = (-1) ^ (i : ℕ) * (-1) ^ (a : ℕ) := by
    decide
  obtain ⟨s, hs⟩ : ∃ s : Bool, (-1 : ℤ) ^ (i : ℕ) * (-1) ^ (a : ℕ) = if s then 1 else -1 := by
    rw [← pow_add]
    exact (neg_one_pow_eq_or ℤ _).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
  refine ⟨s, ⟨ξ, ⟨i, hi, (congrArg _ (orderSign_restrict hξ)).trans hs⟩, hu⟩,
    ν, ⟨j, hj, (congrArg (fun x : ℤ => _ * -x) (orderSign_restrict hν)).trans ?_⟩, hu'⟩
  subst hib
  exact (key a i j hja).trans hs

end Published2.Links.LocalStateSum
