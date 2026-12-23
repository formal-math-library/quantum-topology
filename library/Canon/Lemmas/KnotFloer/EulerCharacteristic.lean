/-
The graded Euler characteristic of the hat knot Floer homology of a grid diagram.
-/
import Canon.KnotFloer.HatHomology
import Canon.Lemmas.Grid.EulerCharacteristic
import Canon.Lemmas.Grid.TotalAlexander

/-!
# The graded Euler characteristic of hat knot Floer homology, from a grid diagram

Let `G` be a grid diagram of grid number `n` whose link has `l` components, `S` a sign
assignment and `u` a choice of one column on each component.  The group
`KnotFloer.hatHomology G S u d i` is the direct sum of the hat grid homology groups
`HL-hat_m(G, s)` with `m + (l - 1) / 2 = d` and with the entries of `s` adding up to `i`.

* Each of these groups is finitely generated (`KnotFloer.finite_hatHomology`) and finitely many
  are not zero (`KnotFloer.finite_setOf_nontrivial_hatHomology`).
* Their graded Euler characteristic `χ`, in which the group of Maslov grading `d` counts with
  the sign `(-1) ^ (d + (l - 1) / 2)`, satisfies
  `χ * (1 - t⁻¹) ^ (n - l) = (-1) ^ (l - 1) * ∑ x, (-1) ^ M(x) * t ^ A(x)`, the sum being over
  the grid states (`KnotFloer.gradedEulerChar_hatHomology_mul_stateSum`).

The proof collapses the Alexander multi-grading in the multi-graded Euler characteristic
`Grid.Diagram.gradedEulerChar_gridHomology_mul_prod` of hat grid homology.
-/

open scoped DirectSum

open AddMonoidAlgebra LaurentPolynomial Module

namespace KnotFloer

variable {n : ℕ} (G : Grid.Diagram n) (S : Grid.SignAssignment n)
  (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c})

/-- A choice of one column on each component contains a column of every component. -/
theorem exists_mem_image_comp_eq (c : G.Component) :
    ∃ z ∈ Finset.univ.image u.1, G.comp z = c :=
  ⟨u.1 c, Finset.mem_image_of_mem _ (Finset.mem_univ c), u.2 c⟩

/-- **Every hat knot Floer homology group of a grid diagram is finitely generated.** -/
theorem finite_hatHomology (d : ℚ) (i : ℤ) : Module.Finite ℤ (hatHomology G S u d i) := by
  classical
  have hN := G.finite_setOf_nontrivial_gridHomology ℤ (S.isSignFunction ℤ)
    (Finset.univ.image u.1) (exists_mem_image_comp_eq G u)
  have hfin : ∀ p : {p : ℤ × (G.Component → ℚ) //
      (p.1 : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 = d ∧ ∑ c, p.2 c = (i : ℚ)},
      Module.Finite ℤ (G.gridHomology ℤ S.sign (Finset.univ.image u.1) p.1.1 p.1.2) :=
    fun p => G.finite_gridHomology ℤ S.sign _ _ _
  exact Grid.finite_directSum_of_finite_nontrivial (R := ℤ)
    (fun p : {p : ℤ × (G.Component → ℚ) //
      (p.1 : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 = d ∧ ∑ c, p.2 c = (i : ℚ)} =>
      G.gridHomology ℤ S.sign (Finset.univ.image u.1) p.1.1 p.1.2)
    (hN.preimage (f := fun p : {p : ℤ × (G.Component → ℚ) //
      (p.1 : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 = d ∧
        ∑ c, p.2 c = (i : ℚ)} => p.1)
      Subtype.val_injective.injOn)

/-- A hat knot Floer homology group that is not zero has a summand that is not zero. -/
theorem exists_nontrivial_gridHomology_of_nontrivial_hatHomology (d : ℚ) (i : ℤ)
    (h : Nontrivial (hatHomology G S u d i)) :
    ∃ p : ℤ × (G.Component → ℚ),
      ((p.1 : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 = d ∧
        ∑ c, p.2 c = (i : ℚ)) ∧
        Nontrivial (G.gridHomology ℤ S.sign (Finset.univ.image u.1) p.1 p.2) := by
  by_contra hno
  have hsub : ∀ p : {p : ℤ × (G.Component → ℚ) //
      (p.1 : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 = d ∧ ∑ c, p.2 c = (i : ℚ)},
      Subsingleton (G.gridHomology ℤ S.sign (Finset.univ.image u.1) p.1.1 p.1.2) :=
    fun p => not_nontrivial_iff_subsingleton.1 fun hp => hno ⟨p.1, p.2, hp⟩
  have hs : Subsingleton (⨁ p : {p : ℤ × (G.Component → ℚ) //
      (p.1 : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 = d ∧ ∑ c, p.2 c = (i : ℚ)},
      G.gridHomology ℤ S.sign (Finset.univ.image u.1) p.1.1 p.1.2) :=
    ⟨fun x y => DFinsupp.ext fun p => (hsub p).elim _ _⟩
  exact not_nontrivial_iff_subsingleton.2 hs h

/-- **Finitely many hat knot Floer homology groups of a grid diagram are not zero.** -/
theorem finite_setOf_nontrivial_hatHomology :
    {p : ℚ × ℤ | Nontrivial (hatHomology G S u p.1 p.2)}.Finite := by
  have hN := G.finite_setOf_nontrivial_gridHomology ℤ (S.isSignFunction ℤ)
    (Finset.univ.image u.1) (exists_mem_image_comp_eq G u)
  refine (hN.image fun p : ℤ × (G.Component → ℚ) =>
    ((p.1 : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2, ⌊∑ c, p.2 c⌋)).subset ?_
  rintro ⟨d, i⟩ h
  obtain ⟨p, ⟨h1, h2⟩, h3⟩ :=
    exists_nontrivial_gridHomology_of_nontrivial_hatHomology G S u d i h
  refine ⟨p, h3, Prod.ext h1 ?_⟩
  change ⌊∑ c, p.2 c⌋ = i
  rw [h2, Int.floor_intCast]

/-- The rank of a hat knot Floer homology group is the sum of the ranks of its summands, taken
over any finite set of bidegrees that contains those of the non-zero hat grid homology
groups. -/
theorem finrank_hatHomology (F : Finset (ℤ × (G.Component → ℚ)))
    (hF : ∀ p : ℤ × (G.Component → ℚ),
      Nontrivial (G.gridHomology ℤ S.sign (Finset.univ.image u.1) p.1 p.2) → p ∈ F)
    (d : ℚ) (i : ℤ) :
    finrank ℤ (hatHomology G S u d i) =
      ∑ p ∈ F.filter (fun p : ℤ × (G.Component → ℚ) =>
          (p.1 : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 = d ∧
            ∑ c, p.2 c = (i : ℚ)),
        finrank ℤ (G.gridHomology ℤ S.sign (Finset.univ.image u.1) p.1 p.2) := by
  have hfin : ∀ p : {p : ℤ × (G.Component → ℚ) //
      (p.1 : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 = d ∧ ∑ c, p.2 c = (i : ℚ)},
      Module.Finite ℤ (G.gridHomology ℤ S.sign (Finset.univ.image u.1) p.1.1 p.1.2) :=
    fun p => G.finite_gridHomology ℤ S.sign _ _ _
  have h := Module.finrank_directSum_of_subsingleton (R := ℤ)
    (fun p : {p : ℤ × (G.Component → ℚ) //
      (p.1 : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 = d ∧ ∑ c, p.2 c = (i : ℚ)} =>
      G.gridHomology ℤ S.sign (Finset.univ.image u.1) p.1.1 p.1.2)
    (F.subtype _)
    (fun p hp => not_nontrivial_iff_subsingleton.1 fun hnt =>
      hp (Finset.mem_subtype.2 (hF p.1 hnt)))
  exact h.trans (Finset.sum_subtype_eq_sum_filter (s := F) (fun p : ℤ × (G.Component → ℚ) =>
    finrank ℤ (G.gridHomology ℤ S.sign (Finset.univ.image u.1) p.1 p.2)))

/-- The chosen columns are as many as the components, so the other columns are `n - l`. -/
theorem card_compl_image : (Finset.univ.image u.1)ᶜ.card = n - Fintype.card G.Component := by
  have hinj : Function.Injective u.1 := fun a b h => by rw [← u.2 a, ← u.2 b, h]
  rw [Finset.card_compl, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fin]

/-- **The Alexander multi-grading collapsed.**  The graded Euler characteristic of the groups
`KnotFloer.hatHomology` is that of the groups `KnotFloer.hatLinkHomology` with the entries of the
multi-grading added up, with the sign of `l - 1` for `l` components. -/
theorem mapDomain_gradedEulerChar_hatHomology :
    mapDomain (Int.cast : ℤ → ℚ) (gradedEulerChar ℤ (fun e i : ℤ =>
        hatHomology G S u ((e : ℚ) - ((Fintype.card G.Component : ℚ) - 1) / 2) i)) =
      ((((Fintype.card G.Component : ℤ) - 1).negOnePow : ℤˣ) : ℤ) •
        mapDomain (fun s : G.Component → ℚ => ∑ c, s c)
          (gradedEulerChar ℤ (fun (d : ℤ) (s : G.Component → ℚ) =>
            G.gridHomology ℤ S.sign (Finset.univ.image u.1) d s)) := by
  classical
  have hZ := exists_mem_image_comp_eq G u
  have hS := S.isSignFunction ℤ
  have hN := G.finite_setOf_nontrivial_gridHomology ℤ hS (Finset.univ.image u.1) hZ
  -- the total Alexander grading is an integer on the bidegrees of the non-zero groups
  have hint : ∀ p ∈ hN.toFinset, ((⌊∑ c, p.2 c⌋ : ℤ) : ℚ) = ∑ c, p.2 c := by
    intro p hp
    obtain ⟨x, -, hx⟩ := G.exists_state_of_nontrivial_gridHomology ℤ hS
      (Finset.univ.image u.1) hZ p.1 p.2 (hN.mem_toFinset.1 hp)
    rw [← hx, ← G.totalAlexander_cast x, Int.floor_intCast]
  set r : ℤ × (G.Component → ℚ) → ℕ := fun p =>
    finrank ℤ (G.gridHomology ℤ S.sign (Finset.univ.image u.1) p.1 p.2) with hr
  set g : ℤ × (G.Component → ℚ) → ℤ × ℤ := fun p =>
    (p.1 + ((Fintype.card G.Component : ℤ) - 1), ⌊∑ c, p.2 c⌋) with hg
  -- the ranks of the collapsed groups
  have hR : ∀ q : ℤ × ℤ, finrank ℤ (hatHomology G S u
      ((q.1 : ℚ) - ((Fintype.card G.Component : ℚ) - 1) / 2) q.2) =
      ∑ p ∈ hN.toFinset.filter (fun p => g p = q), r p := by
    intro q
    rw [finrank_hatHomology G S u hN.toFinset (fun p hp => hN.mem_toFinset.2 hp)]
    refine Finset.sum_congr (Finset.filter_congr fun p hp => ?_) fun _ _ => rfl
    constructor
    · rintro ⟨h1, h2⟩
      refine Prod.ext ?_ ?_
      · have h3 : ((p.1 + ((Fintype.card G.Component : ℤ) - 1) : ℤ) : ℚ) = (q.1 : ℚ) := by
          push_cast
          linarith
        exact_mod_cast h3
      · change ⌊∑ c, p.2 c⌋ = q.2
        rw [h2, Int.floor_intCast]
    · intro h
      have h1 : p.1 + ((Fintype.card G.Component : ℤ) - 1) = q.1 := congrArg Prod.fst h
      have h2 : ⌊∑ c, p.2 c⌋ = q.2 := congrArg Prod.snd h
      refine ⟨?_, ?_⟩
      · have h3 : ((p.1 + ((Fintype.card G.Component : ℤ) - 1) : ℤ) : ℚ) = (q.1 : ℚ) := by
          rw [h1]
        push_cast at h3
        linarith
      · rw [← hint p hp, h2]
  -- the collapsed Euler characteristic as a sum over the bidegrees of the non-zero groups
  have hA : gradedEulerChar ℤ (fun e i : ℤ =>
      hatHomology G S u ((e : ℚ) - ((Fintype.card G.Component : ℚ) - 1) / 2) i) =
      ∑ p ∈ hN.toFinset, single (g p).2 (((g p).1.negOnePow : ℤ) * (r p : ℤ)) := by
    unfold gradedEulerChar
    rw [finsum_eq_sum_of_support_subset (s := hN.toFinset.image g)]
    · rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := hN.toFinset.image g)
        (fun p hp => Finset.mem_image_of_mem g hp)]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hR q, Nat.cast_sum, Finset.mul_sum]
      refine (map_sum (singleAddHom q.2) _ _).trans ?_
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.1 hp).2]
      rfl
    · intro q hq
      by_contra hqn
      apply hq
      have h0 : hN.toFinset.filter (fun p => g p = q) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hpq
        exact hqn (Finset.mem_coe.2 (Finset.mem_image.2 ⟨p, hp, hpq⟩))
      change single q.2 ((q.1.negOnePow : ℤ) * (finrank ℤ (hatHomology G S u
        ((q.1 : ℚ) - ((Fintype.card G.Component : ℚ) - 1) / 2) q.2) : ℤ)) = 0
      rw [hR q, h0, Finset.sum_empty, Nat.cast_zero, mul_zero, single_zero]
  -- the multi-graded Euler characteristic as a sum over the same bidegrees
  have hB : gradedEulerChar ℤ (fun (d : ℤ) (s : G.Component → ℚ) =>
      G.gridHomology ℤ S.sign (Finset.univ.image u.1) d s) =
      ∑ p ∈ hN.toFinset, single p.2 ((p.1.negOnePow : ℤ) * (r p : ℤ)) := by
    unfold gradedEulerChar
    refine finsum_eq_sum_of_support_subset _ fun p hp => ?_
    rw [Finset.mem_coe, hN.mem_toFinset]
    by_contra hnt
    rw [Set.mem_ofPred_eq, not_nontrivial_iff_subsingleton] at hnt
    apply hp
    change single p.2 ((p.1.negOnePow : ℤ) * (finrank ℤ
      (G.gridHomology ℤ S.sign (Finset.univ.image u.1) p.1 p.2) : ℤ)) = 0
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero, single_zero]
  let σ : (G.Component → ℚ) →+ ℚ :=
    { toFun := fun s => ∑ c, s c
      map_zero' := by simp
      map_add' := fun s t => by simp [Finset.sum_add_distrib] }
  change mapDomainRingHom ℤ (Int.castAddHom ℚ) _ = _ • mapDomainRingHom ℤ σ _
  rw [hA, hB, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  change mapDomain (Int.castAddHom ℚ)
      (single (g p).2 (((g p).1.negOnePow : ℤ) * (r p : ℤ))) =
    _ • mapDomain σ (single p.2 ((p.1.negOnePow : ℤ) * (r p : ℤ)))
  rw [mapDomain_single, mapDomain_single, smul_single]
  change single ((⌊∑ c, p.2 c⌋ : ℤ) : ℚ)
      (((p.1 + ((Fintype.card G.Component : ℤ) - 1)).negOnePow : ℤ) * (r p : ℤ)) =
    single (∑ c, p.2 c) _
  rw [hint p hp, Int.negOnePow_add, smul_eq_mul]
  push_cast
  ring_nf

/-- **The graded Euler characteristic of hat knot Floer homology, as a state sum.** For a grid
diagram of grid number `n` whose link has `l` components, the graded Euler characteristic `χ`
of the groups `KnotFloer.hatHomology`, in which the group of Maslov grading `d` is placed in
the degree `d + (l - 1) / 2`, satisfies
`χ * (1 - t⁻¹) ^ (n - l) = (-1) ^ (l - 1) * ∑ x, (-1) ^ M(x) * t ^ A(x)`; the sign
`(-1) ^ (l - 1)` is written with the integer `l - 1`. -/
theorem gradedEulerChar_hatHomology_mul_negOnePow :
    gradedEulerChar ℤ (fun e i : ℤ =>
        hatHomology G S u ((e : ℚ) - ((Fintype.card G.Component : ℚ) - 1) / 2) i) *
          (1 - T (-1) : ℤ[T;T⁻¹]) ^ (n - Fintype.card G.Component) =
      ((((Fintype.card G.Component : ℤ) - 1).negOnePow : ℤˣ) : ℤ) • G.stateSum := by
  classical
  have hZ := exists_mem_image_comp_eq G u
  have hS := S.isSignFunction ℤ
  -- the two homomorphisms to the group algebra of the rational numbers
  let σ : (G.Component → ℚ) →+ ℚ :=
    { toFun := fun s => ∑ c, s c
      map_zero' := by simp
      map_add' := fun s t => by simp [Finset.sum_add_distrib] }
  let Φ := mapDomainRingHom ℤ σ
  let ι := mapDomainRingHom ℤ (Int.castAddHom ℚ)
  have hι : Function.Injective ι := mapDomain_injective Int.cast_injective
  apply hι
  -- the image of the collapsed Euler characteristic
  have hAB : ι (gradedEulerChar ℤ (fun e i : ℤ =>
      hatHomology G S u ((e : ℚ) - ((Fintype.card G.Component : ℚ) - 1) / 2) i)) =
      ((((Fintype.card G.Component : ℤ) - 1).negOnePow : ℤˣ) : ℤ) •
        Φ (gradedEulerChar ℤ (fun (d : ℤ) (s : G.Component → ℚ) =>
          G.gridHomology ℤ S.sign (Finset.univ.image u.1) d s)) :=
    mapDomain_gradedEulerChar_hatHomology G S u
  -- the image of the multi-graded identity
  have hcore := congrArg Φ (G.gradedEulerChar_gridHomology_mul_prod ℤ hS (Finset.univ.image u.1)
    hZ)
  have hσ : ∀ j : Fin n,
      Φ (1 - single (-(Pi.single (G.comp j) 1 : G.Component → ℚ)) (1 : ℤ)) =
      ι (1 - T (-1) : ℤ[T;T⁻¹]) := by
    intro j
    rw [map_sub, map_sub, map_one, map_one]
    change 1 - mapDomain σ (single (-(Pi.single (G.comp j) 1 : G.Component → ℚ)) (1 : ℤ)) =
      1 - mapDomain (Int.castAddHom ℚ) (single (-1 : ℤ) (1 : ℤ))
    rw [mapDomain_single, mapDomain_single]
    congr 2
    change ∑ c, (-(Pi.single (G.comp j) 1 : G.Component → ℚ)) c = ((-1 : ℤ) : ℚ)
    simp
  have hstate : Φ (∑ x : Equiv.Perm (Fin n),
      single (G.alexander x) ((G.maslov x).negOnePow : ℤ)) = ι G.stateSum := by
    rw [Grid.Diagram.stateSum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    change mapDomain σ (single (G.alexander x) ((G.maslov x).negOnePow : ℤ)) =
      mapDomain (Int.castAddHom ℚ)
        (((G.maslov x).negOnePow : ℤ) • single (G.totalAlexander x) 1)
    rw [mapDomain_single, smul_single, mapDomain_single, smul_eq_mul, mul_one]
    congr 1
    exact (G.totalAlexander_cast x).symm
  rw [map_mul, map_prod, Finset.prod_congr rfl (fun j _ => hσ j), Finset.prod_const,
    card_compl_image, hstate] at hcore
  rw [map_mul, map_pow, hAB, smul_mul_assoc, hcore, map_zsmul]

/-- **The graded Euler characteristic of hat knot Floer homology of a grid diagram**: the
finiteness of the groups and the state sum.  For a grid diagram of grid number `n > 0` whose
link has `l` components: every group `KnotFloer.hatHomology` is finitely generated, finitely
many are not zero, and their graded Euler characteristic `χ` satisfies
`χ * (1 - t⁻¹) ^ (n - l) = (-1) ^ (l - 1) * ∑ x, (-1) ^ M(x) * t ^ A(x)`. -/
theorem gradedEulerChar_hatHomology_mul_stateSum (hn : 0 < n) :
    (∀ (d : ℚ) (i : ℤ), Module.Finite ℤ (hatHomology G S u d i)) ∧
      {p : ℚ × ℤ | Nontrivial (hatHomology G S u p.1 p.2)}.Finite ∧
      gradedEulerChar ℤ (fun e i : ℤ =>
          hatHomology G S u ((e : ℚ) - ((Fintype.card G.Component : ℚ) - 1) / 2) i) *
            (1 - T (-1) : ℤ[T;T⁻¹]) ^ (n - Fintype.card G.Component) =
        (-1) ^ (Fintype.card G.Component - 1) * G.stateSum := by
  refine ⟨finite_hatHomology G S u, finite_setOf_nontrivial_hatHomology G S u, ?_⟩
  have hl : 0 < Fintype.card G.Component := Fintype.card_pos_iff.2 ⟨G.comp ⟨0, hn⟩⟩
  rw [gradedEulerChar_hatHomology_mul_negOnePow, zsmul_eq_mul]
  congr 1
  have h1 : ((Fintype.card G.Component : ℤ) - 1) =
      ((Fintype.card G.Component - 1 : ℕ) : ℤ) := by
    omega
  rw [h1]
  exact Int.cast_negOnePow_natCast _ _

end KnotFloer
