/-
The graded Euler characteristic of the hat grid homology of a link, in several variables.
-/
import Canon.Lemmas.Alexander.Multivariable
import Canon.Lemmas.Grid.EulerCharacteristic
import Canon.Lemmas.Grid.EulerCharacteristicKnot
import Canon.Lemmas.Grid.HalfTurnGrading

/-!
# The Euler characteristic of the hat grid homology of a link, with numbered components

Let `G` be a grid diagram with `l` components, numbered by `e : G.Component ≃ Fin l`, with one
marked column `start k` on the component numbered `k`.  The multi-gradings of grid homology are
indexed by the components of the diagram; `Grid.Diagram.regrade` passes to exponents indexed by
the numbers `k < l`, and the graded Euler characteristic follows
(`Grid.Diagram.mapDomain_regrade_gradedEulerChar`).

In these variables the graded Euler characteristic of the hat version, times `1 - t_c⁻¹` for
every column that is not marked, is the signed count of the grid states
(`Grid.Diagram.mapDomain_gradedEulerChar_gridHomology_mul_prod`).  Hence it does not depend on
the coefficients (`Grid.Diagram.mapDomain_gradedEulerChar_gridHomology_eq`), and it is invariant
under the inversion of all the variables as soon as the hat versions of the diagram and of its
half turn have the same ranks (`Grid.Diagram.mapDomain_neg_mapDomain_gradedEulerChar`): the
signed count of the half turn is that of the diagram with the variables inverted, up to a sign
and a monomial, and so is the product of the `1 - t_c⁻¹`
(`Grid.Diagram.negOnePow_smul_single_mul_mapDomain_neg_prod`).
-/

namespace Grid

namespace Diagram

open AddMonoidAlgebra Module

variable {n l : ℕ} (G : Diagram n)

/-- The passage from the multi-gradings indexed by the components of a grid diagram to those
indexed by the numbers `k < l` of the components, the component numbered `k` being that of the
column `start k`. -/
def regrade (start : Fin l → Fin n) : (G.Component → ℚ) →+ (Fin l → ℚ) where
  toFun s k := s (G.comp (start k))
  map_zero' := rfl
  map_add' _ _ := rfl

variable (start : Fin l → Fin n) (e : G.Component ≃ Fin l) (he : ∀ k, e (G.comp (start k)) = k)

include he in
/-- The column `start (e c)` lies on the component `c`. -/
theorem comp_start_apply (c : G.Component) : G.comp (start (e c)) = c :=
  e.injective (he (e c))

include he in
/-- The passage to the gradings by the numbers of the components is injective. -/
theorem regrade_injective : Function.Injective (G.regrade start) := fun s s' h => by
  funext c
  have h1 := congrFun h (e c)
  change s (G.comp (start (e c))) = s' (G.comp (start (e c))) at h1
  rwa [G.comp_start_apply start e he] at h1

include he in
/-- The passage to the gradings by the numbers of the components carries the basis vector of a
component to that of its number. -/
theorem regrade_single (c : G.Component) (r : ℚ) :
    G.regrade start (Pi.single c r) = Pi.single (e c) r := by
  funext k
  change (Pi.single c r : G.Component → ℚ) (G.comp (start k)) = _
  rw [Pi.single_apply, Pi.single_apply]
  by_cases h : k = e c
  · rw [if_pos h, if_pos (by rw [h, G.comp_start_apply start e he])]
  · rw [if_neg h, if_neg (fun h' => h (by rw [← h', he]))]

include he in
/-- The columns `start k` are different. -/
theorem start_injective : Function.Injective start := fun a b h => by
  rw [← he a, ← he b, h]

include he in
/-- Every component has a column among the `start k`. -/
theorem exists_mem_image_start (c : G.Component) :
    ∃ z ∈ Finset.univ.image start, G.comp z = c :=
  ⟨start (e c), Finset.mem_image_of_mem _ (Finset.mem_univ _), G.comp_start_apply start e he c⟩

variable (k : Type*) [CommRing k] [IsDomain k] [IsNoetherianRing k] {S : EmptyRectB n → ℤˣ}

include he in
/-- **The Euler characteristic of the hat version and the signed count of the grid states, with
the components numbered.**  For signs that can serve over `k`, and one marked column
`start k` on every component: the graded Euler characteristic of the hat version of grid
homology, multiplied by `1 - t_c⁻¹` for every column that is not marked, with `c` the number of
the component of that column, is the signed count `∑ x, (-1) ^ M(x) * t ^ A(x)` of the grid
states. -/
theorem mapDomain_gradedEulerChar_gridHomology_mul_prod (hS : IsSignFunction k S) :
    mapDomain (G.regrade start)
        (gradedEulerChar k fun (d : ℤ) (s : G.Component → ℚ) =>
          G.gridHomology k S (Finset.univ.image start) d s) *
      ∏ j ∈ (Finset.univ.image start)ᶜ,
        (1 - single (-(Pi.single (e (G.comp j)) 1 : Fin l → ℚ)) (1 : ℤ)) =
    mapDomain (G.regrade start)
      (∑ x : Equiv.Perm (Fin n), single (G.alexander x) ((G.maslov x).negOnePow : ℤ)) := by
  have h := congrArg (mapDomainRingHom ℤ (G.regrade start))
    (G.gradedEulerChar_gridHomology_mul_prod k hS (Finset.univ.image start)
      (G.exists_mem_image_start start e he))
  rw [map_mul, map_prod] at h
  refine Eq.trans ?_ h
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_sub, map_one]
  congr 1
  change _ = mapDomain (G.regrade start) (single (-(Pi.single (G.comp j) 1 : G.Component → ℚ)) 1)
  rw [mapDomain_single, map_neg, G.regrade_single start e he]

omit [IsDomain k] [IsNoetherianRing k] in
include he in
/-- **Regrading.**  The graded Euler characteristic of grid homology with the multi-gradings
indexed by the numbers of the components is the image of the one indexed by the components of
the diagram. -/
theorem mapDomain_regrade_gradedEulerChar (Z : Finset (Fin n)) :
    mapDomain (G.regrade start)
        (gradedEulerChar k fun (d : ℤ) (s : G.Component → ℚ) => G.gridHomology k S Z d s) =
      gradedEulerChar k fun (d : ℤ) (s : Fin l → ℚ) =>
        G.gridHomology k S Z d fun c => s (e c) := by
  have hsurj : ∀ b : Fin l → ℚ, b ∈ Set.range (G.regrade start) := fun b =>
    ⟨fun c => b (e c), funext fun i => congrArg b (he i)⟩
  have h := Module.mapDomain_gradedEulerChar (k := k) (G.regrade start)
    (G.regrade_injective start e he)
    (fun (d : ℤ) (s : Fin l → ℚ) => G.gridHomology k S Z d fun c => s (e c))
    (fun d b hb => absurd (hsurj b) hb)
  rw [← h]
  congr 1
  refine gradedEulerChar_congr _ _ fun d s => ?_
  have hs : (fun c => G.regrade start s (e c)) = s := by
    funext c
    exact congrArg s (G.comp_start_apply start e he c)
  rw [hs]

include he in
/-- The sum of the basis vectors of the numbers of the components of the columns that are not
marked: the component numbered `k` has `numO - 1` such columns. -/
theorem sum_compl_image_start_single :
    ∑ j ∈ (Finset.univ.image start)ᶜ, (Pi.single (e (G.comp j)) 1 : Fin l → ℚ) =
      fun k => (G.numO (G.comp (start k)) : ℚ) - 1 := by
  funext k
  rw [Finset.sum_apply]
  simp only [Pi.single_apply]
  rw [Finset.sum_boole]
  have hset : ((Finset.univ.image start)ᶜ.filter fun j => k = e (G.comp j)) =
      (G.columns (G.comp (start k))).erase (start k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_erase, G.mem_columns]
    constructor
    · rintro ⟨hj, hk⟩
      refine ⟨fun h => hj ⟨k, h.symm⟩, ?_⟩
      rw [hk, G.comp_start_apply start e he]
    · rintro ⟨hj, hc⟩
      refine ⟨?_, ?_⟩
      · rintro ⟨i, rfl⟩
        have hik : i = k := by rw [← he i, hc, he]
        exact hj (by rw [hik])
      · rw [hc, he]
  have hmem : start k ∈ G.columns (G.comp (start k)) := G.mem_columns.2 rfl
  rw [hset, Finset.card_erase_of_mem hmem, numO, Nat.cast_sub (Finset.card_pos.2 ⟨_, hmem⟩),
    Nat.cast_one]

include he in
/-- The number of the columns that are not marked. -/
theorem card_compl_image_start :
    (((Finset.univ.image start)ᶜ.card : ℕ) : ℤ) = (n : ℤ) - Fintype.card G.Component := by
  have hinj := G.start_injective start e he
  have hle : l ≤ n := by simpa using Fintype.card_le_of_injective start hinj
  rw [Finset.card_compl, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_congr e, Fintype.card_fin, Nat.cast_sub hle]

include he in
/-- The product of the `1 - t_c⁻¹` over the columns that are not marked is symmetric under the
inversion of the variables, up to the sign `(-1) ^ (n - ℓ)` and the monomial with the exponents
`numO - 1` of the components. -/
theorem negOnePow_smul_single_mul_mapDomain_neg_prod :
    (((n : ℤ) - Fintype.card G.Component).negOnePow : ℤ) •
        (single (fun k : Fin l => -((G.numO (G.comp (start k)) : ℚ) - 1)) (1 : ℤ) *
          mapDomain (fun v : Fin l → ℚ => -v)
            (∏ j ∈ (Finset.univ.image start)ᶜ,
              (1 - single (-(Pi.single (e (G.comp j)) 1 : Fin l → ℚ)) (1 : ℤ)))) =
      ∏ j ∈ (Finset.univ.image start)ᶜ,
        (1 - single (-(Pi.single (e (G.comp j)) 1 : Fin l → ℚ)) (1 : ℤ)) := by
  have hinv : mapDomain (fun v : Fin l → ℚ => -v)
      (∏ j ∈ (Finset.univ.image start)ᶜ,
        (1 - single (-(Pi.single (e (G.comp j)) 1 : Fin l → ℚ)) (1 : ℤ))) =
      ∏ j ∈ (Finset.univ.image start)ᶜ,
        (1 - single (Pi.single (e (G.comp j)) 1 : Fin l → ℚ) (1 : ℤ)) := by
    change mapDomainRingHom ℤ (negAddMonoidHom : (Fin l → ℚ) →+ (Fin l → ℚ)) _ = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_sub, map_one]
    congr 1
    change mapDomain (fun v : Fin l → ℚ => -v) (single _ _) = _
    rw [mapDomain_single, neg_neg]
  have hfac : ∀ a : Fin l → ℚ, (1 - single a (1 : ℤ) : AddMonoidAlgebra ℤ (Fin l → ℚ)) =
      -single a (1 : ℤ) * (1 - single (-a) (1 : ℤ)) := by
    intro a
    rw [mul_sub, mul_one, neg_mul, single_mul_single, add_neg_cancel, mul_one, ← one_def]
    ring
  rw [hinv, Finset.prod_congr rfl (fun j _ => hfac _), Finset.prod_mul_distrib,
    Finset.prod_neg, AddMonoidAlgebra.prod_single, Finset.prod_const_one,
    G.sum_compl_image_start_single start e he, ← G.card_compl_image_start start e he,
    ← Int.cast_negOnePow_natCast, zsmul_eq_mul]
  have hu : ∀ u : ℤˣ, ((u : ℤ) : AddMonoidAlgebra ℤ (Fin l → ℚ)) * ((u : ℤ) :
      AddMonoidAlgebra ℤ (Fin l → ℚ)) = 1 := fun u => by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  have hm : (single (fun k : Fin l => -((G.numO (G.comp (start k)) : ℚ) - 1)) (1 : ℤ) :
      AddMonoidAlgebra ℤ (Fin l → ℚ)) *
        single (fun k : Fin l => (G.numO (G.comp (start k)) : ℚ) - 1) (1 : ℤ) = 1 := by
    rw [single_mul_single, mul_one, one_def]
    congr 1
    funext k
    exact neg_add_cancel _
  generalize (∏ j ∈ (Finset.univ.image start)ᶜ,
    (1 - single (-(Pi.single (e (G.comp j)) 1 : Fin l → ℚ)) (1 : ℤ))) = Q
  generalize (single (fun k : Fin l => -((G.numO (G.comp (start k)) : ℚ) - 1)) (1 : ℤ) :
    AddMonoidAlgebra ℤ (Fin l → ℚ)) = M₁ at hm ⊢
  generalize (single (fun k : Fin l => (G.numO (G.comp (start k)) : ℚ) - 1) (1 : ℤ) :
    AddMonoidAlgebra ℤ (Fin l → ℚ)) = M₂ at hm ⊢
  have hu' := hu (((Finset.univ.image start)ᶜ.card : ℕ) : ℤ).negOnePow
  generalize (((((Finset.univ.image start)ᶜ.card : ℕ) : ℤ).negOnePow : ℤ) :
    AddMonoidAlgebra ℤ (Fin l → ℚ)) = U at hu' ⊢
  linear_combination (M₁ * M₂ * Q) * hu' + Q * hm

/-- The factors `1 - t_c⁻¹` are not zero. -/
theorem one_sub_single_neg_single_ne_zero (c : Fin l) :
    (1 - single (-(Pi.single c 1 : Fin l → ℚ)) (1 : ℤ) : AddMonoidAlgebra ℤ (Fin l → ℚ)) ≠ 0 := by
  intro h
  have h1 : (single (0 : Fin l → ℚ) (1 : ℤ) : AddMonoidAlgebra ℤ (Fin l → ℚ)) =
      single (-(Pi.single c 1 : Fin l → ℚ)) (1 : ℤ) := sub_eq_zero.1 h
  have h2 : (0 : Fin l → ℚ) = -(Pi.single c 1 : Fin l → ℚ) :=
    (single_left_inj (one_ne_zero (α := ℤ))).1 h1
  have h3 := congrFun h2 c
  rw [Pi.zero_apply, Pi.neg_apply, Pi.single_eq_same] at h3
  norm_num at h3

include he in
/-- **The Euler characteristic of the hat version does not depend on the coefficients.**  With
one marked column on every component, the graded Euler characteristics of the hat version of
grid homology over two Noetherian domains, with signs that can serve over them, are equal: both
are determined by the signed count of the grid states. -/
theorem mapDomain_gradedEulerChar_gridHomology_eq (hS : IsSignFunction k S)
    (k' : Type*) [CommRing k'] [IsDomain k'] [IsNoetherianRing k'] {S' : EmptyRectB n → ℤˣ}
    (hS' : IsSignFunction k' S') :
    mapDomain (G.regrade start)
        (gradedEulerChar k fun (d : ℤ) (s : G.Component → ℚ) =>
          G.gridHomology k S (Finset.univ.image start) d s) =
      mapDomain (G.regrade start)
        (gradedEulerChar k' fun (d : ℤ) (s : G.Component → ℚ) =>
          G.gridHomology k' S' (Finset.univ.image start) d s) := by
  have hQ0 : (∏ j ∈ (Finset.univ.image start)ᶜ,
      (1 - single (-(Pi.single (e (G.comp j)) 1 : Fin l → ℚ)) (1 : ℤ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => one_sub_single_neg_single_ne_zero _
  exact mul_right_cancel₀ hQ0
    ((G.mapDomain_gradedEulerChar_gridHomology_mul_prod start e he k hS).trans
      (G.mapDomain_gradedEulerChar_gridHomology_mul_prod start e he k' hS').symm)

include he in
/-- **The Euler characteristic of the hat version is symmetric.**  Let `G` be a grid diagram with
one marked column `start k` on every component, and mark its half turn at the rows of the `O`s
of these columns.  For signs that can serve over `k`: if the hat versions of grid homology of
`G` and of its half turn have the same ranks, in the gradings indexed by the numbers of the
components, then the graded Euler characteristic of the hat version of `G`, in these gradings,
is invariant under the inversion of all the variables. -/
theorem mapDomain_neg_mapDomain_gradedEulerChar (hS : IsSignFunction k S)
    {S' : EmptyRectB n → ℤˣ} (hS' : IsSignFunction k S')
    (hrank : ∀ (d : ℤ) (s : Fin l → ℚ),
      finrank k (G.gridHomology k S (Finset.univ.image start) d fun c => s (e c)) =
        finrank k (G.halfTurn.gridHomology k S' (Finset.univ.image fun i => G.O (start i)) d
          fun c => s (e (G.halfTurnComponent.symm c)))) :
    mapDomain (fun v : Fin l → ℚ => -v)
        (mapDomain (G.regrade start)
          (gradedEulerChar k fun (d : ℤ) (s : G.Component → ℚ) =>
            G.gridHomology k S (Finset.univ.image start) d s)) =
      mapDomain (G.regrade start)
        (gradedEulerChar k fun (d : ℤ) (s : G.Component → ℚ) =>
          G.gridHomology k S (Finset.univ.image start) d s) := by
  set start' : Fin l → Fin n := fun i => G.O (start i) with hstart'
  set e' : G.halfTurn.Component ≃ Fin l := G.halfTurnComponent.symm.trans e with he'def
  have he' : ∀ i, e' (G.halfTurn.comp (start' i)) = i := fun i => by
    rw [he'def, Equiv.trans_apply, hstart', ← G.halfTurnComponent_comp, Equiv.symm_apply_apply,
      he]
  set X := mapDomain (G.regrade start)
    (gradedEulerChar k fun (d : ℤ) (s : G.Component → ℚ) =>
      G.gridHomology k S (Finset.univ.image start) d s) with hX
  set X' := mapDomain (G.halfTurn.regrade start')
    (gradedEulerChar k fun (d : ℤ) (s : G.halfTurn.Component → ℚ) =>
      G.halfTurn.gridHomology k S' (Finset.univ.image start') d s) with hX'
  have hXX' : X = X' := by
    rw [hX, hX', G.mapDomain_regrade_gradedEulerChar start e he k,
      G.halfTurn.mapDomain_regrade_gradedEulerChar start' e' he' k]
    exact gradedEulerChar_congr _ _ hrank
  have hA := G.mapDomain_gradedEulerChar_gridHomology_mul_prod start e he k hS
  have hA' := G.halfTurn.mapDomain_gradedEulerChar_gridHomology_mul_prod start' e' he' k hS'
  have hP5 : mapDomain (G.halfTurn.regrade start')
      (∑ x : Equiv.Perm (Fin n),
        single (G.halfTurn.alexander x) ((G.halfTurn.maslov x).negOnePow : ℤ)) =
      (((n : ℤ) - Fintype.card G.Component).negOnePow : ℤ) •
        (single (fun k : Fin l => -((G.numO (G.comp (start k)) : ℚ) - 1)) (1 : ℤ) *
          mapDomain (fun v : Fin l → ℚ => -v)
            (mapDomain (G.regrade start)
              (∑ x : Equiv.Perm (Fin n), single (G.alexander x) ((G.maslov x).negOnePow : ℤ)))) :=
    G.mapDomain_sum_single_halfTurn start
  have hQ : ∏ j ∈ (Finset.univ.image start')ᶜ,
      (1 - single (-(Pi.single (e' (G.halfTurn.comp j)) 1 : Fin l → ℚ)) (1 : ℤ)) =
      ∏ j ∈ (Finset.univ.image start)ᶜ,
        (1 - single (-(Pi.single (e (G.comp j)) 1 : Fin l → ℚ)) (1 : ℤ)) := by
    symm
    refine Finset.prod_equiv G.O (fun i => ?_) (fun i _ => ?_)
    · simp [hstart']
    · rw [he'def, Equiv.trans_apply, ← G.halfTurnComponent_comp, Equiv.symm_apply_apply]
  have hC := G.negOnePow_smul_single_mul_mapDomain_neg_prod start e he
  have hmul : ∀ p q : AddMonoidAlgebra ℤ (Fin l → ℚ),
      mapDomain (fun v : Fin l → ℚ => -v) (p * q) =
        mapDomain (fun v : Fin l → ℚ => -v) p * mapDomain (fun v : Fin l → ℚ => -v) q :=
    fun p q => mapDomain_mul (R := ℤ) (negAddMonoidHom : (Fin l → ℚ) →+ (Fin l → ℚ)) p q
  rw [← hX] at hA
  rw [← hX', hQ, ← hXX', hP5, ← hA, hmul] at hA'
  have hQ0 : (∏ j ∈ (Finset.univ.image start)ᶜ,
      (1 - single (-(Pi.single (e (G.comp j)) 1 : Fin l → ℚ)) (1 : ℤ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => one_sub_single_neg_single_ne_zero _
  apply mul_right_cancel₀ hQ0
  rw [hA']
  nth_rewrite 1 [← hC]
  rw [mul_smul_comm, mul_left_comm]

end Diagram

end Grid
