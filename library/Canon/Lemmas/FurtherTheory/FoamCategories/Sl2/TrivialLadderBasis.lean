/-
The endomorphisms of a trivial ladder have a basis of products of dots.
-/
import Canon.Lemmas.FurtherTheory.Sl2Foam.Faithful

/-!
# A basis of the foams from a trivial ladder to itself

Up to relations every foam from a trivial ladder to itself is, in one way only, a sum of products
of a polynomial in the sphere with three dots and of dots on different uprights labelled `1`.

* `FurtherTheory.FreeFoam.dotProd`: the product of the dots on the uprights in a set.
* `FurtherTheory.FreeFoam.existsUnique_sum_dotProd`: these products are a basis.
-/

open PresentedBicategory FoamCat FoamCat.Sl2 Polynomial FurtherTheory.Sl2Foam

noncomputable section

namespace FurtherTheory.FreeFoam

variable {m : ℕ} {x : Option (Labels m)} {ℓ : Labels m} {L : List (Fin m)} {c : Cell m}

/-- The product of the dots on those uprights of the list `L` that lie in `S`. -/
def dotProd (x : Option (Labels m)) (L : List (Fin m)) (S : Finset (Fin m)) : Cell m :=
  ((L.filter (· ∈ S)).map fun j => foamCell x [] (.dot j) []).prod

/-- Products of dots are foams. -/
theorem dotProd_mem_cells (S : Finset (Fin m)) : dotProd x L S ∈ foamCells x [] [] := by
  induction L with
  | nil => exact one_mem_cells _ _
  | cons j L ih =>
    simp only [dotProd, List.filter_cons] at ih ⊢
    split_ifs
    · rw [List.map_cons, List.prod_cons]
      exact mul_mem_cells (foamCell_mem_of_eq rfl rfl) ih
    · exact ih

/-- An upright outside the list does not matter. -/
theorem dotProd_insert_of_notMem {j : Fin m} (hj : j ∉ L) (S : Finset (Fin m)) :
    dotProd x L (insert j S) = dotProd x L S := by
  unfold dotProd
  congr 2
  refine List.filter_congr fun i hi => ?_
  have : i ≠ j := fun e => hj (e ▸ hi)
  simp [this]

/-- The first upright of the list, in the set. -/
theorem dotProd_cons_insert {j : Fin m} (hj : j ∉ L) (S : Finset (Fin m)) :
    dotProd x (j :: L) (insert j S) = foamCell x [] (.dot j) [] * dotProd x L S := by
  rw [← dotProd_insert_of_notMem hj]
  simp [dotProd]

/-- The first upright of the list, not in the set. -/
theorem dotProd_cons_of_notMem {j : Fin m} {S : Finset (Fin m)} (hj : j ∉ S) :
    dotProd x (j :: L) S = dotProd x L S := by
  simp [dotProd, hj]

/-- Polynomials in the sphere with three dots are foams. -/
theorem aeval_param_mem_cells (f : ℤ[X]) :
    aeval (foamCell x [] .param []) f ∈ foamCells x [] [] :=
  squareFree_le_cells (L := []) (Submodule.mem_sup_left ⟨f, rfl⟩)

/-- The sum over the subsets of a list with one more upright. -/
theorem sum_dotProd_cons {j : Fin m} (hj : j ∉ L) (f : Finset (Fin m) → ℤ[X]) :
    ∑ S ∈ (j :: L).toFinset.powerset,
        aeval (foamCell x [] .param []) (f S) * dotProd x (j :: L) S =
      ∑ S ∈ L.toFinset.powerset, aeval (foamCell x [] .param []) (f S) * dotProd x L S +
        ∑ S ∈ L.toFinset.powerset, aeval (foamCell x [] .param []) (f (insert j S)) *
          (foamCell x [] (.dot j) [] * dotProd x L S) := by
  have hj' : j ∉ L.toFinset := by simpa using hj
  rw [List.toFinset_cons, Finset.sum_powerset_insert hj']
  congr 1
  · refine Finset.sum_congr rfl fun S hS => ?_
    rw [dotProd_cons_of_notMem fun h => hj' (Finset.mem_powerset.1 hS h)]
  · exact Finset.sum_congr rfl fun S _ => by rw [dotProd_cons_insert hj]

/-- Combinations with each dot at most once are sums of such products. -/
theorem exists_sum_of_mem_squareFree (hL : L.Nodup) (hc : c ∈ squareFree x L) :
    ∃ f : Finset (Fin m) → ℤ[X], c - ∑ S ∈ L.toFinset.powerset,
      aeval (foamCell x [] .param []) (f S) * dotProd x L S ∈ foamIdeal x [] [] := by
  induction L generalizing c with
  | nil =>
    obtain ⟨_, ⟨f, rfl⟩, i, hi, rfl⟩ := Submodule.mem_sup.1 hc
    refine ⟨fun _ => f, ?_⟩
    change aeval _ f + i - _ ∈ _
    simpa [dotProd] using hi
  | cons j L ih =>
    obtain ⟨hj, hL⟩ := List.nodup_cons.1 hL
    obtain ⟨b, hb, _, ⟨b', hb', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hc
    obtain ⟨f, hf⟩ := ih hL hb
    obtain ⟨g, hg⟩ := ih hL hb'
    have hD : foamCell x [] (.dot j) [] ∈ foamCells x ([] : List (Rung m)) [] :=
      foamCell_mem_of_eq rfl rfl
    refine ⟨fun S => if j ∈ S then g (S.erase j) else f S, ?_⟩
    rw [sum_dotProd_cons hj]
    have hj' : ∀ S ∈ L.toFinset.powerset, j ∉ S := fun S hS h =>
      hj (by simpa using Finset.mem_powerset.1 hS h)
    have e₁ : ∑ S ∈ L.toFinset.powerset, aeval (foamCell x [] .param [])
        (if j ∈ S then g (S.erase j) else f S) * dotProd x L S =
        ∑ S ∈ L.toFinset.powerset, aeval (foamCell x [] .param []) (f S) * dotProd x L S :=
      Finset.sum_congr rfl fun S hS => by rw [if_neg (hj' S hS)]
    have e₂ : ∑ S ∈ L.toFinset.powerset, aeval (foamCell x [] .param [])
        (if j ∈ insert j S then g ((insert j S).erase j) else f (insert j S)) *
          (foamCell x [] (.dot j) [] * dotProd x L S) =
        ∑ S ∈ L.toFinset.powerset, aeval (foamCell x [] .param []) (g S) *
          (foamCell x [] (.dot j) [] * dotProd x L S) :=
      Finset.sum_congr rfl fun S hS => by
        rw [if_pos (Finset.mem_insert_self _ _), Finset.erase_insert (hj' S hS)]
    rw [e₁, e₂, LinearMap.mulLeft_apply]
    have h₂ := mul_mem_ideal_of_mem_cells' hD hg
    have h₃ : ∑ S ∈ L.toFinset.powerset,
        (foamCell x [] (.dot j) [] * aeval (foamCell x [] .param []) (g S) -
          aeval (foamCell x [] .param []) (g S) * foamCell x [] (.dot j) []) * dotProd x L S ∈
        foamIdeal x [] [] :=
      Submodule.sum_mem _ fun S _ => mul_mem_ideal_of_mem_cells
        (commute_sub_mem hD (aeval_param_mem_cells _)) (dotProd_mem_cells S)
    convert add_mem (add_mem hf h₂) h₃ using 1
    simp only [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, mul_assoc]
    abel

/-- **The products of dots generate**: every foam from a trivial ladder to itself is, up to
relations, a sum of them with polynomials in the sphere with three dots as coefficients. -/
theorem exists_sum_dotProd (hc : c ∈ foamCells (some ℓ) [] []) :
    ∃ f : Finset (Fin m) → ℤ[X], c - ∑ S ∈ (thinUprights ℓ).toFinset.powerset,
      aeval (foamCell (some ℓ) [] .param []) (f S) * dotProd (some ℓ) (thinUprights ℓ) S ∈
        foamIdeal (some ℓ) [] [] :=
  exists_sum_of_mem_squareFree ((List.nodup_finRange m).filter _) (mem_squareFree_of_mem_cells hc)

/-- Such sums are combinations with each dot at most once. -/
theorem sum_mem_squareFree (hL : L.Nodup) (f : Finset (Fin m) → ℤ[X]) :
    ∑ S ∈ L.toFinset.powerset, aeval (foamCell x [] .param []) (f S) * dotProd x L S ∈
      squareFree x L := by
  induction L generalizing f with
  | nil =>
    refine Submodule.mem_sup_left ⟨f ∅, ?_⟩
    change aeval _ (f ∅) = _
    simp [dotProd]
  | cons j L ih =>
    obtain ⟨hj, hL⟩ := List.nodup_cons.1 hL
    have hD : foamCell x [] (.dot j) [] ∈ foamCells x ([] : List (Rung m)) [] :=
      foamCell_mem_of_eq rfl rfl
    rw [sum_dotProd_cons hj]
    refine add_mem (Submodule.mem_sup_left (ih hL f)) ?_
    have h₁ : foamCell x [] (.dot j) [] * ∑ S ∈ L.toFinset.powerset,
        aeval (foamCell x [] .param []) (f (insert j S)) * dotProd x L S ∈
        squareFree x (j :: L) :=
      Submodule.mem_sup_right ⟨_, ih hL fun S => f (insert j S), rfl⟩
    have h₂ : ∑ S ∈ L.toFinset.powerset,
        (foamCell x [] (.dot j) [] * aeval (foamCell x [] .param []) (f (insert j S)) -
          aeval (foamCell x [] .param []) (f (insert j S)) * foamCell x [] (.dot j) []) *
            dotProd x L S ∈ squareFree x (j :: L) :=
      ideal_le_squareFree (Submodule.sum_mem _ fun S _ => mul_mem_ideal_of_mem_cells
        (commute_sub_mem hD (aeval_param_mem_cells _)) (dotProd_mem_cells S))
    convert sub_mem h₁ h₂ using 1
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    abel

section Separate

variable {K : Type*} [Field K] {σ : Bool → K} (hne : σ false ≠ σ true)
  (hadd : σ false + σ true = 0)
  (hval : ∀ f : Polynomial ℤ, f.eval₂ (Int.castRingHom K) (σ false ^ 2) = 0 → f = 0)

include hne hadd hval in
/-- A combination without the dot `j` and the multiple of another one by this dot vanish together
only if both do. -/
theorem mem_foamIdeal_of_add_dot_mul {j : Fin m} (hj : j ∉ L) (h1 : ℓ j = 1) {b b' : Cell m}
    (hb : b ∈ squareFree (some ℓ) L) (hb' : b' ∈ squareFree (some ℓ) L)
    (h : b + foamCell (some ℓ) [] (.dot j) [] * b' ∈ foamIdeal (some ℓ) [] []) :
    b ∈ foamIdeal (some ℓ) [] [] ∧ b' ∈ foamIdeal (some ℓ) [] [] := by
  obtain ⟨f, hf, hf'⟩ := exists_scale hne hadd hb
  obtain ⟨g, hg, hg'⟩ := exists_scale hne hadd hb'
  have path : ∀ R, Colouring.fits (some ℓ) R →
      IsPath Colouring.fits Colouring.rungMove (some ℓ) ([] : List (Rung m)) [R] :=
    fun R hR => ⟨⟨R, rfl⟩, R, rfl, hR⟩
  have key : ∀ R, Colouring.fits (some ℓ) R →
      f R + Colouring.dotValue σ R j * g R = 0 := by
    intro R hR
    have e := Colouring.pathOp_eq_zero_of_mem_ideal_relations hne hadd h
      (Finsupp.single_mem_supported K 1 (path R hR))
    rw [map_add, LinearMap.add_apply, hf R hR, pathOp_mul, LinearMap.comp_apply,
      Colouring.pathOp_foamCell (u := []) (v := []) (.dot j) (path R hR)] at e
    have e' := Colouring.labelOp_dot_piece (x := σ) (pre := []) (post := [])
      (R := R) j (u := 0) (v := 0) rfl rfl
    simp only [List.nil_append, List.append_nil] at e'
    rw [List.length_nil, e', map_smul, hg R hR, smul_smul, ← add_smul, Finsupp.smul_single,
      Finsupp.single_eq_zero, smul_eq_mul, mul_one] at e
    exact e
  have hb'0 : b' ∈ foamIdeal (some ℓ) [] [] := by
    refine faithful_nil hne hadd hval b' (squareFree_le_cells hb') fun s hs => ?_
    obtain ⟨⟨R, rfl⟩, R₀, hR₀, hR⟩ := hs
    obtain rfl : R = R₀ := by simpa using hR₀
    let R' : Colouring m := fun p i => if i = j then R (!p) i else R p i
    have hR' : Colouring.fits (some ℓ) R' := by
      refine hR.trans (congrArg some (funext fun i => Fin.ext ?_))
      simp only [Colouring.labels_val, Colouring.number, R']
      split_ifs <;> simp [add_comm]
    have same : ∀ i ∈ L, ∀ p, R' p i = R p i := fun i hi p =>
      if_neg fun e => hj (by rwa [e] at hi)
    have k₁ := key R hR
    have k₂ := key R' hR'
    rw [hf' R' R same, hg' R' R same] at k₂
    have hn : (R false j).toNat + (R true j).toNat = 1 := by
      have := congrArg (fun ν : Labels m => ((ν j : ℕ))) (Option.some.inj hR)
      simpa [h1, Colouring.number] using this.symm
    have hd : Colouring.dotValue σ R j -
        Colouring.dotValue σ R' j ≠ 0 := by
      simp only [Colouring.dotValue, Colouring.number, R', if_true, Bool.not_false,
        Bool.not_true, add_comm ((R true j).toNat), hn]
      rcases hf : R false j <;> rcases ht : R true j <;>
        simp [hf, ht, sub_eq_zero, hne, hne.symm] at hn ⊢
    have hz : g R = 0 :=
      (mul_eq_zero.1 (by linear_combination k₁ - k₂ :
        (Colouring.dotValue σ R j -
          Colouring.dotValue σ R' j) * g R = 0)).resolve_left hd
    rw [hg R hR, hz, zero_smul]
  refine ⟨?_, hb'0⟩
  have h' := sub_mem h (mul_mem_ideal_of_mem_cells'
    (foamCell_mem_of_eq (x := some ℓ) (u := []) (p := .dot j) (v := []) rfl rfl) hb'0)
  rwa [add_sub_cancel_right] at h'

end Separate

/-- **The products of dots are independent** over the polynomials in the sphere with three
dots. -/
theorem eq_zero_of_sum_dotProd_mem (hL : L.Nodup) (h1 : ∀ j ∈ L, ℓ j = 1)
    {f : Finset (Fin m) → ℤ[X]} (hf : ∑ S ∈ L.toFinset.powerset,
      aeval (foamCell (some ℓ) [] .param []) (f S) * dotProd (some ℓ) L S ∈
        foamIdeal (some ℓ) [] []) : ∀ S ∈ L.toFinset.powerset, f S = 0 := by
  induction L generalizing f with
  | nil =>
    intro S hS
    obtain rfl : S = ∅ := by simpa using hS
    exact Colouring.aeval_param_mem_foamIdeal_iff.1 (by simpa [dotProd] using hf)
  | cons j L ih =>
    obtain ⟨hj, hL⟩ := List.nodup_cons.1 hL
    have h1' : ∀ i ∈ L, ℓ i = 1 := fun i hi => h1 i (List.mem_cons_of_mem _ hi)
    have hD : foamCell (some ℓ) [] (.dot j) [] ∈ foamCells (some ℓ) ([] : List (Rung m)) [] :=
      foamCell_mem_of_eq rfl rfl
    rw [sum_dotProd_cons hj] at hf
    have h₂ : ∑ S ∈ L.toFinset.powerset,
        (foamCell (some ℓ) [] (.dot j) [] *
            aeval (foamCell (some ℓ) [] .param []) (f (insert j S)) -
          aeval (foamCell (some ℓ) [] .param []) (f (insert j S)) *
            foamCell (some ℓ) [] (.dot j) []) * dotProd (some ℓ) L S ∈ foamIdeal (some ℓ) [] [] :=
      Submodule.sum_mem _ fun S _ => mul_mem_ideal_of_mem_cells
        (commute_sub_mem hD (aeval_param_mem_cells _)) (dotProd_mem_cells S)
    obtain ⟨k₁, k₂⟩ := mem_foamIdeal_of_add_dot_mul Colouring.genericVar_ne
      Colouring.genericVar_add (fun _ => Colouring.eq_zero_of_eval₂_genericVar) hj
      (h1 j List.mem_cons_self)
      (sum_mem_squareFree hL f) (sum_mem_squareFree hL fun S => f (insert j S)) (by
        convert add_mem hf h₂ using 1
        simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
        abel)
    intro S hS
    by_cases hjS : j ∈ S
    · rw [← Finset.insert_erase hjS]
      refine ih hL h1' k₂ _ (Finset.mem_powerset.2 fun i hi => ?_)
      have hi' := Finset.mem_powerset.1 hS (Finset.mem_of_mem_erase hi)
      rw [List.toFinset_cons, Finset.mem_insert] at hi'
      exact hi'.resolve_left (Finset.ne_of_mem_erase hi)
    · refine ih hL h1' k₁ S (Finset.mem_powerset.2 fun i hi => ?_)
      have hi' := Finset.mem_powerset.1 hS hi
      rw [List.toFinset_cons, Finset.mem_insert] at hi'
      exact hi'.resolve_left fun e => hjS (e ▸ hi)

/-- **The products of dots are a basis** of the foams from a trivial ladder to itself, over the
polynomials in the sphere with three dots. -/
theorem existsUnique_sum_dotProd (hc : c ∈ foamCells (some ℓ) [] []) :
    ∃! f : Finset (Fin m) → ℤ[X], (∀ S, f S ≠ 0 → ∀ j ∈ S, ℓ j = 1) ∧
      c - ∑ S, aeval (foamCell (some ℓ) [] .param []) (f S) * dotProd (some ℓ) (List.finRange m) S ∈
        foamIdeal (some ℓ) [] [] := by
  have hmem : ∀ S, S ∈ (thinUprights ℓ).toFinset.powerset ↔ ∀ j ∈ S, ℓ j = 1 := fun S => by
    simp [thinUprights, Finset.subset_iff]
  have hprod : ∀ S, (∀ j ∈ S, ℓ j = 1) →
      dotProd (some ℓ) (thinUprights ℓ) S = dotProd (some ℓ) (List.finRange m) S := fun S hS => by
    rw [dotProd, dotProd, thinUprights, List.filter_filter]
    congr 2
    exact List.filter_congr fun j _ => by by_cases h : j ∈ S <;> simp [h, hS]
  have hsum : ∀ f : Finset (Fin m) → ℤ[X], (∀ S, f S ≠ 0 → ∀ j ∈ S, ℓ j = 1) →
      ∑ S ∈ (thinUprights ℓ).toFinset.powerset,
        aeval (foamCell (some ℓ) [] .param []) (f S) * dotProd (some ℓ) (thinUprights ℓ) S =
      ∑ S, aeval (foamCell (some ℓ) [] .param []) (f S) * dotProd (some ℓ) (List.finRange m) S :=
    fun f hf => (Finset.sum_congr rfl fun S hS => by rw [hprod S ((hmem S).1 hS)]).trans
      (Finset.sum_subset (Finset.subset_univ _) fun S _ hS => by
        rw [not_not.1 fun h => hS ((hmem S).2 (hf S h)), map_zero, zero_mul])
  obtain ⟨f, hf⟩ := exists_sum_dotProd hc
  refine ⟨fun S => if ∀ j ∈ S, ℓ j = 1 then f S else 0, ⟨fun S hS => ?_, ?_⟩, fun g hg => ?_⟩
  · by_contra h
    exact hS (if_neg h)
  · rw [← hsum _ fun S hS => by by_contra h; exact hS (if_neg h)]
    rwa [Finset.sum_congr rfl fun S hS => by rw [if_pos ((hmem S).1 hS)]]
  · have hsub := sub_mem hf hg.2
    rw [← hsum g hg.1, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib] at hsub
    have h := eq_zero_of_sum_dotProd_mem (L := thinUprights ℓ) (f := fun S => g S - f S)
      ((List.nodup_finRange m).filter _) (fun j hj => by simpa [thinUprights] using hj)
      (by simpa only [map_sub, sub_mul] using hsub)
    funext S
    split_ifs with hS
    · exact sub_eq_zero.1 (h S ((hmem S).2 hS))
    · exact not_not.1 fun h => hS (hg.1 S h)

end FurtherTheory.FreeFoam
