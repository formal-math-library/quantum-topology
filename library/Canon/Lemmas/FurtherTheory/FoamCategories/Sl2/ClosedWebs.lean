/-
Closed webs as sums of shifted empty ladders, with the parameter free.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.FreeWebs
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.TrivialLadderBasis
import Canon.Lemmas.FoamCategories.Sl2.CheckerCube

/-!
# Closed webs with the parameter free

A closed web over labels `0` and `2`, with `n` circles, has `2 ^ n` dotted cups and as many dotted
caps, which are dual and resolve the identity.

* `FurtherTheory.FreeFoam.exists_dualCups`: the cups and the caps.
* `FurtherTheory.FreeFoam.DualCups.existsUnique_sum`: the cups are a basis of the foams from the
  empty ladder over the polynomials in the sphere with three dots.
* `FurtherTheory.FreeFoam.mem_foamIdeal_of_closed_off`: a foam whose closures vanish vanishes.
* `FurtherTheory.FreeFoam.DualCups.nonempty_iso_biproduct`: in `Foam` the web is the sum of `2 ^ n`
  shifted empty ladders.
-/

open CategoryTheory Limits PresentedBicategory FoamCat FoamCat.Sl2 Polynomial

noncomputable section

namespace FurtherTheory.FreeFoam

variable {m n : ℕ} {ℓ : Labels m} {u v w : List (Rung m)} {c : Cell m}

/-- `n` spheres with three dots have degree `4 * n`. -/
theorem param_pow_mem_cellsDeg {x : Option (Labels m)} (n : ℕ) :
    foamCell x [] .param [] ^ n ∈ cellsDeg x [] [] (4 * n) := by
  induction n with
  | zero => simpa using one_mem_cellsDeg x []
  | succ n ih =>
    exact pow_succ (foamCell x [] .param []) n ▸ cellsDeg_of_eq (mul_mem_cellsDeg ih
      (foamCell_mem_cellsDeg (d := 4) rfl rfl fun _ _ => rfl)) (by push_cast; ring)

/-- Over labels `0` and `2` a foam of one degree from the empty ladder to itself is a multiple of
a power of the sphere with three dots. -/
theorem exists_smul_param_pow (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) {d : ℤ}
    (hc : c ∈ cellsDeg (some ℓ) [] [] d) :
    (∀ n : ℕ, d = 4 * n → ∃ k : ℤ, c - k • foamCell (some ℓ) [] .param [] ^ n ∈
      foamIdeal (some ℓ) [] []) ∧
      ((∀ n : ℕ, d ≠ 4 * n) → c ∈ foamIdeal (some ℓ) [] []) := by
  obtain ⟨f, hf⟩ := (bottom_of_mem_foamCells hc.1).exists_polynomial
    fun j hj => by rcases h02 j with e | e <;> simp [e] at hj
  have h := proj_sub_mem hc.2 hf
  have hd : ∀ n : ℕ, proj ℤ Gen.degree d (f.coeff n • foamCell (some ℓ) [] .param [] ^ n) =
      if d = 4 * n then f.coeff n • foamCell (some ℓ) [] .param [] ^ n else 0 := fun n =>
    proj_of_mem (Submodule.smul_mem _ _ (param_pow_mem_cellsDeg n).2) d
  rw [aeval_eq_sum_range, map_sum] at h
  have h' : c - ∑ i ∈ Finset.range (f.natDegree + 1),
      (if d = 4 * i then f.coeff i • foamCell (some ℓ) [] .param [] ^ i else 0) ∈
        foamIdeal (some ℓ) [] [] :=
    (congrArg (c - · ∈ foamIdeal (some ℓ) [] []) (Finset.sum_congr rfl fun i _ => hd i)).mp h
  refine ⟨fun n hn => ⟨f.coeff n, ?_⟩, fun hn => by simpa [hn] using h'⟩
  convert h' using 2
  simpa [hn] using fun hlt => Or.inl (coeff_eq_zero_of_natDegree_lt hlt)

/-- Dotted cups `q` and caps `p` of a closed ladder `w`, dual and resolving the identity. -/
structure DualCups (ℓ : Labels m) (w : List (Rung m)) (q p : Finset (Fin n) → Cell m) : Prop where
  /-- The cups. -/
  cup_mem : ∀ T, q T ∈ cellsDeg (some ℓ) [] w (2 * T.card - n)
  /-- The caps. -/
  cap_mem : ∀ T, p T ∈ cellsDeg (some ℓ) w [] (n - 2 * T.card)
  /-- The cups and the caps are dual. -/
  dual : ∀ T S, q T * p S - (if T = S then 1 else 0) ∈ foamIdeal (some ℓ) [] []
  /-- They resolve the identity. -/
  resolve : ∑ T, p T * q T - 1 ∈ foamIdeal (some ℓ) w w

/-- **Closed webs have dual cups and caps**, `2 ^ n` of each for a web with `2 ^ n` colourings. -/
theorem exists_dualCups (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hw : wordAct Rung.act w (some ℓ) = some ℓ) :
    ∃ (n : ℕ) (_ : LadderColourings ℓ w ≃ (Fin n → Bool)) (q p : Finset (Fin n) → Cell m),
      DualCups ℓ w q p := by
  obtain ⟨n, ψ, hψ⟩ := exists_checkerCube h02 hw
  obtain ⟨q, p, h⟩ := exists_dottedCups Colouring.genericVar_ne Colouring.genericVar_add
    (fun f => Colouring.eq_zero_of_eval₂_genericVar) h02 hw hψ.isCube
  exact ⟨n, ψ, q, p, h.cup_mem, h.cap_mem, h.dual, h.resolve⟩

variable {q p : Finset (Fin n) → Cell m}

/-- **The cups are a basis** of the foams from the empty ladder to a closed web, over the
polynomials in the sphere with three dots. -/
theorem DualCups.existsUnique_sum (h : DualCups ℓ w q p) (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hc : c ∈ foamCells (some ℓ) [] w) : ∃! f : Finset (Fin n) → ℤ[X],
      c - ∑ T, aeval (foamCell (some ℓ) [] .param []) (f T) * q T ∈ foamIdeal (some ℓ) [] w := by
  have hpoly : ∀ T, ∃ f : ℤ[X], c * p T - aeval (foamCell (some ℓ) [] .param []) f ∈
      foamIdeal (some ℓ) [] [] := fun T =>
    (bottom_of_mem_foamCells (mul_mem_cells hc (h.cap_mem T).1)).exists_polynomial
      fun j hj => by rcases h02 j with e | e <;> simp [e] at hj
  choose f hf using hpoly
  refine ⟨f, ?_, fun g hg => funext fun S => ?_⟩
  · have h₁ := mul_mem_ideal_of_mem_cells' hc h.resolve
    have h₂ : ∑ T, (c * p T - aeval (foamCell (some ℓ) [] .param []) (f T)) * q T ∈
        foamIdeal (some ℓ) [] w :=
      Submodule.sum_mem _ fun T _ => mul_mem_ideal_of_mem_cells (hf T) (h.cup_mem T).1
    convert sub_mem h₂ h₁ using 1
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_one, mul_assoc]
    abel
  · have h₁ : _ ∈ foamIdeal (some ℓ) [] [] := mul_mem_ideal_of_mem_cells hg (h.cap_mem S).1
    have h₂ : ∑ T, aeval (foamCell (some ℓ) [] .param []) (g T) *
        (q T * p S - if T = S then 1 else 0) ∈ foamIdeal (some ℓ) [] [] :=
      Submodule.sum_mem _ fun T _ =>
        mul_mem_ideal_of_mem_cells' (aeval_param_mem_cells _) (h.dual T S)
    have h₃ := sub_mem (hf S) (add_mem h₁ h₂)
    refine sub_eq_zero.1 ((Colouring.aeval_param_mem_foamIdeal_iff (ℓ := ℓ)).1 ?_)
    convert h₃ using 1
    simp only [map_sub, mul_sub, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_assoc]
    abel

/-- **Closing off.** A foam between closed webs vanishes when all the closed foams that it
completes do. -/
theorem mem_foamIdeal_of_closed_off (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hu : wordAct Rung.act u (some ℓ) = some ℓ) (hv : wordAct Rung.act v (some ℓ) = some ℓ)
    (hc : c ∈ foamCells (some ℓ) u v)
    (h : ∀ α β, α ∈ foamCells (some ℓ) [] u → β ∈ foamCells (some ℓ) v [] →
      α * c * β ∈ foamIdeal (some ℓ) [] []) : c ∈ foamIdeal (some ℓ) u v := by
  obtain ⟨n, -, q, p, hq⟩ := exists_dualCups h02 hu
  obtain ⟨n', -, q', p', hq'⟩ := exists_dualCups h02 hv
  have h₁ := mul_mem_ideal_of_mem_cells hq.resolve hc
  have h₂ : ∀ T, q T * c ∈ foamIdeal (some ℓ) [] v := fun T => by
    have h₃ := mul_mem_ideal_of_mem_cells' (mul_mem_cells (hq.cup_mem T).1 hc) hq'.resolve
    have h₄ : ∑ S, q T * c * p' S * q' S ∈ foamIdeal (some ℓ) [] v :=
      Submodule.sum_mem _ fun S _ => mul_mem_ideal_of_mem_cells
        (h _ _ (hq.cup_mem T).1 (hq'.cap_mem S).1) (hq'.cup_mem S).1
    convert sub_mem h₄ h₃ using 1
    simp only [mul_sub, Finset.mul_sum, mul_one, mul_assoc]
    abel
  have h₅ : ∑ T, p T * (q T * c) ∈ foamIdeal (some ℓ) u v :=
    Submodule.sum_mem _ fun T _ => mul_mem_ideal_of_mem_cells' (hq.cap_mem T).1 (h₂ T)
  convert sub_mem h₅ h₁ using 1
  simp only [sub_mul, Finset.sum_mul, one_mul, mul_assoc]
  abel

/-- **A closed web is the sum of shifted empty ladders**, one for each dotted cup. -/
theorem DualCups.nonempty_iso_biproduct (h : DualCups ℓ w q p)
    (hw : wordAct Rung.act w (some ℓ) = some ℓ) (t : ℤ) :
    Nonempty (Foam.web w t hw ≅ ⨁ fun T : Finset (Fin n) =>
      (Foam.web [] (t + 2 * T.card - n) rfl : Foam.obj m (some ℓ) ⟶ Foam.obj m (some ℓ))) := by
  have hq : ∀ T, q T ∈ cellsDeg (some ℓ) [] w (t + 2 * T.card - n - t) := fun T =>
    cellsDeg_of_eq (h.cup_mem T) (by ring)
  have hp : ∀ T, p T ∈ cellsDeg (some ℓ) w [] (t - (t + 2 * T.card - n)) := fun T =>
    cellsDeg_of_eq (h.cap_mem T) (by ring)
  let B : Bicone fun T : Finset (Fin n) =>
      (Foam.web [] (t + 2 * T.card - n) rfl : Foam.obj m (some ℓ) ⟶ Foam.obj m (some ℓ)) :=
    { pt := Foam.web w t hw
      π := fun T => homOf (hp T)
      ι := fun T => homOf (hq T)
      ι_π := fun T S => by
        split_ifs with e
        · subst e
          exact (homOf_comp_eq (hq T) (hp T) _ (by simpa using h.dual T T)).trans homOf_one
        · exact (homOf_comp_eq (hq T) (hp S) (zero_mem _) (by simpa [e] using h.dual T S)).trans
            homOf_zero }
  refine ⟨biproduct.uniqueUpToIso _ (isBilimitOfTotal B ?_)⟩
  have hpq : ∀ T, p T * q T ∈ cellsDeg (some ℓ) w w (t - t) := fun T =>
    cellsDeg_of_eq (mul_mem_cellsDeg (hp T) (hq T)) (by ring)
  calc ∑ T, homOf (hp T) ≫ homOf (hq T) = ∑ T, homOf (hpq T) :=
        Finset.sum_congr rfl fun T _ => homOf_comp
    _ = 𝟙 _ := ((homOf_sum _ hpq).symm.trans (homOf_eq_iff.2 h.resolve)).trans homOf_one

end FurtherTheory.FreeFoam
