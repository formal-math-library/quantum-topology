/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.FurtherPoints
import Canon.Lemmas.FurtherProofs.BasicBundle.GluedByWord
import Canon.Lemmas.FurtherProofs.BasicBundle.TangentRoots
import Canon.Lemmas.FurtherProofs.BasicBundle.WordBaseChange
import Canon.Lemmas.FurtherProofs.BasicBundle.WordLevel

/-!
# Words of rational functions on a curve

The vacua of a curve with marked points are invariant under the words in the root elements with
coefficients in the rational functions regular off the points.  Hence two words over the function
field which differ by a point of the group regular off a point `x` on the left and by one regular at
`x` on the right have proportional values at the vacua of `x`.

## Main results

* `HopfAlgebra.CellDatum.apply_tprod_wordApply`: the invariance.
* `HopfAlgebra.CellDatum.exists_factor_of_curveField`: **the factors at all levels.**
-/

noncomputable section

open CFT LieAlgebra LieAlgebra.AffineLaurent StackVerlinde.Bridge
open AlgebraicSet CurveField CurveField.Complex
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y} {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm}
  {F : Type} [Field F] [Algebra ℂ F] [IsCurveField ℂ F]

/-- **Vacua are invariant** under the words of functions regular off the points. -/
theorem apply_tprod_wordApply {ℓ : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : LevelModule hκ hκs ℓ V} {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    {p : J ↪ Surface F} {π : J → F} {hπ : ∀ j, ord (p j).place (π j) = 1}
    {ε : J → F →+* LaurentSeries ℂ} (hε : ∀ j, IsExpansion (p j) (π j) (ε j))
    (hn : ∀ i f v, ∃ k, (ρ.toLieHom (loop hκ hκs (f ⊗ₜ D.rootVector i)) ^ k) v = 0)
    {ψ : Module.Dual ℂ (⨂[ℂ] _ : J, V)}
    (hψ : ψ ∈ conformalBlocks (insertionData p hπ) fun _ => ρ) {u : List (ι × F)}
    (hu : ∀ q ∈ u, ∀ y ∉ Set.range p, q.2 ∈ y.place.ring) (v : J → V) :
    ψ (PiTensorProduct.tprod ℂ fun j => D.wordApply ρ (u.map (Prod.map id (ε j))) (v j)) =
      ψ (PiTensorProduct.tprod ℂ v) := by
  induction u with
  | nil => rfl
  | cons q u ih =>
    rw [← ih fun q hq => hu q (List.mem_cons_of_mem _ hq)]
    have hA : ∀ (j : J) (v : V), ∃ n,
        (ρ.toLieHom (loop hκ hκs (ε j q.2 ⊗ₜ D.rootVector q.1)) ^ n) v = 0 := fun j => hn _ _
    refine (congrArg ψ (LieAlgebra.expSum_sum_factorMap_tprod hA fun j =>
      D.wordApply ρ (u.map (Prod.map id (ε j))) (v j)).symm).trans
      (LaszloLoops.apply_locExp_eq (LieAlgebra.exists_pow_sum_factorMap_eq_zero hA) (fun t => ?_) _)
    have h := (Propagation.mem_conformalBlocks_iff _).1 hψ (fun j => ε j q.2)
      ((mem_expansions_iff hε).2 ⟨q.2, hu q List.mem_cons_self, fun _ => rfl⟩) (D.rootVector q.1)
    have h1 := LinearMap.congr_fun h t
    rw [LinearMap.comp_apply, tupleAction_apply] at h1
    exact h1

omit [IsCurveField ℂ F] in
/-- Words of functions which differ by a point of the group whose expansion has no pole on the right
have proportional vectors, and at level `ℓ` the factor is the power of one number. -/
theorem exists_factor_of_expansion [Algebra.FiniteType ℂ H] [IsSimple ℂ (PointDerivation ℂ H)]
    (N₁ : D.VacuumModule hκ hκs 1) {ε : F →+* LaurentSeries ℂ}
    (hε : ∀ c : ℂ, ε (algebraMap ℂ F c) = HahnSeries.single 0 c) {w w' : List (ι × F)}
    (h : ∀ a, ε (((D.word w')⁻¹ * D.word w).toAlgHom a) ∈ LaurentSeries.degreeGE 0) :
    ∃ c : ℂˣ, ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ),
      D.wordApply N.ρ (w.map (Prod.map id ε)) N.v₀ =
        (c : ℂ) ^ ℓ • D.wordApply N.ρ (w'.map (Prod.map id ε)) N.v₀ := by
  let e : F →ₐ[ℂ] LaurentSeries ℂ := { ε with commutes' := hε }
  have he (w : List (ι × F)) :
      pointsMap ℂ H e (D.word w) = D.wordLoop (w.map (Prod.map id ε)) := D.map_word e w
  obtain ⟨c, hc⟩ := D.exists_factor_right N₁ (w := w.map (Prod.map id ε))
    (w' := w'.map (Prod.map id ε)) fun a => by
      rw [← he, ← he, ← map_inv, ← map_mul]
      exact h a
  refine ⟨c, fun ℓ N => (TensorProduct.lid ℂ N.V).symm.injective ?_⟩
  have h1 := hc ℓ N
  rw [wordVector_eq_tmul, wordVector_eq_tmul, ← TensorProduct.tmul_smul] at h1
  exact h1

variable {I : Type} [Fintype I] {A : AffineDatum I (PointDerivation ℂ H)}
  (hA : ∀ a, ∃ z : I → ℂ, ∀ i, ⁅A.gen.h i, D.rootVector a⁆ = z i • D.rootVector a)
  {hκ : A.form.lieInvariant (PointDerivation ℂ H)} {hκs : A.form.IsSymm}

include hA

/-- Vacuum modules are integrable. -/
theorem VacuumModule.isIntegrable [Algebra.FiniteType ℂ H]
    [IsSimple ℂ (PointDerivation ℂ H)] {ℓ : ℕ} (N : D.VacuumModule hκ hκs ℓ) :
    A.IsIntegrable N.ρ 0 N.v₀ where
  pos f x hf := N.isVacuumModule.regular_apply f x fun n hn => hf n hn.le
  raise i := N.isVacuumModule.regular_apply _ _ fun n hn => HahnSeries.coeff_single_of_ne hn.ne
  weight i := (N.isVacuumModule.regular_apply _ _ fun n hn =>
    HahnSeries.coeff_single_of_ne hn.ne).trans (zero_smul ℂ _).symm
  ne_zero := N.isVacuumModule.ne_zero
  gen := N.isVacuumModule.eq_top
  nil := by
    rintro (_ | i)
    · obtain ⟨a, ha⟩ := D.exists_E_mem_span hA
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 ha
      obtain ⟨k, hk⟩ := N.isVacuumModule.exists_pow_apply_eq_zero a (-1) N.v₀
      refine ⟨k, ?_⟩
      rw [AffineDatum.f, ← hr, AffineDatum.mono_smul, map_smul, smul_pow, LinearMap.smul_apply]
      exact (congrArg _ hk).trans (smul_zero _)
    · exact ⟨1, by
        rw [pow_one]
        exact N.isVacuumModule.regular_apply _ _ fun n hn => HahnSeries.coeff_single_of_ne hn.ne⟩

/-- **Words of rational functions with the same bundle**: if they differ by a point of the group
regular off `x` on the left and by one regular at `x` on the right, their values at the vacua of `x`
are proportional, and at level `ℓ` the factor is the power of one number. -/
theorem exists_factor_of_curveField [Algebra.FiniteType ℂ H]
    [IsSimple ℂ (PointDerivation ℂ H)] (N₁ : D.VacuumModule hκ hκs 1) {x : Surface F}
    {π : F} {ε : F →+* LaurentSeries ℂ} (hπ : ord x.place π = 1) (hε : IsExpansion x π ε)
    {u w w' : List (ι × F)} (hu : ∀ y ≠ x, ∀ a, (D.word u).toAlgHom a ∈ y.place.ring)
    (hx : ∀ a, ε (((D.word u * D.word w')⁻¹ * D.word w).toAlgHom a) ∈ LaurentSeries.degreeGE 0) :
    ∃ c : ℂˣ, ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ) (φ : Module.Dual ℂ N.V),
      (∀ f : F, (∀ y ≠ x, f ∈ y.place.ring) → ∀ a v,
        φ (N.ρ.toLieHom (loop hκ hκs (ε f ⊗ₜ a)) v) = 0) →
      φ (D.wordApply N.ρ (w.map (Prod.map id ε)) N.v₀) =
        c ^ ℓ * φ (D.wordApply N.ρ (w'.map (Prod.map id ε)) N.v₀) := by
  classical
  choose δ hδ using fun y : Surface F => exists_isExpansion y (ord_uniformiser y)
  have hb (y : Surface F) : ∃ b : ℂˣ, (y = x → b = 1) ∧ (y ≠ x →
      ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ),
        D.wordApply N.ρ (u.map (Prod.map id (δ y))) N.v₀ = (b : ℂ) ^ ℓ • N.v₀) := by
    rcases eq_or_ne y x with rfl | hy
    · exact ⟨1, fun _ => rfl, fun h => absurd rfl h⟩
    · obtain ⟨b, hb⟩ := exists_factor_of_expansion N₁ (hδ y).map_const (w := u) (w' := [])
        fun a => by
          rw [show D.word ([] : List (ι × F)) = 1 from rfl, inv_one, one_mul]
          exact fun n hn => (hδ y).coeff_eq_zero _ (hu y hy a) n hn
      exact ⟨b, fun h => absurd h hy, fun _ => hb⟩
  choose b hbx hb using hb
  obtain ⟨c, hc⟩ := exists_factor_of_expansion N₁ hε.map_const (w := w) (w' := u ++ w') fun a => by
    rw [show D.word (u ++ w') = D.word u * D.word w' by simp [word]]
    exact hx a
  have hS : {y : Surface F | ∃ q ∈ u, q.2 ∉ y.place.ring}.Finite :=
    (u.finite_toSet.biUnion fun q _ => finite_setOf_notMem (k := ℂ) q.2).subset
      fun y ⟨q, hq, hy⟩ => Set.mem_biUnion hq hy
  refine ⟨c * (∏ y ∈ insert x hS.toFinset, b y)⁻¹, fun ℓ N φ hφ => ?_⟩
  obtain ⟨J, _, _, _, j₀, p, π', hπ', ε', hε', rfl, rfl, hδ', hr, ψ, hψ, hval⟩ :=
    (N.isIntegrable hA).exists_further_points hπ hε hφ hδ hS.toFinset
  have hn := D.exists_pow_rootLoop_eq_zero N.isSmooth N.isVacuumModule.exists_pow_apply_eq_zero
  have hprod : ∏ j, b (p j) = ∏ y ∈ insert (p j₀) hS.toFinset, b y := by
    rw [← Finset.prod_map Finset.univ p b]
    refine Finset.prod_congr (Finset.coe_injective ?_) fun _ _ => rfl
    rw [Finset.coe_map, Finset.coe_univ, Set.image_univ, hr, Finset.coe_insert]
  set m := D.wordApply N.ρ (w'.map (Prod.map id (ε' j₀))) N.v₀
  have h1 := apply_tprod_wordApply hε' hn hψ (u := u) (fun q hq y hy => by
    rw [hr] at hy
    exact not_not.1 fun h => hy (Or.inr (hS.mem_toFinset.2 ⟨q, hq, h⟩)))
      (Function.update (fun _ => N.v₀) j₀ m)
  have h2 : (fun j => D.wordApply N.ρ (u.map (Prod.map id (ε' j)))
      (Function.update (fun _ => N.v₀) j₀ m j)) = fun j => (b (p j) : ℂ) ^ ℓ •
        Function.update (fun _ => N.v₀) j₀ (D.wordApply N.ρ (u.map (Prod.map id (ε' j₀))) m) j := by
    funext j
    rcases eq_or_ne j j₀ with rfl | hj
    · rw [Function.update_self, Function.update_self, hbx _ rfl, Units.val_one, one_pow, one_smul]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj, hδ' j hj,
        hb _ (p.injective.ne hj) ℓ N]
  rw [h2, MultilinearMap.map_smul_univ, map_smul, hval, hval, Finset.prod_pow, smul_eq_mul,
    ← Units.coe_prod, hprod] at h1
  have h3 : D.wordApply N.ρ ((u ++ w').map (Prod.map id (ε' j₀))) N.v₀ =
      D.wordApply N.ρ (u.map (Prod.map id (ε' j₀))) m := by
    rw [List.map_append, wordApply, List.foldr_append]
    rfl
  rw [hc, map_smul, h3, ← h1, smul_eq_mul, Units.val_mul, ← mul_assoc, ← mul_pow, mul_assoc (c : ℂ),
    Units.inv_mul, mul_one]

end HopfAlgebra.CellDatum
