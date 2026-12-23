import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.FurtherProofs.Hurewicz.DegreeFour

/-!
# The fourth homology group of a product

Let the boundaries of simplices of dimension at most four extend in all Kan complexes of a family.
Then the fourth homology group of their product is the product of their fourth homology groups.

## Main results

* `CoherentPoint.exists_simplex_of_simplexClass_eq`: four-simplices with the same faces and the same
  class are faces of one five-simplex, the other faces of which are those of a degenerate one.
* `CoherentPoint.bijective_homologyMap_pi`: the homology of the product.
-/

open CategoryTheory Simplicial Opposite Limits

namespace CoherentPoint

/-- Two simplices of dimension four with the same faces and the same class are joined by a simplex
of dimension five, the other faces of which are those of a degenerate simplex. -/
theorem exists_simplex_of_simplexClass_eq (K : SSet.{0}) [SSet.KanComplex K]
    (hK : ∀ n ≤ 4, ∀ f : (∂Δ[n] : SSet.{0}) ⟶ K, ∃ g : Δ[n] ⟶ K, ∂Δ[n].ι ≫ g = f)
    {y y' : K _⦋4⦌} (h : ∀ i, K.δ i y' = K.δ i y) (hc : simplexClass y' = simplexClass y) :
    ∃ z : K _⦋5⦌, K.δ 0 z = y' ∧ ∀ i : Fin 5, K.δ i.succ z = K.δ i.succ (K.σ 0 y) := by
  let g : Fin 6 → K _⦋4⦌ := Fin.cons y' fun i ↦ K.δ i.succ (K.σ 0 y)
  have h₀ : K.δ 0 (K.σ 0 y) = y := SSet.δ_comp_σ_self_apply (i := 0) y
  have hg (a : Fin 5) (j : Fin 6) : K.δ a (g j) = K.δ a (K.δ j (K.σ 0 y)) := by
    refine Fin.cases ?_ (fun j ↦ rfl) j
    exact (h a).trans (congrArg _ h₀.symm)
  obtain ⟨f, hf⟩ := SSet.boundary.exists_desc (fun i ↦ SSet.yonedaEquiv.symm (g i)) fun j k hjk ↦ by
    apply SSet.yonedaEquiv.injective
    rw [InfinityCat.yonedaEquiv_δ_comp, InfinityCat.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, hg, hg]
    exact (SSet.δ_comp_δ'_apply (i := j.castPred (Fin.ne_last_of_lt hjk)) (by simpa using hjk)
      (K.σ 0 y)).symm
  have hf' (i : Fin 6) : SSet.yonedaEquiv (SSet.boundary.ι i ≫ f) = g i := by
    rw [hf, Equiv.apply_symm_apply]
  obtain ⟨z, rfl⟩ := exists_boundary_extension hK f (by
    have hs := sum_simplexClass (K.σ 0 y)
    simp_rw [hf']
    rw [Fin.sum_univ_succ] at hs ⊢
    rw [h₀] at hs
    simpa [g, hc] using hs)
  have hz (i : Fin 6) : K.δ i (SSet.yonedaEquiv z) = g i :=
    ((InfinityCat.boundary_ι_comp_eq_iff _ z).1 rfl i).trans (hf' i)
  exact ⟨SSet.yonedaEquiv z, hz 0, fun i ↦ hz i.succ⟩

section Products

variable {ι : Type} (L : ι → SSet.{0})

/-- A family of simplices is a simplex of the product. -/
theorem exists_simplex_pi {n : ℕ} (y : ∀ i, (L i) _⦋n⦌) :
    ∃ z : (∏ᶜ L) _⦋n⦌, ∀ i, (Pi.π L i).app _ z = y i :=
  ⟨SSet.yonedaEquiv (Pi.lift fun i ↦ SSet.yonedaEquiv.symm (y i)), fun i ↦ by
    rw [← SSet.yonedaEquiv_comp, Pi.lift_π, Equiv.apply_symm_apply]⟩

/-- A simplex of a product is determined by its projections. -/
theorem simplex_pi_ext {n : ℕ} {y z : (∏ᶜ L) _⦋n⦌}
    (h : ∀ i, (Pi.π L i).app _ y = (Pi.π L i).app _ z) : y = z := by
  refine SSet.yonedaEquiv.symm.injective (Pi.hom_ext _ _ fun i ↦ SSet.yonedaEquiv.injective ?_)
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    h]

variable [∀ i, SSet.KanComplex (L i)]
  (hL : ∀ i, ∀ n ≤ 4, ∀ f : (∂Δ[n] : SSet.{0}) ⟶ L i, ∃ g : Δ[n] ⟶ L i, ∂Δ[n].ι ≫ g = f)

include hL in
/-- Two simplices of dimension four of the product with the same faces have the same class if their
projections have. -/
theorem simplexClass_pi_ext {y y' : (∏ᶜ L) _⦋4⦌} (hδ : ∀ j, (∏ᶜ L).δ j y' = (∏ᶜ L).δ j y)
    (h : ∀ i, simplexClass ((Pi.π L i).app _ y') = simplexClass ((Pi.π L i).app _ y)) :
    simplexClass y' = simplexClass y := by
  choose z hz₀ hz using fun i ↦ exists_simplex_of_simplexClass_eq (L i) (hL i)
    (fun j ↦ by rw [← SSet.δ_naturality_apply, hδ, SSet.δ_naturality_apply]) (h i)
  obtain ⟨w, hw⟩ := exists_simplex_pi L z
  have hw₀ : (∏ᶜ L).δ 0 w = y' := simplex_pi_ext L fun i ↦ by
    rw [SSet.δ_naturality_apply, hw, hz₀]
  have hwj (j : Fin 5) : (∏ᶜ L).δ j.succ w = (∏ᶜ L).δ j.succ ((∏ᶜ L).σ 0 y) :=
    simplex_pi_ext L fun i ↦ by
      rw [SSet.δ_naturality_apply, hw, hz, SSet.δ_naturality_apply, SSet.σ_naturality_apply]
  have hs := sum_simplexClass w
  have hs' := sum_simplexClass ((∏ᶜ L).σ 0 y)
  have h₀ : (∏ᶜ L).δ 0 ((∏ᶜ L).σ 0 y) = y := SSet.δ_comp_σ_self_apply (i := 0) y
  rw [Fin.sum_univ_succ] at hs hs'
  simp_rw [hw₀, hwj] at hs
  rw [h₀] at hs'
  simpa using hs.trans hs'.symm

include hL in
/-- The fourth homology group of a product of Kan complexes in which boundaries of dimension at
most four extend is the product of the fourth homology groups. -/
theorem bijective_homologyMap_pi :
    Function.Bijective fun
      (h : ((∏ᶜ L).homology (AddCommGrpCat.of ℤ) 4 : AddCommGrpCat.{0})) (i : ι) ↦
        SSet.homologyMap (Pi.π L i) (AddCommGrpCat.of ℤ) 4 h := by
  have := HigherCat.kanComplex_pi L
  have hP (n : ℕ) (hn : n ≤ 4) (f : (∂Δ[n] : SSet.{0}) ⟶ ∏ᶜ L) :
      ∃ g : Δ[n] ⟶ ∏ᶜ L, ∂Δ[n].ι ≫ g = f := by
    choose g hg using fun i ↦ hL i n hn (f ≫ Pi.π L i)
    exact ⟨Pi.lift g, Pi.hom_ext _ _ fun i ↦ by rw [Category.assoc, Pi.lift_π, hg]⟩
  obtain ⟨v, -⟩ := hP 0 (by decide)
    (SSet.Subcomplex.homOfLE SSet.boundary_zero.le ≫ SSet.Subcomplex.isInitialBot.to _)
  let y₀ : (∏ᶜ L) _⦋4⦌ :=
    (∏ᶜ L).map (SimplexCategory.const ⦋4⦌ ⦋0⦌ 0).op (SSet.yonedaEquiv v)
  have hnat (i : ι) (h : ((∏ᶜ L).homology (AddCommGrpCat.of ℤ) 4 : AddCommGrpCat.{0})) :
      ((L i).chainComplex (AddCommGrpCat.of ℤ)).homologyι 4
        (SSet.homologyMap (Pi.π L i) (AddCommGrpCat.of ℤ) 4 h) =
      HomologicalComplex.opcyclesMap (SSet.chainComplexMap (Pi.π L i) (AddCommGrpCat.of ℤ)) 4
        (((∏ᶜ L).chainComplex (AddCommGrpCat.of ℤ)).homologyι 4 h) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyι_naturality _ _) h
  refine ⟨fun h h' e ↦ homologyι_injective ?_, fun h ↦ ?_⟩
  · obtain ⟨y, hy, hadd⟩ := exists_simplex_add hP y₀ h
    obtain ⟨y', hy', hadd'⟩ := exists_simplex_add hP y₀ h'
    have hc := simplexClass_pi_ext L hL (fun j ↦ (hy j).trans (hy' j).symm) fun i ↦ by
      rw [← opcyclesMap_simplexClass, ← opcyclesMap_simplexClass, hadd, hadd', map_add, map_add,
        ← hnat, ← hnat]
      exact congrArg _ (congrArg _ (congrFun e i))
    rwa [hadd, hadd', add_right_inj] at hc
  · choose y hy hadd using fun i ↦
      exists_simplex_add (hL i) ((Pi.π L i).app _ y₀) (h i)
    obtain ⟨z, hz⟩ := exists_simplex_pi L y
    have hδ (j : Fin 5) : (∏ᶜ L).δ j z = (∏ᶜ L).δ j y₀ := simplex_pi_ext L fun i ↦ by
      rw [SSet.δ_naturality_apply, hz, hy, SSet.δ_naturality_apply]
    obtain ⟨c, hc⟩ := exists_homology (simplexClass z - simplexClass y₀) (by
      simp_rw [map_sub, fromOpcycles_simplexClass, hδ, sub_self])
    refine ⟨c, funext fun i ↦ homologyι_injective ?_⟩
    rw [hnat, hc, map_sub, opcyclesMap_simplexClass, opcyclesMap_simplexClass, hz, hadd,
      add_sub_cancel_left]

end Products

end CoherentPoint
