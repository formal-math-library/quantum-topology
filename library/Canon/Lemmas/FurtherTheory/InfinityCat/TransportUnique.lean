import Canon.InfinityCat.ModuleTransport
import Canon.Lemmas.InfinityCat.CartesianHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CommutativeModules.MembersUnique
import Canon.Lemmas.InfinityCat.EquivalentOver

/-!
# Transport of modules is unique

Over an inner fibration two homotopies with coCartesian components that have one start and one image
have equivalent ends.  So any two transports of modules along an edge of algebras are equivalent, as
maps over the pointed finite sets.

## Main results

* `InfinityCat.FurtherTheory.exists_invertible_between_coCartesian_ends`
* `InfinityCat.FurtherTheory.areNaturallyEquivalentOver_of_isModuleTransport`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.FurtherTheory

variable {X S K : SSet.{u}} {p : X ⟶ S}

/-- The prism that collapses to a cylinder at its last two vertices has the cylinder as its two
sides at the first vertex. -/
theorem whiskerLeft_δ_σ_one (i : Fin 3) (hi : i ≠ 0) :
    K ◁ stdSimplex.δ i ≫ K ◁ stdSimplex.σ (1 : Fin 2) = 𝟙 (K ⊗ Δ[1]) := by
  rw [← MonoidalCategory.whiskerLeft_comp]
  refine (congrArg (K ◁ ·) ?_).trans (MonoidalCategory.whiskerLeft_id K Δ[1])
  apply yonedaEquiv.injective
  refine SSet.stdSimplex.ext _ _ fun l => ?_
  revert hi l
  revert i
  exact (by decide : ∀ i : Fin 3, i ≠ 0 → ∀ l : Fin 2, Fin.predAbove 1 (i.succAbove l) = l)

/-- Its third side is constant. -/
theorem whiskerLeft_δ_zero_σ_one :
    K ◁ stdSimplex.δ (0 : Fin 3) ≫ K ◁ stdSimplex.σ (1 : Fin 2) = fst K Δ[1] ≫ ι₁ := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  ext d x
  refine SSet.stdSimplex.ext _ _ fun l => ?_
  exact (by decide : ∀ r : Fin 2, Fin.predAbove 1 ((0 : Fin 3).succAbove r) = 1) _

/-- The third side of a prism goes from the end of the first side to that of the long one. -/
theorem cylinderEnds_whiskerLeft_δ_zero :
    ι₀ ≫ K ◁ stdSimplex.δ (0 : Fin 3) = ι₁ ≫ K ◁ stdSimplex.δ 2 ∧
      ι₁ ≫ K ◁ stdSimplex.δ (0 : Fin 3) = ι₁ ≫ K ◁ stdSimplex.δ 1 := by
  constructor <;> refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_ <;> ext d x <;>
    refine SSet.stdSimplex.ext _ _ fun l => ?_
  · exact (by decide : (0 : Fin 3).succAbove (0 : Fin 2) = (2 : Fin 3).succAbove 1)
  · exact (by decide : (0 : Fin 3).succAbove (1 : Fin 2) = (1 : Fin 3).succAbove 1)

/-- Two homotopies with coCartesian components over one homotopy of the base, with one start, have
ends that are joined by an invertible homotopy over the constant one. -/
theorem exists_invertible_between_coCartesian_ends [Quasicategory S] (hp : InnerFibration p)
    (b c : K ⊗ Δ[1] ⟶ X) (hbc : ι₀ ≫ b = ι₀ ≫ c) (hcp : c ≫ p = b ≫ p)
    (hb : ∀ k, IsCoCartesianEdge p (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b)))
    (hc : ∀ k, IsCoCartesianEdge p (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c))) :
    ∃ v : K ⊗ Δ[1] ⟶ X, ι₀ ≫ v = ι₁ ≫ b ∧ ι₁ ≫ v = ι₁ ≫ c ∧ v ≫ p = fst _ _ ≫ ι₁ ≫ b ≫ p ∧
      IsInvertibleTransformation v := by
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := exists_prism_of_coCartesian hp b c hbc hb
    (K ◁ stdSimplex.σ 1 ≫ b ≫ p)
    (by rw [reassoc_of% whiskerLeft_δ_σ_one (K := K) 2 (by decide)])
    (by rw [reassoc_of% whiskerLeft_δ_σ_one (K := K) 1 (by decide), hcp])
  have hv : (K ◁ stdSimplex.δ 0 ≫ σ) ≫ p = fst _ _ ≫ ι₁ ≫ b ≫ p := by
    rw [Category.assoc, hσ, reassoc_of% whiskerLeft_δ_zero_σ_one (K := K)]
  obtain ⟨h₀, h₁⟩ := cylinderEnds_whiskerLeft_δ_zero (K := K)
  refine ⟨K ◁ stdSimplex.δ 0 ≫ σ, by rw [reassoc_of% h₀, hσ₂], by rw [reassoc_of% h₁, hσ₁], hv,
    fun k => ?_⟩
  let t : X _⦋2⦌ := yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ)
  have face : ∀ i : Fin 3,
      X.δ i t = yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ i ≫ σ) := fun i => by
    rw [reassoc_of% (lift_const_comp_whiskerLeft_δ k i), stdSimplex.yonedaEquiv_δ_comp]
  have key := IsCoCartesianEdge.second_of_triangle hp t
    (by rw [face, hσ₂]; exact hb k) (by rw [face, hσ₁]; exact hc k)
  rw [face] at key
  obtain ⟨I⟩ := key.invStruct_of_degenerate (s := (ι₁ ≫ b ≫ p).app _ k) (by
    rw [← yonedaEquiv_comp, Category.assoc, ← component_fst_comp, ← hv, Category.assoc])
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {A B : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

/-- **Transport of modules is unique** up to equivalence over the pointed finite sets. -/
theorem areNaturallyEquivalentOver_of_isModuleTransport [InnerFibration q] {f : Edge A B}
    {T T' : (commutativeModulesOver q A : SSet.{u}) ⟶ commutativeModulesOver q B}
    (hT : IsModuleTransport q f T) (hT' : IsModuleTransport q f T') :
    AreNaturallyEquivalentOver (commutativeModulesOver.proj q B) T T' := by
  have hp := commutativeModules.innerFibration_proj q
  have := commutativeModulesOver.innerFibration_proj q B
  have : Quasicategory (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex _ _
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := quasicategory_tensorObj (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) NFin.{u}
  obtain ⟨h, hA, hF, h₀, h₁, hc⟩ := hT
  obtain ⟨h', hA', hF', h₀', h₁', hc'⟩ := hT'
  have hh : h' ≫ commutativeModules.proj q = h ≫ commutativeModules.proj q := by
    rw [commutativeModules.proj, comp_lift, comp_lift, hA, hA', hF, hF']
  obtain ⟨v, v₀, v₁, vp, hv⟩ := exists_invertible_between_coCartesian_ends hp h h'
    (h₀.trans h₀'.symm) hh hc hc'
  have hS : h ≫ commutativeModules.proj q ≫ fst _ _ = snd _ _ ≫ yonedaEquiv.symm f.edge := by
    rw [commutativeModules.proj, lift_fst, hA]
  have hvB : v ≫ commutativeModules.toAlgebras q = SSet.const B := by
    have := vp =≫ fst _ _
    rw [Category.assoc, commutativeModules.proj, lift_fst] at this
    rw [this, Category.assoc, Category.assoc, Category.assoc, ← commutativeModules.proj, hS,
      ι₁_snd_assoc, const_comp, comp_const, Edge.yonedaEquiv_symm_app_one]
  let w : (commutativeModulesOver q A : SSet.{u}) ⊗ Δ[1] ⟶ commutativeModulesOver q B :=
    Subcomplex.lift v (commutativeModulesOver.range_le q B v hvB)
  have hw : w ≫ (commutativeModulesOver q B).ι = v := Subcomplex.lift_ι _ _
  refine areNaturallyEquivalentOver_of_transformation w ?_ ?_ ?_ fun k => ?_
  · rw [← cancel_mono (commutativeModulesOver q B).ι, Category.assoc, hw, v₀, h₁]
  · rw [← cancel_mono (commutativeModulesOver q B).ι, Category.assoc, hw, v₁, h₁']
  · have := vp =≫ snd _ _
    simp only [Category.assoc, commutativeModules.proj, lift_snd] at this
    rw [commutativeModulesOver.proj, reassoc_of% hw, this, reassoc_of% h₁]
  · have : InnerFibration (commutativeModules.toAlgebras q) := by
      have := innerFibration_fst (S := (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})) (K := NFin.{u})
      exact (innerFibration_iff _).2 ((lift_fst (commutativeModules.toAlgebras q)
        (commutativeModules.toFinPointed q)) ▸ MorphismProperty.comp_mem _
          (commutativeModules.proj q) (fst _ _) hp.mem InnerFibration.mem)
    obtain ⟨e, he, hei⟩ := exists_invertible_fibre_edge (q := commutativeModules.toAlgebras q)
      (s := B) (hv k) ((ConcreteCategory.congr_hom (NatTrans.congr_app hvB _) _).trans
        (const_app_one B (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1])))))
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' e) (Subtype.ext (he.trans ?_)) hei
    change yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ v) =
      (commutativeModulesOver q B).ι.app _ (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ w))
    rw [← yonedaEquiv_comp, Category.assoc, hw]

end InfinityCat.FurtherTheory
