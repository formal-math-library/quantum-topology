import Canon.InfinityCat.UnitVertex
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# Tensoring with a unit

In a symmetric monoidal infinity-category a functor to pairs with a constant unit as second
component is, after transport along the fold map, naturally equivalent to its first component.

## Main results

* `InfinityCat.IsSymmetricMonoidal.areNaturallyEquivalent_of_rho`: families are determined by
  their members.
* `InfinityCat.IsSymmetricMonoidal.areNaturallyEquivalent_fold_unit`,
  `InfinityCat.IsSymmetricMonoidal.areNaturallyEquivalent_fold_unit_left`: the unit is neutral.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C : SSet.{u}} {p : C ⟶ NFin.{u}}

/-- Two families are naturally equivalent when their members are. -/
theorem IsSymmetricMonoidal.areNaturallyEquivalent_of_rho (hp : IsSymmetricMonoidal p) {n : ℕ}
    {G : Fin n → ((fibre p (NFin.pt n) : SSet.{u}) ⟶ fibre p (NFin.pt 1))}
    (hG : ∀ i, IsAssociatedFunctor p (NFin.rho n i) (G i)) {A : SSet.{u}}
    {W W' : A ⟶ fibre p (NFin.pt n)} (h : ∀ i, AreNaturallyEquivalent (W ≫ G i) (W' ≫ G i)) :
    AreNaturallyEquivalent W W' := by
  have hq := hp.isCoCartesianFibration
  have := hq.1
  have : Quasicategory (fibre p (NFin.pt.{u} 1) : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨G', hG', hX, hP, r, h₁, -⟩ := hp.segal n
  have hc : ∀ i, AreNaturallyEquivalent (G i) (G' i) := fun i =>
    (hG i).areNaturallyEquivalent hq rfl (hG' i)
  have e : AreNaturallyEquivalent (W ≫ Pi.lift G') (W' ≫ Pi.lift G') := by
    have key : ∀ V : A ⟶ fibre p (NFin.pt n), V ≫ Pi.lift G' = Pi.lift fun i => V ≫ G' i :=
      fun V => Pi.hom_ext _ _ fun i => by simp
    rw [key, key]
    exact AreNaturallyEquivalent.pi_lift fun i =>
      ((hc i).comp_left W).symm.trans ((h i).trans ((hc i).comp_left W'))
  have hr : ∀ V : A ⟶ fibre p (NFin.pt n),
      AreNaturallyEquivalent V ((V ≫ Pi.lift G') ≫ r) := fun V => by
    simpa using h₁.comp_left V
  exact (hr W).trans ((e.comp_right r).trans (hr W').symm)

/-- A unit vertex is the value of transport from no points, as a constant functor. -/
theorem IsUnitVertex.exists_transport (hp : IsSymmetricMonoidal p)
    {x : (underlying p : SSet.{u}) _⦋0⦌} (hx : IsUnitVertex p x.1) :
    ∃ (U : (fibre p (NFin.pt 0) : SSet.{u}) ⟶ fibre p (NFin.pt 1))
      (z : (fibre p (NFin.pt 0) : SSet.{u}) _⦋0⦌),
      IsAssociatedFunctor p (NFin.fold 0) U ∧ ∀ A : SSet.{u},
        AreNaturallyEquivalent (SSet.const (X := A) (U.app _ z)) (SSet.const x) := by
  have hq := hp.isCoCartesianFibration
  obtain ⟨e, he, hc, h0⟩ := hx
  obtain ⟨U, hU⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq (NFin.fold.{u} 0)
  let z : (fibre p (NFin.pt.{u} 0) : SSet.{u}) _⦋0⦌ := ⟨C.δ 1 e, (vertex_mem_fibre_iff _ _ _).2
    ((δ_naturality_apply p 1 e).trans ((congrArg (NFin.{u}.δ 1) he).trans
      (NFin.fold.{u} 0).src_eq))⟩
  refine ⟨U, z, hU, fun A => ?_⟩
  obtain ⟨h, ⟨hhp, hhc⟩, h₀, h₁⟩ := hU
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let F : Δ[0] ⟶ (fibre p (NFin.pt.{u} 1) : SSet.{u}) := SSet.const (U.app _ z)
  let F' : Δ[0] ⟶ (fibre p (NFin.pt.{u} 1) : SSet.{u}) := SSet.const x
  have key : AreNaturallyEquivalent F F' := by
    refine Straightening.areNaturallyEquivalent_of_transformations hq (NFin.fold.{u} 0).tgt_eq
      (G := (SSet.const z : Δ[0] ⟶ _) ▷ Δ[1] ≫ h) (G' := snd _ _ ≫ SSet.yonedaEquiv.symm e)
      ⟨?_, fun k => ?_⟩ ⟨?_, fun k => ?_⟩ ?_ ?_ ?_
    · rw [Category.assoc, hhp, whiskerRight_snd_assoc]
    · rw [lift_whiskerRight_assoc, const_comp]
      exact hhc _
    · rw [Category.assoc, yonedaEquiv_symm_comp, he]
    · rw [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
      exact hc
    · rw [ι₀_comp_assoc, h₀, const_comp, ← Category.assoc, ι₀_snd, const_comp,
        yonedaEquiv_symm_app_zero]
      rfl
    · rw [ι₁_comp_assoc, h₁, ← Category.assoc, const_comp]
    · rw [← Category.assoc, ι₁_snd, const_comp, yonedaEquiv_symm_app_one, h0, const_comp]
      rfl
  simpa [F, F', const_comp, comp_const] using key.comp_left (SSet.const (X := A) pt)

/-- **The unit is neutral**: pairs whose second member is a constant unit go to their first member
under transport along the fold map. -/
theorem IsSymmetricMonoidal.areNaturallyEquivalent_fold_unit (hp : IsSymmetricMonoidal p)
    {A : SSet.{u}} {W : A ⟶ fibre p (NFin.pt 2)}
    {F G₀ G₁ : (fibre p (NFin.pt 2) : SSet.{u}) ⟶ fibre p (NFin.pt 1)}
    (hF : IsAssociatedFunctor p (NFin.fold 2) F) (hG₀ : IsAssociatedFunctor p (NFin.rho 2 0) G₀)
    (hG₁ : IsAssociatedFunctor p (NFin.rho 2 1) G₁) {x : (underlying p : SSet.{u}) _⦋0⦌}
    (hx : IsUnitVertex p x.1) {Q : A ⟶ fibre p (NFin.pt 1)}
    (h₀ : AreNaturallyEquivalent (W ≫ G₀) Q)
    (h₁ : AreNaturallyEquivalent (W ≫ G₁) (SSet.const x)) :
    AreNaturallyEquivalent (W ≫ F) Q := by
  have hq := hp.isCoCartesianFibration
  have := hq.1
  have : Quasicategory (fibre p (NFin.pt.{u} 1) : SSet.{u}) := quasicategory_fibre _ _
  let p' : C ⟶ nerve FinPtd.{u} := p
  have : Quasicategory (fibre p' (nerveEquiv.symm (FinPtd.of.{u} 1)) : SSet.{u}) :=
    quasicategory_fibre p _
  obtain ⟨U, z, hU, hUx⟩ := hx.exists_transport hp
  let j : FinPtd.of.{u} 1 ⟶ FinPtd.of 2 := fun _ => some 0
  let n : FinPtd.of.{u} 1 ⟶ FinPtd.of 0 := fun _ => none
  obtain ⟨J, hJ⟩ : ∃ J : (fibre p (NFin.pt 1) : SSet.{u}) ⟶ fibre p (NFin.pt 2),
      IsAssociatedFunctor p (nerve.edgeMk (C := FinPtd.{u}) j) J :=
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hq _
  obtain ⟨Z, hZ⟩ : ∃ Z : (fibre p (NFin.pt 1) : SSet.{u}) ⟶ fibre p (NFin.pt 0),
      IsAssociatedFunctor p (nerve.edgeMk (C := FinPtd.{u}) n) Z :=
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hq _
  obtain ⟨I, hI⟩ : ∃ I : (fibre p (NFin.pt 1) : SSet.{u}) ⟶ fibre p (NFin.pt 1),
      IsAssociatedFunctor p (nerve.edgeMk (C := FinPtd.{u}) (𝟙 (FinPtd.of.{u} 1))) I :=
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hq _
  obtain ⟨M, hM⟩ : ∃ M : (fibre p (NFin.pt 1) : SSet.{u}) ⟶ fibre p (NFin.pt 1),
      IsAssociatedFunctor p (nerve.edgeMk (C := FinPtd.{u}) (j ≫ FinPtd.rho 2 1)) M :=
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hq _
  have hId : AreNaturallyEquivalent I (𝟙 _) := hI.areNaturallyEquivalent hq
    (congrArg Edge.edge (nerve.edgeMk_id (FinPtd.of.{u} 1))) (isAssociatedFunctor_id hq _)
  have hJF : AreNaturallyEquivalent (J ≫ F) (𝟙 _) :=
    (hJ.areNaturallyEquivalent_comp hq (by funext i; fin_cases i; rfl) hF hI).trans hId
  have hJ₀ : AreNaturallyEquivalent (J ≫ G₀) (𝟙 _) :=
    (hJ.areNaturallyEquivalent_comp hq (by funext i; fin_cases i; rfl) hG₀ hI).trans hId
  have hJ₁ : AreNaturallyEquivalent ((Q ≫ J) ≫ G₁) (SSet.const x) := by
    have hsq : AreNaturallyEquivalent (J ≫ G₁) (Z ≫ U) :=
      (hJ.areNaturallyEquivalent_comp hq rfl hG₁ hM).trans
        (hZ.areNaturallyEquivalent_comp hq (by funext i; fin_cases i; rfl) hU hM).symm
    have hpt : ∀ V V' : A ⟶ (fibre p (NFin.pt.{u} 0) : SSet.{u}),
        AreNaturallyEquivalent V V' := fun V V' => by
      have : Quasicategory (fibre p (NFin.pt.{u} 0) : SSet.{u}) := quasicategory_fibre _ _
      exact hp.areNaturallyEquivalent_of_rho (G := fun i : Fin 0 => i.elim0) (fun i => i.elim0)
        fun i => i.elim0
    have hz := (hpt (Q ≫ Z) (SSet.const z)).comp_right U
    rw [const_comp, Category.assoc] at hz
    rw [Category.assoc]
    exact (hsq.comp_left Q).trans (hz.trans (hUx A))
  have hW : AreNaturallyEquivalent W (Q ≫ J) := by
    refine hp.areNaturallyEquivalent_of_rho (G := ![G₀, G₁]) (fun i => ?_) fun i => ?_
    · fin_cases i
      exacts [hG₀, hG₁]
    · fin_cases i
      · simpa using h₀.trans (by simpa using (hJ₀.comp_left Q).symm)
      · exact h₁.trans hJ₁.symm
  refine (hW.comp_right F).trans ?_
  simpa using hJF.comp_left Q

/-- **The unit is neutral on the left**: pairs whose first member is a constant unit go to their
second member under transport along the fold map. -/
theorem IsSymmetricMonoidal.areNaturallyEquivalent_fold_unit_left (hp : IsSymmetricMonoidal p)
    {A : SSet.{u}} {W : A ⟶ fibre p (NFin.pt 2)}
    {F G₀ G₁ : (fibre p (NFin.pt 2) : SSet.{u}) ⟶ fibre p (NFin.pt 1)}
    (hF : IsAssociatedFunctor p (NFin.fold 2) F) (hG₀ : IsAssociatedFunctor p (NFin.rho 2 0) G₀)
    (hG₁ : IsAssociatedFunctor p (NFin.rho 2 1) G₁) {x : (underlying p : SSet.{u}) _⦋0⦌}
    (hx : IsUnitVertex p x.1) {Q : A ⟶ fibre p (NFin.pt 1)}
    (h₀ : AreNaturallyEquivalent (W ≫ G₀) (SSet.const x))
    (h₁ : AreNaturallyEquivalent (W ≫ G₁) Q) :
    AreNaturallyEquivalent (W ≫ F) Q := by
  have hq := hp.isCoCartesianFibration
  have := hq.1
  have : Quasicategory (fibre p (NFin.pt.{u} 1) : SSet.{u}) := quasicategory_fibre _ _
  let sw : FinPtd.of.{u} 2 ⟶ FinPtd.of 2 := fun i => some (![1, 0] i)
  obtain ⟨S, hS⟩ : ∃ S : (fibre p (NFin.pt 2) : SSet.{u}) ⟶ fibre p (NFin.pt 2),
      IsAssociatedFunctor p (nerve.edgeMk (C := FinPtd.{u}) sw) S :=
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hq _
  have e₀ : AreNaturallyEquivalent (S ≫ G₀) G₁ :=
    hS.areNaturallyEquivalent_comp hq (by funext i; fin_cases i <;> rfl) hG₀ hG₁
  have e₁ : AreNaturallyEquivalent (S ≫ G₁) G₀ :=
    hS.areNaturallyEquivalent_comp hq (by funext i; fin_cases i <;> rfl) hG₁ hG₀
  have e₂ : AreNaturallyEquivalent (S ≫ F) F :=
    hS.areNaturallyEquivalent_comp hq (by funext i; fin_cases i <;> rfl) hF hF
  refine (e₂.comp_left W).symm.trans ?_
  simpa using hp.areNaturallyEquivalent_fold_unit (W := W ≫ S) hF hG₀ hG₁ hx
    (by simpa using (e₀.comp_left W).trans h₁) (by simpa using (e₁.comp_left W).trans h₀)

end InfinityCat
