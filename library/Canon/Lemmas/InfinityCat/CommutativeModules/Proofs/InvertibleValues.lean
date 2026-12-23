import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.RestrictionAdjunction
import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalOver
import Canon.Lemmas.InfinityCat.Thickening

/-!
# Invertibility of maps of modules is detected on their values

An edge of modules over a constant algebra and a constant pointed set is invertible as soon as
its values at all semi-inert maps out of the set are: over one point it is Cartesian over the
algebras, and the Segal condition reduces the other sets to this one (Lurie, *Higher algebra*,
Corollary 3.4.3.4 and Proposition 3.3.3.18).

## Main results

* `InfinityCat.commutativeModules.isInvertibleEdge_of_forget`: the case of one point.
* `InfinityCat.commutativeModules.isInvertibleEdge_of_values`: the general case.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.commutativeModules

open commutativeModulesOver SemiInertFrom

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- The modules over all algebras form a quasicategory. -/
theorem quasicategory_commutativeModules (q : C ⟶ NFin.{u}) [InnerFibration q] :
    Quasicategory (commutativeModules q) := by
  have := innerFibration_proj q
  have : Quasicategory (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex _ _
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory ((operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) ⊗ NFin.{u}) :=
    have := innerFibration_fst (S := (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})) (K := NFin.{u})
    quasicategory_of_innerFibration (fst _ NFin.{u})
  exact quasicategory_of_innerFibration (proj q)

/-- The projection of the modules over one algebra is an inner fibration. -/
theorem innerFibration_overProj [InnerFibration q]
    (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌) :
    InnerFibration (commutativeModulesOver.proj q A) :=
  (innerFibration_iff _).2
    (MorphismProperty.of_isPullback (commutativeModulesOver.isPullback_proj q A)
      (innerFibration_proj q).mem)

/-- An edge in a fibre is invertible if it is invertible among all modules. -/
theorem isInvertibleEdge_fibreAt [InnerFibration q]
    {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌} {n : ℕ}
    (ψ : Δ[1] ⟶ fibreAt q A n)
    (h : (commutativeModules q).IsInvertibleEdge (SSet.yonedaEquiv (ψ ≫ fibreIncl q A n))) :
    SSet.IsInvertibleEdge (X := fibreAt q A n) (SSet.yonedaEquiv ψ) := by
  have := innerFibration_proj q
  have := innerFibration_overProj A
  have : Quasicategory (commutativeModules q) := quasicategory_commutativeModules q
  let b : (((operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) ⊗ NFin.{u}) : SSet.{u}) _⦋0⦌ :=
    (A, NFin.pt n)
  have hb : (proj q).app _ (SSet.yonedaEquiv (ψ ≫ fibreIncl q A n)) =
      ((operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) ⊗ NFin.{u}).σ 0 b := by
    rw [← SSet.yonedaEquiv_comp]
    have : (ψ ≫ fibreIncl q A n) ≫ proj q = SSet.const b := by
      rw [proj, comp_lift, comp_fibreIncl_toAlgebras, comp_fibreIncl_toFinPointed]
      rfl
    rw [this]
    exact const_app_one (A := (Δ[1] : SSet.{u})) b (SSet.yonedaEquiv (𝟙 _))
  obtain ⟨e, he, hei⟩ := exists_invertible_fibre_edge
    (f := Edge.mk' (SSet.yonedaEquiv (ψ ≫ fibreIncl q A n))) ((isInvertibleEdge_iff_edge _).2 h) hb
  obtain ⟨L, hL⟩ := exists_fibreLift (A := A) (fibre (proj q) b).ι
    (show _ = SSet.const (NFin.pt.{u} n) by
      have := congrArg (· ≫ snd _ _) (fibre_ι_comp (proj q) b)
      rw [proj, Category.assoc, lift_snd, const_comp] at this
      exact this)
    (show _ = SSet.const A by
      have := congrArg (· ≫ fst _ _) (fibre_ι_comp (proj q) b)
      rw [proj, Category.assoc, lift_fst, const_comp] at this
      exact this)
  have eq : L.app _ e = SSet.yonedaEquiv ψ := by
    refine injective_of_mono ((fibreIncl q A n).app (op ⦋1⦌)) ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hL (op ⦋1⦌)) e).trans
      ((show (fibre (proj q) b).ι.app _ e = _ from he).trans (SSet.yonedaEquiv_comp _ _))
  rw [← eq]
  have : Quasicategory (fibre (proj q) b : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibreAt q A n) := quasicategory_fibre _ _
  exact LocalizationExistence.isInvertibleEdge_app L ((isInvertibleEdge_iff_edge _).1 hei)

/-- The forgetful map takes the value at the identity map. -/
theorem forget_eq_valueMap (φ : Δ[1] ⟶ commutativeModules q) {T : NFin.{u} _⦋0⦌}
    (hφ : φ ≫ toFinPointed q = SSet.const T) :
    (forget q).app _ (SSet.yonedaEquiv φ) = SSet.yonedaEquiv (valueMap q φ
      (SSet.const (semiInertArrows.diagonal.app _ T)) (hφ.trans (by rw [const_comp]; rfl))) := by
  refine value_congr rfl ?_ rfl
  refine (congrArg (fun ξ : Δ[1] ⟶ NFin.{u} ↦
    semiInertArrows.diagonal.app _ (SSet.yonedaEquiv ξ)) hφ).trans ?_
  exact NatTrans.naturality_apply semiInertArrows.diagonal _ T

/-- **Over one point an edge with invertible underlying edge is invertible.** -/
theorem isInvertibleEdge_of_forget [IsSymmetricMonoidal q]
    {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌} (φ : Δ[1] ⟶ commutativeModules q)
    (hφa : φ ≫ toAlgebras q = SSet.const A) (hφp : φ ≫ toFinPointed q = SSet.const (NFin.pt 1))
    (h : C.IsInvertibleEdge ((forget q).app _ (SSet.yonedaEquiv φ))) :
    (commutativeModules q).IsInvertibleEdge (SSet.yonedaEquiv φ) := by
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory C := quasicategory_of_innerFibration q
  have := innerFibration_proj q
  have := _root_.FurtherTheory.innerFibration_fibre_toAlgebras (q := q)
  have : Quasicategory (commutativeModules q) := quasicategory_commutativeModules q
  have : Quasicategory (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex _ _
  have : Quasicategory (fibre (toFinPointed q) (NFin.pt 1) : SSet.{u}) :=
    quasicategory_of_innerFibration (pointToAlgebras q)
  let φ' : Δ[1] ⟶ (fibre (toFinPointed q) (NFin.pt.{u} 1) : SSet.{u}) :=
    Subcomplex.lift φ (range_le_fibre _ _ _ hφp)
  let e := Edge.mk' (SSet.yonedaEquiv φ')
  have he : e.edge.1 = SSet.yonedaEquiv φ := rfl
  have hc := isCartesianEdge_of_isInvertibleEdge_forget q e.edge
    ((isInvertibleEdge_iff_edge _).2 h)
  have hi := InfinityCat.IsCartesianEdge.isInvertibleEdge_of_degenerate inferInstance e hc (s := A) (by
    change (pointToAlgebras q).app _ (SSet.yonedaEquiv φ') = _
    rw [← SSet.yonedaEquiv_comp, pointToAlgebras, Subcomplex.lift_ι_assoc, hφa]
    exact const_app_one (A := (Δ[1] : SSet.{u})) A (SSet.yonedaEquiv (𝟙 _)))
  exact LocalizationExistence.isInvertibleEdge_app (fibre (toFinPointed q) (NFin.pt.{u} 1)).ι
    ((isInvertibleEdge_iff_edge _).1 hi)

/-- **An edge over a constant algebra and set is invertible if all its values are.** -/
theorem isInvertibleEdge_of_values [IsSymmetricMonoidal q]
    {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌} {n : ℕ}
    (φ : Δ[1] ⟶ commutativeModules q) (hφa : φ ≫ toAlgebras q = SSet.const A)
    (hφp : φ ≫ toFinPointed q = SSet.const (NFin.pt n))
    (h : ∀ (s : semiInertArrows.{u} _⦋0⦌)
      (hs : φ ≫ toFinPointed q = SSet.const s ≫ semiInertArrows.source),
      C.IsInvertibleEdge (SSet.yonedaEquiv (valueMap q φ (SSet.const s) hs))) :
    (commutativeModules q).IsInvertibleEdge (SSet.yonedaEquiv φ) := by
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  have := innerFibration_proj q
  have : Quasicategory (commutativeModules q) := quasicategory_commutativeModules q
  have := innerFibration_overProj A
  have : ∀ m, Quasicategory (fibreAt q A m) := fun m ↦ quasicategory_fibre _ _
  obtain ⟨ψ, hψ⟩ := exists_fibreLift (A := A) φ hφp hφa
  choose F _ hF using fun i ↦
    exists_isAssociatedFunctor_of_isInert (q := q) (A := A) (isInert_rho_point.{u} (n := n) i)
  have heq : IsEquivalence (Pi.lift F) :=
    isEquivalence_of_trivialFibration _ (hasLiftingProperty_pi_lift hF)
  have hψi : SSet.IsInvertibleEdge (X := fibreAt q A n) (SSet.yonedaEquiv ψ) := by
    refine (isInvertibleEdge_iff_edge (Edge.mk' (SSet.yonedaEquiv ψ))).1
      (heq.isInvertibleEdge_of_map _ (isInvertibleEdge_pi _ fun i ↦ ?_))
    refine (isInvertibleEdge_iff_edge _).2 ?_
    have e : (Pi.π (fun _ : Fin n ↦ fibreAt q A 1) i).app _
        ((Pi.lift F).app _ (SSet.yonedaEquiv ψ)) =
        SSet.yonedaEquiv (ψ ≫ F i) := by
      rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, Pi.lift_π]
    refine Eq.mpr (congrArg (SSet.IsInvertibleEdge (X := fibreAt q A 1)) e)
      (isInvertibleEdge_fibreAt _ (isInvertibleEdge_of_forget (A := A) _
        (comp_fibreIncl_toAlgebras _) (comp_fibreIncl_toFinPointed _) ?_))
    rw [forget_eq_valueMap _ (comp_fibreIncl_toFinPointed _)]
    -- the value at the identity of the point is the value at its composite with the projection
    let z₁ : (nerve (SemiInertFrom.{u} 1)) _⦋0⦌ :=
      nerveEquiv.symm (SemiInertFrom.mk (𝟙 (FinPtd.of.{u} 1)) (FinPtd.isSemiInert_id _))
    let s : semiInertArrows.{u} _⦋0⦌ :=
      (SemiInertFrom.arrows n).app _ ((nerveMap (SemiInertFrom.precompRho i)).app _ z₁)
    have hs : φ ≫ toFinPointed q = SSet.const s ≫ semiInertArrows.source := by
      rw [hφp, const_comp]
      exact congrArg SSet.const (nerveEquiv.injective rfl)
    refine Eq.mpr (congrArg C.IsInvertibleEdge ?_) (h s hs)
    have hfam := ConcreteCategory.congr_hom (NatTrans.congr_app
      (familyOf_comp_functor hF ψ i (by
        rw [← Category.assoc]; exact comp_fibreIncl_toFinPointed _)) (op ⦋1⦌))
      (((nerve (SemiInertFrom.{u} 1)).σ 0 z₁,
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) : (Δ[1] : SSet.{u}) _⦋1⦌)) :
        (nerve (SemiInertFrom.{u} 1) ⊗ Δ[1] : SSet.{u}).obj (op ⦋1⦌))
    refine Eq.trans ?_ (hfam.trans ?_)
    · exact value_congr rfl rfl _
    · refine value_congr ?_ ?_ _
      · exact congrArg (fun ξ : Δ[1] ⟶ commutativeModules q ↦ SSet.yonedaEquiv ξ) hψ
      · exact (congrArg ((SemiInertFrom.arrows n).app _)
          (σ_naturality_apply (nerveMap (SemiInertFrom.precompRho i)) 0 z₁)).trans
          (σ_naturality_apply (SemiInertFrom.arrows n) 0 _)
  rw [← hψ, SSet.yonedaEquiv_comp]
  exact LocalizationExistence.isInvertibleEdge_app _ hψi

end InfinityCat.commutativeModules
