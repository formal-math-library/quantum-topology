import Canon.Lemmas.FoundationalLemmas.MonoidalTensorUnique
import Canon.Lemmas.FurtherTheorems.SmallTensor.Proofs.FilteredColimits

/-!
# Filtered colimits and the functors of a monoidal infinity-category

Let `p : A ⟶ N(Δᵒᵖ)` be a monoidal infinity-category with small filtered colimits, which its tensor
product preserves.  Then all its fibres have them, and the functors between the fibres preserve
them: the functor to the underlying infinity-category that is associated to a map `[1] → [n]` is
the tensor product of the objects between its two values.

See more: Lurie, *Higher algebra*, Corollary 4.8.1.14.

## Main results

* `FurtherTheorems.SmallTensor.hasFilteredColimits_fibre`: the fibres.
* `FurtherTheorems.SmallTensor.preservesFilteredColimits_edgeOf`: the functors.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Cardinal Limits
open SSet hiding Homotopy PreservesFilteredColimits

namespace FurtherTheorems.SmallTensor

open InfinityCat FoundationalLemmas.MonoidalTensor

attribute [local instance] InfinityCat.quasicategory_tensorObj

variable {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1}

/-- The fibre of a monoidal infinity-category over `[0]` is not empty. -/
theorem nonempty_fibre_zero (hp : IsDeltaMonoidal 1 p) :
    Nonempty ((fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌) := by
  obtain ⟨F, -, -, -, G, -⟩ := hp.segal fun _ => ⦋0⦌
  have : IsEmpty (DeltaN.Cell fun _ : Fin 1 => ⦋0⦌) := ⟨fun c => (c 0).elim0⟩
  exact ⟨SSet.yonedaEquiv (Pi.lift (fun c => isEmptyElim c) ≫ G)⟩

/-- The fibre over `[n]` has small filtered colimits, and functors associated to the cells of `[n]`
preserve them. -/
theorem hasFilteredColimits_fibre (hp : IsDeltaMonoidal 1 p)
    (hA : HasFilteredColimits.{w} (deltaUnderlying 1 p : SSet.{u})) (n : ℕ) :
    HasFilteredColimits.{w} (fibre p (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ∧
      ∀ (c : DeltaN.Cell fun _ : Fin 1 => ⦋n⦌)
        (F : (fibre p (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶ deltaUnderlying 1 p),
        IsAssociatedFunctor p (NDelta.cellEdge (fun _ => ⦋n⦌) c) F →
          PreservesFilteredColimits.{w} F := by
  have hc := hp.isCoCartesianFibration
  have := hc.1
  have : Quasicategory (deltaUnderlying 1 p : SSet.{u}) := InfinityCat.quasicategory_fibre p _
  have : Quasicategory (fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) :=
    InfinityCat.quasicategory_fibre p _
  obtain ⟨F, hF, hE⟩ := hp.segal fun _ => ⦋n⦌
  have := hE.2.1
  refine ⟨hasFilteredColimits_of_isEquivalence hE (hasFilteredColimits_pi fun _ => hA),
    fun c G hG => ?_⟩
  have h := hE.preservesFilteredColimits.comp_preserves
    (preservesFilteredColimits_pi.{w} (fun _ => hA) c)
  rw [Pi.lift_π] at h
  exact h.of_areNaturallyEquivalent (IsAssociatedFunctor.areNaturallyEquivalent hc rfl (hF c) hG)

/-- **The functors to the underlying infinity-category.**  A functor associated to a map
`[1] → [n]` preserves small filtered colimits if the tensor product does. -/
theorem preservesFilteredColimits_interval
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶
      (deltaUnderlying 1 p : SSet.{u})} (hT : IsMonoidalProduct p T)
    (hA : HasFilteredColimits.{w} (deltaUnderlying 1 p : SSet.{u}))
    (hTc : PreservesFilteredColimits.{w} T) {n : ℕ} (ψ : (⦋1⦌ : SimplexCategory) ⟶ ⦋n⦌)
    {F : (fibre p (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶ deltaUnderlying 1 p}
    (hF : IsAssociatedFunctor p (NDelta.edgeOf ψ) F) : PreservesFilteredColimits.{w} F := by
  obtain ⟨hp, F₀, F₁, D, G, h₀, h₁, hD, hη, -, hT⟩ := hT
  have hc := hp.isCoCartesianFibration
  have := hc.1
  have : Quasicategory (deltaUnderlying 1 p : SSet.{u}) := InfinityCat.quasicategory_fibre p _
  have (k : ℕ) : Quasicategory (fibre p (NDelta.pt fun _ : Fin 1 => ⦋k⦌) : SSet.{u}) :=
    InfinityCat.quasicategory_fibre p _
  have hDT : AreNaturallyEquivalent D (lift F₀ F₁ ≫ T) := by
    have h := (hη.comp_right D).trans ((congrArg (fun φ => AreNaturallyEquivalent φ _)
      (Category.assoc _ _ _)).mpr (hT.comp_left (lift F₀ F₁)))
    rwa [Category.id_comp] at h
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (ψ.toOrderHom.monotone (Fin.zero_le 1))
  induction k generalizing ψ F with
  | zero =>
    obtain ⟨V, hV⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
      (NDelta.edgeOf.{u} (SimplexCategory.const ⦋0⦌ ⦋n⦌ (ψ.toOrderHom 0)))
    obtain ⟨U, hU⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
      (NDelta.edgeOf.{u} (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
    obtain ⟨y⟩ := nonempty_fibre_zero hp
    have h := areNaturallyEquivalent_edgeOf_comp hc hV hU (χ := ψ) (by
      ext x : 3
      fin_cases x
      · rfl
      · exact (Fin.ext hk).symm) hF
    have h' := ((areNaturallyEquivalent_to_pt_zero hp (SSet.const y) V).comp_right U).trans h
    rw [const_comp] at h'
    exact (preservesFilteredColimits_const _).of_areNaturallyEquivalent h'
  | succ k ih =>
    have hn : (ψ.toOrderHom 1 : ℕ) < n + 1 := (ψ.toOrderHom 1).2
    let i : Fin n := ⟨ψ.toOrderHom 0 + k, by omega⟩
    let χ : (⦋2⦌ : SimplexCategory) ⟶ ⦋n⦌ := SimplexCategory.mkOfLeComp (ψ.toOrderHom 0) i.castSucc
      i.succ (Fin.le_def.2 (Nat.le_add_right _ _)) i.castSucc_le_succ
    obtain ⟨X, hX⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc (NDelta.edgeOf.{u} χ)
    obtain ⟨F', hF'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
      (NDelta.edgeOf.{u} (SimplexCategory.mkOfSucc (0 : Fin 2) ≫ χ))
    obtain ⟨C, hC⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
      (NDelta.edgeOf.{u} (SimplexCategory.mkOfSucc i))
    have e₀ : AreNaturallyEquivalent (X ≫ F₀) F' := areNaturallyEquivalent_edgeOf_comp hc
      (ψ := SimplexCategory.mkOfSucc (0 : Fin 2)) hX h₀ rfl hF'
    have e₁ : AreNaturallyEquivalent (X ≫ F₁) C := areNaturallyEquivalent_edgeOf_comp hc
      (ψ := SimplexCategory.mkOfSucc (1 : Fin 2)) hX h₁ (by ext x : 3; fin_cases x <;> rfl) hC
    have e : AreNaturallyEquivalent (X ≫ D) F := areNaturallyEquivalent_edgeOf_comp hc hX hD
      (by
        ext x : 3
        fin_cases x
        · rfl
        · exact Fin.ext hk.symm) hF
    have h := preservesFilteredColimits_lift (ih _ hF' rfl)
      ((hasFilteredColimits_fibre hp hA n).2 (fun _ => i) C hC)
    have e' := (e.symm.trans (hDT.comp_left X)).symm
    rw [← Category.assoc, comp_lift] at e'
    exact (h.comp_preserves hTc).of_areNaturallyEquivalent
      (((e₀.symm.prod_lift e₁.symm).comp_right T).trans e')

/-- **The functors between the fibres.**  Every functor associated to a map of the simplex category
preserves small filtered colimits if the tensor product does. -/
theorem preservesFilteredColimits_edgeOf
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶
      (deltaUnderlying 1 p : SSet.{u})} (hT : IsMonoidalProduct p T)
    (hA : HasFilteredColimits.{w} (deltaUnderlying 1 p : SSet.{u}))
    (hTc : PreservesFilteredColimits.{w} T) {m n : ℕ} (φ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌)
    {F : (fibre p (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶ fibre p (NDelta.pt fun _ => ⦋m⦌)}
    (hF : IsAssociatedFunctor p (NDelta.edgeOf φ) F) : PreservesFilteredColimits.{w} F := by
  have hc := hT.1.isCoCartesianFibration
  have := hc.1
  have : Quasicategory (deltaUnderlying 1 p : SSet.{u}) := InfinityCat.quasicategory_fibre p _
  have (k : ℕ) : Quasicategory (fibre p (NDelta.pt fun _ : Fin 1 => ⦋k⦌) : SSet.{u}) :=
    InfinityCat.quasicategory_fibre p _
  obtain ⟨C, hC, hE⟩ := hT.1.segal fun _ => ⦋m⦌
  have := hE.2.1
  refine preservesFilteredColimits_of_comp_isEquivalence hE
    (preservesFilteredColimits_fan_lift (productIsProduct _) fun c => ?_)
  obtain ⟨i, rfl⟩ : ∃ i, c = fun _ => i := ⟨c 0, funext fun k => by rw [Subsingleton.elim k 0]⟩
  obtain ⟨G, hG⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
    (NDelta.edgeOf.{u} (SimplexCategory.mkOfSucc i ≫ φ))
  have e : AreNaturallyEquivalent (F ≫ C fun _ => i) G := areNaturallyEquivalent_edgeOf_comp hc
    (ψ := SimplexCategory.mkOfSucc i) hF (hC _) rfl hG
  have h := (preservesFilteredColimits_interval hT hA hTc _ hG).of_areNaturallyEquivalent e.symm
  rwa [← Pi.lift_π C fun _ => i, ← Category.assoc] at h

end FurtherTheorems.SmallTensor
