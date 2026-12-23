import Canon.Lemmas.FoundationalLemmas.SelfTensoredFibres.Source
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.RelativeLocalization.Transport
import Canon.Lemmas.InfinityCat.TensorPairingExistence.ModuleArrows

/-!
# A monoidal infinity-category acts on itself from the left

For a monoidal infinity-category `q : E ⟶ N(Δᵒᵖ)` an object of `selfTensored q` over `[n]` is a
family of `n` objects with one further object, the marked last entry.

See more: Lurie, *Higher algebra*, Notation 4.2.2.17.

## Main results

* `FurtherTheory.ExteriorProduct.exists_transformation`: a family of coCartesian edges over one
  edge as a transformation.
* `FurtherTheory.ExteriorProduct.areNaturallyEquivalent_composite`: transport along a composite
  from a family that is already transported along its first part.
* `FurtherTheory.ExteriorProduct.exists_lastEntry`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat MonoidalClosed

namespace FurtherTheory.ExteriorProduct

/-- A family of coCartesian edges over one edge `z` of the base is a coCartesian transformation
from the family of their starts to that of their ends. -/
theorem exists_transformation {K X S : SSet.{u}} {q : X ⟶ S}
    (k : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X) {z : ((ihom (Δ[1] : SSet.{u})).obj S) _⦋0⦌}
    (hk : k ≫ (ihom (Δ[1] : SSet.{u})).map q = SSet.const z)
    (hc : ∀ y : K _⦋0⦌, IsCoCartesianEdge q (ihomEdge (k.app _ y))) :
    ∃ H : K ⊗ Δ[1] ⟶ X, IsCoCartesianTransformation q (ihomEdge z) H ∧
      ι₀ ≫ H = k ≫ arrowEnd X 0 ∧ ι₁ ≫ H = k ≫ arrowEnd X 1 := by
  have hend : ∀ j : Fin 2, CartesianMonoidalCategory.lift (𝟙 K)
      (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
        CartesianMonoidalCategory.lift (snd _ _) (fst _ _) ≫ uncurry k = k ≫ arrowEnd X j :=
    fun j => by rw [comp_lift_assoc, lift_snd, lift_fst, InfinityCat.lift_const_uncurry]
  refine ⟨CartesianMonoidalCategory.lift (snd _ _) (fst _ _) ≫ uncurry k, ⟨?_, fun y => ?_⟩,
    ?_, ?_⟩
  · rw [Category.assoc, ← uncurry_natural_right, hk, uncurry_const, lift_fst_assoc]
  · rw [comp_lift_assoc, lift_snd, lift_fst, ← ihomEdge_app]
    exact hc y
  · rw [show (ι₀ : K ⟶ K ⊗ Δ[1]) = CartesianMonoidalCategory.lift (𝟙 K)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0)) from
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp), hend]
  · rw [show (ι₁ : K ⟶ K ⊗ Δ[1]) = CartesianMonoidalCategory.lift (𝟙 K)
      (SSet.const (stdSimplex.obj₀Equiv.symm 1)) from
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp), hend]

/-- If a family `a` over `x` is transported along `φ : x ⟶ y` to a family `b`, its transport along
`φ ≫ ψ` is that of `b` along `ψ`. -/
theorem areNaturallyEquivalent_composite {D : Type u} [Category.{0} D] {X K : SSet.{u}}
    {q : X ⟶ nerve D} (hq : IsCoCartesianFibration q) {x y z : D} {φ : x ⟶ y} {ψ : y ⟶ z}
    {χ : x ⟶ z} (hχ : φ ≫ ψ = χ) {a : K ⟶ (fibre q (nerveEquiv.symm x) : SSet.{u})}
    {b : K ⟶ (fibre q (nerveEquiv.symm y) : SSet.{u})} {H : K ⊗ Δ[1] ⟶ X}
    (hH : IsCoCartesianTransformation q (nerve.edgeMk φ).edge H)
    (h₀ : ι₀ ≫ H = a ≫ (fibre q _).ι) (h₁ : ι₁ ≫ H = b ≫ (fibre q _).ι)
    {F : (fibre q (nerveEquiv.symm y) : SSet.{u}) ⟶ fibre q (nerveEquiv.symm z)}
    {G : (fibre q (nerveEquiv.symm x) : SSet.{u}) ⟶ fibre q (nerveEquiv.symm z)}
    (hF : IsAssociatedFunctor q (nerve.edgeMk ψ) F)
    (hG : IsAssociatedFunctor q (nerve.edgeMk χ) G) : AreNaturallyEquivalent (a ≫ G) (b ≫ F) := by
  have := hq.1
  have := quasicategory_fibre q (nerveEquiv.symm z)
  obtain ⟨Φ, hΦ⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq (nerve.edgeMk φ)
  have e₁ := (IsAssociatedFunctor.areNaturallyEquivalent_comp hq hχ hΦ hF hG).comp_left a
  have e₂ := (hΦ.areNaturallyEquivalent_comp_of_transformation hq hH h₀ h₁).comp_right F
  rw [Category.assoc] at e₂
  exact e₁.symm.trans e₂

variable {E : SSet.{u}} {q : E ⟶ NDelta.{u} 1}

/-- The inclusion of `[n]` into `[n + 1]` as the first `n + 1` vertices keeps the intervals of
`[n]`. -/
theorem skipMarked_comp_cellHom (n : ℕ) (j : Fin n) :
    (DeltaN.skipMarked.{u}.app (DeltaN.of.{u} fun _ : Fin 1 => ⦋n⦌)).op ≫
        (DeltaN.cellHom.{u} (fun _ : Fin 1 => ⦋n⦌) fun _ => j).op =
      (DeltaN.cellHom.{u} (fun _ : Fin 1 => ⦋n + 1⦌) fun _ => j.castSucc).op := by
  refine congrArg Quiver.Hom.op (funext fun k => ?_)
  ext i : 3
  change (Fin.last (n + 1)).succAbove ((SimplexCategory.mkOfSucc j).toOrderHom i) =
    (SimplexCategory.mkOfSucc j.castSucc).toOrderHom i
  rw [Fin.succAbove_last]
  fin_cases i <;> rfl

/-- **An object over `[n]` is a family of `n` objects with one further, marked object**: the
functors that forget the marked entry and keep it alone are jointly an equivalence. -/
theorem exists_lastEntry (hq : IsDeltaMonoidal 1 q) (n : ℕ) :
    ∃ (S : (fibre (selfTensored.toOperad q ≫ q) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶
        fibre q (NDelta.pt fun _ => ⦋n + 1⦌))
      (G : (fibre q (NDelta.pt fun _ => ⦋n + 1⦌) : SSet.{u}) ⟶ deltaUnderlying 1 q),
      S ≫ (fibre q _).ι = (fibre (selfTensored.toOperad q ≫ q) _).ι ≫ selfTensored.source q ∧
        IsAssociatedFunctor q
          (NDelta.cellEdge (fun _ : Fin 1 => ⦋n + 1⦌) fun _ => Fin.last n) G ∧
        IsEquivalence (CartesianMonoidalCategory.lift
          (fibreMap (p := selfTensored.toOperad q ≫ q) (q := q) (selfTensored.toOperad q) rfl
            (NDelta.pt fun _ => ⦋n⦌)) (S ≫ G)) := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  let X : SSet.{u} := fibre q (NDelta.corolla 1)
  have : Quasicategory X := quasicategory_fibre q _
  obtain ⟨F, hF, hFe⟩ := hq.segal fun _ : Fin 1 => ⦋n⦌
  obtain ⟨S, G, hS, hG, hSG⟩ : ∃ (S : (fibre (selfTensored.toOperad q ≫ q)
        (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶ fibre q (NDelta.pt fun _ => ⦋n + 1⦌))
      (G : DeltaN.Cell (fun _ : Fin 1 => ⦋n + 1⦌) →
        ((fibre q (NDelta.pt fun _ => ⦋n + 1⦌) : SSet.{u}) ⟶ fibre q (NDelta.corolla 1))),
      S ≫ (fibre q _).ι = (fibre (selfTensored.toOperad q ≫ q) _).ι ≫ selfTensored.source q ∧
        (∀ c, IsAssociatedFunctor q (NDelta.cellEdge _ c) (G c)) ∧ IsEquivalence (S ≫ Pi.lift G) :=
    FoundationalLemmas.SelfTensoredFibres.exists_isEquivalence_members n
  refine ⟨S, G fun _ => Fin.last n, hS, hG _, ?_⟩
  let L := fibreMap (p := selfTensored.toOperad q ≫ q) (q := q) (selfTensored.toOperad q) rfl
    (NDelta.pt fun _ => ⦋n⦌)
  let P : SSet.{u} := ∏ᶜ fun _ : DeltaN.Cell (fun _ : Fin 1 => ⦋n⦌) => X
  let e : (P ⊗ X) ⟶ ∏ᶜ fun _ : DeltaN.Cell (fun _ : Fin 1 => ⦋n + 1⦌) => X :=
    Pi.lift fun c => Fin.lastCases (motive := fun _ => P ⊗ X ⟶ X) (snd _ _)
      (fun j => fst _ _ ≫ Pi.π (fun _ : DeltaN.Cell (fun _ : Fin 1 => ⦋n⦌) => X) fun _ => j) (c 0)
  let e' : (∏ᶜ fun _ : DeltaN.Cell (fun _ : Fin 1 => ⦋n + 1⦌) => X) ⟶ P ⊗ X :=
    CartesianMonoidalCategory.lift (Pi.lift fun c => Pi.π _ fun _ => Fin.castSucc (c 0))
      (Pi.π _ fun _ => Fin.last n)
  have hcell : ∀ {m : ℕ} (c : DeltaN.Cell (fun _ : Fin 1 => ⦋m⦌)), (fun _ => c 0) = c :=
    fun c => funext fun k => congrArg c (Subsingleton.elim 0 k)
  have : IsIso e := by
    refine ⟨e', CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp [e, e']), ?_⟩
    · exact Pi.hom_ext _ _ fun c => by simp [e, e', P, hcell c]
    · refine Pi.hom_ext _ _ fun c => ?_
      rw [← hcell c]
      induction c 0 using Fin.lastCases <;> simp [e, e', P]
  have : Quasicategory P := hFe.2.1
  have := quasicategory_tensorObj P X
  have hw : IsEquivalence (Pi.lift F ▷ X ≫ e) :=
    (hFe.whiskerRight X).comp (isEquivalence_of_isIso e)
  refine hw.of_comp_right (hSG.of_areNaturallyEquivalent ?_)
  have hcomp : CartesianMonoidalCategory.lift L (S ≫ G fun _ => Fin.last n) ≫ Pi.lift F ▷ X ≫ e =
      Pi.lift fun c => Fin.lastCases (motive := fun _ => _ ⟶ X) (S ≫ G fun _ => Fin.last n)
        (fun j => L ≫ F fun _ => j) (c 0) := by
    refine Pi.hom_ext _ _ fun c => Eq.trans ?_ (Pi.lift_π _ c).symm
    simp only [Category.assoc, Pi.lift_π, e]
    induction c 0 using Fin.lastCases <;> simp [X, P]
  have hS' : S ≫ Pi.lift G = Pi.lift fun c => S ≫ G c := Pi.hom_ext _ _ fun c => by simp
  rw [hcomp, hS']
  refine AreNaturallyEquivalent.pi_lift fun c => ?_
  obtain ⟨j, rfl⟩ : ∃ j, (fun _ => j) = c := ⟨c 0, hcell c⟩
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.lastCases_last]
    exact areNaturallyEquivalent_refl _
  | cast j =>
    rw [Fin.lastCases_castSucc]
    obtain ⟨H, hH, h₀, h₁⟩ := exists_transformation (q := q)
      ((fibre (selfTensored.toOperad q ≫ q) (NDelta.pt fun _ => ⦋n⦌)).ι ≫ (selfTensored q).ι)
      (z := NDelta.markedArrow.{u}.app _ (NDelta.pt fun _ => ⦋n⦌))
      (by rw [Category.assoc, selfTensored.ι_map, selfTensored.toBase, ← Category.assoc,
        fibre_ι_comp, SSet.const_comp])
      fun y => selfTensored.isCoCartesianEdge_vertex _
    refine areNaturallyEquivalent_composite hc (skipMarked_comp_cellHom n j) (H := H) ?_ ?_ ?_
      (hF _) (hG _)
    · exact (congrArg (IsCoCartesianTransformation q · H)
        (ihomEdge_markedArrow (op (DeltaN.of fun _ => ⦋n⦌)))).mp hH
    · exact h₀.trans ((Category.assoc _ _ _).trans hS.symm)
    · exact h₁.trans ((Category.assoc _ _ _).trans (Subcomplex.lift_ι _ _).symm)

end FurtherTheory.ExteriorProduct
