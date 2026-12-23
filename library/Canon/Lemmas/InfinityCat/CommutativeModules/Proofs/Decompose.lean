import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.AssociatedFunctors
import Canon.Bridge.Proofs.InfinityCat.NerveCone.EquivalentCones

/-!
# Colimit cones decompose along partitions

Let `q : C ⟶ N(Fin_*)` be a symmetric monoidal infinity-category and `F` a cone over a cone `γ`
of pointed finite sets with apex `{*, 1, …, m}`.  Let `θ i : γ ⟶ γ' i` be maps of cones such that
every `ρ^z` out of the apex factors through one of the `θ i` at the apex and some `ρ^j`.  By the
Segal condition `F` is a colimit cone over `q` if its transports along the `θ i` are, provided
colimit cones of the fibre over the apex are colimit cones over `q`, as they are when `q` is
compatible with colimits of their shape (Lurie, *Higher topos theory*, Proposition 4.3.1.10).

## Main results

* `InfinityCat.NerveCone.isColimitOver_of_partition`
* `InfinityCat.NerveCone.isColimitOver_nerveMap_comp_of_partition`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.NerveCone

variable {K : Type u} [Category.{0} K]

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} [IsSymmetricMonoidal q]

/-- **Decomposition of colimit cones along partitions.** -/
theorem isColimitOver_of_partition {γ : Join K (Fin 1) ⥤ FinPtd.{u}}
    {F : nerve (Join K (Fin 1)) ⟶ C} (hF : F ≫ q = nerveMap γ)
    {I : Type*} (γ' : I → Join K (Fin 1) ⥤ FinPtd.{u}) (θ : ∀ i, γ ⟶ γ' i)
    (H : I → (Δ[1] ⊗ nerve (Join K (Fin 1)) ⟶ C))
    (hH : ∀ i v, IsCoCartesianEdge q (component (H i) v))
    (hHp : ∀ i, H i ≫ q = leftHomotopy (θ i)) (hH₀ : ∀ i, atEnd 0 (H i) = F)
    (hend : ∀ i, IsColimitOver q (atEnd 1 (H i)))
    (hθ : ∀ z, ∃ i, ∃ j, (θ i).app (.right 0) ≫ FinPtd.rho ((γ' i).obj (.right 0)).card j =
      FinPtd.rho (γ.obj (.right 0)).card z)
    (hfib : ∀ F₁ : nerve (Join K (Fin 1)) ⟶
        (fibre q (nerveEquiv.symm (γ.obj (.right 0))) : SSet.{u}),
      IsColimitOver (terminal.from _) F₁ → IsColimitOver q (F₁ ≫ (fibre q _).ι)) :
    IsColimitOver q F := by
  let p : C ⟶ nerve FinPtd.{u} := q
  have hp : IsCoCartesianFibration p := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have := hp.1
  refine isColimitOver_of_apex (p := p) hp hF hfib fun G hG hGp hG₀ F₁ hF₁ ↦ ?_
  obtain ⟨Fs, hFs, hEq⟩ := IsSymmetricMonoidal.segal (p := q) (γ.obj (.right 0)).card
  refine isColimitOver_of_pi_lift (K := K) Fs hEq terminalIsTerminal _ fun z ↦
    isColimitOver_of_comp_ι (p := p) (s := nerveEquiv.symm (FinPtd.of 1)) ?_ terminalIsTerminal _
  obtain ⟨i, j, hz⟩ := hθ z
  obtain ⟨E, hE⟩ := hp.exists_isAssociatedFunctor (nerve.edgeMk ((θ i).app (.right 0)))
  obtain ⟨R, hR⟩ := hp.exists_isAssociatedFunctor
    (nerve.edgeMk (FinPtd.rho ((γ' i).obj (.right 0)).card j))
  have h₁ := isColimitOver_apex_of_transport (p := p) hp (θ i) (hH i) (hHp i) hG hGp
    ((hH₀ i).trans hG₀.symm) hF₁ hE (hend i)
  obtain ⟨Φ, ⟨-, hΦ⟩, hΦ₀, hΦ₁⟩ := id hR
  have h₂ : IsColimitOver p (F₁ ≫ E ≫ R ≫ (fibre p _).ι) :=
    Eq.mp (congrArg (IsColimitOver p)
      ((Category.assoc _ _ _).trans (congrArg (fun ψ ↦ F₁ ≫ E ≫ ψ) hΦ₁)))
      (IsColimitOver.comp_transformation Φ hΦ (a := F₁ ≫ E)
        (Eq.mpr (congrArg (IsColimitOver p)
          ((Category.assoc _ _ _).trans (congrArg (fun ψ ↦ F₁ ≫ E ≫ ψ) hΦ₀))) h₁))
  have hz' : IsAssociatedFunctor p
      (nerve.edgeMk ((θ i).app (.right 0) ≫ FinPtd.rho ((γ' i).obj (.right 0)).card j)) (Fs z) :=
    hz ▸ hFs z
  have h := (IsAssociatedFunctor.areEquivalentMaps_comp hp hE hR hz').precomp F₁
  exact IsColimitOver.congr_areEquivalentMaps h (Eq.mpr (congrArg (IsColimitOver p)
    ((Category.assoc _ _ _).trans (congrArg (F₁ ≫ ·) (Category.assoc _ _ _)))) h₂)

/-- The decomposition for cones of a diagram on a category over pointed finite sets: along
natural maps that the diagram sends to coCartesian edges. -/
theorem isColimitOver_nerveMap_comp_of_partition {L : Type u} [Category.{0} L]
    {Ψ : L ⥤ FinPtd.{u}} {F : nerve L ⟶ C} (hF : F ≫ q = nerveMap Ψ)
    {Φ : Join K (Fin 1) ⥤ L} {I : Type*} (Φ' : I → Join K (Fin 1) ⥤ L) (τ : ∀ i, Φ ⟶ Φ' i)
    (hτ : ∀ i z, IsCoCartesianEdge q (F.app _ (nerve.edgeMk ((τ i).app z)).edge))
    (hend : ∀ i, IsColimitOver q (nerveMap (Φ' i) ≫ F))
    (hθ : ∀ z, ∃ i, ∃ j, Ψ.map ((τ i).app (.right 0)) ≫
        FinPtd.rho (Ψ.obj ((Φ' i).obj (.right 0))).card j =
      FinPtd.rho (Ψ.obj (Φ.obj (.right 0))).card z)
    (hfib : ∀ F₁ : nerve (Join K (Fin 1)) ⟶
        (fibre q (nerveEquiv.symm (Ψ.obj (Φ.obj (.right 0)))) : SSet.{u}),
      IsColimitOver (terminal.from _) F₁ → IsColimitOver q (F₁ ≫ (fibre q _).ι)) :
    IsColimitOver q (nerveMap Φ ≫ F) := by
  refine isColimitOver_of_partition (γ := Φ ⋙ Ψ) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hF))
    (fun i ↦ Φ' i ⋙ Ψ) (fun i ↦ Functor.whiskerRight (τ i) Ψ) (fun i ↦ leftHomotopy (τ i) ≫ F)
    (fun i v ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) hθ hfib
  · obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective v
    exact Eq.mpr (congrArg (IsCoCartesianEdge q)
      ((congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans
        ((SSet.yonedaEquiv_comp _ F).trans
          (congrArg (F.app (op ⦋1⦌)) (component_leftHomotopy (τ i) z))))) (hτ i z)
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hF).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (nerveHomotopy_whiskerRight (τ i) Ψ).symm)))
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) (atEnd_zero_leftHomotopy (τ i)))
  · exact Eq.mpr (congrArg (IsColimitOver q) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ F) (atEnd_one_leftHomotopy (τ i))))) (hend i)

end InfinityCat.NerveCone
