import Canon.Lemmas.Hopf.ModuleCoendAntipode
import Canon.Lemmas.Hopf.Proofs.CutTangleValue
import Canon.Lemmas.Hopf.Proofs.DualEntries
import Canon.Lyubashenko.Proofs.Contraction.BottomTangle
import Canon.Lyubashenko.Proofs.Contraction.ClosureNumber

/-!
# Lyubashenko's number of a link for the modules of a 3-modular Hopf algebra

The number `τ(L, α)` of a framed link `L` is defined for every ribbon category `C` with a coend
`F = ∫ X ⊗ X∨` and every morphism `α : 𝟙 ⟶ F` (`Lyubashenko.IsSphereLinkValue`): the morphisms
`Φ(T_L; X₁, …, X_m)` that a tangle `T_L` of `L` represents in the colours `X₁, …, X_m` induce
`Φ(T_L) : F^{⊗m} ⟶ 𝟙`, and `τ(L, α) = Φ(T_L) ∘ α^{⊗m}`.  For the modules of a 3-modular Hopf
algebra it is the scalar of `Hopf.IsLyubashenkoValue`.

## Main results

* `Hopf.isLyubashenkoValue_iff_isSphereLinkValue`: the two numbers agree.
* `Hopf.isLyubashenkoValue_iff_exists_coendMorphism`: the same, with the definition of `τ(L, α)`
  written out.
-/

open CategoryTheory MonoidalCategory TensorProduct Lyubashenko.Contraction
open scoped Manifold

namespace Hopf

universe u v

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]
  {R : A ⊗[k] A} {κ : A}

/-- A braided structure on the modules in which the braiding is the action of `R` followed by the
flip is the one of the universal R-matrix `R`. -/
theorem FDRep.eq_braidedCategory (hR : IsUniversalRMatrix k R) (B : BraidedCategory (FDRep k A))
    (hB : ∀ X Y : FDRep k A, (β_ X Y).hom.1 =
      (TensorProduct.comm k X.V Y.V).toLinearMap ∘ₗ FDRep.tensorAction X Y R) :
    B = FDRep.braidedCategory hR := by
  have h : B.braiding = (FDRep.braidedCategory hR).braiding :=
    funext fun X => funext fun Y => Iso.ext (FDRep.hom_ext (hB X Y))
  cases B
  cases h
  rfl

attribute [local instance] FDRep.rigidCategory

/-- An identification of the coend by which the leg at `X` takes `x ⊗ φ` to `a ↦ φ (a x)`. -/
theorem apply_eq_matrixCoeff [Fact (Function.Bijective (HopfAlgebra.antipode k (A := A)))]
    {F : FDRep k A} {i : ∀ X : FDRep k A, X ⊗ (ᘁX : FDRep k A) ⟶ F}
    (e : F.V ≃ₗ[k] Module.Dual k A)
    (he : ∀ (X : FDRep k A) (x : X.V) (φ : Module.Dual k X.V) (a : A),
      e ((i X).1 (x ⊗ₜ φ)) a = φ (X.ρ a x)) (X : FDRep k A) (z : (X ⊗ (ᘁX : FDRep k A)).V) :
    e ((i X).1 z) = matrixCoeff X.ρ z :=
  LinearMap.congr_fun (show e.toLinearMap ∘ₗ (i X).1 = matrixCoeff X.ρ from
    TensorProduct.ext' fun x φ => LinearMap.ext fun a =>
      (he X x φ a).trans (matrixCoeff_tmul_apply ..).symm) z

/-- **The scalar of `Hopf.IsLyubashenkoValue` is Lyubashenko's number `τ(L, α)`.**  Let `(A, R, κ)`
be a 3-modular Hopf algebra and `C` the category of its finite-dimensional modules, with the
braiding of `R`, the twist `θ` by which `ν = ∑ R'' κ R'` acts, and the coend `F = ∫ X ⊗ X∨`,
identified by `e` with the dual space of `A` in such a way that `i_X (x ⊗ φ)` is the matrix
coefficient `a ↦ φ (a x)`.  Let the diagram `T` of a bottom tangle close to the framed link `L`, and
let `α : 𝟙 ⟶ F` be a morphism with `γ_F ∘ α = α`.  Then `Hopf.IsLyubashenkoValue` relates the
linear form `α(1)` and `T` to exactly the numbers `τ(L, α)` of the ribbon category `C`. -/
theorem isLyubashenkoValue_iff_isSphereLinkValue [Module.Finite k A] [BraidedCategory (FDRep k A)]
    (H : IsThreeModular k R κ)
    (hβ : ∀ X Y : FDRep k A, (β_ X Y).hom.1 =
      (TensorProduct.comm k X.V Y.V).toLinearMap ∘ₗ FDRep.tensorAction X Y R)
    {θ : 𝟭 (FDRep k A) ≅ 𝟭 (FDRep k A)} (hθ : TensorCat.IsRibbon θ)
    (ht : ∀ X, (θ.hom.app X).1 = X.ρ (twistElement k R κ))
    {F : FDRep k A} {i : ∀ X : FDRep k A, X ⊗ (ᘁX : FDRep k A) ⟶ F}
    (hF : TensorCat.IsDualCoend (𝟭 (FDRep k A)) F i) {γ : F ⟶ F}
    (hγ : TensorCat.IsDualCoendAntipode (𝟭 (FDRep k A)) F i γ)
    (e : F.V ≃ₗ[k] Module.Dual k A)
    (he : ∀ (X : FDRep k A) (x : X.V) (φ : Module.Dual k X.V) (a : A),
      e ((i X).1 (x ⊗ₜ φ)) a = φ (X.ρ a x))
    {α : 𝟙_ (FDRep k A) ⟶ F} (hα : α ≫ γ = α) {T : List (List Diagram.Elementary)} {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (hT : Diagram.Sliced.IsClosureLink T m L) (z : k) :
    IsLyubashenkoValue k R κ (e (α.1 (1 : k))) T m z ↔
      Lyubashenko.IsSphereLinkValue k hθ hF α L z := by
  obtain rfl := FDRep.eq_braidedCategory H.toIsUniversalRMatrix _ hβ
  let _ := FDRep.braidedCategory H.toIsUniversalRMatrix
  have he' := apply_eq_matrixCoeff e he
  obtain ⟨_, c, -, hc⟩ := FDRep.exists_mul_counit (hR := H.toIsUniversalRMatrix) he' hF
  obtain ⟨W, h, K, hW, hf⟩ := exists_isCutTangle_bottomTangle hT.1.toDiagram
  obtain ⟨Φ, hΦ, -⟩ := hf.existsUnique_isInducedMorphism hθ hF
  rw [isSphereLinkValue_iff_of_isClosureLink hθ hF (isReversalFixed_integral hθ hF hγ
    (fun X => (hc.2 X).trans (Category.comp_id _)) hα) hT hW hΦ]
  refine isLyubashenkoValue_iff_of_coloured H he'
    ((FDRep.comp_antipode_eq_self_iff H.toIsUniversalRMatrix he' hγ α).1 hα) hT.1
    (fun X n b x hx a c => ?_) z
  rw [← cTangleMorphism_cutTensor_eq_tangleForm H.toIsUniversalRMatrix H.toIsPivotalElem hθ ht hx hf
    h rfl a c hT.1.1 hW]
  exact LinearMap.congr_fun
    (congrArg Subtype.val ((hΦ fun _ => X).trans (Category.comp_id _))) _

/-- **The scalar of `Hopf.IsLyubashenkoValue` by the source's definition.**  Let `(A, R, κ)` be a
3-modular Hopf algebra and `C` the category of its finite-dimensional modules, with the braiding of
`R`, the twist `θ` by which `ν = ∑ R'' κ R'` acts, and the coend `i_X : X ⊗ X∨ ⟶ F`, identified by
`e` with the dual space of `A` in such a way that `i_X (x ⊗ φ)` is the matrix coefficient
`a ↦ φ (a x)`.  Let `T` be a diagram of a bottom tangle and `L` the framed link to which it closes;
every such diagram closes to a link.  Then `z` is the scalar of a linear form `f` on `A` and of `T`
exactly when `f` is a morphism `α : 𝟙 ⟶ F` with `γ_F ∘ α = α` and `z = Φ(T_L) ∘ α^{⊗m}`.  Here `T_L`
is a tangle cut out of `L`, and `Φ(T_L) : F^{⊗m} ⟶ 𝟙` the morphism with
`Φ(T_L) ∘ (i_{X₁} ⊗ ⋯ ⊗ i_{X_m}) = Φ(T_L; X₁, …, X_m)` for all modules `X₁, …, X_m`, the right side
being the morphism `X₁ ⊗ X₁∨ ⊗ ⋯ ⊗ X_m ⊗ X_m∨ ⟶ 𝟙` that the ribbon functor assigns to `T_L`. -/
theorem isLyubashenkoValue_iff_exists_coendMorphism [Module.Finite k A]
    [BraidedCategory (FDRep k A)] (H : IsThreeModular k R κ)
    (hβ : ∀ X Y : FDRep k A, (β_ X Y).hom.1 =
      (TensorProduct.comm k X.V Y.V).toLinearMap ∘ₗ FDRep.tensorAction X Y R)
    {θ : 𝟭 (FDRep k A) ≅ 𝟭 (FDRep k A)} (hθ : TensorCat.IsRibbon θ)
    (ht : ∀ X, (θ.hom.app X).1 = X.ρ (twistElement k R κ))
    {F : FDRep k A} {i : ∀ X : FDRep k A, X ⊗ (ᘁX : FDRep k A) ⟶ F}
    (hF : TensorCat.IsDualCoend (𝟭 (FDRep k A)) F i) {γ : F ⟶ F}
    (hγ : TensorCat.IsDualCoendAntipode (𝟭 (FDRep k A)) F i γ)
    (e : F.V ≃ₗ[k] Module.Dual k A)
    (he : ∀ (X : FDRep k A) (x : X.V) (φ : Module.Dual k X.V) (a : A),
      e ((i X).1 (x ⊗ₜ φ)) a = φ (X.ρ a x))
    {T : List (List Diagram.Elementary)} {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (hT : Diagram.Sliced.IsClosureLink T m L) (f : Module.Dual k A) (z : k) :
    IsLyubashenkoValue k R κ f T m z ↔
      ∃ α : 𝟙_ (FDRep k A) ⟶ F, e (α.1 (1 : k)) = f ∧ α ≫ γ = α ∧
        ∃ K : Knot.FramedLink (ℝ × ℝ × ℝ) m, K.PresentsSphereLink L ∧
          ∃ (t : TangleB.FT.of (Lyubashenko.cutWord m) ⟶ TangleB.FT.of [])
            (ht : Lyubashenko.IsCutTangle t K) (Φ : BraidRep.tensorPow F m ⟶ 𝟙_ (FDRep k A)),
            (∀ X : Fin m → FDRep k A, Lyubashenko.powLegs (𝟭 (FDRep k A)) i m X ≫ Φ =
              Lyubashenko.cTangleMorphism hθ ht X) ∧
            Lyubashenko.powPoint α m ≫ Φ = z • 𝟙 (𝟙_ (FDRep k A)) := by
  have key (f : 𝟙_ (FDRep k A) ⟶ 𝟙_ (FDRep k A)) : (𝟭 (FDRep k A)).preimage
      (Functor.OplaxMonoidal.η (𝟭 (FDRep k A)) ≫ f ≫ Functor.LaxMonoidal.ε (𝟭 (FDRep k A))) = f :=
    ((𝟭 (FDRep k A)).map_preimage _).trans ((Category.id_comp _).trans (Category.comp_id f))
  have hΦ (K : Knot.FramedLink (ℝ × ℝ × ℝ) m)
      (t : TangleB.FT.of (Lyubashenko.cutWord m) ⟶ TangleB.FT.of [])
      (ht : Lyubashenko.IsCutTangle t K) (Φ : BraidRep.tensorPow F m ⟶ 𝟙_ (FDRep k A)) :
      (∀ X : Fin m → FDRep k A, Lyubashenko.powLegs (𝟭 (FDRep k A)) i m X ≫ Φ =
        Lyubashenko.cTangleMorphism hθ ht X) ↔
          Lyubashenko.IsInducedMorphism hθ (𝟭 (FDRep k A)) hF ht Φ :=
    forall_congr' fun X => by rw [← Category.comp_id (Lyubashenko.cTangleMorphism hθ ht X)]; rfl
  have he' := apply_eq_matrixCoeff e he
  have hval (α : 𝟙_ (FDRep k A) ⟶ F) (hα : α ≫ γ = α) :
      IsLyubashenkoValue k R κ (e (α.1 (1 : k))) T m z ↔ _ :=
    isLyubashenkoValue_iff_isSphereLinkValue H hβ hθ ht hF hγ e he hα hT z
  constructor
  · intro h
    obtain ⟨α, rfl⟩ := (FDRep.exists_unitHom_iff he' f).2
      ((isAdInvariant_iff_apply_mul_comm f).2 h.2.1)
    have hα : α ≫ γ = α := by
      obtain rfl := FDRep.eq_braidedCategory H.toIsUniversalRMatrix _ hβ
      exact (FDRep.comp_antipode_eq_self_iff H.toIsUniversalRMatrix he' hγ α).2 h.2.2.1
    obtain ⟨K, hK, t, ht, Φ, h1, h2⟩ := (hval α hα).1 h
    exact ⟨α, rfl, hα, K, hK, t, ht, Φ, (hΦ K t ht Φ).2 h1, (key _).symm.trans
      ((congrArg _ (congrArg _ (Category.assoc _ _ _))).trans h2)⟩
  · rintro ⟨α, rfl, hα, K, hK, t, ht, Φ, h1, h2⟩
    exact (hval α hα).2 ⟨K, hK, t, ht, Φ, (hΦ K t ht Φ).1 h1,
      (congrArg _ (congrArg _ (Category.assoc _ _ _).symm)).trans ((key _).trans h2)⟩

end Hopf
