/-
The associators of Connes fusion carry `(f ⊠ g) ⊠ h` to `f ⊠ (g ⊠ h)` and satisfy the pentagon.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.VerticalCoherence
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Vertical
import Canon.FieldTheoryResults.ConformalNets.Operations

/-!
# The associative law of Connes fusion of maps

A Connes fusion is given by an identification of the relative tensor product with a Hilbert space.
For maps of three bimodules over isomorphisms of the two middle algebras the associators carry the
one double fusion to the other.  For four bimodules the associators, two of them fused with
identities, satisfy the pentagon.

## Main results

* `FurtherNotions.ConformalNets.connesFusionMap_associator`: the associator is natural.
* `FurtherNotions.ConformalNets.connesFusionMap_pentagon`: the pentagon.
-/

open VonNeumannAlgebra ConformalNet FieldTheoryResults.ConformalNets

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- **The associator carries `(f ⊠ g) ⊠ h` to `f ⊠ (g ⊠ h)`**, also for maps over isomorphisms of
the algebras.  The double fusions are read on Hilbert spaces `L` and `K`. -/
theorem connesFusionMap_associator {M N P Q M' N' P' Q' : VonNeumannAlgCat.{0}}
    {S : StandardForm N.alg} {T : StandardForm P.alg} {X : Bimodule M.alg N.alg}
    {Y : Bimodule N.alg P.alg} {Z : Bimodule P.alg Q.alg} {V : Bimodule M.alg P.alg}
    {V' : Bimodule N.alg Q.alg} {XY : RelativeTensorProduct S X Y}
    {u : XY.toBimodule.space ≃ₗᵢ[ℂ] V.space} {YZ : RelativeTensorProduct T Y Z}
    {w : YZ.toBimodule.space ≃ₗᵢ[ℂ] V'.space} {S' : StandardForm N'.alg}
    {T' : StandardForm P'.alg} {X' : Bimodule M'.alg N'.alg} {Y' : Bimodule N'.alg P'.alg}
    {Z' : Bimodule P'.alg Q'.alg} {V₁ : Bimodule M'.alg P'.alg} {V₁' : Bimodule N'.alg Q'.alg}
    {XY' : RelativeTensorProduct S' X' Y'} {u' : XY'.toBimodule.space ≃ₗᵢ[ℂ] V₁.space}
    {YZ' : RelativeTensorProduct T' Y' Z'} {w' : YZ'.toBimodule.space ≃ₗᵢ[ℂ] V₁'.space}
    {VZ : RelativeTensorProduct T V Z} {XV : RelativeTensorProduct S X V'}
    {VZ' : RelativeTensorProduct T' V₁ Z'} {XV' : RelativeTensorProduct S' X' V₁'}
    {a : VZ.toBimodule.space →L[ℂ] XV.toBimodule.space}
    {a' : VZ'.toBimodule.space →L[ℂ] XV'.toBimodule.space}
    (ha : IsVerticalAssociator XY u YZ w VZ XV a)
    (ha' : IsVerticalAssociator XY' u' YZ' w' VZ' XV' a')
    {L K L' K' : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [NormedAddCommGroup L'] [InnerProductSpace ℂ L']
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] {U : VZ.toBimodule.space ≃ₗᵢ[ℂ] L}
    {R : XV.toBimodule.space ≃ₗᵢ[ℂ] K} {U' : VZ'.toBimodule.space ≃ₗᵢ[ℂ] L'}
    {R' : XV'.toBimodule.space ≃ₗᵢ[ℂ] K'} {σ : NormalStarAlgHom N.alg N'.alg}
    {τ : NormalStarAlgHom P.alg P'.alg} {f : X.space →L[ℂ] X'.space} {g : Y.space →L[ℂ] Y'.space}
    {h : Z.space →L[ℂ] Z'.space} {fg : V.space →L[ℂ] V₁.space} {gh : V'.space →L[ℂ] V₁'.space}
    {fg_h : L →L[ℂ] L'} {f_gh : K →L[ℂ] K'} (hfg : IsConnesFusionMap σ XY u XY' u' f g fg)
    (hgh : IsConnesFusionMap τ YZ w YZ' w' g h gh)
    (hfg_h : IsConnesFusionMap τ VZ U VZ' U' fg h fg_h)
    (hf_gh : IsConnesFusionMap σ XV R XV' R' f gh f_gh) (v : VZ.toBimodule.space) :
    R' (a' (U'.symm (fg_h (U v)))) = f_gh (R (a v)) := by
  obtain ⟨W₁, h₁⟩ := hfg
  obtain ⟨W₂, h₂⟩ := hgh
  obtain ⟨W₃, h₃⟩ := hfg_h
  obtain ⟨W₄, h₄⟩ := hf_gh
  obtain rfl := h₃.isCanonicalUnitary.unique h₃.bijective h₂.isCanonicalUnitary
  obtain rfl := h₄.isCanonicalUnitary.unique h₄.bijective h₁.isCanonicalUnitary
  have e := verticalAssociator_natural ha ha' h₁ h₂ (fun v => (u'.apply_symm_apply _).symm)
    (fun v => (w'.apply_symm_apply _).symm) h₃ h₄
  exact (congrArg R' (DFunLike.congr_fun e v)).trans (R'.apply_symm_apply _)

/-- **Pentagon** for four bimodules `A`, `B`, `C` and `D`: the associator of the first three fused
with `D`, that of `A`, `B ⊠ C` and `D`, and `A` fused with that of the last three compose to the
other two.  Each fusion of two or three of them is read as a bimodule. -/
theorem connesFusionMap_pentagon {M N P Q O : VonNeumannAlgCat.{0}} {S : StandardForm N.alg}
    {T : StandardForm P.alg} {R : StandardForm Q.alg} {A : Bimodule M.alg N.alg}
    {B : Bimodule N.alg P.alg} {C : Bimodule P.alg Q.alg} {D : Bimodule Q.alg O.alg}
    {AB : Bimodule M.alg P.alg} {BC : Bimodule N.alg Q.alg} {CD : Bimodule P.alg O.alg}
    {AB_C A_BC : Bimodule M.alg Q.alg} {BC_D B_CD : Bimodule N.alg O.alg}
    {rAB : RelativeTensorProduct S A B} {uAB : rAB.toBimodule.space ≃ₗᵢ[ℂ] AB.space}
    {rBC : RelativeTensorProduct T B C} {uBC : rBC.toBimodule.space ≃ₗᵢ[ℂ] BC.space}
    {rCD : RelativeTensorProduct R C D} {uCD : rCD.toBimodule.space ≃ₗᵢ[ℂ] CD.space}
    {rAB_C : RelativeTensorProduct T AB C} {uAB_C : rAB_C.toBimodule.space ≃ₗᵢ[ℂ] AB_C.space}
    {rA_BC : RelativeTensorProduct S A BC} {uA_BC : rA_BC.toBimodule.space ≃ₗᵢ[ℂ] A_BC.space}
    {rBC_D : RelativeTensorProduct R BC D} {uBC_D : rBC_D.toBimodule.space ≃ₗᵢ[ℂ] BC_D.space}
    {rB_CD : RelativeTensorProduct T B CD} {uB_CD : rB_CD.toBimodule.space ≃ₗᵢ[ℂ] B_CD.space}
    {r₁ : RelativeTensorProduct R AB_C D} {r₂ : RelativeTensorProduct R A_BC D}
    {r₃ : RelativeTensorProduct S A BC_D} {r₄ : RelativeTensorProduct S A B_CD}
    {r₅ : RelativeTensorProduct T AB CD}
    {aABC : rAB_C.toBimodule.space →L[ℂ] rA_BC.toBimodule.space}
    (hABC : IsVerticalAssociator rAB uAB rBC uBC rAB_C rA_BC aABC)
    {aBCD : rBC_D.toBimodule.space →L[ℂ] rB_CD.toBimodule.space}
    (hBCD : IsVerticalAssociator rBC uBC rCD uCD rBC_D rB_CD aBCD)
    {a₁ : r₂.toBimodule.space →L[ℂ] r₃.toBimodule.space}
    (h₁ : IsVerticalAssociator rA_BC uA_BC rBC_D uBC_D r₂ r₃ a₁)
    {a₂ : r₁.toBimodule.space →L[ℂ] r₅.toBimodule.space}
    (h₂ : IsVerticalAssociator rAB_C uAB_C rCD uCD r₁ r₅ a₂)
    {a₃ : r₅.toBimodule.space →L[ℂ] r₄.toBimodule.space}
    (h₃ : IsVerticalAssociator rAB uAB rB_CD uB_CD r₅ r₄ a₃) {p : AB_C.space →L[ℂ] A_BC.space}
    (hp : ∀ v, p (uAB_C v) = uA_BC (aABC v)) {p_D : r₁.toBimodule.space →L[ℂ] r₂.toBimodule.space}
    (hp_D : IsConnesFusionMap (NormalStarAlgHom.id Q.alg) r₁ (LinearIsometryEquiv.refl ℂ _) r₂
      (LinearIsometryEquiv.refl ℂ _) p (ContinuousLinearMap.id ℂ _) p_D)
    {q : BC_D.space →L[ℂ] B_CD.space} (hq : ∀ v, q (uBC_D v) = uB_CD (aBCD v))
    {A_q : r₃.toBimodule.space →L[ℂ] r₄.toBimodule.space}
    (hA_q : IsConnesFusionMap (NormalStarAlgHom.id N.alg) r₃ (LinearIsometryEquiv.refl ℂ _) r₄
      (LinearIsometryEquiv.refl ℂ _) (ContinuousLinearMap.id ℂ _) q A_q) :
    A_q ∘L a₁ ∘L p_D = a₃ ∘L a₂ := by
  obtain ⟨W, hW⟩ := hp_D
  obtain ⟨W', hW'⟩ := hA_q
  obtain rfl := hW.isCanonicalUnitary.unique hW.bijective (isCanonicalUnitary_id R)
  obtain rfl := hW'.isCanonicalUnitary.unique hW'.bijective (isCanonicalUnitary_id S)
  exact verticalAssociator_pentagon hABC hBCD h₁ h₂ h₃ hp hW hq hW'

end FurtherNotions.ConformalNets

end
