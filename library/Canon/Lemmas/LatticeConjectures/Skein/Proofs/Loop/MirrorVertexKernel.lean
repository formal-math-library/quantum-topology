/-
The mirrored vertex of selected curves read in junctions as coupons with the entries of the kernel.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.VertexKernel
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.MirrorNet

/-!
# A fusion vertex of selected curves beside an old coupon

The mirrored vertex of selected curves at a fusion root, on the old coupon of the vertex, read by
the two heads and the tail in junctions and turned to the row of the coupon, is the combination of
the new coupons by the entries of the kernel of the net and the ratio of the weights. The cups and
caps of the words of signed points are given as exact pairings with their cups of the other side.

## Main results

* `LatticeConjectures.Skein.mirroredVertex_eq_sum_rootFactor`: the mirrored vertex as coupons.
-/

open CategoryTheory MonoidalCategory Limits CombinatorialMapB FusionTheory

noncomputable section

namespace LatticeConjectures.Skein

universe u v w

open LatticeConjectures.Modular ThickGraph Splittings

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F P : Type*}
  [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F} {T : FusionTheory M}
  {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [HasFiniteBiproducts C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C} {σ : Splittings B θ S}
  (ν : Vacuum σ) (e : ∀ p, (realFunctor T S).obj (pointObj T p) ≅ pointColour S p)
  (L : PlaquetteCurves Γ P) (act : P → Bool) (lab : P → M)
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {b : {dir : E → D // Γ.IsBranching dir}} (G : ThickGraph Γ) (hΓ : Γ.IsTrivalent)
  (c : (x : E ⊕ V) → T.SiteBasis Γ x) (k : ∀ e, EdgeChoice b (netBundle L act b.1 T lab) c e)

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- **A fusion vertex of selected curves.** The mirrored vertex on the old coupon, read in the
junctions, is the combination of the new coupons by the entries of the kernel and the ratio of
the weights. -/
theorem mirroredVertex_eq_sum_rootFactor (hθ : TensorCat.IsRibbon θ)
    (cap : ∀ w : List (Γ.SidePoint L.mid L.corner),
      wordObj (fun x => pointColour S (pointLabel L lab x)) (w.map joinPoint).reverse ⊗
        wordObj (fun x => pointColour S (pointLabel L lab x)) w ⟶ 𝟙_ C)
    (cup : ∀ w : List (Γ.SidePoint L.mid L.corner),
      𝟙_ C ⟶ wordObj (fun x => pointColour S (pointLabel L lab x)) (w.map joinPoint).reverse ⊗
        wordObj (fun x => pointColour S (pointLabel L lab x)) w)
    (hpair : ∀ w, IsSwappedPair θ (cap w) (cup w))
    (hturn : ∀ w, evalTranspose (cap w) =
      capTranspose θ (nestedEval (pointCap θ S) (pointLabel_joinPoint (L := L) lab) w []))
    (v : V) {x₀ : VertexVector T b.2 hΓ (configLabel b.1 c) v}
    (hx : localConfig Γ b.1 c v =
      stateConfig Γ b.1 v (vertexState T b.2 hΓ (configLabel b.1 c) v x₀))
    (ho : b.1 (Γ.edge (rootDart b.2 hΓ v)) = rootDart b.2 hΓ v)
    (row : (S (k (Γ.edge (Γ.secondLeg b.1 (rootDart b.2 hΓ v)))).1)ᘁ ⊗
        ((S (k (Γ.edge (Γ.firstLeg b.1 (rootDart b.2 hΓ v)))).1)ᘁ ⊗
          S (k (Γ.edge (rootDart b.2 hΓ v))).1) ⟶
      G.coupColour (G.alongBranching b.1) (fun e => S (choiceLabel c k e)) v)
    (hrow : ∀ i, G.vertexBasis b.2 hΓ σ (choiceLabel c k) v i = σ.fusionCoupon _ _ _ i ≫ row) :
    let r := rootDart b.2 hΓ v
    let hτ := pointLabel_joinPoint (L := L) lab
    mirroredVertex (ν.mirrorRowWord e hτ cup (vertexCups L act b.1 lab r true))
        (cornerCap (ν.rowCap e cap _) (ν.rimCupImage hτ (cornerWord L act r true 2)))
        (cornerCap (ν.rowCap e cap _) (ν.rimCupImage hτ (cornerWord L act r true 1)))
        (cornerCap (ν.rowCap e cap _) (ν.rimCupImage hτ (cornerWord L act r true 0)))
        (σ.fusionCoupon _ _ _ x₀ ≫ (α_ _ _ _).inv) ≫
      ((headLanes _ _ ≫
          ν.rootEnd e hτ (bundleWord L act b.1 (Γ.edge (Γ.secondLeg b.1 r))) (k _).2) ⊗ₘ
        ((headLanes _ _ ≫
            ν.rootEnd e hτ (bundleWord L act b.1 (Γ.edge (Γ.firstLeg b.1 r))) (k _).2) ⊗ₘ
          ν.legEnd e (bundleWord L act b.1 (Γ.edge r)) (k _).2)) ≫
        row =
      ∑ l, (rootFactor Γ b v (netKernels L act lab B b) l (localConfig Γ b.1 c v)
          (fun d => (k (Γ.edge d)).junction) * weightRatio b c v l) •
        G.vertexCoupon b.2 hΓ σ (choiceLabel c k) v l := by
  intro r hτ
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ row)
    (ν.fusionBend_netFamily e L act b.1 lab hθ hpair hturn r x₀
      (k _).2 (k _).2 (k _).2).symm).trans ?_)
  refine Eq.trans (Category.assoc _ _ _) ?_
  exact fusionBend_eq_sum_rootFactor G hΓ σ c (netKernels L act lab B b) k v hx ho
    (netFamily L act b.1 lab B r true).mirror (if_pos ho) row hrow

end LatticeConjectures.Skein
