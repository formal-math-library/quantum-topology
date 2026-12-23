/-
The turned vertex of selected curves read in junctions as coupons with the entries of the kernel.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.VertexKernel
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.NetVertex
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Rotate

/-!
# A splitting vertex of selected curves beside an old coupon

The word of a vertex of selected curves, with the root turned to the last place, is made of cups
of its chords. The turned vertex on the old coupon, read by the three end maps in junctions and
turned to the row of the coupon, is the combination of the new coupons by the entries of the
kernel of the net.

## Main results

* `LatticeConjectures.Skein.exists_isCups_rootRotate_netRowWord`: the turned word is cups.
* `LatticeConjectures.Skein.turnedVertex_eq_sum_rootFactor`: the turned vertex as coupons.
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

/-- **The turned word of a vertex of selected curves.** With the root last it consists, sheet by
sheet, of cups of the chords, split at the five sides and the root. -/
theorem exists_isCups_rootRotate_netRowWord (hθ : TensorCat.IsRibbon θ)
    (hcup : letI := ν.realMonoidal
      ∀ p, Functor.LaxMonoidal.ε (realFunctor T S) ≫ (realFunctor T S).map (Modular.cup p) ≫
          Functor.OplaxMonoidal.δ (realFunctor T S) (pointObj T p) (pointObj T (opposite p)) ≫
            ((e p).hom ⊗ₘ (e (opposite p)).hom) = pointCup θ S p)
    {dir : E → D} (hdir : Γ.IsBranching dir) {r : D} (hr : Γ.IsRoot dir r) {out : Bool}
    (hout : dir (Γ.edge r) = r ↔ out = true) :
    let obj := fun x => pointColour S (pointLabel L lab x)
    let R := fun top => ((bundleWord L act dir (Γ.edge r) top).map joinPoint).reverse
    let q := fun top => cornerSheet L act r out 0 top ++
      (bundleWord L act dir (Γ.edge (Γ.firstLeg dir r)) top ++
        (cornerSheet L act r out 1 top ++
          (bundleWord L act dir (Γ.edge (Γ.secondLeg dir r)) top ++
            cornerSheet L act r out 2 top)))
    let five := fun top => (appendIso obj (cornerSheet L act r out 0 top) _).hom ≫
      _ ◁ ((appendIso obj (bundleWord L act dir (Γ.edge (Γ.firstLeg dir r)) top) _).hom ≫
        _ ◁ ((appendIso obj (cornerSheet L act r out 1 top) _).hom ≫
          _ ◁ (appendIso obj (bundleWord L act dir (Γ.edge (Γ.secondLeg dir r)) top)
            (cornerSheet L act r out 2 top)).hom))
    ∃ g : ∀ top, 𝟙_ C ⟶ wordObj obj (q top ++ R top),
      (∀ top, IsCups (vertexChord L out) (fun x => pointCup θ S (pointLabel L lab x) ≫
          pointColour S (pointLabel L lab x) ◁
            eqToHom (congrArg (pointColour S) (pointLabel_vertexChord lab out x)).symm)
          (q top ++ R top) (g top)) ∧
        ν.netRowWord e L act dir lab r out ≫ rootRotate (θ := θ) _ _ =
          (g false ≫ (appendIso obj (q false) (R false)).hom ≫ five false ▷ _,
            g true ≫ (appendIso obj (q true) (R true)).hom ≫ five true ▷ _) := by
  intro obj R q five
  obtain ⟨f, hf, h⟩ := ν.exists_isCups_netRowWord e L act dir lab hcup hdir hr hout
  obtain ⟨hB, hT⟩ := isCups_rootRotate hθ (involutive_vertexChord out)
    (pointLabel_vertexChord lab out) (fun _ => rfl) (hf false) (hf true)
  refine ⟨fun top => match top with | false => _ | true => _,
    fun top => match top with | false => hB | true => hT, ?_⟩
  rw [h]
  have key : ∀ {W A Q Q' Y : C} (f : 𝟙_ C ⟶ W) (a : W ⟶ A ⊗ Q) (m : Q ⟶ Q')
      (t : ∀ Q, A ⊗ Q ⟶ Q ⊗ A) (_ : A ◁ m ≫ t Q' = t Q ≫ m ▷ A) (i : Y ≅ Q ⊗ A),
      (f ≫ a ≫ A ◁ m) ≫ t Q' = ((((f ≫ a) ≫ t Q) ≫ i.inv) ≫ i.hom ≫ m ▷ A) :=
    fun f a m t ht i => by simp only [Category.assoc, ht, Iso.inv_hom_id_assoc]
  refine Prod.ext ?_ ?_
  · exact key (f false) _ (five false) (fun Q => (β_ Q _).inv ≫ Q ◁ θ.inv.app _) (by
      rw [BraidedCategory.braiding_inv_naturality_right_assoc, Category.assoc, whisker_exchange])
      (appendIso obj (q false) (R false))
  · exact key (f true) _ (five true) (fun Q => (β_ _ Q).hom ≫ Q ◁ θ.hom.app _) (by
      rw [BraidedCategory.braiding_naturality_right_assoc, Category.assoc, whisker_exchange])
      (appendIso obj (q true) (R true))

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {b : {dir : E → D // Γ.IsBranching dir}} (G : ThickGraph Γ) (hΓ : Γ.IsTrivalent)
  (c : (x : E ⊕ V) → T.SiteBasis Γ x) (k : ∀ e, EdgeChoice b (netBundle L act b.1 T lab) c e)

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- **A splitting vertex of selected curves.** The turned vertex on the old coupon, read in the
junctions, is the combination of the new coupons by the entries of the kernel of the net. -/
theorem turnedVertex_eq_sum_rootFactor (hθ : TensorCat.IsRibbon θ)
    (hev : letI := ν.realMonoidal
      ∀ p, Functor.LaxMonoidal.μ (realFunctor T S) (pointObj T p) (pointObj T (opposite p)) ≫
          (realFunctor T S).map (adjointHom (Modular.cup p)) ≫
            Functor.OplaxMonoidal.η (realFunctor T S) =
        ((e p).hom ⊗ₘ (e (opposite p)).hom) ≫ pointCap θ S p)
    (v : V) {x₀ : VertexVector T b.2 hΓ (configLabel b.1 c) v}
    (hx : localConfig Γ b.1 c v =
      stateConfig Γ b.1 v (vertexState T b.2 hΓ (configLabel b.1 c) v x₀))
    (ho : b.1 (Γ.edge (rootDart b.2 hΓ v)) ≠ rootDart b.2 hΓ v)
    (row : S (k (Γ.edge (Γ.firstLeg b.1 (rootDart b.2 hΓ v)))).1 ⊗
        (S (k (Γ.edge (Γ.secondLeg b.1 (rootDart b.2 hΓ v)))).1 ⊗
          (S (k (Γ.edge (rootDart b.2 hΓ v))).1)ᘁ) ⟶
      G.coupColour (G.alongBranching b.1) (fun e => S (choiceLabel c k e)) v)
    (hrow : ∀ i, G.vertexBasis b.2 hΓ σ (choiceLabel c k) v i = σ.splitCoupon _ _ _ i ≫ row) :
    let r := rootDart b.2 hΓ v
    turnedVertex θ (ν.netRowWord e L act b.1 lab r false)
        (rimEval (pointCap θ S) (pointLabel_joinPoint lab) (cornerWord L act r false 0))
        (rimEval (pointCap θ S) (pointLabel_joinPoint lab) (cornerWord L act r false 1))
        (rimEval (pointCap θ S) (pointLabel_joinPoint lab) (cornerWord L act r false 2))
        (η_ (S (configLabel b.1 c (Γ.edge r))) (S (configLabel b.1 c (Γ.edge r)))ᘁ ≫
          σ.split _ _ _ x₀ ▷ _) ≫
      (ν.legEnd e (bundleWord L act b.1 (Γ.edge (Γ.firstLeg b.1 r))) (k _).2 ⊗ₘ
        (ν.legEnd e (bundleWord L act b.1 (Γ.edge (Γ.secondLeg b.1 r))) (k _).2 ⊗ₘ
          ν.rootEnd e (pointLabel_joinPoint lab) (bundleWord L act b.1 (Γ.edge r)) (k _).2)) ≫
        row =
      ∑ l, (rootFactor Γ b v (netKernels L act lab B b) l (localConfig Γ b.1 c v)
          (fun d => (k (Γ.edge d)).junction) * weightRatio b c v l) •
        G.vertexCoupon b.2 hΓ σ (choiceLabel c k) v l := by
  intro r
  rw [← Category.assoc, ← ν.splitBend_netFamily e L act b.1 lab hθ hev r x₀
    (k _).2 (k _).2 (k _).2]
  refine Eq.trans (Category.assoc _ _ _) ?_
  exact splitBend_eq_sum_rootFactor G hΓ σ c (netKernels L act lab B b) k v hx ho
    (netFamily L act b.1 lab B r false) (if_neg ho) row hrow

end LatticeConjectures.Skein
