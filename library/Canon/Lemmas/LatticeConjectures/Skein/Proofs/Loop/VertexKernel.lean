/-
The bent family of a vertex, read in junctions, as a combination of the coupons of the vertex.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.NetColumn
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.StateGraphs
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Bend
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.Product

/-!
# The coupons of a vertex with the entries of its kernel

Let junctions be chosen on the edges beside the old labels of a configuration. Then the bent
family at the root of a vertex, on the old vector of the vertex and read in the three junctions,
is the combination of the coupons of the new local configurations with the entries of the kernel
and, at a fusion vertex, the ratio of the weights: the hypothesis of the column of a network.

## Main results

* `LatticeConjectures.Skein.sum_rootFactor_smul_vertexCoupon`: the combination by its kernel.
* `LatticeConjectures.Skein.splitBend_eq_sum_rootFactor`,
  `LatticeConjectures.Skein.fusionBend_eq_sum_rootFactor`: the bent families as combinations.
* `LatticeConjectures.Skein.vertexBasis_eq_fusionCoupon`: the basis at a fusion root.
-/

open CategoryTheory MonoidalCategory Limits CombinatorialMapB FusionTheory

noncomputable section

namespace LatticeConjectures.Skein

universe u v w

open ThickGraph

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {T : FusionTheory M}
  {b : {dir : E → D // Γ.IsBranching dir}} {X : E → T.Obj}

/-- The entry of a kernel at three junctions between given labels and a new vector. -/
theorem kernelEntry_pairCopy {Zr Z₁ Z₂ : T.Obj} (K : VertexKernel T Zr Z₁ Z₂) {a b c a' b' u : M}
    (ψ : T.V a b c) (jr : (Zr ⊗ simpleObj T c).carrier u) (j₁ : (Z₁ ⊗ simpleObj T a).carrier a')
    (j₂ : (Z₂ ⊗ simpleObj T b).carrier b') (i : T.V a' b' u) :
    kernelEntry K ⟨a, b, c, ψ⟩
        (⟨a', b', u, i⟩, ⟨u, c, jr⟩, ⟨a', a, j₁⟩, ⟨b', b, j₂⟩) =
      K a b c ψ u jr (pairCopy j₁ j₂ i) :=
  kernelEntry_kernelTarget K (y := ⟨a, b, c, ψ⟩) ⟨u, jr, pairCopy j₁ j₂ i⟩

variable {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C} (G : ThickGraph Γ) (hΓ : Γ.IsTrivalent)
  (σ : Splittings B θ S) (c : (x : E ⊕ V) → T.SiteBasis Γ x) (K : BundleKernels Γ b X)
  (k : ∀ e, EdgeChoice b X c e)

/-- The labels of the edges after the junctions of a choice. -/
abbrev choiceLabel (e : E) : M := (k e).1

variable (b) in
/-- The factor of a new local configuration against the old one. -/
def weightRatio (v : V) (l : T.LocalConfig Γ v) : ℂ :=
  ((Modular.localFusionWeight T b v (localConfig Γ b.1 c v) /
    Modular.localFusionWeight T b v l : ℝ) : ℂ)

omit [Fintype E] [DecidableEq E] [Fintype V] in
/-- **The new coupons of a vertex weighted by the entries of its kernel.** -/
theorem sum_rootFactor_smul_vertexCoupon (μ : ∀ v, T.LocalConfig Γ v → ℂ) (v : V)
    {x₀ : VertexVector T b.2 hΓ (configLabel b.1 c) v}
    (hx : localConfig Γ b.1 c v =
      stateConfig Γ b.1 v (vertexState T b.2 hΓ (configLabel b.1 c) v x₀)) :
    ∑ l, (rootFactor Γ b v K l (localConfig Γ b.1 c v) (fun d => (k (Γ.edge d)).junction) *
        μ v l) • G.vertexCoupon b.2 hΓ σ (choiceLabel c k) v l =
      ∑ i, (K (rootDart b.2 hΓ v) _ _ _ x₀ _ (k _).2 (pairCopy (k _).2 (k _).2 i) *
          μ v (stateConfig Γ b.1 v (vertexState T b.2 hΓ (choiceLabel c k) v i))) •
        G.vertexBasis b.2 hΓ σ (choiceLabel c k) v i := by
  obtain ⟨hrv, hr⟩ := rootDart_spec b.2 hΓ v
  have hR : ∀ i, rootFactor Γ b v K
        (stateConfig Γ b.1 v (vertexState T b.2 hΓ (choiceLabel c k) v i))
        (localConfig Γ b.1 c v) (fun d => (k (Γ.edge d)).junction) =
      K (rootDart b.2 hΓ v) _ _ _ x₀ _ (k _).2 (pairCopy (k _).2 (k _).2 i) := fun i => by
    rw [rootFactor_eq (Z := fun d => X (Γ.edge d)) hΓ hrv hr,
      Fintype.sum_eq_single (vertexState T b.2 hΓ (choiceLabel c k) v i),
      Fintype.sum_eq_single (vertexState T b.2 hΓ (configLabel b.1 c) v x₀), if_pos ⟨rfl, hx.symm⟩]
    · exact kernelEntry_pairCopy _ x₀ _ _ _ i
    · exact fun y hy => if_neg fun h => hy (stateConfig_injective b.2 hΓ v (h.2.trans hx))
    · exact fun y hy => Finset.sum_eq_zero fun z _ => if_neg fun h =>
        hy (stateConfig_injective b.2 hΓ v h.1)
  simp only [vertexCoupon, Finset.smul_sum, smul_ite, smul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), hR]

omit [Fintype E] [DecidableEq E] [Fintype V] in
/-- The factor between two vectors at a vertex. -/
theorem weightRatio_vertexState (v : V) {x₀ : VertexVector T b.2 hΓ (configLabel b.1 c) v}
    (hx : localConfig Γ b.1 c v =
      stateConfig Γ b.1 v (vertexState T b.2 hΓ (configLabel b.1 c) v x₀))
    (i : VertexVector T b.2 hΓ (choiceLabel c k) v) :
    weightRatio b c v (stateConfig Γ b.1 v (vertexState T b.2 hΓ (choiceLabel c k) v i)) =
      if b.1 (Γ.edge (rootDart b.2 hΓ v)) = rootDart b.2 hΓ v then
        fusionWeight T (configLabel b.1 c (Γ.edge (Γ.firstLeg b.1 (rootDart b.2 hΓ v))))
            (configLabel b.1 c (Γ.edge (Γ.secondLeg b.1 (rootDart b.2 hΓ v))))
            (configLabel b.1 c (Γ.edge (rootDart b.2 hΓ v))) /
          fusionWeight T (k (Γ.edge (Γ.firstLeg b.1 (rootDart b.2 hΓ v)))).1
            (k (Γ.edge (Γ.secondLeg b.1 (rootDart b.2 hΓ v)))).1
            (k (Γ.edge (rootDart b.2 hΓ v))).1
      else 1 := by
  obtain ⟨hrv, hr⟩ := rootDart_spec b.2 hΓ v
  rw [weightRatio, hx, Modular.localFusionWeight_stateConfig T b hΓ hrv hr,
    Modular.localFusionWeight_stateConfig T b hΓ hrv hr, Modular.rootWeight, Modular.rootWeight]
  split_ifs
  · simp [fusionWeight, Modular.fusionVertexWeight]
  · simp

omit [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V] in
/-- Where the drawing starts at the root of a fusion vertex, the basis there consists of its
coupons. -/
theorem vertexBasis_eq_fusionCoupon (col : E → M) (v : V) (hbase : G.base v = rootDart b.2 hΓ v)
    (ho : b.1 (Γ.edge (rootDart b.2 hΓ v)) = rootDart b.2 hΓ v)
    (h : (S (col (Γ.edge (Γ.secondLeg b.1 (rootDart b.2 hΓ v)))))ᘁ ⊗
        ((S (col (Γ.edge (Γ.firstLeg b.1 (rootDart b.2 hΓ v)))))ᘁ ⊗
          S (col (Γ.edge (rootDart b.2 hΓ v)))) =
      G.coupColour (G.alongBranching b.1) (fun e => S (col e)) v)
    (i : VertexVector T b.2 hΓ col v) :
    G.vertexBasis b.2 hΓ σ col v i = σ.fusionCoupon _ _ _ i ≫ eqToHom h := by
  simp [vertexBasis, rootBasis, ho, legRowTo, hbase, Linear.homCongr_apply]

variable [HasFiniteBiproducts C]

omit [Fintype E] [DecidableEq E] [Fintype V] in
/-- **A splitting vertex.** The bent family on the old vector, read in the junctions and turned
to the row of the coupon, is the combination of the new coupons by the entries of the kernel. -/
theorem splitBend_eq_sum_rootFactor (v : V)
    {x₀ : VertexVector T b.2 hΓ (configLabel b.1 c) v}
    (hx : localConfig Γ b.1 c v =
      stateConfig Γ b.1 v (vertexState T b.2 hΓ (configLabel b.1 c) v x₀))
    (ho : b.1 (Γ.edge (rootDart b.2 hΓ v)) ≠ rootDart b.2 hΓ v)
    (ν : SplitFamily (X (Γ.edge (rootDart b.2 hΓ v)))
      (X (Γ.edge (Γ.firstLeg b.1 (rootDart b.2 hΓ v))))
      (X (Γ.edge (Γ.secondLeg b.1 (rootDart b.2 hΓ v)))))
    (hK : K (rootDart b.2 hΓ v) = ν.kernel)
    (row : S (k (Γ.edge (Γ.firstLeg b.1 (rootDart b.2 hΓ v)))).1 ⊗
        (S (k (Γ.edge (Γ.secondLeg b.1 (rootDart b.2 hΓ v)))).1 ⊗
          (S (k (Γ.edge (rootDart b.2 hΓ v))).1)ᘁ) ⟶
      G.coupColour (G.alongBranching b.1) (fun e => S (choiceLabel c k e)) v)
    (hrow : ∀ i, G.vertexBasis b.2 hΓ σ (choiceLabel c k) v i = σ.splitCoupon _ _ _ i ≫ row) :
    splitBend (realMap S (X _ ◁ splitting x₀ ≫ ν.app (simpleObj T _) (simpleObj T _)) ≫
        σ.realSplit (X _ ⊗ simpleObj T _) (X _ ⊗ simpleObj T _)) ≫
      (realProj S (k _).2 ⊗ₘ (realProj S (k _).2 ⊗ₘ (realIncl S (k _).2)ᘁ)) ≫ row =
      ∑ l, (rootFactor Γ b v K l (localConfig Γ b.1 c v) (fun d => (k (Γ.edge d)).junction) *
        weightRatio b c v l) • G.vertexCoupon b.2 hΓ σ (choiceLabel c k) v l := by
  rw [sum_rootFactor_smul_vertexCoupon G hΓ σ c K k _ v hx, ← Category.assoc]
  refine (congrArg (· ≫ row)
    (σ.splitBend_kernel x₀ (k _).2 (k _).2 (k _).2 ν)).trans ?_
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Linear.smul_comp, hrow, weightRatio_vertexState hΓ c k v hx, if_neg ho, mul_one, hK]

omit [Fintype E] [DecidableEq E] [Fintype V] in
/-- **A fusion vertex.** The bent weighted family on the old vector, read in the junctions and
turned to the row of the coupon, is the combination of the new coupons by the entries of the
kernel and the ratio of the weights. -/
theorem fusionBend_eq_sum_rootFactor (v : V)
    {x₀ : VertexVector T b.2 hΓ (configLabel b.1 c) v}
    (hx : localConfig Γ b.1 c v =
      stateConfig Γ b.1 v (vertexState T b.2 hΓ (configLabel b.1 c) v x₀))
    (ho : b.1 (Γ.edge (rootDart b.2 hΓ v)) = rootDart b.2 hΓ v)
    (ν : FuseFamily (X (Γ.edge (rootDart b.2 hΓ v)))
      (X (Γ.edge (Γ.firstLeg b.1 (rootDart b.2 hΓ v))))
      (X (Γ.edge (Γ.secondLeg b.1 (rootDart b.2 hΓ v)))))
    (hK : K (rootDart b.2 hΓ v) = ν.kernel)
    (row : (S (k (Γ.edge (Γ.secondLeg b.1 (rootDart b.2 hΓ v)))).1)ᘁ ⊗
        ((S (k (Γ.edge (Γ.firstLeg b.1 (rootDart b.2 hΓ v)))).1)ᘁ ⊗
          S (k (Γ.edge (rootDart b.2 hΓ v))).1) ⟶
      G.coupColour (G.alongBranching b.1) (fun e => S (choiceLabel c k e)) v)
    (hrow : ∀ i, G.vertexBasis b.2 hΓ σ (choiceLabel c k) v i = σ.fusionCoupon _ _ _ i ≫ row) :
    fusionBend θ (fusionWeight T
          (configLabel b.1 c (Γ.edge (Γ.firstLeg b.1 (rootDart b.2 hΓ v))))
          (configLabel b.1 c (Γ.edge (Γ.secondLeg b.1 (rootDart b.2 hΓ v))))
          (configLabel b.1 c (Γ.edge (rootDart b.2 hΓ v))) •
        (σ.realFuse (X _ ⊗ simpleObj T _) (X _ ⊗ simpleObj T _) ≫
          realMap S (ν.app (simpleObj T _) (simpleObj T _) ≫ X _ ◁ adjointHom (splitting x₀)))) ≫
      ((realIncl S (k _).2)ᘁ ⊗ₘ ((realIncl S (k _).2)ᘁ ⊗ₘ realProj S (k _).2)) ≫ row =
      ∑ l, (rootFactor Γ b v K l (localConfig Γ b.1 c v) (fun d => (k (Γ.edge d)).junction) *
        weightRatio b c v l) • G.vertexCoupon b.2 hΓ σ (choiceLabel c k) v l := by
  rw [sum_rootFactor_smul_vertexCoupon G hΓ σ c K k _ v hx, ← Category.assoc]
  refine (congrArg (· ≫ row)
    (σ.fusionBend_kernel x₀ (k _).2 (k _).2 (k _).2 ν)).trans ?_
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Linear.smul_comp, hrow, weightRatio_vertexState hΓ c k v hx, if_pos ho, hK]
  exact congrArg (· • _) (mul_comm _ _)

end LatticeConjectures.Skein
