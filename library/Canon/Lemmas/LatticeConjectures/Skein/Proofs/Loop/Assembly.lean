/-
A loop beside a state, from its resolution into coupons.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Assembly.Main
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.VertexKernel

/-!
# The loop operator from the resolved loop

Let a graph with value `z` be resolved into graphs of coupons, one for each choice of junctions
on the edges beside the labels of an admissible configuration, and let the coupon of each vertex
be the combination of the coupons of local configurations with the entries of the kernel of the
net and the ratio of the fusion weights. Then `z` is the column of the loop operator at the
configuration, applied to the states.

## Main definitions

* `LatticeConjectures.Skein.ThickGraph.couponGraph`: the ribbon graph of given coupons.

## Main results

* `LatticeConjectures.Skein.ThickGraph.couponGraph_vertexCoupon`: the coupons of a configuration
  give its state.
* `LatticeConjectures.Skein.eq_sum_loopOp_stateValue`: the loop operator from the resolution.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB FusionTheory RibbonGraphB RibbonSkein Set
open scoped ContDiff Manifold

noncomputable section

namespace LatticeConjectures.Skein

universe u v w

variable {M D : Type u} [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D] {V E F : Type*}
  [Fintype V] [DecidableEq V] [Fintype E] {Γ : CombinatorialMapB D V E F}
  {T : FusionTheory M} {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C}
  {Em : Type*} [NormedAddCommGroup Em] [NormedSpace ℝ Em] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Em H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  [IsManifold I ∞ Y] {o : Manifold.Orientation I Y} {χ : ℝ × ℝ × ℝ → Y} {N : Set (ℝ × ℝ × ℝ)}

/-- The ribbon graph of the thickened graph with given colours and coupons. -/
def ThickGraph.couponGraph (G : ThickGraph Γ) (hΓ : Γ.IsTrivalent) (hχ : IsSpaceChart o χ N)
    (hN : G.core ⊆ N) (up : E → Bool) (col : E → C)
    (φ : ∀ v, 𝟙_ C ⟶ G.coupColour up col v) : InManifold C o :=
  looseGraph (S := G.stateShape hΓ up col φ) hχ (G.stateShape_isLoose hΓ _ _ _)
    ((G.shapePoints_subset_core hΓ _ _ _).trans hN)

omit [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] in
/-- The labels of a configuration are those it shows at the ends of the edges. -/
theorem configLabel_eq_of_localConfig {dir : E → D} (hb : Γ.IsBranching dir) {col : E → M}
    {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (h : ∀ d, (localConfig Γ dir c (Γ.vert d)).1 ⟨d, rfl⟩ = col (Γ.edge d)) :
    ThickGraph.configLabel dir c = col := by
  funext e
  have he := h (dir e)
  rw [show (localConfig Γ dir c (Γ.vert (dir e))).1 ⟨dir e, rfl⟩ =
    T.dartLabel Γ c (dir (Γ.edge (dir e))) from rfl, hb.1 e] at he
  exact he

/-- The coupons of a configuration give its state. -/
theorem ThickGraph.couponGraph_vertexCoupon (G : ThickGraph Γ) {dir : E → D}
    (hb : Γ.IsBranching dir) (hΓ : Γ.IsTrivalent) (σ : Splittings B θ S)
    (hχ : IsSpaceChart o χ N) (hN : G.core ⊆ N) {col : E → M}
    {c : (x : E ⊕ V) → T.SiteBasis Γ x} (h : ThickGraph.configLabel dir c = col) :
    G.couponGraph hΓ hχ hN (G.alongBranching dir) (fun e => S (col e))
      (fun v => G.vertexCoupon hb hΓ σ col v (localConfig Γ dir c v)) =
      G.stateOf hb hΓ σ hχ hN c := by
  subst h
  rfl

variable [DecidableEq E] {b : {dir : E → D // Γ.IsBranching dir}}

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- A configuration with a non-zero factor at a vertex is admissible there. -/
theorem isAdmissibleAt_of_rootFactor_ne_zero (hΓ : Γ.IsTrivalent) {X : E → T.Obj}
    {K : BundleKernels Γ b X} {c : (x : E ⊕ V) → T.SiteBasis Γ x} {v : V}
    {ℓ : T.LocalConfig Γ v} {J : ∀ d, Junction T (X (Γ.edge d))}
    (h : rootFactor Γ b v K (localConfig Γ b.1 c v) ℓ J ≠ 0) :
    T.IsAdmissibleAt Γ b.1 c v := by
  obtain ⟨r, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨y', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨y, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (isAdmissibleAt_iff_exists_stateConfig b.2 hΓ c v).2
    ⟨y', (ite_ne_right_iff.1 h).1.1.symm⟩

variable {Z : Type*} [AddCommGroup Z] [Module ℂ Z] {P : Type*} [DecidableEq P]

/-- **The loop operator from the resolution.** Let `z` be the sum over junctions on the edges
beside the labels of the admissible configuration `c` of the values at graphs of coupons, each
coupon the combination of the coupons of local configurations with the entries of the kernel of
the net of the plaquette and the ratio of the fusion weights. If the values at the graphs of
coupons are multilinear, then `z` is the column of the loop operator at `c` applied to the
states. -/
theorem eq_sum_loopOp_stateValue (L : PlaquetteCurves Γ P) {p : P} {s : M}
    (hbridge : (L.loopOp T B b p s).toLinearMap * Modular.admissibleProjection T b =
      (Modular.fusionScale T b).conjAlgEquiv ℂ
        (Modular.netOperator L (fun q => decide (q = p)) (fun _ => s) B b).toLinearMap)
    {G : ThickGraph Γ} (σ : Splittings B θ S)
    {c : (x : E ⊕ V) → T.SiteBasis Γ x} (hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v)
    {f : InManifold C spaceManifoldOrientation → Z}
    (hmulti : ∀ col : E → C, ∃ Φ : MultilinearMap ℂ
      (fun v => 𝟙_ C ⟶ G.coupColour (G.alongBranching b.1) col v) Z,
      ∀ φ, f (G.couponGraph L.trivalent isSpaceChart_id (subset_univ _) _ col φ) = Φ φ)
    (ψ : ∀ k : ∀ e, EdgeChoice b
        (Modular.netBundle L (fun q => decide (q = p)) b.1 T fun _ => s) c e,
      ∀ v, 𝟙_ C ⟶ G.coupColour (G.alongBranching b.1) (fun e => S (k e).1) v)
    {z : Z}
    (hz : z = ∑ k, f (G.couponGraph L.trivalent isSpaceChart_id (subset_univ _) _ _ (ψ k)))
    (hψ : ∀ k v, ψ k v = ∑ ℓ,
      (rootFactor Γ b v (Modular.netKernels L (fun q => decide (q = p)) (fun _ => s) B b) ℓ
          (localConfig Γ b.1 c v) (fun d => (k (Γ.edge d)).junction) * weightRatio b c v ℓ) •
        G.vertexCoupon b.2 L.trivalent σ (choiceLabel c k) v ℓ) :
    z = ∑ c', L.loopOp T B b p s (EuclideanSpace.single c 1) c' •
      stateValue T b (spaceState G b L σ) f c' := by
  classical
  refine eq_sum_smul_of_scale c L.trivalent
    (Modular.netKernels L (fun q => decide (q = p)) (fun _ => s) B b)
    (weightRatio b c) _
    (loopOp_single_apply_of_bridge (c := c) hbridge hc) _
    (fun k ℓ => f (G.couponGraph L.trivalent isSpaceChart_id (subset_univ _) _ _
      fun v => G.vertexCoupon b.2 L.trivalent σ (choiceLabel c k) v (ℓ v))) _ hz (fun k => ?_)
    fun k c' h => ?_
  · obtain ⟨Φ, hΦ⟩ := hmulti fun e => S (k e).1
    simp only [hΦ, funext (hψ k), Φ.map_sum, Φ.map_smul_univ]
  · have hlab := fun d => (labels_of_prod_rootFactor_ne_zero L.trivalent _
      (j := fun e => (k e).junction) h d).1
    dsimp only
    rw [G.couponGraph_vertexCoupon b.2 L.trivalent σ isSpaceChart_id (subset_univ _)
      (configLabel_eq_of_localConfig b.2 hlab), stateValue, if_pos fun v =>
        isAdmissibleAt_of_rootFactor_ne_zero L.trivalent
          (Finset.prod_ne_zero_iff.1 h v (Finset.mem_univ v))]
    rfl

end LatticeConjectures.Skein
