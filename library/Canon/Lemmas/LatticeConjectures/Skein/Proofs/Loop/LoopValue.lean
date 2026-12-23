/-
A loop round a slab beside a state, evaluated.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.Resolution
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.MirrorResolution
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.VertexResolution
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Caps
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.Bridge

/-!
# A loop beside a state evaluated

In a premodular category with coordinates an invariant of a collar body takes on a loop round a
slab beside the state of an admissible configuration the value of the column of the loop
operator: the moved loop resolves at the edges into junctions and at the vertices into the
entries of the kernel of the net.

## Main results

* `LatticeConjectures.Skein.exists_resolution_movedRing`: the moved loop beside a state as
  coupons with the entries of the kernel.
* `LatticeConjectures.Skein.map_unionGraph_slabRing_eq_loopColumn`: the value of the loop.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB FusionTheory RibbonGraphB RibbonSkein Set
open RibbonDiagramB
open scoped ContDiff Manifold

noncomputable section

namespace LatticeConjectures.Skein

universe u v w

variable {M D : Type u} [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D] {V E F : Type*}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}
  {T : FusionTheory M} {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C} {P : Type*}
  [DecidableEq P]
  {b : {dir : E → D // Γ.IsBranching dir}}

/-- **The moved loop beside a state resolved into coupons**, with the entries of the kernel of the
net of the loop. -/
theorem exists_resolution_movedRing (hC : TensorCat.IsPremodular ℂ θ)
    (hS : B.IsCoordinatesOf θ S) (L : PlaquetteCurves Γ P) {p : P} {s : M} {G : ThickGraph Γ}
    (σ : Splittings B θ S) (htail : G.tail = b.1)
    (hbase : ∀ v, G.base v = ThickGraph.rootDart b.2 L.trivalent v)
    {f : InManifold C spaceManifoldOrientation → ℂ}
    (hf : IsRegionInvariant ℂ θ G.collarBody f)
    {c : (x : E ⊕ V) → T.SiteBasis Γ x} (hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v)
    {T' : InManifold C spaceManifoldOrientation}
    (hT' : IsSpaceShape G.core T'
      (unionShape (G.configShape b.2 L.trivalent σ c) (G.movedRing L (S s) true p 1))) :
    ∃ ψ : ∀ k : ∀ e, EdgeChoice b
        (Modular.netBundle L (fun q => decide (q = p)) b.1 T fun _ => s) c e,
        ∀ v, 𝟙_ C ⟶ G.coupColour (G.alongBranching b.1) (fun e => S (k e).1) v,
      f T' = ∑ k, f (G.couponGraph L.trivalent isSpaceChart_id (subset_univ _) _ _ (ψ k)) ∧
        ∀ k v, ψ k v = ∑ ℓ, (rootFactor Γ b v
            (Modular.netKernels L (fun q => decide (q = p)) (fun _ => s) B b) ℓ
            (localConfig Γ b.1 c v) (fun d => (k (Γ.edge d)).junction) *
              weightRatio b c v ℓ) •
          G.vertexCoupon b.2 L.trivalent σ (choiceLabel c k) v ℓ := by
  classical
  have := hasFiniteBiproducts_of_isPremodular hC
  obtain ⟨ν⟩ := σ.exists_vacuum (Coordinates.nonempty_vacuum_iso hS)
  obtain ⟨pe, hcup, hev⟩ := ν.exists_pointIso
  have htop : (73 / 64 : ℝ) ∈ Ioo (61 / 64 : ℝ) (5 / 4) := by norm_num
  choose K hK hKtop using fun v => G.exists_topProfile (L := L) (p := p) (v := v) htop
  have hK' : ∀ v, 17 / 16 < (K v).upright 1 := fun v => by rw [hK]; norm_num
  have hv : ∀ v, ∃ φ₀ : 𝟙_ C ⟶ obj (G.topRow L p v (S s) true (G.alongBranching b.1)
      fun e => S (T.dartLabel Γ c (b.1 e))),
      (∃ Λ₀ : Diagram (boundary (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit :
          FreeMonoidalCategory (C × Bool)))
          (boundary (G.topRow L p v (S s) true (G.alongBranching b.1)
            fun e => S (T.dartLabel Γ c (b.1 e)))),
        Λ₀.figure.map ((K v).stackBox G v) =
            G.lowLayer L p (S s) true (G.alongBranching b.1)
                (fun e => S (T.dartLabel Γ c (b.1 e)))
                (fun w => G.vertexCoupon b.2 L.trivalent σ (ThickGraph.configLabel b.1 c) w
                  (localConfig Γ b.1 c w)) v ⊔
              G.crossLayer L p (S s) true (G.alongBranching b.1)
                (fun e => S (T.dartLabel Γ c (b.1 e))) v ⊔
              G.topLayer L (73 / 64) p (S s) true (G.alongBranching b.1)
                (fun e => S (T.dartLabel Γ c (b.1 e))) v ∧
          Λ₀.presentedVal hC.2 (isCentred_boundary _) (isCentred_boundary _) =
            (rowEval _).hom ≫ ((λ_ (𝟙_ C)).hom ≫ φ₀) ≫ (rowEval _).inv) ∧
      ∀ (k : ∀ e, EdgeChoice b
          (Modular.netBundle L (fun q => decide (q = p)) b.1 T fun _ => s) c e),
        ((φ₀ ≫ (rowTransport (ThickGraph.ends_topRow_eq_windows
            (line := fun e j => (G.lineAt L p e j).1)
            (fun i => ⟨(G.lineAt L p _).symm ⟨i, rfl⟩, by rw [Equiv.apply_symm_apply]⟩)
            (fun e j => (G.lineAt L p e j).2) (fun e => ThickGraph.strictAnti_bandU e)
            (fun _ _ => rfl))).hom) ≫
          G.windowEnds (G.bandColour L p (S s) true (G.alongBranching b.1)
              fun e => S (T.dartLabel Γ c (b.1 e)))
            (G.alongBranching b.1) (fun e => S (k e).1)
            (G.endMap (G.bandColour L p (S s) true (G.alongBranching b.1)
                fun e => S (T.dartLabel Γ c (b.1 e)))
              (G.alongBranching b.1) (fun e => S (k e).1)
              (G.choiceTail S L p s htail ν pe k) (G.choiceHead S L p s htail ν pe k)) v) ≫
          eqToHom (G.obj_vertexRow (G.alongBranching b.1) (fun e => S (k e).1) v) =
        ∑ l, (rootFactor Γ b v
            (Modular.netKernels L (fun q => decide (q = p)) (fun _ => s) B b)
            l (localConfig Γ b.1 c v) (fun d => (k (Γ.edge d)).junction) *
          weightRatio b c v l) • G.vertexCoupon b.2 L.trivalent σ (choiceLabel c k) v l := by
    intro v
    by_cases ho : b.1 (Γ.edge (ThickGraph.rootDart b.2 L.trivalent v)) =
        ThickGraph.rootDart b.2 L.trivalent v
    · obtain ⟨φ₀, ⟨Λ, hfig, hval⟩, hψ⟩ := G.exists_mirrorResolution (S := S) (L := L) (p := p)
        (s := s) (htail := htail) ν pe hC.2 L.trivalent hcup (K v) (hK' v) (hKtop v) (hbase v) ho
        (hc v)
      exact ⟨φ₀, ⟨Λ, by rw [← hK v]; exact hfig, hval _ _⟩, hψ⟩
    · obtain ⟨φ₀, ⟨Λ, hfig, hval⟩, hψ⟩ := G.exists_vertexResolution_incoming ν pe hC.2 hcup hev s
        htail (hbase v) ho (hc v) (K v) (hK' v) (hKtop v)
      refine ⟨φ₀, ⟨Λ, by rw [← hK v]; exact hfig, hval _ _⟩, fun k => ?_⟩
      exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans (hψ k _)
  choose φ₀ hφ₀ hψ using hv
  exact ⟨_, hf.map_movedRing_eq_sum_choices ν pe hC.2
    (ThickGraph.core_subset_bodyAt (by constructor <;> norm_num)) L.trivalent htail
    (top := 73 / 64) (by norm_num) (by norm_num) hK hKtop φ₀ hφ₀ hT', fun k v => hψ v k⟩

omit [DecidableEq P] in
/-- **A loop beside a state is the column of the loop operator.** -/
theorem map_unionGraph_slabRing_eq_loopColumn (hC : TensorCat.IsPremodular ℂ θ)
    (hS : B.IsCoordinatesOf θ S) (L : PlaquetteCurves Γ P) {p : P} {s : M} {G : ThickGraph Γ}
    (σ : Splittings B θ S) (htail : G.tail = b.1)
    (hbase : ∀ v, G.base v = ThickGraph.rootDart b.2 L.trivalent v)
    {f : InManifold C spaceManifoldOrientation → ℂ}
    (hf : IsRegionInvariant ℂ θ G.collarBody f)
    {c : (x : E ⊕ V) → T.SiteBasis Γ x} (hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v)
    {R : InManifold C spaceManifoldOrientation}
    (hR : R.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (G.slabTube L p)
      (shapeFigure (slabRing (S s) true 2 0))) :
    f (unionGraph (spaceState G b L σ c) R) =
      ∑ c', L.loopOp T B b p s (EuclideanSpace.single c 1) c' •
        stateValue T b (spaceState G b L σ) f c' := by
  classical
  exact map_unionGraph_slabRing_eq_sum_loopOp L (p := p) (s := s) (G := G) (S := S) (B := B)
    (b := b)
    (c := c) (f := f)
    (Modular.loopOp_mul_admissibleProjection_eq (L := L) (T := T) (B := B) (b := b) L.trivalent p s)
    hC.2 σ hf hc
    (fun _ hT' => exists_resolution_movedRing hC hS L σ htail hbase hf hc hT') hR

end LatticeConjectures.Skein
