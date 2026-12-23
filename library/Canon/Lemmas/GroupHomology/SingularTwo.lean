/-
The second singular homology of a space and the second homology of its fundamental group.
-/
import Canon.AlgebraicTopology.SingularChain
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.FundamentalGroup.HomeomorphAut
import Canon.Lemmas.GroupHomology.CommutatorClass
import Canon.Lemmas.GroupHomology.Conjugation
import Canon.Lemmas.SingularHomology.PathChain

/-!
# Singular two-cycles as two-cycles of the fundamental group

A labelling of the singular one-simplices of a space by elements of a group `G`, multiplicative on
the edges of every singular triangle, sends a singular triangle to the pair of the labels of its
second and first edge.  This is a map of chains, so a singular two-cycle has a class in the second
homology of `G` with trivial integral coefficients, zero on boundaries.

For the labelling of a path-connected space by the classes of loops closed up along chosen paths
from the base point this is the natural map from the second singular homology to the second
homology of the fundamental group.  It is onto (Hopf) and commutes with continuous maps.

Route: the fundamental groupoid of Mathlib multiplies in the order opposite to concatenation, so
the later edge of a triangle comes first in the pair.

## Main definitions

* `groupHomology.IsEdgeLabel e`: `e` is multiplicative on singular triangles.
* `groupHomology.singularClass e he`: the class of a singular two-cycle.
* `FundamentalGroup.edgeLabel p`: the labelling by loops closed up along the paths `p`.

## Main results

* `groupHomology.singularClass_eq_of_conj`: labels differing by a family at the vertices give
  equal classes.
* `groupHomology.singularClass_boundary`: boundaries have class zero.
* `FundamentalGroup.singularClass_edgeLabel_surjective`: the map is onto.
* `FundamentalGroup.map_singularClass_concatLabel`: naturality.
-/

open CategoryTheory Simplicial AlgebraicTopology Finsupp

noncomputable section

namespace groupHomology

variable {X : Type} [TopologicalSpace X] {G : Type} [Group G]

/-- The singular simplicial set. -/
private abbrev Sing (X : Type) [TopologicalSpace X] : SSet.{0} :=
  TopCat.toSSet.obj (TopCat.of X)

/-- A labelling of singular one-simplices is an edge labelling when on every singular triangle
the label of the long edge is the product of the labels of the other two, the later one first. -/
def IsEdgeLabel (e : (Sing X) _⦋1⦌ → G) : Prop :=
  ∀ τ : (Sing X) _⦋2⦌, e ((Sing X).δ 1 τ) = e ((Sing X).δ 0 τ) * e ((Sing X).δ 2 τ)

/-- The pair of labels of a singular triangle. -/
def singularBarPair (e : (Sing X) _⦋1⦌ → G) (τ : (Sing X) _⦋2⦌) : G × G :=
  (e ((Sing X).δ 0 τ), e ((Sing X).δ 2 τ))

/-- The two-chain of the group of a singular two-chain. -/
def barChain (e : (Sing X) _⦋1⦌ → G) : singularChain X 2 →ₗ[ℤ] (G × G →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (singularBarPair e)

omit [Group G] in
/-- The labelled chain of one triangle. -/
@[simp]
theorem barChain_single (e : (Sing X) _⦋1⦌ → G) (τ : (Sing X) _⦋2⦌) (n : ℤ) :
    barChain e (single τ n) = single (e ((Sing X).δ 0 τ), e ((Sing X).δ 2 τ)) n :=
  mapDomain_single

/-- The boundary of a triangle. -/
theorem singularChainBoundary_two_single (τ : (Sing X) _⦋2⦌) (n : ℤ) :
    singularChainBoundary X 2 (single τ n) =
      single ((Sing X).δ 0 τ) n - single ((Sing X).δ 1 τ) n + single ((Sing X).δ 2 τ) n := by
  simp [singularChainBoundary, Fin.sum_univ_three, sub_eq_add_neg]

/-- The boundary of a tetrahedron. -/
theorem singularChainBoundary_three_single (θ : (Sing X) _⦋3⦌) (n : ℤ) :
    singularChainBoundary X 3 (single θ n) =
      single ((Sing X).δ 0 θ) n - single ((Sing X).δ 1 θ) n + single ((Sing X).δ 2 θ) n -
        single ((Sing X).δ 3 θ) n := by
  simp [singularChainBoundary, Fin.sum_univ_four, sub_eq_add_neg, pow_succ]

variable {e : (Sing X) _⦋1⦌ → G}

/-- The chain map in degree two and one. -/
theorem d₂₁_barChain (he : IsEdgeLabel e) (c : singularChain X 2) :
    d₂₁ (Rep.trivial ℤ G ℤ) (barChain e c) = mapDomain e (singularChainBoundary X 2 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [mapDomain_add, ← hu, ← hv]
  | single τ n =>
    rw [barChain_single, singularChainBoundary_two_single]
    erw [d₂₁_single_trivial]
    simp [mapDomain_add, mapDomain_sub, he τ]
    abel

/-- A cycle is labelled to a cycle. -/
theorem barChain_mem_cycles₂ (he : IsEdgeLabel e) {c : singularChain X 2}
    (hc : singularChainBoundary X 2 c = 0) : barChain e c ∈ cycles₂ (Rep.trivial ℤ G ℤ) := by
  show d₂₁ (Rep.trivial ℤ G ℤ) (barChain e c) = 0
  rw [d₂₁_barChain he, hc, mapDomain_zero]

/-- The two-cycle of the group of a singular two-cycle. -/
def barCycle (e : (Sing X) _⦋1⦌ → G) (he : IsEdgeLabel e) :
    LinearMap.ker (singularChainBoundary X 2) →ₗ[ℤ] cycles₂ (Rep.trivial ℤ G ℤ) :=
  AddMonoidHom.toIntLinearMap (AddMonoidHom.mk' (fun c => (⟨barChain e c.1,
    barChain_mem_cycles₂ he c.2⟩ : cycles₂ (Rep.trivial ℤ G ℤ)))
    fun c d => Subtype.ext (map_add (barChain e) c.1 d.1))

/-- The class in the second homology of the group of a singular two-cycle. -/
def singularClass (e : (Sing X) _⦋1⦌ → G) (he : IsEdgeLabel e) :
    LinearMap.ker (singularChainBoundary X 2) →ₗ[ℤ] H2 (Rep.trivial ℤ G ℤ) :=
  (H2π (Rep.trivial ℤ G ℤ)).hom ∘ₗ barCycle e he

/-- The class vanishes exactly when the labelled chain is a boundary. -/
theorem singularClass_eq_zero_iff (he : IsEdgeLabel e)
    (c : LinearMap.ker (singularChainBoundary X 2)) :
    singularClass e he c = 0 ↔ barChain e c.1 ∈ boundaries₂ (Rep.trivial ℤ G ℤ) :=
  H2π_eq_zero_iff (A := Rep.trivial ℤ G ℤ) ⟨barChain e c.1, barChain_mem_cycles₂ he c.2⟩

/-- The chain map in degree three and two. -/
theorem barChain_boundary_single (he : IsEdgeLabel e) (θ : (Sing X) _⦋3⦌) (n : ℤ) :
    barChain e (singularChainBoundary X 3 (single θ n)) =
      d₃₂ (Rep.trivial ℤ G ℤ) (single (e ((Sing X).δ 0 ((Sing X).δ 0 θ)),
        e ((Sing X).δ 2 ((Sing X).δ 0 θ)),
        e ((Sing X).δ 2 ((Sing X).δ 2 θ))) (-n) : G × G × G →₀ ℤ) := by
  have h01 : (Sing X).δ 0 ((Sing X).δ 1 θ) = (Sing X).δ 0 ((Sing X).δ 0 θ) :=
    SSet.δ_comp_δ_apply (i := 0) (j := 0) le_rfl θ
  have h02 : (Sing X).δ 0 ((Sing X).δ 2 θ) = (Sing X).δ 1 ((Sing X).δ 0 θ) :=
    SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) θ
  have h03 : (Sing X).δ 0 ((Sing X).δ 3 θ) = (Sing X).δ 2 ((Sing X).δ 0 θ) :=
    SSet.δ_comp_δ_apply (i := 0) (j := 2) (by decide) θ
  have h23 : (Sing X).δ 2 ((Sing X).δ 3 θ) = (Sing X).δ 2 ((Sing X).δ 2 θ) :=
    SSet.δ_comp_δ_apply (i := 2) (j := 2) le_rfl θ
  have h13 : (Sing X).δ 1 ((Sing X).δ 3 θ) = (Sing X).δ 2 ((Sing X).δ 1 θ) :=
    SSet.δ_comp_δ_apply (i := 1) (j := 2) (by decide) θ
  have t0 := he ((Sing X).δ 0 θ)
  have t3 := he ((Sing X).δ 3 θ)
  rw [h13, h03, h23] at t3
  rw [singularChainBoundary_three_single]
  erw [d₃₂_trivial_single]
  simp only [map_add, map_sub, barChain_single, h01, h02, h03, h23, t0, t3, single_neg]
  abel

/-- A boundary has class zero. -/
theorem singularClass_boundary (he : IsEdgeLabel e) (c : LinearMap.ker (singularChainBoundary X 2))
    {w : singularChain X 3} (hw : singularChainBoundary X 3 w = c.1) :
    singularClass e he c = 0 := by
  rw [singularClass_eq_zero_iff, ← hw]
  clear hw
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    rw [map_add, map_add]
    exact add_mem hu hv
  | single θ n => exact ⟨_, (barChain_boundary_single he θ n).symm⟩

/-- Labels that differ by a family of elements at the vertices give equal classes. -/
theorem singularClass_eq_of_conj {e' : (Sing X) _⦋1⦌ → G} (he : IsEdgeLabel e)
    (he' : IsEdgeLabel e') (k : (Sing X) _⦋0⦌ → G) (hk : ∀ σ, e' σ * k ((Sing X).δ 1 σ) = k ((Sing X).δ 0 σ) * e σ)
    (c : LinearMap.ker (singularChainBoundary X 2)) :
    singularClass e' he' c = singularClass e he c := by
  let H : singularChain X 1 →ₗ[ℤ] (G × G →₀ ℤ) := Finsupp.lsum ℤ fun σ =>
    (lsingle (e' σ, k ((Sing X).δ 1 σ)) - lsingle (k ((Sing X).δ 0 σ), e σ) : ℤ →ₗ[ℤ] G × G →₀ ℤ)
  have key : ∀ w : singularChain X 2, barChain e' w - barChain e w - H (singularChainBoundary X 2 w)
      ∈ boundaries₂ (Rep.trivial ℤ G ℤ) := by
    intro w
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv =>
      convert add_mem hu hv using 1
      simp only [map_add]
      abel
    | single τ n =>
      refine ⟨(single (e' ((Sing X).δ 0 τ), e' ((Sing X).δ 2 τ),
          k ((Sing X).δ 1 ((Sing X).δ 1 τ))) (-n) +
        single (e' ((Sing X).δ 0 τ), k ((Sing X).δ 1 ((Sing X).δ 0 τ)), e ((Sing X).δ 2 τ)) n +
        single (k ((Sing X).δ 0 ((Sing X).δ 0 τ)), e ((Sing X).δ 0 τ), e ((Sing X).δ 2 τ)) (-n) :
          G × G × G →₀ ℤ), ?_⟩
      have v0 : (Sing X).δ 1 ((Sing X).δ 2 τ) = (Sing X).δ 1 ((Sing X).δ 1 τ) :=
        SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl τ
      have v1 : (Sing X).δ 0 ((Sing X).δ 2 τ) = (Sing X).δ 1 ((Sing X).δ 0 τ) :=
        SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) τ
      have v2 : (Sing X).δ 0 ((Sing X).δ 1 τ) = (Sing X).δ 0 ((Sing X).δ 0 τ) :=
        SSet.δ_comp_δ_apply (i := 0) (j := 0) le_rfl τ
      have a := hk ((Sing X).δ 0 τ)
      have b := hk ((Sing X).δ 2 τ)
      rw [v0, v1] at b
      rw [map_add, map_add]
      erw [d₃₂_trivial_single, d₃₂_trivial_single, d₃₂_trivial_single]
      simp only [H, singularChainBoundary_two_single, map_add, map_sub, barChain_single,
        Finsupp.lsum_single, LinearMap.sub_apply, lsingle_apply, v0, v1, v2, single_neg, ← he τ,
        ← he' τ, a, b]
      abel
  refine (H2π_eq_iff (A := Rep.trivial ℤ G ℤ) _ _).2 ?_
  have := key c.1
  rw [LinearMap.mem_ker.1 c.2, map_zero, sub_zero] at this
  exact this

/-- The cycle pushed along a continuous map. -/
def pushCycle {Y : Type} [TopologicalSpace Y] (f : C(X, Y)) :
    LinearMap.ker (singularChainBoundary X 2) →ₗ[ℤ] LinearMap.ker (singularChainBoundary Y 2) :=
  (singularChainPush 2 f).restrict fun c hc => by
    rw [LinearMap.mem_ker, singularChainBoundary_singularChainPush, LinearMap.mem_ker.1 hc,
      map_zero]

omit [Group G] in
/-- The label of a pushed triangle. -/
theorem barChain_push {Y : Type} [TopologicalSpace Y] (f : C(X, Y)) (e : (Sing Y) _⦋1⦌ → G)
    (c : singularChain X 2) :
    barChain e (singularChainPush 2 f c) = barChain (fun σ => e (singularSimplexMap 1 f σ)) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single τ n =>
    rw [singularChainPush_single, barChain_single, barChain_single]
    simp only [δ_singularSimplexMap]

/-- Pulling a labelling back along a continuous map. -/
theorem IsEdgeLabel.pullback {Y : Type} [TopologicalSpace Y] (f : C(X, Y)) {e : (Sing Y) _⦋1⦌ → G}
    (he : IsEdgeLabel e) : IsEdgeLabel fun σ => e (singularSimplexMap 1 f σ) := fun τ => by
  simpa only [δ_singularSimplexMap] using he (singularSimplexMap 2 f τ)

/-- The class of a pushed cycle. -/
theorem singularClass_pushCycle {Y : Type} [TopologicalSpace Y] (f : C(X, Y))
    {e : (Sing Y) _⦋1⦌ → G} (he : IsEdgeLabel e) (c : LinearMap.ker (singularChainBoundary X 2)) :
    singularClass e he (pushCycle f c) =
      singularClass (fun σ => e (singularSimplexMap 1 f σ)) (he.pullback f) c :=
  congrArg (H2π (Rep.trivial ℤ G ℤ)) (Subtype.ext (barChain_push f e c.1))

/-- A homomorphism turns an edge labelling into an edge labelling. -/
theorem IsEdgeLabel.comp {H : Type} [Group H] (he : IsEdgeLabel e) (φ : G →* H) :
    IsEdgeLabel (φ ∘ e) := fun τ => by
  simp only [Function.comp_apply, he τ, map_mul]

/-- The class is natural in the group. -/
theorem map_singularClass {H : Type} [Group H] (he : IsEdgeLabel e) (φ : G →* H)
    (c : LinearMap.ker (singularChainBoundary X 2)) :
    map φ (trivialResHom φ) 2 (singularClass e he c) = singularClass (φ ∘ e) (he.comp φ) c := by
  refine (H2π_comp_map_apply (A := Rep.trivial ℤ G ℤ) φ (trivialResHom φ) (barCycle e he c)).trans
    (congrArg (H2π (Rep.trivial ℤ H ℤ)) (Subtype.ext ?_))
  rw [coe_mapCycles₂]
  change chainsMap₂ φ (trivialResHom φ) (barChain e c.1) = barChain (φ ∘ e) c.1
  induction c.1 using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  | single τ n => simp [trivialResHom]

end groupHomology

namespace FundamentalGroup

open groupHomology Hurewicz

variable {X : Type} [TopologicalSpace X] {x : X} (p : ∀ a, Path x a)

/-- The loop at `x` of a path closed up along the paths `p`. -/
def closeUp {a b : X} (γ : Path a b) : FundamentalGroup X x :=
  fromPath (Path.Homotopic.Quotient.mk ((p a).trans (γ.trans (p b).symm)))

/-- A closed-up path is the conjugate by the connecting paths. -/
theorem closeUp_eq_comp {a b : X} (γ : Path a b) :
    closeUp p γ = FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (p a)) ≫
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ) ≫
      Groupoid.inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (p b))) :=
  rfl

/-- The closed-up path depends only on the map. -/
theorem closeUp_congr {a b a' b' : X} (γ : Path a b) (γ' : Path a' b') (h : ∀ t, γ t = γ' t) :
    closeUp p γ = closeUp p γ' := by
  obtain rfl : a = a' := by rw [← γ.source, ← γ'.source, h]
  obtain rfl : b = b' := by rw [← γ.target, ← γ'.target, h]
  obtain rfl : γ = γ' := Path.ext (funext h)
  rfl

/-- Homotopic paths close up to one class. -/
theorem closeUp_homotopic {a b : X} {γ γ' : Path a b} (h : γ.Homotopic γ') :
    closeUp p γ = closeUp p γ' := by
  rw [closeUp_eq_comp, closeUp_eq_comp,
    (FundamentalGroupoid.fromPath_eq_iff_homotopic γ γ').2 h]

/-- Closing up turns concatenation into a product. -/
theorem closeUp_trans {a b c : X} (γ : Path a b) (γ' : Path b c) :
    closeUp p (γ.trans γ') = closeUp p γ' * closeUp p γ := by
  rw [End.mul_def, closeUp_eq_comp, closeUp_eq_comp, closeUp_eq_comp]
  have : FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (γ.trans γ')) =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ) ≫
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ') := rfl
  rw [this]
  simp

/-- A loop at the base point closes up to its class. -/
theorem closeUp_loop (hp : p x = Path.refl x) (γ : Path x x) :
    closeUp p γ = fromPath (Path.Homotopic.Quotient.mk γ) := by
  rw [closeUp_eq_comp, hp]
  simp [show FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.refl x) =
    𝟙 (FundamentalGroupoid.mk x) from rfl, fromPath, fromArrow, FundamentalGroupoid.fromPath]

/-- The labelling of singular one-simplices by closed-up loops. -/
def edgeLabel (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) : FundamentalGroup X x :=
  closeUp p (simplexPath σ)

/-- The label of a path is its closed-up class. -/
theorem edgeLabel_pathSimplex {a b : X} (γ : Path a b) :
    edgeLabel p (pathSimplex γ) = closeUp p γ :=
  closeUp_congr p _ _ (simplexPath_pathSimplex_apply γ)

/-- The closed-up classes form a labelling. -/
theorem isEdgeLabel_edgeLabel : IsEdgeLabel (edgeLabel p) := by
  intro τ
  let f := (TopCat.of X).toSSetObjEquiv _ τ
  have h : ∀ (i j k : Fin 3) (hj : Fin.succAbove i 0 = j) (hk : Fin.succAbove i 1 = k),
      edgeLabel p ((TopCat.toSSet.obj (TopCat.of X)).δ i τ) =
        closeUp p ((edgePath i j k hj hk).map f.continuous) :=
    fun i j k hj hk => closeUp_congr p _ _ fun t => rfl
  rw [h 1 0 2 rfl rfl, h 0 1 2 rfl rfl, h 2 0 1 rfl rfl, ← closeUp_trans, ← Path.map_trans]
  exact closeUp_homotopic p (edgePath_homotopic.map f).symm

/-- **Hopf**: every class of the second homology of the fundamental group is the class of a
singular two-cycle. -/
theorem singularClass_edgeLabel_surjective (hp : p x = Path.refl x) :
    Function.Surjective (singularClass (edgeLabel p) (isEdgeLabel_edgeLabel p)) := by
  classical
  intro w
  induction w using H2_induction_on with
  | h z =>
    let r : FundamentalGroup X x → Path x x := fun g => (Quotient.out (toPath g))
    have hr : ∀ g, edgeLabel p (pathSimplex (r g)) = g := fun g => by
      rw [edgeLabel_pathSimplex, closeUp_loop p hp]
      exact Quotient.out_eq _
    have H : ∀ g h : FundamentalGroup X x, ((r h).trans (r g)).Homotopic (r (g * h)) :=
        fun g h => by
      refine Quotient.exact (?_ : Path.Homotopic.Quotient.mk ((r h).trans (r g)) =
        Path.Homotopic.Quotient.mk (r (g * h)))
      rw [Path.Homotopic.Quotient.mk_trans]
      exact (congrArg₂ Path.Homotopic.Quotient.trans (Quotient.out_eq _) (Quotient.out_eq _)).trans
        (Quotient.out_eq _).symm
    let T : FundamentalGroup X x × FundamentalGroup X x → singularChain X 2 := fun q =>
      single (mapSimplex 2 (transTriangle (r q.2) (r q.1))) 1 +
        single (mapSimplex 2 (upperTriangle (H q.1 q.2).some)) 1 -
          single (mapSimplex 2 (lowerTriangle (H q.1 q.2).some)) 1
    let F : (FundamentalGroup X x × FundamentalGroup X x →₀ ℤ) →ₗ[ℤ] singularChain X 2 :=
      Finsupp.linearCombination ℤ T
    have hF : ∀ y : FundamentalGroup X x × FundamentalGroup X x →₀ ℤ,
        singularChainBoundary X 2 (F y) =
          mapDomain (fun g => pathSimplex (r g)) (d₂₁ (Rep.trivial ℤ _ ℤ) y) ∧
        barChain (edgeLabel p) (F y) - y ∈ boundaries₂ (Rep.trivial ℤ _ ℤ) := by
      intro y
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add u v hu hv =>
        refine ⟨by simp [hu.1, hv.1, mapDomain_add], ?_⟩
        convert add_mem hu.2 hv.2 using 1
        simp only [map_add]
        abel
      | single q n =>
        obtain ⟨g, h⟩ := q
        constructor
        · have hT : F (single (g, h) n) =
              single (mapSimplex 2 (transTriangle (r h) (r g))) n +
                single (mapSimplex 2 (upperTriangle (H g h).some)) n -
                  single (mapSimplex 2 (lowerTriangle (H g h).some)) n := by
            simp [F, T, smul_add, smul_sub]
          rw [hT, map_sub, map_add]
          erw [singularChainBoundary_two_single, singularChainBoundary_two_single,
            singularChainBoundary_two_single, d₂₁_single_trivial]
          simp only [δ_zero_transTriangle, δ_one_transTriangle, δ_two_transTriangle,
            δ_zero_upperTriangle, δ_one_upperTriangle, δ_two_upperTriangle, δ_zero_lowerTriangle,
            δ_one_lowerTriangle, δ_two_lowerTriangle, mapDomain_add, mapDomain_sub,
            mapDomain_single]
          abel
        · refine ⟨(single (1, 1, g * h) n + single (g * h, 1, 1) n :
            FundamentalGroup X x × FundamentalGroup X x × FundamentalGroup X x →₀ ℤ), ?_⟩
          have h1 : edgeLabel p (pathSimplex (Path.refl x)) = 1 := by
            rw [edgeLabel_pathSimplex, closeUp_loop p hp]; rfl
          have h2 : edgeLabel p (pathSimplex ((r h).trans (r g))) = g * h := by
            rw [edgeLabel_pathSimplex, closeUp_homotopic p (H g h), ← edgeLabel_pathSimplex, hr]
          rw [map_add]
          erw [d₃₂_trivial_single, d₃₂_trivial_single]
          simp [F, T, δ_zero_transTriangle, δ_two_transTriangle, δ_zero_upperTriangle,
            δ_two_upperTriangle, δ_zero_lowerTriangle, δ_two_lowerTriangle, hr, h1, h2,
            smul_add, smul_sub]
          abel
    obtain ⟨hb, hc⟩ := hF z.1
    rw [LinearMap.mem_ker.1 z.2, mapDomain_zero] at hb
    exact ⟨⟨F z.1, hb⟩, (H2π_eq_iff (A := Rep.trivial ℤ (FundamentalGroup X x) ℤ) _ _).2 hc⟩

variable (q : ∀ a, Path x a)

/-- The labelling in the order of concatenation. -/
def concatLabel (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) : Concat X x :=
  (MulEquiv.inv' (FundamentalGroup X x)).toMonoidHom (edgeLabel q σ)

/-- The concatenated labels form a labelling. -/
theorem isEdgeLabel_concatLabel : IsEdgeLabel (concatLabel q) :=
  (isEdgeLabel_edgeLabel q).comp _

/-- **Hopf**, for the order of concatenation. -/
theorem singularClass_concatLabel_surjective (hq : q x = Path.refl x) :
    Function.Surjective (singularClass (concatLabel q) (isEdgeLabel_concatLabel q)) := by
  intro w
  let e := MulEquiv.inv' (FundamentalGroup X x)
  have h : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id _ :=
    MonoidHom.ext fun a => e.apply_symm_apply a
  have hw : groupHomology.map e.toMonoidHom (trivialResHom _) 2
      (groupHomology.map e.symm.toMonoidHom (trivialResHom _) 2 w) = w := by
    rw [← ModuleCat.comp_apply, ← map_trivialResHom_comp, h, map_trivialResHom_id]
    rfl
  obtain ⟨c, hc⟩ := singularClass_edgeLabel_surjective q hq
    (groupHomology.map e.symm.toMonoidHom (trivialResHom _) 2 w)
  exact ⟨c, ((map_singularClass (isEdgeLabel_edgeLabel q) e.toMonoidHom c).symm.trans
    (congrArg _ hc)).trans hw⟩

/-- The closed-up image of a simplex against the moved loop of the simplex. -/
theorem closeUp_move (F : C(X, X)) (γ : Path (F x) x)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
    let k := fun v : X => fromPath (Path.Homotopic.Quotient.mk
      ((q (F v)).trans ((((q v).map F.continuous).symm).trans γ)))
    (fundamentalGroupMulEquivOfPath γ) (FundamentalGroup.map F x (edgeLabel q σ)) *
        k (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ)) =
      k (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ)) *
        edgeLabel q (singularSimplexMap 1 F σ) := by
  intro k
  have h : edgeLabel q (singularSimplexMap 1 F σ) =
      closeUp q ((simplexPath σ).map F.continuous) :=
    closeUp_congr q _ _ fun t => rfl
  have hm : ∀ a : Path x x, (fundamentalGroupMulEquivOfPath γ)
      (FundamentalGroup.map F x (fromPath (Path.Homotopic.Quotient.mk a))) =
        fromPath (Path.Homotopic.Quotient.mk
          (γ.symm.trans ((a.map F.continuous).trans γ))) := fun a => by
    unfold fundamentalGroupMulEquivOfPath
    rfl
  rw [h]
  simp only [edgeLabel, closeUp, hm]
  change Path.Homotopic.Quotient.trans _ _ = Path.Homotopic.Quotient.trans _ _
  have e : ∀ {a b c : X} (u : Path.Homotopic.Quotient a b) (w : Path.Homotopic.Quotient b c),
      u.symm.trans (u.trans w) = w := fun u w => by
    rw [← Path.Homotopic.Quotient.trans_assoc]
    simp
  simp only [k, fromPath, fromArrow, Path.map_trans, ← Path.map_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm_trans,
    e]

/-- **Naturality**: a homeomorphism moves the class of a cycle by the automorphism that it
induces along any path back to the base point. -/
theorem map_singularClass_concatLabel (f : X ≃ₜ X) (γ : Path (f x) x)
    (c : LinearMap.ker (singularChainBoundary X 2)) :
    groupHomology.map (f.mulAutFundamentalGroup γ).toMonoidHom (trivialResHom _) 2
        (singularClass (concatLabel q) (isEdgeLabel_concatLabel q) c) =
      singularClass (concatLabel q) (isEdgeLabel_concatLabel q)
        (pushCycle (f : C(X, X)) c) := by
  let F : C(X, X) := f
  let ψ : FundamentalGroup X x →* FundamentalGroup X x :=
    (fundamentalGroupMulEquivOfPath γ).toMonoidHom.comp (FundamentalGroup.map F x)
  let ν := (MulEquiv.inv' (FundamentalGroup X x)).toMonoidHom
  have hψ : (f.mulAutFundamentalGroup γ).toMonoidHom ∘ concatLabel q = ν ∘ (ψ ∘ edgeLabel q) := by
    funext σ
    refine MulOpposite.unop_injective ?_
    exact map_inv ψ (edgeLabel q σ)
  rw [map_singularClass, singularClass_pushCycle]
  refine Eq.trans ?_ (singularClass_eq_of_conj ((isEdgeLabel_concatLabel q).pullback F)
    (((isEdgeLabel_edgeLabel q).comp ψ).comp ν)
    (fun v => ν (fromPath (Path.Homotopic.Quotient.mk ((q (f (TopCat.toSSetObj₀Equiv v))).trans
      ((((q (TopCat.toSSetObj₀Equiv v)).map F.continuous).symm).trans γ)))))
    (fun σ => ?_) c)
  · simp only [hψ]
  · simp only [Function.comp_apply, concatLabel]
    exact (map_mul ν _ _).symm.trans ((congrArg ν (closeUp_move q F γ σ)).trans (map_mul ν _ _))

end FundamentalGroup
