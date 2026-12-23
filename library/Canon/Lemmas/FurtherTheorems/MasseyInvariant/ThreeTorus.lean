/-
The three-torus: the free group on its coordinate loops, its cap products and its commutators.
-/
import Canon.AlgebraicTopology.CapProduct
import Canon.Lemmas.AlgebraicTopology.CapPush
import Canon.Lemmas.Covering.FlatTorusMaximalAbelian
import Canon.Lemmas.GroupTheory.LowerCentralFreeLie
import Canon.Lemmas.GroupTheory.LowerCentralGeneration
import Canon.Lemmas.Manifold.TorusRealHomology
import Canon.Lemmas.FurtherTheorems.MasseyInvariant.Lifting

/-!
# The three-torus and the free group of rank three

The homomorphism from the free group on three letters to the fundamental group of the three-torus
that sends the letters to the coordinate loops induces an isomorphism modulo commutators.  The cap
product of the winding class of a coordinate with the cube is the torus of the two others, and the
defect of labels in the free group on that torus is a commutator of letters.

## Main results

* `FurtherTheorems.ThreeTorus.bijective_map_loops`: the isomorphism modulo commutators.
* `FurtherTheorems.ThreeTorus.isCapProduct_winding`: the cap products.
* `FurtherTheorems.ThreeTorus.apply_coordTorusChain`: the defects on the coordinate tori.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Manifold Manifold.FlatTorus Hurewicz
open scoped commutatorElement

noncomputable section

namespace FurtherTheorems.ThreeTorus

/-- The class of a coordinate loop. -/
def loop (i : Fin 3) : FundamentalGroup (FlatTorus 3) 0 :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (coordLoop i))

/-- The homomorphism from the free group that sends the letters to the coordinate loops. -/
def loops : FreeGroup (Fin 3) →* FundamentalGroup (FlatTorus 3) 0 :=
  FreeGroup.lift loop

/-- It is surjective. -/
theorem surjective_loops : Function.Surjective loops := by
  intro g
  let n : Fin 3 → ℤ := fun i => (windingEquiv 3 g i).toAdd
  refine ⟨FreeGroup.of 0 ^ n 0 * FreeGroup.of 1 ^ n 1 * FreeGroup.of 2 ^ n 2,
    (windingEquiv 3).injective ?_⟩
  have h : ∀ i, windingEquiv 3 (loop i) = Pi.mulSingle i (Multiplicative.ofAdd (1 : ℤ)) :=
    windingEquiv_coordLoop
  simp only [loops, map_mul, map_zpow, FreeGroup.lift_apply_of, h]
  funext i
  fin_cases i <;> simp [n, ← ofAdd_zsmul]

/-- Its kernel consists of products of commutators. -/
theorem mem_commutator_of_loops_eq_one {f : FreeGroup (Fin 3)} (hf : loops f = 1) :
    f ∈ commutator (FreeGroup (Fin 3)) := by
  let ψ := (homEquiv 3 (Abelianization (FreeGroup (Fin 3)))).symm
    fun i => Abelianization.of (FreeGroup.of i)
  have h : ψ.comp loops = Abelianization.of := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    rw [MonoidHom.comp_apply, loops, FreeGroup.lift_apply_of]
    exact congrFun ((homEquiv 3 (Abelianization (FreeGroup (Fin 3)))).apply_symm_apply
      fun i => Abelianization.of (FreeGroup.of i)) i
  rw [← Abelianization.ker_of, MonoidHom.mem_ker, ← h, MonoidHom.comp_apply, hf, map_one]

/-- The fundamental group of the torus has no commutators. -/
theorem lowerCentralSeries_one_eq_bot :
    (⊤ : Subgroup (FundamentalGroup (FlatTorus 3) 0)).lowerCentralSeries 1 = ⊥ :=
  eq_bot_iff.2 (Subgroup.commutator_le.2 fun a _ b _ =>
    Subgroup.mem_bot.2 (commutatorElement_eq_one_iff_mul_comm.2 (fundamentalGroup_mul_comm 0 a b)))

/-- **An isomorphism modulo commutators.** -/
theorem bijective_map_loops : Function.Bijective
    (QuotientGroup.map _ _ loops (Group.lowerCentralSeries_le_comap loops 1)) := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro y hy
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective y
    rw [QuotientGroup.map_mk, QuotientGroup.eq_one_iff, lowerCentralSeries_one_eq_bot] at hy
    rw [QuotientGroup.eq_one_iff, Subgroup.top_lowerCentralSeries_one]
    exact mem_commutator_of_loops_eq_one hy
  · intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨f, rfl⟩ := surjective_loops g
    exact ⟨QuotientGroup.mk f, rfl⟩

/-- The cocycle of the winding number of a coordinate, with integral values. -/
def winding (i : Fin 3) : singularCocyclesB ℤ (FlatTorus 3) ℤ 1 :=
  singularCocycleMap ℤ ℤ 1 (coordPair i i) ⟨TorusCup.windCochainOne, TorusCup.windCochainOne_mem⟩

/-- The cohomology class of the winding number of a coordinate. -/
def windingClass (i : Fin 3) : singularCohomologyB ℤ (FlatTorus 3) ℤ 1 :=
  Submodule.Quotient.mk (winding i)

/-- The cap product of a winding number with the cube is the torus of the other coordinates. -/
theorem capChain_winding (i : Fin 3) :
    capChain 2 1 3 (winding i : singularCochain (FlatTorus 3) ℤ 1) (cubeCycle 3) =
      coordTorusChain i := by
  have h : ∀ φ : singularCochain (FlatTorus 3) ℝ 2, Finsupp.linearCombination ℤ φ
      (capChain 2 1 3 (winding i : singularCochain (FlatTorus 3) ℤ 1) (cubeCycle 3)) =
        Finsupp.linearCombination ℤ φ (coordTorusChain i) := fun φ => by
    rw [linearCombination_capChain, ← linearCombination_cochainCup_windingCocycle]
    congr 2
    funext s
    rw [cochainCup_apply, LinearMap.mul_apply', zsmul_eq_mul, mul_comm]
    rfl
  classical
  refine Finsupp.ext fun σ => ?_
  have e : ∀ c : singularChain (FlatTorus 3) 2,
      Finsupp.linearCombination ℤ (Pi.single σ (1 : ℝ)) c = (c σ : ℝ) := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, hf, hg, Finsupp.add_apply, Int.cast_add]
    | single τ n =>
      rw [Finsupp.linearCombination_single, Pi.single_apply, Finsupp.single_apply]
      split_ifs <;> simp_all
  have h1 := h (Pi.single σ 1)
  rw [e, e] at h1
  exact_mod_cast h1

/-- The homology class of the cube. -/
def cubeClass : (singularHomologyB ℤ (2 + 1)).obj (TopCat.of (FlatTorus 3)) :=
  cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 3)) (2 + 1)
    ((singularChainLinearEquivFinsupp ℤ (FlatTorus 3) (2 + 1)).symm (cubeCycle 3))

/-- **The cap product of a winding class with the cube.** -/
theorem isCapProduct_winding (i : Fin 3) : IsCapProduct (p := 2) (q := 1) (windingClass i) cubeClass
    (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 3)) 2
      ((singularChainLinearEquivFinsupp ℤ (FlatTorus 3) 2).symm (coordTorusChain i))) := by
  obtain ⟨c, hc, hcl⟩ := exists_cycles_iCycles_eq_symm (cubeCycle 3)
    (singularChainBoundary_cubeCycle 2)
  refine ⟨winding i, c, rfl, hcl, ?_⟩
  rw [hc, LinearEquiv.apply_symm_apply, capChain_winding]

/-- The torus of two coordinates is a cycle. -/
theorem boundary_coordTorusChain (i : Fin 3) :
    singularChainBoundary (FlatTorus 3) 2 (coordTorusChain i) = 0 := by
  rw [← capChain_winding]
  exact singularChainBoundary_capChain_eq_zero 2 1 3 rfl _ (mem_singularCocycles.1 (winding i).2) _
    (singularChainBoundary_cubeCycle 2)

/-- The edge of a coordinate. -/
def edge (i : Fin 3) : (TopCat.toSSet.obj (TopCat.of (FlatTorus 3))) _⦋1⦌ :=
  pathSimplex (coordLoop i)

/-- The triangle of the unit square that first follows the coordinate `i` and then `j`. -/
def triangle (i j : Fin 3) : (TopCat.toSSet.obj (TopCat.of (FlatTorus 3))) _⦋2⦌ :=
  SingularSimplex.affineSimplex (projMap 3) ![0, EuclideanSpace.single i (1 : ℝ),
    EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ)]

/-- The segment from the origin to a unit vector is the edge. -/
theorem affineSimplex_eq_edge (i : Fin 3) :
    SingularSimplex.affineSimplex (projMap 3) ![0, EuclideanSpace.single i (1 : ℝ)] = edge i := by
  refine SingularSimplex.ext_toMap fun s => ?_
  rw [SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
  change proj (SingularSimplex.affine ![0, EuclideanSpace.single i (1 : ℝ)] s) =
    coordLoop i (stdSimplexHomeomorphUnitInterval s)
  rw [coordLoop_apply, SingularSimplex.affine_apply]
  congr 1
  simp
  rfl

/-- The value of a winding cocycle on an edge. -/
theorem winding_edge (i j : Fin 3) :
    (winding i : singularCochain (FlatTorus 3) ℤ 1) (edge j) = if i = j then 1 else 0 := by
  have h := windingCocycle_affineSimplex i 0 (EuclideanSpace.single j (1 : ℝ)) 0
    (if i = j then 1 else 0) (by simp) (by simp)
  rw [affineSimplex_eq_edge, sub_zero] at h
  exact Int.cast_injective (α := ℝ) h

attribute [local instance] isPathConnected_torus

/-- The values of a winding class on the coordinate loops. -/
theorem singularCohomologyOneEquivHom_windingClass (i j : Fin 3) :
    singularCohomologyOneEquivHom ℤ (FlatTorus 3) ℤ 0 (windingClass i) (Additive.ofMul (loop j)) =
      if i = j then 1 else 0 := by
  rw [loop, windingClass, singularCohomologyOneEquivHom_mk, ← pathSimplex_eq_ofPath]
  exact winding_edge i j

/-- Homomorphisms on the fundamental group that agree on the coordinate loops are equal. -/
theorem hom_ext {f g : Additive (FundamentalGroup (FlatTorus 3) 0) →+ ℤ}
    (h : ∀ i, f (Additive.ofMul (loop i)) = g (Additive.ofMul (loop i))) : f = g := by
  refine AddMonoidHom.ext fun a => ?_
  obtain ⟨w, hw⟩ := surjective_loops a.toMul
  have h1 : (AddMonoidHom.toMultiplicativeRight f).comp loops =
      (AddMonoidHom.toMultiplicativeRight g).comp loops :=
    FreeGroup.ext_hom _ _ fun i => by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, loops, FreeGroup.lift_apply_of]
      exact congrArg Multiplicative.ofAdd (h i)
  have h2 := DFunLike.congr_fun h1 w
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hw] at h2
  exact Multiplicative.ofAdd.injective h2

/-- The winding classes span the first cohomology. -/
theorem exists_eq_sum_windingClass (u : singularCohomologyB ℤ (FlatTorus 3) ℤ 1) :
    ∃ n : Fin 3 → ℤ, u = ∑ i, n i • windingClass i := by
  refine ⟨fun i => singularCohomologyOneEquivHom ℤ (FlatTorus 3) ℤ 0 u (Additive.ofMul (loop i)),
    (singularCohomologyOneEquivHom ℤ (FlatTorus 3) ℤ 0).injective (hom_ext fun j => ?_)⟩
  rw [map_sum, AddMonoidHom.finsetSum_apply]
  refine Eq.symm ((Finset.sum_congr rfl fun i _ => ?_).trans (Fintype.sum_ite_eq' j
    fun i => singularCohomologyOneEquivHom ℤ (FlatTorus 3) ℤ 0 u (Additive.ofMul (loop i))))
  rw [map_zsmul, AddMonoidHom.zsmul_apply, singularCohomologyOneEquivHom_windingClass]
  simp

/-- The last edge of a triangle. -/
theorem δ_zero_triangle (i j : Fin 3) :
    (TopCat.toSSet.obj (TopCat.of (FlatTorus 3))).δ 0 (triangle i j) = edge j := by
  refine (SingularSimplex.map_affineSimplex (projMap 3) (SimplexCategory.δ (0 : Fin 3)) _).trans ?_
  rw [← affineSimplex_eq_edge]
  refine Eq.trans ?_ (affineSimplex_projMap_add _ (proj_single_one i))
  congr 1
  funext k
  fin_cases k
  · exact (zero_add _).symm
  · exact add_comm _ _

/-- The first edge of a triangle. -/
theorem δ_two_triangle (i j : Fin 3) :
    (TopCat.toSSet.obj (TopCat.of (FlatTorus 3))).δ 2 (triangle i j) = edge i := by
  refine (SingularSimplex.map_affineSimplex (projMap 3) (SimplexCategory.δ (2 : Fin 3)) _).trans ?_
  rw [← affineSimplex_eq_edge]
  congr 1
  funext k
  fin_cases k <;> rfl

/-- The diagonal of the two triangles of a square. -/
theorem δ_one_triangle (i j : Fin 3) :
    (TopCat.toSSet.obj (TopCat.of (FlatTorus 3))).δ 1 (triangle i j) =
      (TopCat.toSSet.obj (TopCat.of (FlatTorus 3))).δ 1 (triangle j i) := by
  refine (SingularSimplex.map_affineSimplex (projMap 3) (SimplexCategory.δ (1 : Fin 3)) _).trans
    (Eq.trans ?_ (SingularSimplex.map_affineSimplex (projMap 3) (SimplexCategory.δ (1 : Fin 3))
      _).symm)
  congr 1
  funext k
  fin_cases k
  · rfl
  · exact add_comm _ _

/-- The torus of two coordinates as a difference of triangles. -/
theorem coordTorusChain_eq (i : Fin 3) : coordTorusChain i =
    Finsupp.single (triangle (i + 1) (i + 2)) 1 - Finsupp.single (triangle (i + 2) (i + 1)) 1 := by
  rw [coordTorusChain, triangle, triangle,
    add_comm (EuclideanSpace.single (i + 2) (1 : ℝ)) (EuclideanSpace.single (i + 1) (1 : ℝ))]
  rfl

/-- **The defect on the torus of two coordinates** is a commutator of labels. -/
theorem apply_coordTorusChain {F : Type} [Group F] {k : ℕ}
    {ℓ : (TopCat.toSSet.obj (TopCat.of (FlatTorus 3))) _⦋1⦌ → F}
    {K : singularChain (FlatTorus 3) 2 →+ Additive (Group.lowerCentralPiece F k)}
    (hK : ∀ σ, (K (Finsupp.single σ 1)).toMul.1 =
      QuotientGroup.mk (ℓ ((TopCat.toSSet.obj (TopCat.of (FlatTorus 3))).δ 0 σ) *
        ℓ ((TopCat.toSSet.obj (TopCat.of (FlatTorus 3))).δ 2 σ) *
          (ℓ ((TopCat.toSSet.obj (TopCat.of (FlatTorus 3))).δ 1 σ))⁻¹)) (i : Fin 3) :
    (K (coordTorusChain i)).toMul.1 =
      QuotientGroup.mk ⁅ℓ (edge (i + 2)), ℓ (edge (i + 1))⁆ := by
  rw [coordTorusChain_eq, map_sub]
  change (K (Finsupp.single _ 1)).toMul.1 / (K (Finsupp.single _ 1)).toMul.1 = _
  rw [hK, hK, δ_zero_triangle, δ_zero_triangle, δ_two_triangle, δ_two_triangle, δ_one_triangle,
    ← QuotientGroup.mk_div, commutatorElement_def, div_eq_mul_inv]
  congr 1
  group

/-- A commutator modulo triple commutators only depends on its entries modulo commutators. -/
theorem mk_commutator_eq {F : Type} [Group F] {a a' b b' : F}
    (ha : (QuotientGroup.mk a : F ⧸ (⊤ : Subgroup F).lowerCentralSeries 1) = QuotientGroup.mk a')
    (hb : (QuotientGroup.mk b : F ⧸ (⊤ : Subgroup F).lowerCentralSeries 1) = QuotientGroup.mk b') :
    (QuotientGroup.mk ⁅a, b⁆ : F ⧸ (⊤ : Subgroup F).lowerCentralSeries 2) =
      QuotientGroup.mk ⁅a', b'⁆ := by
  have hc : ∀ {c c' : F}, (QuotientGroup.mk c : F ⧸ (⊤ : Subgroup F).lowerCentralSeries 1) =
      QuotientGroup.mk c' → ∃ z ∈ Subgroup.center (F ⧸ (⊤ : Subgroup F).lowerCentralSeries 2),
        QuotientGroup.mk c = QuotientGroup.mk c' * z := fun {c c'} h =>
    ⟨QuotientGroup.mk (c'⁻¹ * c), Group.lowerCentralPiece_le_center 1
      ((Group.mk_mem_lowerCentralPiece_iff 1 _).2 (QuotientGroup.eq.1 h.symm)), by
        rw [← QuotientGroup.mk_mul, mul_inv_cancel_left]⟩
  obtain ⟨z, hz, hza⟩ := hc ha
  obtain ⟨w, hw, hwb⟩ := hc hb
  change ⁅(QuotientGroup.mk a : F ⧸ (⊤ : Subgroup F).lowerCentralSeries 2),
      (QuotientGroup.mk b : F ⧸ (⊤ : Subgroup F).lowerCentralSeries 2)⁆ =
    ⁅(QuotientGroup.mk a' : F ⧸ (⊤ : Subgroup F).lowerCentralSeries 2),
      (QuotientGroup.mk b' : F ⧸ (⊤ : Subgroup F).lowerCentralSeries 2)⁆
  rw [hza, hwb, commutatorElement_mul_left_of_mem_center hz,
    commutatorElement_mul_right_of_mem_center hw]

/-- Labels that lift the coordinate loops are the letters, modulo commutators. -/
theorem mk_apply_edge {ℓ : (TopCat.toSSet.obj (TopCat.of (FlatTorus 3))) _⦋1⦌ → FreeGroup (Fin 3)}
    (hℓ : ∀ γ : Path (0 : FlatTorus 3) 0, (QuotientGroup.mk (loops (ℓ (pathSimplex γ))) :
        FundamentalGroup (FlatTorus 3) 0 ⧸
          (⊤ : Subgroup (FundamentalGroup (FlatTorus 3) 0)).lowerCentralSeries 1) =
      QuotientGroup.mk (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) (i : Fin 3) :
    (QuotientGroup.mk (ℓ (edge i)) :
        FreeGroup (Fin 3) ⧸ (⊤ : Subgroup (FreeGroup (Fin 3))).lowerCentralSeries 1) =
      QuotientGroup.mk (FreeGroup.of i) := by
  refine bijective_map_loops.1 ?_
  rw [QuotientGroup.map_mk, QuotientGroup.map_mk, loops, FreeGroup.lift_apply_of]
  exact hℓ (coordLoop i)

/-- The letters of the free group have commutators of infinite order modulo triple commutators. -/
theorem zpow_commutator_notMem {a b : Fin 3} (hab : a ≠ b) {n : ℤ} (hn : n ≠ 0) :
    ⁅(FreeGroup.of a : FreeGroup (Fin 3)), FreeGroup.of b⁆ ^ n ∉
      (⊤ : Subgroup (FreeGroup (Fin 3))).lowerCentralSeries 2 := fun h => by
  let g : (⊤ : Subgroup (FreeGroup (Fin 3))).lowerCentralSeries 1 :=
    ⟨⁅FreeGroup.of a, FreeGroup.of b⁆,
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩
  have h1 : FreeGroup.leadingLie (Fin 3) 1 (g ^ n) = 1 := by
    rw [← MonoidHom.mem_ker, FreeGroup.leadingLie_ker]
    exact h
  have h2 : ((FreeGroup.leadingLie (Fin 3) 1 g).toAdd : FreeLieAlgebra ℤ (Fin 3)) =
      ⁅FreeLieAlgebra.of ℤ a, FreeLieAlgebra.of ℤ b⁆ :=
    FreeGroup.leadingLie_eq ((FreeGroup.leadsIn_of a).commutator (FreeGroup.leadsIn_of b))
  rw [map_zpow] at h1
  have h3 : n • ((FreeGroup.leadingLie (Fin 3) 1 g).toAdd : FreeLieAlgebra ℤ (Fin 3)) = 0 :=
    congrArg (fun y => (y.toAdd : FreeLieAlgebra ℤ (Fin 3))) h1
  refine FreeLieAlgebra.lie_of_of_ne_zero (R := ℤ) hab (h2.symm.trans ?_)
  exact FreeLieAlgebra.eq_zero_of_smul_eq_zero (fun r hr => (mul_eq_zero.1 hr).resolve_left hn)
    (fun _ => Nat.one_pos) (n := 2) (by
      rw [FreeLieAlgebra.weightPart_one]
      exact (FreeLieAlgebra.gradedPart ℤ (Fin 3) 2).coe_mem _) h3

end FurtherTheorems.ThreeTorus
