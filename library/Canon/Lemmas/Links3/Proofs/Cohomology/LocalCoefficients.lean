import Canon.Lemmas.CassonGordon.Twisted.Cohomology
import Canon.Lemmas.CassonGordon.Twisted.FiniteCover
import Canon.Lemmas.Links2.LocalCoefficients.RankOne
import Canon.Lemmas.SingularCohomology.FirstCohomology
import Canon.Published2.LocalCoefficients.Cup
import Canon.Published2.LocalCoefficients.RelativeCohomology

/-!
# Singular chains and cochains with multipliers on the edges

The proofs use singular chains and cochains with coefficients in a commutative ring that are twisted
by a multiplier for each singular edge.  When the multipliers are units which multiply along the
sides of every singular triangle, they come from exactly one official system of local coefficients
of rank one.  The twisted chains, cochains, cocycles, coboundaries and intersection numbers are then
the official ones with coefficients in this system.  For chains the multiplier of an edge is its
unit; for cochains, whose values are carried back along the edge, it is the inverse of its unit.

## Main definitions

* `Published3.Links.LocalCoefficients.edgeUnit χ`: the units of the singular edges in the system of
  rank one given by `χ`.
* `Published3.Links.LocalCoefficients.toChain`, `Published3.Links.LocalCoefficients.toCochain`: the
  isomorphisms of the two versions of chains and of cochains.

## Main results

* `Published3.Links.LocalCoefficients.existsUnique_edgeUnit_iff`: which units of the edges come from
  a system.
* `Published3.Links.LocalCoefficients.toChain_twistedBoundary`: the boundaries agree.
* `Published3.Links.LocalCoefficients.toCochain_twistedDifferential`: the coboundaries agree.
* `Published3.Links.LocalCoefficients.map_relativeTwistedCocycles`,
  `Published3.Links.LocalCoefficients.map_relativeTwistedCoboundaries`: so do the cocycles and the
  coboundaries of a pair.
* `Published3.Links.LocalCoefficients.twistedCupValue_eq`: the twisted intersection numbers of
  complex cochains are the values of the official cup product.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex
open Published2.LocalCoefficients
open scoped ComplexConjugate

noncomputable section

namespace Published3.Links.LocalCoefficients

section Edges

variable {X : Type} [TopologicalSpace X] {R : Type*} [CommRing R]
  (χ : FundamentalGroupoid X ⥤ SingleObj Rˣ)

/-- The unit which the system of rank one given by `χ` attaches to a singular edge. -/
def edgeUnit : singularCochain X Rˣ 1 := fun e =>
  unitAlong χ (toMap e) (stdSimplex.vertex 0) (stdSimplex.vertex 1)

/-- The transport of the unit of the ring is the unit of the path. -/
theorem transport_one {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X))
    (p q : stdSimplex ℝ (Fin (n + 1))) :
    (transport (ofUnits χ) σ p q (1 : R) : R) = (unitAlong χ σ p q : R) :=
  (transport_ofUnits χ σ p q 1).trans (mul_one (unitAlong χ σ p q : R))

/-- The unit of a path in a simplex is that of its image in a larger simplex. -/
theorem unitAlong_comp {m n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X))
    (α : C(stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (n + 1))))
    (p q : stdSimplex ℝ (Fin (m + 1))) :
    unitAlong χ (σ.comp α) p q = unitAlong χ σ (α p) (α q) :=
  Units.ext <| (transport_one χ _ p q).symm.trans <|
    (LinearMap.congr_fun (transport_comp (ofUnits χ) σ α p q) (1 : R)).trans (transport_one χ _ _ _)

/-- The units of the sides of a triangle multiply. -/
theorem unitAlong_mul {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X))
    (p q r : stdSimplex ℝ (Fin (n + 1))) :
    unitAlong χ σ p r = unitAlong χ σ p q * unitAlong χ σ q r := by
  have h := transport_transport (ofUnits χ) σ p q r (1 : R)
  refine Units.ext ((transport_one χ σ p r).symm.trans (h.symm.trans ?_))
  exact (transport_ofUnits χ σ q r _).trans ((mul_comm _ _).trans
    (congrArg (· * (unitAlong χ σ q r : R)) (transport_one χ σ p q)))

/-- The face of a simplex along a map `g` of the vertices. -/
theorem ofMap_comp_simplexMap {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) {g : Fin (m + 1) → Fin (n + 1)}
    (h : ∀ i, g i = f i) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    ofMap ((toMap σ).comp (simplexMap g)) = (TopCat.toSSet.obj (TopCat.of X)).map f.op σ := by
  obtain rfl : g = f.toOrderHom := funext h
  exact ofMap_toMap ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ)

/-- The unit of an edge of a simplex. -/
theorem edgeUnit_map {n : ℕ} (f : ⦋1⦌ ⟶ ⦋n⦌) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    edgeUnit χ ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ) =
      unitAlong χ (toMap σ) (stdSimplex.vertex (f 0)) (stdSimplex.vertex (f 1)) := by
  refine (unitAlong_comp χ (toMap σ) (simplexMap f.toOrderHom) _ _).trans ?_
  exact congrArg₂ _ (stdSimplex.map_vertex _ _) (stdSimplex.map_vertex _ _)

/-- The unit of an edge of a face. -/
theorem edgeUnit_map_map {m n : ℕ} (g : ⦋1⦌ ⟶ ⦋m⦌) (f : ⦋m⦌ ⟶ ⦋n⦌)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    edgeUnit χ ((TopCat.toSSet.obj (TopCat.of X)).map g.op
        ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ)) =
      unitAlong χ (toMap σ) (stdSimplex.vertex (f (g 0))) (stdSimplex.vertex (f (g 1))) := by
  refine (edgeUnit_map χ g _).trans
    ((unitAlong_comp χ (toMap σ) (simplexMap f.toOrderHom) _ _).trans ?_)
  exact congrArg₂ _ (stdSimplex.map_vertex _ _) (stdSimplex.map_vertex _ _)

/-- The unit of a path depends only on its points. -/
theorem map_fromPath_congr {x y x' y' : X} (γ : Path x y) (γ' : Path x' y')
    (h : ∀ t, γ t = γ' t) :
    (χ.map (FundamentalGroupoid.fromPath (.mk γ)) : Rˣ) =
      χ.map (FundamentalGroupoid.fromPath (.mk γ')) := by
  obtain rfl : x = x' := by simpa using h 0
  obtain rfl : y = y' := by simpa using h 1
  obtain rfl : γ = γ' := Path.ext (funext h)
  rfl

/-- A point of the standard edge is the point of the straight path at its second coordinate. -/
theorem segment_vertex (s : stdSimplex ℝ (Fin 2)) :
    Published2.LocalCoefficients.segment (stdSimplex.vertex 0) (stdSimplex.vertex 1)
      ⟨s 1, coord_one_mem s⟩ = s := by
  have h : s 0 = 1 - s 1 := eq_sub_of_add_eq (stdSimplex.add_eq_one s)
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  · simp [Published2.LocalCoefficients.segment]
    exact h.symm
  · simp [Published2.LocalCoefficients.segment]
    rfl

/-- The unit of the edge of a path. -/
theorem edgeUnit_ofPath {x y : X} (γ : Path x y) :
    edgeUnit χ (ofPath γ) = χ.map (FundamentalGroupoid.fromPath (.mk γ)) := by
  refine map_fromPath_congr χ _ γ fun t => ?_
  refine (toMap_ofPath γ _).trans (congrArg γ (Subtype.ext ?_))
  change ((1 - (t : ℝ)) • (Pi.single 0 1 : Fin 2 → ℝ) + (t : ℝ) • (Pi.single 1 1 : Fin 2 → ℝ)) 1 = t
  simp

/-- **Systems of rank one.** Units on the singular edges come from a system of rank one exactly when
they multiply along the sides of every singular triangle, and then from only one. -/
theorem existsUnique_edgeUnit_iff (v : singularCochain X Rˣ 1) :
    (∃! χ : FundamentalGroupoid X ⥤ SingleObj Rˣ, edgeUnit χ = v) ↔
      ∀ σ, v ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ) =
        v ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ) *
          v ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) := by
  constructor
  · rintro ⟨χ, rfl, -⟩ σ
    refine (edgeUnit_map χ (SimplexCategory.δ 1) σ).trans
      ((unitAlong_mul χ _ _ (stdSimplex.vertex 1) _).trans ?_)
    exact (congrArg₂ (· * ·) (edgeUnit_map χ (SimplexCategory.δ 2) σ)
      (edgeUnit_map χ (SimplexCategory.δ 0) σ)).symm
  · intro hv
    let φ : SingularCochain.oneCocycles X (Additive Rˣ) :=
      ⟨fun e => Additive.ofMul (v e), fun σ => by
        beta_reduce
        rw [hv σ, ofMul_mul]
        abel⟩
    let χ : FundamentalGroupoid X ⥤ SingleObj Rˣ :=
      { obj _ := SingleObj.star _
        map p := (SingularCochain.pathValue φ p).toMul
        map_id x := SingularCochain.pathValue_refl φ x.as
        map_comp p q := (congrArg Additive.toMul (SingularCochain.pathValue_trans φ p q)).trans
          (mul_comm _ _) }
    refine ⟨χ, funext fun e => congrArg v (ext_toMap fun s => ?_), fun χ' h => ?_⟩
    · exact (toMap_ofPath _ s).trans (congrArg (toMap e) (segment_vertex s))
    · refine Functor.hext (fun _ => rfl) fun x y p => heq_of_eq ?_
      obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
      exact (edgeUnit_ofPath χ' γ).symm.trans (congrFun h _)

/-- The unit of the first edge of a simplex. -/
theorem edgeUnit_firstEdge {k : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k + 1⦌) :
    edgeUnit χ (Knot.CassonGordon.firstEdge σ) =
      unitAlong χ (toMap σ) (stdSimplex.vertex 0) (stdSimplex.vertex 1) := by
  refine (edgeUnit_map χ (frontFace 1 (k + 1)) σ).trans ?_
  congr 2

open scoped Classical in
/-- The chains with coefficients in the ring are the chains with coefficients in a system of rank
one. -/
def toChain (k : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌ →₀ R) ≃ₗ[R] Chain (ofUnits χ) k :=
  (Finsupp.domLCongr (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋k⦌))).trans
    (finsuppLequivDFinsupp (M := R) R)

open scoped Classical in
/-- A single simplex with a coefficient. -/
theorem toChain_single {k : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) (r : R) :
    toChain χ k (Finsupp.single σ r) = DFinsupp.single (toMap σ) r := by
  exact (congrArg (finsuppLequivDFinsupp (M := R) R) (Finsupp.domLCongr_single _ σ r)).trans
    (Finsupp.toDFinsupp_single _ _)

/-- **The twisted boundary.**  When the multipliers are the units of a system of rank one, the
boundary is that of the chains with coefficients in this system. -/
theorem toChain_twistedBoundary (k : ℕ)
    (c : (TopCat.toSSet.obj (TopCat.of X)) _⦋k + 1⦌ →₀ R) :
    toChain χ k (Knot.CassonGordon.twistedBoundary (fun e => (edgeUnit χ e : R)) (k + 1) c) =
      boundary (ofUnits χ) k (toChain χ (k + 1) c) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add c d hc hd => rw [map_add, map_add, hc, hd, map_add, map_add]
  | single σ r =>
    rw [Knot.CassonGordon.twistedBoundary, Finsupp.linearCombination_single, toChain_single]
    refine Eq.trans ?_ (boundary_ofUnits_single χ (toMap σ) r).symm
    rw [smul_add, map_add, Finset.smul_sum, map_sum]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
    · rw [Finsupp.smul_single, toChain_single, edgeUnit_firstEdge, smul_eq_mul, mul_comm]
      rfl
    · rw [smul_comm, map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one, toChain_single]
      rfl

/-- The cochains with values in the ring are the cochains with coefficients in a system of rank
one. -/
def toCochain (k : ℕ) : singularCochain X R k ≃ₗ[R] Cochain (ofUnits χ) k :=
  LinearEquiv.funCongrLeft R R (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋k⦌)).symm

/-- **The twisted differential.**  When the multipliers are the inverse units of a system of rank
one, the differential is the coboundary of the cochains with coefficients in this system. -/
theorem toCochain_twistedDifferential (k : ℕ) (φ : singularCochain X R k) :
    toCochain χ (k + 1)
        (Knot.CassonGordon.twistedDifferential (fun e => (((edgeUnit χ e)⁻¹ : Rˣ) : R)) k φ) =
      coboundary (ofUnits χ) k (toCochain χ k φ) := by
  funext σ
  have h (i : Fin (k + 2)) : coalong (ofUnits χ) (simplexMap i.succAbove) (toCochain χ k φ) σ =
      ((unitAlong χ σ (stdSimplex.vertex (i.succAbove 0)) (stdSimplex.vertex 0) : R) *
        φ ((TopCat.toSSet.obj (TopCat.of X)).δ i (ofMap σ)) : R) := by
    refine (transport_ofUnits χ σ _ _ _).trans ?_
    rw [show simplexMap i.succAbove (stdSimplex.vertex 0) = stdSimplex.vertex (i.succAbove 0) from
      stdSimplex.map_vertex _ _]
    rfl
  have h0 : unitAlong χ σ (stdSimplex.vertex 1) (stdSimplex.vertex 0) =
      (unitAlong χ σ (stdSimplex.vertex 0) (stdSimplex.vertex 1))⁻¹ :=
    eq_inv_of_mul_eq_one_left ((unitAlong_mul χ σ _ _ _).symm.trans (unitAlong_self χ σ _))
  have hc : coboundary (ofUnits χ) k (toCochain χ k φ) σ = ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
      coalong (ofUnits χ) (simplexMap i.succAbove) (toCochain χ k φ) σ := by
    rw [coboundary, LinearMap.sum_apply, Finset.sum_apply]
    rfl
  refine Eq.trans ?_ (hc.trans (Fin.sum_univ_succ _)).symm
  change (((edgeUnit χ (Knot.CassonGordon.firstEdge (ofMap σ)))⁻¹ : Rˣ) : R) *
      φ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 (ofMap σ)) +
    ∑ i : Fin (k + 1), ((-1 : ℤ) ^ (i.succ : ℕ)) •
      φ ((TopCat.toSSet.obj (TopCat.of X)).δ i.succ (ofMap σ)) = _
  refine congrArg₂ (fun a b : R => a + b) ?_ (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
  · refine Eq.trans ?_ ((one_smul ℤ _).trans (h 0)).symm
    rw [edgeUnit_firstEdge, toMap_ofMap, ← h0]
    rfl
  · refine Eq.trans ?_ (h i.succ).symm
    rw [Fin.succ_succAbove_zero, unitAlong_self, Units.val_one, one_mul]

end Edges

section Pair

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]
  (χ : FundamentalGroupoid X ⥤ SingleObj Rˣ)

/-- The relative cochains of the proof are those with coefficients in the system. -/
theorem map_ker_restrictCochain (S : Set X) (k : ℕ) :
    (LinearMap.ker (Knot.CassonGordon.restrictCochain (R := R) S k)).map
        (toCochain χ k).toLinearMap =
      Published2.LocalCoefficients.relativeCochains (ofUnits χ) S k := by
  ext c
  obtain ⟨φ, rfl⟩ := (toCochain χ k).surjective c
  refine (Submodule.mem_map_equiv (e := toCochain χ k) _).trans ?_
  rw [LinearEquiv.symm_apply_apply, LinearMap.mem_ker,
    Knot.CassonGordon.restrictCochain_eq_zero_iff, mem_relativeCochains_iff_forall]
  refine ⟨fun h σ hσ => h (ofMap σ) fun s => ?_, fun h σ hσ => ?_⟩
  · rw [toMap_ofMap]
    exact hσ ⟨s, rfl⟩
  · rw [← ofMap_toMap σ]
    exact h (toMap σ) (Set.range_subset_iff.2 hσ)

/-- **The twisted cocycles of a pair** are the relative cocycles with coefficients in the system. -/
theorem map_relativeTwistedCocycles (S : Set X) (k : ℕ) :
    (Knot.CassonGordon.relativeTwistedCocycles (fun e => (((edgeUnit χ e)⁻¹ : Rˣ) : R)) S k).map
        (toCochain χ k).toLinearMap =
      Published2.LocalCoefficients.relativeCochains (ofUnits χ) S k ⊓
        LinearMap.ker (coboundary (ofUnits χ) k) := by
  rw [Knot.CassonGordon.relativeTwistedCocycles, Submodule.map_inf _ (toCochain χ k).injective,
    map_ker_restrictCochain]
  congr 1
  ext c
  obtain ⟨φ, rfl⟩ := (toCochain χ k).surjective c
  refine (Submodule.mem_map_equiv (e := toCochain χ k) _).trans ?_
  rw [LinearEquiv.symm_apply_apply, LinearMap.mem_ker, LinearMap.mem_ker,
    ← toCochain_twistedDifferential, LinearEquiv.map_eq_zero_iff]

/-- **The twisted coboundaries of a pair** are the coboundaries of the relative cochains with
coefficients in the system. -/
theorem map_relativeTwistedCoboundaries (S : Set X) (k : ℕ) :
    (Knot.CassonGordon.relativeTwistedCoboundaries (fun e => (((edgeUnit χ e)⁻¹ : Rˣ) : R)) S k).map
        (toCochain χ (k + 1)).toLinearMap =
      (Published2.LocalCoefficients.relativeCochains (ofUnits χ) S k).map
        (coboundary (ofUnits χ) k) := by
  rw [← map_ker_restrictCochain, ← Submodule.map_comp,
    Knot.CassonGordon.relativeTwistedCoboundaries, ← Submodule.map_comp]
  exact congrArg (Submodule.map · _) (LinearMap.ext (toCochain_twistedDifferential χ k))

end Pair

section Cup

variable {X : Type} [TopologicalSpace X] (χ : FundamentalGroupoid X ⥤ SingleObj ℂˣ)

/-- The system of real vector spaces with fibre `ℂ` in which a path acts by the multiplication with
its unit. -/
def complexSystem : LocalSystem ℝ X where
  obj _ := ModuleCat.of ℝ ℂ
  map γ := ModuleCat.ofHom (LinearMap.mulLeft ℝ (Units.val (χ.map γ)))
  map_id x := by
    rw [χ.map_id, SingleObj.id_as_one, Units.val_one, LinearMap.mulLeft_one]
    rfl
  map_comp γ δ := by
    rw [χ.map_comp, SingleObj.comp_as_mul, Units.val_mul, LinearMap.mulLeft_mul]
    rfl

/-- The transport in the system is the multiplication by the unit of the path. -/
theorem transport_complexSystem {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X))
    (p q : stdSimplex ℝ (Fin (n + 1))) (a : ℂ) :
    (transport (complexSystem χ) σ p q a : ℂ) = (unitAlong χ σ p q : ℂ) * a :=
  rfl

/-- A cochain of the system moved along a map of the vertices. -/
theorem coalong_complexSystem {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (c : C(stdSimplex ℝ (Fin (m + 1)), X) → ℂ) (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    (coalong (complexSystem χ) (simplexMap f) c σ : ℂ) =
      (unitAlong χ σ (stdSimplex.vertex (f 0)) (stdSimplex.vertex 0) : ℂ) *
        c (σ.comp (simplexMap f)) := by
  have h : simplexMap f (stdSimplex.vertex 0) = stdSimplex.vertex (f 0) := stdSimplex.map_vertex _ _
  rw [← h]
  rfl

/-- The hermitian pairing `x * conj y` of the system with itself, when its units have absolute value
one. -/
def hermitianPairing {χ : FundamentalGroupoid X ⥤ SingleObj ℂˣ}
    (hχ : ∀ {x y : FundamentalGroupoid X} (γ : x ⟶ y), ‖Units.val (χ.map γ)‖ = 1) :
    tensor (complexSystem χ) (complexSystem χ) ⟶ constant X (ModuleCat.of ℝ ℂ) where
  app x := ModuleCat.ofHom
    (TensorProduct.lift ((LinearMap.mul ℝ ℂ).compl₂ Complex.conjAe.toLinearMap))
  naturality x y γ := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun (a b : ℂ) => ?_)
    change Units.val (χ.map γ) * a * conj (Units.val (χ.map γ) * b) = a * conj b
    have h : Units.val (χ.map γ) * conj (Units.val (χ.map γ)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hχ γ]
      norm_num
    rw [map_mul]
    linear_combination a * conj b * h

/-- **The twisted intersection number** of two complex cochains is the value of their cup product
for the hermitian pairing of the system. -/
theorem twistedCupValue_eq
    (hχ : ∀ {x y : FundamentalGroupoid X} (γ : x ⟶ y), ‖Units.val (χ.map γ)‖ = 1)
    (z : singularChain X 4) (φ ψ : singularCochain X ℂ 2) :
    Knot.CassonGordon.twistedCupValue (fun e => (((edgeUnit χ e)⁻¹ : ℂˣ) : ℂ)) z φ ψ =
      Finsupp.linearCombination ℤ (fun σ => (cup (hermitianPairing hχ) (p := 2) (q := 2) rfl
        (fun τ => φ (ofMap τ)) (fun τ => ψ (ofMap τ)) (toMap σ) : ℂ)) z := by
  refine congrArg (fun f => Finsupp.linearCombination ℤ f z) (funext fun σ => ?_)
  have h1 := coalong_complexSystem χ (m := 2) (n := 4) (fun i => ⟨i, by omega⟩)
    (fun τ => φ (ofMap τ)) (toMap σ)
  have h2 := coalong_complexSystem χ (m := 2) (n := 4) (fun i => ⟨2 + i, by omega⟩)
    (fun τ => ψ (ofMap τ)) (toMap σ)
  rw [ofMap_comp_simplexMap (frontFace 2 4) fun i => by fin_cases i <;> rfl] at h1
  rw [ofMap_comp_simplexMap (backFace 2 4) fun i => by fin_cases i <;> rfl] at h2
  have h3 : edgeUnit χ ((TopCat.toSSet.obj (TopCat.of X)).δ 1
      ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 2 4).op σ)) =
        unitAlong χ (toMap σ) (stdSimplex.vertex 0) (stdSimplex.vertex 2) := by
    exact edgeUnit_map_map χ (SimplexCategory.δ 1) (frontFace 2 4) σ
  have h4 : (unitAlong χ (toMap σ) (stdSimplex.vertex 0) (stdSimplex.vertex 2))⁻¹ =
      unitAlong χ (toMap σ) (stdSimplex.vertex 2) (stdSimplex.vertex 0) :=
    (eq_inv_of_mul_eq_one_left
      ((unitAlong_mul χ (toMap σ) _ _ _).symm.trans (unitAlong_self χ _ _))).symm
  rw [show unitAlong χ (toMap σ) (stdSimplex.vertex (⟨(0 : Fin 3), by omega⟩ : Fin 5))
    (stdSimplex.vertex 0) = 1 from unitAlong_self χ _ _, Units.val_one, one_mul] at h1
  refine Eq.trans ?_ (congrArg₂ (fun a b : ℂ => a * conj b) h1 h2).symm
  beta_reduce
  rw [h3, h4]
  rfl

end Cup

end Published3.Links.LocalCoefficients
