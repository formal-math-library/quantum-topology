/-
The homotopy formula for twisted chains.
-/
import Canon.Lemmas.Links2.Proofs.LocalCoefficients.DualityMap

/-!
# The homotopy formula for twisted chains

A homotopy `K` of maps from `X` to `Y` and a twist of `Y` give a chain homotopy between the two maps
of twisted chains, the map at the end being weighted by the units of the tracks of the first
vertices.  So homotopic maps with tracks of unit one agree on twisted homology.

## Main definitions

* `Canon.EdgeTwist.prism`: the chain homotopy.

## Main results

* `Canon.EdgeTwist.boundary_prism`, `Canon.EdgeTwist.boundary_prism_zero`: the homotopy formula.
* `Canon.EdgeTwist.pushEnd_eq_smul`: the map at the end when all the tracks have the same unit.
-/

open Finsupp

noncomputable section

namespace Canon

variable {m n k N : ℕ}

/-- The chains between two affine images of a simplex, by coning from the first vertex. -/
def affinePrism (w w' : Fin (m + 1) → ClosedSimplex N) :
    (k : ℕ) → AffineChains m k →ₗ[ℤ] AffineChains N (k + 1)
  | 0 => linearCombination ℤ fun v => affineCone (affineSimplex w (v 0)) 0
      (single (affineSimplex w' ∘ v) 1 - single (affineSimplex w ∘ v) 1)
  | k + 1 => linearCombination ℤ fun v => affineCone (affineSimplex w (v 0)) (k + 1)
      (single (affineSimplex w' ∘ v) 1 - single (affineSimplex w ∘ v) 1 -
        affinePrism w w' k (affineBoundary m k (single v 1)))

/-- The boundary of the chains between the images of a point. -/
theorem affineBoundary_affinePrism_zero (w w' : Fin (m + 1) → ClosedSimplex N)
    (c : AffineChains m 0) :
    affineBoundary N 0 (affinePrism w w' 0 c) = mapAffine w' 0 c - mapAffine w 0 c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single v a =>
    rw [← smul_single_one v a]
    simp only [map_zsmul, affinePrism, linearCombination_single, one_smul, mapAffine_single,
      affineBoundary_cone_zero, ← smul_sub]
    simp [affineAugmentation]

/-- The boundary of the chains between the two images. -/
theorem affineBoundary_affinePrism (w w' : Fin (m + 1) → ClosedSimplex N) : ∀ (k : ℕ)
    (c : AffineChains m (k + 1)), affineBoundary N (k + 1) (affinePrism w w' (k + 1) c) =
      mapAffine w' (k + 1) c - mapAffine w (k + 1) c -
        affinePrism w w' k (affineBoundary m k c) := by
  have key : ∀ (k : ℕ) (v : Fin (k + 2) → ClosedSimplex m),
      affineBoundary N k (single (affineSimplex w' ∘ v) 1 - single (affineSimplex w ∘ v) 1 -
        affinePrism w w' k (affineBoundary m k (single v 1))) = 0 →
      affineBoundary N (k + 1) (affinePrism w w' (k + 1) (single v 1)) =
        mapAffine w' (k + 1) (single v 1) - mapAffine w (k + 1) (single v 1) -
          affinePrism w w' k (affineBoundary m k (single v 1)) := fun k v h => by
    rw [affinePrism, linearCombination_single, one_smul, affineBoundary_cone, h, map_zero, sub_zero,
      mapAffine_single, mapAffine_single]
  intro k
  induction k with
  | zero =>
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; abel
    | single v a =>
      rw [← smul_single_one v a]
      simp only [map_zsmul]
      rw [key 0 v ?_, smul_sub, smul_sub]
      rw [map_sub, affineBoundary_affinePrism_zero, map_sub, ← mapAffine_single, ← mapAffine_single,
        mapAffine_boundary, mapAffine_boundary, sub_self]
  | succ k ih =>
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; abel
    | single v a =>
      rw [← smul_single_one v a]
      simp only [map_zsmul]
      rw [key (k + 1) v ?_, smul_sub, smul_sub]
      rw [map_sub, ih, map_sub, ← mapAffine_single, ← mapAffine_single, mapAffine_boundary,
        mapAffine_boundary, affineBoundary_boundary, map_zero, sub_zero, sub_self]

/-- The images of a composite with an affine map. -/
theorem affineSimplex_comp_comp (w : Fin (m + 1) → ClosedSimplex N)
    (u : Fin (n + 1) → ClosedSimplex m) (v : Fin (k + 1) → ClosedSimplex n) :
    affineSimplex w ∘ affineSimplex u ∘ v = affineSimplex (affineSimplex w ∘ u) ∘ v :=
  funext fun _ => affineSimplex_affineSimplex w u _

/-- The chains between the images of the image of a simplex. -/
theorem affinePrism_mapAffine (w w' : Fin (m + 1) → ClosedSimplex N)
    (u : Fin (n + 1) → ClosedSimplex m) : ∀ (k : ℕ) (c : AffineChains n k),
    affinePrism w w' k (mapAffine u k c) =
      affinePrism (affineSimplex w ∘ u) (affineSimplex w' ∘ u) k c := by
  intro k
  induction k with
  | zero =>
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single v a =>
      rw [mapAffine_single]
      simp only [affinePrism, linearCombination_single, affineSimplex_comp_comp,
        Function.comp_apply, affineSimplex_affineSimplex]
  | succ k ih =>
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single v a =>
      rw [mapAffine_single]
      simp only [affinePrism, linearCombination_single, affineSimplex_comp_comp,
        Function.comp_apply, affineSimplex_affineSimplex]
      rw [← ih, mapAffine_boundary, mapAffine_single]

/-- The image of the chains between two images. -/
theorem mapAffine_affinePrism (g : Fin (N + 1) → ClosedSimplex n) (w w' : Fin (m + 1) →
    ClosedSimplex N) : ∀ (k : ℕ) (c : AffineChains m k),
    mapAffine g (k + 1) (affinePrism w w' k c) =
      affinePrism (affineSimplex g ∘ w) (affineSimplex g ∘ w') k c := by
  intro k
  induction k with
  | zero =>
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single v a =>
      simp only [affinePrism, linearCombination_single, map_zsmul, mapAffine_cone, map_sub,
        mapAffine_single, affineSimplex_comp_comp, affineSimplex_affineSimplex]
  | succ k ih =>
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single v a =>
      simp only [affinePrism, linearCombination_single, map_zsmul, mapAffine_cone, map_sub,
        mapAffine_single, affineSimplex_comp_comp, affineSimplex_affineSimplex, ih]

/-- An affine map with one value. -/
theorem affineSimplex_const (p : ClosedSimplex N) (t : ClosedSimplex m) :
    affineSimplex (fun _ => p) t = p := by
  refine DFunLike.coe_injective ?_
  rw [coe_affineSimplex, ← Finset.sum_smul, stdSimplex.sum_eq_one, one_smul]

/-- A map on the vertices of a prism given on the two ends. -/
def onEnds {α : Type*} (a b : Fin (n + 1) → α) : Fin (n + 1 + n + 1) → α :=
  (Fin.addCases a b : Fin (n + 1 + (n + 1)) → α)

theorem onEnds_castAdd {α : Type*} (a b : Fin (n + 1) → α) (i : Fin (n + 1)) :
    onEnds a b (Fin.castAdd (n + 1) i) = a i :=
  Fin.addCases_left i

theorem onEnds_natAdd {α : Type*} (a b : Fin (n + 1) → α) (i : Fin (n + 1)) :
    onEnds a b (Fin.natAdd (n + 1) i) = b i :=
  Fin.addCases_right i

/-- Maps on the vertices of a prism which agree on both ends are equal. -/
theorem onEnds_ext {α : Type*} {f g : Fin (n + 1 + n + 1) → α}
    (h : ∀ i : Fin (n + 1), f (Fin.castAdd (n + 1) i) = g (Fin.castAdd (n + 1) i))
    (h' : ∀ i : Fin (n + 1), f (Fin.natAdd (n + 1) i) = g (Fin.natAdd (n + 1) i)) : f = g :=
  funext (Fin.addCases h h' : ∀ i : Fin (n + 1 + (n + 1)), f i = g i)

/-- The vertices of the lower end of the prism on an `n`-simplex. -/
def lowerEnd (n : ℕ) (i : Fin (n + 1)) : ClosedSimplex (n + 1 + n) :=
  simplexVertex (Fin.castAdd (n + 1) i)

/-- The vertices of the upper end of the prism on an `n`-simplex. -/
def upperEnd (n : ℕ) (i : Fin (n + 1)) : ClosedSimplex (n + 1 + n) :=
  simplexVertex (Fin.natAdd (n + 1) i)

/-- The value of an affine map at a vertex of the lower end. -/
theorem affineSimplex_lowerEnd (a b : Fin (n + 1) → ClosedSimplex N) (i : Fin (n + 1)) :
    affineSimplex (onEnds a b) (lowerEnd n i) = a i :=
  (affineSimplex_vertex _ _).trans (onEnds_castAdd a b i)

/-- The value of an affine map at a vertex of the upper end. -/
theorem affineSimplex_upperEnd (a b : Fin (n + 1) → ClosedSimplex N) (i : Fin (n + 1)) :
    affineSimplex (onEnds a b) (upperEnd n i) = b i :=
  (affineSimplex_vertex _ _).trans (onEnds_natAdd a b i)

/-- On the lower end an affine map is the affine map of that end. -/
theorem affineSimplex_onEnds_lower (a b : Fin (n + 1) → ClosedSimplex N) (t : ClosedSimplex n) :
    affineSimplex (onEnds a b) (affineSimplex (lowerEnd n) t) = affineSimplex a t := by
  rw [affineSimplex_affineSimplex]
  congr 2
  exact funext (affineSimplex_lowerEnd a b)

/-- On the upper end an affine map is the affine map of that end. -/
theorem affineSimplex_onEnds_upper (a b : Fin (n + 1) → ClosedSimplex N) (t : ClosedSimplex n) :
    affineSimplex (onEnds a b) (affineSimplex (upperEnd n) t) = affineSimplex b t := by
  rw [affineSimplex_affineSimplex]
  congr 2
  exact funext (affineSimplex_upperEnd a b)

/-- The affine map between the prisms on two simplices. -/
def prismMap (v : Fin (m + 1) → ClosedSimplex n) :
    Fin (m + 1 + m + 1) → ClosedSimplex (n + 1 + n) :=
  onEnds (affineSimplex (lowerEnd n) ∘ v) (affineSimplex (upperEnd n) ∘ v)

/-- An affine map on a prism read on the prism on another simplex. -/
theorem affineSimplex_onEnds_prismMap (a b : Fin (n + 1) → ClosedSimplex N)
    (v : Fin (m + 1) → ClosedSimplex n) (t : ClosedSimplex (m + 1 + m)) :
    affineSimplex (onEnds a b) (affineSimplex (prismMap v) t) =
      affineSimplex (onEnds (affineSimplex a ∘ v) (affineSimplex b ∘ v)) t := by
  rw [affineSimplex_affineSimplex]
  congr 2
  refine onEnds_ext (fun i => ?_) fun i => ?_
  · rw [Function.comp_apply, prismMap, onEnds_castAdd, onEnds_castAdd, Function.comp_apply,
      affineSimplex_onEnds_lower, Function.comp_apply]
  · rw [Function.comp_apply, prismMap, onEnds_natAdd, onEnds_natAdd, Function.comp_apply,
      affineSimplex_onEnds_upper, Function.comp_apply]

/-- The projection of the prism to the simplex. -/
def prismBase (n : ℕ) : C(ClosedSimplex (n + 1 + n), ClosedSimplex n) :=
  affineSimplex (onEnds simplexVertex simplexVertex)

/-- The height in the prism. -/
def prismTime (n : ℕ) : C(ClosedSimplex (n + 1 + n), unitInterval) where
  toFun t := ⟨affineSimplex (onEnds (fun _ => simplexVertex 0) fun _ => simplexVertex 1 :
      Fin (n + 1 + n + 1) → ClosedSimplex 1) t 1, stdSimplex.zero_le _ _, stdSimplex.le_one _ _⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_apply (1 : Fin 2)).comp
      (continuous_subtype_val.comp (ContinuousMap.continuous _))

theorem prismBase_prismMap (v : Fin (m + 1) → ClosedSimplex n) (t : ClosedSimplex (m + 1 + m)) :
    prismBase n (affineSimplex (prismMap v) t) = affineSimplex v (prismBase m t) := by
  rw [prismBase, prismBase, affineSimplex_onEnds_prismMap, affineSimplex_affineSimplex]
  congr 2
  refine onEnds_ext (fun i => ?_) fun i => ?_
  · rw [Function.comp_apply, onEnds_castAdd, onEnds_castAdd, Function.comp_apply,
      affineSimplex_simplexVertex, affineSimplex_vertex]
  · rw [Function.comp_apply, onEnds_natAdd, onEnds_natAdd, Function.comp_apply,
      affineSimplex_simplexVertex, affineSimplex_vertex]

theorem prismTime_prismMap (v : Fin (m + 1) → ClosedSimplex n) (t : ClosedSimplex (m + 1 + m)) :
    prismTime n (affineSimplex (prismMap v) t) = prismTime m t := by
  refine Subtype.ext ?_
  show affineSimplex _ (affineSimplex (prismMap v) t) 1 = affineSimplex _ t 1
  rw [affineSimplex_onEnds_prismMap]
  congr 4
  · exact funext fun i => affineSimplex_const _ _
  · exact funext fun i => affineSimplex_const _ _

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : Type} [CommRing R]
  (K : C(unitInterval × X, Y))

/-- The prism on a singular simplex. -/
def homotopyPrism (σ : SingularSimplex X n) : SingularSimplex Y (n + 1 + n) :=
  K.comp ((prismTime n).prodMk (σ.comp (prismBase n)))

/-- The prism on an affine simplex of a singular simplex. -/
theorem homotopyPrism_comp (σ : SingularSimplex X n) (v : Fin (m + 1) → ClosedSimplex n) :
    homotopyPrism K (σ.comp (affineSimplex v)) =
      (homotopyPrism K σ).comp (affineSimplex (prismMap v)) :=
  ContinuousMap.ext fun t => congrArg K (Prod.ext (prismTime_prismMap v t).symm
    (congrArg σ (prismBase_prismMap v t).symm))

/-- The lower end of the prism on a simplex. -/
theorem homotopyPrism_lower (σ : SingularSimplex X n) :
    (homotopyPrism K σ).comp (affineSimplex (lowerEnd n)) = (K.curry 0).comp σ := by
  refine ContinuousMap.ext fun t => congrArg K (Prod.ext (Subtype.ext ?_) (congrArg σ ?_))
  · show affineSimplex _ (affineSimplex (lowerEnd n) t) 1 = 0
    rw [affineSimplex_onEnds_lower, affineSimplex_const]
    simp [simplexVertex]
  · exact (affineSimplex_onEnds_lower _ _ _).trans (affineSimplex_simplexVertex t)

/-- The upper end of the prism on a simplex. -/
theorem homotopyPrism_upper (σ : SingularSimplex X n) :
    (homotopyPrism K σ).comp (affineSimplex (upperEnd n)) = (K.curry 1).comp σ := by
  refine ContinuousMap.ext fun t => congrArg K (Prod.ext (Subtype.ext ?_) (congrArg σ ?_))
  · show affineSimplex _ (affineSimplex (upperEnd n) t) 1 = 1
    rw [affineSimplex_onEnds_upper, affineSimplex_const]
    simp [simplexVertex]
  · exact (affineSimplex_onEnds_upper _ _ _).trans (affineSimplex_simplexVertex t)

/-- The track of a point. -/
def trackSimplex (x : X) : SingularSimplex Y 1 :=
  K.comp ((⟨fun t => ⟨t 1, stdSimplex.zero_le _ _, stdSimplex.le_one _ _⟩,
    Continuous.subtype_mk ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val) _⟩ :
      C(ClosedSimplex 1, unitInterval)).prodMk (ContinuousMap.const _ x))

/-- The straight path between the ends over a vertex of a prism is a track. -/
theorem homotopyPrism_comp_track (σ : SingularSimplex X n) (i : Fin (n + 1)) :
    (homotopyPrism K σ).comp (affineSimplex ![lowerEnd n i, upperEnd n i]) =
      trackSimplex K (σ (simplexVertex i)) := by
  refine ContinuousMap.ext fun t => congrArg K (Prod.ext (Subtype.ext ?_) (congrArg σ ?_))
  · show affineSimplex _ (affineSimplex ![lowerEnd n i, upperEnd n i] t) 1 = t 1
    rw [affineSimplex_affineSimplex]
    conv_rhs => rw [← affineSimplex_simplexVertex t]
    congr 3
    funext j
    fin_cases j
    · exact affineSimplex_lowerEnd _ _ _
    · exact affineSimplex_upperEnd _ _ _
  · refine (affineSimplex_affineSimplex _ _ _).trans ?_
    rw [← affineSimplex_const (simplexVertex i) t]
    congr 2
    funext j
    fin_cases j
    · exact affineSimplex_lowerEnd _ _ _
    · exact affineSimplex_upperEnd _ _ _

namespace EdgeTwist

variable (θ : EdgeTwist Y R)

/-- The chain homotopy of a homotopy. -/
def prism (k : ℕ) : TwistedChains X R k →ₗ[R] TwistedChains Y R (k + 1) :=
  linearCombination R fun σ => θ.realize (homotopyPrism K σ) (k + 1)
    (affinePrism (lowerEnd k) (upperEnd k) k (idAffine k))

/-- The map of twisted chains at the end of a homotopy, weighted by the units of the tracks. -/
def pushEnd (k : ℕ) : TwistedChains X R k →ₗ[R] TwistedChains Y R k :=
  linearCombination R fun σ => (θ.val (trackSimplex K (σ (simplexVertex 0))) : R) •
    single ((K.curry 1).comp σ) 1

/-- The unit at the first vertex of the upper end is that of the track. -/
theorem height_homotopyPrism (σ : SingularSimplex X n) :
    θ.height (homotopyPrism K σ) (upperEnd n 0) = θ.val (trackSimplex K (σ (simplexVertex 0))) := by
  rw [height, segment, ← homotopyPrism_comp_track]
  rfl

/-- The difference of the ends of a prism. -/
theorem realize_ends (σ : SingularSimplex X k) :
    θ.realize (homotopyPrism K σ) k
        (mapAffine (upperEnd k) k (idAffine k) - mapAffine (lowerEnd k) k (idAffine k)) =
      θ.pushEnd K k (single σ 1) - pushTwisted R (K.curry 0) k (single σ 1) := by
  rw [map_sub, realize_mapAffine, realize_mapAffine, realize_idAffine, realize_idAffine,
    homotopyPrism_upper, homotopyPrism_lower, height_homotopyPrism, pushTwisted_single, pushEnd,
    linearCombination_single, one_smul,
    show lowerEnd k 0 = simplexVertex 0 from rfl, height_zero, Units.val_one, one_smul]

/-- The prism on the boundary of a simplex. -/
theorem realize_prism_boundary (σ : SingularSimplex X (k + 1)) :
    θ.realize (homotopyPrism K σ) (k + 1) (affinePrism (lowerEnd (k + 1)) (upperEnd (k + 1)) k
        (affineBoundary (k + 1) k (idAffine (k + 1)))) =
      θ.prism K k ((θ.comap (K.curry 0)).boundary k (single σ 1)) := by
  have hu : ∀ i : Fin (k + 2), affinePrism (lowerEnd (k + 1)) (upperEnd (k + 1)) k
      (single (simplexVertex ∘ i.succAbove) 1) = mapAffine (prismMap (simplexVertex ∘ i.succAbove))
        (k + 1) (affinePrism (lowerEnd k) (upperEnd k) k (idAffine k)) := fun i => by
    rw [← mapAffine_idAffine, affinePrism_mapAffine, mapAffine_affinePrism]
    congr 1
    · congr 1
      · exact (funext fun j => affineSimplex_lowerEnd _ _ _).symm
      · exact (funext fun j => affineSimplex_upperEnd _ _ _).symm
  have hh : ∀ p, θ.height (homotopyPrism K σ) (affineSimplex (lowerEnd (k + 1)) p) =
      (θ.comap (K.curry 0)).height σ p := fun p => by
    rw [← height_affine, show lowerEnd (k + 1) 0 = simplexVertex 0 from rfl, height_zero, one_mul,
      homotopyPrism_lower]
    rfl
  have hf : ∀ i : Fin (k + 2), σ.comp (affineSimplex (simplexVertex ∘ i.succAbove)) =
      SingularSimplex.face σ i := fun i =>
    ContinuousMap.ext fun t => congrArg σ (map_eq_affineSimplex i.succAbove t).symm
  rw [idAffine, affineBoundary, linearCombination_single, one_smul, boundary,
    linearCombination_single, one_smul, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul, hu, realize_mapAffine, ← homotopyPrism_comp, hf, map_smul, prism,
    linearCombination_single, one_smul, mul_smul, ← Int.cast_smul_eq_zsmul R, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  congr 2
  exact congrArg Units.val ((congrArg _ (onEnds_castAdd _ _ 0)).trans (hh _))

/-- **The homotopy formula** in degree zero. -/
theorem boundary_prism_zero (c : TwistedChains X R 0) :
    θ.boundary 0 (θ.prism K 0 c) = θ.pushEnd K 0 c - pushTwisted R (K.curry 0) 0 c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single σ a =>
    rw [← smul_single_one σ a]
    simp only [map_smul, ← smul_sub]
    rw [prism, linearCombination_single, one_smul, ← realize_boundary,
      affineBoundary_affinePrism_zero, realize_ends]

/-- **The homotopy formula.** -/
theorem boundary_prism (c : TwistedChains X R (k + 1)) :
    θ.boundary (k + 1) (θ.prism K (k + 1) c) +
        θ.prism K k ((θ.comap (K.curry 0)).boundary k c) =
      θ.pushEnd K (k + 1) c - pushTwisted R (K.curry 0) (k + 1) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [add_add_add_comm, hx, hy]; abel
  | single σ a =>
    rw [← smul_single_one σ a]
    simp only [map_smul, ← smul_sub, ← smul_add]
    rw [prism, linearCombination_single, one_smul, ← realize_boundary,
      affineBoundary_affinePrism, map_sub, realize_ends, realize_prism_boundary, sub_add_cancel]

/-- The chain homotopy of a homotopy that carries `A` into `B`. -/
theorem prism_mem_within {A : Set X} {B : Set Y} (h : ∀ t, ∀ x ∈ A, K (t, x) ∈ B)
    {c : TwistedChains X R k} (hc : c ∈ twistedWithin R A k) :
    θ.prism K k c ∈ twistedWithin R B (k + 1) := by
  rw [prism, linearCombination_apply, Finsupp.sum]
  refine sum_mem fun σ hσ => Submodule.smul_mem _ _ (θ.realize_mem _ fun v _ => ?_)
  rintro _ ⟨t, rfl⟩
  exact h _ _ (hc hσ ⟨_, rfl⟩)

/-- The ends of a homotopy give cycles that differ by a boundary. -/
theorem boundary_prism_of_boundary_eq_zero {c : TwistedChains X R (k + 1)}
    (hc : (θ.comap (K.curry 0)).boundary k c = 0) :
    θ.boundary (k + 1) (θ.prism K (k + 1) c) =
      θ.pushEnd K (k + 1) c - pushTwisted R (K.curry 0) (k + 1) c := by
  rw [← θ.boundary_prism K c, hc, map_zero, add_zero]

/-- The end of a homotopy whose tracks all have the same unit. -/
theorem pushEnd_eq_smul {u : Rˣ} (h : ∀ x, θ.val (trackSimplex K x) = u)
    (c : TwistedChains X R k) :
    θ.pushEnd K k c = (u : R) • pushTwisted R (K.curry 1) k c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | single σ a =>
    rw [pushEnd, linearCombination_single, h, pushTwisted_single, smul_smul, smul_single,
      smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

end EdgeTwist

end Canon

end
