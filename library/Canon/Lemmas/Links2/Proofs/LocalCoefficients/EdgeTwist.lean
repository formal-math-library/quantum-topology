import Canon.Lemmas.Links2.LocalCoefficients.RankOne
import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted
import Canon.Published2.LocalCoefficients.Subspace

/-!
# Local systems of rank one, given by a unit on each singular edge

A system of local coefficients of rank one on a space `X` over a commutative ring `R` is given by
a functor from the fundamental groupoid of `X` to the group of units of `R`.  The same system is
given by a unit for each singular `1`-simplex of `X`, with one condition for each singular
triangle: the unit of the edge from the vertex `0` to the vertex `2` is the product of the units of
the other two edges.  This file proves that the two descriptions agree, and that they have the same
pullbacks, constant system, duals, singular chains and boundary.
-/

noncomputable section

open CategoryTheory Canon

namespace Published2.Links.LocalCoefficients

open Published2.LocalCoefficients

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : Type} [CommRing R]

/-! ### From units on edges to units on homotopy classes of paths -/

/-- A constant path has the unit `1`. -/
theorem val_refl (θ : EdgeTwist X R) (a : X) :
    θ.val (Hurewicz.pathSimplex (Path.refl a)) = 1 :=
  mul_eq_left.1 (θ.val_face_one (ContinuousMap.const _ a)).symm

/-- The unit of a concatenation of paths is the product of their units. -/
theorem val_trans (θ : EdgeTwist X R) {a b c : X} (p : Path a b) (q : Path b c) :
    θ.val (Hurewicz.pathSimplex (p.trans q)) =
      θ.val (Hurewicz.pathSimplex p) * θ.val (Hurewicz.pathSimplex q) := by
  obtain ⟨f, e1, e0, e2⟩ := Hurewicz.exists_triangle_trans p q
  rw [← e1, ← e0, ← e2]
  exact θ.val_face_one f

/-- Homotopic paths have the same unit. -/
theorem val_eq_of_homotopic (θ : EdgeTwist X R) {a b : X} {p q : Path a b} (h : p.Homotopic q) :
    θ.val (Hurewicz.pathSimplex p) = θ.val (Hurewicz.pathSimplex q) := by
  obtain ⟨f, g, f0, f2, g0, g2, e⟩ := Hurewicz.exists_triangles_homotopic h
  have hf : θ.val (f.comp (Hurewicz.face 1)) =
      θ.val (f.comp (Hurewicz.face 2)) * θ.val (f.comp (Hurewicz.face 0)) := θ.val_face_one f
  have hg : θ.val (g.comp (Hurewicz.face 1)) =
      θ.val (g.comp (Hurewicz.face 2)) * θ.val (g.comp (Hurewicz.face 0)) := θ.val_face_one g
  rw [f0, f2, val_refl, mul_one] at hf
  rw [g0, g2, val_refl, one_mul] at hg
  rw [← hf, ← hg, e]

/-- The reversed path has the inverse unit. -/
theorem val_symm (θ : EdgeTwist X R) {a b : X} (p : Path a b) :
    θ.val (Hurewicz.pathSimplex p.symm) = (θ.val (Hurewicz.pathSimplex p))⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← val_trans, val_eq_of_homotopic θ (Path.Homotopic.symm_trans p),
    val_refl]

/-- The functor from the fundamental groupoid to the units which sends the class of a path to the
unit of the path. -/
def unitsFunctor (θ : EdgeTwist X R) : FundamentalGroupoid X ⥤ SingleObj Rˣ where
  obj _ := SingleObj.star Rˣ
  map γ := _root_.Quotient.liftOn γ (fun p => θ.val (Hurewicz.pathSimplex p))
    fun _ _ => val_eq_of_homotopic θ
  map_id x := val_refl θ x.as
  map_comp γ δ := _root_.Quotient.inductionOn₂ γ δ fun p q => (val_trans θ p q).trans (mul_comm _ _)

/-! ### From units on homotopy classes of paths to units on edges -/

/-- The units of straight paths are multiplicative. -/
theorem unitAlong_mul (χ : FundamentalGroupoid X ⥤ SingleObj Rˣ) {n : ℕ}
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (p q r : stdSimplex ℝ (Fin (n + 1))) :
    unitAlong χ σ p r = unitAlong χ σ p q * unitAlong χ σ q r := by
  have h : (unitAlong χ σ q r : R) * ((unitAlong χ σ p q : R) * 1) = (unitAlong χ σ p r : R) * 1 :=
    transport_transport (ofUnits χ) σ p q r (1 : R)
  rw [mul_one, mul_one, mul_comm] at h
  exact Units.ext (h.symm.trans (Units.val_mul _ _).symm)

/-- The unit of a straight path in a composite `σ ∘ α` is the unit in `σ` of the straight path
between the images of its ends. -/
theorem unitAlong_comp (χ : FundamentalGroupoid X ⥤ SingleObj Rˣ) {m n : ℕ}
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X))
    (α : C(stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (n + 1))))
    (p q : stdSimplex ℝ (Fin (m + 1))) :
    unitAlong χ (σ.comp α) p q = unitAlong χ σ (α p) (α q) := by
  have h : (unitAlong χ (σ.comp α) p q : R) * 1 = (unitAlong χ σ (α p) (α q) : R) * 1 :=
    LinearMap.congr_fun (transport_comp (ofUnits χ) σ α p q) (1 : R)
  rw [mul_one, mul_one] at h
  exact Units.ext h

/-- The units on edges given by a functor to the units: an edge has the unit of its path. -/
def edgeTwist (χ : FundamentalGroupoid X ⥤ SingleObj Rˣ) : EdgeTwist X R where
  val σ := unitAlong χ σ (stdSimplex.vertex 0) (stdSimplex.vertex 1)
  val_face_one σ := by
    have h : ∀ i : Fin 3, unitAlong χ (σ.face i) (stdSimplex.vertex 0) (stdSimplex.vertex 1) =
        unitAlong χ σ (stdSimplex.vertex (i.succAbove 0)) (stdSimplex.vertex (i.succAbove 1)) := by
      intro i
      rw [SingularSimplex.face, unitAlong_comp]
      congr 1 <;> exact stdSimplex.map_vertex _ _
    rw [h, h, h]
    exact unitAlong_mul χ σ _ _ _

/-- A functor to the units gives the same unit to two paths with the same points. -/
theorem map_eq_of_forall (χ : FundamentalGroupoid X ⥤ SingleObj Rˣ) {a b a' b' : X} (p : Path a b)
    (q : Path a' b') (h : ∀ t, p t = q t) :
    (χ.map (FundamentalGroupoid.fromPath (.mk p)) : Rˣ) =
      χ.map (FundamentalGroupoid.fromPath (.mk q)) := by
  obtain rfl : a = a' := p.source.symm.trans ((h 0).trans q.source)
  obtain rfl : b = b' := p.target.symm.trans ((h 1).trans q.target)
  obtain rfl : p = q := Path.ext (funext h)
  rfl

/-- The straight path between two points of a simplex, read as an edge of the simplex. -/
theorem pathSimplex_segment {n : ℕ} (σ : SingularSimplex X n) (p q : ClosedSimplex n) :
    Hurewicz.pathSimplex ((segment p q).map σ.continuous) = σ.comp (affineSimplex ![p, q]) := by
  refine ContinuousMap.ext fun t => congrArg σ (Subtype.ext ?_)
  have h : 1 - t.1 1 = t.1 0 := by
    have := t.2.2
    rw [Fin.sum_univ_two] at this
    linarith
  show (1 - t.1 1) • p.1 + t.1 1 • q.1 = ∑ i, t.1 i • (![p, q] i).1
  rw [Fin.sum_univ_two, h]
  rfl

/-- The unit which a system of units on edges gives to a straight path inside a simplex. -/
theorem unitAlong_unitsFunctor (θ : EdgeTwist X R) {n : ℕ} (σ : SingularSimplex X n)
    (p q : ClosedSimplex n) : unitAlong (unitsFunctor θ) σ p q = θ.segment σ p q :=
  congrArg θ.val (pathSimplex_segment σ p q)

/-- An edge is the straight path between its ends. -/
theorem segment_vertex (θ : EdgeTwist X R) (σ : SingularSimplex X 1) :
    θ.segment σ (stdSimplex.vertex 0) (stdSimplex.vertex 1) = θ.val σ := by
  refine congrArg θ.val (ContinuousMap.ext fun t => congrArg σ ?_)
  rw [← affineSimplex_simplexVertex t]
  congr 2
  · funext i
    fin_cases i <;> rfl
  · exact affineSimplex_simplexVertex t

/-- Two systems of units on edges are equal when they give the same unit to every edge. -/
theorem edgeTwist_ext : ∀ {θ θ' : EdgeTwist X R}, (∀ σ, θ.val σ = θ'.val σ) → θ = θ'
  | ⟨_, _⟩, ⟨_, _⟩, h => by obtain rfl := funext h; rfl

/-- **The two descriptions agree.**  A unit for each singular edge, multiplicative around each
singular triangle, is the same thing as a functor from the fundamental groupoid to the group of
units. -/
def edgeTwistEquiv : EdgeTwist X R ≃ (FundamentalGroupoid X ⥤ SingleObj Rˣ) where
  toFun := unitsFunctor
  invFun := edgeTwist
  left_inv θ :=
    edgeTwist_ext fun σ => (unitAlong_unitsFunctor θ σ _ _).trans (segment_vertex θ σ)
  right_inv χ := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun x y γ => ?_
    induction γ using _root_.Quotient.inductionOn with | _ p => ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine map_eq_of_forall χ _ p fun t => ?_
    show p _ = p t
    refine congrArg p (Subtype.ext ?_)
    show (1 - (t : ℝ)) * (stdSimplex.vertex (S := ℝ) (0 : Fin 2)).1 1 +
      t * (stdSimplex.vertex (S := ℝ) (1 : Fin 2)).1 1 = t
    simp

/-- **The system of rank one of a system of units on edges**, `EdgeTwist`: every fibre is `R`, and
the class of a path acts by the multiplication by the unit of the path. -/
theorem ofUnits_edgeTwistEquiv_map (θ : EdgeTwist X R) {a b : X} (p : Path a b) (r : R) :
    ((ofUnits (edgeTwistEquiv θ)).map (FundamentalGroupoid.fromPath (.mk p))).hom r =
      (θ.val (Hurewicz.pathSimplex p) : R) * r :=
  rfl

/-! ### Pullback, the constant system and the dual -/

/-- **Pullback.**  The units on edges pulled back along a continuous map, `EdgeTwist.comap`, give
the pullback of the system of rank one, for every continuous map. -/
theorem ofUnits_comap (θ : EdgeTwist Y R) (f : C(X, Y)) :
    ofUnits (edgeTwistEquiv (θ.comap f)) = pullback f (ofUnits (edgeTwistEquiv θ)) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun x y γ => ?_
  induction γ using _root_.Quotient.inductionOn with | _ p => ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **The constant system.**  The units on edges which are all `1`, `EdgeTwist.trivial`, give the
constant system with fibre `R`. -/
theorem ofUnits_trivial :
    ofUnits (edgeTwistEquiv (EdgeTwist.trivial X R)) = constant X (ModuleCat.of R R) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun x y γ => ?_
  induction γ using _root_.Quotient.inductionOn with | _ p => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact ModuleCat.hom_ext (LinearMap.ext fun r => one_mul (M := R) r)

/-- **The dual.**  The inverse units on edges, `EdgeTwist.inv`, give the dual of the system of rank
one: a linear form on the fibre `R` corresponds to its value at `1`. -/
def dualIso (θ : EdgeTwist X R) :
    dual (ofUnits (edgeTwistEquiv θ)) ≅ ofUnits (edgeTwistEquiv θ.inv) :=
  NatIso.ofComponents (fun _ => (LinearMap.ringLmapEquivSelf R R R).toModuleIso) fun {x y} γ => by
    induction γ using _root_.Quotient.inductionOn with | _ p => ?_
    refine ModuleCat.hom_ext (LinearMap.ext fun (φ : R →ₗ[R] R) => ?_)
    show φ ((θ.val (Hurewicz.pathSimplex p.symm) : R) * 1) =
      ((θ.val (Hurewicz.pathSimplex p))⁻¹ : Rˣ) * φ 1
    rw [val_symm, ← smul_eq_mul, map_smul, smul_eq_mul]

/-! ### Singular chains and their boundary -/

/-- The singular chains with a coefficient in `R` on each simplex are the singular chains with
coefficients in the system of rank one. -/
def chainEquiv (θ : EdgeTwist X R) (n : ℕ) :
    TwistedChains X R n ≃ₗ[R] Chain (ofUnits (edgeTwistEquiv θ)) n := by
  classical exact finsuppLequivDFinsupp R

open scoped Classical in
/-- The chain of a single simplex with a coefficient. -/
theorem chainEquiv_single (θ : EdgeTwist X R) {n : ℕ} (σ : SingularSimplex X n) (a : R) :
    chainEquiv θ n (Finsupp.single σ a) = DFinsupp.single σ a :=
  Finsupp.toDFinsupp_single σ a

/-- **The boundary.**  The boundary of singular chains given by the units on edges,
`EdgeTwist.boundary`, is the boundary of singular chains with coefficients in the system of rank
one. -/
theorem chainEquiv_boundary (θ : EdgeTwist X R) (n : ℕ) (c : TwistedChains X R (n + 1)) :
    chainEquiv θ n (θ.boundary n c) =
      boundary (ofUnits (edgeTwistEquiv θ)) n (chainEquiv θ (n + 1) c) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    rw [chainEquiv_single, EdgeTwist.boundary, Finsupp.linearCombination_single, map_smul, map_sum,
      Finset.smul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (boundary_single _ σ _).symm
    have h : (unitAlong (edgeTwistEquiv θ) σ (stdSimplex.vertex 0)
        (simplexMap i.succAbove (stdSimplex.vertex 0)) : R) =
          θ.height σ (simplexVertex (i.succAbove 0)) := by
      rw [show simplexMap i.succAbove (stdSimplex.vertex 0) = simplexVertex (i.succAbove 0) from
        stdSimplex.map_vertex _ _]
      exact congrArg Units.val (unitAlong_unitsFunctor θ σ _ _)
    rw [← map_smul, smul_smul, Finsupp.smul_single, smul_eq_mul, mul_one, chainEquiv_single]
    refine Eq.trans ?_ (DFinsupp.single_smul _ _)
    refine congrArg (DFinsupp.single (σ.face i)) ?_
    have key : ∀ u : R, a * ((-1) ^ (i : ℕ) * u) = (-1 : ℤ) ^ (i : ℕ) • (u * a) := fun u => by
      rw [zsmul_eq_mul]
      push_cast
      ring
    exact (key _).trans (congrArg (fun u : R => (-1 : ℤ) ^ (i : ℕ) • (u * a)) h).symm

/-- **The chains of a subspace.**  For every subset `A` of `X`, the chains which lie in `A`,
`twistedWithin`, are the chains of `A` with coefficients in the system of rank one. -/
theorem chainsIn_comap_chainEquiv (θ : EdgeTwist X R) (A : Set X) (n : ℕ) :
    (chainsIn (ofUnits (edgeTwistEquiv θ)) A n).comap (chainEquiv θ n).toLinearMap =
      twistedWithin R A n := by
  ext c
  rw [twistedWithin, Finsupp.mem_supported]
  exact ⟨fun h σ hσ => h σ (Finsupp.mem_support_iff.1 hσ),
    fun h σ hσ => h (Finsupp.mem_support_iff.2 hσ)⟩

/-- **The small chains.**  For every family `U` of subsets of `X`, the chains whose simplices lie
in a member of the family, `twistedSmall`, are the `U`-small chains with coefficients in the system
of rank one. -/
theorem smallChains_comap_chainEquiv (θ : EdgeTwist X R) {ι : Type*} (U : ι → Set X) (n : ℕ) :
    (smallChains (ofUnits (edgeTwistEquiv θ)) U n).comap (chainEquiv θ n).toLinearMap =
      twistedSmall R U n := by
  ext c
  rw [twistedSmall, Finsupp.mem_supported]
  exact ⟨fun h σ hσ => h σ (Finsupp.mem_support_iff.1 hσ),
    fun h σ hσ => h (Finsupp.mem_support_iff.2 hσ)⟩

end Published2.Links.LocalCoefficients
