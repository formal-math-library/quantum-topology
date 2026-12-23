import Canon.Lemmas.Links2.LocalCoefficients.Chains
import Canon.Published2.LocalCoefficients.Homotopy

/-!
# Local coefficients on the image of a simply connected space

A map `Q` from a simply connected space `P`, such as the prism `I × Δⁿ`, to a space `Y` with a
system of local coefficients identifies the fibres over all points of the image.  An element of one
fibre therefore gives a coefficient for the image of every singular simplex of `P`, and the boundary
of such a simplex is the usual alternating sum of the faces.  The prism operator with local
coefficients is of this kind.

## Main results

* `Published2.LocalCoefficients.boundary_modelSingle`: the boundary of the image of a simplex of
  `P`.
* `Published2.LocalCoefficients.prismOperator_single`: the prism operator on a single simplex.
-/

universe u u' v w

open CategoryTheory

noncomputable section

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {Y : Type u'} [TopologicalSpace Y] (L : LocalSystem.{u', v, w} R Y)

section Model

variable {P : Type*} [TopologicalSpace P] [SimplyConnectedSpace P]

/-- The transport between the fibres over two points of the image of a simply connected space. -/
def modelTransport (Q : C(P, Y)) (p q : P) : L.obj ⟨Q p⟩ →ₗ[R] L.obj ⟨Q q⟩ :=
  (L.map (FundamentalGroupoid.fromPath
    (.mk ((PathConnectedSpace.somePath p q).map Q.continuous)))).hom

variable {L} in
/-- Every path in the simply connected space gives the transport between its end points. -/
theorem map_eq_modelTransport (Q : C(P, Y)) {p q : P} (γ : Path p q) :
    (L.map (FundamentalGroupoid.fromPath (.mk (γ.map Q.continuous)))).hom =
      modelTransport L Q p q := by
  obtain ⟨h⟩ := SimplyConnectedSpace.paths_homotopic γ (PathConnectedSpace.somePath p q)
  rw [modelTransport, show Path.Homotopic.Quotient.mk (γ.map Q.continuous) = .mk
    ((PathConnectedSpace.somePath p q).map Q.continuous) from Quotient.sound ⟨h.map Q⟩]

/-- The transport from a point to itself is the identity. -/
theorem modelTransport_self (Q : C(P, Y)) (p : P) : modelTransport L Q p p = LinearMap.id := by
  rw [← map_eq_modelTransport Q (Path.refl p)]
  exact congrArg ModuleCat.Hom.hom (L.map_id ⟨Q p⟩)

/-- Transport from `p` to `q` and then from `q` to `r` is transport from `p` to `r`. -/
theorem modelTransport_trans (Q : C(P, Y)) (p q r : P) (a : L.obj ⟨Q p⟩) :
    modelTransport L Q q r (modelTransport L Q p q a) = modelTransport L Q p r a := by
  rw [← map_eq_modelTransport Q ((PathConnectedSpace.somePath p q).trans
    (PathConnectedSpace.somePath q r)), Path.map_trans]
  exact (ConcreteCategory.congr_hom (L.map_comp (FundamentalGroupoid.fromPath
    (.mk ((PathConnectedSpace.somePath p q).map Q.continuous))) (FundamentalGroupoid.fromPath
    (.mk ((PathConnectedSpace.somePath q r).map Q.continuous)))) a).symm

/-- The transport in a composite is the transport between the images of the points. -/
theorem modelTransport_comp {P' : Type*} [TopologicalSpace P'] [SimplyConnectedSpace P']
    (Q : C(P, Y)) (α : C(P', P)) (p q : P') :
    modelTransport L (Q.comp α) p q = modelTransport L Q (α p) (α q) :=
  map_eq_modelTransport Q ((PathConnectedSpace.somePath p q).map α.continuous)

/-- The transport between two equal points is the identity between their fibres. -/
theorem modelTransport_of_eq (Q : C(P, Y)) {p q : P} (h : p = q)
    (h' : FundamentalGroupoid.mk (Q p) = ⟨Q q⟩) :
    modelTransport L Q p q = (L.map (eqToHom h')).hom := by
  subst h
  rw [modelTransport_self, eqToHom_refl, L.map_id]
  rfl

/-- The image of a singular simplex `θ` of the simply connected space, with the coefficient which an
element of the fibre over the image of the point `p` gives. -/
def modelSingle (Q : C(P, Y)) (p : P) {m : ℕ} (θ : C(stdSimplex ℝ (Fin (m + 1)), P)) :
    L.obj ⟨Q p⟩ →ₗ[R] Chain L m :=
  open scoped Classical in
  DFinsupp.lsingle (Q.comp θ) ∘ₗ modelTransport L Q p (θ (stdSimplex.vertex 0))

open scoped Classical in
/-- The image of a singular simplex is a single simplex with a coefficient. -/
theorem modelSingle_apply (Q : C(P, Y)) (p : P) {m : ℕ} (θ : C(stdSimplex ℝ (Fin (m + 1)), P))
    (a : L.obj ⟨Q p⟩) : modelSingle L Q p θ a =
      DFinsupp.single (Q.comp θ) (modelTransport L Q p (θ (stdSimplex.vertex 0)) a) :=
  rfl

/-- The boundary of the image of a singular simplex is the alternating sum of the images of its
faces. -/
theorem boundary_modelSingle (Q : C(P, Y)) (p : P) {m : ℕ}
    (θ : C(stdSimplex ℝ (Fin (m + 2)), P)) (a : L.obj ⟨Q p⟩) :
    boundary L m (modelSingle L Q p θ a) = ∑ j : Fin (m + 2), (-1 : ℤ) ^ (j : ℕ) •
      modelSingle L Q p (θ.comp (simplexMap j.succAbove)) a := by
  classical
  refine (boundary_single L (Q.comp θ) _).trans (Finset.sum_congr rfl fun j _ => ?_)
  refine congrArg _ (congrArg (DFinsupp.single _) ?_)
  have h : transport L (Q.comp θ) (stdSimplex.vertex 0)
      (simplexMap j.succAbove (stdSimplex.vertex 0)) = modelTransport L Q (θ (stdSimplex.vertex 0))
        (θ (simplexMap j.succAbove (stdSimplex.vertex 0))) :=
    map_eq_modelTransport Q ((segment _ _).map θ.continuous)
  rw [h, modelTransport_trans]
  rfl

/-- If the simply connected space is mapped to another one, the images of the simplices may be taken
in two steps. -/
theorem modelSingle_comp {P' : Type*} [TopologicalSpace P'] [SimplyConnectedSpace P']
    (Q : C(P, Y)) (α : C(P', P)) (p : P') {m : ℕ} (θ : C(stdSimplex ℝ (Fin (m + 1)), P')) :
    modelSingle L (Q.comp α) p θ = modelSingle L Q (α p) (α.comp θ) := by
  rw [modelSingle, modelTransport_comp]
  rfl

/-- The transport to another point of the simply connected space does not change the image of a
simplex. -/
theorem modelSingle_modelTransport (Q : C(P, Y)) (p q : P) {m : ℕ}
    (θ : C(stdSimplex ℝ (Fin (m + 1)), P)) (a : L.obj ⟨Q p⟩) :
    modelSingle L Q q θ (modelTransport L Q p q a) = modelSingle L Q p θ a := by
  classical
  exact congrArg (DFinsupp.single (Q.comp θ)) (modelTransport_trans L Q p q _ a)

end Model

section Prism

/-- The prism `I × Δⁿ` is simply connected. -/
instance simplyConnectedSpace_prism (n : ℕ) :
    SimplyConnectedSpace (unitInterval × stdSimplex ℝ (Fin (n + 1))) :=
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace
      ⟨_, (stdSimplex.vertex (S := ℝ) (0 : Fin (n + 1))).2⟩
  inferInstance

variable {X : Type u} [TopologicalSpace X] (K : C(unitInterval × X, Y))

/-- A map from `I × X` to `Y` as a homotopy between its restrictions to the two ends. -/
def endsHomotopy : (K.curry 0).Homotopy (K.curry 1) :=
  ⟨K, fun _ => rfl, fun _ => rfl⟩

open scoped Classical in
/-- The prism operator sends a single simplex to the alternating sum of the images of the simplices
into which the prism over it is cut. -/
theorem prismOperator_single {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X))
    (a : L.obj ⟨K (0, σ (stdSimplex.vertex 0))⟩) :
    prismOperator (endsHomotopy K) L n (DFinsupp.single σ a) =
      Prism.operator (fun t => modelSingle L (K.comp ((ContinuousMap.id unitInterval).prodMap σ))
        (0, stdSimplex.vertex 0) (SingularHomology.prismSimplex t) a)
        (fun k => (0, k)) (fun k => (1, k)) := by
  refine (DFinsupp.lsum_single (M := fun τ : C(stdSimplex ℝ (Fin (n + 1)), X) =>
    (pullback (K.curry 0) L).obj ⟨τ (stdSimplex.vertex 0)⟩)
    R _ σ a).trans ?_
  refine (LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg (fun b => (-1 : ℤ) ^ (i : ℕ) • (DFinsupp.single
    ((K.comp ((ContinuousMap.id unitInterval).prodMap σ)).comp (SingularHomology.prismSimplex
      (Prism.vertices (fun k => (0, k)) (fun k => (1, k)) i))) b : Chain L (n + 1)))
    (LinearMap.congr_fun (modelTransport_of_eq L
      (K.comp ((ContinuousMap.id unitInterval).prodMap σ))
      (SingularHomology.prismSimplex_vertices_vertex_zero i).symm _) a).symm

open scoped Classical in
/-- The image of the bottom of the prism over a simplex is the image of the simplex at the start of
the homotopy. -/
theorem modelSingle_bottom {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X))
    (a : L.obj ⟨K (0, σ (stdSimplex.vertex 0))⟩) :
    modelSingle L (K.comp ((ContinuousMap.id unitInterval).prodMap σ)) (0, stdSimplex.vertex 0)
      (SingularHomology.prismSimplex fun k => (0, k)) a =
      map (K.curry 0) (𝟙 _) n (DFinsupp.single σ a) := by
  rw [SingularHomology.prismSimplex_bottom]
  refine .trans ?_ (map_single _ (𝟙 (pullback (K.curry 0) L)) σ a).symm
  exact congrArg (fun b => (DFinsupp.single
    ((K.curry 0).comp σ) b : Chain L n))
    (LinearMap.congr_fun (modelTransport_self L (K.comp ((ContinuousMap.id unitInterval).prodMap σ))
      (0, stdSimplex.vertex 0)) a)

open scoped Classical in
/-- The image of the top of the prism over a simplex is the image of the simplex at the end of the
homotopy. -/
theorem modelSingle_top {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X))
    (a : L.obj ⟨K (0, σ (stdSimplex.vertex 0))⟩) :
    modelSingle L (K.comp ((ContinuousMap.id unitInterval).prodMap σ)) (0, stdSimplex.vertex 0)
      (SingularHomology.prismSimplex fun k => (1, k)) a =
      mapEnd (endsHomotopy K) L n (DFinsupp.single σ a) := by
  rw [SingularHomology.prismSimplex_top]
  refine .trans ?_ (map_single _ (homotopyIso (endsHomotopy K) L).hom σ a).symm
  refine congrArg (fun b => (DFinsupp.single
    ((K.curry 1).comp σ) b : Chain L n)) ?_
  let γ : Path ((0 : unitInterval), stdSimplex.vertex (S := ℝ) (0 : Fin (n + 1)))
      (1, stdSimplex.vertex 0) :=
    { toFun := fun t => (t, stdSimplex.vertex 0)
      continuous_toFun := by fun_prop
      source' := rfl
      target' := rfl }
  exact (LinearMap.congr_fun (map_eq_modelTransport
    (K.comp ((ContinuousMap.id unitInterval).prodMap σ)) γ) a).symm

open scoped Classical in
/-- The prism operator on a face of a simplex, with the coefficient that the boundary gives it. -/
theorem prismOperator_face {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 2)), X))
    (a : L.obj ⟨K (0, σ (stdSimplex.vertex 0))⟩) (j : Fin (n + 2)) :
    prismOperator (endsHomotopy K) L n (DFinsupp.single (σ.comp (simplexMap j.succAbove))
      (transport (pullback (K.curry 0) L) σ
        (stdSimplex.vertex 0) (simplexMap j.succAbove (stdSimplex.vertex 0)) a)) =
      Prism.operator (fun t => modelSingle L (K.comp ((ContinuousMap.id unitInterval).prodMap σ))
        (0, stdSimplex.vertex 0) (SingularHomology.prismSimplex t) a)
        (fun k => (0, j.succAbove k)) (fun k => (1, j.succAbove k)) := by
  let Q := K.comp ((ContinuousMap.id unitInterval).prodMap σ)
  let α := (ContinuousMap.id unitInterval).prodMap (simplexMap j.succAbove)
  let γ : Path ((0 : unitInterval), stdSimplex.vertex (S := ℝ) (0 : Fin (n + 2)))
      (0, simplexMap j.succAbove (stdSimplex.vertex 0)) :=
    (segment _ _).map (continuous_const.prodMk continuous_id)
  have ha : transport (pullback (K.curry 0) L) σ (stdSimplex.vertex 0)
      (simplexMap j.succAbove (stdSimplex.vertex 0)) a =
      modelTransport L Q (0, stdSimplex.vertex 0) (α (0, stdSimplex.vertex 0)) a :=
    LinearMap.congr_fun (map_eq_modelTransport Q γ) a
  have h (t : Fin (n + 2) → Fin 2 × Fin (n + 1)) :
      modelSingle L (Q.comp α) (0, stdSimplex.vertex 0) (SingularHomology.prismSimplex t)
        (modelTransport L Q (0, stdSimplex.vertex 0) (α (0, stdSimplex.vertex 0)) a) =
      modelSingle L Q (0, stdSimplex.vertex 0)
        (SingularHomology.prismSimplex (Prod.map id j.succAbove ∘ t)) a := by
    rw [modelSingle_comp, ← SingularHomology.prodMap_comp_prismSimplex]
    exact modelSingle_modelTransport L Q (0, stdSimplex.vertex 0) _ _ a
  refine (congrArg (fun b => prismOperator (endsHomotopy K) L n
    (DFinsupp.single (σ.comp (simplexMap j.succAbove)) b)) ha).trans ?_
  refine (prismOperator_single L K (σ.comp (simplexMap j.succAbove)) _).trans ?_
  refine Finset.sum_congr rfl fun i _ => congrArg _ ((h _).trans ?_)
  refine congrArg (fun t => modelSingle L Q (0, stdSimplex.vertex 0)
    (SingularHomology.prismSimplex t) a) (funext fun k => ?_)
  simp only [Function.comp_apply, Prism.vertices, apply_ite (Prod.map id j.succAbove)]
  rfl

end Prism

end Published2.LocalCoefficients
