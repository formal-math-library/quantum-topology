/-
The matrix of the coboundary of the cochains of a triangulated space with coefficients in a
representation.
-/
import Canon.AlgebraicTopology.CellularBasis
import Canon.Lemmas.Gauge.MilnorTorsion.EquivariantCochains
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Representation
import Canon.Lemmas.Triangulation.TwistedCellular

/-!
# The coboundary in the basis of the lifted simplices

Let `p : E → X` be a regular covering of a triangulated space with group `Γ`, and `α` a
representation of `Γ` on a vector space `V`.  Lifts of the simplices to `E` and a basis of `V` give a
basis of the cochains of `X` with coefficients in `V`.  In it the coboundary is the coboundary of
the local system of which the matrix from a face to a simplex is the matrix of `α(γ)`, where `γ`
carries the lift of the face to the face of the lift.

## Main results

* `EquivariantCochains.faceBasis`: the basis.
* `EquivariantCochains.faceBasis_equivFun_d`: the matrix of the coboundary.
-/

open AlgebraicTopology CategoryTheory Gauge.IsReidemeisterTorsion Matrix

noncomputable section

namespace EquivariantCochains

section Basis

variable {k : Type*} [CommRing k] {Γ : Type*} [Group Γ] {V : Type*} [AddCommGroup V] [Module k V]
  (α : Representation k Γ V) {C : Type*} [AddCommGroup C] [Module (MonoidAlgebra ℤ Γ) C]
  {ι κ : Type*} [Fintype ι] (b : Module.Basis ι (MonoidAlgebra ℤ Γ) C) (v : Module.Basis κ k V)

/-- The coordinates of a cochain are the coordinates of its values. -/
theorem basis_repr (f : cochains α C) (x : ι × κ) :
    (basis α b v).repr f x = v.repr (f.1 (b x.1)) x.2 := by
  simp [basis, valuesEquiv]

/-- Other orientations of the elements of the basis of the module, and another order, give a basis
of the cochains with determinant `1` or `-1`. -/
theorem abs_det_basis {Γ V C ι ι' : Type*} [Group Γ] [AddCommGroup V] [Module ℝ V]
    {α : Representation ℝ Γ V} [AddCommGroup C] [Module (MonoidAlgebra ℤ Γ) C] [Fintype ι]
    [DecidableEq ι] [Fintype ι'] {r : ℕ} {b : Module.Basis ι (MonoidAlgebra ℤ Γ) C}
    {b' : Module.Basis ι' (MonoidAlgebra ℤ Γ) C} (v : Module.Basis (Fin r) ℝ V) (e : ι ≃ ι')
    (ε : ι → ℤˣ) (h : ∀ i, b' (e i) = ε i • b i) :
    |(basis α b v).det (basis α b' v ∘ e.prodCongr (Equiv.refl _))| = 1 := by
  classical
  let u : ι × Fin r → ℝˣ := fun x => Units.map (Int.castRingHom ℝ : ℤ →* ℝ) (ε x.1)
  have hu : ∀ x, |(u x : ℝ)| = 1 := fun x => by
    rcases Int.units_eq_one_or (ε x.1) with h | h <;> simp [u, h]
  have key : basis α b' v ∘ e.prodCongr (Equiv.refl _) = (basis α b v).unitsSMul u := by
    funext ⟨i, j⟩
    refine (basis α b v).repr.injective (Finsupp.ext fun ⟨i', j'⟩ => ?_)
    have h2 : b i' = (ε i' : ℤ) • b' (e i') := by
      rw [h, ← Units.smul_def, smul_smul, Int.units_mul_self, one_smul]
    have h3 : (basis α b' v (e i, j)).1 (b i') = (u (i, j) • basis α b v (i, j)).1 (b i') := by
      have h4 : (u (i, j) • basis α b v (i, j)).1 (b i') =
          (u (i, j) : ℝ) • (basis α b v (i, j)).1 (b i') := rfl
      rw [h4, basis_apply, h2, map_zsmul, basis_apply]
      by_cases hi : i' = i
      · subst hi
        rw [if_pos rfl, if_pos rfl]
        exact (Int.cast_smul_eq_zsmul ℝ _ _).symm
      · simp [hi]
    rw [Module.Basis.unitsSMul_apply, basis_repr, basis_repr]
    exact congrArg (fun x => v.repr x j') h3
  rw [key, Module.Basis.det_unitsSMul_self, Finset.abs_prod]
  exact Finset.prod_eq_one fun x _ => hu x

end Basis

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E] {Γ : Type} [Group Γ]
  [MulAction Γ E] {p : E → X} (hp : IsQuotientCoveringMap p Γ)

include hp in
/-- Two lifts of a singular simplex to a regular covering differ by an element of the group. -/
theorem exists_smul_eq_of_comp_eq {d : ℕ} {σ σ' : C(stdSimplex ℝ (Fin (d + 1)), E)}
    (h : ∀ x, p (σ x) = p (σ' x)) : ∃ γ : Γ, ∀ x, σ x = γ • σ' x := by
  have _ := hp.toContinuousConstSMul
  have : PreconnectedSpace (stdSimplex ℝ (Fin (d + 1))) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin (d + 1))).isPreconnected
  obtain ⟨γ, hγ⟩ := hp.apply_eq_iff_mem_orbit.1 (h (stdSimplex.vertex 0))
  exact ⟨γ, congrFun (hp.isCoveringMap.eq_of_comp_eq σ.continuous
    ((continuous_const_smul γ).comp σ'.continuous) (funext fun x => (h x).trans (hp.map_smul γ).symm)
    (stdSimplex.vertex 0) hγ.symm)⟩

variable [T2Space X] {T : TriangulationB X}

open Topology.RelCWComplex in
/-- The boundary of the cellular chain of a lifted simplex, of which the faces are translates of
given lifts of the faces. -/
theorem d_equivariantCellClass {n : ℕ} {q : T.Simplex (n + 1)} {σ : C(stdSimplex ℝ (Fin (n + 2)), E)}
    (hσ : ∀ x, p (σ x) = q.toSingular x) {σ' : Fin (n + 2) → C(stdSimplex ℝ (Fin (n + 1)), E)}
    {γ : Fin (n + 2) → Γ} (hγ : ∀ i x, σ (stdFace i x) = γ i • σ' i x) :
    letI := T.cwComplex
    haveI := hp.toContinuousConstSMul
    ((Topology.CWComplex.coveringCellularChainComplex hp).d (n + 1) n).hom
        (equivariantCellClass ℤ (Set.univ : Set X) Γ (fun g _ => hp.map_smul g) (n + 1)
          (TriangulationB.ballLift σ)) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (MonoidAlgebra.of ℤ Γ (γ i) •
        equivariantCellClass ℤ (Set.univ : Set X) Γ (fun g _ => hp.map_smul g) n
          (TriangulationB.ballLift (σ' i))) := by
  let _ := T.cwComplex
  have _ := hp.toContinuousConstSMul
  let A := fun m => (deckRepresentation ℤ (Set.univ : Set X) Γ (fun g _ => hp.map_smul g)
    m).asModuleEquiv
  have key := T.cellularChainComplex_d_cellClass_ballLift p q σ hσ
  rw [cellularChainComplex_dB] at key
  refine (equivariantCellularComplex_d_apply ℤ (Set.univ : Set X) Γ (fun g _ => hp.map_smul g) n
    _).trans ((congrArg (A n).symm key).trans ?_)
  refine (map_sum (A n).symm _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  refine (map_zsmul (A n).symm _ _).trans (congrArg _ ?_)
  rw [show σ.comp (stdFace i) = (smulMap Γ (γ i)).comp (σ' i) from ContinuousMap.ext (hγ i)]
  exact (of_smul_equivariantCellClass ℤ (Set.univ : Set X) Γ (fun g _ => hp.map_smul g) n _
    (TriangulationB.ballLift (σ' i))).symm

variable (T) in
/-- The cells of a triangulation are its faces. -/
def cellEquivFace (q : ℕ) :
    letI := T.cwComplex
    Topology.RelCWComplex.cell (Set.univ : Set X) q ≃ Face (faces T) q :=
  Equiv.ulift.trans (faceEquivSimplex T q).symm

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V] {r : ℕ}
  (α : Representation R Γ V) (v : Module.Basis (Fin r) R V)
  (f : @Topology.CWComplex.FundamentalFamily E X _ _ T.cwComplex p)

/-- The basis of the cochains given by lifts of the simplices, oriented by the order of their
vertices, and a basis of the coefficients. -/
def faceBasis (q : ℕ) :
    letI := T.cwComplex
    Module.Basis (Face (faces T) q × Fin r) R
      ((complex α (Topology.CWComplex.coveringCellularChainComplex hp)).X q) :=
  letI := T.cwComplex
  basis α ((f.cellularBasis hp (fun _ _ => 1) q).reindex (cellEquivFace T q)) v

open Topology.RelCWComplex in
/-- The coordinates of a cochain are the coordinates of its values on the lifted simplices. -/
theorem faceBasis_equivFun_apply (q : ℕ) (φ : cochains α
      ((@Topology.CWComplex.coveringCellularChainComplex E X _ _ _ T.cwComplex p Γ _ _ hp).X q))
    (s : Face (faces T) q) (j : Fin r) :
    letI := T.cwComplex
    haveI := hp.toContinuousConstSMul
    (faceBasis hp α v f q).equivFun φ (s, j) = v.repr (φ.1 (equivariantCellClass ℤ
      (Set.univ : Set X) Γ (fun g _ => hp.map_smul g) q (f.lift q ((cellEquivFace T q).symm s)))) j :=
    by
  let _ := T.cwComplex
  have _ := hp.toContinuousConstSMul
  refine (basis_repr α _ v φ (s, j)).trans (congrArg (fun x => v.repr (φ.1 x) j) ?_)
  exact (Module.Basis.reindex_apply _ _ _).trans
    ((Module.Basis.mk_apply _ _ _).trans (one_smul ℤˣ _))

/-- The lift of a simplex in a family of lifted cells, as a singular simplex. -/
def liftSimplex (q : ℕ) (s : T.Simplex q) : C(stdSimplex ℝ (Fin (q + 1)), E) :=
  letI := T.cwComplex
  (f.lift q ⟨s⟩).comp (stdSimplex.toClosedBall q)

omit [T2Space X] in
/-- The lift of a simplex lies over the simplex. -/
theorem apply_liftSimplex (q : ℕ) (s : T.Simplex q) (x : stdSimplex ℝ (Fin (q + 1))) :
    p (liftSimplex f q s x) = s.toSingular x := by
  let _ := T.cwComplex
  refine (f.apply_lift q ⟨s⟩ _).trans ((s.cellFun_coe _).trans (s.ballMap_toClosedBall x))

omit [T2Space X] in
/-- The lift of a simplex read on the ball is the lift of the cell. -/
theorem ballLift_liftSimplex (q : ℕ) (s : T.Simplex q) :
    letI := T.cwComplex
    TriangulationB.ballLift (liftSimplex f q s) = f.lift q ⟨s⟩ := by
  let _ := T.cwComplex
  exact ContinuousMap.ext fun y =>
    congrArg (f.lift q ⟨s⟩) ((stdSimplex.toClosedBallHomeomorph q).apply_symm_apply y)

/-- **The coboundary in the basis of the lifted simplices.**  Suppose that the matrix `g t s` from a
face `t` of a simplex `s` is the matrix of `α(γ)` when `γ` carries the lift of `t` to the face of the
lift of `s`.  The coboundary of the cochains with coefficients in `α` has the matrix
`Gauge.IsReidemeisterTorsion.coboundary` of the transition matrices `g`. -/
theorem faceBasis_equivFun_d
    {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) R}
    (hg : ∀ q (s : T.Simplex (q + 1)) i (γ : Γ),
      (∀ x, liftSimplex f (q + 1) s (stdFace i x) = γ • liftSimplex f q (s.face i) x) →
        g (s.face i).1 s.1 = LinearMap.toMatrix v v (α γ)) (q : ℕ)
    (φ : (complex α
      (@Topology.CWComplex.coveringCellularChainComplex E X _ _ _ T.cwComplex p Γ _ _ hp)).X q) :
    (faceBasis hp α v f (q + 1)).equivFun ((complex α
      (@Topology.CWComplex.coveringCellularChainComplex E X _ _ _ T.cwComplex p Γ _ _ hp)).d q (q + 1)
        φ) =
      coboundary (faces T) g (q + 1) q *ᵥ (faceBasis hp α v f q).equivFun φ := by
  let _ := T.cwComplex
  have _ := hp.toContinuousConstSMul
  funext ⟨s', l⟩
  obtain ⟨⟨s⟩, rfl⟩ := (cellEquivFace T (q + 1)).surjective s'
  choose γ hγ using fun i => exists_smul_eq_of_comp_eq hp (σ := (liftSimplex f (q + 1) s).comp
    (stdFace i)) (σ' := liftSimplex f q (s.face i)) fun x =>
      (apply_liftSimplex f (q + 1) s _).trans
        ((s.toSingular_stdFace i x).trans (apply_liftSimplex f q (s.face i) x).symm)
  let c := fun i => Topology.RelCWComplex.equivariantCellClass ℤ (Set.univ : Set X) Γ
    (fun g _ => hp.map_smul g) q (f.lift q ⟨s.face i⟩)
  have h1 := d_equivariantCellClass hp (apply_liftSimplex f (q + 1) s) hγ
  simp only [ballLift_liftSimplex] at h1
  have h2 := (complex_d_apply α _ q φ (Topology.RelCWComplex.equivariantCellClass ℤ
    (Set.univ : Set X) Γ (fun g _ => hp.map_smul g) (q + 1) (f.lift (q + 1) ⟨s⟩))).trans
      (congrArg φ.1 h1)
  have h3 : φ.1 (∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) • (MonoidAlgebra.of ℤ Γ (γ i) • c i)) =
      ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) • α (γ i) (φ.1 (c i)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_zsmul φ.1 _ _).trans (congrArg _ (φ.2 _ _))
  refine (faceBasis_equivFun_apply hp α v f (q + 1) _ _ l).trans ?_
  rw [Equiv.symm_apply_apply]
  refine (congrArg (fun x => v.repr x l) (h2.trans h3)).trans ?_
  rw [coboundary_mulVec]
  have h4 := Finset.sum_map Finset.univ s.vertex.toEmbedding fun w =>
    if h : s.1.erase w ∈ faces T ∧ (s.1.erase w).card = q + 1 then
      (-1 : R) ^ (s.1.filter (· < w)).card * ∑ j, g (s.1.erase w) s.1 l j *
        (faceBasis hp α v f q).equivFun φ (⟨s.1.erase w, h⟩, j) else 0
  rw [show Finset.univ.map s.vertex.toEmbedding = s.1 from
    Finset.map_orderEmbOfFin_univ s.1 s.2.2] at h4
  refine Eq.trans ?_ h4.symm
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : s.1.erase (s.vertex.toEmbedding i) ∈ faces T ∧
      (s.1.erase (s.vertex.toEmbedding i)).card = q + 1 :=
    ((faceEquivSimplex T q).symm (s.face i)).2
  have h5 : ∀ j, (faceBasis hp α v f q).equivFun φ (⟨_, hi⟩, j) = v.repr (φ.1 (c i)) j :=
    faceBasis_equivFun_apply hp α v f q φ ⟨_, hi⟩
  rw [dif_pos hi, map_zsmul, Finsupp.smul_apply, ← LinearMap.toMatrix_mulVec_repr v v,
    ← hg q s i (γ i) (hγ i), zsmul_eq_mul]
  simp only [h5]
  refine congrArg₂ (· * ·) ?_ rfl
  rw [show (s.1.filter (· < s.vertex.toEmbedding i)).card = i from s.card_filter_lt_vertex i]
  simp

end EquivariantCochains

end
