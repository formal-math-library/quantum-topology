/-
Maps of closed manifolds whose top cells cancel.
-/
import Canon.AlgebraicTopology.SingularChain
import Canon.Lemmas.Manifold.Orientation.SphereProdBall
import Canon.Lemmas.FurtherTheorems.StableTheory.Bordism.SimplexCube
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Bordism.LowCells
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Bordism.PointFilling
import Canon.Lemmas.SingularCohomology.Simplex

/-!
# Maps whose top cells cancel

A map of a closed oriented manifold `M` of dimension `m` to a space `X` is *cellular* here when it
factors through the coordinate space of finitely many singular simplices of dimension at most `m`,
and each open `m`-simplex is covered by finitely many disjoint open cubes, each mapped to it
affinely, with a sign that compares the orientations (`CellularMap`). The signs give a singular
chain of `X`, `CellularMap.chain`.

If the chain vanishes, the cubes over the centre of each simplex cancel in pairs. Surgery along
them makes the map miss the centre (`CellularMap.exists_isBordantMap_forall_ne`); then it can be
pushed off the open simplex. So a map of a four-manifold is bordant to one that has only simplices
of dimension at most three, and to a constant map (`CellularMap.exists_isBordantMap_const`).
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB

noncomputable section

namespace FurtherTheorems.StableTheory

section Points

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Finite ι] {ε : ι → ℤˣ}

/-- The projection of the product with a positive point preserves the orientation, that with a
negative point reverses it. -/
theorem preservesAt_fst_signedPoints (o : Manifold.Orientation 𝓘(ℝ, E) E)
    (p : E × (signedPoints ι ε).carrier) :
    (o.prod (signedPoints ι ε).orientation).PreservesAt (if ε p.2 = 1 then o else -o)
      Prod.fst p := by
  have : IsManifold (𝓡 0) 1 (signedPoints ι ε).carrier := IsManifold.of_le (n := ∞) (by simp)
  have key : ∀ o₀ : Manifold.Orientation (𝓡 0) (signedPoints ι ε).carrier,
      o₀.toFun p.2 = (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 0))).orientation →
        (o.prod o₀).PreservesAt o Prod.fst p := fun o₀ h => by
    have h1 : (o.prod o₀).PreservesAt (o₀.prod o) Prod.swap p :=
      Manifold.Orientation.preserves_prod_swap_of_even o o₀
        (by rw [finrank_euclideanSpace_fin (n := 0)]; simp) p
    have h2 : (o₀.prod o).PreservesAt o Prod.snd p.swap :=
      Manifold.Orientation.preservesAt_snd_of_unique _ _ _ h
    exact h2.comp h1 mdifferentiableAt_snd (mdifferentiableAt_snd.prodMk mdifferentiableAt_fst)
  by_cases hp : ε p.2 = 1
  · rw [if_pos hp]
    refine key _ ?_
    exact (if_pos hp).trans (Manifold.Orientation.euclidean_zero_toFun 0)
  · rw [if_neg hp]
    have h1 := key (-(signedPoints ι ε).orientation)
      ((congrArg Neg.neg (show (signedPoints ι ε).orientation.toFun p.2 =
        -(Manifold.Orientation.euclidean 0).toFun 0 from if_neg hp)).trans
        ((neg_neg ((Manifold.Orientation.euclidean 0).toFun 0)).trans
          (Manifold.Orientation.euclidean_zero_toFun 0)))
    rw [Manifold.Orientation.prod_neg] at h1
    exact Manifold.Orientation.preservesAt_neg_left_iff.1 h1

end Points

variable {X : Type} [TopologicalSpace X] {m : ℕ}

/-- A map `f` of a closed oriented manifold of dimension `m` which factors through the complex of
finitely many singular simplices, in such a way that the preimages of the barycentres of the cells
of dimension `m` are finitely many points near which the map to the complex is the inclusion of a
cell. -/
structure CellularMap (M : ClosedOrientedManifold m) (f : C(M.carrier, X)) where
  /-- The cells. -/
  cells : Finset (Cell X)
  /-- The faces of the cells are cells. -/
  isFaceClosed : IsFaceClosed cells
  /-- The dimension of the cells is at most that of the manifold. -/
  dim_le : ∀ τ ∈ cells, τ.1 ≤ m
  /-- The map to the complex. -/
  map : C(M.carrier, CoordSpace X)
  /-- The map factors through the complex. -/
  exists_coord : ∀ x, ∃ τ ∈ cells, ∃ t, map x = coord τ.2 t ∧ f x = τ.2 t
  /-- The preimages of the barycentres. -/
  ι : Type
  /-- There are finitely many. -/
  [fintype : Fintype ι]
  /-- The cell of a point. -/
  label : ι → C(stdSimplex ℝ (Fin (m + 1)), X)
  /-- It is one of the cells. -/
  label_mem : ∀ i, (⟨m, label i⟩ : Cell X) ∈ cells
  /-- The sign of a point. -/
  sign : ι → ℤˣ
  /-- The cube about a point. -/
  tube : ι → (Fin m → ℝ) → M.carrier
  /-- The cubes are coordinates of the manifold. -/
  isLocalDiffeomorphAt_tube : ∀ i w, (∀ l, |w l| < cubeRadius m) →
    IsLocalDiffeomorphAt 𝓘(ℝ, Fin m → ℝ) (𝓡 m) ∞ (tube i) w
  /-- They preserve the orientation up to the sign. -/
  preservesAt_tube : ∀ i w, (∀ l, |w l| < cubeRadius m) → (cubeOrientation m).PreservesAt
    (if sign i = 1 then M.orientation else -M.orientation) (tube i) w
  /-- The cubes are disjoint. -/
  eq_of_tube_eq : ∀ i j w w', (∀ l, |w l| < cubeRadius m) → (∀ l, |w' l| < cubeRadius m) →
    tube i w = tube j w' → i = j
  /-- In a cube the map is the inclusion of the cell. -/
  map_tube : ∀ i w, (∀ l, |w l| < cubeRadius m) → map (tube i w) = coord (label i) (centred m w)
  /-- There are no other preimages of barycentres. -/
  exists_tube : ∀ x (τ : C(stdSimplex ℝ (Fin (m + 1)), X)), map x = coord τ stdSimplex.barycenter →
    ∃ i, tube i 0 = x

namespace CellularMap

variable {M : ClosedOrientedManifold m} {f : C(M.carrier, X)} (D : CellularMap M f)

instance : Fintype D.ι := D.fintype

/-- The sum of the cells at the preimages of the barycentres, with their signs. -/
def chain : AlgebraicTopology.singularChain X m :=
  ∑ i, Finsupp.single (SingularSimplex.ofMap (D.label i)) ((D.sign i : ℤˣ) : ℤ)

/-- The values of the map are in the space of the cells. -/
theorem map_mem (x : M.carrier) : D.map x ∈ realize D.cells := by
  obtain ⟨τ, hτ, t, ht, -⟩ := D.exists_coord x
  exact ht ▸ coord_mem_realize hτ t

/-- A point with the same cell as a given one, depending only on the cell. -/
def representative (i : D.ι) : D.ι := @invFun _ _ ⟨i⟩ D.label (D.label i)

/-- The representative has the given cell. -/
theorem label_representative (i : D.ι) : D.label (D.representative i) = D.label i :=
  @invFun_eq _ _ ⟨i⟩ _ _ ⟨i, rfl⟩

/-- Points have the same representative if they have the same cell. -/
theorem representative_eq_iff {i j : D.ι} :
    D.representative i = D.representative j ↔ D.label i = D.label j :=
  ⟨fun h => by rw [← D.label_representative i, h, D.label_representative], fun h =>
    congrArg (@invFun _ _ ⟨i⟩ D.label) h⟩

/-- The cubes about the points, together, are coordinates of the manifold. -/
theorem isLocalDiffeomorphAt_tubes (p : (Fin m → ℝ) × (signedPoints D.ι D.sign).carrier)
    (hp : ∀ l, |p.1 l| < cubeRadius m) :
    IsLocalDiffeomorphAt (𝓘(ℝ, Fin m → ℝ).prod (𝓡 0)) (𝓡 m) ∞
      (fun p : (Fin m → ℝ) × (signedPoints D.ι D.sign).carrier => D.tube p.2 p.1) p := by
  have : DiscreteTopology (signedPoints D.ι D.sign).carrier :=
    Manifold.discreteTopology_of_chartedSpace_euclidean_zero _
  have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, Fin m → ℝ).prod (𝓡 0)) 𝓘(ℝ, Fin m → ℝ) ∞
      (Prod.fst : (Fin m → ℝ) × (signedPoints D.ι D.sign).carrier → Fin m → ℝ) p :=
    ⟨{ toFun := Prod.fst
       invFun := fun y => (y, p.2)
       source := univ ×ˢ {p.2}
       target := univ
       map_source' := fun _ _ => mem_univ _
       map_target' := fun y _ => ⟨mem_univ _, rfl⟩
       left_inv' := fun q hq => Prod.ext rfl hq.2.symm
       right_inv' := fun _ _ => rfl
       open_source := isOpen_univ.prod (isOpen_discrete _)
       open_target := isOpen_univ
       contMDiffOn_toFun := contMDiff_fst.contMDiffOn
       contMDiffOn_invFun := (contMDiff_id.prodMk contMDiff_const).contMDiffOn },
      ⟨mem_univ _, rfl⟩, fun _ _ => rfl⟩
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp (𝓡 m)
    M.carrier h1 (D.isLocalDiffeomorphAt_tube p.2 p.1 hp)) ?_
  filter_upwards [((isOpen_discrete {p.2}).preimage continuous_snd).mem_nhds
    (show p.2 ∈ ({p.2} : Set _) from rfl)] with q hq
  exact congrArg (fun i => D.tube i q.1) (show q.2 = p.2 from hq).symm

/-- The cubes about the points, together, preserve the orientation. -/
theorem preservesAt_tubes (p : (Fin m → ℝ) × (signedPoints D.ι D.sign).carrier)
    (hp : ∀ l, |p.1 l| < cubeRadius m) :
    ((cubeOrientation m).prod (signedPoints D.ι D.sign).orientation).PreservesAt M.orientation
      (fun p : (Fin m → ℝ) × (signedPoints D.ι D.sign).carrier => D.tube p.2 p.1) p := by
  have : DiscreteTopology (signedPoints D.ι D.sign).carrier :=
    Manifold.discreteTopology_of_chartedSpace_euclidean_zero _
  have hd : MDifferentiableAt 𝓘(ℝ, Fin m → ℝ) (𝓡 m) (D.tube p.2) p.1 :=
    (D.isLocalDiffeomorphAt_tube p.2 p.1 hp).mdifferentiableAt (by simp)
  have h1 := preservesAt_fst_signedPoints (cubeOrientation m) p
  have h2 := D.preservesAt_tube p.2 p.1 hp
  have h3 : ((cubeOrientation m).prod (signedPoints D.ι D.sign).orientation).PreservesAt
      M.orientation
      (fun q : (Fin m → ℝ) × (signedPoints D.ι D.sign).carrier => D.tube p.2 q.1) p := by
    by_cases hs : D.sign p.2 = 1
    · rw [if_pos hs] at h1 h2
      exact h2.comp h1 hd mdifferentiableAt_fst
    · rw [if_neg hs] at h1 h2
      exact (Manifold.Orientation.preservesAt_neg_left_iff.2 h2).comp h1 hd mdifferentiableAt_fst
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [((isOpen_discrete {p.2}).preimage continuous_snd).mem_nhds
    (show p.2 ∈ ({p.2} : Set _) from rfl)] with q hq
  exact congrArg (fun i => D.tube i q.1) (show q.2 = p.2 from hq).symm

/-- The map to the space of the cells. -/
def toRealize : C(M.carrier, realize D.cells) :=
  ⟨fun x => ⟨D.map x, D.map_mem x⟩, D.map.continuous.subtype_mk _⟩

/-- The map factors through the space of the cells. -/
theorem evaluate_comp_toRealize : (evaluate D.cells).comp D.toRealize = f :=
  ContinuousMap.ext fun x => by
    obtain ⟨τ, hτ, t, ht, hft⟩ := D.exists_coord x
    exact (evaluate_eq (y := D.toRealize x) ht.symm).trans hft.symm

/-- **A map whose top cells cancel is bordant, in the space of the cells, to one which misses their
barycentres.** -/
theorem exists_isBordantMap_forall_ne (h : D.chain = 0) :
    ∃ (L : ClosedOrientedManifold m) (g : C(L.carrier, realize D.cells)),
      IsBordantMap D.toRealize g ∧ ∀ τ ∈ D.cells, τ.1 = m → ∀ x,
        (g x : CoordSpace X) ≠ coord τ.2 stdSimplex.barycenter := by
  classical
  let F := signedPoints D.ι D.sign
  have : DiscreteTopology F.carrier :=
    Manifold.discreteTopology_of_chartedSpace_euclidean_zero F.carrier
  let u : C(F.carrier, F.carrier) := ⟨D.representative, continuous_of_discreteTopology⟩
  have hu : IsEndExtendable u := isEndExtendable_of_isBordantMap
    (isBordantMap_emptyMap_points D.sign u fun i => by
      have h1 := DFunLike.congr_fun h (SingularSimplex.ofMap (D.label i))
      rw [chain, Finsupp.finsetSum_apply] at h1
      refine (Finset.sum_congr rfl fun j _ => ?_).trans h1
      rw [Finsupp.single_apply]
      exact if_congr (D.representative_eq_iff.trans (Equiv.apply_eq_iff_eq _).symm) rfl rfl)
  let G : C((Fin m → ℝ) × F.carrier, realize D.cells) :=
    ⟨fun p => ⟨coord (D.label p.2) (centred m p.1), coord_mem_realize (D.label_mem p.2) _⟩,
      continuous_prod_of_discrete_right.2 fun i =>
        ((continuous_coord (D.label i)).comp (continuous_centred m)).subtype_mk _⟩
  obtain ⟨L, g, hg, hr⟩ := exists_isBordantMap_cubeSurgery (j := m) (q := 0) (Nat.add_zero m) M F
    (cubeOrientation m) (fun p => D.tube p.2 p.1) (cubeRadius_pos m) (fun p hp p' hp' he => by
      have h1 : p.2 = p'.2 := D.eq_of_tube_eq _ _ _ _ hp hp' he
      have h2 := (D.map_tube _ _ hp).symm.trans ((congrArg D.map he).trans (D.map_tube _ _ hp'))
      have h3 := (eq_and_eq_of_coord_eq (centred_ne_zero m _) h2).2
      refine Prod.ext ?_ h1
      rw [← offset_centred fun l => (hp l).le, h3, offset_centred fun l => (hp' l).le])
    D.isLocalDiffeomorphAt_tubes D.preservesAt_tubes D.toRealize u hu G fun p hp =>
      Subtype.ext ((D.map_tube _ _ hp).trans (congrArg (fun σ => coord σ (centred m p.1))
        (D.label_representative p.2).symm))
  refine ⟨L, g, hg, fun τ _ hτm x hx => ?_⟩
  obtain ⟨k, τ⟩ := τ
  obtain rfl : k = m := hτm
  rcases hr (mem_range_self x) with ⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩
  · obtain ⟨i, hi⟩ := D.exists_tube y τ ((congrArg Subtype.val hyx).trans hx)
    exact hy ⟨(0, i), rfl, hi⟩
  · have h1 : coord (D.label y.2) (centred k y.1) = coord τ (centred k 0) := by
      rw [centred_zero]
      exact (congrArg Subtype.val hyx).trans hx
    have h2 := (eq_and_eq_of_coord_eq (centred_ne_zero k _) h1).2
    refine hy.1 ?_
    rw [← offset_centred fun l => (hy.2 l).le, h2,
      offset_centred fun l => by simpa using (cubeRadius_pos k).le]

/-- **A map of a four-manifold whose top cells cancel is bordant to a constant map.** -/
theorem exists_isBordantMap_const [PathConnectedSpace X] (x₀ : X) {M : ClosedOrientedManifold 4}
    {f : C(M.carrier, X)} (D : CellularMap M f) (h : D.chain = 0) :
    ∃ L : ClosedOrientedManifold 4, IsBordantMap f (ContinuousMap.const L.carrier x₀) := by
  obtain ⟨L, g, hg, hne⟩ := D.exists_isBordantMap_forall_ne h
  obtain ⟨L', hL'⟩ := StableTheory.exists_isBordantMap_const x₀ D.cells D.isFaceClosed D.dim_le L g
    hne
  exact ⟨L', D.evaluate_comp_toRealize ▸ (hg.comp_left (evaluate D.cells)).trans hL'⟩

end CellularMap

end FurtherTheorems.StableTheory
