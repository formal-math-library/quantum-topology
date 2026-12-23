import Canon.AlgebraicTopology.LoopSpace.RelativeLittleCubes
import Canon.AlgebraicTopology.Operad.AssociatedMonad
import Canon.AlgebraicTopology.Operad.LittleCubes
import Canon.Lemmas.AlgebraicTopology.RelativeLittleCubes
import Mathlib.Topology.Category.CompHaus.Basic

/-!
# The space `CₙX` as the value of the monad of the little cubes operad

The space `RelLittleCubes.FreeSpace n x₀` is built from tuples of cubes recorded by the
coefficients of their maps, while the little cubes operad `Operad.littleCubes n` records a cube by
its two corners.  The two records give homeomorphic spaces of tuples, and the change of record
carries the class of a pair to the class of a pair in the value `CₙX` of the monad associated to
the operad.  This is a bijection, natural in the based space, continuous from the monad to
`FreeSpace`, and a homeomorphism for a Hausdorff space `X`, where the two ways of making a
product compactly generated agree.

## Main results

* `configHomeomorph n j`: `Config n j` is homeomorphic to the `j`-ary operations of the operad.
* `degeneracy_val`: the map `σᵢ` of the operad deletes the cube with the index `i`.
* `freeSpaceEquiv x₀`: the bijection of `FreeSpace n x₀` with the value of the monad.
* `exists_freeSpaceHomeomorph`: it is a homeomorphism for a Hausdorff space.
-/

open Operad
open scoped CompactCoherentification

namespace FoundationalLemmas.RelLittleCubesMonad

open RelLittleCubes (Cube Config FreeSpace)

variable {n : ℕ}

/-- The corners of a little cube given by the coefficients of its map. -/
def toCorners (c : Cube n) : LittleCube n where
  lo := c.1.2
  hi i := c.1.1 i + c.1.2 i
  zero_le_lo := c.zero_le_shift
  lo_lt_hi i := lt_add_of_pos_left _ (c.2.1 i)
  hi_le_one := c.scale_add_shift_le_one

/-- The coefficients of the map of a little cube given by its corners. -/
def ofLittleCube (c : LittleCube n) : Cube n :=
  Cube.ofCorners c.lo c.hi fun i => ⟨c.zero_le_lo i, c.lo_lt_hi i, c.hi_le_one i⟩

/-- The coefficients of the corners of a cube are the coefficients of the cube. -/
theorem ofLittleCube_toCorners (c : Cube n) : ofLittleCube (toCorners c) = c :=
  Subtype.ext (Prod.ext (funext fun i => add_sub_cancel_right (c.1.1 i) (c.1.2 i)) rfl)

/-- The corners of the coefficients of a cube are the corners of the cube. -/
theorem toCorners_ofLittleCube (c : LittleCube n) : toCorners (ofLittleCube c) = c :=
  LittleCube.ext rfl (funext fun i => sub_add_cancel (c.hi i) (c.lo i))

/-- The map of a cube is the map of its corners. -/
theorem toFun_toCorners (c : Cube n) : (toCorners c).toFun = c.toFun := by
  funext t i
  simp only [LittleCube.toFun, toCorners, RelLittleCubes.Cube.toFun, RelLittleCubes.affineMap,
    add_sub_cancel_right]

/-- The open box of the corners of a cube is the image of the cube. -/
theorem openBox_toCorners (c : Cube n) : (toCorners c).openBox = c.image :=
  c.image_eq.symm

/-- The spaces of little cubes of the two records are homeomorphic. -/
noncomputable def cubeHomeomorph (n : ℕ) : Cube n ≃ₜ LittleCube n where
  toFun := toCorners
  invFun := ofLittleCube
  left_inv := ofLittleCube_toCorners
  right_inv := toCorners_ofLittleCube
  continuous_toFun := continuous_induced_rng.2
    ((by fun_prop : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      ((p.2, fun i => p.1 i + p.2 i) : (Fin n → ℝ) × (Fin n → ℝ))).comp Cube.continuous_val)
  continuous_invFun :=
    have h : Continuous fun c : LittleCube n => (c.lo, c.hi) := continuous_induced_dom
    Continuous.subtype_mk ((by fun_prop : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      ((fun i => p.2 i - p.1 i, p.1) : (Fin n → ℝ) × (Fin n → ℝ))).comp h) _

/-- A tuple of cubes with disjoint images, as an operation of the little cubes operad. -/
def toOp {j : ℕ} (c : Config n j) : (littleCubes n).ops j :=
  ⟨fun r => toCorners (c.1 r), fun r s h => by
    change Disjoint (toCorners (c.1 r)).openBox (toCorners (c.1 s)).openBox
    rw [openBox_toCorners, openBox_toCorners]
    exact c.2 h⟩

/-- An operation of the little cubes operad, as a tuple of cubes with disjoint images. -/
def ofOp {j : ℕ} (c : (littleCubes n).ops j) : Config n j :=
  ⟨fun r => ofLittleCube (c.1 r), fun r s h => by
    change Disjoint (ofLittleCube (c.1 r)).image (ofLittleCube (c.1 s)).image
    rw [← openBox_toCorners, ← openBox_toCorners, toCorners_ofLittleCube, toCorners_ofLittleCube]
    exact c.2 h⟩

/-- The space of the `j`-tuples of cubes with disjoint images is homeomorphic to the space of the
`j`-ary operations of the little cubes operad. -/
noncomputable def configHomeomorph (n j : ℕ) : Config n j ≃ₜ (littleCubes n).ops j where
  toFun := toOp
  invFun := ofOp
  left_inv c := Subtype.ext (funext fun r => ofLittleCube_toCorners (c.1 r))
  right_inv c := Subtype.ext (funext fun r => toCorners_ofLittleCube (c.1 r))
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun r =>
    (cubeHomeomorph n).continuous.comp ((continuous_apply r).comp Config.continuous_val)) _
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun r =>
    (cubeHomeomorph n).symm.continuous.comp ((continuous_apply r).comp continuous_subtype_val)) _

/-- A permutation of the inputs of an operation permutes its cubes. -/
theorem relabel_val {j k : ℕ} (e : Fin j ≃ Fin k) (c : (littleCubes n).ops j) (r : Fin k) :
    ((littleCubes n).relabel e c).1 r = c.1 (e.symm r) :=
  rfl

/-- The map `σᵢ` of the little cubes operad deletes the cube with the index `i`. -/
theorem degeneracy_val {j : ℕ} (i : Fin (j + 1)) (c : (littleCubes n).ops (j + 1)) :
    ((littleCubes n).degeneracy i c).1 = c.1 ∘ i.succAbove := by
  funext r
  unfold Operad.degeneracy
  rw [← Operad.relabel_finCongr, relabel_val]
  obtain ⟨m, rfl⟩ := (finCongr (Operad.sum_arity_pointOrUnit i)).surjective r
  rw [Equiv.symm_apply_apply]
  change (c.1 (finSigmaFinEquiv.symm m).1).comp _ = _
  rw [Function.comp_apply, ← ClassMap.degen_fst i m]
  generalize finSigmaFinEquiv.symm m = p
  obtain ⟨l, t⟩ := p
  have hunit : ∀ (b : Bool) (t : Fin (cond b 0 1)),
      ((littleCubes n).toData.pointOrUnit b).1 t = LittleCube.unit := by
    rintro (_ | _) t
    · rfl
    · exact Fin.elim0 t
  rw [hunit]
  ext k <;> simp only [LittleCube.comp, LittleCube.unit, Pi.zero_apply, Pi.one_apply, mul_zero,
    zero_add, mul_one, sub_add_cancel]

/-- Deleting a cube corresponds to the map `σᵢ` of the operad. -/
theorem toOp_succAbove {j : ℕ} (c : Config n (j + 1)) (i : Fin (j + 1)) :
    toOp (c.comp i.succAbove Fin.succAbove_right_injective) =
      (littleCubes n).degeneracy i (toOp c) :=
  Subtype.ext (degeneracy_val i (toOp c)).symm

/-- The map `σᵢ` of the operad corresponds to deleting a cube. -/
theorem ofOp_degeneracy {j : ℕ} (i : Fin (j + 1)) (c : (littleCubes n).ops (j + 1)) :
    ofOp ((littleCubes n).degeneracy i c) =
      (ofOp c).comp i.succAbove Fin.succAbove_right_injective :=
  Subtype.ext (funext fun r => congrArg ofLittleCube (congrFun (degeneracy_val i c) r))

/-- Permuting cubes corresponds to relabelling the inputs along the inverse permutation. -/
theorem toOp_perm {j : ℕ} (c : Config n j) (σ : Equiv.Perm (Fin j)) :
    toOp (c.comp σ σ.injective) = (littleCubes n).relabel σ.symm (toOp c) :=
  rfl

/-- Relabelling the inputs corresponds to permuting the cubes by the inverse permutation. -/
theorem ofOp_relabel {j : ℕ} (σ : Equiv.Perm (Fin j)) (c : (littleCubes n).ops j) :
    ofOp ((littleCubes n).relabel σ c) = (ofOp c).comp σ.symm σ.symm.injective :=
  rfl

variable {X : Type} (x₀ : X)

/-- The class of cubes and labels, sent to the class of their operation and labels in the monad
associated to the little cubes operad. -/
def toMonad : FreeSpace n x₀ → monad.Space (littleCubes n) x₀ :=
  Quot.lift (fun p => monad.mk x₀ (toOp p.2.1) p.2.2) (by
    rintro _ _ (⟨j, c, y, i, hi, rfl, rfl⟩ | ⟨j, c, y, σ, rfl, rfl⟩)
    · dsimp only
      rw [toOp_succAbove, monad.mk_degeneracy]
      congr 1
      funext l
      rcases eq_or_ne l i with rfl | hl
      · rw [Fin.insertNth_apply_same, hi]
      · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hl
        rw [Fin.insertNth_apply_succAbove, Function.comp_apply]
    · dsimp only
      rw [toOp_perm, monad.mk_relabel_perm, Function.comp_assoc, Equiv.self_comp_symm,
        Function.comp_id])

/-- The class of an operation and labels in the monad associated to the little cubes operad, sent
to the class of its cubes and the labels. -/
def ofMonad : monad.Space (littleCubes n) x₀ → FreeSpace n x₀ :=
  Quot.lift (fun p => FreeSpace.mk x₀ (ofOp p.2.1) p.2.2) (by
    rintro _ _ (⟨j, i, c, y, rfl, rfl⟩ | ⟨j, σ, c, y, rfl, rfl⟩)
    · dsimp only
      rw [ofOp_degeneracy]
      refine Eq.trans ?_ (FreeSpace.mk_comp_succAbove (ofOp c) (Fin.insertNth i x₀ y) i
        (Fin.insertNth_apply_same (α := fun _ => X) i x₀ y))
      congr 1
      funext l
      exact (Fin.insertNth_apply_succAbove (α := fun _ => X) i x₀ y l).symm
    · dsimp only
      rw [ofOp_relabel]
      refine Eq.trans ?_ (FreeSpace.mk_comp_perm (ofOp c) (y ∘ σ) σ.symm)
      rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id])

/-- The space `CₙX` of cubes with labels is in bijection with the value at `X` of the monad
associated to the little cubes operad. -/
def freeSpaceEquiv : FreeSpace n x₀ ≃ monad.Space (littleCubes n) x₀ where
  toFun := toMonad x₀
  invFun := ofMonad x₀
  left_inv z := by
    obtain ⟨⟨j, c, y⟩, rfl⟩ := Quot.exists_rep z
    exact congrArg (FreeSpace.mk x₀ · y) ((configHomeomorph n j).symm_apply_apply c)
  right_inv z := by
    obtain ⟨⟨j, c, y⟩, rfl⟩ := Quot.exists_rep z
    exact congrArg (monad.mk x₀ · y) ((configHomeomorph n j).apply_symm_apply c)

/-- The bijection sends the class of cubes and labels to the class of their operation and the
labels. -/
theorem freeSpaceEquiv_mk {j : ℕ} (c : Config n j) (y : Fin j → X) :
    freeSpaceEquiv x₀ (FreeSpace.mk x₀ c y) = monad.mk x₀ (toOp c) y :=
  rfl

/-- The bijection preserves the base point. -/
theorem freeSpaceEquiv_base :
    freeSpaceEquiv x₀ (FreeSpace.base n x₀) = monad.base (littleCubes n) x₀ :=
  congrArg (monad.mk x₀ · Fin.elim0) (Subsingleton.elim _ _)

/-- The bijection sends the single cube that is the whole open cube, labelled `x`, to `η x`. -/
theorem freeSpaceEquiv_unit (x : X) :
    freeSpaceEquiv x₀ (FreeSpace.mk x₀ (ofOp (littleCubes n).one) fun _ => x) =
      monad.unit (littleCubes n) x₀ x :=
  congrArg (monad.mk x₀ · fun _ => x) ((configHomeomorph n 1).apply_symm_apply _)

/-- The bijection commutes with the maps that a based map induces. -/
theorem freeSpaceEquiv_map {X' : Type} {x₀' : X'} (f : X → X') (hf : f x₀ = x₀')
    (z : FreeSpace n x₀) :
    freeSpaceEquiv x₀' (FreeSpace.map f hf z) =
      monad.map (littleCubes n) f hf (freeSpaceEquiv x₀ z) := by
  obtain ⟨⟨j, c, y⟩, rfl⟩ := Quot.exists_rep z
  rfl

variable [TopologicalSpace X]

/-- The bijection is continuous from the value of the monad to `CₙX`. -/
theorem continuous_freeSpaceEquiv_symm :
    Continuous (freeSpaceEquiv (n := n) x₀).symm := by
  refine (monad.isQuotientMap_mk x₀).continuous_iff.2 (continuous_sigma_iff.2 fun j => ?_)
  have hb : Continuous fun p : (littleCubes n).ops j × (Fin j → X) => (ofOp p.1, p.2) :=
    ((configHomeomorph n j).symm.continuous.comp continuous_fst).prodMk continuous_snd
  refine continuous_from_compactlyGenerated (X := (littleCubes n).ops j × (Fin j → X)) _
    fun S g => ?_
  have hg : Continuous fun s => CompactCoherentification.mk (Config n j × (Fin j → X))
      (ofOp (g s).1, (g s).2) :=
    CompactCoherentification.continuous_rng_of_compactSpace.2 (hb.comp g.continuous)
  exact (show Continuous fun p : Σ j, 𝐤(Config n j × (Fin j → X)) => FreeSpace.mk x₀
      ((CompactCoherentification.mk _).symm p.2).1 ((CompactCoherentification.mk _).symm p.2).2
      from continuous_coinduced_rng).comp (continuous_sigmaMk.comp hg)

/-- The bijection is continuous for a Hausdorff space `X`. -/
theorem continuous_freeSpaceEquiv [T2Space X] : Continuous (freeSpaceEquiv (n := n) x₀) := by
  refine FreeSpace.continuous_iff.2 fun j => ?_
  refine CompactCoherentification.continuous_dom_iff.2 fun K hK => ?_
  rw [continuousOn_iff_continuous_domRestrict]
  have hCube : T2Space (Cube n) := inferInstanceAs (T2Space (Subtype _))
  have hConfig : T2Space (Config n j) := inferInstanceAs (T2Space (Subtype _))
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hf : Continuous fun p : Config n j × (Fin j → X) => (toOp p.1, p.2) :=
    ((configHomeomorph n j).continuous.comp continuous_fst).prodMk continuous_snd
  exact (monad.isQuotientMap_mk x₀).continuous.comp
    ((continuous_sigmaMk (σ := fun j => monad.Summand (littleCubes n) X j) (i := j)).comp
      (continuous_compactlyGenerated_of_compHaus (CompHaus.of K)
        ⟨fun k => (toOp k.1.1, k.1.2), hf.comp continuous_subtype_val⟩))

/-- For a Hausdorff space `X`, the space `CₙX` of cubes with labels is homeomorphic to the value
at `X` of the monad associated to the little cubes operad, by the map that keeps the cubes and
the labels. -/
theorem exists_freeSpaceHomeomorph [T2Space X] :
    ∃ e : FreeSpace n x₀ ≃ₜ monad.Space (littleCubes n) x₀,
      ∀ (j : ℕ) (c : Config n j) (y : Fin j → X),
        e (FreeSpace.mk x₀ c y) = monad.mk x₀ (toOp c) y :=
  ⟨{ freeSpaceEquiv x₀ with
      continuous_toFun := continuous_freeSpaceEquiv x₀
      continuous_invFun := continuous_freeSpaceEquiv_symm x₀ }, fun _ _ _ => rfl⟩

end FoundationalLemmas.RelLittleCubesMonad
