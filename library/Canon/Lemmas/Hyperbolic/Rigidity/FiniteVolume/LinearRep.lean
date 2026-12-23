/-
The isometries of the upper half-space as linear maps in hyperboloid coordinates.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.BoundaryFilter
import Canon.Lemmas.Hyperbolic.Rigidity.HalfSpaceCoord
import Canon.Lemmas.Hyperbolic.Rigidity.ModelSpace

/-!
# The linear representation of the isometries of the upper half-space

An isometry of the upper half-space is the restriction of exactly one linear map of the space of
pairs containing the hyperboloid. For an isometry that moves the base point by a bounded amount
this map is bounded, and conversely it moves the base point by a bounded amount when this map is
near the identity.

## Main results

* `Hyperbolic.HalfSpaceModel.linearRep`: the representation.
* `Hyperbolic.HalfSpaceModel.exists_norm_linearRep_le`: the bound of its norm.
* `Hyperbolic.HalfSpaceModel.cosh_dist_le_one_add_norm_linearRep_sub_one`: the converse bound.
* `Hyperbolic.HalfSpaceModel.exists_isometry_apply_eq_base`: every point is moved to the base
  point by an isometry.
-/

open Real

noncomputable section

namespace Hyperbolic.HalfSpaceModel

open HyperboloidCoord

variable {n : ℕ}

/-- The hyperboloid coordinates are a model of hyperbolic space. -/
theorem isModel_coord : IsModel (coord (n := n)) :=
  ⟨cosh_dist_coord, coord_surjective⟩

/-- The point of the hyperboloid over a point of the upper half-space. -/
def hyperboloid (x : HalfSpaceModel n) : ℝ × EuclideanSpace ℝ (Fin (n + 1)) :=
  lift (coord x)

theorem lorentzProd_hyperboloid (x y : HalfSpaceModel n) :
    lorentzProd (hyperboloid x) (hyperboloid y) = cosh (dist x y) :=
  isModel_coord.lorentzProd_lift x y

theorem span_range_hyperboloid :
    Submodule.span ℝ (Set.range (hyperboloid (n := n))) = ⊤ := by
  by_contra hsp
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hsp)
  set z : ℝ × EuclideanSpace ℝ (Fin (n + 1)) := (f (1, 0),
    -((InnerProductSpace.toDual ℝ _).symm (LinearMap.toContinuousLinearMap
      (f.comp (LinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin (n + 1)))))))) with hzdef
  have hz : ∀ w, lorentzProd z w = f w := fun w => by
    rw [lorentzProd_apply, hzdef]
    simp only [inner_neg_left, InnerProductSpace.toDual_symm_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearMap.inr_apply]
    have hw : w = w.1 • ((1, 0) : ℝ × EuclideanSpace ℝ (Fin (n + 1))) + (0, w.2) := by
      ext <;> simp
    conv_rhs => rw [hw, map_add, map_smul, smul_eq_mul]
    ring
  refine hf (LinearMap.ext fun w => ?_)
  rw [← hz, isModel_coord.eq_zero_of_forall_lorentzProd_lift isOpen_univ
    ⟨mk' 0 1 one_pos, trivial⟩ (z := z) fun u _ =>
      (hz _).trans (hle (Submodule.subset_span ⟨u, rfl⟩))]
  simp

theorem exists_linearMap_hyperboloid (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :
    ∃ T : (ℝ × EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin (n + 1)),
      ∀ x, T (hyperboloid x) = hyperboloid (g x) := by
  obtain ⟨B, hBS, hBspan, hBli⟩ := exists_linearIndependent ℝ (Set.range (hyperboloid (n := n)))
  rw [span_range_hyperboloid] at hBspan
  let bv : Module.Basis B ℝ (ℝ × EuclideanSpace ℝ (Fin (n + 1))) := Module.Basis.mk hBli (by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hBspan])
  choose u hu using fun b : B => hBS b.2
  let T := bv.constr ℝ fun b => hyperboloid (g (u b))
  have hadj : ∀ y : HalfSpaceModel n,
      ((lorentzProd (E := EuclideanSpace ℝ (Fin (n + 1)))).flip (hyperboloid (g y))).comp T =
        (lorentzProd (E := EuclideanSpace ℝ (Fin (n + 1)))).flip (hyperboloid y) := fun y =>
    bv.ext fun b => by
      rw [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.flip_apply,
        show T (bv b) = hyperboloid (g (u b)) from bv.constr_basis ℝ _ b,
        lorentzProd_hyperboloid, g.dist_eq, ← lorentzProd_hyperboloid, hu, Module.Basis.mk_apply]
  refine ⟨LinearMap.toContinuousLinearMap T, fun x => sub_eq_zero.1 ?_⟩
  refine isModel_coord.eq_zero_of_forall_lorentzProd_lift isOpen_univ
    ⟨mk' 0 1 one_pos, trivial⟩ fun y _ => ?_
  obtain ⟨y, rfl⟩ := g.surjective y
  have h := LinearMap.congr_fun (hadj y) (hyperboloid x)
  rw [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.flip_apply] at h
  rw [LinearMap.coe_toContinuousLinearMap', map_sub, LinearMap.sub_apply]
  change lorentzProd (T (hyperboloid x)) (hyperboloid (g y)) -
    lorentzProd (hyperboloid (g x)) (hyperboloid (g y)) = 0
  rw [h, lorentzProd_hyperboloid, lorentzProd_hyperboloid, g.dist_eq, sub_self]

theorem linearMap_eq_of_apply_hyperboloid
    {S T : (ℝ × EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin (n + 1))}
    (h : ∀ x, S (hyperboloid x) = T (hyperboloid x)) : S = T :=
  ContinuousLinearMap.coe_injective
    (LinearMap.ext_on span_range_hyperboloid fun _ ⟨x, hx⟩ => hx ▸ h x)

/-- The representation of the isometries of the upper half-space by linear maps. -/
def linearRep : (HalfSpaceModel n ≃ᵢ HalfSpaceModel n) →*
    ((ℝ × EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin (n + 1))) where
  toFun g := (exists_linearMap_hyperboloid g).choose
  map_one' := linearMap_eq_of_apply_hyperboloid fun x => by
    rw [(exists_linearMap_hyperboloid 1).choose_spec]
    rfl
  map_mul' g h := linearMap_eq_of_apply_hyperboloid fun x => by
    change _ = (exists_linearMap_hyperboloid g).choose
      ((exists_linearMap_hyperboloid h).choose (hyperboloid x))
    rw [(exists_linearMap_hyperboloid (g * h)).choose_spec,
      (exists_linearMap_hyperboloid h).choose_spec, (exists_linearMap_hyperboloid g).choose_spec]
    rfl

theorem linearRep_hyperboloid (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) (x : HalfSpaceModel n) :
    linearRep g (hyperboloid x) = hyperboloid (g x) :=
  (exists_linearMap_hyperboloid g).choose_spec x

theorem linearRep_injective : Function.Injective (linearRep (n := n)) := fun g h hgh =>
  IsometryEquiv.ext fun x => isModel_coord.injective (congrArg Prod.snd
    (show hyperboloid (g x) = hyperboloid (h x) by
      rw [← linearRep_hyperboloid, ← linearRep_hyperboloid, hgh]))

theorem coord_base : coord (mk' (0 : EuclideanSpace ℝ (Fin n)) 1 one_pos) = 0 := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [coord, mk', joinCoord, height, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
  · simp [coord, mk', joinCoord]

theorem hyperboloid_base :
    hyperboloid (mk' (0 : EuclideanSpace ℝ (Fin n)) 1 one_pos) = (1, 0) := by
  rw [hyperboloid, coord_base, lift, time_zero]

theorem norm_hyperboloid_le (x : HalfSpaceModel n) :
    ‖hyperboloid x‖ ≤ cosh (dist x (mk' 0 1 one_pos)) := by
  have h : cosh (dist x (mk' 0 1 one_pos)) = time (coord x) := by
    rw [dist_comm, cosh_dist_origin cosh_dist_coord coord_base]
  rw [h, hyperboloid, lift, Prod.norm_def]
  refine max_le (le_of_eq (norm_of_nonneg (time_pos _).le)) ?_
  refine le_of_pow_le_pow_left₀ two_ne_zero (time_pos _).le ?_
  rw [time_sq]
  linarith

/-- The linear maps of the isometries that move the base point by a bounded amount are
bounded. -/
theorem exists_norm_linearRep_le (n : ℕ) (D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n,
      dist (g (mk' 0 1 one_pos)) (mk' 0 1 one_pos) ≤ D → ‖linearRep g‖ ≤ C := by
  obtain ⟨B, hBS, hBspan, hBli⟩ := exists_linearIndependent ℝ (Set.range (hyperboloid (n := n)))
  rw [span_range_hyperboloid] at hBspan
  let bv : Module.Basis B ℝ (ℝ × EuclideanSpace ℝ (Fin (n + 1))) := Module.Basis.mk hBli (by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hBspan])
  have : Fintype B := FiniteDimensional.fintypeBasisIndex bv
  choose u hu using fun b : B => hBS b.2
  set M := ∑ b : B, cosh (|D| + dist (u b) (mk' 0 1 one_pos))
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => (cosh_pos _).le
  obtain ⟨C, hC, hop⟩ := bv.exists_opNorm_le (F := ℝ × EuclideanSpace ℝ (Fin (n + 1)))
  refine ⟨C * M, by positivity, fun g hg => hop hM fun b => ?_⟩
  rw [Module.Basis.mk_apply, ← hu, linearRep_hyperboloid]
  refine (norm_hyperboloid_le _).trans ?_
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => (cosh_pos _).le) (Finset.mem_univ b))
  rw [cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg (by positivity)]
  refine (dist_triangle _ (g (mk' 0 1 one_pos)) _).trans ?_
  rw [g.dist_eq]
  linarith [le_abs_self D]

/-- An isometry whose linear map is near the identity moves the base point little. -/
theorem cosh_dist_le_one_add_norm_linearRep_sub_one
    (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :
    cosh (dist (g (mk' 0 1 one_pos)) (mk' 0 1 one_pos)) ≤ 1 + ‖linearRep g - 1‖ := by
  have h : cosh (dist (g (mk' 0 1 one_pos)) (mk' 0 1 one_pos)) =
      (hyperboloid (g (mk' 0 1 one_pos))).1 := by
    rw [← lorentzProd_hyperboloid, hyperboloid_base, lorentzProd_apply]
    simp
  have h1 := (linearRep g - 1).le_opNorm (1, 0)
  rw [sub_apply, one_apply_eq_self, ← hyperboloid_base,
    linearRep_hyperboloid] at h1
  have h2 := (norm_fst_le _).trans h1
  rw [hyperboloid_base, Prod.fst_sub, Real.norm_eq_abs, abs_le] at h2
  have h3 : ‖((1, 0) : ℝ × EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by
    simp [Prod.norm_def]
  rw [h3, mul_one] at h2
  linarith [h2.2]

/-- Every point is taken to the base point by an isometry. -/
theorem exists_isometry_apply_eq_base (x : HalfSpaceModel n) :
    ∃ a : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, a x = mk' 0 1 one_pos :=
  ⟨similarity x.height⁻¹ (inv_pos.2 (height_pos' x)) (.refl ℝ _) (-(x.height⁻¹ • horiz x)),
    ext_horiz (by simp) (by simp [(height_pos' x).ne'])⟩

end Hyperbolic.HalfSpaceModel
