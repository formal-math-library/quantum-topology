/-
The obstructions of fixed maps in the bundle of the obstructions of all stable maps.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.ObstructionFibre
import Canon.Lemmas.GromovWitten.VirtualClass.DilatedAssembly
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionAction
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionSum

/-!
# The obstructions of fixed maps

The stable maps to the sphere that are put together along a numbered graph form a product of moduli
spaces of stable curves, and the spaces `H¹(C, f^* O(-1))` a torus bundle over it.  Its vectors are
vectors of the bundle over the space of all stable maps, and the multiplicative group acts on them
with the weights of the torus bundle.

## Main definition

* `GromovWitten.FixedMaps.obstructionMap`: its map to the bundle over all stable maps.

## Main results

* `GromovWitten.FixedMaps.obstructionMap_mk`
* `GromovWitten.FixedMaps.dilate_obstructionMap_mk`: the action of the multiplicative group.
-/

open Function Set GromovWitten.TorusKnotBrane StableMappingClass.Moduli RiemannSurface
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {ι : Type} [Fintype ι] {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e}
  {m : Fin n → Fin a ⊕ Fin b} {C : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ m v)}
  {f : StableMap g (h + n) d} {i : ∀ v, (C v).carrier → f.curve.carrier}
  {j : Fin e → OnePoint ℂ → f.curve.carrier}

variable {t : ℂ} {u : ι → ℂ}

/-- The vectors of a fibre as families of vectors of `H¹(C, f^* O(-1))`. -/
def IsAssembly.obstructionVector (hA : IsAssembly Γ m C f i j)
    (x : (obstructionSum Γ m t u).fibre C) : ι → f.Obstruction :=
  fun k => hA.obstructionEquiv (.inr one_pos) t (u k) fun y => x ⟨k, y⟩

/-- Isomorphic vectors of the fibres are isomorphic families of vectors. -/
theorem IsAssembly.mk_obstructionVector_map
    {C' : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ m v)} {f' : StableMap g (h + n) d}
    {i' : ∀ v, (C' v).carrier → f'.curve.carrier} {j' : Fin e → OnePoint ℂ → f'.curve.carrier}
    (hA : IsAssembly Γ m C f i j) (hA' : IsAssembly Γ m C' f' i' j')
    {φ : ∀ v, Biholomorph (C v).carrier (C' v).carrier} (hφ : ∀ v, IsNodalIso (C v) (C' v) (φ v))
    (x : (obstructionSum Γ m t u).fibre C) :
    StableMap.ObstructionBundle.mk (hA'.obstructionVector ((obstructionSum Γ m t u).map φ hφ x)) =
      StableMap.ObstructionBundle.mk (hA.obstructionVector x) := by
  obtain ⟨H, hH, h1, h2⟩ := hA.exists_isIso hA' (φ := fun v => (φ v).toEquiv) fun v _ =>
    ⟨φ v, hφ v, rfl⟩
  exact Eq.symm (Quotient.sound (s := StableMap.obstructionSetoid ι g (h + n) d) (a := ⟨f, _⟩)
    (b := ⟨f', _⟩) ⟨H, hH, fun k θ => (LinearMap.congr_fun (hA.obstructionEquiv_map hA'
      (.inr one_pos) t (u k) hH hφ h1 h2 fun y => x ⟨k, y⟩) θ).symm⟩)

/-- **The map of the bundle over the fixed maps** to the bundle over all stable maps. -/
def obstructionMap (hpt : ∀ v, IsPoint Γ m v → ∃ s, slotVertex Γ m (.inl s) = v) :
    (obstructionSum Γ m t u).Total → StableMap.ObstructionBundle ι g (h + n) d :=
  have hA := exists_isAssembly (N := numPoints Γ m) (fun _ hv => (if_neg hv).symm) hpt
  Quotient.lift (fun x => .mk ((hA x.1).choose_spec.choose_spec.choose_spec.obstructionVector x.2))
    fun _ _ ⟨_, hφ, hx⟩ => hx ▸ (IsAssembly.mk_obstructionVector_map _ _ hφ _).symm

variable (hpt : ∀ v, IsPoint Γ m v → ∃ s, slotVertex Γ m (.inl s) = v)

/-- The map may be read on any assembled map. -/
theorem obstructionMap_mk (hA : IsAssembly Γ m C f i j) (x : (obstructionSum Γ m t u).fibre C) :
    obstructionMap hpt (.mk x) = .mk (hA.obstructionVector x) := by
  refine (IsAssembly.mk_obstructionVector_map _ hA (fun v => isNodalIso_refl (C v)) x).symm.trans ?_
  exact congrArg (fun x => StableMap.ObstructionBundle.mk (hA.obstructionVector x)) (funext fun y =>
    ((obstructionSum Γ m t u).bundle y).map_refl _ (x y))

include hpt in
/-- Every vector lies over an assembled map. -/
theorem exists_isAssembly_mk (x : (obstructionSum Γ m t u).Total) :
    ∃ C f i j, IsAssembly Γ m C f i j ∧ ∃ y : (obstructionSum Γ m t u).fibre C, .mk y = x := by
  obtain ⟨⟨C, y⟩, rfl⟩ := Quotient.mk_surjective x
  obtain ⟨f, i, j, hA⟩ := exists_isAssembly (fun _ hv => (if_neg hv).symm) hpt C
  exact ⟨C, f, i, j, hA, y, rfl⟩

/-- It lies over the gluing map. -/
theorem proj_obstructionMap (x : (obstructionSum Γ m t u).Total) :
    (obstructionMap hpt x).proj = glueMap hpt ((obstructionSum Γ m t u).proj x) := by
  obtain ⟨C, f, i, j, hA, x, rfl⟩ := exists_isAssembly_mk hpt x
  exact (congrArg _ (obstructionMap_mk hpt hA x)).trans (glueMap_mk hpt hA).symm

/-- It respects the scalars. -/
theorem obstructionMap_smul (a : ℂ) (x : (obstructionSum Γ m t u).Total) :
    obstructionMap hpt (a • x) = a • obstructionMap hpt x := by
  obtain ⟨C, f, i, j, hA, x, rfl⟩ := exists_isAssembly_mk hpt x
  refine (obstructionMap_mk hpt hA (a • x)).trans (Eq.trans ?_
    (congrArg (a • ·) (obstructionMap_mk hpt hA x)).symm)
  exact congrArg StableMap.ObstructionBundle.mk (funext fun k =>
    map_smul (hA.obstructionEquiv _ t _) a fun y => x ⟨k, y⟩)

/-- Only the zero vectors become zero. -/
theorem zero_smul_of_obstructionMap {x : (obstructionSum Γ m t u).Total}
    (hx : (0 : ℂ) • obstructionMap hpt x = obstructionMap hpt x) : (0 : ℂ) • x = x := by
  obtain ⟨C, f, i, j, hA, x, rfl⟩ := exists_isAssembly_mk hpt x
  replace hx := (congrArg ((0 : ℂ) • ·) (obstructionMap_mk hpt hA x)).symm.trans
    (hx.trans (obstructionMap_mk hpt hA x))
  obtain ⟨e, he, h⟩ := Quotient.exact hx
  have h0 : x = 0 := funext fun ⟨k, y⟩ => by
    have h1 : hA.obstructionEquiv (.inr one_pos) t (u k) (fun y => x ⟨k, y⟩) = 0 :=
      LinearMap.ext fun θ => (h k θ).symm.trans (zero_mul _)
    exact congrFun ((LinearEquiv.map_eq_zero_iff _).1 h1) y
  exact congrArg TorusBundle.Total.mk ((zero_smul ℂ x).trans h0.symm)

section Dilation

variable {s : ℂˣ} {r : Fin e → ℂˣ} {l : ℤ}

/-- **The restriction to a cover** of a differential that is carried over to another map. -/
theorem IsAssembly.formPolynomial_dilateForms (hA : IsAssembly Γ m C f i j)
    (hr : ∀ k, r k ^ (Γ.degree k : ℕ) = s⁻¹) (w : ℤ)
    (θ : lineForms f.curve.node (dilation s • f).toFun l) (k : Fin e) :
    hA.formPolynomial l k (dilateForms w (fun _ => rfl) θ) =
      Polynomial.C ((s ^ w : ℂˣ) : ℂ) * ((hA.dilation_smul hr).formPolynomial l k θ).comp
        (Polynomial.C (((r k)⁻¹ : ℂˣ) : ℂ) * Polynomial.X) := by
  have hz' : ∀ w : ℂ, w ∈ chartZero.target := fun w => by rw [chartZero_target]; trivial
  refine (hA.formPolynomial_eq_iff _ k).2 fun z hz => ?_
  have hz1 : (((r k)⁻¹ : ℂˣ) : ℂ) * z ≠ 0 := mul_ne_zero (Units.ne_zero _) hz
  have h1 := ((hA.dilation_smul hr).formPolynomial_eq_iff θ k).1 rfl _ hz1
  have h2 := tensorAlong_comp (J := j k ∘ chartZero.symm) (h := ((r k : ℂ) * ·))
    (J' := (fun z => j k (dilation (r k) • z)) ∘ chartZero.symm)
    (isTensorAt_of_mem_formsOn (θ.2.1 false) _) (((hA.cover k).1 _).comp _
      (mdifferentiableAt_atlas_symm chartZero_mem_atlas (hz' _)))
    (differentiableAt_id.const_mul (r k : ℂ)) (.of_forall fun w => congrArg (j k)
      (dilation_smul_coe (r k) w)) (z := (((r k)⁻¹ : ℂˣ) : ℂ) * z)
  rw [pullForm_apply, indicator_of_mem (hz' _)] at h1
  rw [Units.mul_inv_cancel_left, deriv_const_mul_id', zpow_one] at h2
  have h3 := h2.symm.trans h1
  rw [coe_dilateForms, Units.smul_def, map_smul]
  change ((s ^ w : ℂˣ) : ℂ) * pullForm (j k) _ _ z = _
  rw [pullForm_apply, indicator_of_mem (hz' _), Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_div_assoc]
  refine congrArg _ (mul_right_cancel₀ (r k).ne_zero (h3.trans ?_))
  rw [Units.val_inv_eq_inv_val]
  field_simp

/-- **The residue at the end of a cover** of a differential that is carried over to another map. -/
theorem IsAssembly.endResidue_dilateForms (hA : IsAssembly Γ m C f i j)
    (hr : ∀ k, r k ^ (Γ.degree k : ℕ) = s⁻¹) (w : ℤ)
    (θ : lineForms f.curve.node (dilation s • f).toFun l) (y : Fin e × Bool) :
    hA.endResidue l y (dilateForms w (fun _ => rfl) θ) =
      frameNumber s w l y.2 * (hA.dilation_smul hr).endResidue l y θ := by
  have h := (hA.dilation_smul hr).hasSimpleResidue_endResidue θ y
  rw [dilation_smul_endPoint] at h
  exact (hA.hasSimpleResidue_endResidue _ y).unique
    ((h.const_mul (frameNumber s w l y.2 : ℂ)).congr fun z => mul_left_comm ..)

/-- **The restriction to the curve of a vertex** of a differential that is carried over to another
map. -/
theorem IsAssembly.vertexForm_dilateForms (hA : IsAssembly Γ m C f i j)
    (hr : ∀ k, r k ^ (Γ.degree k : ℕ) = s⁻¹) (w : ℤ)
    (θ : lineForms f.curve.node (dilation s • f).toFun l) {v : Fin a ⊕ Fin b}
    (hv : ¬ IsPoint Γ m v) :
    hA.vertexForm l hv (dilateForms w (fun _ => rfl) θ) =
      (frameNumber s w l v.isRight : ℂ) • (hA.dilation_smul hr).vertexForm l hv θ :=
  Subtype.ext ((pullForm (i v)).map_smul (frameNumber s w l v.isRight : ℂ) _)

/-- **The vectors of a fibre, carried over to another map**: the components are multiplied by
numbers. -/
theorem IsAssembly.dilateVector_obstructionEquiv (hA : IsAssembly Γ m C f i j)
    (hr : ∀ k, r k ^ (Γ.degree k : ℕ) = s⁻¹) (w : ℤ) {u : ℂ}
    {x x' : (obstructionBundle Γ m t u (-1)).fibre C}
    (h1 : ∀ v, (obstructionFibreEquiv Γ m C t u (-1) x').1 v =
      (frameNumber s w 1 v.1.isRight : ℂ) • (obstructionFibreEquiv Γ m C t u (-1) x).1 v)
    (h2 : ∀ c, (obstructionFibreEquiv Γ m C t u (-1) x').2.1 c =
      frameNumber s w 1 c.1.1.2 * (obstructionFibreEquiv Γ m C t u (-1) x).2.1 c)
    (h3 : ∀ k y, (obstructionFibreEquiv Γ m C t u (-1) x').2.2 k y =
      (s ^ w * (r k)⁻¹ ^ (y : ℤ) : ℂˣ) * (obstructionFibreEquiv Γ m C t u (-1) x).2.2 k y) :
    StableMap.dilateVector w s (hA.obstructionEquiv (.inr one_pos) t u x) =
      (hA.dilation_smul hr).obstructionEquiv (.inr one_pos) t u x' := by
  refine LinearMap.ext fun θ => ?_
  refine (hA.obstructionEquiv_apply (.inr one_pos) t u x (dilateForms w (fun _ => rfl) θ)).trans
    (Eq.trans ?_ ((hA.dilation_smul hr).obstructionEquiv_apply (.inr one_pos) t u x' θ).symm)
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun v _ => ?_) (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun c _ => ?_) (Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun y _ => ?_))
  · rw [h1]
    exact (congrArg _ (hA.vertexForm_dilateForms hr w θ v.2)).trans (map_smul _ _ _)
  · rw [h2]
    exact (congrArg (· * _) (hA.endResidue_dilateForms hr w θ c.1.1)).trans
      ((mul_assoc ..).trans (mul_left_comm ..))
  · have h4 : (hA.formPolynomial 1 k (dilateForms w (fun _ => rfl) θ)).coeff (y : ℤ).toNat =
        (s ^ w * (r k)⁻¹ ^ (y : ℤ) : ℂˣ) *
          ((hA.dilation_smul hr).formPolynomial 1 k θ).coeff (y : ℤ).toNat := by
      have hy : ((y : ℤ).toNat : ℤ) = y := Int.toNat_of_nonneg (Finset.mem_Ioo.1 y.2).1.le
      rw [hA.formPolynomial_dilateForms hr, Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff,
        mul_comm (Polynomial.coeff _ _), ← mul_assoc, Units.val_mul, ← hy, zpow_natCast,
        Units.val_pow_eq_pow_val, Int.toNat_natCast]
    rw [h3]
    exact (congrArg (· * _) h4).trans ((mul_assoc ..).trans (mul_left_comm ..))

end Dilation

/-- **The multiplicative group acts on the vectors over the fixed maps** with the weights of the
torus bundle, multiplied by a common multiple `M` of the degrees of the covers. -/
theorem dilate_obstructionMap_mk {w : ι → ℤ} (hu : ∀ k, u k = w k) {M : ℤ}
    (hM : ∀ k, ((Γ.degree k : ℕ) : ℤ) ∣ M) {K : (obstructionSum Γ m 1 u).index → ℤ}
    (hK : ∀ y, (K y : ℂ) = M * (obstructionSum Γ m 1 u).weight y) (t : ℂˣ)
    (x : (obstructionSum Γ m 1 u).fibre C) :
    StableMap.ObstructionBundle.dilate w (t ^ M) (obstructionMap hpt (.mk x)) =
      obstructionMap hpt (.mk fun y => ((t ^ K y : ℂˣ) : ℂ) • x y) := by
  obtain ⟨f, i, j, hA⟩ := exists_isAssembly (fun _ hv => (if_neg hv).symm) hpt C
  choose q hq using hM
  have hr : ∀ k, ((t ^ q k)⁻¹) ^ (Γ.degree k : ℕ) = (t ^ M)⁻¹ := fun k => by
    rw [inv_pow, ← zpow_natCast, ← zpow_mul, hq k, mul_comm]
  rw [obstructionMap_mk hpt hA, obstructionMap_mk hpt (hA.dilation_smul hr),
    StableMap.ObstructionBundle.dilate_mk]
  have hframe (k) (b : Bool) {a : ℤ} (ha : (a : ℂ) = M * frameWeight 1 (u k) (-1) b) :
      t ^ a = frameNumber (t ^ M) (w k) 1 b := by
    rw [frameNumber, ← zpow_mul]
    refine congrArg _ (Int.cast_injective (α := ℂ) (ha.trans ?_))
    rw [hu, frameWeight]
    split_ifs <;> push_cast <;> ring
  refine congrArg StableMap.ObstructionBundle.mk (funext fun k =>
    hA.dilateVector_obstructionEquiv hr (w k) (fun v => ?_) (fun c => ?_) fun l y => ?_)
  · exact congrArg (fun a : ℂˣ => (a : ℂ) • x _) (hframe k _ (hK ⟨k, false, v, ()⟩))
  · have h := hframe k _ (hK ⟨k, true, false, crossingEquiv Γ m c, ()⟩)
    rw [← isRight_slotVertex (Γ := Γ) (m := m) c.1.1]
    exact congrArg (fun a : ℂˣ => (a : ℂ) * x ⟨k, true, false, crossingEquiv Γ m c, ()⟩ ()) h
  · have h : t ^ K ⟨k, true, true, l, y, ()⟩ =
        (t ^ M) ^ w k * ((t ^ q l)⁻¹)⁻¹ ^ (y : ℤ) := by
      rw [inv_inv, ← zpow_mul, ← zpow_mul, ← zpow_add]
      refine congrArg _ (Int.cast_injective (α := ℂ) ((hK _).trans ?_))
      have hd : ((Γ.degree l : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Γ.degree_pos l).ne'
      change M * (u k + (y : ℤ) * (1 / (Γ.degree l : ℕ))) = _
      rw [hu, hq l]
      push_cast
      field_simp
    exact congrArg (fun a : ℂˣ => (a : ℂ) * x ⟨k, true, true, l, y, ()⟩ ()) h

end GromovWitten.FixedMaps
