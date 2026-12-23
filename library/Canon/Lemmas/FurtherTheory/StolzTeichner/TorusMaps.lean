import Canon.Lemmas.FurtherTheory.StolzTeichner.ClosedSurface
import Canon.Lemmas.FurtherTheory.StolzTeichner.Torus

/-!
# Translations of super Euclidean tori

Let a morphism of the parameters carry the lattices of two families of tori to each other.  Then
every point of the plane over the parameters, also an odd one if `θ` is periodic, gives an isometry
of the families over this morphism.

## Main definitions

* `FurtherTheory.SuperTorus.torus`: the family of tori as a bordism from the empty collar to itself.
* `FurtherTheory.SuperTorus.translate`: the isometry given by a point of the plane.
* `FurtherTheory.SuperTorus.theta`: the odd coordinate of the tori with periodic spin structure.

## Main results

* `FurtherTheory.SuperTorus.onGlobal_theta`: an odd translation adds a function of the parameters to
  the odd coordinate.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.SuperTorus

open CSManifold

variable {p q : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))} {τ : EuclideanSpace ℝ (Fin p) → ℂ}
  {hτ : ContDiffOn ℝ ∞ τ V} {h0 : ∀ s : V, 0 < (τ s).im} {p' q' : ℕ}
  {V' : Opens (EuclideanSpace ℝ (Fin p'))} {τ' : EuclideanSpace ℝ (Fin p') → ℂ}
  {hτ' : ContDiffOn ℝ ∞ τ' V'} {h0' : ∀ s : V', 0 < (τ' s).im} {s : ℤˣ × ℤˣ}
  {f : Hom (superDomain p' q' V') (superDomain p q V)}
  (hf : ∀ k, (latticePoint hτ k).comp f = latticePoint hτ' k)
  {a : PlanePoint (superDomain p' q' V') ⊤} (ha : ∀ k, (sign s k : ℤ) • a.θ = a.θ)

include hf in
theorem act_comp_planeMap (k : ℤ × ℤ) : (act hτ s k).comp (planeMap f a 1) =
    planeMap f ((latticePoint hτ' k).move (sign s k) a) (sign s k) := by
  rw [act, planeMap_comp, mul_one, hf]
  rfl

include hf ha in
theorem planeMap_comp_act (k : ℤ × ℤ) :
    (planeMap f a 1).comp (act hτ' s k) = (act hτ s k).comp (planeMap f a 1) := by
  rw [act_comp_planeMap hf, act, planeMap_comp, one_mul]
  refine congrArg (fun b => planeMap f b (sign s k)) (PlanePoint.ext (add_comm _ _) ?_ ?_)
  · refine congrArg₂ (· + ·) (add_comm _ _) ?_
    exact ((congrArg _ (smul_zero _)).trans (mul_zero _)).trans (zero_mul _).symm
  · refine (congrArg (_ + ·) (smul_zero _)).trans ((add_zero _).trans ?_)
    exact ((zero_add _).trans (ha k)).symm

include hf ha in
theorem toQuotient_comp_planeMap (k : ℤ × ℤ) :
    ((covering hτ h0 s).toQuotient.comp (planeMap f a 1)).comp (act hτ' s k) =
      (covering hτ h0 s).toQuotient.comp (planeMap f a 1) := by
  have h := (covering (q := q) hτ h0 s).toQuotient_comp_act (.ofAdd k)
  refine (congrArg (covering (q := q) hτ h0 s).toQuotient.comp (planeMap_comp_act hf ha k)).trans ?_
  exact congrArg (fun g : Hom _ (covering (q := q) hτ h0 s).quotient => g.comp (planeMap f a 1)) h

/-- The translation of tori by a point of the plane over the parameters. -/
def translate : EuclideanFamily.Isometry f (family hτ' h0' s) (family hτ h0 s) :=
  (isIsometric hτ' h0' s).isometry (isIsometric hτ h0 s) (planeMap f a 1)
    (fun k => toQuotient_comp_planeMap hf ha k.toAdd)
    fun k => ⟨wholeIsometry f ((latticePoint hτ' k.toAdd).move (sign s k.toAdd) a) (sign s k.toAdd),
      (act_comp_planeMap hf k.toAdd).symm⟩

include hf in
theorem apply_eq (v : V') : τ (f v).1 = τ' v := by
  have h := hasValue_latticePoint (q := q') hτ' (0, 1) v
  rw [← hf] at h
  have h' := ((hasValue_latticePoint (q := q) hτ (0, 1) (f v)).pullback f).restrict
    (top_le_comap (U := ⊤) fun _ => trivial) trivial
  simpa using h'.unique (U := ⊤) trivial h

theorem translate_comp : (translate (h0 := h0) (h0' := h0') hf ha).map.comp
    (covering hτ' h0' s).toQuotient = (covering hτ h0 s).toQuotient.comp (planeMap f a 1) :=
  (covering hτ' h0' s).desc_comp _ fun k => toQuotient_comp_planeMap hf ha k.toAdd

/-- On the points the translation adds numbers that depend on the parameters to both angles. -/
theorem exists_translate_apply : ∃ c : V' → ℝ × ℝ, ∀ y : Points V',
    (translate (h0 := h0) (h0' := h0') hf ha).map y =
      ((f y.1, (((c y.1).1 : AddCircle (1 : ℝ)) + y.2.1, ((c y.1).2 : AddCircle (1 : ℝ)) + y.2.2)) :
        Points V) := by
  choose w hw using fun v : V' => exists_hasValue (M := superDomain p' q' V') (U := ⊤) (x := v)
    trivial a.z
  refine ⟨fun v => realCoords (τ' v) (w v), fun y => ?_⟩
  obtain ⟨x, rfl⟩ := (covering (q := q') hτ' h0' s).surjective_proj y
  refine (congrArg (fun g : Hom (wholePlane q' V') (family hτ h0 s).total => g x)
    (translate_comp hf ha)).trans ?_
  let v : V' := wholeProj q' V' x
  have hx : splitPlane p (planeMap f a 1 x).1 = ((f v).1, w v + (splitPlane p' x.1).2) :=
    splitPlane_toWhole (HasValue.add (U := ⊤) trivial
      (((hw v).pullback (wholeProj q' V')).restrict _ trivial) (hasValue_zCoord x))
  have hc : coords hτ h0 (planeMap f a 1 x) =
      (f v, realCoords (τ' v) (w v) + (coords hτ' h0' x).2) := by
    have h₁ := congrArg Prod.fst hx
    refine Prod.ext (Subtype.ext h₁) ?_
    refine (congrArg (fun y : EuclideanSpace ℝ (Fin p) × ℂ => realCoords (τ y.1) y.2) hx).trans ?_
    have h₂ := realCoords_add (τ' v) (splitPlane p' x.1).2 (realCoords (τ' v) (w v))
      (im_ne_zero h0' v.2)
    rw [realCoords_spec _ _ (im_ne_zero h0' v.2)] at h₂
    exact (congrArg (fun c => realCoords c _) (apply_eq hf v)).trans h₂
  exact congrArg (fun y : V × (ℝ × ℝ) => ((y.1, ((y.2.1 : AddCircle (1 : ℝ)),
    (y.2.2 : AddCircle (1 : ℝ)))) : Points V)) hc

/-- The translation is bijective on the fibres. -/
theorem bijOn_translate (v : V') : BijOn (translate (h0 := h0) (h0' := h0') hf ha).map
    ((family hτ' h0' s).proj ⁻¹' {v}) ((family hτ h0 s).proj ⁻¹' {f v}) := by
  obtain ⟨c, hc⟩ := exists_translate_apply (h0 := h0) (h0' := h0') hf ha
  refine ⟨fun (y : Points V') hy => ?_, fun (y : Points V') hy y' hy' h => ?_,
    fun (y : Points V) hy => ?_⟩
  · refine (proj_apply hτ h0 s _).trans ((congrArg Prod.fst (hc y)).trans (congrArg f ?_))
    exact (proj_apply hτ' h0' s y).symm.trans hy
  · have e := (hc y).symm.trans (h.trans (hc y'))
    have e₁ : y.1 = y'.1 := (proj_apply hτ' h0' s y).symm.trans
      (hy.trans (hy'.symm.trans (proj_apply hτ' h0' s y')))
    rw [e₁] at e
    have e₂ := congrArg Prod.snd e
    exact Prod.ext e₁ (Prod.ext (add_left_cancel (congrArg Prod.fst e₂))
      (add_left_cancel (congrArg Prod.snd e₂)))
  · have e : y.1 = f v := (proj_apply hτ h0 s y).symm.trans hy
    refine ⟨(v, (-(c v).1 + y.2.1, -(c v).2 + y.2.2)), proj_apply hτ' h0' s _, (hc _).trans ?_⟩
    exact Prod.ext e.symm (Prod.ext (add_neg_cancel_left _ _) (add_neg_cancel_left _ _))

variable (hτ h0 s) in
/-- The family of tori as a bordism from the empty collar to itself. -/
def torus : Bordism (emptyCollar (superDomain p q V)) (emptyCollar (superDomain p q V)) :=
  closedBordism (family hτ h0 s) (isProperMap_proj hτ h0 s)

/-- Constant lattices are preserved by all morphisms of the parameters. -/
theorem latticePoint_const_comp (w : ℂ) (f : Hom (superDomain p' q' V') (superDomain p q V))
    (k : ℤ × ℤ) : (latticePoint (τ := fun _ => w) contDiffOn_const k).comp f =
      latticePoint (τ := fun _ => w) contDiffOn_const k :=
  PlanePoint.ext (AlgHom.commutes f.onGlobal.toAlgHom _) (AlgHom.commutes f.onGlobal.toAlgHom _)
    (map_zero f.onGlobal.toAlgHom)

section Theta

theorem sign_one (k : ℤ × ℤ) : sign 1 k = 1 := by simp [sign]

variable (hτ h0) in
/-- The odd coordinate of the tori with periodic spin structure. -/
def theta : (family (q := q) hτ h0 1).total.functions ⊤ :=
  (covering hτ h0 1).descFunction (standardPoint q _).θ fun k => by
    have h := congrArg PlanePoint.θ
      (standardPoint_comp_planeMap (.id _) (latticePoint (q := q) hτ k.toAdd) (sign 1 k.toAdd))
    refine h.trans ((congrArg₂ (· + ·) (map_zero (wholeProj q V).onGlobal.toAlgHom) ?_).trans
      (zero_add _))
    exact (congrArg (fun ε : ℤˣ => (ε : ℤ) • _) (sign_one k.toAdd)).trans (one_zsmul _)

theorem toQuotient_theta : (covering hτ h0 1).toQuotient.onGlobal (theta hτ h0) =
    (standardPoint q (wholeOpens V)).θ :=
  (covering hτ h0 1).onGlobal_descFunction _ _

theorem parity_theta : ((family (q := q) hτ h0 1).total.functions ⊤).parity (theta hτ h0) =
    -theta hτ h0 := by
  refine (covering hτ h0 1).injective_onGlobal ?_
  refine ((covering hτ h0 1).toQuotient.onGlobal.map_parity _).trans ?_
  refine Eq.trans ?_ (map_neg _ _).symm
  rw [toQuotient_theta]
  exact (standardPoint q _).parity_θ

/-- The translation adds its odd part to the odd coordinate. -/
theorem onGlobal_theta (h : ∀ k, (sign 1 k : ℤ) • a.θ = a.θ) :
    (translate (h0 := h0) (h0' := h0') hf h).map.onGlobal (theta hτ h0) =
      (family hτ' h0' 1).proj.onGlobal a.θ + theta hτ' h0' := by
  refine (covering hτ' h0' 1).injective_onGlobal ?_
  have h₁ := (Hom.onGlobal_comp (translate (h0 := h0) (h0' := h0') hf h).map
    (covering hτ' h0' 1).toQuotient (theta hτ h0)).symm
  have h₂ := congrArg (fun g : Hom (wholePlane q' V') (family hτ h0 1).total =>
    g.onGlobal (theta hτ h0)) (translate_comp (h0 := h0) (h0' := h0') hf h)
  have h₃ := Hom.onGlobal_comp (covering hτ h0 1).toQuotient (planeMap f a 1) (theta hτ h0)
  have h₄ := congrArg (planeMap f a 1).onGlobal (toQuotient_theta (q := q) (hτ := hτ) (h0 := h0))
  have h₅ := congrArg PlanePoint.θ (standardPoint_comp_planeMap f a 1)
  refine h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans ?_))))
  refine Eq.trans ?_ (map_add _ _ _).symm
  exact congrArg₂ (· + ·) (onGlobal_onGlobal_proj hτ' h0' 1 a.θ).symm ((one_zsmul _).trans
    (toQuotient_theta (q := q') (hτ := hτ') (h0 := h0')).symm)

end Theta

end FurtherTheory.SuperTorus

end
