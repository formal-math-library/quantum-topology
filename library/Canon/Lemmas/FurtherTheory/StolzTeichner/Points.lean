import Canon.Lemmas.FurtherTheory.StolzTeichner.LocalHom
import Canon.Lemmas.FurtherTheory.StolzTeichner.Superdomain

/-!
# Points of supermanifolds with complex functions

A trivialisation evaluates functions at the points of its domain, with values in the exterior
algebra.  These evaluations separate functions, and the augmentation of such a value is the value of
the function at the point.

## Main definitions

* `FurtherTheory.SuperTrivialization.eval`: the evaluations.

## Main results

* `FurtherTheory.CSManifold.ext_eval`: they separate functions.
* `FurtherTheory.CSManifold.hasValue_iff`: the value of a function at a point.
* `FurtherTheory.CSManifold.exists_value`: the values of functions at a point are given by a
  homomorphism.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory

open Supermanifold (chartPreimage chartPreimage_mono)

namespace SuperTrivialization

variable {M : CSManifold.{u}} {p q : ℕ} (t : M.Trivialization p q)

/-- The coordinates of the points of an open set. -/
def coords (U : Opens M.space) : Opens (EuclideanSpace ℝ (Fin p)) :=
  ⟨Subtype.val '' ((fun z => (t.chart.symm z).1) ⁻¹' U),
    t.image.2.isOpenMap_subtype_val _
      (U.2.preimage (continuous_subtype_val.comp t.chart.symm.continuous))⟩

theorem coords_le (U : Opens M.space) : t.coords U ≤ t.image := by
  rintro _ ⟨z, -, rfl⟩
  exact z.2

theorem coords_mono {U U' : Opens M.space} (h : U ≤ U') : t.coords U ≤ t.coords U' :=
  Set.image_mono fun _ hz => h hz

theorem preimage_coords_le (U : Opens M.space) : chartPreimage t.chart (t.coords U) ≤ U := by
  rintro _ ⟨x, ⟨z, hz, hzx⟩, rfl⟩
  obtain rfl : z = t.chart x := Subtype.ext hzx
  simpa using hz

variable {U : Opens M.space} {x : M.space}

/-- The coordinates of a point. -/
def point (hx : x ∈ t.domain) (hxU : x ∈ U) : t.coords U :=
  ⟨(t.chart ⟨x, hx⟩).1, t.chart ⟨x, hx⟩, by simpa using hxU, rfl⟩

theorem mem_preimage_coords (hx : x ∈ t.domain) (hxU : x ∈ U) :
    x ∈ chartPreimage t.chart (t.coords U) :=
  ⟨⟨x, hx⟩, (t.point hx hxU).2, rfl⟩

/-- The functions on an open set in a trivialisation. -/
def onCoords (U : Opens M.space) : M.functions U →ₐ[ℂ] grassmannFunctions p q (t.coords U) :=
  (t.triv _ (t.coords_le U)).toAlgHom.comp (M.restrict (t.preimage_coords_le U)).toAlgHom

/-- The value of a function at a point in a trivialisation, an element of the exterior algebra. -/
def eval (hx : x ∈ t.domain) (hxU : x ∈ U) :
    M.functions U →ₐ[ℂ] ExteriorAlgebra ℂ (Fin q → ℂ) :=
  (Pi.evalAlgHom ℂ (fun _ : t.coords U => ExteriorAlgebra ℂ (Fin q → ℂ)) (t.point hx hxU)).comp
    ((Subalgebra.val _).comp (t.onCoords U))

theorem exists_eval (y : t.coords U) : ∃ (x : M.space) (hx : x ∈ t.domain) (hxU : x ∈ U),
    ∀ a, (t.onCoords U a).1 y = t.eval hx hxU a := by
  obtain ⟨_, z, hz, rfl⟩ := y
  have e : t.point (t.chart.symm z).2 hz = ⟨z.1, z, hz, rfl⟩ :=
    Subtype.ext (show (t.chart _).1 = z.1 from congrArg Subtype.val (t.chart.apply_symm_apply z))
  exact ⟨_, (t.chart.symm z).2, hz, fun a => congrArg (t.onCoords U a).1 e.symm⟩

theorem eval_restrict {U' : Opens M.space} (h : U ≤ U') (hx : x ∈ t.domain) (hxU : x ∈ U)
    (a : M.functions U') : t.eval hx hxU (M.restrict h a) = t.eval hx (h hxU) a := by
  have e : M.restrict (t.preimage_coords_le U) (M.restrict h a) =
      M.restrict (chartPreimage_mono t.chart (t.coords_mono h))
        (M.restrict (t.preimage_coords_le U') a) := by
    rw [M.restrict_restrict, M.restrict_restrict]
  change (t.triv _ (t.coords_le U) (M.restrict (t.preimage_coords_le U) (M.restrict h a))).1 _ = _
  rw [e]
  exact t.triv_restrict _ _ (t.coords_mono h) (t.coords_le U') _ _

theorem eval_parity (hx : x ∈ t.domain) (hxU : x ∈ U) (a : M.functions U) :
    t.eval hx hxU ((M.functions U).parity a) = CliffordAlgebra.involute (t.eval hx hxU a) := by
  change (t.triv _ (t.coords_le U) (M.restrict (t.preimage_coords_le U)
    ((M.functions U).parity a))).1 _ = _
  rw [(M.restrict _).map_parity]
  exact t.triv_parity _ _ _ _

end SuperTrivialization

theorem ComplexSuperalgebra.mul_self_of_odd (A : ComplexSuperalgebra.{u}) {a : A}
    (h : A.parity a = -a) : a * a = 0 := by
  have := IsAddTorsionFree.of_isTorsionFree ℂ A
  have h' := A.odd_comm a a h
  rwa [h, neg_mul, self_eq_neg] at h'

namespace CSManifold

variable (M : CSManifold.{u}) {U : Opens M.space}

theorem ext_eval {a b : M.functions U} (h : ∀ (t : M.Trivialization M.evenDim M.oddDim) x
    (hx : x ∈ t.domain) (hxU : x ∈ U), t.eval hx hxU a = t.eval hx hxU b) : a = b := by
  choose t ht using M.locallyTrivial
  let U' : U → Opens M.space := fun x => chartPreimage (t x).chart ((t x).coords U)
  have hU' : ∀ x, U' x ≤ U := fun x => (t x).preimage_coords_le U
  have hU : U = iSup U' := le_antisymm (fun x hx => Opens.mem_iSup.2
    ⟨⟨x, hx⟩, (t x).mem_preimage_coords (ht x) hx⟩) (iSup_le hU')
  have heq : ∀ x, M.restrict (hU' x) a = M.restrict (hU' x) b := fun x => by
    refine ((t x).triv _ ((t x).coords_le U)).injective (Subtype.ext (funext ?_))
    intro y
    obtain ⟨z, hz, hzU, hy⟩ := (t x).exists_eval y
    exact (hy a).trans ((h (t x) z hz hzU).trans (hy b).symm)
  obtain ⟨c, -, hc⟩ := M.glue U' (fun x => M.restrict (hU' x) a) fun i j => by
    rw [M.restrict_restrict, M.restrict_restrict]
  have ha := hc (M.restrict hU.ge a) fun x => by rw [M.restrict_restrict]
  have hb := hc (M.restrict hU.ge b) fun x => by rw [M.restrict_restrict, heq]
  have := congrArg (M.restrict hU.le) (ha.trans hb.symm)
  rwa [M.restrict_restrict, M.restrict_restrict, M.restrict_refl, M.restrict_refl] at this

variable {M} in
/-- The value of a function at a point is the augmentation of its value in any trivialisation. -/
theorem hasValue_iff (t : M.Trivialization M.evenDim M.oddDim) {x : M.space} (hx : x ∈ t.domain)
    (hxU : x ∈ U) {a : M.functions U} {c : ℂ} :
    M.HasValue a x c ↔ ExteriorAlgebra.algebraMapInv (t.eval hx hxU a) = c := by
  refine ⟨fun h => by_contra fun hc => ?_, fun h d hd => ?_⟩
  · obtain ⟨V, hV, hxV, hu⟩ := h _ hc
    have := (hu.map (t.eval hx hxV)).map ExteriorAlgebra.algebraMapInv
    rw [map_sub, t.eval_restrict, AlgHom.commutes, map_sub, AlgHom.commutes] at this
    exact this.ne_zero (sub_self _)
  · let f := t.onCoords U (a - algebraMap ℂ _ d)
    have hf : Continuous fun y => ExteriorAlgebra.algebraMapInv (f.1 y) :=
      (applyForm ExteriorAlgebra.algebraMapInv.toLinearMap f).2.continuous
    let V := Supermanifold.openImage ⟨{y | ExteriorAlgebra.algebraMapInv (f.1 y) ≠ 0},
      isOpen_ne.preimage hf⟩
    have hV : V ≤ t.coords U := by
      rintro _ ⟨y, -, rfl⟩
      exact y.2
    refine ⟨chartPreimage t.chart V, (chartPreimage_mono t.chart hV).trans (t.preimage_coords_le U),
      ⟨⟨x, hx⟩, ⟨t.point hx hxU, ?_, rfl⟩, rfl⟩, ?_⟩
    · change ExteriorAlgebra.algebraMapInv (t.eval hx hxU (a - algebraMap ℂ _ d)) ≠ 0
      rw [map_sub, AlgHom.commutes, map_sub, AlgHom.commutes, h]
      exact sub_ne_zero.2 hd.symm
    · rw [← isUnit_map_iff (t.triv V (hV.trans (t.coords_le U)))]
      refine isUnit_of_forall_ne _ ?_
      have e : M.restrict ((chartPreimage_mono t.chart hV).trans (t.preimage_coords_le U)) a -
          algebraMap ℂ _ d = M.restrict (chartPreimage_mono t.chart hV)
            (M.restrict (t.preimage_coords_le U) (a - algebraMap ℂ _ d)) := by
        rw [M.restrict_restrict, map_sub, AlgHom.commutes]
      rintro ⟨_, y, hy, rfl⟩
      rw [e, t.triv_restrict V _ hV (t.coords_le U)]
      exact hy

variable {M} in
theorem hasValue_restrict_iff {U' : Opens M.space} (h : U' ≤ U) {x : M.space} (hx : x ∈ U')
    {a : M.functions U} {c : ℂ} : M.HasValue (M.restrict h a) x c ↔ M.HasValue a x c := by
  obtain ⟨t, ht⟩ := M.locallyTrivial x
  rw [hasValue_iff t ht hx, hasValue_iff t ht (h hx), t.eval_restrict]

variable {M} in
/-- The value of a function at a point is unique. -/
theorem HasValue.unique {x : M.space} (hx : x ∈ U) {a : M.functions U} {c c' : ℂ}
    (h : M.HasValue a x c) (h' : M.HasValue a x c') : c = c' := by
  obtain ⟨t, ht⟩ := M.locallyTrivial x
  exact ((hasValue_iff t ht hx).1 h).symm.trans ((hasValue_iff t ht hx).1 h')

variable {M} in
theorem exists_hasValue {x : M.space} (hx : x ∈ U) (a : M.functions U) : ∃ c, M.HasValue a x c := by
  obtain ⟨t, ht⟩ := M.locallyTrivial x
  exact ⟨_, (hasValue_iff t ht hx).2 rfl⟩

/-- The values of functions at a point are given by a homomorphism. -/
theorem exists_value {x : M.space} (hx : x ∈ U) :
    ∃ φ : M.functions U →ₐ[ℂ] ℂ, ∀ a c, M.HasValue a x c ↔ φ a = c := by
  obtain ⟨t, ht⟩ := M.locallyTrivial x
  exact ⟨ExteriorAlgebra.algebraMapInv.comp (t.eval ht hx), fun a c => hasValue_iff t ht hx⟩

variable {M} in
theorem hasValue_mul_of_odd {x : M.space} (hx : x ∈ U) {a : M.functions U}
    (h : (M.functions U).parity a = -a) (b : M.functions U) : M.HasValue (a * b) x 0 := by
  obtain ⟨φ, hφ⟩ := M.exists_value hx
  have h' := congrArg φ (ComplexSuperalgebra.mul_self_of_odd _ h)
  rw [map_mul, map_zero, mul_self_eq_zero] at h'
  rw [hφ, map_mul, h', zero_mul]

/-- The value of a function on a superdomain at a point is the augmentation of its value in the
exterior algebra. -/
theorem hasValue_superDomain_iff {p q : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))} {V : Opens W}
    {x : W} (hx : x ∈ V) {a : grassmannFunctions p q (Supermanifold.openImage V)} {c : ℂ} :
    (superDomain p q W).HasValue (U := V) a x c ↔
      ExteriorAlgebra.algebraMapInv (a.1 ⟨x.1, x, hx, rfl⟩) = c :=
  hasValue_iff (M := superDomain p q W) (domainTrivialization p q W) trivial hx

end CSManifold

end FurtherTheory
