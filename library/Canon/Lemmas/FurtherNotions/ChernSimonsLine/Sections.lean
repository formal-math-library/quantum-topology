/-
The functor from the sections of a bundle over a closed surface to the hermitian lines.
-/
import Canon.FiniteGauge.InvariantSection
import Canon.Lemmas.ChernSimons.SurfaceGauge
import Canon.Lemmas.FurtherTheory.ChernSimons.GeneratorRatios
import Canon.Lemmas.FurtherTheory.ChernSimons.InvariantIsometry
import Canon.Lemmas.Gauge.SimplyConnectedSection
import Canon.Lemmas.FurtherNotions.ChernSimonsLine.Cocycle

/-!
# The line of invariant sections of a connection on a surface

The smooth sections `q : Y → Q` of a principal bundle over a closed oriented surface are the objects
of a category, with exactly one morphism between two sections: the gauge transformation that takes
one to the other. A connection `η` on `Q` gives a functor to the hermitian lines. It has the value
`ℂ` at every section, and the gauge transformation `ψ` from `q` to `ψ q` is sent to the product with
the number `c_Y(q^*η, g_ψ q)` of the cocycle of the surface. Its invariant sections form a hermitian
line, on which every section of the bundle gives a coordinate.

## Main definitions

* `FurtherNotions.ChernSimonsLine.SmoothSection`: the smooth sections of a bundle and their category.
* `FurtherNotions.ChernSimonsLine.sectionFunctor`: the functor of a connection.
* `FurtherNotions.ChernSimonsLine.sectionLine`: the line of its invariant sections.
* `FurtherNotions.ChernSimonsLine.sectionLine.trivialization`: the isometry to `ℂ` of a section.

## Main results

* `FurtherNotions.ChernSimonsLine.sectionLine.trivialization_eq`: the isometries of two sections differ
  by the cocycle.
-/

open CategoryTheory Bundle MulOpposite Manifold LieGroup ChernSimons FurtherTheory.WessZuminoWitten
open FiniteGauge
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.ChernSimonsLine

section Category

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {Q : SurfaceBundle I G}

variable (Q) in
/-- The smooth sections `q : Y → Q` of a bundle over a surface. -/
structure SmoothSection where
  /-- The section. -/
  toFun : Q.surface.carrier → Q.bundle.E
  /-- It is smooth. -/
  contMDiff_toFun : ContMDiff (𝓡 2) Q.IQ ∞ toFun
  /-- It is a section. -/
  proj_toFun : ∀ y, Q.bundle.proj (toFun y) = y

instance : CoeFun (SmoothSection Q) fun _ => Q.surface.carrier → Q.bundle.E :=
  ⟨SmoothSection.toFun⟩

/-- The category of the sections of a bundle: a morphism from `q` to `q'` is a gauge transformation
`ψ` with `q' = ψ q`. -/
instance : Category (SmoothSection Q) where
  Hom q q' := {ψ : Q.Gauge // ∀ y, ψ.toDiffeomorph (q y) = q' y}
  id q := ⟨SurfaceBundle.gaugeRefl Q, fun _ => rfl⟩
  comp ψ φ := ⟨SurfaceBundle.gaugeTrans ψ.1 φ.1, fun y =>
    (congrArg φ.1.toDiffeomorph (ψ.2 y)).trans (φ.2 y)⟩

/-- Two sections are related by exactly one gauge transformation. -/
theorem nonempty_unique_hom (q q' : SmoothSection Q) : Nonempty (Unique (q ⟶ q')) := by
  choose h hh using fun (q : SmoothSection Q) (p : Q.bundle.E) =>
    Q.bundle.exists_smul_eq (q.proj_toFun (Q.bundle.proj p))
  let ψ (q q' : SmoothSection Q) (p : Q.bundle.E) : Q.bundle.E :=
    op (h q p) • q' (Q.bundle.proj p)
  have hπ : ∀ q : SmoothSection Q, ContMDiff Q.IQ Q.IQ ∞ fun p => q (Q.bundle.proj p) := fun q =>
    q.contMDiff_toFun.comp Q.isSmooth.contMDiff_proj
  have hψ : ∀ q q', ContMDiff Q.IQ Q.IQ ∞ (ψ q q') := fun q q' =>
    Q.isSmooth.contMDiff_smul.comp ((hπ q').prodMk
      (Q.isSmooth.contMDiff_of_smul_eq (hπ q) contMDiff_id (hh q)))
  have hp : ∀ q q' p, Q.bundle.proj (ψ q q' p) = Q.bundle.proj p := fun q q' p =>
    (Q.bundle.proj_smul _ _).trans (q'.proj_toFun _)
  have hinv : ∀ q q' p, ψ q' q (ψ q q' p) = p := fun q q' p => by
    have h1 : h q' (ψ q q' p) = h q p :=
      Q.bundle.eq_of_smul_eq_smul (p := q' (Q.bundle.proj p)) (by rw [← hp q q' p, hh, hp])
    show op (h q' (ψ q q' p)) • q (Q.bundle.proj (ψ q q' p)) = p
    rw [h1, hp, hh]
  have hsmul : ∀ (g : G) p, ψ q q' (op g • p) = op g • ψ q q' p := fun g p => by
    have h1 : h q (op g • p) = h q p * g :=
      Q.bundle.eq_of_smul_eq_smul (p := q (Q.bundle.proj p)) (by
        rw [op_mul, mul_smul, hh, ← Q.bundle.proj_smul (op g) p, hh])
    show op (h q (op g • p)) • q' (Q.bundle.proj (op g • p)) =
      op g • op (h q p) • q' (Q.bundle.proj p)
    rw [h1, Q.bundle.proj_smul, op_mul, mul_smul]
  have hq : ∀ y, ψ q q' (q y) = q' y := fun y => by
    have h1 : h q (q y) = 1 := Q.bundle.eq_one_of_smul_eq (p := q y) (by
      conv_rhs => rw [← hh q (q y), q.proj_toFun])
    show op (h q (q y)) • q' (Q.bundle.proj (q y)) = q' y
    rw [h1, q.proj_toFun, op_one, one_smul]
  let Ψ : Q.Gauge := ⟨⟨⟨ψ q q', ψ q' q, hinv q q', hinv q' q⟩, hψ q q', hψ q' q⟩, hp q q', hsmul⟩
  refine ⟨⟨⟨⟨Ψ, hq⟩⟩, ?_⟩⟩
  rintro ⟨⟨φ, hφ, hφs⟩, hφq⟩
  obtain rfl : φ = Ψ.toDiffeomorph := Diffeomorph.ext fun p => by
    show φ p = op (h q p) • q' (Q.bundle.proj p)
    rw [← hφq, ← hφs, hh]
  rfl

instance (q q' : SmoothSection Q) : Unique (q ⟶ q') :=
  (nonempty_unique_hom q q').some

instance : IsGroupoid (SmoothSection Q) where
  all_isIso _ := ⟨default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- The map `g_ψ : Q → G` of a gauge transformation `ψ`, with `ψ p = p · g_ψ(p)`. -/
def gaugeMap (ψ : Q.Gauge) : C^∞⟮Q.IQ, Q.bundle.E; I, G⟯ :=
  ⟨fun p => (Q.bundle.exists_smul_eq (ψ.proj_apply p).symm).choose,
    Q.isSmooth.contMDiff_of_smul_eq contMDiff_id ψ.toDiffeomorph.contMDiff fun p =>
      (Q.bundle.exists_smul_eq (ψ.proj_apply p).symm).choose_spec⟩

/-- The equation `ψ p = p · g_ψ(p)`. -/
theorem gaugeMap_smul (ψ : Q.Gauge) (p : Q.bundle.E) :
    op (gaugeMap ψ p) • p = ψ.toDiffeomorph p :=
  (Q.bundle.exists_smul_eq (ψ.proj_apply p).symm).choose_spec

/-- The one-form `q^*η` of a section `q` and a connection `η`. -/
def SmoothSection.form (q : SmoothSection Q) (η : Q.Connection) (y : Q.surface.carrier) :
    TangentSpace (𝓡 2) y →L[ℝ] GroupLieAlgebra I G :=
  η.1 (q y) ∘L mfderiv (𝓡 2) Q.IQ q y

/-- The map `g_ψ q : Y → G` of a morphism `ψ : q → q'` of sections. -/
def quotientMap {q q' : SmoothSection Q} (ψ : q ⟶ q') : C^∞⟮𝓡 2, Q.surface.carrier; I, G⟯ :=
  (gaugeMap ψ.1).comp ⟨q, q.contMDiff_toFun⟩

/-- The equation `q' = q · g_ψ q`. -/
theorem quotientMap_smul {q q' : SmoothSection Q} (ψ : q ⟶ q') (y : Q.surface.carrier) :
    op (quotientMap ψ y) • q y = q' y :=
  (gaugeMap_smul ψ.1 (q y)).trans (ψ.2 y)

/-- The form `q'^*η` is the gauge transform of `q^*η` by `g_ψ q`. -/
theorem gaugeTransform_form {q q' : SmoothSection Q} (ψ : q ⟶ q') (η : Q.Connection) :
    gaugeTransform I (𝓡 2) (q.form η) (quotientMap ψ) = q'.form η := by
  funext y
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := η.2.apply_mfderiv_smul (q.contMDiff_toFun.mdifferentiable (by simp) y)
    ((quotientMap ψ).contMDiff.mdifferentiable (by simp) y) v
  have h2 : ∀ f : Q.surface.carrier → Q.bundle.E, f = q' →
      η.1 (f y) (mfderiv (𝓡 2) Q.IQ f y v) = q'.form η y v := by
    rintro _ rfl
    rfl
  refine Eq.trans ?_ (h1.symm.trans (h2 _ (funext (quotientMap_smul ψ))))
  exact congrArg (fun x : G => mulMulDeriv I (quotientMap ψ y)⁻¹ x 1 (@id E (q.form η y v)) +
    @id E (mfderiv I I (fun z : G => (quotientMap ψ y)⁻¹ * z) (quotientMap ψ y)
      (mfderiv (𝓡 2) I (quotientMap ψ) y v))) (inv_inv (quotientMap ψ y)).symm

/-- The one-form `q^*η` is smooth. -/
theorem SmoothSection.isSmoothForm_form (q : SmoothSection Q) (η : Q.Connection) :
    IsSmoothForm (𝓡 2) (oneForm (q.form η)) :=
  PrincipalBundle.IsConnection.isSmoothForm_comp_mfderiv η.2 q.contMDiff_toFun

/-- The map of the identity is one. -/
theorem quotientMap_id (q : SmoothSection Q) : quotientMap (𝟙 q) = 1 :=
  ContMDiffMap.ext fun y => Q.bundle.eq_one_of_smul_eq (quotientMap_smul (𝟙 q) y)

/-- The map of a composite is the product of the maps. -/
theorem quotientMap_comp {q q' q'' : SmoothSection Q} (ψ : q ⟶ q') (φ : q' ⟶ q'') :
    quotientMap (ψ ≫ φ) = quotientMap ψ * quotientMap φ :=
  ContMDiffMap.ext fun y => Q.bundle.eq_of_smul_eq_smul (p := q y) (by
    show _ = op (quotientMap ψ y * quotientMap φ y) • q y
    rw [quotientMap_smul, op_mul, mul_smul, quotientMap_smul, quotientMap_smul])

end Category

section Functor

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {Q : SurfaceBundle I G}

variable [T2Space G] [CompactSpace G] [SimplyConnectedSpace G] (P : InvariantQuadraticForm I G)
  [hP : Fact (HasIntegralPeriods I (form P))]

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- A bundle with simply connected structure group over a surface has a section. -/
instance : Nonempty (SmoothSection Q) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨q, hq, hp⟩ := Q.isSmooth.exists_smooth_section
  exact ⟨⟨q, hq, hp⟩⟩

variable {P} in
/-- The cocycle of a composite. -/
theorem cocycle_quotientMap_comp (η : Q.Connection) {q q' q'' : SmoothSection Q} (ψ : q ⟶ q')
    (φ : q' ⟶ q'') : cocycle P (q.form η) (quotientMap (ψ ≫ φ)) =
      cocycle P (q'.form η) (quotientMap φ) * cocycle P (q.form η) (quotientMap ψ) := by
  rw [quotientMap_comp, cocycle_mul (q.isSmoothForm_form η), gaugeTransform_form, mul_comm]

/-- The functor `F_η` from the sections of a bundle to the hermitian lines: every section has the
line `ℂ`, and a morphism `ψ` from `q` multiplies by the cocycle `c_Y(q^*η, g_ψ q)`. -/
def sectionFunctor (η : Q.Connection) : SmoothSection Q ⥤ HermitianSpace.{0} where
  obj _ := ⟨ℂ⟩
  map {q _} ψ := (cocycle P (q.form η) (quotientMap ψ)).scalarIsometry
  map_id q := by
    rw [quotientMap_id, cocycle_one]
    exact LinearIsometryEquiv.ext fun x : ℂ => one_mul x
  map_comp {q q' q''} ψ φ := by
    rw [cocycle_quotientMap_comp]
    exact LinearIsometryEquiv.ext fun x : ℂ => mul_assoc _ _ x

instance (η : Q.Connection) (q : SmoothSection Q) :
    Fact (Module.finrank ℂ ((sectionFunctor P η).obj q) = 1) :=
  ⟨Module.finrank_self ℂ⟩

variable {P} {η : Q.Connection}

/-- The invariant sections of the functor are the functions that change by the cocycle. -/
theorem isInvariantSection_iff {v : SmoothSection Q → ℂ} :
    IsInvariantSection (sectionFunctor P η) v ↔ ∀ (q q' : SmoothSection Q) (ψ : q ⟶ q'),
      cocycle P (q.form η) (quotientMap ψ) * v q = v q' :=
  ⟨fun h _ _ ψ => h ψ, fun h _ _ ψ => h _ _ ψ⟩

/-- An invariant section is determined by its value at a section of the bundle. -/
theorem eq_of_isInvariantSection {v w : SmoothSection Q → ℂ}
    (hv : IsInvariantSection (sectionFunctor P η) v)
    (hw : IsInvariantSection (sectionFunctor P η) w) {q : SmoothSection Q} (h : v q = w q) :
    v = w := by
  rw [isInvariantSection_iff] at hv hw
  funext q'
  rw [← hv q q' default, ← hw q q' default, h]

variable (P η) in
/-- The inner product of invariant sections is that of their values at a section of the bundle. -/
@[instance_reducible]
def sectionCore : InnerProductSpace.Core ℂ
    (ModuleCat.sectionsSubmodule (sectionFunctor P η ⋙ forget₂ HermitianSpace (ModuleCat ℂ))) where
  inner v w := @inner ℂ ℂ _ (v.1 (Classical.arbitrary _)) (w.1 (Classical.arbitrary _))
  conj_inner_symm _ _ := inner_conj_symm (𝕜 := ℂ) (E := ℂ) _ _
  re_inner_nonneg _ := inner_self_nonneg (𝕜 := ℂ) (E := ℂ)
  add_left _ _ _ := inner_add_left (𝕜 := ℂ) (E := ℂ) _ _ _
  smul_left _ _ _ := inner_smul_left (𝕜 := ℂ) (E := ℂ) _ _ _
  definite v hv := Subtype.ext (eq_of_isInvariantSection v.2 (0 : ModuleCat.sectionsSubmodule
    (sectionFunctor P η ⋙ forget₂ HermitianSpace (ModuleCat ℂ))).2
      (inner_self_eq_zero (𝕜 := ℂ) (E := ℂ).1 hv))

variable (P η) in
/-- The Chern–Simons line `L_η` of a connection on a bundle over a closed oriented surface: the
hermitian space of the invariant sections of the functor `F_η`. -/
def sectionLine : HermitianSpace.{0} :=
  @HermitianSpace.mk
    (ModuleCat.sectionsSubmodule (sectionFunctor P η ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    (sectionCore P η).toNormedAddCommGroup (InnerProductSpace.ofCore (sectionCore P η).toCore)

namespace sectionLine

/-- An element of the line is a function of the sections. -/
instance : CoeFun (sectionLine P η) fun _ => SmoothSection Q → ℂ :=
  ⟨fun v => Subtype.val (p := fun t => t ∈ ModuleCat.sectionsSubmodule
    (sectionFunctor P η ⋙ forget₂ HermitianSpace (ModuleCat ℂ))) v⟩

/-- The elements of the line are the invariant sections. -/
theorem isInvariantSection (v : sectionLine P η) : IsInvariantSection (sectionFunctor P η) v :=
  Subtype.property (p := fun t => t ∈ ModuleCat.sectionsSubmodule
    (sectionFunctor P η ⋙ forget₂ HermitianSpace (ModuleCat ℂ))) v

/-- The element of the line of an invariant section. -/
def mk (v : SmoothSection Q → ℂ) (hv : IsInvariantSection (sectionFunctor P η) v) :
    sectionLine P η :=
  Subtype.mk (p := fun t => t ∈ ModuleCat.sectionsSubmodule
    (sectionFunctor P η ⋙ forget₂ HermitianSpace (ModuleCat ℂ))) v hv

/-- The inner product is that of the values at any section. -/
theorem inner_eq (v w : sectionLine P η) (q : SmoothSection Q) :
    inner ℂ v w = inner ℂ (v q) (w q) := by
  have hv := isInvariantSection_iff.1 (isInvariantSection v) (Classical.arbitrary _) q default
  have hw := isInvariantSection_iff.1 (isInvariantSection w) (Classical.arbitrary _) q default
  rw [← hv, ← hw]
  exact ((cocycle P _ (quotientMap default)).scalarIsometry.inner_map_map _ _).symm

/-- **The trivialization of the line by a section of the bundle**: the isometry `L_η ≅ ℂ` that
takes an invariant section to its value at `q`. -/
def trivialization (q : SmoothSection Q) : sectionLine P η ≃ₗᵢ[ℂ] ℂ :=
  LinearIsometryEquiv.ofSurjective
    { toFun v := v q
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      norm_map' v := by
        rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ _ _ _ _ v, inner_eq v v q]
        rfl }
    fun x => by
      have hv : IsInvariantSection (sectionFunctor P η)
          fun q' => (cocycle P (q.form η) (quotientMap (default : q ⟶ q')) * x : ℂ) := by
        rw [isInvariantSection_iff]
        intro q' q'' φ
        rw [← mul_assoc, ← Circle.coe_mul, ← cocycle_quotientMap_comp, Unique.eq_default (_ ≫ φ)]
      refine ⟨mk _ hv, ?_⟩
      show ((cocycle P (q.form η) (quotientMap default) : Circle) : ℂ) * x = x
      rw [← Unique.eq_default (𝟙 q), quotientMap_id, cocycle_one, Circle.coe_one, one_mul]

/-- The trivialization takes an invariant section to its value. -/
theorem trivialization_apply (q : SmoothSection Q) (v : sectionLine P η) :
    trivialization q v = v q :=
  rfl

/-- The change of the trivializations of two sections is the cocycle. -/
theorem trivialization_eq {q q' : SmoothSection Q} (ψ : q ⟶ q') (v : sectionLine P η) :
    trivialization q' v = cocycle P (q.form η) (quotientMap ψ) * trivialization q v :=
  (isInvariantSection_iff.1 (isInvariantSection v) q q' ψ).symm

end sectionLine

end Functor

end FurtherNotions.ChernSimonsLine
