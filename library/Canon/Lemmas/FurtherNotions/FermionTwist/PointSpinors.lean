import Canon.Lemmas.FurtherNotions.FermionTwist.Boundary
import Canon.Lemmas.FurtherNotions.FermionTwist.GermCoefficients
import Canon.Lemmas.Supergeometry.Line.CoreBoundary
import Canon.Supergeometry.EuclideanLine.Twist.FockModule

/-!
# Spinors over a point

## Main definitions

* `FurtherNotions.objectSpinors hS s`: the spinors on the core of an object over a point as functions on
  the points of the core.
* `FurtherNotions.closedCoefficients hS s`: the harmonic spinors on the closed components of a bordism
  as functions on the core.

## Main results

* `FurtherNotions.isGreenForm_iff`, `FurtherNotions.isBoundaryValue_iff`: the boundary term of Green's
  formula and the boundary values of harmonic spinors.
-/

open TopologicalSpace Set Filter Topology Supermanifold

noncomputable section

namespace FurtherNotions

variable {S S' : Supermanifold.{0}} (hS : S.IsPoint) (s : S.space) {Y Y₀ Y₁ : LineObject S}

include hS in
theorem subsingleton_of_isPoint : Subsingleton S.space :=
  hS.2.2.elim fun _ => inferInstance

theorem coreCoefficients_eq_iff {a : Y.Spinor} {h : ObjectSpinors Y s} :
    coreCoefficients hS s a = h ↔ ∀ (y : Y.core.space) (hy : Y.proj (Y.incl y) = s),
      HasCoreCoefficient Y a.1 y (h.1 ⟨⟨Y.incl y, y, rfl⟩, hy⟩) := by
  have key {y} (h : Y.incl y ∈ range Y.incl) : h.choose = y :=
    Y.isEmbedding_incl.1.injective h.choose_spec
  constructor
  · rintro rfl y hy
    refine (hasCoreCoefficient_iff hS).2 ?_
    exact congrArg (coreCoefficient hS · a) (key _).symm
  · refine fun h' => Subtype.ext (funext fun ⟨⟨_, y, rfl⟩, hy⟩ => ?_)
    exact (congrArg (coreCoefficient hS · a) (key _)).trans
      ((hasCoreCoefficient_iff hS).1 (h' y hy))

theorem bijective_coreCoefficients :
    Function.Bijective (coreCoefficients hS s : Y.Spinor →ₗ[ℝ] ObjectSpinors Y s) := by
  have := subsingleton_of_isPoint hS
  refine ⟨fun a b h => Subtype.ext (eq_of_hasCoreCoefficient
    (fun y => (coreCoefficients_eq_iff hS s).1 h y (Subsingleton.elim _ _))
    fun y => (coreCoefficients_eq_iff hS s).1 rfl y (Subsingleton.elim _ _)), fun h => ?_⟩
  obtain ⟨U, hU, b, rfl⟩ := exists_coefficients_eq hS.2.1 h
  have hU' : ⊤ ≤ Opens.comap Y.incl.toContinuousMap U := fun y _ => hU ⟨y, rfl⟩
  have hb : Y.incl.pullTo hU' b.1 ∈ Y.core.oddFunctions ⊤ :=
    ((Y.incl.pullTo hU').map_parity _).symm.trans ((congrArg _ b.2.1).trans (map_neg _ _))
  exact ⟨⟨_, hb⟩, (coreCoefficients_eq_iff hS s).2 fun y hy => .of_isMultipleAt hU'
    (isMultipleAt_coefficients hS.2.1 hU b ⟨⟨Y.incl y, y, rfl⟩, hy⟩)⟩

/-- The spinors on the core of an object over a point, as functions on the points of the core. -/
def objectSpinors (Y : LineObject S) : Y.Spinor ≃ₗ[ℝ] ObjectSpinors Y s :=
  .ofBijective (coreCoefficients hS s) (bijective_coreCoefficients hS s)

theorem objectSpinors_eq_iff {a : Y.Spinor} {h : ObjectSpinors Y s} :
    objectSpinors hS s Y a = h ↔ ∀ (y : Y.core.space) (hy : Y.proj (Y.incl y) = s),
      HasCoreCoefficient Y a.1 y (h.1 ⟨⟨Y.incl y, y, rfl⟩, hy⟩) :=
  coreCoefficients_eq_iff hS s

/-- The coefficients of a harmonic spinor near the core are those of its restriction. -/
theorem coefficients_eq_objectSpinors {U : Opens Y.total.space} (hU : range Y.incl ⊆ U)
    (b : harmonicSpinors Y.toLineFamily U) {a : Y.Spinor} (h : Y.inclGerm.IsPullback b.1 a.1) :
    have := subsingleton_of_isPoint hS
    coefficients hS.2.1 hU s b = objectSpinors hS s Y a := by
  have := subsingleton_of_isPoint hS
  have hU' : ⊤ ≤ Opens.comap Y.incl.toContinuousMap U := fun y _ => hU ⟨y, rfl⟩
  refine ((objectSpinors_eq_iff hS s).2 fun y hy => ?_).symm
  rw [h.unique (Y.isPullback_inclGerm hU' b.1)]
  exact .of_isMultipleAt hU' (isMultipleAt_coefficients hS.2.1 hU b ⟨⟨Y.incl y, y, rfl⟩, hy⟩)

variable {f : Supermanifold.Hom S' S} {Y' : LineObject S'} (φ : LineObject.Map f Y' Y)

/-- A map of objects restricts to a morphism of the cores. -/
theorem exists_comp_inclGerm : ∃ (g : Supermanifold.Hom Y'.core Y.core) (h : _),
    φ.germ.comp Y'.inclGerm = Y.inclGerm.comp (Quot.mk _ ⟨.ofHom g, h⟩ : Germ univ univ) := by
  obtain ⟨⟨κ, h₁, h₂⟩, e, -, ⟨h, g, hg⟩, -⟩ := φ.exists_isMap
  refine ⟨g, ⟨fun _ _ => trivial, fun _ _ => trivial⟩, ?_⟩
  rw [e]
  refine Germ.mk_eq_mk_iff.2 ⟨⊤, fun y _ => LocalHom.mem_domain_comp.2 ⟨trivial, h y⟩,
    fun y _ => LocalHom.mem_domain_comp.2 ⟨trivial, trivial⟩, subset_rfl, ?_⟩
  refine (LocalHom.comp_map_comp_inclusion κ (.ofHom Y'.incl) _ (le_refl ⊤) fun y => h y.1).trans ?_
  refine Eq.trans ?_ (LocalHom.comp_map_comp_inclusion (.ofHom Y.incl) (.ofHom g) _ (le_refl ⊤)
    fun _ => trivial).symm
  have k {N : Supermanifold.{0}} (l : Hom Y'.core N) : (LocalHom.ofHom l).map.comp
      (Y'.core.inclusion (le_refl ⊤)) = l.comp (Y'.core.incl ⊤) :=
    congrArg l.comp (incl_comp_inclusion (le_refl ⊤))
  refine (congrArg κ.map.comp ((Hom.lift_congr (k _) _ fun y => h y.1).trans
    (Hom.lift_comp Y'.incl h (Y'.core.incl ⊤)).symm)).trans ?_
  refine (congrArg (fun k => Hom.comp k (Y'.core.incl ⊤)) hg).trans ?_
  exact (congrArg Y.incl.comp ((incl_comp_lift _ _).trans (k g))).symm

/-- The pullback of a function to the core of another object depends only on its restriction. -/
theorem isPullback_of_isPullback {U V : Opens Y.total.space} {b : Y.total.functions U}
    {b' : Y.total.functions V} {a : Y.core.functions ⊤} {a' : Y'.core.functions ⊤}
    (h : Y.inclGerm.IsPullback b a) (h' : (φ.germ.comp Y'.inclGerm).IsPullback b a')
    (hb : Y.inclGerm.IsPullback b' a) : (φ.germ.comp Y'.inclGerm).IsPullback b' a' := by
  obtain ⟨g, hg, e⟩ := exists_comp_inclGerm φ
  rw [e] at h' ⊢
  have ha : Germ.IsPullback (Quot.mk _ ⟨.ofHom g, hg⟩ : Germ univ univ) a _ :=
    Germ.isPullback_ofHom (le_refl ⊤) a
  exact h'.unique (IsPullback.comp h ha) ▸ IsPullback.comp hb ha

/-- Spinors on the cores of two objects that are restrictions of the same function. -/
theorem pullObject_objectSpinors (hS' : S'.IsPoint) (s : S'.space) {U : Opens Y.total.space}
    {b : Y.total.functions U} {a : Y.Spinor} {a' : Y'.Spinor} (h : Y.inclGerm.IsPullback b a.1)
    (h' : (φ.germ.comp Y'.inclGerm).IsPullback b a'.1) :
    pullObject φ s (objectSpinors hS (f s) Y a) = objectSpinors hS' s Y' a' := by
  have := subsingleton_of_isPoint hS
  have := subsingleton_of_isPoint hS'
  obtain ⟨V, hV, b₀, hb₀, h₀⟩ := Y.exists_mem_harmonicSpinors hS a
  rw [← coefficients_eq_objectSpinors hS _ hV ⟨b₀, hb₀⟩ h₀]
  refine ((objectSpinors_eq_iff hS' s).2 fun y hy => ?_).symm
  exact hasCoreCoefficient_of_isPullback hS'.2.1 (φ.exists_isMap.imp fun _ h => ⟨h.1, h.2.1⟩) hV
    (isPullback_of_isPullback φ h h' h₀) y (isMultipleAt_coefficients hS.2.1 hV ⟨b₀, hb₀⟩
      ⟨φ.germ.toFun ⟨Y'.incl y, y, rfl⟩, Subsingleton.elim _ _⟩)

/-- The boundary term of Green's formula over a point. -/
theorem isGreenForm_iff {Q : QuadraticForm ℝ Y.Spinor} : Y.IsGreenForm Q ↔
    ∀ a, Q a = pairing Y s (objectSpinors hS s Y a) (objectSpinors hS s Y a) := by
  have := subsingleton_of_isPoint hS
  have key {Q : QuadraticForm ℝ Y.Spinor} (hQ : Y.IsGreenForm Q) (a) :
      Q a = pairing Y s (objectSpinors hS s Y a) (objectSpinors hS s Y a) := by
    obtain ⟨-, _, h⟩ := hQ
    obtain ⟨ε, r, e, h⟩ := h a
    refine e.trans (Fintype.sum_bijective (fun y => (⟨⟨Y.incl y, y, rfl⟩, Subsingleton.elim _ _⟩ :
      {y : range Y.incl // Y.proj y.1 = s})) ⟨fun y y' h => Y.isEmbedding_incl.1.injective
        (congrArg (fun z => z.1.1) h), fun ⟨⟨_, y, rfl⟩, _⟩ => ⟨y, rfl⟩⟩ _ _ fun y => ?_)
    obtain ⟨hε, c, hc, hy, hp, hr⟩ := h y
    have hp' : ∀ᶠ z : (nearChart Y.toLineFamily (Y.incl y)).domain in
        𝓝 ⟨Y.incl y, mem_nearChart Y.toLineFamily (Y.incl y)⟩, z.1 ∈ Y.plus →
          0 < ((sideSign Y ⟨Y.incl y, y, rfl⟩ : ℤ) : ℝ) *
            Y.total.evalAt z (nearChart Y.toLineFamily (Y.incl y)).coords.time :=
      ((nearChart Y.toLineFamily (Y.incl y)).domain.isOpenEmbedding'.continuous.tendsto
        _ |>.eventually (eventually_mem_side_iff Y ⟨Y.incl y, y, rfl⟩ (nearChart_mem _ _)
          (mem_nearChart _ _))).mono fun z hz => (hz z.2).1.1
    refine (Y.mul_sq_eq_mul_sq hS hc (nearChart_mem _ _) hy (mem_nearChart _ _) hε ?_ hp hp' hr
      ((objectSpinors_eq_iff hS s).1 rfl y (Subsingleton.elim _ _))).trans
        ((congrArg (_ * ·) (sq _)).trans (zsmul_eq_mul _ _).symm)
    rcases Int.units_eq_one_or (sideSign Y ⟨Y.incl y, y, rfl⟩) with h | h <;> simp [h]
  refine ⟨key, fun h => ?_⟩
  obtain ⟨Q', hQ', -⟩ := Y.existsUnique_isGreenForm hS
  obtain rfl : Q = Q' := QuadraticMap.ext fun a => (h a).trans (key hQ' a).symm
  exact hQ'

/-- An odd function has an odd pullback along a germ that is defined everywhere. -/
theorem exists_isPullback {M N : Supermanifold.{0}} {B : Set N.space}
    (φ : Germ (univ : Set M.space) B) {U : Opens N.space} (hU : B ⊆ U) {b : N.functions U}
    (hb : b ∈ N.oddFunctions U) : ∃ a ∈ M.oddFunctions ⊤, φ.IsPullback b a := by
  obtain ⟨κ, rfl⟩ := Quot.exists_rep φ
  have h : ⊤ ≤ subImage (Opens.comap κ.1.map.toContinuousMap U) := fun x _ =>
    ⟨⟨x, κ.2.1 trivial⟩, hU (κ.2.2 ⟨_, trivial, rfl⟩), rfl⟩
  refine ⟨M.restrict h (κ.1.map.pullback U b), ?_, Germ.isPullback_mk_iff.2
    ⟨⊤, le_rfl, h, subset_rfl, M.restrict_refl _ _⟩⟩
  exact ((M.restrict h).map_parity _).symm.trans ((congrArg (M.restrict h)
    ((κ.1.map.pullback U).map_parity b).symm).trans (by rw [hb, map_neg, map_neg]))

/-- The coefficients of the pullback of a harmonic spinor to the core of an object. -/
theorem pullSpinors_coefficients {Z : LineFamily S} {A : Set Z.total.space}
    {φ : Germ (range Y.incl) A} (hφ : LineFamily.IsIsometricGerm (.id S) Y.toLineFamily Z φ)
    {U : Opens Z.total.space} (hU : A ⊆ U) (b : harmonicSpinors Z U) {a : Y.Spinor}
    (h : (φ.comp Y.inclGerm).IsPullback b.1 a.1) :
    have := subsingleton_of_isPoint hS
    pullSpinors hφ s (coefficients hS.2.1 hU s b) = objectSpinors hS s Y a :=
  have := subsingleton_of_isPoint hS
  ((objectSpinors_eq_iff hS s).2 fun y _ => hasCoreCoefficient_of_isPullback hS.2.1 hφ hU h y
    (isMultipleAt_coefficients hS.2.1 hU b ⟨φ.toFun ⟨Y.incl y, y, rfl⟩, Subsingleton.elim _ _⟩)
    ).symm

/-- The boundary values of harmonic spinors over a point. -/
theorem isBoundaryValue_iff {B : LineBordism Y₀ Y₁} {a₁ : Y₁.Spinor} {a₀ : Y₀.Spinor} :
    B.IsBoundaryValue a₁ a₀ ↔ ∃ h, outgoingValue B s h = objectSpinors hS s Y₁ a₁ ∧
      incomingValue B s h = objectSpinors hS s Y₀ a₀ := by
  have := subsingleton_of_isPoint hS
  constructor
  · rintro ⟨U, hU, b, hb, h₁, h₀⟩
    exact ⟨coefficients hS.2.1 hU s ⟨b, hb⟩, pullSpinors_coefficients hS s _ hU ⟨b, hb⟩ h₁,
      pullSpinors_coefficients hS s _ hU ⟨b, hb⟩ h₀⟩
  · rintro ⟨h, h₁, h₀⟩
    obtain ⟨U, hU, b, rfl⟩ := exists_coefficients_eq hS.2.1 h
    obtain ⟨c₁, hc₁, k₁⟩ := exists_isPullback (B.outgoing.comp Y₁.inclGerm) hU b.2.1
    obtain ⟨c₀, hc₀, k₀⟩ := exists_isPullback (B.incoming.comp Y₀.inclGerm) hU b.2.1
    obtain rfl := (objectSpinors hS s Y₁).injective
      ((pullSpinors_coefficients hS s (a := ⟨c₁, hc₁⟩) _ hU b k₁).symm.trans h₁)
    obtain rfl := (objectSpinors hS s Y₀).injective
      ((pullSpinors_coefficients hS s (a := ⟨c₀, hc₀⟩) _ hU b k₀).symm.trans h₀)
    exact ⟨U, hU, b.1, b.2, k₁, k₀⟩

section Closed

variable (B : LineBordism Y₀ Y₁)

/-- The coefficients on the core of the harmonic spinors on the closed components. -/
def closedCoefficients : B.closedSpinors →ₗ[ℝ] BordismSpinors B s :=
  have := subsingleton_of_isPoint hS
  (coefficients hS.2.1 (subset_univ _ : B.core ⊆ (⊤ : Opens B.family.total.space)) s).comp
    (Submodule.inclusion fun _ h => h.1)

theorem isMultipleAt_closedCoefficients (a : B.closedSpinors)
    (x : {x : B.core // B.family.proj x.1 = s}) : IsMultipleAt a.1
      (nearChart B.family x.1).coords.odd x.1.1 ((closedCoefficients hS s B a).1 x) :=
  have := subsingleton_of_isPoint hS
  isMultipleAt_coefficients hS.2.1 (subset_univ _) ⟨a.1, a.2.1⟩ x

theorem injective_closedCoefficients : Function.Injective (closedCoefficients hS s B) := by
  have := subsingleton_of_isPoint hS
  refine (injective_iff_map_eq_zero _).2 fun a h => Subtype.ext ?_
  refine eq_zero_of_isMultipleAt_core a.2 fun x hx => ?_
  have h' := isMultipleAt_closedCoefficients hS s B a ⟨⟨x, hx⟩, Subsingleton.elim _ _⟩
  rwa [h] at h'

theorem range_closedCoefficients : LinearMap.range (closedCoefficients hS s B) =
    LinearMap.ker (outgoingValue B s) ⊓ LinearMap.ker (incomingValue B s) := by
  have := subsingleton_of_isPoint hS
  have h0 (h : BordismSpinors B s) :
      h ∈ LinearMap.ker (outgoingValue B s) ⊓ LinearMap.ker (incomingValue B s) ↔
        ∀ x, x.1.1 ∈ frontier B.core → h.1 x = 0 := by
    rw [B.frontier_core]
    refine ⟨?_, fun hh => ⟨?_, ?_⟩⟩
    · rintro ⟨h₁, h₀⟩ ⟨⟨_, _⟩, _⟩ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact (smul_eq_zero_iff_eq _).1 (congrFun (congrArg Subtype.val h₀)
          ⟨⟨y.1, hy⟩, Subsingleton.elim _ _⟩)
      · exact (smul_eq_zero_iff_eq _).1 (congrFun (congrArg Subtype.val h₁)
          ⟨⟨y.1, hy⟩, Subsingleton.elim _ _⟩)
    · refine Subtype.ext (funext fun y => ?_)
      exact (congrArg _ (hh _ (.inr ⟨_, y.1.2, rfl⟩))).trans (smul_zero _)
    · refine Subtype.ext (funext fun y => ?_)
      exact (congrArg _ (hh _ (.inl ⟨_, y.1.2, rfl⟩))).trans (smul_zero _)
  refine Submodule.ext fun h => ⟨?_, fun hh => ?_⟩
  · rintro ⟨a, rfl⟩
    refine (h0 _).2 fun x hx => ?_
    exact (B.family.isOpenEmbedding _ (nearChart_mem B.family x.1)).eq_of_isMultipleAt
      (isMultipleAt_closedCoefficients hS s B a x) (isMultipleAt_zero_of_mem_frontier hS.2.1 a.2 hx)
  · obtain ⟨a, ha, e⟩ := exists_mem_closedSpinors hS.2.1 h ((h0 h).1 hh)
    refine ⟨⟨a, ha⟩, Subtype.ext (funext fun x => ?_)⟩
    exact (B.family.isOpenEmbedding _ (nearChart_mem B.family x.1)).eq_of_isMultipleAt
      (isMultipleAt_closedCoefficients hS s B ⟨a, ha⟩ x) (e x)

/-- The coefficients of the pullback of a harmonic spinor on the closed components. -/
theorem pullBordism_closedCoefficients {f : Supermanifold.Hom S' S} (hS' : S'.IsPoint)
    (s : S'.space) {Y₀' Y₁' : LineObject S'} {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁}
    (φ : LineBordism.Map f B' B) {a : B.closedSpinors} {a' : B'.closedSpinors}
    (h : φ.onFamily.IsPullback a.1 a'.1) :
    pullBordism φ s (closedCoefficients hS (f s) B a) = closedCoefficients hS' s B' a' := by
  have := subsingleton_of_isPoint hS
  have := subsingleton_of_isPoint hS'
  refine Subtype.ext (funext fun x => ?_)
  exact (B'.family.isOpenEmbedding _ (nearChart_mem B'.family x.1)).eq_of_isMultipleAt
    (isMultipleAt_of_isPullback hS'.2.1 φ.isIsometric h x.1
      (isMultipleAt_closedCoefficients hS (f s) B a ⟨φ.onFamily.toFun x.1, Subsingleton.elim _ _⟩))
    (isMultipleAt_closedCoefficients hS' s B' a' x)

end Closed

end FurtherNotions

end
