/-
Patterns of maps between Lee homologies of planar diagrams in the canonical bases.
-/
import Canon.Lemmas.Lee.Colour
import Canon.Lemmas.Lee.CanonicalGrading
import Canon.Diagram.Component

/-!
# Patterns of maps of Lee homology in the canonical bases

The canonical classes of the Lee homology of a planar diagram are indexed by the alternating
enhanced states, and two alternating enhanced states differ by a set of components of the link
(`KhovanovB.altDiff`).  The maps of Lee homology induced by Reidemeister moves, births, deaths
and saddles have matrices, in the canonical bases, whose nonzero entries are described by a
relation `ρ` between the components of the two diagrams:

* `KhovanovB.IsExactPattern`: some entry is nonzero, and, given one nonzero entry `(x, y)`, the
  entry `(x', y')` is nonzero exactly when `x'` differs from `x` and `y'` from `y` on components
  related by `ρ`;
* `KhovanovB.IsMonomialAlong`: every canonical class goes to a nonzero multiple of a canonical
  class, compatibly with a bijection `γ` of the components.

An isomorphism that intertwines the changes of labels (`KhovanovB.leeFlipH`) along a map of arcs
is monomial along a bijection of the components
(`KhovanovB.exists_isMonomialAlong_of_intertwines`).
-/

namespace Diagram.PD

/-- The component on which an arc lies. -/
def edgeComponent (D : PD) : D.Edge → D.Component
  | Sum.inl q => Quotient.liftOn q (fun d => D.componentOf d) (by
      rintro d d' (rfl | rfl)
      · rfl
      · exact congrArg Sum.inl
          (Quotient.sound (s := D.componentSetoid) (Relation.EqvGen.rel _ _ (Or.inl rfl))))
  | Sum.inr l => D.loopComponent l

/-- The components of a diagram number its components, in the sense of
`Diagram.PD.IsNumbering`. -/
theorem isNumbering_edgeComponent (D : PD) : D.IsNumbering D.edgeComponent where
  opp d := congrArg Sum.inl (Quotient.sound (s := D.componentSetoid)
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl))))
  surjective C := by
    rcases C with q | l
    · induction q using Quotient.ind with
      | _ d => exact ⟨D.edgeOf d, rfl⟩
    · exact ⟨Sum.inr l, rfl⟩
  factors g hg := by
    have hresp : ∀ d d' : D.Dart, D.componentSetoid d d' → g (D.edgeOf d) = g (D.edgeOf d') := by
      intro d d' hdd
      induction hdd with
      | rel a b hab =>
        rcases hab with rfl | rfl
        · rw [D.edgeOf_edge]
        · exact (hg a).symm
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    refine ⟨Sum.elim (Quotient.lift (fun d => g (D.edgeOf d)) hresp) fun l => g (Sum.inr l), ?_⟩
    rintro (q | l)
    · induction q using Quotient.ind with
      | _ d => rfl
    · rfl

end Diagram.PD

namespace KhovanovB

open Diagram Diagram.PD

variable {D D' D'' : PD}

/-- **Exact pattern.**  The matrix of `Φ` in the canonical bases has a nonzero entry, and, given
one nonzero entry `(x, y)`, the entry `(x', y')` is nonzero exactly when the difference of `x`
and `x'` and the difference of `y` and `y'` agree on all pairs of components related by `ρ`. -/
def IsExactPattern (h : D.IsPlanar) (h' : D'.IsPlanar) (Φ : LeeHomology D →ₗ[ℚ] LeeHomology D')
    (ρ : D.Component → D'.Component → Prop) : Prop :=
  (∃ x y, leeCoordEquiv h' (Φ (leeCanonical h x)) y ≠ 0) ∧
    ∀ x y x' y', leeCoordEquiv h' (Φ (leeCanonical h x)) y ≠ 0 →
      (leeCoordEquiv h' (Φ (leeCanonical h x')) y' ≠ 0 ↔
        ∀ C C', ρ C C' → altDiff D.isNumbering_edgeComponent x x' C =
          altDiff D'.isNumbering_edgeComponent y y' C')

/-- **Monomial maps.**  The map `Φ` sends every canonical class to a nonzero multiple of a
canonical class, and two canonical classes that differ on a set of components to classes that
differ on the image of this set under the bijection `γ`. -/
def IsMonomialAlong (h : D.IsPlanar) (h' : D'.IsPlanar) (Φ : LeeHomology D →ₗ[ℚ] LeeHomology D')
    (γ : D.Component ≃ D'.Component) : Prop :=
  ∃ β : {x : EnhancedState D // x.IsAlternating} → {y : EnhancedState D' // y.IsAlternating},
    (∀ x, ∃ c : ℚ, c ≠ 0 ∧ Φ (leeCanonical h x) = c • leeCanonical h' (β x)) ∧
      ∀ x x' C, altDiff D'.isNumbering_edgeComponent (β x) (β x') (γ C) =
        altDiff D.isNumbering_edgeComponent x x' C

/-- The difference of an alternating enhanced state and itself is zero. -/
private theorem altDiff_self' {C : Type*} {comp : D.Edge → C} (hc : D.IsNumbering comp)
    (a : {x : EnhancedState D // x.IsAlternating}) : altDiff hc a a = 0 := by
  have h1 := altDiff_add hc a a a
  funext i
  have h2 := congrFun h1 i
  rw [Pi.add_apply] at h2
  rw [Pi.zero_apply]
  generalize altDiff hc a a i = t at h2
  revert t
  decide

/-- The difference of two alternating enhanced states is symmetric. -/
private theorem altDiff_symm' {C : Type*} {comp : D.Edge → C} (hc : D.IsNumbering comp)
    (a b : {x : EnhancedState D // x.IsAlternating}) : altDiff hc a b = altDiff hc b a := by
  have h1 := altDiff_add hc a b a
  rw [altDiff_self'] at h1
  funext i
  have h2 := congrFun h1 i
  rw [Pi.add_apply, Pi.zero_apply] at h2
  generalize altDiff hc a b i = t at h2 ⊢
  generalize altDiff hc b a i = u at h2 ⊢
  revert t u
  decide

/-- Two alternating enhanced states with the same difference from a third one are equal. -/
private theorem eq_of_altDiff_eq {C : Type*} {comp : D.Edge → C} (hc : D.IsNumbering comp)
    {a b c : {x : EnhancedState D // x.IsAlternating}} (h : altDiff hc a b = altDiff hc a c) :
    b = c := by
  apply eq_of_altDiff_eq_zero hc
  rw [← altDiff_add hc b a c, altDiff_symm' hc b a, h]
  funext i
  rw [Pi.add_apply, Pi.zero_apply]
  generalize altDiff hc a c i = t
  revert t
  decide

/-- The entries of a monomial map in the canonical bases. -/
private theorem IsMonomialAlong.coord_ne_zero_iff {h : D.IsPlanar} {h' : D'.IsPlanar}
    {Φ : LeeHomology D →ₗ[ℚ] LeeHomology D'}
    {β : {x : EnhancedState D // x.IsAlternating} → {y : EnhancedState D' // y.IsAlternating}}
    (hβ : ∀ x, ∃ c : ℚ, c ≠ 0 ∧ Φ (leeCanonical h x) = c • leeCanonical h' (β x))
    (x : {x : EnhancedState D // x.IsAlternating})
    (y : {y : EnhancedState D' // y.IsAlternating}) :
    leeCoordEquiv h' (Φ (leeCanonical h x)) y ≠ 0 ↔ y = β x := by
  obtain ⟨c, hc, hΦ⟩ := hβ x
  rw [hΦ, map_smul, leeCoordEquiv_leeCanonical, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  by_cases hy : y = β x
  · simp [hy, hc]
  · simp [hy]

/-- A monomial map has an exact pattern. -/
theorem IsMonomialAlong.isExactPattern {h : D.IsPlanar} {h' : D'.IsPlanar}
    {Φ : LeeHomology D →ₗ[ℚ] LeeHomology D'} {γ : D.Component ≃ D'.Component}
    (hΦ : IsMonomialAlong h h' Φ γ) : IsExactPattern h h' Φ (fun C C' => C' = γ C) := by
  obtain ⟨β, hβ1, hβ2⟩ := hΦ
  obtain ⟨x₀⟩ := nonempty_isAlternating h
  refine ⟨⟨x₀, β x₀, (IsMonomialAlong.coord_ne_zero_iff hβ1 _ _).2 rfl⟩, ?_⟩
  intro x y x' y' hxy
  rw [IsMonomialAlong.coord_ne_zero_iff hβ1] at hxy ⊢
  subst hxy
  constructor
  · rintro rfl C C' rfl
    exact (hβ2 x x' C).symm
  · intro hall
    refine (eq_of_altDiff_eq D'.isNumbering_edgeComponent (a := β x) ?_).symm
    funext C'
    obtain ⟨C, rfl⟩ := γ.surjective C'
    rw [hβ2, hall C (γ C) rfl]

/-- Monomial maps compose. -/
theorem IsMonomialAlong.comp {h : D.IsPlanar} {h' : D'.IsPlanar} {h'' : D''.IsPlanar}
    {Φ : LeeHomology D →ₗ[ℚ] LeeHomology D'} {Ψ : LeeHomology D' →ₗ[ℚ] LeeHomology D''}
    {γ : D.Component ≃ D'.Component} {γ' : D'.Component ≃ D''.Component}
    (hΦ : IsMonomialAlong h h' Φ γ) (hΨ : IsMonomialAlong h' h'' Ψ γ') :
    IsMonomialAlong h h'' (Ψ ∘ₗ Φ) (γ.trans γ') := by
  obtain ⟨β, hβ1, hβ2⟩ := hΦ
  obtain ⟨β', hβ1', hβ2'⟩ := hΨ
  refine ⟨β' ∘ β, fun x => ?_, fun x x' C => ?_⟩
  · obtain ⟨c, hc, hx⟩ := hβ1 x
    obtain ⟨c', hc', hx'⟩ := hβ1' (β x)
    refine ⟨c * c', mul_ne_zero hc hc', ?_⟩
    rw [LinearMap.comp_apply, hx, map_smul, hx', smul_smul]
    rfl
  · rw [Equiv.trans_apply]
    exact (hβ2' (β x) (β x') (γ C)).trans (hβ2 x x' C)

/-- The map of alternating enhanced states of a monomial map is a bijection. -/
private theorem IsMonomialAlong.bijective {γ : D.Component ≃ D'.Component}
    {β : {x : EnhancedState D // x.IsAlternating} → {y : EnhancedState D' // y.IsAlternating}}
    (hβ2 : ∀ x x' C, altDiff D'.isNumbering_edgeComponent (β x) (β x') (γ C) =
      altDiff D.isNumbering_edgeComponent x x' C) (h : D.IsPlanar) : Function.Bijective β := by
  constructor
  · intro x x' hxx
    apply eq_of_altDiff_eq_zero D.isNumbering_edgeComponent
    funext C
    rw [← hβ2, hxx, altDiff_self']
    rfl
  · intro y
    obtain ⟨x₀⟩ := nonempty_isAlternating h
    obtain ⟨x, hx⟩ := exists_altDiff_eq D.isNumbering_edgeComponent x₀
      (fun C => altDiff D'.isNumbering_edgeComponent (β x₀) y (γ C))
    refine ⟨x, eq_of_altDiff_eq D'.isNumbering_edgeComponent (a := β x₀) ?_⟩
    funext C'
    obtain ⟨C, rfl⟩ := γ.surjective C'
    rw [hβ2, hx]

/-- The inverse of a monomial isomorphism is monomial. -/
theorem IsMonomialAlong.symm {h : D.IsPlanar} {h' : D'.IsPlanar}
    {Φ : LeeHomology D ≃ₗ[ℚ] LeeHomology D'} {γ : D.Component ≃ D'.Component}
    (hΦ : IsMonomialAlong h h' Φ.toLinearMap γ) :
    IsMonomialAlong h' h Φ.symm.toLinearMap γ.symm := by
  obtain ⟨β, hβ1, hβ2⟩ := hΦ
  have hbij := IsMonomialAlong.bijective hβ2 h
  let e := Equiv.ofBijective β hbij
  refine ⟨e.symm, fun y => ?_, fun y y' C' => ?_⟩
  · obtain ⟨c, hc, hx⟩ := hβ1 (e.symm y)
    have hy : β (e.symm y) = y := e.apply_symm_apply y
    rw [hy] at hx
    refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
    rw [LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq, map_smul, ← LinearEquiv.coe_coe, hx,
      smul_smul, inv_mul_cancel₀ hc, one_smul]
  · have h1 := hβ2 (e.symm y) (e.symm y') (γ.symm C')
    have hy : β (e.symm y) = y := e.apply_symm_apply y
    have hy' : β (e.symm y') = y' := e.apply_symm_apply y'
    rw [hy, hy', Equiv.apply_symm_apply] at h1
    exact h1.symm

/-- An exact pattern after a monomial map is an exact pattern, for the relation transported
along the bijection of the components. -/
theorem IsExactPattern.comp_isMonomialAlong {h : D.IsPlanar} {h' : D'.IsPlanar}
    {h'' : D''.IsPlanar} {Φ : LeeHomology D →ₗ[ℚ] LeeHomology D'}
    {Ψ : LeeHomology D' →ₗ[ℚ] LeeHomology D''} {γ : D.Component ≃ D'.Component}
    {ρ : D'.Component → D''.Component → Prop} (hΨ : IsExactPattern h' h'' Ψ ρ)
    (hΦ : IsMonomialAlong h h' Φ γ) :
    IsExactPattern h h'' (Ψ ∘ₗ Φ) (fun C C'' => ρ (γ C) C'') := by
  obtain ⟨β, hβ1, hβ2⟩ := hΦ
  have hbij := IsMonomialAlong.bijective hβ2 h
  have hcoord : ∀ x y, leeCoordEquiv h'' ((Ψ ∘ₗ Φ) (leeCanonical h x)) y ≠ 0 ↔
      leeCoordEquiv h'' (Ψ (leeCanonical h' (β x))) y ≠ 0 := by
    intro x y
    obtain ⟨c, hc, hx⟩ := hβ1 x
    rw [LinearMap.comp_apply, hx, map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
    exact ⟨fun hne => right_ne_zero_of_mul hne, fun hne => mul_ne_zero hc hne⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨x₁, y, hxy⟩ := hΨ.1
    obtain ⟨x, rfl⟩ := hbij.2 x₁
    exact ⟨x, y, (hcoord x y).2 hxy⟩
  · intro x y x' y' hxy
    rw [hcoord] at hxy ⊢
    rw [hΨ.2 (β x) y (β x') y' hxy]
    constructor
    · intro hall C C'' hρ
      rw [← hall (γ C) C'' hρ, hβ2]
    · intro hall C' C'' hρ
      obtain ⟨C, rfl⟩ := γ.surjective C'
      rw [hβ2, hall C C'' hρ]

/-- The entries of the composite of a map with a monomial map. -/
private theorem IsMonomialAlong.coord_apply_ne_zero_iff {h : D.IsPlanar} {h' : D'.IsPlanar}
    {Φ : LeeHomology D →ₗ[ℚ] LeeHomology D'}
    {β : {x : EnhancedState D // x.IsAlternating} → {y : EnhancedState D' // y.IsAlternating}}
    (hβ : ∀ x, ∃ c : ℚ, c ≠ 0 ∧ Φ (leeCanonical h x) = c • leeCanonical h' (β x))
    (hinj : Function.Injective β) (v : LeeHomology D)
    (x : {x : EnhancedState D // x.IsAlternating}) :
    leeCoordEquiv h' (Φ v) (β x) ≠ 0 ↔ leeCoordEquiv h v x ≠ 0 := by
  choose c hc hΦ using hβ
  have key : leeCoordEquiv h' (Φ v) (β x) = leeCoordEquiv h v x * c x := by
    conv_lhs => rw [eq_sum_leeCanonical h v]
    rw [map_sum, map_sum, Finset.sum_apply, Finset.sum_eq_single x]
    · rw [map_smul, hΦ, map_smul, map_smul, leeCoordEquiv_leeCanonical]
      simp
    · intro z _ hz
      rw [map_smul, hΦ, map_smul, map_smul, leeCoordEquiv_leeCanonical]
      simp [hinj.ne hz.symm]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  rw [key]
  exact ⟨fun hne => left_ne_zero_of_mul hne, fun hne => mul_ne_zero hne (hc x)⟩

/-- **Entries after a monomial map.**  If a monomial map sends the canonical class of `x` to a
nonzero multiple of the canonical class of `y`, the coordinate at `y` of the image of a class is
nonzero exactly when the coordinate of the class at `x` is. -/
theorem IsMonomialAlong.coord_ne_zero_iff_of_eq {h : D.IsPlanar} {h' : D'.IsPlanar}
    {Φ : LeeHomology D →ₗ[ℚ] LeeHomology D'} {γ : D.Component ≃ D'.Component}
    (hΦ : IsMonomialAlong h h' Φ γ) {x : {x : EnhancedState D // x.IsAlternating}}
    {y : {y : EnhancedState D' // y.IsAlternating}} {c : ℚ} (hc : c ≠ 0)
    (hxy : Φ (leeCanonical h x) = c • leeCanonical h' y) (v : LeeHomology D) :
    leeCoordEquiv h' (Φ v) y ≠ 0 ↔ leeCoordEquiv h v x ≠ 0 := by
  obtain ⟨β, hβ1, hβ2⟩ := hΦ
  have hy : y = β x := by
    refine (IsMonomialAlong.coord_ne_zero_iff hβ1 x y).1 ?_
    rw [hxy, map_smul, leeCoordEquiv_leeCanonical, Pi.smul_apply, Pi.single_eq_same,
      smul_eq_mul, mul_one]
    exact hc
  rw [hy]
  exact IsMonomialAlong.coord_apply_ne_zero_iff hβ1 (IsMonomialAlong.bijective hβ2 h).1 v x

/-- A monomial map after an exact pattern is an exact pattern, for the relation transported
along the bijection of the components. -/
theorem IsExactPattern.isMonomialAlong_comp {h : D.IsPlanar} {h' : D'.IsPlanar}
    {h'' : D''.IsPlanar} {Φ : LeeHomology D →ₗ[ℚ] LeeHomology D'}
    {Ψ : LeeHomology D' →ₗ[ℚ] LeeHomology D''} {γ : D'.Component ≃ D''.Component}
    {ρ : D.Component → D'.Component → Prop} (hΦ : IsExactPattern h h' Φ ρ)
    (hΨ : IsMonomialAlong h' h'' Ψ γ) :
    IsExactPattern h h'' (Ψ ∘ₗ Φ) (fun C C'' => ρ C (γ.symm C'')) := by
  obtain ⟨β, hβ1, hβ2⟩ := hΨ
  have hbij := IsMonomialAlong.bijective hβ2 h'
  have hcoord : ∀ x y, leeCoordEquiv h'' ((Ψ ∘ₗ Φ) (leeCanonical h x)) (β y) ≠ 0 ↔
      leeCoordEquiv h' (Φ (leeCanonical h x)) y ≠ 0 := fun x y =>
    IsMonomialAlong.coord_apply_ne_zero_iff hβ1 hbij.1 _ y
  refine ⟨?_, ?_⟩
  · obtain ⟨x, y, hxy⟩ := hΦ.1
    exact ⟨x, β y, (hcoord x y).2 hxy⟩
  · intro x y x' y' hxy
    obtain ⟨y₀, rfl⟩ := hbij.2 y
    obtain ⟨y₀', rfl⟩ := hbij.2 y'
    rw [hcoord] at hxy ⊢
    rw [hΦ.2 x y₀ x' y₀' hxy]
    constructor
    · intro hall C C'' hρ
      rw [hall C _ hρ, ← hβ2, Equiv.apply_symm_apply]
    · intro hall C C' hρ
      rw [hall C (γ C') (by simpa using hρ), hβ2]

/-- **A nonzero entry carries the colours along intertwined arcs.**  If a map of Lee homologies
intertwines the change of the label at the arc `z` with the change of the label at the arc `z'`
and its entry at the canonical classes of `x` and `y` is nonzero, then `y` gives `z'` the colour
that `x` gives `z`. -/
theorem colour_eq_of_intertwines (h : D.IsPlanar) (h' : D'.IsPlanar)
    (Φ : LeeHomology D →ₗ[ℚ] LeeHomology D') {z : D.Edge} {z' : D'.Edge}
    (hΦ : ∀ v, Φ (leeFlipH h z v) = leeFlipH h' z' (Φ v))
    {x : {x : EnhancedState D // x.IsAlternating}}
    {y : {y : EnhancedState D' // y.IsAlternating}}
    (hxy : leeCoordEquiv h' (Φ (leeCanonical h x)) y ≠ 0) : y.1.colour z' = x.1.colour z := by
  have hsg : ∀ a b : Bool, LeeCube.sg a = LeeCube.sg b → a = b := by
    intro a b hab
    cases a <;> cases b <;> simp [LeeCube.sg] at hab ⊢ <;> norm_num at hab
  by_contra hne
  have hv : leeFlipH h' z' (Φ (leeCanonical h x)) =
      LeeCube.sg (x.1.label (D.circleOf x.1.state z)) • Φ (leeCanonical h x) := by
    rw [← hΦ, leeFlipH_leeCanonical, map_smul]
  exact hxy (leeCoordEquiv_eq_zero_of_leeFlipH_eq_smul h' hv y fun hs => hne (hsg _ _ hs))

/-- Every canonical class is, up to a nonzero factor, the image of a canonical class under a
monomial isomorphism. -/
theorem IsMonomialAlong.exists_preimage {h : D.IsPlanar} {h' : D'.IsPlanar}
    {Φ : LeeHomology D ≃ₗ[ℚ] LeeHomology D'} {γ : D.Component ≃ D'.Component}
    (hΦ : IsMonomialAlong h h' Φ.toLinearMap γ)
    (y : {y : EnhancedState D' // y.IsAlternating}) :
    ∃ (x : {x : EnhancedState D // x.IsAlternating}) (c : ℚ), c ≠ 0 ∧
      Φ (leeCanonical h x) = c • leeCanonical h' y := by
  obtain ⟨β, hβ1, -⟩ := hΦ.symm
  obtain ⟨c, hc, hy⟩ := hβ1 y
  refine ⟨β y, c⁻¹, inv_ne_zero hc, ?_⟩
  rw [LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq, map_smul] at hy
  rw [hy, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **From the changes of labels to the components.**  An isomorphism of Lee homologies that
intertwines the change of the label at `z` with the change of the label at `φ z`, for the arcs
`z` of a set that meets every component, is monomial along a bijection of the components that
sends the component of `z` to the component of `φ z`. -/
theorem exists_isMonomialAlong_of_intertwines (h : D.IsPlanar) (h' : D'.IsPlanar)
    (Φ : LeeHomology D ≃ₗ[ℚ] LeeHomology D') (φ : D.Edge → D'.Edge) (S : Set D.Edge)
    (hΦ : ∀ z ∈ S, ∀ v, Φ (leeFlipH h z v) = leeFlipH h' (φ z) (Φ v))
    (hS : ∀ C : D.Component, ∃ z ∈ S, D.edgeComponent z = C) :
    ∃ γ : D.Component ≃ D'.Component,
      (∀ z ∈ S, D'.edgeComponent (φ z) = γ (D.edgeComponent z)) ∧
        IsMonomialAlong h h' Φ.toLinearMap γ := by
  classical
  have num := D.isNumbering_edgeComponent
  have num' := D'.isNumbering_edgeComponent
  -- a nonzero entry forces equal colours along `φ`
  have hA : ∀ (x : {x : EnhancedState D // x.IsAlternating})
      (y : {y : EnhancedState D' // y.IsAlternating}),
      leeCoordEquiv h' (Φ (leeCanonical h x)) y ≠ 0 → ∀ z ∈ S, y.1.colour (φ z) = x.1.colour z :=
    fun x y hxy z hz => colour_eq_of_intertwines h h' Φ.toLinearMap (hΦ z hz) hxy
  -- every row has a nonzero entry
  have hB : ∀ x : {x : EnhancedState D // x.IsAlternating},
      ∃ y, leeCoordEquiv h' (Φ (leeCanonical h x)) y ≠ 0 := by
    intro x
    have h0 : leeCoordEquiv h' (Φ (leeCanonical h x)) ≠ 0 := by
      rw [Ne, LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff]
      exact leeCanonical_ne_zero h x
    exact Function.ne_iff.1 h0
  -- a column has at most one nonzero entry
  have hC : ∀ (x x' : {x : EnhancedState D // x.IsAlternating})
      (y : {y : EnhancedState D' // y.IsAlternating}),
      leeCoordEquiv h' (Φ (leeCanonical h x)) y ≠ 0 →
      leeCoordEquiv h' (Φ (leeCanonical h x')) y ≠ 0 → x = x' := by
    intro x x' y hxy hxy'
    apply eq_of_altDiff_eq_zero num
    funext C
    obtain ⟨z, hz, rfl⟩ := hS C
    rw [altDiff_comp, if_pos ((hA x y hxy z hz).symm.trans (hA x' y hxy' z hz)), Pi.zero_apply]
  choose β hβ using hB
  have hinj : Function.Injective β := fun x x' hxx => hC x x' (β x) (hβ x) (hxx ▸ hβ x')
  have hcard : Fintype.card {x : EnhancedState D // x.IsAlternating} =
      Fintype.card {y : EnhancedState D' // y.IsAlternating} := by
    rw [← Module.finrank_fintype_fun_eq_card (R := ℚ),
      ← Module.finrank_fintype_fun_eq_card (R := ℚ), ← (leeCoordEquiv h).finrank_eq,
      ← (leeCoordEquiv h').finrank_eq]
    exact Φ.finrank_eq
  have hbij : Function.Bijective β := (Fintype.bijective_iff_injective_and_card β).2 ⟨hinj, hcard⟩
  have hD : ∀ (x : {x : EnhancedState D // x.IsAlternating})
      (y : {y : EnhancedState D' // y.IsAlternating}),
      leeCoordEquiv h' (Φ (leeCanonical h x)) y ≠ 0 → y = β x := by
    intro x y hxy
    obtain ⟨x', rfl⟩ := hbij.2 y
    rw [hC x x' _ hxy (hβ x')]
  -- the differences of alternating enhanced states go along `φ`
  have hE : ∀ (x x' : {x : EnhancedState D // x.IsAlternating}), ∀ z ∈ S,
      altDiff num' (β x) (β x') (D'.edgeComponent (φ z)) =
        altDiff num x x' (D.edgeComponent z) := by
    intro x x' z hz
    rw [altDiff_comp, altDiff_comp, hA x _ (hβ x) z hz, hA x' _ (hβ x') z hz]
  obtain ⟨x₀⟩ := nonempty_isAlternating h
  have h01 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  -- `φ` respects the components
  have hF : ∀ z ∈ S, ∀ w ∈ S, D.edgeComponent z = D.edgeComponent w →
      D'.edgeComponent (φ z) = D'.edgeComponent (φ w) := by
    intro z hz w hw hzw
    by_contra hne
    obtain ⟨y', hy'⟩ := exists_altDiff_eq num' (β x₀)
      (fun C' => if C' = D'.edgeComponent (φ z) then 1 else 0)
    obtain ⟨x', rfl⟩ := hbij.2 y'
    have h1 := hE x₀ x' z hz
    have h2 := hE x₀ x' w hw
    have e1 : altDiff num' (β x₀) (β x') (D'.edgeComponent (φ z)) = 1 := by
      rw [hy']
      exact if_pos rfl
    have e2 : altDiff num' (β x₀) (β x') (D'.edgeComponent (φ w)) = 0 := by
      rw [hy']
      exact if_neg fun hc => hne hc.symm
    rw [e1] at h1
    rw [e2, ← hzw, ← h1] at h2
    exact zero_ne_one h2
  have hG : ∀ z ∈ S, ∀ w ∈ S, D'.edgeComponent (φ z) = D'.edgeComponent (φ w) →
      D.edgeComponent z = D.edgeComponent w := by
    intro z hz w hw hzw
    by_contra hne
    obtain ⟨x', hx'⟩ := exists_altDiff_eq num x₀
      (fun C => if C = D.edgeComponent z then 1 else 0)
    have h1 := hE x₀ x' z hz
    have h2 := hE x₀ x' w hw
    have e1 : altDiff num x₀ x' (D.edgeComponent z) = 1 := by
      rw [hx']
      exact if_pos rfl
    have e2 : altDiff num x₀ x' (D.edgeComponent w) = 0 := by
      rw [hx']
      exact if_neg fun hc => hne hc.symm
    rw [e1] at h1
    rw [e2, ← hzw, h1] at h2
    exact one_ne_zero h2
  choose r hrS hr using hS
  have hγ : ∀ z ∈ S, D'.edgeComponent (φ z) = D'.edgeComponent (φ (r (D.edgeComponent z))) :=
    fun z hz => hF z hz _ (hrS _) (hr _).symm
  have hγinj : Function.Injective fun C => D'.edgeComponent (φ (r C)) := by
    intro C C' hCC
    have := hG _ (hrS C) _ (hrS C') hCC
    rwa [hr, hr] at this
  have hγsurj : Function.Surjective fun C => D'.edgeComponent (φ (r C)) := by
    intro C'
    by_contra hne
    obtain ⟨y', hy'⟩ := exists_altDiff_eq num' (β x₀) (fun B => if B = C' then 1 else 0)
    obtain ⟨x', rfl⟩ := hbij.2 y'
    have hx : altDiff num x₀ x' ≠ 0 := by
      intro h0
      have hxx := eq_of_altDiff_eq_zero num h0
      rw [← hxx, altDiff_self'] at hy'
      have h3 : (0 : ZMod 2) = if C' = C' then 1 else 0 := congrFun hy' C'
      rw [if_pos rfl] at h3
      exact zero_ne_one h3
    obtain ⟨C, hC'⟩ := Function.ne_iff.1 hx
    have h1 := hE x₀ x' (r C) (hrS C)
    rw [hr, h01 _ hC'] at h1
    by_cases hc : D'.edgeComponent (φ (r C)) = C'
    · exact hne ⟨C, hc⟩
    · have e2 : altDiff num' (β x₀) (β x') (D'.edgeComponent (φ (r C))) = 0 := by
        rw [hy']
        exact if_neg hc
      rw [e2] at h1
      exact zero_ne_one h1
  refine ⟨Equiv.ofBijective _ ⟨hγinj, hγsurj⟩, fun z hz => hγ z hz, β, fun x => ?_, ?_⟩
  · refine ⟨leeCoordEquiv h' (Φ (leeCanonical h x)) (β x), hβ x, ?_⟩
    have hsum := eq_sum_leeCanonical h' (Φ (leeCanonical h x))
    rw [Finset.sum_eq_single (β x)] at hsum
    · exact hsum
    · intro y _ hy
      have : leeCoordEquiv h' (Φ (leeCanonical h x)) y = 0 := by
        by_contra hne
        exact hy (hD x y hne)
      rw [this, zero_smul]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · intro x x' C
    have h1 := hE x x' (r C) (hrS C)
    rw [hr] at h1
    exact h1

end KhovanovB
