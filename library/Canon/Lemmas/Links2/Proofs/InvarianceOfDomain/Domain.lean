/-
Invariance of domain and of dimension: the theorems of the proofs and the official properties.
-/
import Canon.Models.InvarianceOfDomain.Header
import Canon.Published2.InvarianceOfDomain.Domain

/-!
# Invariance of domain and of dimension

The proofs state invariance of domain for maps given on a whole normed space and continuous and
injective on an open subset, for all normed spaces of dimension `n`, and for maps between manifolds
of dimension `n` that are defined everywhere.  The official property speaks of a continuous
injective map that is defined on an open subset only, between two given spaces.  No theorem of
Brouwer is used here: the statements are compared as they stand.

## Main results

* `Published2.Links.InvarianceOfDomain.hasInvarianceOfDomain_iff`: the two ways of giving the maps
  amount to the same, between any two spaces.
* `Published2.Links.InvarianceOfDomain.invarianceOfDomainIn_iff`: `InvarianceOfDomainIn n` says that
  invariance of domain holds from `ℝⁿ` to `ℝⁿ`.
* `Published2.Links.InvarianceOfDomain.openMapManifold_iff`: `OpenMapManifold n` says that it holds
  between any two manifolds of dimension `n`.
* `Published2.Links.InvarianceOfDomain.invarianceOfDimension_iff`: `InvarianceOfDimension` says that
  `ℝᵐ` and `ℝⁿ` have a common open piece only for `m = n`.
-/

open Set TopologicalSpace Published2.InvarianceOfDomain

namespace Published2.Links.InvarianceOfDomain

variable {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
  [TopologicalSpace Y']

/-- A continuous map on a subset `U` of `X` is the restriction of a map on `X` that is continuous on
`U`, when its target is not empty. -/
theorem exists_restrict_eq [Nonempty Y] {U : Set X} (h : C(U, Y)) :
    ∃ f : X → Y, ContinuousOn f U ∧ ∀ x : U, f x = h x := by
  have hv : ∀ x : U, Function.extend Subtype.val h (fun _ => Classical.arbitrary Y) (x : X) = h x :=
    fun x => Subtype.val_injective.extend_apply _ _ x
  refine ⟨Function.extend Subtype.val h fun _ => Classical.arbitrary Y, ?_, hv⟩
  exact continuousOn_iff_continuous_domRestrict.2 (h.continuous.congr fun x => (hv x).symm)

/-- Invariance of domain holds from `X` to `Y` exactly when each map from `X` to `Y` that is
continuous and injective on an open set sends this set to an open set. -/
theorem hasInvarianceOfDomain_iff :
    HasInvarianceOfDomain X Y ↔
      ∀ (U : Set X) (f : X → Y), IsOpen U → ContinuousOn f U → InjOn f U → IsOpen (f '' U) := by
  constructor
  · intro H U f hU hc hi
    have := H ⟨U, hU⟩ ⟨U.domRestrict f, continuousOn_iff_continuous_domRestrict.1 hc⟩
      (injOn_iff_injective.1 hi)
    rwa [ContinuousMap.coe_mk, range_domRestrict] at this
  · intro H U h hi
    rcases isEmpty_or_nonempty Y with hY | hY
    · rw [eq_empty_of_isEmpty (range h)]
      exact isOpen_empty
    · obtain ⟨f, hc, hf⟩ := exists_restrict_eq (U := (U : Set X)) h
      have := H U f U.isOpen hc fun x hx y hy e => by
        rw [hf ⟨x, hx⟩, hf ⟨y, hy⟩] at e
        exact congrArg Subtype.val (hi e)
      rwa [image_eq_range, show (fun x : (U : Set X) => f x) = h from funext hf] at this

/-- Invariance of domain is a topological property of the two spaces. -/
theorem hasInvarianceOfDomain_of_homeomorph (e : X ≃ₜ X') (e' : Y ≃ₜ Y')
    (H : HasInvarianceOfDomain X Y) : HasInvarianceOfDomain X' Y' := fun U h hi => by
  have hU : IsOpen (e ⁻¹' U) := U.isOpen.preimage e.continuous
  have := H ⟨e ⁻¹' U, hU⟩ ⟨fun x => e'.symm (h ⟨e x, x.2⟩), e'.symm.continuous.comp
    (h.continuous.comp ((e.continuous.comp continuous_subtype_val).subtype_mk _))⟩
    fun x y hxy => Subtype.ext (e.injective (congrArg Subtype.val (hi (e'.symm.injective hxy))))
  have h' : range h = e'.symm ⁻¹' range fun x : e ⁻¹' (U : Set X') => e'.symm (h ⟨e x, x.2⟩) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨e.symm x, by simp⟩, by simp⟩
    · rintro ⟨x, hx⟩
      exact ⟨⟨e x, x.2⟩, e'.symm.injective hx⟩
  rw [h']
  exact this.preimage e'.symm.continuous

/-- The proofs' statement of invariance of domain in dimension `n`, on maps between normed spaces of
dimension `n` that are continuous and injective on an open set, says that the official property
holds from `ℝⁿ` to `ℝⁿ`. -/
theorem invarianceOfDomainIn_iff {n : ℕ} :
    _root_.InvarianceOfDomain.InvarianceOfDomainIn n ↔
      HasInvarianceOfDomain (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) := by
  constructor
  · exact fun H => hasInvarianceOfDomain_iff.2 (H _ _ finrank_euclideanSpace_fin
      finrank_euclideanSpace_fin)
  · intro H E F _ _ _ _ _ _ hE hF
    have e : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
    have e' : F ≃L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearEquiv.ofFinrankEq (by simp [hF])
    exact hasInvarianceOfDomain_iff.1 (hasInvarianceOfDomain_of_homeomorph e.toHomeomorph.symm
      e'.toHomeomorph.symm H)

/-- The proofs' statement for manifolds of dimension `n`, that injective continuous maps between
them are open, says that the official property of invariance of domain holds between any two
manifolds of dimension `n`. -/
theorem openMapManifold_iff {n : ℕ} :
    _root_.InvarianceOfDomain.OpenMapManifold n ↔
      ∀ (M N : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N],
        HasInvarianceOfDomain M N := by
  constructor
  · exact fun H M N _ _ _ _ U h hi => (H U N h h.continuous hi).isOpen_range
  · exact fun H M N _ _ _ _ f hc hi U hU =>
      hasInvarianceOfDomain_iff.1 (H M N) U f hU hc.continuousOn hi.injOn

/-- The proofs' statement of invariance of dimension says that the Euclidean spaces `ℝᵐ` and `ℝⁿ`
have a common open piece, in the official sense, only for `m = n`. -/
theorem invarianceOfDimension_iff :
    _root_.InvarianceOfDomain.InvarianceOfDimension ↔
      ∀ m n : ℕ, HaveCommonOpenPiece (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)) →
        m = n := by
  constructor
  · rintro H m n ⟨U, V, ⟨x⟩, ⟨e⟩⟩
    exact H m n U V U.isOpen V.isOpen ⟨x, x.2⟩ ⟨e⟩
  · rintro H m n U V hU hV ⟨x, hx⟩ ⟨e⟩
    exact H m n ⟨⟨U, hU⟩, ⟨V, hV⟩, ⟨⟨x, hx⟩⟩, ⟨e⟩⟩

end Published2.Links.InvarianceOfDomain
