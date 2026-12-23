/-
The weight spectral sequence degenerates at the second page.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Algebra.SecondPage
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hodge.Coefficients
import Canon.Lemmas.FurtherNotions.WeightFiltration.Strictness

/-!
# Degeneration of the weight spectral sequence

The levels of a truncated semi-simplicial smooth projective variety `X` give a spectral sequence
from their cohomology to that of the realisation.  It degenerates at the second page, first with
real coefficients, by the lemma of `d` and `d^c`, and then with rational ones, because `ℚ` is a
direct summand of `ℝ`.  So the classes that vanish on the first `p` levels, modulo those that vanish
on one more level, are the cohomology at `X_p` of the complex `H^q(X_0) → H^q(X_1) → …`.

## Main definitions

* `FurtherNotions.WeightFiltration.firstPageD X q p hp`: the differential of the first page, from
  `H^q(X_p; ℚ)` to `H^q(X_(p+1); ℚ)`.
* `FurtherNotions.WeightFiltration.faceRange X q p hp`: the image in `H^q(X_p; ℚ)` of the level before.
* `FurtherNotions.WeightFiltration.secondPage X q p hp`: the second page of the spectral sequence.

## Main results

* `FurtherNotions.WeightFiltration.degenerates_singularCochains`
* `FurtherNotions.WeightFiltration.nonempty_linearEquiv_secondPage`
-/

open AlgebraicTopology Module Module.Grassmannian
open FilteredCohomology (coboundaries)

noncomputable section

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

universe u v

variable {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} {m : ℕ}

section Coefficients

variable {k : Type u} {k' : Type v} [CommRing k] [CommRing k'] (h : k →+ k')
  (X : SmoothTruncation Z m)

/-- A change of the coefficients of the cochains on the levels. -/
def changeCoefficients (p q : ℕ) : ((singularCochains k).levels X).doubleComplex.X p q →+
    ((singularCochains k').levels X).doubleComplex.X p q where
  toFun φ i := h ∘ φ i
  map_zero' := funext fun _ => funext fun _ => map_zero h
  map_add' _ _ := funext fun _ => funext fun _ => map_add h _ _

/-- A change of coefficients commutes with the vertical differential. -/
theorem changeCoefficients_d (p q : ℕ) (φ : ((singularCochains k).levels X).doubleComplex.X p q) :
    changeCoefficients h X p (q + 1) (((singularCochains k).levels X).doubleComplex.d p q φ) =
      ((singularCochains k').levels X).doubleComplex.d p q (changeCoefficients h X p q φ) :=
  funext fun i => (singularCoboundary_comp k k' h (φ i)).symm

/-- A change of coefficients commutes with the horizontal differential. -/
theorem changeCoefficients_δ (p q : ℕ) (φ : ((singularCochains k).levels X).doubleComplex.X p q) :
    changeCoefficients h X (p + 1) q (((singularCochains k).levels X).doubleComplex.δ p q φ) =
      ((singularCochains k').levels X).doubleComplex.δ p q (changeCoefficients h X p q φ) := by
  refine funext fun i => ?_
  change h.compLeft _ (((singularCochains k).levels X).faceSum p i.down q _) =
    ((singularCochains k').levels X).faceSum p i.down q _
  rw [CochainLevels.faceSum_apply, CochainLevels.faceSum_apply]
  exact (map_sum (h.compLeft _) (fun j : Fin (p + 2) => (-1 : k) ^ (j : ℕ) •
    singularCochainMap k k q (regularMap (X.isRegular_face p i.down j))
      (φ ⟨Nat.lt_of_succ_lt i.down⟩)) _).trans
        (Finset.sum_congr rfl fun j _ => DoubleComplex.map_neg_one_pow_smul _ _ _)

end Coefficients

variable (X : SmoothTruncation Z m)

/-- The double complex of the real singular cochains of the levels degenerates. -/
theorem degenerates_singularCochains_real :
    ((singularCochains ℝ).levels X).doubleComplex.Degenerates := by
  rw [DoubleComplex.Hom.degenerates_iff_of_isQuasiIso
    (restrictVarietyHom.isQuasiIso_doubleHom X isQuasiIso_restrictVarietyHom),
    ← DoubleComplex.Hom.degenerates_iff_of_isQuasiIso
    (integralHom.product.isQuasiIso_doubleHom X isQuasiIso_integralHom)]
  exact ((componentForms.product.levels X).ddc (fun p => varietyConjDeriv (X.obj p))
    (fun p => isDdc_varietyConjDeriv (X.obj p))
    fun p hp i => varietyConjDeriv_map (X.isRegular_face p hp i)).degenerates

/-- **Degeneration at the second page**, for the rational singular cochains of the levels. -/
theorem degenerates_singularCochains :
    ((singularCochains ℚ).levels X).doubleComplex.Degenerates := by
  obtain ⟨π, hπ⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  exact (degenerates_singularCochains_real X).of_retract
    (f := changeCoefficients (Rat.castHom ℝ).toAddMonoidHom X)
    (g := changeCoefficients π.toAddMonoidHom X)
    (fun p q φ => funext fun i => funext fun σ => LinearMap.congr_fun hπ (φ i σ))
    (changeCoefficients_d _ X) (changeCoefficients_δ _ X) (changeCoefficients_d _ X)
    (changeCoefficients_δ _ X)

/-- The alternating sum of the pull-backs along the face maps from the level `p` to the next one, on
the cohomology of degree `q`. -/
def firstPageD (q p : ℕ) (hp : p + 1 < m) :
    singularCohomologyB ℚ (X.obj ⟨p, Nat.lt_of_succ_lt hp⟩).points ℚ q →ₗ[ℚ]
      singularCohomologyB ℚ (X.obj ⟨p + 1, hp⟩).points ℚ q :=
  ∑ i : Fin (p + 2), (-1 : ℚ) ^ (i : ℕ) •
    singularCohomologyB.map ℚ ℚ q ⟨X.face p hp i, X.continuous_face p hp i⟩

/-- The image in the level `p` of the cohomology of the level before it, which is zero for
`p = 0`. -/
def faceRange (q : ℕ) :
    ∀ (p : ℕ) (hp : p < m), Submodule ℚ (singularCohomologyB ℚ (X.obj ⟨p, hp⟩).points ℚ q)
  | 0, _ => ⊥
  | p + 1, hp => LinearMap.range (firstPageD X q p hp)

/-- The member of bidegree `(p, q)` of the **second page** of the spectral sequence: the cohomology
at the level `p` of the complex `H^q(X_0; ℚ) → H^q(X_1; ℚ) → …`. -/
abbrev secondPage (q p : ℕ) (hp : p + 1 < m) : Type :=
  LinearMap.ker (firstPageD X q p hp) ⧸
    (faceRange X q p (Nat.lt_of_succ_lt hp)).submoduleOf (LinearMap.ker (firstPageD X q p hp))

variable {X}

/-- The alternating sum of the pull-backs of a cocycle along the face maps is a cocycle. -/
theorem faceSum_mem_singularCocyclesB {q p : ℕ} {hp : p + 1 < m}
    {φ : singularCochain (X.obj ⟨p, Nat.lt_of_succ_lt hp⟩).points ℚ q}
    (hφ : φ ∈ singularCocyclesB ℚ (X.obj ⟨p, Nat.lt_of_succ_lt hp⟩).points ℚ q) :
    ((singularCochains ℚ).levels X).faceSum p hp q φ ∈
      singularCocyclesB ℚ (X.obj ⟨p + 1, hp⟩).points ℚ q :=
  (((singularCochains ℚ).levels X).faceSum_d p hp q φ).symm.trans
    ((congrArg _ (LinearMap.mem_ker.1 hφ)).trans (map_zero _))

/-- On the class of a cocycle the alternating sum of the pull-backs is the class of that of the
cocycle. -/
theorem firstPageD_mk {q p : ℕ} {hp : p + 1 < m}
    (φ : singularCocyclesB ℚ (X.obj ⟨p, Nat.lt_of_succ_lt hp⟩).points ℚ q) :
    firstPageD X q p hp (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk ⟨_, faceSum_mem_singularCocyclesB φ.2⟩ := by
  refine (LinearMap.sum_apply _ _ _).trans ((map_sum (Submodule.mkQ _) (fun i : Fin (p + 2) =>
    (-1 : ℚ) ^ (i : ℕ) • singularCocycleMap ℚ ℚ q ⟨X.face p hp i, X.continuous_face p hp i⟩ φ)
      _).symm.trans (congrArg Submodule.Quotient.mk (Subtype.ext ?_)))
  exact (map_sum (Submodule.subtype _) _ _).trans
    (((singularCochains ℚ).levels X).faceSum_apply p hp q φ.1).symm

/-- The alternating sum of the pull-backs of the class of a cocycle is zero exactly when that of the
cocycle is a coboundary. -/
theorem firstPageD_mk_eq_zero {q p : ℕ} {hp : p + 1 < m}
    (φ : singularCocyclesB ℚ (X.obj ⟨p, Nat.lt_of_succ_lt hp⟩).points ℚ q) :
    firstPageD X q p hp (Submodule.Quotient.mk φ) = 0 ↔
      ((singularCochains ℚ).levels X).faceSum p hp q φ.1 ∈
        singularCoboundariesB ℚ (X.obj ⟨p + 1, hp⟩).points ℚ q := by
  rw [firstPageD_mk]
  exact Submodule.Quotient.mk_eq_zero _

/-- An element of bidegree `(p, q)` is a vertical coboundary exactly when it is a singular
coboundary of the level `p`. -/
theorem mem_coboundaries_levels {p q : ℕ} (hp : p < m)
    {x : ((singularCochains ℚ).levels X).doubleComplex.X p q} :
    x ∈ coboundaries (((singularCochains ℚ).levels X).doubleComplex.d p) q ↔
      x ⟨hp⟩ ∈ singularCoboundariesB ℚ (X.obj ⟨p, hp⟩).points ℚ q := by
  rw [← TruncatedSpace.coboundaries_singularCoboundary]
  exact (mem_coboundaries_pi (d := fun (h : PLift (p < m)) q =>
    singularCoboundary ℚ (X.obj ⟨p, h.down⟩).points ℚ q)).trans ⟨fun h => h _, fun h _ => h⟩

/-- The class of a cocycle comes from the level before exactly when the cocycle represents zero on
the second page. -/
theorem mk_mem_faceRange {p q : ℕ} (hp : p < m)
    {x : ((singularCochains ℚ).levels X).doubleComplex.X p q}
    (hx : x ⟨hp⟩ ∈ singularCocyclesB ℚ (X.obj ⟨p, hp⟩).points ℚ q) :
    Submodule.Quotient.mk ⟨x ⟨hp⟩, hx⟩ ∈ faceRange X q p hp ↔
      x ∈ ((singularCochains ℚ).levels X).doubleComplex.secondBoundaries p q := by
  rcases p with _ | p
  · exact (Submodule.Quotient.mk_eq_zero _).trans (mem_coboundaries_levels hp).symm
  · constructor
    · rintro ⟨c, hc⟩
      induction c using Submodule.Quotient.induction_on with | _ φ
      rw [firstPageD_mk] at hc
      let y : ((singularCochains ℚ).levels X).doubleComplex.X p q := fun _ => φ.1
      have hy : ((singularCochains ℚ).levels X).doubleComplex.d p q y = 0 := funext fun _ => φ.2
      have h := (Submodule.Quotient.eq _).1 hc.symm
      have hxy : x - ((singularCochains ℚ).levels X).doubleComplex.δ p q y ∈
          coboundaries (((singularCochains ℚ).levels X).doubleComplex.d (p + 1)) q :=
        (mem_coboundaries_levels hp).2 h
      rw [← sub_add_cancel x (((singularCochains ℚ).levels X).doubleComplex.δ p q y)]
      exact Submodule.add_mem_sup hxy ⟨y, hy, rfl⟩
    · intro h
      obtain ⟨z, hz, _, ⟨y, hy, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h
      refine ⟨Submodule.Quotient.mk ⟨y ⟨Nat.lt_of_succ_lt hp⟩, congrFun hy _⟩, ?_⟩
      rw [firstPageD_mk]
      refine ((Submodule.Quotient.eq _).2 ?_).symm
      have h' := (mem_coboundaries_levels hp).1 hz
      rwa [← add_sub_cancel_right (z ⟨hp⟩)
        (((singularCochains ℚ).levels X).doubleComplex.δ p q y ⟨hp⟩)] at h'

/-- **Degeneration**: the second page consists of the factors of the filtration of the cohomology
`M` of degree `n` by the classes that vanish on the first levels. -/
theorem nonempty_linearEquiv_secondPage {p q n : ℕ} (hn : p + q = n) (hp : p + 1 < m) {M : Type}
    [AddCommGroup M] [Module ℚ M]
    (e : ((singularCochains ℚ).levels X).doubleComplex.Cohomology n ≃ₗ[ℚ] M) {F₀ F₁ : Submodule ℚ M}
    (h₀ : ∀ x : ((singularCochains ℚ).levels X).doubleComplex.cocycles n,
      e (Submodule.Quotient.mk x) ∈ F₀ ↔ DoubleComplex.VanishesBelow _ p x.1)
    (h₁ : ∀ x : ((singularCochains ℚ).levels X).doubleComplex.cocycles n,
      e (Submodule.Quotient.mk x) ∈ F₁ ↔ DoubleComplex.VanishesBelow _ (p + 1) x.1) :
    Nonempty ((F₀ ⧸ F₁.submoduleOf F₀) ≃ₗ[ℚ] secondPage X q p hp) := by
  let K := ((singularCochains ℚ).levels X).doubleComplex
  let c : K.secondCocycles p q →ₗ[ℚ] LinearMap.ker (firstPageD X q p hp) :=
    { toFun x := ⟨Submodule.Quotient.mk ⟨x.1 ⟨Nat.lt_of_succ_lt hp⟩, congrFun x.2.1 _⟩,
        (firstPageD_mk_eq_zero _).2 ((mem_coboundaries_levels hp).1 x.2.2)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine (degenerates_singularCochains X).nonempty_linearEquiv hn e h₀ h₁
    (π := Submodule.mkQ _ ∘ₗ c) ((Submodule.mkQ_surjective _).comp fun e => ?_) fun x => ?_
  · obtain ⟨e, he⟩ := e
    induction e using Submodule.Quotient.induction_on with | _ φ
    exact ⟨⟨fun _ => φ.1, funext fun _ => φ.2,
      (mem_coboundaries_levels hp).2 ((firstPageD_mk_eq_zero φ).1 he)⟩, rfl⟩
  · exact (Submodule.Quotient.mk_eq_zero _).trans (mk_mem_faceRange _ _)

end FurtherNotions.WeightFiltration
