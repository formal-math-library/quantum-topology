import Canon.AlgebraicTopology.Spectrum.MappingCone
import Mathlib.Topology.Maps.Basic

/-!
# The inclusion into the mapping cone

Each level `iₙ : Yₙ → C(f)ₙ` of the inclusion is an embedding, for every topology on `Xₙ` and
`Yₙ`: an open set of `Yₙ` is cut out by an open set of the cone.

## Main results

* `FoundationalLemmas.MappingCone.isEmbedding_incl`
-/

universe u

open CategoryTheory Topology
open scoped unitInterval

namespace FoundationalLemmas.MappingCone

variable {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)} [∀ n, LocallyCompactSpace (G n)]
  {X Y : MatrixGroupSpectrum.{u} ℝ G}

/-- The inclusion `iₙ : Yₙ → C(f)ₙ` is an embedding. -/
theorem isEmbedding_incl (f : X ⟶ Y) (n : ℕ) :
    IsEmbedding ((MatrixGroupSpectrum.mappingCone f).2.1.f n) := by
  classical
  let r := MatrixGroupSpectrum.coneRel f n
  let φ : I × X.X n ⊕ Y.X n → Option (Y.X n) := Sum.elim (fun q =>
    if q.1 = 1 then some (f.f n q.2) else
      if q.1 = 0 ∨ q.2 = X.base n then some (Y.base n) else none) some
  have hφ : ∀ a b, r a b → φ a = φ b := by
    rintro _ _ ⟨t, x, rfl, ⟨rfl, rfl⟩ | ⟨h, rfl⟩⟩
    · simp [φ]
    · by_cases ht : t = 1
      · subst ht
        obtain h | rfl := h
        · exact absurd h one_ne_zero
        · simp [φ, f.f_base n]
      · simp [φ, ht, h]
  have hinj : Function.Injective fun y : Y.X n => Quot.mk r (Sum.inr y) := fun y y' h =>
    Option.some_injective _ (congrArg (Quot.lift φ hφ) h)
  refine ⟨⟨le_antisymm ((continuous_quot_mk.comp continuous_inr).le_induced) fun U hU => ?_⟩,
    hinj⟩
  let P : I × X.X n ⊕ Y.X n → Prop := Sum.elim (fun q => if Y.base n ∈ U then
    (q.1 : ℝ) < 1 / 2 ∨ f.f n q.2 ∈ U else 1 / 2 < (q.1 : ℝ) ∧ f.f n q.2 ∈ U) (· ∈ U)
  have hP : ∀ a b, r a b → P a = P b := by
    rintro _ _ ⟨t, x, rfl, ⟨rfl, rfl⟩ | ⟨h, rfl⟩⟩
    · by_cases hy : Y.base n ∈ U <;> norm_num [P, hy]
    · obtain rfl | rfl := h <;> by_cases hy : Y.base n ∈ U <;> norm_num [P, hy, f.f_base n]
  refine isOpen_induced_iff.2 ⟨{c | Quot.lift P hP c}, ?_, rfl⟩
  refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
  refine isOpen_sum_iff.2 ⟨?_, hU⟩
  have hlt : Continuous fun q : I × X.X n => (q.1 : ℝ) := by fun_prop
  have hmem : IsOpen {q : I × X.X n | f.f n q.2 ∈ U} :=
    hU.preimage ((f.continuous_f n).comp continuous_snd)
  by_cases hy : Y.base n ∈ U
  · convert (isOpen_lt hlt (continuous_const (y := (1 / 2 : ℝ)))).union hmem using 1
    ext q
    exact iff_of_eq (if_pos hy)
  · convert (isOpen_lt (continuous_const (y := (1 / 2 : ℝ))) hlt).inter hmem using 1
    ext q
    exact iff_of_eq (if_neg hy)

end FoundationalLemmas.MappingCone
