/-
Lemmas only: homogeneous chain maps and the homology of every degree.
-/
import Canon.Lemmas.Grid.TileSurface.SupportedHomology

/-!
# Homogeneous chain maps

Let the basis elements of two free modules have degrees in an abelian group.  A chain map that adds
one number to all degrees, between differentials that lower them by one number, is bijective in the
homology of every degree as soon as it is bijective in homology.

## Main results

* `FurtherNotions.SignedKnotFloer.nonempty_supportedHomology_linearEquiv_of_homogeneous`.
-/

open Function Grid Finsupp

noncomputable section

namespace FurtherNotions.SignedKnotFloer

variable {ι k α β : Type*} [AddCommGroup ι] [CommRing k] {N : α → ι} {N' : β → ι} {c : ι}

/-- A map that adds `c` to the degree of every basis element carries the part of degree `b` to the
part of degree `b + c`. -/
theorem supportedPart_of_homogeneous {f : (α →₀ k) →ₗ[k] (β →₀ k)}
    (hf : ∀ x, f (single x 1) ∈ supported k k {y | N' y = N x + c}) (b : ι) (v : α →₀ k) :
    supportedPart {y | N' y = b + c} (f v) = f (supportedPart {x | N x = b} v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single x a =>
    rw [show single x a = a • single x (1 : k) by simp]
    simp only [map_smul]
    refine congrArg (a • ·) ?_
    by_cases h : N x = b
    · rw [supportedPart_eq_self (h ▸ hf x),
        supportedPart_eq_self (single_mem_supported k _ (show x ∈ {x | N x = b} from h))]
    · have hdisj : Disjoint {y | N' y = b + c} {y | N' y = N x + c} :=
        Set.disjoint_left.2 fun y (hy : N' y = b + c) (hy' : N' y = N x + c) =>
          h (add_right_cancel (hy'.symm.trans hy))
      rw [supportedPart_eq_zero hdisj (hf x),
        supportedPart_eq_zero (t := {x}) (Set.disjoint_singleton_right.2 h)
          (single_mem_supported k _ rfl), map_zero]

/-- A map that adds `c` to the degrees carries the vectors of degree `b` to those of degree
`b + c`. -/
theorem apply_mem_supported_of_homogeneous {f : (α →₀ k) →ₗ[k] (β →₀ k)}
    (hf : ∀ x, f (single x 1) ∈ supported k k {y | N' y = N x + c}) {b : ι} {v : α →₀ k}
    (hv : v ∈ supported k k {x | N x = b}) : f v ∈ supported k k {y | N' y = b + c} := by
  rw [← supportedPart_eq_self hv, ← supportedPart_of_homogeneous hf b v]
  exact supportedPart_mem _ _

/-- **Degree by degree.**  A chain map that adds one number to the degrees, between differentials
that lower them by `e`, and is bijective in homology, is bijective in the homology of every
degree. -/
theorem nonempty_supportedHomology_linearEquiv_of_homogeneous {e : ι}
    {d : (α →₀ k) →ₗ[k] (α →₀ k)} {d' : (β →₀ k) →ₗ[k] (β →₀ k)}
    {f : (α →₀ k) →ₗ[k] (β →₀ k)}
    (hd : ∀ x, d (single x 1) ∈ supported k k {y | N y = N x - e})
    (hd' : ∀ x, d' (single x 1) ∈ supported k k {y | N' y = N' x - e})
    (hf : ∀ x, f (single x 1) ∈ supported k k {y | N' y = N x + c})
    (hcomm : f ∘ₗ d = d' ∘ₗ f)
    (hinj : ∀ a, d a = 0 → f a ∈ LinearMap.range d' → a ∈ LinearMap.range d)
    (hsurj : ∀ b, d' b = 0 → ∃ a, d a = 0 ∧ b - f a ∈ LinearMap.range d') (b : ι) :
    Nonempty (supportedHomology d {x | N x = b} {x | N x = b + e} ≃ₗ[k]
      supportedHomology d' {y | N' y = b + c} {y | N' y = b + c + e}) := by
  have hd₀ : ∀ b v, supportedPart {y | N y = b} (d v) = d (supportedPart {x | N x = b + e} v) :=
    fun b v => by
      simpa using supportedPart_of_homogeneous (N' := N) (c := -e)
        (by simpa [sub_eq_add_neg] using hd) (b + e) v
  have hd₀' : ∀ b v,
      supportedPart {y | N' y = b} (d' v) = d' (supportedPart {x | N' x = b + e} v) := fun b v => by
    simpa using supportedPart_of_homogeneous (N := N') (c := -e)
      (by simpa [sub_eq_add_neg] using hd') (b + e) v
  let g : ↥(LinearMap.ker d ⊓ supported k k {x | N x = b}) →ₗ[k]
      ↥(LinearMap.ker d' ⊓ supported k k {y | N' y = b + c}) :=
    LinearMap.codRestrict _ (f ∘ₗ Submodule.subtype _) fun z =>
      ⟨LinearMap.mem_ker.2 ((LinearMap.congr_fun hcomm z).symm.trans
        ((congrArg f (LinearMap.mem_ker.1 z.2.1)).trans (map_zero f))),
        apply_mem_supported_of_homogeneous hf z.2.2⟩
  let φ : supportedHomology d {x | N x = b} {x | N x = b + e} →ₗ[k]
      supportedHomology d' {y | N' y = b + c} {y | N' y = b + c + e} :=
    Submodule.mapQ _ _ g fun z hz => by
      obtain ⟨u, hu, he⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hz)
      refine Submodule.mem_comap.2 (Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨f u, ?_, ?_⟩))
      · rw [add_right_comm]
        exact apply_mem_supported_of_homogeneous hf hu
      · exact (LinearMap.congr_fun hcomm u).symm.trans (congrArg f he)
  refine ⟨LinearEquiv.ofBijective φ ⟨?_, fun q => ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨w, -, hw⟩ := (supportedHomology_mk_eq_zero (g z)).1 (LinearMap.mem_ker.1 hq)
    obtain ⟨u, hu⟩ := hinj z (LinearMap.mem_ker.1 z.2.1) ⟨w, hw⟩
    exact (Submodule.mem_bot k).2 ((supportedHomology_mk_eq_zero z).2
      ⟨_, supportedPart_mem _ u, by rw [← hd₀, hu, supportedPart_eq_self z.2.2]⟩)
  · obtain ⟨⟨w, hw, hws⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨a, ha, u, hu⟩ := hsurj w (LinearMap.mem_ker.1 hw)
    have hda : d (supportedPart {x | N x = b} a) = 0 := by
      have h := hd₀ (b - e) a
      rw [sub_add_cancel, ha, map_zero] at h
      exact h.symm
    refine ⟨Submodule.Quotient.mk ⟨supportedPart {x | N x = b} a, LinearMap.mem_ker.2 hda,
      supportedPart_mem _ a⟩, (Submodule.Quotient.eq _).2 ?_⟩
    rw [Submodule.mem_comap, Submodule.mem_map]
    refine ⟨-supportedPart {y | N' y = b + c + e} u, neg_mem (supportedPart_mem _ u), ?_⟩
    change d' (-_) = f _ - w
    rw [map_neg, ← hd₀', hu, map_sub, supportedPart_eq_self hws, supportedPart_of_homogeneous hf,
      neg_sub]
    rfl

end FurtherNotions.SignedKnotFloer

end
