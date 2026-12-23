/-
The relation between a series of diagrams and a series of words, and its limits.
-/
import Canon.Lemmas.Jacobi.Forest.StarDefs
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Limits of the relation between the Kontsevich integral and the Wirtinger–KZ system

On the Kontsevich side of the comparison of the tree part of the Kontsevich integral of a string
link with its Milnor invariants, the parts `Z d` of the integral and the coefficients `t u` of
the solution of the Wirtinger–KZ system at the bottom end of the `j`-th string satisfy, modulo
the diagrams with a cycle or a connected component with two legs on the extra strand `*`,

`Z_d · τ_j = ∑_{a + b = d + 1} ∑_{|u| = a} t_u • top(u) · Z_b`,

where `τ_j` is the chord from the strand `j` to `*` and `top(u)` the chords from the strands of
the letters of the word `u` to `*`. The relation is first obtained for the integral and the
system cut off near the critical points, and for the diagrams with their isolated chords. This
file passes from there to the relation for the integral itself: the deframing is applied to the
cut-off relation, and the cut-off is removed by a limit of the coefficients.

## Main definitions

* `Kontsevich.Milnor.kzRelation j d Z t`: the difference of the two sides of the relation.

## Main results

* `Kontsevich.Milnor.mem_of_tendsto_dual`: a subspace of a complex vector space contains the
  limit, tested on the linear functionals that vanish on the subspace, of vectors that lie in it.
* `Kontsevich.Milnor.kzRelation_mem_starPart_of_tendsto`: if the relation holds for series of
  diagrams and of words whose coefficients depend on a parameter, then it holds for the images
  of the limit diagrams under a multiplicative linear map, such as the deframing, that fixes the
  chords to `*` and for which the coefficients of the diagrams that it does not kill converge.
-/

open Filter Topology

noncomputable section

namespace Kontsevich

namespace Milnor

/-- A subspace of a complex vector space contains the limits that are tested on linear
functionals: if the vectors `X a` eventually lie in the subspace `N` and, for every linear
functional `ℓ` that vanishes on `N`, the numbers `ℓ (X a)` converge to `ℓ X₀`, then `X₀` lies in
`N`. -/
theorem mem_of_tendsto_dual {V : Type*} [AddCommGroup V] [Module ℂ V] {N : Submodule ℂ V}
    {α : Type*} {l : Filter α} [l.NeBot] {X : α → V} {X₀ : V} (hX : ∀ᶠ a in l, X a ∈ N)
    (hlim : ∀ ℓ : V →ₗ[ℂ] ℂ, N ≤ LinearMap.ker ℓ → Tendsto (fun a => ℓ (X a)) l (𝓝 (ℓ X₀))) :
    X₀ ∈ N := by
  by_contra h
  obtain ⟨ℓ, hℓ, hN⟩ := Submodule.exists_le_ker_of_notMem h
  have h0 : Tendsto (fun a => ℓ (X a)) l (𝓝 0) :=
    tendsto_const_nhds.congr' (hX.mono fun a ha => (LinearMap.mem_ker.1 (hN ha)).symm)
  exact hℓ (tendsto_nhds_unique (hlim ℓ hN) h0)

open Jacobi Jacobi.Forest Jacobi.TangleSpace

variable {m : ℕ}

/-- The difference of the two sides of the relation between a series `Z` of diagrams on `m`
strands and a series `t` of words in `m` letters, in degree `d` and for the strand `j`: the
stacking of `Z d` on the chord from the strand `j` to the extra strand `*`, minus the sum, over
the words `u` of length `a` with `a + b = d + 1`, of `t u` times the stacking of the chords of `u`
on `Z b`. -/
def kzRelation (j : Fin m) (d : ℕ) (Z : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval))
    (t : List (Fin m) → ℂ) : TangleSpace ℂ (starKinds m) :=
  stack ℂ (starKinds m) (starKinds_free m) (emb ℂ m (Z d)) (strutClass ℂ m j) -
    ∑ ab ∈ Finset.antidiagonal (d + 1), ∑ v : Fin ab.1 → Fin m,
      t (List.ofFn v) • stack ℂ (starKinds m) (starKinds_free m)
        (of ℂ (starKinds m) (topDiagram (List.ofFn v))) (emb ℂ m (Z ab.2))

/-- A linear map `Ps` of the space of diagrams on the strands and `*` that is multiplicative for
the stacking, restricts to the map `P` on the diagrams on the strands, and fixes the chords to
`*`, carries the relation of a series `Z` to the relation of the series `P ∘ Z`. -/
theorem map_kzRelation
    {Ps : TangleSpace ℂ (starKinds m) →ₗ[ℂ] TangleSpace ℂ (starKinds m)}
    {P : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) →ₗ[ℂ]
      TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)}
    (hmul : ∀ x y, Ps (stack ℂ (starKinds m) (starKinds_free m) x y) =
      stack ℂ (starKinds m) (starKinds_free m) (Ps x) (Ps y))
    (hemb : ∀ x, Ps (emb ℂ m x) = emb ℂ m (P x))
    (hstrut : ∀ j, Ps (strutClass ℂ m j) = strutClass ℂ m j)
    (htop : ∀ u, Ps (of ℂ (starKinds m) (topDiagram u)) = of ℂ (starKinds m) (topDiagram u))
    (j : Fin m) (d : ℕ) (Z : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval))
    (t : List (Fin m) → ℂ) :
    Ps (kzRelation j d Z t) = kzRelation j d (fun d => P (Z d)) t := by
  simp only [kzRelation, map_sub, map_sum, map_smul, hmul, hemb, hstrut, htop]

/-- The relation depends continuously, when tested on a linear functional, on the coefficients
of a series of finite combinations of fixed diagrams and on the coefficients of the series of
words. -/
theorem tendsto_kzRelation {α : Type*} {l : Filter α} {ι : ℕ → Type*} [∀ d, Fintype (ι d)]
    (y : ∀ d, ι d → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval))
    {c : α → ∀ d, ι d → ℂ} {c₀ : ∀ d, ι d → ℂ}
    (hc : ∀ d i, Tendsto (fun a => c a d i) l (𝓝 (c₀ d i)))
    {t : α → List (Fin m) → ℂ} {t₀ : List (Fin m) → ℂ}
    (ht : ∀ u, Tendsto (fun a => t a u) l (𝓝 (t₀ u))) (j : Fin m) (d : ℕ)
    (ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ) :
    Tendsto (fun a => ℓ (kzRelation j d (fun d => ∑ i, c a d i • y d i) (t a))) l
      (𝓝 (ℓ (kzRelation j d (fun d => ∑ i, c₀ d i • y d i) t₀))) := by
  simp only [kzRelation, map_sub, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]
  refine Tendsto.sub (tendsto_finsetSum _ fun i _ => (hc d i).mul_const _)
    (tendsto_finsetSum _ fun ab _ => tendsto_finsetSum _ fun v _ => (ht _).mul
      (tendsto_finsetSum _ fun i _ => (hc ab.2 i).mul_const _))

/-- **The relation passes to the limit.**  Let the relation hold, modulo the diagrams with a
cycle or a component with two legs on `*`, eventually along a filter, for the series of the
combinations `∑ i, c a d i • x d i` of fixed diagrams and the series `t a` of words. Let `Ps` be
a linear map of the space of diagrams on the strands and `*` that is multiplicative for the
stacking, restricts to the map `P` on the diagrams on the strands, fixes the chords to `*` and
preserves the diagrams with a cycle or a component with two legs on `*`. If the coefficients
`t a u` converge to `t₀ u`, and the coefficients `c a d i` of the diagrams `x d i` that `P` does
not kill converge to `c₀ d i`, then the relation holds for the series of the combinations
`∑ i, c₀ d i • P (x d i)` and the series `t₀`. -/
theorem kzRelation_mem_starPart_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {Ps : TangleSpace ℂ (starKinds m) →ₗ[ℂ] TangleSpace ℂ (starKinds m)}
    {P : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) →ₗ[ℂ]
      TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)}
    (hmul : ∀ x y, Ps (stack ℂ (starKinds m) (starKinds_free m) x y) =
      stack ℂ (starKinds m) (starKinds_free m) (Ps x) (Ps y))
    (hemb : ∀ x, Ps (emb ℂ m x) = emb ℂ m (P x))
    (hstrut : ∀ j, Ps (strutClass ℂ m j) = strutClass ℂ m j)
    (htop : ∀ u, Ps (of ℂ (starKinds m) (topDiagram u)) = of ℂ (starKinds m) (topDiagram u))
    (hK : ∀ x ∈ starPart ℂ (starKinds m), Ps x ∈ starPart ℂ (starKinds m))
    {ι : ℕ → Type*} [∀ d, Fintype (ι d)]
    (x : ∀ d, ι d → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval))
    {c : α → ∀ d, ι d → ℂ} {c₀ : ∀ d, ι d → ℂ}
    (hc : ∀ d i, P (x d i) ≠ 0 → Tendsto (fun a => c a d i) l (𝓝 (c₀ d i)))
    {t : α → List (Fin m) → ℂ} {t₀ : List (Fin m) → ℂ}
    (ht : ∀ u, Tendsto (fun a => t a u) l (𝓝 (t₀ u))) (j : Fin m) (d : ℕ)
    (h : ∀ᶠ a in l, kzRelation j d (fun d => ∑ i, c a d i • x d i) (t a) ∈
      starPart ℂ (starKinds m)) :
    kzRelation j d (fun d => ∑ i, c₀ d i • P (x d i)) t₀ ∈ starPart ℂ (starKinds m) := by
  classical
  -- the coefficients of the diagrams killed by `P` are replaced by their limits
  set c' : α → ∀ d, ι d → ℂ := fun a d i => if P (x d i) = 0 then c₀ d i else c a d i with hc'
  have hsum : ∀ a d, P (∑ i, c a d i • x d i) = ∑ i, c' a d i • P (x d i) := by
    intro a d
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hc']
    by_cases hi : P (x d i) = 0
    · rw [hi, smul_zero, smul_zero]
    · simp only [if_neg hi]
  have htend : ∀ d i, Tendsto (fun a => c' a d i) l (𝓝 (c₀ d i)) := by
    intro d i
    by_cases hi : P (x d i) = 0
    · simp only [hc', if_pos hi]
      exact tendsto_const_nhds
    · simp only [hc', if_neg hi]
      exact hc d i hi
  refine mem_of_tendsto_dual (X := fun a => kzRelation j d
    (fun d => ∑ i, c' a d i • P (x d i)) (t a)) (h.mono fun a ha => ?_)
    fun ℓ _ => tendsto_kzRelation (fun d i => P (x d i)) htend ht j d ℓ
  have h1 := hK _ ha
  rw [map_kzRelation hmul hemb hstrut htop] at h1
  simpa only [hsum] using h1

end Milnor

end Kontsevich

end
