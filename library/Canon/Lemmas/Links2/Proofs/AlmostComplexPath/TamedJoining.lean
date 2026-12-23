/-
Tamed homotopies of paths of almost complex structures: the proofs and the official notion.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.TimeFamily
import Canon.Lemmas.Links2.Proofs.AlmostComplexPath.Homotopy
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.TamingForm

/-!
# Tamed homotopies of paths of almost complex structures

On the orientations of moduli spaces the proofs use families of paths `K t`, constant for
`|t| ≥ T`, all of which are tamed: at every point of the manifold one linear symplectic form tames
all the members of the path.  They are the official homotopies of paths whose members are tamed.

## Main statements

* `Published2.Links.AlmostComplexPath.isTamedPath_iff`: tamed paths in terms of the official linear
  symplectic forms.
* `Published2.Links.AlmostComplexPath.isTamedJoining_iff`: the families of the proofs are homotopies
  of tamed paths.
* `Published2.Links.AlmostComplexPath.exists_isTamedJoining_iff`: up to the values for `s` outside
  the interval from zero to one every official homotopy of tamed paths is one of the proofs.
-/

open FloerAnalysis FloerAnalysis.Orientation FloerAnalysis.Continuation HeegaardFloer Set
open scoped Manifold ContDiff

namespace Published2.Links.AlmostComplexPath

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}

/-- A path of almost complex structures is tamed in the sense of the proofs exactly when every point
has a linear symplectic form on its tangent space, compatible with multiplication by `i` in the
preferred chart, that tames all the structures of the path and vanishes on the tangent vectors of
each of the two subsets. -/
theorem isTamedPath_iff {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} :
    IsTamedPath Tα Tβ J ↔ IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J ∧
      ∀ x : X, ∃ β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ,
        LinearSymplectic.IsCompatible β.toBilinForm
            (FloerAnalysis.Scaling.mulI (Fin d → ℂ)).toLinearMap ∧
          (∀ s ∈ Icc (0 : ℝ) 1,
            LinearSymplectic.IsTamed β.toBilinForm (GLUB.flatPath J s x).toLinearMap) ∧
          (x ∈ Tα → ∀ v ∈ tangentVectors Tα x, ∀ w ∈ tangentVectors Tα x, β v w = 0) ∧
          (x ∈ Tβ → ∀ v ∈ tangentVectors Tβ x, ∀ w ∈ tangentVectors Tβ x, β v w = 0) := by
  refine and_congr_right fun hJ => forall_congr' fun x => exists_congr fun β => ?_
  rw [← TamingForm.isTamingForm_iff]
  refine and_congr_right fun hβ => and_congr_left fun _ => forall₂_congr fun s hs => ?_
  have h : GLUB.flatPath J s x ∘L GLUB.flatPath J s x = -ContinuousLinearMap.id ℝ (Fin d → ℂ) :=
    ContinuousLinearMap.ext fun v => hJ.1 s hs x v
  exact ⟨fun hp => (TamingForm.isTamedBy_iff.1 ⟨hβ, h, hp⟩).2,
    fun ht => (TamingForm.isTamedBy_iff.2 ⟨hβ, ht⟩).pos⟩

/-- A family of paths is a tamed joining in the sense of the proofs exactly when all its paths are
tamed, it is an official homotopy between its paths at the times `-T` and `T`, and it does not
change beyond these times also for `s` outside the interval from zero to one. -/
theorem isTamedJoining_iff {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ} :
    IsTamedJoining Tα Tβ K T ↔ (∀ t, IsTamedPath Tα Tβ (K t)) ∧
      AlmostComplexPath.IsHomotopy T (K (-T)) (K T) (fun s t => K t s) ∧
        ∀ s ∉ Icc (0 : ℝ) 1, ∀ t, (t ≤ -T → K t s = K (-T) s) ∧ (T ≤ t → K t s = K T s) := by
  rw [← isPathJoining_iff]
  exact ⟨fun h => ⟨h.tamed, fun t => (h.tamed t).1, h.eq_bot, h.eq_top, h.contDiffOn⟩,
    fun h => ⟨h.1, h.2.eq_bot, h.2.eq_top, h.2.contDiffOn⟩⟩

/-- Whether a path is tamed depends on its structures for `s` between zero and one only. -/
theorem isTamedPath_congr {J J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : IsTamedPath Tα Tβ J)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, J' s = J s) : IsTamedPath Tα Tβ J' := by
  refine ⟨⟨fun s hs => h s hs ▸ hJ.1.1 s hs, hJ.1.2.congr fun a ha => by rw [h a.1 ha.1]⟩,
    fun x => ?_⟩
  obtain ⟨β, hβ, hpos, hα⟩ := hJ.2 x
  refine ⟨β, hβ, fun s hs => ?_, hα⟩
  have h' : GLUB.flatPath J' s x = GLUB.flatPath J s x := congrFun (h s hs) x
  rw [h']
  exact hpos s hs

/-- **Every official homotopy of tamed paths comes from the proofs.**  For a positive time `T`, a
family of paths is an official homotopy from `J₀` to `J₁` all of whose paths are tamed exactly when
it agrees, for `s` between zero and one, with a tamed joining that is equal to `J₀` at the time `-T`
and to `J₁` at the time `T`. -/
theorem exists_isTamedJoining_iff {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ} (hT : 0 < T)
    {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} :
    ((∀ t, IsTamedPath Tα Tβ (K t)) ∧ AlmostComplexPath.IsHomotopy T J₀ J₁ (fun s t => K t s)) ↔
      ∃ K', IsTamedJoining Tα Tβ K' T ∧ K' (-T) = J₀ ∧ K' T = J₁ ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, K' t s = K t s := by
  rw [isHomotopy_iff_exists_isPathJoining hT]
  constructor
  · rintro ⟨ht, K', h, hK⟩
    exact ⟨K', ⟨fun t => isTamedPath_congr (ht t) fun s hs => hK s hs t,
      fun t h' => (h.eq_bot t h').trans (h.eq_bot _ le_rfl).symm,
      fun t h' => (h.eq_top t h').trans (h.eq_top _ le_rfl).symm, h.contDiffOn⟩,
      h.eq_bot _ le_rfl, h.eq_top _ le_rfl, hK⟩
  · rintro ⟨K', h, rfl, rfl, hK⟩
    exact ⟨fun t => isTamedPath_congr (h.tamed t) fun s hs => (hK s hs t).symm, K',
      ⟨fun t => (h.tamed t).1, h.eq_bot, h.eq_top, h.contDiffOn⟩, hK⟩

end Published2.Links.AlmostComplexPath
