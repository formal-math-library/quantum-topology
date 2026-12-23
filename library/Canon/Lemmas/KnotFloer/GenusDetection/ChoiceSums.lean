/-
Signed sums over the generators of a diagram as signed sums over choices of crossings.
-/
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.HeegaardFloer.ClassMaslov
import Mathlib.Data.Fintype.BigOperators

/-!
# Generators as choices of crossings

A generator of a pointed diagram is a permutation `π` and, on every upper circle `b`, a crossing
with the lower circle `π b`.  Its sign is the sign of `π` times the signs of the crossings.  So a
signed sum over the generators of a sum of weights of their points is the sum over the
permutations and the choices of crossings that expands a determinant.

## Main results

* `FloerAnalysis.Grid.exists_crossingSign`: the sign of a crossing depends on its point only.
* `FloerAnalysis.Grid.sum_cornerSign_mul_eq_sum_choices`: the comparison of the sums.
-/

open Set HeegaardFloer
open HeegaardFloer.ClassMaslov (cornerSign lineSign)

noncomputable section

namespace FloerAnalysis.Grid

variable (D : PointedDiagram)

/-- The sign of a crossing of a lower with an upper circle depends only on the point. -/
theorem exists_crossingSign :
    ∃ sgn : D.Surface → ℤˣ, ∀ a b s t, D.lower a s = D.upper b t →
      sgn (D.lower a s) = lineSign (velocity (D.lower a) s) (velocity (D.upper b) t) := by
  classical
  refine ⟨fun p => if h : ∃ a b s t, D.lower a s = p ∧ D.upper b t = p then
    lineSign (velocity (D.lower h.choose) h.choose_spec.choose_spec.choose)
      (velocity (D.upper h.choose_spec.choose) h.choose_spec.choose_spec.choose_spec.choose)
    else 1, fun a b s t hst => ?_⟩
  have h : ∃ a' b' s' t', D.lower a' s' = D.lower a s ∧ D.upper b' t' = D.lower a s :=
    ⟨a, b, s, t, rfl, hst.symm⟩
  obtain ⟨hl, hu⟩ := h.choose_spec.choose_spec.choose_spec.choose_spec
  simp only [dif_pos h]
  have ha : h.choose = a := by
    by_contra hne
    exact Set.disjoint_left.1 (D.isCurveFamily_lower.disjoint hne) ⟨_, hl⟩ ⟨s, rfl⟩
  have hb : h.choose_spec.choose = b := by
    by_contra hne
    exact Set.disjoint_left.1 (D.isCurveFamily_upper.disjoint hne) ⟨_, hu⟩ ⟨t, hst.symm⟩
  generalize h.choose_spec.choose_spec.choose_spec.choose = t' at hu ⊢
  generalize h.choose_spec.choose_spec.choose = s' at hl ⊢
  generalize h.choose_spec.choose = b' at hb hu ⊢
  generalize h.choose = a' at ha hl ⊢
  subst ha hb
  obtain rfl : s' = s := D.isCurveFamily_lower.injective _ hl
  obtain rfl : t' = t := D.isCurveFamily_upper.injective _ (hu.trans hst)
  rfl

variable {D}

/-- **Signed sums over the generators as sums over choices of crossings.** -/
theorem sum_cornerSign_mul_eq_sum_choices {R : Type*} [CommRing R] [Fintype D.Generator]
    [DecidableEq D.Surface] {σ τ : D.Generator → Fin D.d → Circle}
    {ρ : D.Generator → Equiv.Perm (Fin D.d)}
    (hσ : ∀ x, SymmetricProductSpace.mk (fun j => D.lower j (σ x j)) =
      (x : SymmetricProductSpace D.Surface D.d))
    (hρ : ∀ x, (fun j => D.upper j (τ x j)) = (fun j => D.lower j (σ x j)) ∘ ρ x)
    {C : Fin D.d → Fin D.d → Finset D.Surface}
    (hC : ∀ a b p, p ∈ C a b ↔ p ∈ range (D.lower a) ∧ p ∈ range (D.upper b))
    {sgn : D.Surface → ℤˣ}
    (hsgn : ∀ a b s t, D.lower a s = D.upper b t →
      sgn (D.lower a s) = lineSign (velocity (D.lower a) s) (velocity (D.upper b) t))
    (F : (Fin D.d → D.Surface) → R) :
    ∑ x, ((cornerSign D.lower D.upper (σ x) (τ x) (ρ x) : ℤ) : R) *
        F (fun b => D.upper b (τ x b)) =
      ∑ π : Equiv.Perm (Fin D.d), Equiv.Perm.sign π •
        ∑ q ∈ Fintype.piFinset fun b => C (π b) b, (∏ b, ((sgn (q b) : ℤ) : R)) * F q := by
  classical
  have hpt : ∀ x b, D.lower (ρ x b) (σ x (ρ x b)) = D.upper b (τ x b) := fun x b =>
    (congrFun (hρ x) b).symm
  simp only [Finset.smul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨ρ x, fun b => D.upper b (τ x b)⟩) (fun x _ => ?_)
    (fun x _ y _ hxy => ?_) (fun w hw => ?_) fun x _ => ?_
  · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Fintype.mem_piFinset, hC]
    exact fun b => ⟨⟨_, hpt x b⟩, _, rfl⟩
  · obtain ⟨-, hτ⟩ := Sigma.mk.inj_iff.1 hxy
    refine Subtype.ext ?_
    rw [← hσ x, ← hσ y]
    calc SymmetricProductSpace.mk (fun j => D.lower j (σ x j))
        = SymmetricProductSpace.mk (fun j => D.upper j (τ x j)) :=
          (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨ρ x, hρ x⟩
      _ = SymmetricProductSpace.mk (fun j => D.upper j (τ y j)) := by rw [eq_of_heq hτ]
      _ = SymmetricProductSpace.mk (fun j => D.lower j (σ y j)) :=
          ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨ρ y, hρ y⟩).symm
  · obtain ⟨π, q⟩ := w
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Fintype.mem_piFinset, hC] at hw
    choose s hs t ht using fun b => show ∃ s, D.lower (π b) s = q b ∧ ∃ t, D.upper b t = q b from
      let ⟨⟨s, hs⟩, t, ht⟩ := hw b
      ⟨s, hs, t, ht⟩
    have hx : SymmetricProductSpace.mk q ∈
        torus (range ∘ D.lower) ∩ torus (range ∘ D.upper) := by
      refine ⟨⟨fun j => q (π.symm j), fun j => ?_, ?_⟩, ⟨q, fun b => ⟨t b, ht b⟩, rfl⟩⟩
      · exact ⟨s (π.symm j), by simpa using hs (π.symm j)⟩
      · exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨π, by funext b; simp⟩
    refine ⟨⟨_, hx⟩, Finset.mem_univ _, ?_⟩
    set x : D.Generator := ⟨_, hx⟩ with hxdef
    have hup : (fun b => D.upper b (τ x b)) = q :=
      MaslovUnique.eq_of_forall_mem (fun p p' h => (SymmetricProductSpace.mk_eq_mk_iff p p').1 h)
        (c := fun b => range (D.upper b)) D.isCurveFamily_upper.disjoint
        (fun b => ⟨t b, ht b⟩) (fun b => mem_range_self _)
        ((((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨ρ x, hρ x⟩).symm.trans (hσ x)).symm)
    have hπ : ρ x = π := Equiv.ext fun b => by
      by_contra hne
      refine Set.disjoint_left.1 (D.isCurveFamily_lower.disjoint hne)
        ⟨_, hpt x b⟩ ⟨s b, ?_⟩
      rw [hs b, ← congrFun hup b]
    rw [hπ, hup]
  · simp only [cornerSign]
    rw [← Equiv.prod_comp (ρ x)]
    simp only [Equiv.symm_apply_apply]
    rw [Units.val_mul, Int.cast_mul, Units.smul_def, zsmul_eq_mul, mul_assoc, Units.coe_prod,
      Int.cast_prod]
    congr 1
    congr 1
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [← hpt x b, hsgn _ b _ _ (hpt x b)]

end FloerAnalysis.Grid

end
