import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.ChartChange
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.GluedRun

/-!
# Regular runs under amalgamation and restriction

A mutated vertex of an amalgam carries the coordinate of its class, so a run that is regular on
the classes is regular before gluing; and a run among some of the vertices is regular on them
exactly when it is regular on all.

## Main statements

* `GarsideBaxter.DonaldsonThomas.IsAmalgam.isRegularRun`: from the classes to the parts.
* `GarsideBaxter.DonaldsonThomas.isRegularRun_injective`: restriction.
-/

open Cluster Finset

namespace GarsideBaxter.DonaldsonThomas

variable {I J : Type*} [DecidableEq I] [DecidableEq J] {K : Type*} [Field K]

/-- **A run that is regular on the classes is regular on the parts.** -/
theorem IsAmalgam.isRegularRun [Fintype I] {g : I → J} {U : Set I} {R : Matrix J J ℤ}
    {W : Matrix I I ℤ} {ε : Matrix J J ℤ} (h : IsAmalgam g U R W ε) {r : J → K}
    (hr : ∀ u ∈ U, r (g u) = 1) :
    ∀ {ks : List I}, (∀ k ∈ ks, k ∈ U) → IsCoherentRun g W ks →
      ∀ {x : J → K} {y : I → K}, (∀ a, x a = r a * ∏ i with g i = a, y i) →
        IsRegularRun ε (ks.map g) x → IsRegularRun W ks y := by
  intro ks
  induction ks generalizing W ε with
  | nil => exact fun _ _ _ _ _ _ => trivial
  | cons k ks ih =>
    intro hU hc x y hx hreg
    have hk := hU k List.mem_cons_self
    have e : x (g k) = y k := by
      rw [hx, hr k hk, one_mul, prod_eq_single k (fun i hi hne => absurd
        (h.alone k hk i (mem_filter.1 hi).2) hne) (fun hk' => absurd (by simp) hk')]
    obtain ⟨h0, h1, h2⟩ := hreg
    exact ⟨e ▸ h0, e ▸ h1, ih (h.mutation hk hc.1) (fun l hl => hU l (List.mem_cons_of_mem _ hl))
      hc.2 (h.xMutationValue_eq hk hc.1 hx hr) h2⟩

/-- **Regularity of a run among some of the vertices.** -/
theorem isRegularRun_injective {e : I → J} (he : Function.Injective e) (ks : List I) :
    ∀ {η : Matrix J J ℤ} {ε' : Matrix I I ℤ}, (∀ a b, η (e a) (e b) = ε' a b) →
      ∀ (x : J → K), IsRegularRun η (ks.map e) x ↔ IsRegularRun ε' ks fun a => x (e a) := by
  induction ks with
  | nil => exact fun _ _ => Iff.rfl
  | cons k ks ih =>
    intro η ε' h x
    rw [List.map_cons, IsRegularRun, IsRegularRun,
      ih (ε' := matrixMutation id ε' k) fun a b => by simp [matrixMutation, h, he.eq_iff]]
    have e' : (fun a => xMutationValue η (e k) x (e a)) =
        xMutationValue ε' k fun a => x (e a) := funext fun a => by
      simp [xMutationValue, h, he.eq_iff]
    rw [e']

end GarsideBaxter.DonaldsonThomas
