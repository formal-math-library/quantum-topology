/-
Lemmas only: cohomology of a complex of free modules determines its homology.
-/
import Canon.Lemmas.Grid.TileSurface.SupportedHomology
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.SupportedExtension

/-!
# Homology and cohomology of free complexes

Two complexes of free modules of finite rank over a principal ideal domain whose transposed
complexes have isomorphic homology in every degree have isomorphic homology in every degree: the
maps between the transposed complexes that are inverse up to homotopy turn into such maps between
the complexes.

## Main results

* `FurtherNotions.SignedKnotFloer.nonempty_supportedHomology_linearEquiv_of_transpose`.
-/

open Function Grid Finsupp

noncomputable section

namespace FurtherNotions.SignedKnotFloer

variable {ι k α β : Type*} [AddCommGroup ι] [CommRing k] [Fintype α] [Fintype β] {e : ι}

/-- The sum of the products of the coefficients of two vectors. -/
def pairing (v w : α →₀ k) : k := ∑ x, v x * w x

theorem pairing_single (x : α) (w : α →₀ k) : pairing (single x 1) w = w x := by
  classical
  simp [pairing, single_apply]

theorem pairing_comm (v w : α →₀ k) : pairing v w = pairing w v :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem pairing_add (v w w' : α →₀ k) : pairing v (w + w') = pairing v w + pairing v w' := by
  simp [pairing, mul_add, Finset.sum_add_distrib]

theorem add_pairing (v v' w : α →₀ k) : pairing (v + v') w = pairing v w + pairing v' w := by
  simp [pairing, add_mul, Finset.sum_add_distrib]

theorem pairing_sub (v w w' : α →₀ k) : pairing v (w - w') = pairing v w - pairing v w' := by
  simp [pairing, mul_sub, Finset.sum_sub_distrib]

theorem sub_pairing (v v' w : α →₀ k) : pairing (v - v') w = pairing v w - pairing v' w := by
  simp [pairing, sub_mul, Finset.sum_sub_distrib]

theorem smul_pairing (c : k) (v w : α →₀ k) : pairing (c • v) w = c * pairing v w := by
  simp [pairing, Finset.mul_sum, mul_assoc]

theorem pairing_smul (c : k) (v w : α →₀ k) : pairing v (c • w) = c * pairing v w := by
  rw [pairing_comm, smul_pairing, pairing_comm]

/-- Vectors on a set are equal when they have equal pairings with all vectors on it. -/
theorem eq_of_pairing_eq {s : Set α} {u u' : ↥(supported k k s)}
    (h : ∀ v : ↥(supported k k s), pairing (v : α →₀ k) u = pairing (v : α →₀ k) u') : u = u' := by
  refine Subtype.ext (Finsupp.ext fun x => ?_)
  by_cases hx : x ∈ s
  · have := h ⟨single x 1, single_mem_supported k 1 hx⟩
    rwa [pairing_single, pairing_single] at this
  · rw [(mem_supported' k _).1 u.2 x hx, (mem_supported' k _).1 u'.2 x hx]

open Classical in
/-- The transposed map of a map between the vectors on two sets. -/
def transposed {s : Set α} {t : Set β} (f : ↥(supported k k s) →ₗ[k] ↥(supported k k t)) :
    ↥(supported k k t) →ₗ[k] ↥(supported k k s) where
  toFun w := ⟨equivFunOnFinite.symm fun x =>
    pairing (f (restrictDom k k s (single x 1)) : β →₀ k) w, (mem_supported' k _).2 fun x hx => by
      have h : restrictDom k k s (single x (1 : k)) = 0 := Subtype.ext <|
        supportedPart_eq_zero (s := s) (t := {x}) (Set.disjoint_singleton_right.2 hx)
          (single_mem_supported k _ rfl)
      simp [h, pairing]⟩
  map_add' w w' := Subtype.ext <| Finsupp.ext fun x => by simp [pairing_add]
  map_smul' c w := Subtype.ext <| Finsupp.ext fun x => by simp [pairing_smul]

/-- The transposed map is adjoint to the map. -/
theorem pairing_transposed {s : Set α} {t : Set β}
    (f : ↥(supported k k s) →ₗ[k] ↥(supported k k t)) (v : ↥(supported k k s))
    (w : ↥(supported k k t)) :
    pairing (v : α →₀ k) (transposed f w) = pairing (f v : β →₀ k) w := by
  classical
  have hv : ∀ v : α →₀ k, pairing v (transposed f w : α →₀ k) =
      pairing (f (restrictDom k k s v) : β →₀ k) w := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp [pairing]
    | add p q hp hq =>
      rw [add_pairing, hp, hq, map_add, map_add, Submodule.coe_add, add_pairing]
    | single x a =>
      rw [show single x a = a • single x (1 : k) by simp, smul_pairing, pairing_single, map_smul,
        map_smul, Submodule.coe_smul, smul_pairing]
      rfl
  have h := hv v
  rwa [show restrictDom k k s (v : α →₀ k) = v from Subtype.ext (supportedPart_eq_self v.2)] at h

/-- Transposed entries belong to adjoint maps. -/
theorem pairing_apply_of_transpose {d δ : (α →₀ k) →ₗ[k] (α →₀ k)}
    (h : ∀ x y, δ (single x 1) y = d (single y 1) x) (v w : α →₀ k) :
    pairing (δ v) w = pairing v (d w) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [pairing]
  | add p q hp hq => rw [map_add, add_pairing, add_pairing, hp, hq]
  | single x a =>
    rw [show single x a = a • single x (1 : k) by simp, map_smul, smul_pairing, smul_pairing,
      pairing_single]
    refine congrArg (a * ·) ?_
    induction w using Finsupp.induction_linear with
    | zero => simp [pairing]
    | add p q hp hq => rw [pairing_add, hp, hq, map_add, Finsupp.add_apply]
    | single y b =>
      rw [show single y b = b • single y (1 : k) by simp, map_smul, pairing_smul, pairing_comm,
        pairing_single, h]
      rfl

variable {T : ι → Set α} {T' : ι → Set β} {d δ : (α →₀ k) →ₗ[k] (α →₀ k)}
  {d' δ' : (β →₀ k) →ₗ[k] (β →₀ k)}

/-- Transposed maps commute with the transposed differentials. -/
theorem transposed_comm (hδ : ∀ x y, δ (single x 1) y = d (single y 1) x)
    (hδ' : ∀ x y, δ' (single x 1) y = d' (single y 1) x)
    (hdδ : IsComplex δ (fun m => supported k k (T m)) (-e))
    (hd : IsComplex d (fun m => supported k k (T m)) e)
    (f : ∀ m, ↥(supported k k (T m)) →ₗ[k] ↥(supported k k (T' m)))
    (hf : ∀ m m', m = m' + -e → ∀ (v : ↥(supported k k (T m))) (u : ↥(supported k k (T m'))),
      (u : α →₀ k) = δ v → (f m' u : β →₀ k) = δ' (f m v)) (m m' : ι) (hm : m = m' + e)
    (w : ↥(supported k k (T' m))) (u : ↥(supported k k (T' m'))) (hu : (u : β →₀ k) = d' w) :
    (transposed (f m') u : α →₀ k) = d (transposed (f m) w) := by
  refine congrArg Subtype.val (eq_of_pairing_eq (u := transposed (f m') u)
    (u' := ⟨d (transposed (f m) w), hd.map_mem m m' hm _ (Subtype.property _)⟩) fun v => ?_)
  have hm' : m' = m + -e := by rw [hm, add_neg_cancel_right]
  rw [pairing_transposed, hu, ← pairing_apply_of_transpose hδ',
    ← hf m' m hm' v ⟨δ v, hdδ.map_mem m' m hm' v v.2⟩ rfl, ← pairing_transposed]
  exact pairing_apply_of_transpose hδ _ _

/-- The transposed homotopy. -/
def transposedHomotopy (h : ∀ m, ↥(supported k k (T m)) →ₗ[k] ↥(supported k k (T (m + -e))))
    (m : ι) : ↥(supported k k (T m)) →ₗ[k] ↥(supported k k (T (m + e))) :=
  transposed (h (m + e)) ∘ₗ Submodule.inclusion
    (le_of_eq (congrArg (fun m => supported k k (T m)) (add_neg_cancel_right m e).symm))

/-- The transposed homotopy is adjoint to the homotopy. -/
theorem pairing_transposedHomotopy
    (h : ∀ m, ↥(supported k k (T m)) →ₗ[k] ↥(supported k k (T (m + -e)))) (m : ι)
    (v : ↥(supported k k (T m))) (w : ↥(supported k k (T (m + e)))) :
    pairing (w : α →₀ k) (transposedHomotopy h m v) = pairing (h (m + e) w : α →₀ k) v :=
  pairing_transposed (h (m + e)) w (Submodule.inclusion _ v)

/-- Maps that are inverse up to homotopy turn into such maps. -/
theorem sub_transposed_transposed (hδ : ∀ x y, δ (single x 1) y = d (single y 1) x)
    (hdδ : IsComplex δ (fun m => supported k k (T m)) (-e))
    (hd : IsComplex d (fun m => supported k k (T m)) e)
    (f : ∀ m, ↥(supported k k (T m)) →ₗ[k] ↥(supported k k (T' m)))
    (g : ∀ m, ↥(supported k k (T' m)) →ₗ[k] ↥(supported k k (T m)))
    (h : ∀ m, ↥(supported k k (T m)) →ₗ[k] ↥(supported k k (T (m + -e))))
    (hf : ∀ m m', m = m' + -e → ∀ (v : ↥(supported k k (T m))) (u : ↥(supported k k (T m'))),
      (u : α →₀ k) = δ v → (v : α →₀ k) - g m (f m v) = δ (h m v) + h m' u) (m m' : ι)
    (hm : m = m' + e) (v : ↥(supported k k (T m))) (u : ↥(supported k k (T m')))
    (hu : (u : α →₀ k) = d v) :
    (v : α →₀ k) - transposed (f m) (transposed (g m) v) =
      d (transposedHomotopy h m v) + transposedHomotopy h m' u := by
  subst hm
  refine congrArg Subtype.val (eq_of_pairing_eq
    (u := v - transposed (f (m' + e)) (transposed (g (m' + e)) v))
    (u' := ⟨d (transposedHomotopy h (m' + e) v), hd.map_mem _ _ rfl _ (Subtype.property _)⟩ +
      transposedHomotopy h m' u) fun w => ?_)
  have hw : δ w ∈ supported k k (T (m' + e + e)) :=
    hdδ.map_mem _ _ (add_neg_cancel_right _ _).symm w w.2
  have h₁ := hf (m' + e) (m' + e + e) (add_neg_cancel_right _ _).symm w ⟨δ w, hw⟩ rfl
  rw [Submodule.coe_sub, Submodule.coe_add, pairing_sub, pairing_transposed, pairing_transposed,
    ← sub_pairing, h₁, add_pairing, pairing_add, pairing_apply_of_transpose hδ, ← hu, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← pairing_apply_of_transpose hδ]
    exact (pairing_transposedHomotopy h (m' + e) v ⟨δ w, hw⟩).symm
  · exact (pairing_transposedHomotopy h m' u w).symm

/-- **Isomorphic cohomology gives isomorphic homology**, for complexes of free modules of finite
rank over a principal ideal domain. -/
theorem nonempty_supportedHomology_linearEquiv_of_transpose [IsDomain k] [IsPrincipalIdealRing k]
    (hδ : ∀ x y, δ (single x 1) y = d (single y 1) x)
    (hδ' : ∀ x y, δ' (single x 1) y = d' (single y 1) x)
    (hdδ : IsComplex δ (fun m => supported k k (T m)) (-e))
    (hdδ' : IsComplex δ' (fun m => supported k k (T' m)) (-e))
    (hd : IsComplex d (fun m => supported k k (T m)) e)
    (hd' : IsComplex d' (fun m => supported k k (T' m)) e)
    (h : ∀ m, Nonempty (supportedHomology δ (T m) (T (m + -e)) ≃ₗ[k]
      supportedHomology δ' (T' m) (T' (m + -e)))) (m : ι) :
    Nonempty (supportedHomology d (T m) (T (m + e)) ≃ₗ[k]
      supportedHomology d' (T' m) (T' (m + e))) := by
  obtain ⟨E⟩ := nonempty_equivalence hdδ hdδ'
    (fun m => free_and_finite_supported (Set.toFinite (T m)))
    (fun m => free_and_finite_supported (Set.toFinite (T' m))) h
  exact Equivalence.nonempty_linearEquiv (d := d) (d' := d') (A := fun m => supported k k (T m))
    (A' := fun m => supported k k (T' m)) (e := e) {
      toMap := fun m => transposed (E.invMap m)
      invMap := fun m => transposed (E.toMap m)
      htpy := transposedHomotopy E.htpy
      htpy' := transposedHomotopy E.htpy'
      comm := transposed_comm hδ' hδ hdδ' hd' E.invMap E.comm'
      comm' := transposed_comm hδ hδ' hdδ hd E.toMap E.comm
      sub_eq := sub_transposed_transposed hδ hdδ hd E.toMap E.invMap E.htpy E.sub_eq
      sub_eq' := sub_transposed_transposed hδ' hdδ' hd' E.invMap E.toMap E.htpy' E.sub_eq' } m

end FurtherNotions.SignedKnotFloer

end
