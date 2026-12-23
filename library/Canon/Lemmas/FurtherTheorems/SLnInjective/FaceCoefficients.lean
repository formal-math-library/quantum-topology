/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.Counting
import Canon.Lemmas.FurtherTheorems.SLnInjective.LeadingMonomial
import Canon.Lemmas.QuantumTrace.SLn.FaceTorus

/-!
# Coefficients of products over the faces

In the torus of the faces a product of values on different faces has as coefficients the products
of the coefficients of the factors.  So products of linearly independent families of values are
linearly independent.

## Main results

* `FurtherTheorems.SLnInjective.repr_noncommProd`: the coefficients of a product over the faces.
* `FurtherTheorems.SLnInjective.linearIndependent_noncommProd`: independence of the products.
-/

open Set Skein Surface SLnTriangle

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {n : ℕ} {F : Type*} [Fintype F] {R : Type*} [CommRing R] {w : Rˣ} {D : Type*}
  [TopologicalSpace D] (τ : IdealTriangulation D Unit (Fin 3))

/-- The exponent of the triangle that an exponent of the faces has on the face `f`. -/
def onFace (x : F × SmallVertex n → ℤ) (f : F) : τ.smallVertices n → ℤ := fun v =>
  x (f, (Function.surjInv (smallVertex_surjective (n := n) τ) v).2)

/-- The exponent of the faces without its part on the face `f`. -/
def offFace (x : F × SmallVertex n → ℤ) (f : F) : F × SmallVertex n → ℤ :=
  open Classical in fun p => if p.1 = f then 0 else x p

omit [Fintype F] in
/-- The part on a face at a small vertex. -/
theorem onFace_smallVertex (hτ : Function.Injective (τ.side ())) (x : F × SmallVertex n → ℤ)
    (f : F) (b : SmallVertex n) : onFace τ x f (τ.smallVertex () b) = x (f, b) := by
  have h := Function.surjInv_eq (smallVertex_surjective (n := n) τ) (τ.smallVertex () b)
  exact congrArg (fun b => x (f, b)) (τ.smallVertex_injective hτ h)

variable {τ}

omit [Fintype F] in
/-- An exponent of the faces is the sum of its part on a face and the rest. -/
theorem singleFace_add_eq_iff (hτ : Function.Injective (τ.side ())) {x b : F × SmallVertex n → ℤ}
    {f : F} (hb : ∀ c, b (f, c) = 0) (k : τ.smallVertices n → ℤ) :
    singleFace f (fun c => k (τ.smallVertex () c)) + b = x ↔
      k = onFace τ x f ∧ b = offFace x f := by
  constructor
  · rintro rfl
    refine ⟨funext fun v => ?_, funext fun p => ?_⟩
    · obtain ⟨⟨-, c⟩, rfl⟩ := smallVertex_surjective (n := n) τ v
      dsimp only
      rw [onFace_smallVertex τ hτ, Pi.add_apply, singleFace_self, hb, add_zero]
    · obtain ⟨g, c⟩ := p
      unfold offFace
      split_ifs with hg
      · obtain rfl : g = f := hg
        exact hb c
      · rw [Pi.add_apply, singleFace_of_ne hg, zero_add]
  · rintro ⟨rfl, rfl⟩
    funext ⟨g, c⟩
    rw [Pi.add_apply]
    unfold offFace
    split_ifs with hg
    · obtain rfl : g = f := hg
      rw [singleFace_self, onFace_smallVertex τ hτ, add_zero]
    · rw [singleFace_of_ne hg, zero_add]

/-- **The coefficients of a product with a value on one face.** -/
theorem repr_ofTriangle_mul (hτ : Function.Injective (τ.side ())) {f : F}
    (y : FockGoncharovTorus R w τ n) {v : QuantumTorus R w (faceForm n F)}
    (hv : v ∈ exponentsIn w (faceForm n F) {b | ∀ c, b (f, c) = 0}) (x : F × SmallVertex n → ℤ) :
    (QuantumTorus.basis w (faceForm n F)).repr (ofTriangle τ () (fun _ => rfl) w f y * v) x =
      (QuantumTorus.basis w (τ.nForm n)).repr y (onFace τ x f) *
        (QuantumTorus.basis w (faceForm n F)).repr v (offFace x f) := by
  classical
  have hy : y ∈ Submodule.span R (range (QuantumTorus.e w (τ.nForm n))) := by
    rw [QuantumTorus.span_e]
    exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨b, hb, rfl⟩ := hv
      have h0 : faceForm n F (singleFace f fun c => k (τ.smallVertex () c)) b = 0 := by
        rw [faceForm_apply]
        refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun v _ =>
          Finset.sum_eq_zero fun w _ => ?_
        by_cases hg : g = f
        · subst hg
          rw [hb w, mul_zero]
        · rw [singleFace_of_ne hg, mul_zero, zero_mul]
      rw [ofTriangle_e, QuantumTorus.e_mul_e, h0, zpow_zero, Units.val_one, one_smul,
        QuantumTorus.repr_e, QuantumTorus.repr_e, QuantumTorus.repr_e, Finsupp.single_apply,
        Finsupp.single_apply, Finsupp.single_apply, ite_zero_mul_ite_zero, mul_one]
      exact if_congr (singleFace_add_eq_iff hτ hb k) rfl rfl
    | zero => simp
    | add u v _ _ hu hv => simp only [mul_add, map_add, Finsupp.add_apply, hu, hv]
    | smul c u _ hu =>
      simp only [mul_smul_comm, map_smul, Finsupp.smul_apply, hu, smul_eq_mul]
      ring
  | zero => simp
  | add u v _ _ hu hv => simp only [add_mul, map_add, Finsupp.add_apply, hu, hv]
  | smul c u _ hu =>
    simp only [smul_mul_assoc, map_smul, Finsupp.smul_apply, hu, smul_eq_mul]
    ring

/-- Values on different faces commute. -/
theorem pairwise_commute_ofTriangle (y : F → FockGoncharovTorus R w τ n) (s : Set F) :
    s.Pairwise (Function.onFun Commute fun f => ofTriangle τ () (fun _ => rfl) w f (y f)) :=
  fun _ _ _ _ h => commute_ofTriangle τ () (fun _ => rfl) w h _ _

/-- A product over the faces of `s` has exponents on these faces. -/
theorem noncommProd_mem_exponentsIn (y : F → FockGoncharovTorus R w τ n) (s : Finset F) :
    s.noncommProd (fun f => ofTriangle τ () (fun _ => rfl) w f (y f))
        (pairwise_commute_ofTriangle y _) ∈
      exponentsIn w (faceForm n F) {b | ∀ f ∉ s, ∀ c, b (f, c) = 0} := by
  induction s using Finset.cons_induction_on with
  | empty =>
    rw [Finset.noncommProd_empty, ← QuantumTorus.e_zero]
    exact e_mem_exponentsIn fun f _ c => rfl
  | cons a s ha ih =>
    rw [Finset.noncommProd_cons]
    have hy : ofTriangle τ () (fun _ => rfl) w a (y a) ∈
        exponentsIn w (faceForm n F) {b | ∀ f ≠ a, ∀ c, b (f, c) = 0} := by
      have h : y a ∈ Submodule.span R (range (QuantumTorus.e w (τ.nForm n))) := by
        rw [QuantumTorus.span_e]
        exact Submodule.mem_top
      refine Submodule.span_le.2 ?_ (Submodule.apply_mem_span_image_of_mem_span
        (ofTriangle τ () (fun _ => rfl) w a).toLinearMap h)
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨_, fun f hf c => ?_,
        (ofTriangle_e τ () (fun _ => rfl) w a k).symm⟩
      exact singleFace_of_ne hf _ _
    refine mul_mem_exponentsIn ?_ hy ih
    rintro _ ⟨b, hb, c, hc, rfl⟩ f hf v
    rw [Finset.mem_cons, not_or] at hf
    show b (f, v) + c (f, v) = 0
    rw [hb f hf.1, hc f hf.2, add_zero]

/-- **The coefficients of a product over faces.** -/
theorem repr_noncommProd (hτ : Function.Injective (τ.side ())) (y : F → FockGoncharovTorus R w τ n)
    (s : Finset F) {x : F × SmallVertex n → ℤ} (hx : ∀ f ∉ s, ∀ c, x (f, c) = 0) :
    (QuantumTorus.basis w (faceForm n F)).repr
      (s.noncommProd (fun f => ofTriangle τ () (fun _ => rfl) w f (y f))
        (pairwise_commute_ofTriangle y _)) x =
      ∏ f ∈ s, (QuantumTorus.basis w (τ.nForm n)).repr (y f) (onFace τ x f) := by
  classical
  induction s using Finset.cons_induction_on generalizing x with
  | empty =>
    rw [Finset.noncommProd_empty, ← QuantumTorus.e_zero, QuantumTorus.repr_e, Finset.prod_empty,
      show x = 0 from funext fun p => hx p.1 (Finset.notMem_empty _) p.2, Finsupp.single_eq_same]
  | cons a s ha ih =>
    have hsub : {b : F × SmallVertex n → ℤ | ∀ f ∉ s, ∀ c, b (f, c) = 0} ⊆
        {b | ∀ c, b (a, c) = 0} := fun b hb => hb a ha
    rw [Finset.noncommProd_cons,
      repr_ofTriangle_mul hτ _ (exponentsIn_mono hsub (noncommProd_mem_exponentsIn y s)),
      ih, Finset.prod_cons]
    · refine congrArg _ (Finset.prod_congr rfl fun f hf => congrArg _ (funext fun v => ?_))
      exact if_neg (ne_of_mem_of_not_mem hf ha)
    · intro f hf c
      unfold offFace
      split_ifs with h
      · rfl
      · exact hx f (by rw [Finset.mem_cons, not_or]; exact ⟨h, hf⟩) c

/-- **Independence of products over the faces.**  If for every face the values `y f i` are linearly
independent, then so are their products over the faces. -/
theorem linearIndependent_noncommProd (hτ : Function.Injective (τ.side ())) {ι : F → Type*}
    {y : ∀ f, ι f → FockGoncharovTorus R w τ n} (hy : ∀ f, LinearIndependent R (y f)) :
    LinearIndependent R fun i : ∀ f, ι f =>
      Finset.univ.noncommProd (fun f => ofTriangle τ () (fun _ => rfl) w f (y f (i f)))
        (pairwise_commute_ofTriangle (fun f => y f (i f)) _) := by
  have key := linearIndependent_pi_prod (R := R) (X := fun _ : F => SmallVertex n → ℤ)
    (a := fun f i k => (QuantumTorus.basis w (τ.nForm n)).repr (y f i)
      (onFace τ (fun p : F × SmallVertex n => k p.2) f)) fun f => ?_
  · refine LinearIndependent.of_comp (LinearMap.pi fun k : F → SmallVertex n → ℤ =>
      (Finsupp.lapply fun p : F × SmallVertex n => k p.1 p.2).comp
        (QuantumTorus.basis w (faceForm n F)).repr.toLinearMap) ?_
    convert key using 1
    · funext i k
      exact repr_noncommProd hτ _ Finset.univ fun f hf => absurd (Finset.mem_univ f) hf
    · rfl
  · refine linearIndependent_iff'.2 fun s c hc i hi => linearIndependent_iff'.1 (hy f) s c ?_ i hi
    refine (QuantumTorus.basis w (τ.nForm n)).repr.injective (Finsupp.ext fun m => ?_)
    have h := congrFun hc fun b => m (τ.smallVertex () b)
    have hm : onFace τ (fun p : F × SmallVertex n => m (τ.smallVertex () p.2)) f = m :=
      funext fun v => congrArg m (Function.surjInv_eq (smallVertex_surjective (n := n) τ) v)
    simp only [Finset.sum_apply, Pi.smul_apply, hm, Pi.zero_apply] at h
    rw [map_sum, Finsupp.finsetSum_apply, map_zero, Finsupp.zero_apply, ← h]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, Finsupp.smul_apply]

end FurtherTheorems.SLnInjective
