/-
The homology in one degree of a bigraded differential on functions on a finite type is the direct
sum of its parts in the second degree.
-/
import Canon.Lemmas.Homology.DegreeTotal

/-!
# The homology in one degree is the direct sum of its parts in a second degree

Let `ι` be a finite type with two degrees `h q : ι → ℤ`, and let `d` be an endomorphism of the
module of functions `ι → R` that carries the functions supported in a degree `j` of `q` to
functions supported in the same degree.  Let `A i` and `B j` be the submodules of the functions
supported in the degree `i` of `h` and in the degree `j` of `q`.  The homology in the degree `i`
of `h` is the module of the functions of `A i` killed by `d`, modulo the images under `d` of the
functions of `A (i - 1)`; its part in the degree `j` of `q` is the same with `A i ⊓ B j` and
`A (i - 1) ⊓ B j` in place of `A i` and `A (i - 1)`.

## Main results

* `DegreeTotal.refineEquiv`: the direct sum over `j` of the parts in the degree `j` of `q` of the
  homology in the degree `i` of `h` is linearly equivalent to the homology in the degree `i`.
* `DegreeTotal.refineTo_injective`: each part embeds in the homology in the degree `i`.
* `DegreeTotal.subquotientCongr`: equal pieces give linearly equivalent homology.
-/

open scoped DirectSum

namespace DegreeTotal

variable {R : Type*} [CommRing R] {ι : Type*}

/-- The map from the part in the degree `j` of the homology in the degree `i` to the homology in
the degree `i`, induced by the inclusion of the cycles. -/
def refineTo (A B : ℤ → Submodule R (ι → R)) (d : (ι → R) →ₗ[R] (ι → R)) (i j : ℤ) :
    (↥(LinearMap.ker d ⊓ (A i ⊓ B j)) ⧸
        ((A (i - 1) ⊓ B j).map d).comap (LinearMap.ker d ⊓ (A i ⊓ B j)).subtype) →ₗ[R]
      (↥(LinearMap.ker d ⊓ A i) ⧸
        ((A (i - 1)).map d).comap (LinearMap.ker d ⊓ A i).subtype) :=
  Submodule.mapQ _ _ (Submodule.inclusion (inf_le_inf_left _ inf_le_left)) (by
    rintro z ⟨w, hw, hwz⟩
    exact ⟨w, hw.1, hwz⟩)

/-- The map to the homology in the degree `i` sends the class of a cycle to its class. -/
theorem refineTo_mk (A B : ℤ → Submodule R (ι → R)) (d : (ι → R) →ₗ[R] (ι → R)) (i j : ℤ)
    (z : ↥(LinearMap.ker d ⊓ (A i ⊓ B j))) :
    refineTo A B d i j (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨(z : ι → R), z.2.1, z.2.2.1⟩ :=
  rfl

section Congr

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- The homology of an endomorphism at a piece does not change when the piece and the piece
below it are replaced by equal submodules. -/
def subquotientCongr (d : M →ₗ[R] M) {P P' Q Q' : Submodule R M} (hP : P = P') (hQ : Q = Q') :
    (↥(LinearMap.ker d ⊓ P) ⧸ (Q.map d).comap (LinearMap.ker d ⊓ P).subtype) ≃ₗ[R]
      (↥(LinearMap.ker d ⊓ P') ⧸ (Q'.map d).comap (LinearMap.ker d ⊓ P').subtype) := by
  subst hP hQ
  exact LinearEquiv.refl R _

end Congr

section Pieces

variable {h q : ι → ℤ} {A B : ℤ → Submodule R (ι → R)}
  (hA : ∀ i f, f ∈ A i ↔ ∀ x, f x ≠ 0 → h x = i)
  (hB : ∀ j f, f ∈ B j ↔ ∀ x, f x ≠ 0 → q x = j)

include hA in
/-- The part in a degree of `q` of a function supported in the degree `i` of `h` is supported in
the degree `i` of `h`. -/
theorem restr_mem_of_mem {i : ℤ} {f : ι → R} (hf : f ∈ A i) (j : ℤ) : restr R q j f ∈ A i := by
  refine (hA i _).2 fun x hx => (hA i f).1 hf x fun h0 => hx ?_
  rw [restr_apply, h0]
  exact ite_self 0

variable [Fintype ι] {d : (ι → R) →ₗ[R] (ι → R)} (hd : ∀ j, ∀ f ∈ B j, d f ∈ B j)

include hB hd in
/-- The differential commutes with taking the part in a degree of `q`. -/
theorem restr_comm (j : ℤ) (f : ι → R) : restr R q j (d f) = d (restr R q j f) :=
  restr_map (e := Equiv.refl ℤ) hB hd j f

/-- The part in the degree `j` of `q` of a cycle of the degree `i` of `h`. -/
def refineCycle (i j : ℤ) : ↥(LinearMap.ker d ⊓ A i) →ₗ[R] ↥(LinearMap.ker d ⊓ (A i ⊓ B j)) :=
  LinearMap.codRestrict _ (restr R q j ∘ₗ (LinearMap.ker d ⊓ A i).subtype) fun z => by
    refine ⟨LinearMap.mem_ker.2 ?_, restr_mem_of_mem hA z.2.2 j, restr_mem hB j _⟩
    rw [LinearMap.comp_apply, Submodule.subtype_apply, ← restr_comm hB hd j,
      LinearMap.mem_ker.1 z.2.1, map_zero]

/-- The underlying function of the part in the degree `j` of a cycle. -/
theorem coe_refineCycle (i j : ℤ) (z : ↥(LinearMap.ker d ⊓ A i)) :
    (refineCycle hA hB hd i j z : ι → R) = restr R q j (z : ι → R) :=
  rfl

/-- The map from the homology in the degree `i` of `h` to its part in the degree `j` of `q` that
sends the class of a cycle to the class of its part in the degree `j`. -/
def refineFrom (i j : ℤ) :
    (↥(LinearMap.ker d ⊓ A i) ⧸
        ((A (i - 1)).map d).comap (LinearMap.ker d ⊓ A i).subtype) →ₗ[R]
      (↥(LinearMap.ker d ⊓ (A i ⊓ B j)) ⧸
        ((A (i - 1) ⊓ B j).map d).comap (LinearMap.ker d ⊓ (A i ⊓ B j)).subtype) :=
  Submodule.mapQ _ _ (refineCycle hA hB hd i j) (by
    rintro z ⟨w, hw, hwz⟩
    refine ⟨restr R q j w, ⟨restr_mem_of_mem hA hw j, restr_mem hB j w⟩, ?_⟩
    rw [← restr_comm hB hd j, hwz]
    rfl)

/-- The class of a cycle of the degrees `i` and `j`, sent to the homology in the degree `i` and
back to its part in the degree `j`, is the class itself. -/
theorem refineFrom_refineTo_self (i j : ℤ)
    (u : ↥(LinearMap.ker d ⊓ (A i ⊓ B j)) ⧸
      ((A (i - 1) ⊓ B j).map d).comap (LinearMap.ker d ⊓ (A i ⊓ B j)).subtype) :
    refineFrom hA hB hd i j (refineTo A B d i j u) = u := by
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ u
  refine congrArg (Submodule.mkQ _) (Subtype.ext ?_)
  exact restr_of_mem hB z.2.2.2

/-- The class of a cycle of the degrees `i` and `k`, sent to the homology in the degree `i` and
back to its part in another degree `j`, is zero. -/
theorem refineFrom_refineTo_of_ne (i : ℤ) {j k : ℤ} (hjk : j ≠ k)
    (u : ↥(LinearMap.ker d ⊓ (A i ⊓ B k)) ⧸
      ((A (i - 1) ⊓ B k).map d).comap (LinearMap.ker d ⊓ (A i ⊓ B k)).subtype) :
    refineFrom hA hB hd i j (refineTo A B d i k u) = 0 := by
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ u
  have h0 : refineCycle hA hB hd i j (Submodule.inclusion (inf_le_inf_left _ inf_le_left) z) = 0 :=
    Subtype.ext (restr_of_mem_ne hB z.2.2.2 hjk)
  show Submodule.mkQ _ (refineCycle hA hB hd i j
    (Submodule.inclusion (inf_le_inf_left _ inf_le_left) z)) = 0
  rw [h0, map_zero]

include hA hB hd in
/-- Each part in a degree of `q` embeds in the homology in the degree `i` of `h`. -/
theorem refineTo_injective (i j : ℤ) : Function.Injective (refineTo A B d i j) :=
  Function.LeftInverse.injective (g := refineFrom hA hB hd i j)
    (refineFrom_refineTo_self hA hB hd i j)

omit [Fintype ι] in
include hB in
/-- The part of the homology in a degree of `q` that no element has is zero. -/
theorem subsingleton_refine_of_forall_ne (i : ℤ) {j : ℤ} (hj : ∀ x, q x ≠ j) :
    Subsingleton (↥(LinearMap.ker d ⊓ (A i ⊓ B j)) ⧸
      ((A (i - 1) ⊓ B j).map d).comap (LinearMap.ker d ⊓ (A i ⊓ B j)).subtype) := by
  have h0 : ∀ z : ↥(LinearMap.ker d ⊓ (A i ⊓ B j)), z = 0 := fun z =>
    Subtype.ext (funext fun x => by
      by_contra hx
      exact hj x ((hB j _).1 z.2.2.2 x hx))
  refine ⟨fun u v => ?_⟩
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ u
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ v
  rw [h0 z, h0 w]

/-- **The homology in one degree is the direct sum of its parts in the second degree.**  Let `d`
be an endomorphism of the functions on a finite type with two degrees `h` and `q`, carrying the
functions supported in a degree of `q` to functions supported in the same degree.  Then the
direct sum over `j` of the cycles supported in the degrees `i` of `h` and `j` of `q`, modulo the
images of the functions supported in the degrees `i - 1` and `j`, is linearly equivalent to the
cycles supported in the degree `i` of `h` modulo the images of the functions supported in the
degree `i - 1`. -/
noncomputable def refineEquiv (i : ℤ) :
    (⨁ j : ℤ, (↥(LinearMap.ker d ⊓ (A i ⊓ B j)) ⧸
        ((A (i - 1) ⊓ B j).map d).comap (LinearMap.ker d ⊓ (A i ⊓ B j)).subtype)) ≃ₗ[R]
      (↥(LinearMap.ker d ⊓ A i) ⧸
        ((A (i - 1)).map d).comap (LinearMap.ker d ⊓ A i).subtype) :=
  LinearEquiv.ofLinearMap (DirectSum.toModule R ℤ _ (refineTo A B d i))
    (∑ j ∈ Finset.univ.image q, DirectSum.lof R ℤ _ j ∘ₗ refineFrom hA hB hd i j)
    (by
      refine LinearMap.ext fun u => ?_
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ u
      rw [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, LinearMap.id_apply]
      simp only [LinearMap.comp_apply, DirectSum.toModule_lof]
      have h1 : ∀ j, refineTo A B d i j (refineFrom hA hB hd i j (Submodule.mkQ _ z)) =
          Submodule.mkQ _ (Submodule.inclusion (inf_le_inf_left _ inf_le_left)
            (refineCycle hA hB hd i j z)) := fun j => rfl
      simp only [h1]
      rw [← map_sum]
      refine congrArg (Submodule.mkQ _) (Subtype.ext ?_)
      rw [Submodule.coe_sum]
      exact sum_restr q _ (fun x => Finset.mem_image_of_mem q (Finset.mem_univ x)) _)
    (by
      refine DirectSum.linearMap_ext R fun k => LinearMap.ext fun u => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.toModule_lof,
        LinearMap.sum_apply, LinearMap.id_comp]
      simp only [LinearMap.comp_apply]
      by_cases hk : k ∈ Finset.univ.image q
      · rw [Finset.sum_eq_single k]
        · rw [refineFrom_refineTo_self]
        · intro j _ hj
          rw [refineFrom_refineTo_of_ne hA hB hd i hj, map_zero]
        · intro hk'
          exact absurd hk hk'
      · have : Subsingleton (↥(LinearMap.ker d ⊓ (A i ⊓ B k)) ⧸
            ((A (i - 1) ⊓ B k).map d).comap (LinearMap.ker d ⊓ (A i ⊓ B k)).subtype) :=
          subsingleton_refine_of_forall_ne hB i fun x hx =>
            hk (hx ▸ Finset.mem_image_of_mem q (Finset.mem_univ x))
        obtain rfl : u = 0 := Subsingleton.elim _ _
        simp only [map_zero, Finset.sum_const_zero])

/-- The equivalence sends the class of a cycle of the degrees `i` and `j`, placed in the summand
`j`, to its class in the homology in the degree `i`. -/
theorem refineEquiv_lof (i j : ℤ) (z : ↥(LinearMap.ker d ⊓ (A i ⊓ B j))) :
    refineEquiv hA hB hd i (DirectSum.lof R ℤ _ j (Submodule.Quotient.mk z)) =
      Submodule.Quotient.mk ⟨(z : ι → R), z.2.1, z.2.2.1⟩ :=
  DirectSum.toModule_lof R j _

end Pieces

end DegreeTotal
