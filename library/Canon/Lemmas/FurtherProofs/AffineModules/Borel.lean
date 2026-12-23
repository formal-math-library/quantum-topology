/-
The Borel subalgebra of a simple Lie algebra and the weights of its highest weight vectors.
-/
import Canon.Lemmas.ConformalBlock.Factorisation.NodeForms
import Canon.Lemmas.FurtherProofs.AffineModules.Casimir
import Canon.Lemmas.FurtherProofs.AffineModules.Generation

/-!
# The Borel subalgebra

The Cartan subalgebra and the raising generators span a subalgebra, and a weight extends to a
linear form on `g` which vanishes on its brackets.  A weight of level at most `K` is a level weight
for the vector of the highest root, as the reciprocity for conformal blocks asks.

## Main definitions

* `LieAlgebra.AffineDatum.borel`: the Borel subalgebra.
* `LieAlgebra.AffineDatum.weightForm`: the linear form of a weight.

## Main results

* `LieAlgebra.AffineDatum.isLevelWeight`.
* `LieAlgebra.AffineDatum.isHighest_iff`: highest weight vectors, by the Borel subalgebra.
* `LieAlgebra.AffineDatum.mem_highestForms_iff`: the same for two copies of `g`.
-/

noncomputable section

open scoped TensorProduct
open CFT.Propagation Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.AffineDatum

open AffineLaurent

variable {ι : Type*} [Fintype ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g] (D : AffineDatum ι g)

/-- The bracket of elements of the Cartan subalgebra and of the raising part. -/
theorem lie_mem_upper {x y : g} (hx : x ∈ D.cartan.toSubmodule ⊔ D.gen.upper)
    (hy : y ∈ D.cartan.toSubmodule ⊔ D.gen.upper) : ⁅x, y⁆ ∈ D.gen.upper := by
  obtain ⟨h, hh, u, hu, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨k, hk, v, hv, rfl⟩ := Submodule.mem_sup.1 hy
  have hH {h u : g} (hh : h ∈ D.cartan) (hu : u ∈ D.gen.upper) : ⁅h, u⁆ ∈ D.gen.upper :=
    D.gen.borelUpper.lie_mem (x := ⟨h, hh⟩) hu
  have hhk : ⁅h, k⁆ = 0 := by
    have := D.gen.isLieAbelian_cartan
    exact congrArg Subtype.val (trivial_lie_zero D.cartan D.cartan ⟨h, hh⟩ ⟨k, hk⟩)
  rw [add_lie, lie_add, lie_add, hhk, zero_add, ← lie_skew u k]
  exact add_mem (hH hh hv) (add_mem (neg_mem (hH hk hu)) (LieSubalgebra.lie_mem _ hu hv))

/-- The Borel subalgebra. -/
def borel : LieSubalgebra ℂ g where
  __ := D.cartan.toSubmodule ⊔ D.gen.upper
  lie_mem' hx hy := Submodule.mem_sup_right (D.lie_mem_upper hx hy)

theorem h_mem_borel (i : ι) : D.gen.h i ∈ D.borel :=
  Submodule.mem_sup_left (D.gen.h' i).2

theorem e_mem_borel (i : ι) : D.gen.e i ∈ D.borel :=
  Submodule.mem_sup_right (LieSubalgebra.subset_lieSpan (mem_range_self i))

variable {D}

/-- Two linear maps which vanish on the raising generators and agree on the coroots. -/
theorem eqOn_borel {W : Type*} [AddCommGroup W] [Module ℂ W] {F G : g →ₗ[ℂ] W}
    (hF : ∀ x ∈ D.gen.upper, F x = 0) (hG : ∀ x ∈ D.gen.upper, G x = 0)
    (h : ∀ i, F (D.gen.h i) = G (D.gen.h i)) {x : g} (hx : x ∈ D.borel) : F x = G x := by
  obtain ⟨t, ht, u, hu, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add, map_add, hF u hu, hG u hu, D.gen.eq_of_mem_cartan h ht]

theorem E_lie_e_lie (i : ι) (y : g) : ⁅D.E, ⁅D.gen.e i, y⁆⁆ = ⁅D.gen.e i, ⁅D.E, y⁆⁆ := by
  rw [leibniz_lie, ← lie_skew D.E, D.e_lie_E, neg_zero, zero_lie, zero_add]

theorem form_E_e_lie (i : ι) (y : g) : D.form D.E ⁅D.gen.e i, y⁆ = 0 := by
  have h := D.form_inv (D.gen.e i) D.E y
  rwa [D.e_lie_E, map_zero, LinearMap.zero_apply, eq_comm, neg_eq_zero] at h

variable [IsSimple ℂ g]

/-- A subspace stable under the raising generators which contains the lowest root vector is the
whole Lie algebra. -/
theorem mem_of_F_mem {S : Submodule ℂ g} (hF : D.F ∈ S)
    (hS : ∀ i, ∀ y ∈ S, ⁅D.gen.e i, y⁆ ∈ S) (x : g) : x ∈ S := by
  rw [eq_top_of_lie_e_mem D.gen F_ne_zero D.f_lie_F (a := fun i => -D.mark i)
    (fun i => by rw [D.h_lie_F, neg_smul]) hF hS]
  trivial

/-- The bracket with the highest root vector is in the Borel subalgebra. -/
theorem E_lie_mem_borel (x : g) : ⁅D.E, x⁆ ∈ D.borel := by
  refine mem_of_F_mem (D := D) (S := D.borel.toSubmodule.comap (ad ℂ g D.E)) ?_ (fun i y hy => ?_) x
  · change ⁅D.E, D.F⁆ ∈ D.borel
    rw [D.E_lie_F]
    exact sum_mem fun i _ => nsmul_mem (D.h_mem_borel i) _
  · change ⁅D.E, ⁅D.gen.e i, y⁆⁆ ∈ D.borel
    rw [E_lie_e_lie]
    exact D.borel.lie_mem (D.e_mem_borel i) hy

theorem E_mem_borel : D.E ∈ D.borel := by
  have h := E_lie_mem_borel (D := D) ⁅D.E, D.F⁆
  rw [← lie_skew, theta_lie_E, ← Int.cast_smul_eq_zsmul ℂ, ← neg_smul] at h
  exact (D.borel.toSubmodule.smul_mem_iff (by norm_num)).1 h

variable [FiniteDimensional ℂ g]

variable (D) in
/-- The linear form with the value `w i` at the coroot `h i` and zero on the root vectors. -/
def weightForm (w : ι → ℂ) : g →ₗ[ℂ] ℂ :=
  D.form (D.gen.exists_form_eq D.form_inv D.form_symm D.form_nondegenerate w).choose

theorem weightForm_h (w : ι → ℂ) (i : ι) : D.weightForm w (D.gen.h i) = w i :=
  (D.gen.exists_form_eq D.form_inv D.form_symm D.form_nondegenerate w).choose_spec.2 i

theorem weightForm_eq_zero (w : ι → ℂ) {x : g} (hx : x ∈ D.gen.upper) : D.weightForm w x = 0 := by
  rw [weightForm, D.form_symm.eq]
  exact D.gen.form_eq_zero D.form_inv hx (Submodule.mem_sup_left
    (D.gen.exists_form_eq D.form_inv D.form_symm D.form_nondegenerate w).choose_spec.1)

theorem weightForm_E (w : ι → ℂ) : D.weightForm w D.E = 0 := by
  have h := weightForm_eq_zero w (D.lie_mem_upper (E_lie_mem_borel D.F) E_mem_borel)
  rw [theta_lie_E, ← Int.cast_smul_eq_zsmul ℂ, map_smul, smul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (by norm_num)

/-- The value of a weight at the bracket with the highest root vector. -/
theorem weightForm_E_lie (w : ι → ℂ) (x : g) :
    D.weightForm w ⁅D.E, x⁆ = (∑ i, D.comark i * w i) * D.form D.E x := by
  refine mem_of_F_mem (D := D) (S := LinearMap.eqLocus (D.weightForm w ∘ₗ ad ℂ g D.E)
    ((∑ i, D.comark i * w i) • D.form D.E)) ?_ (fun i y _ => ?_) x
  · simp [D.E_lie_F, D.form_E_F, weightForm_h]
  · simp [E_lie_e_lie, form_E_e_lie, weightForm_eq_zero w
      (D.lie_mem_upper (D.e_mem_borel i) (E_lie_mem_borel y))]

/-- **A weight as a level weight** of the highest root vector. -/
theorem isLevelWeight {ℓ : ℂ} {w : ι → ℂ} {N : ℕ} (h : ∑ i, D.comark i * w i = ℓ - N) :
    IsLevelWeight D.form ℓ D.borel (D.weightForm w) D.E N where
  lie_eq_zero x hx y hy := weightForm_eq_zero w (D.lie_mem_upper hx hy)
  apply_self := weightForm_E w
  lie_self x := by
    rw [← lie_skew, map_neg, weightForm_E_lie, h, neg_mul]
    exact ⟨neg_mem (E_lie_mem_borel x), rfl⟩

variable {ℓ : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M] {ρ : D.LevelModule ℓ M} {w : ι → ℂ}
  {v : M}

/-- A highest weight vector, by the Borel subalgebra. -/
theorem isHighest_iff : D.IsHighest ρ w v ↔ IsHighestVector ρ D.borel (D.weightForm w) v := by
  let R : g →ₗ⁅ℂ⁆ Module.End ℂ M :=
    { ρ.toLieHom.toLinearMap ∘ₗ constLoop with
      map_lie' := fun {x y} => by
        change ρ.toLieHom (D.mono 0 ⁅x, y⁆) = ⁅ρ.toLieHom (D.mono 0 x), ρ.toLieHom (D.mono 0 y)⁆
        rw [← LieHom.map_lie, mono_zero_lie_mono] }
  refine ⟨fun h => ⟨fun r hr x => h.pos r x fun k hk => hr k (by omega), fun x hx => ?_⟩,
    fun h => ⟨fun c x hc => h.kill c (fun k hk => hc k (by omega)) x, fun i => ?_, fun i => ?_⟩⟩
  · exact eqOn_borel (F := LinearMap.applyₗ v ∘ₗ R.toLinearMap) (G := (D.weightForm w).smulRight v)
      (fun x hx => D.gen.apply_upper R h.raise hx)
      (fun x hx => by simp [weightForm_eq_zero w hx])
      (fun i => (h.weight i).trans (by simp [weightForm_h])) hx
  · exact (h.eigen _ (D.e_mem_borel i)).trans (by
      rw [weightForm_eq_zero w (LieSubalgebra.subset_lieSpan (mem_range_self i)), zero_smul])
  · exact (h.eigen _ (D.h_mem_borel i)).trans (by rw [weightForm_h])

/-- The highest weight vectors of two copies of `g`. -/
theorem mem_highestForms_iff {W : Type*} [AddCommGroup W] [Module ℂ W]
    {A : g × g →ₗ⁅ℂ⁆ Module.End ℂ W} {c d : ι → ℂ} {θ : W} :
    θ ∈ highestForms A D.borel (D.weightForm c) (D.weightForm d) ↔
      ∀ i, (A (D.gen.e i, 0) θ = 0 ∧ A (0, D.gen.e i) θ = 0) ∧
        A (D.gen.h i, 0) θ = c i • θ ∧ A (0, D.gen.h i) θ = d i • θ := by
  rw [mem_highestForms]
  have he (w : ι → ℂ) (i : ι) : D.weightForm w (D.gen.e i) = 0 :=
    weightForm_eq_zero w (LieSubalgebra.subset_lieSpan (mem_range_self i))
  refine ⟨fun h i => ⟨?_, ?_⟩, fun h x hx => ⟨?_, ?_⟩⟩
  · simpa [he] using h _ (D.e_mem_borel i)
  · simpa [weightForm_h] using h _ (D.h_mem_borel i)
  · exact eqOn_borel (F := LinearMap.applyₗ θ ∘ₗ (A.comp (LieHom.inl ℂ g g)).toLinearMap)
      (G := (D.weightForm c).smulRight θ)
      (fun x hx => D.gen.apply_upper (A.comp (LieHom.inl ℂ g g)) (fun i => (h i).1.1) hx)
      (fun x hx => by simp [weightForm_eq_zero c hx])
      (fun i => (h i).2.1.trans (by simp [weightForm_h])) hx
  · exact eqOn_borel (F := LinearMap.applyₗ θ ∘ₗ (A.comp (LieHom.inr ℂ g g)).toLinearMap)
      (G := (D.weightForm d).smulRight θ)
      (fun x hx => D.gen.apply_upper (A.comp (LieHom.inr ℂ g g)) (fun i => (h i).1.2) hx)
      (fun x hx => by simp [weightForm_eq_zero d hx])
      (fun i => (h i).2.2.trans (by simp [weightForm_h])) hx

end LieAlgebra.AffineDatum
