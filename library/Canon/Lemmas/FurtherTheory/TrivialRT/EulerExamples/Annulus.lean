import Canon.Lemmas.FurtherTheory.TrivialRT.EulerExamples.Tetrahedron

/-!
# Contractions around an annulus

The state sum of an annulus in a surface contracts six trivalent vertices along the six edges inside
it, three of the other edges lying on each of the two circles.

## Main definitions

* `FurtherTheory.EulerExamples.toCenter A`: the projection of an algebra to its centre.
* `FurtherTheory.EulerExamples.centralState A w`: the functions that central elements make of `w`.

## Main results

* `FurtherTheory.EulerExamples.sum_annulus`: what is left is the projection to the centre.
* `FurtherTheory.EulerExamples.range_eq_range_centralState`: the range of such a contraction is a
  copy of the centre.
-/

universe u

open Finset DefectTQFT
open scoped TensorProduct

noncomputable section

namespace FurtherTheory.EulerExamples

variable {k : Type u} [Field k] (A : SurfaceAlgebra k)

theorem sum_mul_copairingVec_mem_center (x : A.carrier) :
    ∑ i : Fin A.rank, A.vec i * x * A.copairingVec i ∈ Subalgebra.center k A.carrier := by
  let F : A.carrier →ₗ[k] A.carrier →ₗ[k] A.carrier :=
    LinearMap.mul k A.carrier ∘ₗ LinearMap.mulRight k x
  have hF : ∑ i : Fin A.rank, A.vec i * x * A.copairingVec i =
      TensorProduct.lift F A.frobenius.copairing :=
    (Fin.sum_univ_eq_sum_range (fun i => F (A.vec i) (A.copairingVec i)) _).trans
      (A.sum_range_copairing F)
  refine Subalgebra.mem_center_iff.2 fun y => ?_
  have h (e : A.carrier ⊗[k] A.carrier) :
      y * TensorProduct.lift F e = TensorProduct.lift F ((y ⊗ₜ 1) * e) ∧
        TensorProduct.lift F e * y = TensorProduct.lift F (e * (1 ⊗ₜ y)) := by
    induction e using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [F, mul_assoc]
    | add p q hp hq => simp only [mul_add, add_mul, map_add, hp, hq, and_self]
  rw [hF, (h _).1, (h _).2, A.frobenius.isBimoduleCentral y]

/-- The projection of an algebra to its centre. -/
def toCenter : A.carrier →ₗ[k] Subalgebra.center k A.carrier where
  toFun x := ⟨_, sum_mul_copairingVec_mem_center A x⟩
  map_add' x y := Subtype.ext (by simp [mul_add, add_mul, sum_add_distrib])
  map_smul' c x := Subtype.ext (by simp [smul_sum])

theorem toCenter_apply (x : A.carrier) :
    (toCenter A x : A.carrier) = ∑ i : Fin A.rank, A.vec i * x * A.copairingVec i :=
  rfl

theorem toCenter_mul {z : A.carrier} (hz : z ∈ Subalgebra.center k A.carrier) (x : A.carrier) :
    (toCenter A (z * x) : A.carrier) = z * toCenter A x := by
  rw [toCenter_apply, toCenter_apply, mul_sum]
  exact sum_congr rfl fun i _ => by
    rw [← mul_assoc, Subalgebra.mem_center_iff.1 hz, mul_assoc, mul_assoc, mul_assoc]

theorem toCenter_coe (z : Subalgebra.center k A.carrier) : toCenter A z = z := by
  refine Subtype.ext ?_
  rw [← mul_one (z : A.carrier), toCenter_mul A z.2, toCenter_apply]
  simp only [mul_one]
  rw [Fin.sum_univ_eq_sum_range fun i => A.vec i * A.copairingVec i, A.sum_vec_mul_copairingVec,
    mul_one]

/-- It is its own adjoint for the pairing of the algebra. -/
theorem counit_mul_toCenter (x y : A.carrier) :
    A.frobenius.counit (x * toCenter A y) = A.frobenius.counit (toCenter A x * y) := by
  have h (p q : A.carrier) : A.frobenius.counit (p * toCenter A q) = ∑ i : Fin A.rank,
      ∑ j : Fin A.rank, A.coord j (A.copairingVec i) *
        A.frobenius.counit (p * A.vec i * q * A.vec j) := by
    rw [toCenter_apply, mul_sum, map_sum]
    refine sum_congr rfl fun i _ => ?_
    have h := A.sum_coord_counit (A.copairingVec i) (p * A.vec i * q) 1
    simp only [mul_one] at h
    rw [← mul_assoc, ← mul_assoc, ← h]
    exact (Fin.sum_univ_eq_sum_range (fun j => A.coord j (A.copairingVec i) *
      A.frobenius.counit (p * A.vec i * q * A.vec j)) _).symm
  rw [A.frobenius.counit_mul_comm (toCenter A x : A.carrier), h, h, sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg₂ (· * ·) ?_ ?_
  · simpa using A.coord_mul_copairingVec_comm (c := 1) (by simp) j i
  · rw [mul_assoc, A.frobenius.counit_mul_comm, mul_assoc, mul_assoc, mul_assoc]

/-- The basis indices on the two sides of an edge. -/
abbrev Sides : Type := Fin A.rank × Fin A.rank

variable {A} in
/-- The entry of the copairing at an edge. -/
abbrev edgeEntry (e : Sides A) : k :=
  A.coord e.2 (A.copairingVec e.1)

/-- Two faces glued along an edge. -/
theorem sum_edge (p q r t : A.carrier) :
    ∑ e : Sides A, edgeEntry e * (A.frobenius.counit (p * A.vec e.1 * q) *
      A.frobenius.counit (r * A.vec e.2 * t)) = A.frobenius.counit (r * (q * p) * t) := by
  have h := A.sum_coord_counit_edge 1 p q r t
  simp only [one_mul, mul_one] at h
  rw [← h, ← Fin.sum_univ_eq_sum_range fun i => ∑ j ∈ range A.rank, A.coord j (A.copairingVec i) *
    (A.frobenius.counit (p * A.vec i * q) * A.frobenius.counit (r * A.vec j * t)),
    Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (fun j => A.coord j (A.copairingVec i) *
    (A.frobenius.counit (p * A.vec i * q) * A.frobenius.counit (r * A.vec j * t))) _

/-- An edge that leaves through an end. -/
theorem sum_exit (b : ℕ) (p q : A.carrier) :
    ∑ i : Fin A.rank, A.coord b (A.copairingVec i) * A.frobenius.counit (p * A.vec i * q) =
      A.frobenius.counit (p * A.copairingVec b * q) := by
  rw [← A.sum_coord_counit, ← Fin.sum_univ_eq_sum_range fun i => A.coord i (A.copairingVec b) *
    A.frobenius.counit (p * A.vec i * q)]
  refine sum_congr rfl fun i _ => congrArg (· * _) ?_
  simpa using A.coord_mul_copairingVec_comm (c := 1) (by simp) i b

/-- **An annulus.**  The contraction of the six trivalent vertices at its triangles along its six
inner edges and with the three edges of either circle. -/
theorem sum_annulus (z : Fin 6 → A.carrier) (a b : Fin 3 → ℕ) :
    ∑ e₅ : Sides A, ∑ e₀ : Sides A, ∑ o₀ : Fin A.rank, ∑ e₁ : Sides A, ∑ e₂ : Sides A,
      ∑ o₁ : Fin A.rank, ∑ e₃ : Sides A, ∑ e₄ : Sides A, ∑ o₂ : Fin A.rank,
      edgeEntry e₅ * (edgeEntry e₀ * (A.coord (b 0) (A.copairingVec o₀) *
        A.frobenius.counit (z 0 * A.vec o₀ * (A.vec e₀.1 * A.vec e₅.1)) *
      (edgeEntry e₁ * (A.frobenius.counit (z 1 * A.vec (a 0) * A.vec e₀.2 * A.vec e₁.1) *
      (edgeEntry e₂ * (A.coord (b 1) (A.copairingVec o₁) *
        A.frobenius.counit (z 2 * A.vec o₁ * (A.vec e₂.1 * A.vec e₁.2)) *
      (edgeEntry e₃ * (A.frobenius.counit (z 3 * A.vec (a 1) * A.vec e₂.2 * A.vec e₃.2) *
      (edgeEntry e₄ * (A.coord (b 2) (A.copairingVec o₂) *
        A.frobenius.counit (A.vec e₅.2 * A.vec e₄.1 * A.vec o₂ * z 5) *
          A.frobenius.counit (A.vec e₃.1 * A.vec e₄.2 * (A.vec (a 2) * z 4)))))))))))) =
      A.frobenius.counit (A.vec (a 2) * z 4 * (z 3 * A.vec (a 1) * (z 1 * A.vec (a 0))) *
        toCenter A (z 0 * A.copairingVec (b 0) * (z 2 * A.copairingVec (b 1)) *
          (A.copairingVec (b 2) * z 5))) := by
  simp only [← mul_sum, ← sum_mul, sum_exit, mul_assoc _ (A.copairingVec (b 2)) (z 5)]
  generalize z 1 * A.vec (a 0) = x₀, z 3 * A.vec (a 1) = x₁, A.vec (a 2) * z 4 = x₂,
    z 0 * A.copairingVec (b 0) = y₀, z 2 * A.copairingVec (b 1) = y₁,
    A.copairingVec (b 2) * z 5 = y₂
  have h₄ (s₃ r₅ : ℕ) := sum_edge A (A.vec r₅) y₂ (A.vec s₃) x₂
  have h₃ (r₂ r₅ : ℕ) := sum_edge A 1 (y₂ * A.vec r₅ * x₂) (x₁ * A.vec r₂) 1
  have h₂ (r₁ r₅ : ℕ) := sum_edge A y₁ (A.vec r₁) x₁ (y₂ * A.vec r₅ * x₂)
  have h₁ (r₀ r₅ : ℕ) := sum_edge A (x₀ * A.vec r₀) 1 x₁ (y₁ * (y₂ * A.vec r₅ * x₂))
  have h₀ (s₅ r₅ : ℕ) := sum_edge A y₀ (A.vec s₅) (x₁ * x₀) (y₁ * (y₂ * A.vec r₅ * x₂))
  simp only [mul_comm (A.frobenius.counit (1 * _ * _))] at h₃
  simp only [mul_assoc, one_mul, mul_one] at h₀ h₁ h₂ h₃ h₄ ⊢
  simp only [h₄, h₃, h₂, h₁, h₀]
  rw [toCenter_apply, mul_sum, mul_sum, mul_sum, map_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have h := A.sum_coord_counit (A.copairingVec i) (x₁ * (x₀ * (A.vec i * (y₀ * (y₁ * y₂))))) x₂
  rw [A.frobenius.counit_mul_comm] at h
  simp only [mul_assoc] at h ⊢
  exact (Fin.sum_univ_eq_sum_range (fun j => A.coord j (A.copairingVec i) * A.frobenius.counit
    (x₁ * (x₀ * (A.vec i * (y₀ * (y₁ * (y₂ * (A.vec j * x₂)))))))) _).trans h

/-! ### The range -/

theorem span_mul {ι κ : Type*} {u : ι → A.carrier} {v : κ → A.carrier}
    (hu : Submodule.span k (Set.range u) = ⊤) (hv : Submodule.span k (Set.range v) = ⊤) :
    Submodule.span k (Set.range fun p : ι × κ => u p.1 * v p.2) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have h := Submodule.mul_mem_mul (hu.ge (Submodule.mem_top (x := x)))
    (hv.ge (Submodule.mem_top (x := 1)))
  rw [mul_one, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
  exact ⟨(i, j), rfl⟩

theorem span_comp {ι : Type*} {u : ι → A.carrier} (hu : Submodule.span k (Set.range u) = ⊤)
    {g : A.carrier →ₗ[k] A.carrier} (hg : Function.Surjective g) :
    Submodule.span k (Set.range fun i => g (u i)) = ⊤ := by
  have h := congrArg (Submodule.map g) hu
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top] at h
  exact h.trans (LinearMap.range_eq_top.2 hg)

theorem span_vec : Submodule.span k (Set.range fun i : Fin A.rank => A.vec i) = ⊤ := by
  refine Eq.trans (congrArg _ (congrArg _ (funext fun i => ?_)))
    (Module.finBasis k A.carrier).span_eq
  exact A.vec_of_lt i.2

theorem span_copairingVec :
    Submodule.span k (Set.range fun i : Fin A.rank => A.copairingVec i) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have h := A.sum_counit_smul_copairingVec x 1
  rw [one_mul] at h
  rw [← h]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨⟨i, mem_range.1 hi⟩, rfl⟩)

/-- The function that a central element makes of the elements `w`. -/
def centralState {C : Type*} (w : C → A.carrier) : Subalgebra.center k A.carrier →ₗ[k] (C → k) :=
  LinearMap.pi fun b => A.frobenius.counit ∘ₗ LinearMap.mulRight k (w b) ∘ₗ
    (Subalgebra.center k A.carrier).val.toLinearMap

theorem centralState_apply {C : Type*} (w : C → A.carrier) (z : Subalgebra.center k A.carrier)
    (b : C) : centralState A w z b = A.frobenius.counit (z * w b) :=
  rfl

theorem centralState_injective {C : Type*} {w : C → A.carrier}
    (hw : Submodule.span k (Set.range w) = ⊤) : Function.Injective (centralState A w) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => Subtype.ext ?_
  have h : A.frobenius.counit ∘ₗ LinearMap.mulLeft k (z : A.carrier) = 0 :=
    LinearMap.ext_on_range hw fun b => congrFun hz b
  have h' := A.sum_counit_smul_copairingVec z 1
  rw [one_mul] at h'
  refine h'.symm.trans (sum_eq_zero fun i _ => ?_)
  rw [mul_one]
  exact (congrArg (· • _) (LinearMap.congr_fun h (A.vec i))).trans (zero_smul _ _)

/-- The range of such a contraction is the centre. -/
theorem range_eq_range_centralState {C : Type*} [Fintype C] {u w : C → A.carrier}
    (hu : Submodule.span k (Set.range u) = ⊤) {r : k} (hr : r ≠ 0) {F : (C → k) →ₗ[k] (C → k)}
    (hF : ∀ f b, F f b = ∑ a, r * A.frobenius.counit (u a * toCenter A (w b)) * f a) :
    LinearMap.range F = LinearMap.range (centralState A w) := by
  let β : (C → k) →ₗ[k] Subalgebra.center k A.carrier :=
    toCenter A ∘ₗ Fintype.linearCombination k u
  have hβ : LinearMap.range β = ⊤ := by
    refine LinearMap.range_eq_top.2 fun z => ?_
    obtain ⟨f, hf⟩ := ((Fintype.range_linearCombination k u).trans hu).ge
      (Submodule.mem_top (x := (z : A.carrier)))
    exact ⟨f, (congrArg (toCenter A) hf).trans (toCenter_coe A z)⟩
  have h : F = r • (centralState A w ∘ₗ β) := by
    refine LinearMap.ext fun f => funext fun b => (hF f b).trans (Eq.trans ?_
      (congrArg (r * ·) (counit_mul_toCenter A (Fintype.linearCombination k u f) (w b))))
    simp only [Fintype.linearCombination_apply, sum_mul, map_sum, mul_sum, smul_mul_assoc, map_smul,
      smul_eq_mul]
    exact sum_congr rfl fun a _ => by ring
  rw [h, LinearMap.range_smul _ _ hr, LinearMap.range_comp_of_range_eq_top _ hβ]

end FurtherTheory.EulerExamples
