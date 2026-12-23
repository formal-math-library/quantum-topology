import Canon.Lemmas.Links2.LocalCoefficients.Cochains
import Canon.Published2.LocalCoefficients.Tensor

/-!
# Evaluating a cochain on a face of the simplices of a chain

Two maps `α : Δᵖ → Δⁿ` and `β : Δ^q → Δⁿ` of standard simplices give an operation of `q`-cochains on
`n`-chains with local coefficients: the simplex `σ` becomes `σ ∘ α`, and its coefficient is
multiplied with the value of the cochain at `σ ∘ β`.  The cap product is the case in which `α` and
`β` are the inclusions of a front face and of the back face that meets it in a vertex.

## Main definitions

* `Published2.LocalCoefficients.evaluate L M α β`: this operation.
-/

universe u v w w'

open scoped TensorProduct

noncomputable section

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]

variable (L : LocalSystem.{u, v, w} R X) (M : LocalSystem.{u, v, w'} R X)

/-- Transport in a tensor product of systems transports both factors. -/
theorem transport_tensor {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X))
    (p q : stdSimplex ℝ (Fin (n + 1))) (a : L.obj ⟨σ p⟩) (b : M.obj ⟨σ p⟩) :
    transport (tensor L M) σ p q (a ⊗ₜ[R] b) = transport L σ p q a ⊗ₜ[R] transport M σ p q b :=
  rfl

/-- The **tensor at a point** of a simplex of two coefficients over other points of it: an element
of the fibre of `L` over `σ q` and one of the fibre of `M` over `σ r` are both transported to `σ p`
and tensored there. -/
def tensorAt {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (p q r : stdSimplex ℝ (Fin (n + 1))) :
    L.obj ⟨σ q⟩ →ₗ[R] M.obj ⟨σ r⟩ →ₗ[R] (tensor L M).obj ⟨σ p⟩ :=
  (TensorProduct.mk R (L.obj ⟨σ p⟩) (M.obj ⟨σ p⟩)).compl₁₂ (transport L σ q p) (transport M σ r p)

open scoped Classical in
/-- The operation of `q`-cochains on `n`-chains that two continuous maps `α : Δᵖ → Δⁿ` and
`β : Δ^q → Δⁿ` of standard simplices give.  A cochain `c` sends the simplex `σ` with the coefficient
`b` to the simplex `σ ∘ α` with the coefficient `c (σ ∘ β) ⊗ b`, both factors transported to the
vertex `0` of `σ ∘ α`. -/
def evaluate {p q n : ℕ} (α : C(stdSimplex ℝ (Fin (p + 1)), stdSimplex ℝ (Fin (n + 1))))
    (β : C(stdSimplex ℝ (Fin (q + 1)), stdSimplex ℝ (Fin (n + 1)))) :
    (∀ σ : C(stdSimplex ℝ (Fin (q + 1)), X), L.obj ⟨σ (stdSimplex.vertex 0)⟩) →ₗ[R]
      (Π₀ σ : C(stdSimplex ℝ (Fin (n + 1)), X), M.obj ⟨σ (stdSimplex.vertex 0)⟩) →ₗ[R]
        Π₀ σ : C(stdSimplex ℝ (Fin (p + 1)), X), (tensor L M).obj ⟨σ (stdSimplex.vertex 0)⟩ where
  toFun c := DFinsupp.lsum R fun σ => DFinsupp.lsingle (σ.comp α) ∘ₗ
    tensorAt L M σ (α (stdSimplex.vertex 0)) (β (stdSimplex.vertex 0)) (stdSimplex.vertex 0)
      (c (σ.comp β))
  map_add' c d := DFinsupp.lhom_ext fun σ b => by
    rw [LinearMap.add_apply, DFinsupp.lsum_single, DFinsupp.lsum_single, DFinsupp.lsum_single,
      Pi.add_apply, map_add, LinearMap.comp_add, LinearMap.add_apply]
  map_smul' r c := DFinsupp.lhom_ext fun σ b => by
    rw [RingHom.id_apply, LinearMap.smul_apply, DFinsupp.lsum_single, DFinsupp.lsum_single,
      Pi.smul_apply, map_smul, LinearMap.comp_smul, LinearMap.smul_apply]

open scoped Classical in
/-- The value of the operation on one simplex with a coefficient. -/
theorem evaluate_single {p q n : ℕ}
    (α : C(stdSimplex ℝ (Fin (p + 1)), stdSimplex ℝ (Fin (n + 1))))
    (β : C(stdSimplex ℝ (Fin (q + 1)), stdSimplex ℝ (Fin (n + 1))))
    (c : ∀ σ : C(stdSimplex ℝ (Fin (q + 1)), X), L.obj ⟨σ (stdSimplex.vertex 0)⟩)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (b : M.obj ⟨σ (stdSimplex.vertex 0)⟩) :
    evaluate L M α β c (DFinsupp.single σ b) = DFinsupp.single (σ.comp α)
      (tensorAt L M σ (α (stdSimplex.vertex 0)) (β (stdSimplex.vertex 0)) (stdSimplex.vertex 0)
        (c (σ.comp β)) b) := by
  have h : evaluate L M α β c = DFinsupp.lsum R fun σ => DFinsupp.lsingle (σ.comp α) ∘ₗ
      tensorAt L M σ (α (stdSimplex.vertex 0)) (β (stdSimplex.vertex 0)) (stdSimplex.vertex 0)
        (c (σ.comp β)) := rfl
  rw [h, DFinsupp.lsum_single, LinearMap.comp_apply, DFinsupp.lsingle_apply]

/-- The value along a further map `γ` of the simplex that is kept. -/
theorem along_evaluate {p q n k : ℕ}
    (α : C(stdSimplex ℝ (Fin (p + 1)), stdSimplex ℝ (Fin (n + 1))))
    (β : C(stdSimplex ℝ (Fin (q + 1)), stdSimplex ℝ (Fin (n + 1))))
    (γ : C(stdSimplex ℝ (Fin (k + 1)), stdSimplex ℝ (Fin (p + 1))))
    (c : ∀ σ : C(stdSimplex ℝ (Fin (q + 1)), X), L.obj ⟨σ (stdSimplex.vertex 0)⟩) :
    along (tensor L M) γ ∘ₗ evaluate L M α β c = evaluate L M (α.comp γ) β c := by
  classical
  refine DFinsupp.lhom_ext fun σ b => ?_
  rw [LinearMap.comp_apply, evaluate_single, evaluate_single, along_single, transport_comp]
  refine congrArg (DFinsupp.single (σ.comp (α.comp γ))) ?_
  refine (transport_tensor L M σ _ _ _ _).trans ?_
  rw [transport_transport, transport_transport]
  rfl

/-- The value on the cochain moved along a map `γ`. -/
theorem evaluate_coalong {p q n k : ℕ}
    (α : C(stdSimplex ℝ (Fin (p + 1)), stdSimplex ℝ (Fin (n + 1))))
    (β : C(stdSimplex ℝ (Fin (q + 1)), stdSimplex ℝ (Fin (n + 1))))
    (γ : C(stdSimplex ℝ (Fin (k + 1)), stdSimplex ℝ (Fin (q + 1))))
    (c : ∀ σ : C(stdSimplex ℝ (Fin (k + 1)), X), L.obj ⟨σ (stdSimplex.vertex 0)⟩) :
    evaluate L M α β (coalong L γ c) = evaluate L M α (β.comp γ) c := by
  classical
  refine DFinsupp.lhom_ext fun σ b => ?_
  rw [evaluate_single, evaluate_single]
  refine congrArg (DFinsupp.single (σ.comp α)) ?_
  change transport L σ _ _ _ ⊗ₜ[R] _ = transport L σ _ _ _ ⊗ₜ[R] _
  rw [coalong_apply, transport_comp, transport_transport]
  rfl

/-- The value on the chain moved along a map `γ`. -/
theorem evaluate_along {p q n k : ℕ}
    (α : C(stdSimplex ℝ (Fin (p + 1)), stdSimplex ℝ (Fin (k + 1))))
    (β : C(stdSimplex ℝ (Fin (q + 1)), stdSimplex ℝ (Fin (k + 1))))
    (γ : C(stdSimplex ℝ (Fin (k + 1)), stdSimplex ℝ (Fin (n + 1))))
    (c : ∀ σ : C(stdSimplex ℝ (Fin (q + 1)), X), L.obj ⟨σ (stdSimplex.vertex 0)⟩) :
    evaluate L M α β c ∘ₗ along M γ = evaluate L M (γ.comp α) (γ.comp β) c := by
  classical
  refine DFinsupp.lhom_ext fun σ b => ?_
  rw [LinearMap.comp_apply, along_single, evaluate_single, evaluate_single]
  refine congrArg (DFinsupp.single (σ.comp (γ.comp α))) ?_
  change transport L (σ.comp γ) _ _ _ ⊗ₜ[R] transport M (σ.comp γ) _ _ _ = _
  rw [transport_comp, transport_comp, transport_transport]
  rfl

end Published2.LocalCoefficients
