/-
Squared phases of bundles over submanifolds of products with planes.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.LiftedVolume

/-!
# Squared phases of bundles over planes

The points over a subset of the product of a space with planes are lifted to another space, with the
same planes.  If the volume forms of the spaces are proportional on lifted vectors and two others,
then so are those of the products.

## Main definitions

* `SymplecticKhovanov.mapFst N D`: the vectors along a linear map.

## Main results

* `SymplecticKhovanov.planeVolume_mapFst`: the volume form.
* `SymplecticKhovanov.exists_phase_mapFst`: the squared phases.
* `SymplecticKhovanov.exists_phase_map`: the squared phases along a map of the first factors.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Module FurtherProofs.SeidelSmith Set

noncomputable section

namespace SymplecticKhovanov

variable {d N : ℕ} {E₀ E : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {η₀ : E₀ → E₀ [⋀^Fin d]→ₗ[ℂ] ℂ}

/-- The indices of the vectors over a product, and of two other vectors. -/
def pairIndex (d N : ℕ) : Fin (d + 2 + N) ≃ Fin (d + N) ⊕ Fin 2 :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
      ((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))))))

theorem sumElim_comp_pairIndex {X : Type*} (v : Fin d → X) (w : Fin N → X) (m : Fin 2 → X) :
    Sum.elim (Fin.append v w) m ∘ pairIndex d N = Fin.append (Fin.append v m) w := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [pairIndex]
  · simp [pairIndex]

/-- Vectors of a product with planes along a linear map of the first factors. -/
def mapFst (N : ℕ) (D : E₀ →ₗ[ℂ] E) : PlaneSpace E₀ N →ₗ[ℂ] PlaneSpace E N :=
  (WithLp.linearEquiv 2 ℂ (E × EuclideanSpace ℂ (Fin N))).symm.toLinearMap ∘ₗ D.prodMap .id ∘ₗ
    (WithLp.linearEquiv 2 ℂ (E₀ × EuclideanSpace ℂ (Fin N))).toLinearMap

/-- **The volume form** on vectors along a linear map and two others. -/
theorem planeVolume_mapFst {η : E → E [⋀^Fin (d + 2)]→ₗ[ℂ] ℂ} {T : Submodule ℂ E₀}
    [FiniteDimensional ℂ T] (hT : finrank ℂ T = d) {D : E₀ →ₗ[ℂ] E} {m : Fin 2 → E} {κ : ℂ}
    {p : PlaneSpace E₀ N} {q : PlaneSpace E N} (hκ : ∀ v : Fin d → E₀, (∀ i, v i ∈ T) →
      η q.fst (Fin.append (fun i => D (v i)) m) = κ * η₀ p.fst v)
    {x : Fin (d + N) → PlaneSpace E₀ N} (hx : ∀ i, (x i).fst ∈ T) : planeVolume N η q (Sum.elim
      (fun i => mapFst N D (x i)) (fun i => planePoint (m i) 0) ∘ pairIndex d N) =
        κ * planeVolume N η₀ p x := by
  let j : T × EuclideanSpace ℂ (Fin N) →ₗ[ℂ] PlaneSpace E₀ N :=
    (WithLp.linearEquiv 2 ℂ (E₀ × EuclideanSpace ℂ (Fin N))).symm.toLinearMap ∘ₗ
      T.subtype.prodMap .id
  let b := finBasisOfFinrankEq ℂ T hT
  let B : Basis (Fin (d + N)) ℂ (T × EuclideanSpace ℂ (Fin N)) :=
    (b.prod (EuclideanSpace.basisFun (Fin N) ℂ).toBasis).reindex finSumFinEquiv
  let z : Fin 2 → PlaneSpace E N := fun i => planePoint (m i) 0
  let f := (fixVectors ((planeVolume N η q).domDomCongr (pairIndex d N)) z).compLinearMap
    (mapFst N D ∘ₗ j)
  let g := (planeVolume N η₀ p).compLinearMap j
  have hB : j ∘ B = Fin.append (fun i => WithLp.toLp 2 ((b i : E₀), 0)) fun k =>
      WithLp.toLp 2 (0, EuclideanSpace.single k 1) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun k => ?_) i <;> simp [B, j]
  have h1 : g B = η₀ p.fst fun i => b i := by
    have h1 := planeVolume_append (η := η₀) p (fun i => (b i : E₀)) 1
    rw [← hB, one_pow, one_mul] at h1
    exact h1
  have h2 : f B = κ * g B := by
    have h2 := planeVolume_append (η := η) q (Fin.append (fun i => D (b i)) m) 1
    rw [hκ _ fun i => (b i).2, one_pow, one_mul] at h2
    rw [h1, ← h2]
    change planeVolume N η q (Sum.elim (mapFst N D ∘ j ∘ B) z ∘ pairIndex d N) = _
    have h3 : mapFst N D ∘ j ∘ B = Fin.append (fun i => WithLp.toLp 2 (D (b i), 0)) fun k =>
        WithLp.toLp 2 (0, EuclideanSpace.single k 1) := by
      rw [hB]
      funext i
      refine Fin.addCases (fun i => ?_) (fun k => ?_) i <;> simp [mapFst]
    rw [h3, sumElim_comp_pairIndex]
    refine congrArg _ (congrArg (Fin.append · _) (funext fun i => ?_))
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Fin.append_left]
    · rw [Fin.append_right, Fin.append_right]
      rfl
  let y : Fin (d + N) → T × EuclideanSpace ℂ (Fin N) := fun i => (⟨(x i).fst, hx i⟩, (x i).snd)
  have h3 : f y = κ * g y := by
    rw [show f = κ • g by rw [f.eq_smul_basis_det B, g.eq_smul_basis_det B, h2, smul_smul]]
    rfl
  have h4 : j ∘ y = x := rfl
  have h5 : f y = planeVolume N η q (Sum.elim (mapFst N D ∘ j ∘ y) z ∘ pairIndex d N) := rfl
  have h6 : g y = planeVolume N η₀ p (j ∘ y) := rfl
  rw [h5, h6, h4] at h3
  exact h3

/-- **The squared phase of planes along a linear map.** -/
theorem exists_phase_mapFst [FiniteDimensional ℂ E] {η : E → E [⋀^Fin (d + 2)]→ₗ[ℂ] ℂ}
    {T : Submodule ℂ E₀} [FiniteDimensional ℂ T] (hT : finrank ℂ T = d) {D : E₀ →ₗ[ℂ] E}
    {m : Fin 2 → E} {κ : ℂ} (h0 : κ ≠ 0) {p : PlaneSpace E₀ N} {q : PlaneSpace E N}
    (hκ : ∀ v : Fin d → E₀, (∀ i, v i ∈ T) →
      η q.fst (Fin.append (fun i => D (v i)) m) = κ * η₀ p.fst v)
    {Λ : Submodule ℝ (PlaneSpace E₀ N)} {u : Circle} (hu : HasSquaredPhase (planeVolume N η₀ p) Λ u)
    (hΛ : ∀ x ∈ Λ, x.fst ∈ T) {S : Submodule ℝ (PlaneSpace E N)} (hS : finrank ℝ S = d + 2 + N)
    (h1 : ∀ x ∈ Λ, mapFst N D x ∈ S) (h2 : ∀ i, planePoint (m i) 0 ∈ S) :
    ∃ z : Circle, HasSquaredPhase (planeVolume N η q) S z ∧
      (z : ℂ) = κ ^ 2 / (‖κ‖ : ℂ) ^ 2 * u := by
  obtain ⟨b, hb, hub⟩ := hu
  have h3 := planeVolume_mapFst hT hκ (x := fun i => (b i : PlaneSpace E₀ N)) fun i => hΛ _ (b i).2
  obtain ⟨z, hz, hz'⟩ := exists_phase_of_mem hS (fun i => by
    rw [comp_apply]
    rcases pairIndex d N i with i | i
    exacts [h1 _ (b i).2, h2 i]) (h3.trans_ne (mul_ne_zero h0 hb))
  refine ⟨z, hz, ?_⟩
  rw [hz', h3, hub, norm_mul, Complex.ofReal_mul, mul_pow, mul_pow _ (‖_‖ : ℂ), mul_div_mul_comm]

/-- The first factors of tangent vectors. -/
theorem fst_mem_tangent {Y : Set E} {V : Set (PlaneSpace E N)} (h : V ⊆ overPlanes Y N)
    {p x : PlaneSpace E N} (hx : x ∈ tangent V p) : x.fst ∈ tangent Y p.fst := by
  have h1 := fderiv_mem_tangent
    (WithLp.fstL 2 ℝ E (EuclideanSpace ℂ (Fin N))).differentiableAt h hx
  rwa [ContinuousLinearMap.fderiv] at h1

/-- The tangent vectors along a map of the first factors. -/
theorem mapFst_mem_tangent {s : E₀ → E} {p : PlaneSpace E₀ N} (hs : DifferentiableAt ℂ s p.fst)
    {V : Set (PlaneSpace E₀ N)} {W : Set (PlaneSpace E N)}
    (h : ∀ q ∈ V, planePoint (s q.fst) q.snd ∈ W) {x : PlaneSpace E₀ N} (hx : x ∈ tangent V p) :
    mapFst N (fderiv ℂ s p.fst).toLinearMap x ∈ tangent W (planePoint (s p.fst) p.snd) := by
  have h1 := (WithLp.prodContinuousLinearEquiv 2 ℝ E
    (EuclideanSpace ℂ (Fin N))).symm.toContinuousLinearMap.hasFDerivAt.comp p
      (((hs.hasFDerivAt.restrictScalars ℝ).comp p
        (WithLp.fstL 2 ℝ E₀ (EuclideanSpace ℂ (Fin N))).hasFDerivAt).prodMk
          (WithLp.sndL 2 ℝ E₀ (EuclideanSpace ℂ (Fin N))).hasFDerivAt)
  have h2 := fderiv_mem_tangent h1.differentiableAt h hx
  rw [h1.fderiv] at h2
  exact h2

/-- **The squared phases along a map of the first factors.** -/
theorem exists_phase_map [FiniteDimensional ℂ E] {η : E → E [⋀^Fin (d + 2)]→ₗ[ℂ] ℂ} {Y : Set E₀}
    {V : Set (PlaneSpace E₀ N)} (hV : V ⊆ overPlanes Y N) {W : Set (PlaneSpace E N)} {s : E₀ → E}
    (hW : ∀ q ∈ V, planePoint (s q.fst) q.snd ∈ W) {p : PlaneSpace E₀ N}
    (hs : DifferentiableAt ℂ s p.fst) {T : Submodule ℂ E₀} [FiniteDimensional ℂ T]
    (hT : finrank ℂ T = d) (hTY : ∀ v ∈ tangent Y p.fst, v ∈ T) {m : Fin 2 → E}
    (hm : ∀ i, m i ∈ tangent {y | planePoint y p.snd ∈ W} (s p.fst)) {κ : ℂ} (h0 : κ ≠ 0)
    (hκ : ∀ v : Fin d → E₀, (∀ i, v i ∈ T) →
      η (s p.fst) (Fin.append (fun i => fderiv ℂ s p.fst (v i)) m) = κ * η₀ p.fst v) {u : Circle}
    (hu : HasSquaredPhase (planeVolume N η₀ p) (tangent V p) u) {q : PlaneSpace E N}
    (hq : q = planePoint (s p.fst) p.snd) (hd : finrank ℝ (tangent W q) = d + 2 + N) :
    ∃ z : Circle, HasSquaredPhase (planeVolume N η q) (tangent W q) z ∧
      (z : ℂ) = κ ^ 2 / (‖κ‖ : ℂ) ^ 2 * u := by
  subst hq
  exact exists_phase_mapFst hT h0 hκ hu (fun x hx => hTY _ (fst_mem_tangent hV hx)) hd
    (fun x => mapFst_mem_tangent hs hW) fun i => mem_tangent_of_planePoint (fun y hy => hy) (hm i)

end SymplecticKhovanov
