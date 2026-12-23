/-
Volume forms of products with planes on lifted vectors.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Volume.Phase
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.TracePhases

/-!
# Volume forms on lifted vectors

The points over a subset of the product of a space with planes are lifted to another space and one
more plane.  If the volume forms of the spaces are proportional on lifted vectors and two others,
then so are those of the products, and the squared phases of the tangent spaces differ by that of
the factor.

## Main definitions

* `SymplecticKhovanov.liftPlane N D`: the lift of vectors.

## Main results

* `SymplecticKhovanov.planeVolume_lift`: the volume form on lifted vectors.
* `SymplecticKhovanov.exists_phase_lift`: the squared phases.
-/

open EmbeddedKahler Function Module FurtherProofs.SeidelSmith Set

noncomputable section

namespace SymplecticKhovanov

variable {d N : ℕ} {E₀ E : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {η₀ : E₀ → E₀ [⋀^Fin d]→ₗ[ℂ] ℂ}

/-- The alternating map with fixed values of some variables. -/
def fixVectors {M V ι κ : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup V] [Module ℂ V]
    (f : M [⋀^ι ⊕ κ]→ₗ[ℂ] V) (v : κ → M) : M [⋀^ι]→ₗ[ℂ] V where
  toFun u := f (Sum.elim u v)
  map_update_add' u i x y := by
    classical
    simp only [← Sum.update_elim_inl]
    exact f.map_update_add _ _ _ _
  map_update_smul' u i x y := by
    classical
    simp only [← Sum.update_elim_inl]
    exact f.map_update_smul _ _ _ _
  map_eq_zero_of_eq' u i j h hij :=
    f.map_eq_zero_of_eq (Sum.elim u v) (i := .inl i) (j := .inl j) h (by simpa using hij)

/-- Vectors over the product with planes as vectors over the product with one more. -/
def liftPlane (N : ℕ) (D : E₀ →ₗ[ℂ] E) : PlaneSpace E₀ N →ₗ[ℂ] PlaneSpace E (N + 1) where
  toFun x := planePoint (D x.fst) (Fin.snoc (α := fun _ => ℂ) x.snd 0)
  map_add' x y := by
    refine WithLp.ofLp_injective 2 (Prod.ext (map_add D _ _) (PiLp.ext fun i => ?_))
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [planePoint]
  map_smul' c x := by
    refine WithLp.ofLp_injective 2 (Prod.ext (map_smul D _ _) (PiLp.ext fun i => ?_))
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [planePoint]

/-- The indices of the vectors over a product, and of the other vectors. -/
def splitIndex (d N : ℕ) : Fin (d + 2 + (N + 1)) ≃ Fin (d + N) ⊕ (Fin 2 ⊕ Fin 1) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
    ((Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))))

theorem sumElim_comp_splitIndex {X : Type*} (v : Fin d → X) (w : Fin N → X) (m : Fin 2 → X)
    (z : Fin 1 → X) : Sum.elim (Fin.append v w) (Sum.elim m z) ∘ splitIndex d N =
      Fin.append (Fin.append v m) (Fin.append w z) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [splitIndex]

/-- **The volume form on lifted vectors.** -/
theorem planeVolume_lift {η : E → E [⋀^Fin (d + 2)]→ₗ[ℂ] ℂ} {T : Submodule ℂ E₀}
    [FiniteDimensional ℂ T] (hT : finrank ℂ T = d) {D : E₀ →ₗ[ℂ] E} {m : Fin 2 → E} {κ : ℂ}
    {p : PlaneSpace E₀ N} {q : PlaneSpace E (N + 1)} (hκ : ∀ v : Fin d → E₀, (∀ i, v i ∈ T) →
      η q.fst (Fin.append (fun i => D (v i)) m) = κ * η₀ p.fst v)
    {x : Fin (d + N) → PlaneSpace E₀ N}
    (hx : ∀ i, (x i).fst ∈ T) (ζ : ℂ) : planeVolume (N + 1) η q (Sum.elim
      (fun i => liftPlane N D (x i)) (Sum.elim (fun i => planePoint (m i) 0)
        fun _ => planePoint 0 (Pi.single (Fin.last N) ζ)) ∘ splitIndex d N) =
      κ * ζ * planeVolume N η₀ p x := by
  let j : T × EuclideanSpace ℂ (Fin N) →ₗ[ℂ] PlaneSpace E₀ N :=
    (WithLp.linearEquiv 2 ℂ (E₀ × EuclideanSpace ℂ (Fin N))).symm.toLinearMap ∘ₗ
      T.subtype.prodMap .id
  let b := finBasisOfFinrankEq ℂ T hT
  let B : Basis (Fin (d + N)) ℂ (T × EuclideanSpace ℂ (Fin N)) :=
    (b.prod (EuclideanSpace.basisFun (Fin N) ℂ).toBasis).reindex finSumFinEquiv
  let z : Fin 2 ⊕ Fin 1 → PlaneSpace E (N + 1) := Sum.elim (fun i => planePoint (m i) 0)
    fun _ => planePoint 0 (Pi.single (Fin.last N) ζ)
  let f := (fixVectors ((planeVolume (N + 1) η q).domDomCongr (splitIndex d N)) z).compLinearMap
    (liftPlane N D ∘ₗ j)
  let g := (planeVolume N η₀ p).compLinearMap j
  have hB : j ∘ B = Fin.append (fun i => WithLp.toLp 2 ((b i : E₀), 0)) fun k =>
      WithLp.toLp 2 (0, EuclideanSpace.single k 1) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun k => ?_) i <;> simp [B, j]
  have h1 : g B = η₀ p.fst fun i => b i := by
    have h1 := planeVolume_append (η := η₀) p (fun i => (b i : E₀)) 1
    rw [← hB, one_pow, one_mul] at h1
    exact h1
  have h2 : f B = κ * ζ * g B := by
    have h2 := planeVolume_append_single (η := η) q (Fin.append (fun i => D (b i)) m)
      (Fin.snoc (α := fun _ => ℂ) (fun _ => 1) ζ)
    rw [hκ _ fun i => (b i).2, Fin.prod_univ_castSucc] at h2
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Finset.prod_const_one, one_mul] at h2
    rw [h1, mul_comm κ, mul_assoc, ← h2]
    show planeVolume (N + 1) η q (Sum.elim (liftPlane N D ∘ j ∘ B) z ∘ splitIndex d N) = _
    rw [hB]
    have h3 : liftPlane N D ∘ Fin.append (fun i => WithLp.toLp 2 ((b i : E₀), 0))
        (fun k => WithLp.toLp 2 (0, EuclideanSpace.single k 1)) = Fin.append
          (fun i => WithLp.toLp 2 (D (b i), 0)) fun k =>
            WithLp.toLp 2 (0, EuclideanSpace.single k.castSucc 1) := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun k => ?_) i
      · simp only [comp_apply, Fin.append_left]
        refine WithLp.ofLp_injective 2 (Prod.ext rfl (PiLp.ext fun i => ?_))
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [liftPlane, planePoint]
      · simp only [comp_apply, Fin.append_right]
        refine WithLp.ofLp_injective 2 (Prod.ext (map_zero D) (PiLp.ext fun i => ?_))
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp [liftPlane, planePoint, Fin.ext_iff, k.isLt.ne']
        · by_cases h : i = k <;> simp [liftPlane, planePoint, h]
    rw [h3, sumElim_comp_splitIndex]
    refine congrArg _ (funext fun i => ?_)
    refine Fin.addCases (fun i => ?_) (fun k => ?_) i
    · rw [Fin.append_left, Fin.append_left]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left, Fin.append_left]
      · rw [Fin.append_right, Fin.append_right]
        rfl
    · rw [Fin.append_right, Fin.append_right]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      · rw [Fin.append_left]
        show _ = WithLp.toLp 2 ((0 : E), EuclideanSpace.single i.castSucc
          (Fin.snoc (α := fun _ => ℂ) (fun _ => 1) ζ i.castSucc))
        rw [Fin.snoc_castSucc]
      · rw [Fin.append_right, show Fin.natAdd N i = Fin.last N from Fin.ext (by simp),
          Fin.snoc_last]
        rfl
  have h3 : f = (κ * ζ) • g := by
    rw [f.eq_smul_basis_det B, g.eq_smul_basis_det B, h2, smul_smul]
  exact DFunLike.congr_fun h3 fun i => (⟨(x i).fst, hx i⟩, (x i).snd)

/-- **The squared phase of lifted planes.** -/
theorem exists_phase_lift [FiniteDimensional ℂ E] {η : E → E [⋀^Fin (d + 2)]→ₗ[ℂ] ℂ}
    {T : Submodule ℂ E₀} [FiniteDimensional ℂ T] (hT : finrank ℂ T = d) {D : E₀ →ₗ[ℂ] E}
    {m : Fin 2 → E} {κ : ℂ} {p : PlaneSpace E₀ N} {q : PlaneSpace E (N + 1)}
    (hκ : ∀ v : Fin d → E₀, (∀ i, v i ∈ T) →
      η q.fst (Fin.append (fun i => D (v i)) m) = κ * η₀ p.fst v)
    {Λ : Submodule ℝ (PlaneSpace E₀ N)} {u : Circle} (hu : HasSquaredPhase (planeVolume N η₀ p) Λ u)
    (hΛ : ∀ x ∈ Λ, x.fst ∈ T) {S : Submodule ℝ (PlaneSpace E (N + 1))}
    (hS : finrank ℝ S = d + 2 + (N + 1)) (h1 : ∀ x ∈ Λ, liftPlane N D x ∈ S)
    (h2 : ∀ i, planePoint (m i) 0 ∈ S) {ζ : ℂ}
    (h3 : planePoint 0 (Pi.single (Fin.last N) ζ) ∈ S) (h0 : κ * ζ ≠ 0) :
    ∃ z : Circle, HasSquaredPhase (planeVolume (N + 1) η q) S z ∧
      (z : ℂ) = (κ * ζ) ^ 2 / (‖κ * ζ‖ : ℂ) ^ 2 * u := by
  obtain ⟨b, hb, hub⟩ := hu
  have h4 := planeVolume_lift hT hκ (x := fun i => (b i : PlaneSpace E₀ N))
    (fun i => hΛ _ (b i).2) ζ
  obtain ⟨z, hz, hz'⟩ := exists_phase_of_mem hS (fun i => by
    rw [comp_apply]
    rcases splitIndex d N i with i | i | i
    exacts [h1 _ (b i).2, h2 i, h3]) (h4.trans_ne (mul_ne_zero h0 hb))
  refine ⟨z, hz, ?_⟩
  rw [hz', h4, hub, norm_mul, Complex.ofReal_mul, mul_pow, mul_pow _ (‖_‖ : ℂ), mul_div_mul_comm]

end SymplecticKhovanov
