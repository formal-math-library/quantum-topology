/-
Linear maps between spaces of sections that respect zeros.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.Rank

/-!
# Linear maps of sections and maps of bundles

A linear map from the sections of one flat unitary bundle to those of another, which keeps the zeros
of sections at sufficiently many points, is given by a map of the bundles.  For the graph of the map
is a space of sections of the direct sum, its generic rank is that of the first bundle, and it is so
large that its values lie in a constant subspace, the graph of a matrix.

## Main definitions

* `LaszloTheta.pairEquiv`: two vectors as one.
* `LaszloTheta.sumSystem`: the direct sum of two systems of multipliers.

## Main results

* `LaszloTheta.exists_intertwiner`: the map of bundles.
-/

noncomputable section

open Set Filter Function Module
open Matrix (unitaryGroup)
open scoped Matrix MatrixGroups Topology
open FlatConnection UpperHalfPlane LaszloLoops QuantumRep.SUn

namespace LaszloTheta

variable {g n M M' : ℕ}

/-- Two vectors as one. -/
def pairEquiv (M M' : ℕ) : ((Fin M → ℂ) × (Fin M' → ℂ)) ≃ₗ[ℂ] (Fin (M + M') → ℂ) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin M) (Fin M') ℂ ℂ).symm ≪≫ₗ
    LinearEquiv.funCongrLeft ℂ ℂ finSumFinEquiv.symm

/-- The direct sum of two systems of multipliers. -/
def sumSystem (R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ)
    (R' : Fin g × Fin 2 → Matrix (Fin M') (Fin M') ℂ) (x : Fin g × Fin 2) :
    Matrix (Fin (M + M')) (Fin (M + M')) ℂ :=
  (Matrix.fromBlocks (R x) 0 0 (R' x)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)} {R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ}
  {R' : Fin g × Fin 2 → Matrix (Fin M') (Fin M') ℂ}

/-- The direct sum acts on each of two vectors. -/
theorem sumSystem_mulVec (x : Fin g × Fin 2) (v : Fin M → ℂ) (v' : Fin M' → ℂ) :
    sumSystem R R' x *ᵥ pairEquiv M M' (v, v') = pairEquiv M M' (R x *ᵥ v, R' x *ᵥ v') := by
  have h1 : ∀ v v', pairEquiv M M' (v, v') = Sum.elim v v' ∘ finSumFinEquiv.symm := fun _ _ => rfl
  rw [sumSystem, Matrix.submatrix_mulVec_equiv, h1, h1, comp_assoc, Equiv.symm_symm,
    Equiv.symm_comp_self, comp_id, Matrix.fromBlocks_mulVec]
  simp

/-- The direct sum of unitary systems is unitary. -/
theorem sumSystem_mem (hR : ∀ x, R x ∈ unitaryGroup (Fin M) ℂ)
    (hR' : ∀ x, R' x ∈ unitaryGroup (Fin M') ℂ) (x : Fin g × Fin 2) :
    sumSystem R R' x ∈ unitaryGroup (Fin (M + M')) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, sumSystem, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply]
  have h1 := Matrix.mem_unitaryGroup_iff.1 (hR x)
  have h2 := Matrix.mem_unitaryGroup_iff.1 (hR' x)
  rw [Matrix.star_eq_conjTranspose] at h1 h2
  simp [h1, h2]

/-- Sections of two bundles as a section of their sum. -/
theorem pair_mem_polarSections {f : ℂ → Fin M → ℂ} {f' : ℂ → Fin M' → ℂ}
    (hf : f ∈ polarSections h R n) (hf' : f' ∈ polarSections h R' n) :
    (fun z => pairEquiv M M' (f z, f' z)) ∈ polarSections h (sumSystem R R') n := by
  obtain ⟨b, hb, hfb⟩ := hf.2.2.2
  obtain ⟨b', hb', hfb'⟩ := hf'.2.2.2
  refine ⟨fun i => ?_, fun x z hz => ?_, fun z hz => ?_, fun s => pairEquiv M M' (b s, b' s), ?_,
    ?_⟩
  · obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
    · simpa [pairEquiv] using hf.1 i
    · simpa [pairEquiv] using hf'.1 i
  · simp only [hf.2.1 x z hz, hf'.2.1 x z hz, sumSystem_mulVec]
  · simp only [hf.2.2.1 z hz, hf'.2.2.1 z hz]
    exact map_zero (pairEquiv M M')
  · exact ((pairEquiv M M').toLinearMap.toContinuousLinearMap.analyticAt _).comp (hb.prod hb')
  · filter_upwards [hfb, hfb'] with s hs hs'
    rw [← map_smul, Prod.smul_mk, hs, hs']

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {P : ℂ → X}
  [CompactSpace X] [ConnectedSpace X]

/-- **A linear map of sections that respects zeros is a map of bundles.** -/
theorem exists_intertwiner (hP : IsUniformisation h P)
    (hc : h (SurfaceGroupExtension.centre g) = 1) (hR : ∀ x, R x ∈ unitaryGroup (Fin M) ℂ)
    (hR' : ∀ x, R' x ∈ unitaryGroup (Fin M') ℂ)
    (hF : ∀ {k : ℕ} {u : Fin k → ℂ → Fin (M + M') → ℂ}, IsSectionFrame h (sumSystem R R') n u →
      finrank ℂ ↥(polarSections h (sumSystem R R') n ⊓ Submodule.pi univ (frameSpan u)) ≤
        k * functionCount h n ∧
      (k * functionCount h n ≤
          finrank ℂ ↥(polarSections h (sumSystem R R') n ⊓ Submodule.pi univ (frameSpan u)) →
        ∃ W : Submodule ℂ (Fin (M + M') → ℂ), finrank ℂ W = k ∧
          (∀ x, ∀ v ∈ W, sumSystem R R' x *ᵥ v ∈ W) ∧
          ∀ f ∈ polarSections h (sumSystem R R') n ⊓ Submodule.pi univ (frameSpan u),
            ∀ z, f z ∈ W))
    (hdim : finrank ℂ (polarSections h R n) = M * functionCount h n)
    {F : polarSections h R n →ₗ[ℂ] polarSections h R' n} (hF0 : F ≠ 0) {q : ℕ} {x : Fin q → ℍ}
    (hx : InDifferentOrbits h x) (hq : (M + 1) * n < q)
    (hxF : ∀ i f, f.1 (x i) = 0 → (F f).1 (x i) = 0) :
    ∃ A : Matrix (Fin M') (Fin M) ℂ, A ≠ 0 ∧ ∀ x, R' x * A = A * R x := by
  have hfin := finiteDimensional_polarSections (n := n) hP hc hR
  have hRR := sumSystem_mem hR hR'
  have hfin' := finiteDimensional_polarSections (n := n) hP hc hRR
  have hfin'' := fun V : ℂ → Submodule ℂ (Fin (M + M') → ℂ) =>
    Submodule.finiteDimensional_inf_left (polarSections h (sumSystem R R') n)
      (Submodule.pi univ V)
  let G : polarSections h R n →ₗ[ℂ] ℂ → Fin (M + M') → ℂ :=
    { toFun := fun f z => pairEquiv M M' (f.1 z, (F f).1 z)
      map_add' := fun f f' => funext fun z => by
        rw [map_add]
        exact (pairEquiv M M').map_add (f.1 z, (F f).1 z) (f'.1 z, (F f').1 z)
      map_smul' := fun a f => funext fun z => by
        rw [map_smul]
        exact (pairEquiv M M').map_smul a (f.1 z, (F f).1 z) }
  have hGinj : Injective G := fun f f' hff => Subtype.ext (funext fun z =>
    congrArg Prod.fst ((pairEquiv M M').injective (congrFun hff z)))
  have hG0 : ∀ i f, f.1 (x i) = 0 → G f (x i) = 0 := fun i f hf => by
    change pairEquiv M M' (f.1 (x i), (F f).1 (x i)) = 0
    rw [hf, hxF i f hf]
    exact map_zero (pairEquiv M M')
  obtain ⟨k, -, u, hu, huG, hGu, -⟩ := exists_frame hP (S := LinearMap.range G) (by
    rintro _ ⟨f, rfl⟩
    exact pair_mem_polarSections f.2 (F f).2)
  choose f hfu using huG
  obtain rfl : (fun a => G (f a)) = u := funext hfu
  have key : ∀ {j : ℕ} (v : Fin j → polarSections h R n), j ≤ M + 1 →
      IsSectionFrame h (sumSystem R R') n (fun a => G (v a)) →
      ∃ i, LinearIndependent ℂ (fun a => G (v a) (x i)) ∧
        LinearIndependent ℂ fun a => (v a).1 (x i) := fun {j} v hj hv => by
    obtain ⟨i, hi⟩ : ∃ i, LinearIndependent ℂ fun a => G (v a) (x i) := by
      by_contra! hall
      have h1 := (Nat.card_congr (Equiv.subtypeUnivEquiv hall)).symm.trans_le
        (hv.card_le hP hc hRR hx)
      rw [Nat.card_fin] at h1
      exact (h1.trans (Nat.mul_le_mul_right n hj)).not_gt hq
    refine ⟨i, hi, Fintype.linearIndependent_iff.2 fun c hc0 =>
      Fintype.linearIndependent_iff.1 hi c ?_⟩
    have h1 := hG0 i (∑ a, c a • v a) (by simpa [Finset.sum_apply] using hc0)
    simpa [Finset.sum_apply] using h1
  have hk : k ≤ M := by
    by_contra! hlt
    obtain ⟨z, hz, hu₀⟩ := hu.exists_linearIndependent
    obtain ⟨i, -, hi⟩ := key (fun a => f (Fin.castLE hlt a)) le_rfl
      ⟨fun a => hu.mem _, z, hz, hu₀.comp _ (Fin.castLE_injective hlt)⟩
    simpa using hi.fintype_card_le_finrank
  obtain ⟨φ, hφ⟩ : ∃ φ, F φ ≠ 0 := by
    by_contra! hall
    exact hF0 (LinearMap.ext hall)
  have hMk : M * functionCount h n ≤ finrank ℂ
      ↥(polarSections h (sumSystem R R') n ⊓ Submodule.pi univ (frameSpan fun a => G (f a))) := by
    rw [← hdim, ← LinearMap.finrank_range_of_inj hGinj]
    exact Submodule.finrank_mono hGu
  obtain ⟨h1, h2⟩ := hF hu
  obtain rfl : k = M := by
    have hpos : 0 < M * functionCount h n := by
      rw [← hdim]
      exact finrank_pos_iff_exists_ne_zero.2 ⟨φ, fun h0 => hφ (by rw [h0, map_zero])⟩
    exact hk.antisymm (Nat.le_of_mul_le_mul_right (hMk.trans h1) (Nat.pos_of_mul_pos_left hpos))
  obtain ⟨W, hWk, hWR, hWf⟩ := h2 hMk
  obtain ⟨i, hi, -⟩ := key f (Nat.le_succ _) hu
  have hGW : ∀ ψ z, G ψ z ∈ W := fun ψ z => hWf _ (hGu ⟨ψ, rfl⟩) z
  have hW : (LinearMap.range G).map (LinearMap.proj (x i : ℂ)) = W := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro _ ⟨_, ⟨ψ, rfl⟩, rfl⟩
      exact hGW ψ _
    · refine (hWk.trans ((Fintype.card_fin k).symm.trans (finrank_span_eq_card hi).symm)).trans_le
        (Submodule.finrank_mono (Submodule.span_le.2 ?_))
      rintro _ ⟨a, rfl⟩
      exact ⟨_, ⟨f a, rfl⟩, rfl⟩
  let π : W →ₗ[ℂ] (Fin k → ℂ) × (Fin M' → ℂ) := (pairEquiv k M').symm.toLinearMap ∘ₗ W.subtype
  have hπ : ∀ ψ z, π ⟨G ψ z, hGW ψ z⟩ = (ψ.1 z, (F ψ).1 z) := fun ψ z =>
    (pairEquiv k M').symm_apply_apply _
  have hinj : Injective (LinearMap.fst ℂ _ _ ∘ₗ π) := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 ?_)
    rintro ⟨w, hw⟩ hw0
    obtain ⟨_, ⟨ψ, rfl⟩, rfl⟩ := hW.ge hw
    exact Subtype.ext (hG0 i ψ ((congrArg Prod.fst (hπ ψ (x i))).symm.trans hw0))
  let E := LinearMap.linearEquivOfInjective _ hinj (by simpa using hWk)
  set A := LinearMap.toMatrix' (LinearMap.snd ℂ _ _ ∘ₗ π ∘ₗ E.symm.toLinearMap)
  have hA : ∀ w, A *ᵥ (π w).1 = (π w).2 := fun w => by
    rw [LinearMap.toMatrix'_mulVec]
    exact congrArg (fun w => (π w).2) (E.symm_apply_apply w)
  refine ⟨A, fun h0 => hφ (Subtype.ext (funext fun z => ?_)), fun y =>
    Matrix.mulVec_injective (funext fun v => ?_)⟩
  · have h3 := hA ⟨G φ z, hGW φ z⟩
    rw [hπ, h0, Matrix.zero_mulVec] at h3
    exact h3.symm
  · obtain ⟨w, rfl⟩ := E.surjective v
    have h3 : π ⟨_, hWR y w.1 w.2⟩ = (R y *ᵥ (π w).1, R' y *ᵥ (π w).2) := by
      refine (pairEquiv k M').symm_apply_eq.2 ?_
      rw [← sumSystem_mulVec]
      exact congrArg (sumSystem R R' y *ᵥ ·) ((pairEquiv k M').apply_symm_apply w.1).symm
    have h4 := hA ⟨_, hWR y w.1 w.2⟩
    rw [h3] at h4
    change (R' y * A) *ᵥ (π w).1 = (A * R y) *ᵥ (π w).1
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA, h4]

end LaszloTheta
