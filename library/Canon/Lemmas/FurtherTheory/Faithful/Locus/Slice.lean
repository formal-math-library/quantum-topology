/-
Slices for the conjugation of tuples in SU(n) with a fixed value at the relator.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Relator
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.QuantumRep.SUn.HarmonicPair

/-!
# Slices for conjugation

Near an irreducible tuple whose value at the relator is central, every tuple with the same value
at the relator is conjugate to a tuple of a slice, a smooth family over a Euclidean space of the
dimension of the moduli space; the point of the slice and the conjugating matrix depend smoothly
on the tuple.

## Main results

* `FurtherTheory.Faithful.relatorMap_orbitMap`: infinitesimal conjugations keep the relator.
* `FurtherTheory.Faithful.exists_slice`: the slice.
-/

open Filter Topology Matrix FlatConnection Set QuantumRep.SUn
open scoped ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ}

/-- A tuple conjugated by a matrix. -/
def conjTuple (k : specialUnitaryGroup (Fin n) ℂ) (a : Tuple g n) : Tuple g n :=
  fun x => k * a x * k⁻¹

/-- Conjugation by the identity. -/
@[simp] theorem conjTuple_one (a : Tuple g n) : conjTuple 1 a = a := funext fun x => by
  simp [conjTuple]

/-- Conjugations compose. -/
theorem conjTuple_mul (k l : specialUnitaryGroup (Fin n) ℂ) (a : Tuple g n) :
    conjTuple (k * l) a = conjTuple k (conjTuple l a) := funext fun x => by
  simp [conjTuple, mul_assoc]

/-- The value of a conjugated tuple at a word. -/
theorem lift_conjTuple (k : specialUnitaryGroup (Fin n) ℂ) (a : Tuple g n)
    (w : FreeGroup (Fin g × Fin 2)) :
    FreeGroup.lift (conjTuple k a) w = k * FreeGroup.lift a w * k⁻¹ := by
  have h := FreeGroup.lift_unique (f := conjTuple k a)
    ((MulAut.conj k).toMonoidHom.comp (FreeGroup.lift a)) (fun x => by simp [conjTuple]) (x := w)
  rw [← h]
  rfl

/-- The matrices of a tuple. -/
def values (a : Tuple g n) : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ := fun x => (a x).1

/-- The matrices of a tuple depend continuously on it. -/
theorem continuous_values : Continuous (values : Tuple g n → _) :=
  continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)

/-- The topology of the tuples is that of their matrices. -/
theorem isInducing_values : IsInducing (values : Tuple g n → _) :=
  IsInducing.piMap fun _ => IsInducing.subtypeVal

/-- The velocity of the conjugation of a tuple by an element of the Lie algebra. -/
def orbitMap (a : Tuple g n) : suAlgebra n →ₗ[ℝ] (Fin g × Fin 2 → suAlgebra n) :=
  LinearMap.pi fun x => LinearMap.id - suAd n (a x)

/-- The velocity of a conjugation at a generator. -/
theorem orbitMap_apply (a : Tuple g n) (X : suAlgebra n) (x : Fin g × Fin 2) :
    orbitMap a X x = X - suAd n (a x) X := rfl

/-- Infinitesimal conjugations keep a central value of the relator. -/
theorem relatorMap_orbitMap {a : Tuple g n}
    (hr : ∀ X, suAd n (FreeGroup.lift a (FreeGroup.mk (surfaceWord g))) X = X) (X : suAlgebra n) :
    relatorMap a (orbitMap a X) = 0 := by
  have h := relatorMap_apply (a := a) (u := fun w => X - suAd n (FreeGroup.lift a w) X)
    fun w w' => by
      rw [map_sub, map_mul, map_mul, Module.End.mul_apply]
      abel
  rw [hr, sub_self] at h
  rw [← h]
  congr 1
  funext x
  rw [orbitMap_apply, FreeGroup.lift_apply_of]

/-- The kernel of a surjection is the range of an injection into it times a Euclidean space. -/
theorem exists_sliceEquiv {P G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {f : P →ₗ[ℝ] G} (hf : Function.Surjective f) {T : G →ₗ[ℝ] P} (hT : Function.Injective T)
    (hfT : ∀ X, f (T X) = 0) {m : ℕ} (hm : Module.finrank ℝ P = m + 2 * Module.finrank ℝ G) :
    ∃ Λ : (G × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] LinearMap.ker f, ∀ X, (Λ (X, 0) : P) = T X := by
  let T' : G →ₗ[ℝ] LinearMap.ker f := T.codRestrict (LinearMap.ker f) hfT
  have hT' : Function.Injective T' := fun X Y h => hT (congrArg Subtype.val h)
  obtain ⟨H, hH⟩ := (LinearMap.range T').exists_isCompl
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = Module.finrank ℝ H := by
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    have h2 := Submodule.finrank_add_eq_of_isCompl hH
    have h3 := LinearMap.finrank_range_of_inj hT'
    rw [LinearMap.range_eq_top.2 hf, finrank_top] at h1
    rw [finrank_euclideanSpace_fin]
    omega
  let ι : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] H := LinearEquiv.ofFinrankEq _ _ hdim
  let Λ : (G × EuclideanSpace ℝ (Fin m)) ≃ₗ[ℝ] LinearMap.ker f :=
    ((LinearEquiv.ofInjective T' hT').prodCongr ι).trans (Submodule.prodEquivOfIsCompl _ _ hH)
  refine ⟨Λ.toContinuousLinearEquiv, fun X => ?_⟩
  show ((Submodule.prodEquivOfIsCompl _ _ hH) (LinearEquiv.ofInjective T' hT' X, ι 0) : P) = T X
  rw [map_zero, Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero]
  rfl

/-- Exponential coordinates of the tuples near a given one, as a smooth function of matrices. -/
theorem exists_tupleCoord (a : Tuple g n) :
    ∃ coord : (Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ) → Fin g × Fin 2 → suAlgebra n,
      coord (values a) = 0 ∧ (∀ᶠ A in 𝓝 (values a), ContDiffAt ℝ ∞ coord A) ∧
      (∀ᶠ b in 𝓝 a, moved a (coord (values b)) = b) ∧
      (∀ᶠ X in 𝓝 0, coord (values (moved a X)) = X) ∧
      ∀ V : Fin g × Fin 2 → suAlgebra n,
        fderiv ℝ coord (values a) (fun x => (V x).1 * (a x).1) = V := by
  obtain ⟨log, hl1, hl2, hl3, hl4⟩ := exists_suLog n
  let coord : (Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ) → Fin g × Fin 2 → suAlgebra n :=
    fun A x => log (A x * star (a x).1)
  have hc0 : coord (values a) = 0 := funext fun x => by
    show log ((a x).1 * star (a x).1) = 0
    rw [su_mul_star, hl1]
  have hcs : ∀ᶠ A in 𝓝 (values a), ContDiffAt ℝ ∞ coord A := by
    have h1 : ∀ x, Tendsto (fun A : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ =>
        A x * star (a x).1) (𝓝 (values a)) (𝓝 1) := fun x =>
      ((continuous_apply x).mul continuous_const).tendsto' _ _ (su_mul_star (a x))
    filter_upwards [eventually_all.2 fun x => (h1 x).eventually hl4] with A hA
    exact contDiffAt_pi.2 fun x => ContDiffAt.comp A
      (f := fun A : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ => A x * star (a x).1) (hA x)
      ((contDiff_apply ℝ _ x).contDiffAt.mul contDiffAt_const)
  have hinv : ∀ᶠ X in 𝓝 0, coord (values (moved a X)) = X := by
    filter_upwards [eventually_all.2 fun x => ((continuous_apply x).tendsto'
      (0 : Fin g × Fin 2 → suAlgebra n) 0 rfl).eventually hl2] with X hX
    funext x
    show log ((suExp (X x)).1 * (a x).1 * star (a x).1) = X x
    rw [mul_assoc, su_mul_star, mul_one, hX x]
  refine ⟨coord, hc0, hcs, ?_, hinv, fun V => ?_⟩
  · have h1 : ∀ x, Tendsto (fun b : Tuple g n => b x * (a x)⁻¹) (𝓝 a) (𝓝 1) := fun x =>
      ((continuous_apply x).mul continuous_const).tendsto' _ _ (mul_inv_cancel (a x))
    filter_upwards [eventually_all.2 fun x => (h1 x).eventually hl3] with b hb
    funext x
    show suExp (log (b x * (a x)⁻¹).1) * a x = b x
    rw [hb x, inv_mul_cancel_right]
  · have h1 : ∀ x, HasFDerivAt (fun X : Fin g × Fin 2 → suAlgebra n => (moved a X x).1)
        (fderiv ℝ (fun X => (moved a X x).1) 0) 0 := fun x =>
      ((contDiff_moved a x).differentiable (by simp) 0).hasFDerivAt
    have h2 : HasFDerivAt (fun X : Fin g × Fin 2 → suAlgebra n => values (moved a X))
        (ContinuousLinearMap.pi fun x => fderiv ℝ (fun X => (moved a X x).1) 0) 0 :=
      hasFDerivAt_pi.2 h1
    have h3 : HasFDerivAt coord (fderiv ℝ coord (values a)) (values (moved a 0)) := by
      rw [moved_zero]
      exact (hcs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h4 : HasFDerivAt (fun X => coord (values (moved a X))) _ 0 :=
      HasFDerivAt.comp (0 : Fin g × Fin 2 → suAlgebra n) (g := coord)
        (f := fun X => values (moved a X)) h3 h2
    have h5 := h4.unique
      ((hasFDerivAt_id (0 : Fin g × Fin 2 → suAlgebra n)).congr_of_eventuallyEq hinv)
    refine Eq.trans ?_ (DFunLike.congr_fun h5 V)
    refine congrArg (fderiv ℝ coord (values a)) (funext fun x => ?_)
    exact (hasFDerivAt_moved a x V).symm

/-- The derivative of a conjugated family of tuples. -/
theorem hasFDerivAt_conj {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a : Tuple g n}
    {s : F → Tuple g n} (hs0 : s 0 = a) {s' : F →L[ℝ] Fin g × Fin 2 → suAlgebra n}
    (hs : ∀ x, HasFDerivAt (fun y => (s y x).1)
      (((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)).flip (a x).1) ∘L
        (suAlgebra n).subtypeL ∘L ContinuousLinearMap.proj x ∘L s') 0) :
    DifferentiableAt ℝ (fun p : suAlgebra n × F => values (conjTuple (suExp p.1) (s p.2))) 0 ∧
      ∀ p : suAlgebra n × F,
        fderiv ℝ (fun p : suAlgebra n × F => values (conjTuple (suExp p.1) (s p.2))) 0 p =
          fun x => ((orbitMap a p.1 + s' p.2) x).1 * (a x).1 := by
  have h1 : HasFDerivAt (fun p : suAlgebra n × F => (suExp p.1).1)
      ((suAlgebra n).subtypeL ∘L ContinuousLinearMap.fst ℝ _ F) 0 :=
    HasFDerivAt.comp (0 : suAlgebra n × F) (g := fun X : suAlgebra n => (suExp X).1)
      (f := Prod.fst) hasFDerivAt_suExp hasFDerivAt_fst
  have h2 := h1.star
  have h3 : ∀ x, HasFDerivAt (fun p : suAlgebra n × F => (s p.2 x).1) _ 0 := fun x =>
    HasFDerivAt.comp (0 : suAlgebra n × F) (g := fun y => (s y x).1) (f := Prod.snd) (hs x)
      hasFDerivAt_snd
  have h4 : HasFDerivAt (fun p : suAlgebra n × F => values (conjTuple (suExp p.1) (s p.2)))
      (ContinuousLinearMap.pi _) 0 := hasFDerivAt_pi.2 fun x => (h1.mul' (h3 x)).mul' h2
  refine ⟨h4.differentiableAt, fun p => ?_⟩
  rw [h4.fderiv]
  funext x
  have hst : star p.1.1 = -p.1.1 := p.1.2.1
  simp [hs0, orbitMap_apply, coe_suAd, hst, sub_mul, add_mul, mul_assoc, su_star_mul]
  abel

/-- Coordinates on a level set from a chart that straightens it: a smooth function `χ` with a
smooth right inverse `φ`. -/
theorem exists_levelCoord {P G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {D : P →ₗ[ℝ] G} {Q : P → Prop}
    (he : ∃ e : OpenPartialHomeomorph P (LinearMap.range D × LinearMap.ker D),
      0 ∈ e.source ∧ e 0 = 0 ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ X ∈ e.source, Q X ↔ (e X).1 = 0) ∧
      HasFDerivAt (fun w : LinearMap.ker D => e.symm (0, w)) (LinearMap.ker D).subtypeL 0) :
    ∃ (χ : P → LinearMap.ker D) (φ : LinearMap.ker D → P),
      χ 0 = 0 ∧ φ 0 = 0 ∧ (∀ᶠ X in 𝓝 0, ContDiffAt ℝ ∞ χ X) ∧ (∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ φ w) ∧
      (∀ᶠ w in 𝓝 0, χ (φ w) = w ∧ Q (φ w)) ∧ (∀ᶠ X in 𝓝 0, Q X → φ (χ X) = X) ∧
      HasFDerivAt φ (LinearMap.ker D).subtypeL 0 ∧ ∀ w : LinearMap.ker D, fderiv ℝ χ 0 w = w := by
  obtain ⟨e, h0, he0, hes, het, hlev, hed⟩ := he
  have he0' : e.symm 0 = 0 := by rw [← he0, e.left_inv h0]
  have h0t : (0 : LinearMap.range D × LinearMap.ker D) ∈ e.target := he0 ▸ e.map_source h0
  have hin : ContDiff ℝ ∞ fun w : LinearMap.ker D => ((0 : LinearMap.range D), w) :=
    contDiff_const.prodMk contDiff_id
  have htt : ∀ᶠ w in 𝓝 (0 : LinearMap.ker D), ((0 : LinearMap.range D), w) ∈ e.target :=
    (hin.continuous.tendsto' 0 0 rfl).eventually (e.open_target.mem_nhds h0t)
  have hχs : ∀ X ∈ e.source, ContDiffAt ℝ ∞ (fun X => (e X).2) X := fun X hX =>
    (hes.contDiffAt (e.open_source.mem_nhds hX)).snd
  have hχφ : ∀ᶠ w in 𝓝 (0 : LinearMap.ker D), (e (e.symm (0, w))).2 = w :=
    htt.mono fun w hw => by rw [e.right_inv hw]
  refine ⟨fun X => (e X).2, fun w => e.symm (0, w), congrArg Prod.snd he0, he0', ?_, ?_, ?_, ?_,
    hed, fun w => ?_⟩
  · exact (e.open_source.eventually_mem h0).mono hχs
  · exact htt.mono fun w hw => ContDiffAt.comp w (g := e.symm)
      (f := fun w => ((0 : LinearMap.range D), w))
      (het.contDiffAt (e.open_target.mem_nhds hw)) hin.contDiffAt
  · filter_upwards [htt, hχφ] with w hw hw'
    exact ⟨hw', (hlev _ (e.map_target hw)).2 (by rw [e.right_inv hw])⟩
  · filter_upwards [e.open_source.eventually_mem h0] with X hX hXr
    have h1 : ((0 : LinearMap.range D), (e X).2) = e X :=
      Prod.ext ((hlev X hX).1 hXr).symm rfl
    rw [h1, e.left_inv hX]
  · have h1 : HasFDerivAt (fun X => (e X).2) (fderiv ℝ (fun X => (e X).2) 0)
        (e.symm ((0 : LinearMap.range D), (0 : LinearMap.ker D))) := by
      rw [show ((0 : LinearMap.range D), (0 : LinearMap.ker D)) = 0 from rfl, he0']
      exact ((hχs 0 h0).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun w : LinearMap.ker D => (e (e.symm (0, w))).2) _ 0 :=
      HasFDerivAt.comp (0 : LinearMap.ker D) (g := fun X => (e X).2)
        (f := fun w => e.symm (0, w)) h1 hed
    exact DFunLike.congr_fun (h2.unique ((hasFDerivAt_id _).congr_of_eventuallyEq hχφ)) w

/-- A smooth family of points of a level set whose derivative is onto the kernel has a smooth
inverse on the level set. -/
theorem exists_levelInverse {P G F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {D : P →ₗ[ℝ] G} {Q : P → Prop} {χ : P → LinearMap.ker D} {φ : LinearMap.ker D → P}
    (hχ0 : χ 0 = 0) (hχs : ∀ᶠ X in 𝓝 0, ContDiffAt ℝ ∞ χ X)
    (hφ : ∀ᶠ X in 𝓝 0, Q X → φ (χ X) = X) (hχd : ∀ w : LinearMap.ker D, fderiv ℝ χ 0 w = w)
    (Λ : F ≃L[ℝ] LinearMap.ker D) {C : F → P} (hC0 : C 0 = 0)
    (hCs : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ C p) (hCQ : ∀ᶠ p in 𝓝 0, Q (C p))
    (hCd : ∀ p, fderiv ℝ C 0 p = Λ p) :
    ∃ ψ : P → F, ψ 0 = 0 ∧ (∀ᶠ X in 𝓝 0, ContDiffAt ℝ ∞ ψ X) ∧
      (∀ᶠ X in 𝓝 0, Q X → C (ψ X) = X) ∧ ∀ᶠ p in 𝓝 0, ψ (C p) = p := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hCt : Tendsto C (𝓝 0) (𝓝 0) := by
    have h := (hCs.self_of_nhds).continuousAt.tendsto
    rwa [hC0] at h
  have hΘs : ∀ᶠ p in 𝓝 (0 : F), ContDiffAt ℝ ∞ (fun p => χ (C p)) p := by
    filter_upwards [hCs, hCt.eventually hχs] with p h1 h2
    exact h2.comp p h1
  have hΘd : HasFDerivAt (fun p => χ (C p)) (Λ : F →L[ℝ] LinearMap.ker D) 0 := by
    have h1 : HasFDerivAt χ (fderiv ℝ χ 0) (C 0) := by
      rw [hC0]
      exact (hχs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    refine (h1.comp (0 : F) (hCs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun p => ?_)
    rw [ContinuousLinearMap.comp_apply, hCd, hχd]
    rfl
  obtain ⟨V, hV, hVo, hV0⟩ := eventually_nhds_iff.1 hΘs
  obtain ⟨Γ, hΓ0, -, hΓ, -, hΓt⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn hVo hV0
    (fun p hp => (hV p hp).contDiffWithinAt) hΘd
  have hΓz : Γ 0 = 0 := by rw [hΓ, hC0, hχ0]
  have h0t : 0 ∈ Γ.target := hΓz ▸ Γ.map_source hΓ0
  have hψ0 : Γ.symm 0 = 0 := by
    conv_lhs => rw [← hΓz]
    exact Γ.left_inv hΓ0
  have hχt : Tendsto χ (𝓝 0) (𝓝 0) := by
    have h := (hχs.self_of_nhds).continuousAt.tendsto
    rwa [hχ0] at h
  have hev := hχt.eventually (Γ.open_target.mem_nhds h0t)
  have hψt : Tendsto (fun X => Γ.symm (χ X)) (𝓝 0) (𝓝 0) := by
    have h := (Γ.continuousAt_symm h0t).tendsto
    rw [hψ0] at h
    exact h.comp hχt
  refine ⟨fun X => Γ.symm (χ X), (congrArg Γ.symm hχ0).trans hψ0, ?_, ?_, ?_⟩
  · filter_upwards [hev, hχs] with X h1 h2
    exact (hΓt.contDiffAt (Γ.open_target.mem_nhds h1)).comp X h2
  · filter_upwards [hev, hφ, hψt.eventually hCQ, (hCt.comp hψt).eventually hφ] with X h1 h2 h3 h4 hX
    have h5 : χ (C (Γ.symm (χ X))) = χ X := by
      rw [← hΓ]
      exact Γ.right_inv h1
    have h6 := h4 h3
    simp only [Function.comp_apply] at h6
    rw [h5, h2 hX] at h6
    exact h6.symm
  · filter_upwards [Γ.open_source.eventually_mem hΓ0] with p hp
    rw [← hΓ]
    exact Γ.left_inv hp

/-- The family of points of a level set over a complement of a subspace of the kernel. -/
theorem exists_levelFamily {P G F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {D : P →ₗ[ℝ] G} {Q : P → Prop} {φ : LinearMap.ker D → P} (hφ0 : φ 0 = 0)
    (hφs : ∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ φ w) (hφQ : ∀ᶠ w in 𝓝 0, Q (φ w))
    (hφd : HasFDerivAt φ (LinearMap.ker D).subtypeL 0) {T : G →ₗ[ℝ] P}
    (Λ : (G × F) ≃L[ℝ] LinearMap.ker D) (hΛ : ∀ X, (Λ (X, 0) : P) = T X) :
    ∃ (σ : F → P) (σ' : F →L[ℝ] P), σ 0 = 0 ∧ (∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ σ y ∧ Q (σ y)) ∧
      HasFDerivAt σ σ' 0 ∧ ∀ p, (Λ p : P) = T p.1 + σ' p.2 := by
  let j : F →L[ℝ] LinearMap.ker D :=
    (Λ : (G × F) →L[ℝ] LinearMap.ker D) ∘L ContinuousLinearMap.inr ℝ G F
  have hj : Tendsto j (𝓝 0) (𝓝 0) := j.continuous.tendsto' _ _ (map_zero j)
  refine ⟨fun y => φ (j y), (LinearMap.ker D).subtypeL ∘L j, (congrArg φ (map_zero j)).trans hφ0,
    ?_, ?_, fun p => ?_⟩
  · filter_upwards [hj.eventually hφs, hj.eventually hφQ] with y h1 h2
    exact ⟨h1.comp y j.contDiff.contDiffAt, h2⟩
  · exact HasFDerivAt.comp (0 : F) (g := φ) (f := j) ((map_zero j).symm ▸ hφd) j.hasFDerivAt
  · have h1 : p = (p.1, 0) + (0, p.2) := by simp
    conv_lhs => rw [h1, map_add]
    rw [Submodule.coe_add, hΛ]
    rfl

/-- **The slice** at an irreducible tuple with a scalar value at the relator: a smooth family `s`
of tuples with the same value at the relator, and smooth functions `κ` and `k` of a tuple near the
given one, such that every tuple with the same value at the relator is the conjugate by `exp k` of
the member `κ` of the family. -/
theorem exists_slice (hg : 0 < g) {a : Tuple g n}
    (ha : ∀ X : suAlgebra n, (∀ x, suAd n (a x) X = X) → X = 0)
    {z : ℂ} (hz : (FreeGroup.lift a (FreeGroup.mk (surfaceWord g))).1 = z • 1) :
    ∃ (s : EuclideanSpace ℝ (Fin (moduliDim g n)) → Tuple g n)
      (ψ : (Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ) →
        suAlgebra n × EuclideanSpace ℝ (Fin (moduliDim g n))),
      s 0 = a ∧ ψ (values a) = 0 ∧
      (∀ᶠ y in 𝓝 0, (∀ x, ContDiffAt ℝ ∞ (fun z => (s z x).1) y) ∧
        FreeGroup.lift (s y) (FreeGroup.mk (surfaceWord g)) =
          FreeGroup.lift a (FreeGroup.mk (surfaceWord g))) ∧
      (∀ᶠ A in 𝓝 (values a), ContDiffAt ℝ ∞ ψ A) ∧
      (∀ᶠ b in 𝓝 a, FreeGroup.lift b (FreeGroup.mk (surfaceWord g)) =
        FreeGroup.lift a (FreeGroup.mk (surfaceWord g)) →
          conjTuple (suExp (ψ (values b)).1) (s (ψ (values b)).2) = b) ∧
      ∀ᶠ p in 𝓝 0, ψ (values (conjTuple (suExp p.1) (s p.2))) = p := by
  set r : FreeGroup (Fin g × Fin 2) := FreeGroup.mk (surfaceWord g)
  have hzc : ∀ A : Matrix (Fin n) (Fin n) ℂ,
      (FreeGroup.lift a r).1 * A = A * (FreeGroup.lift a r).1 := fun A => by
    rw [hz, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  have hr : ∀ X, suAd n (FreeGroup.lift a r) X = X := fun X => Subtype.ext (by
    rw [coe_suAd, hzc, mul_assoc, su_mul_star, mul_one])
  have hT : Function.Injective (orbitMap a) := (injective_iff_map_eq_zero _).2 fun X hX =>
    ha X fun x => (sub_eq_zero.1 (congrFun hX x)).symm
  obtain ⟨Λ, hΛ⟩ := exists_sliceEquiv (surjective_relatorMap ha) hT (relatorMap_orbitMap hr)
    (m := moduliDim g n) (by
      rw [Module.finrank_pi_fintype]
      simp only [finrank_suAlgebra, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, smul_eq_mul]
      obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      show (g + 1) * 2 * (n ^ 2 - 1) = 2 * ((n ^ 2 - 1) * (g + 1 - 1)) + 2 * (n ^ 2 - 1)
      rw [Nat.add_sub_cancel]
      ring)
  obtain ⟨χ, φ, hχ0, hφ0, hχs, hφs, hχφ, hφχ, hφd, hχd⟩ := exists_levelCoord
    (Q := fun X => FreeGroup.lift (moved a X) r = FreeGroup.lift a r) (exists_relatorChart ha)
  obtain ⟨coord, hc0, hcs, hcb, hcX, hcd⟩ := exists_tupleCoord a
  obtain ⟨σ, σ', hσ0, hσs, hσd, hσΛ⟩ := exists_levelFamily
    (Q := fun X => FreeGroup.lift (moved a X) r = FreeGroup.lift a r) hφ0 hφs
    (hχφ.mono fun w hw => hw.2) hφd Λ hΛ
  let s : EuclideanSpace ℝ (Fin (moduliDim g n)) → Tuple g n := fun y => moved a (σ y)
  have hs0 : s 0 = a := (congrArg (moved a) hσ0).trans (moved_zero a)
  have hss : ∀ᶠ y in 𝓝 0, (∀ x, ContDiffAt ℝ ∞ (fun z => (s z x).1) y) ∧
      FreeGroup.lift (s y) r = FreeGroup.lift a r := hσs.mono fun y hy => ⟨fun x =>
    ContDiffAt.comp y (g := fun X => (moved a X x).1) (f := σ) (contDiff_moved a x).contDiffAt hy.1,
    hy.2⟩
  let U : suAlgebra n × EuclideanSpace ℝ (Fin (moduliDim g n)) →
      Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ := fun p =>
    values (conjTuple (suExp p.1) (s p.2))
  have hU0 : U 0 = values a := by
    show values (conjTuple (suExp (0 : suAlgebra n)) (s 0)) = _
    rw [suExp_zero, conjTuple_one, hs0]
  have hUs : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ U p := by
    filter_upwards [(continuous_snd.tendsto' (0 : suAlgebra n × EuclideanSpace ℝ
      (Fin (moduliDim g n))) 0 rfl).eventually hss] with p hp
    have h1 : ContDiffAt ℝ ∞ (fun p : suAlgebra n × EuclideanSpace ℝ (Fin (moduliDim g n)) =>
        (suExp p.1).1) p := contDiff_suExp.contDiffAt.comp p contDiffAt_fst
    exact contDiffAt_pi.2 fun x => (h1.mul (ContDiffAt.comp p (g := fun y => (s y x).1)
      (f := Prod.snd) (hp.1 x) contDiffAt_snd)).mul
        ((starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ]
          Matrix (Fin n) (Fin n) ℂ).contDiff.contDiffAt.comp p h1)
  have hUt : Tendsto U (𝓝 0) (𝓝 (values a)) := hU0 ▸ hUs.self_of_nhds.continuousAt.tendsto
  have hbt : Tendsto (fun p : suAlgebra n × EuclideanSpace ℝ (Fin (moduliDim g n)) =>
      conjTuple (suExp p.1) (s p.2)) (𝓝 0) (𝓝 a) :=
    isInducing_values.tendsto_nhds_iff.2 hUt
  have hUc : ∀ᶠ p in 𝓝 0, moved a (coord (U p)) = conjTuple (suExp p.1) (s p.2) := hbt.eventually hcb
  have hUr : ∀ᶠ p in 𝓝 0, FreeGroup.lift (moved a (coord (U p))) r = FreeGroup.lift a r := by
    filter_upwards [hUc, (continuous_snd.tendsto' (0 : suAlgebra n × EuclideanSpace ℝ
      (Fin (moduliDim g n))) 0 rfl).eventually hss] with p h1 h2
    rw [h1, lift_conjTuple, h2.2, mul_inv_eq_iff_eq_mul]
    exact Subtype.ext (hzc _).symm
  have hUd : ∀ p, fderiv ℝ (fun p => coord (U p)) 0 p = Λ p := fun p => by
    obtain ⟨hd, hd'⟩ := hasFDerivAt_conj hs0 (s' := σ') fun x => by
      have h1 : HasFDerivAt (fun X => (moved a X x).1) (fderiv ℝ (fun X => (moved a X x).1) 0)
          (σ 0) := by
        rw [hσ0]
        exact ((contDiff_moved a x).differentiable (by simp) 0).hasFDerivAt
      refine (HasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin (moduliDim g n)))
        (g := fun X => (moved a X x).1) (f := σ) h1 hσd).congr_fderiv
        (ContinuousLinearMap.ext fun y => ?_)
      exact hasFDerivAt_moved a x (σ' y)
    have h2 : HasFDerivAt coord (fderiv ℝ coord (values a)) (U 0) := by
      rw [hU0]
      exact (hcs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt (fun p => coord (U p)) _ 0 :=
      HasFDerivAt.comp (0 : suAlgebra n × EuclideanSpace ℝ (Fin (moduliDim g n))) (g := coord)
        (f := U) h2 hd.hasFDerivAt
    rw [h3.fderiv, hσΛ, ← hcd (orbitMap a p.1 + σ' p.2), ← hd' p]
    rfl
  obtain ⟨ψ, hψ0, hψs, hψC, hCψ⟩ := exists_levelInverse
    (Q := fun X => FreeGroup.lift (moved a X) r = FreeGroup.lift a r) hχ0 hχs hφχ hχd Λ
    (C := fun p => coord (U p)) ((congrArg coord hU0).trans hc0)
    (by
      filter_upwards [hUs, hUt.eventually hcs] with p h1 h2
      exact h2.comp p h1) hUr hUd
  have hct : Tendsto coord (𝓝 (values a)) (𝓝 0) := hc0 ▸ hcs.self_of_nhds.continuousAt.tendsto
  have hct' : Tendsto (fun b : Tuple g n => coord (values b)) (𝓝 a) (𝓝 0) :=
    hct.comp (continuous_values.tendsto a)
  refine ⟨s, fun A => ψ (coord A), hs0, (congrArg ψ hc0).trans hψ0, hss, ?_, ?_, hCψ⟩
  · filter_upwards [hcs, hct.eventually hψs] with A h1 h2
    exact h2.comp A h1
  · have h0 : Tendsto (fun b : Tuple g n => ψ (coord (values b))) (𝓝 a) (𝓝 0) := by
      have h := hψs.self_of_nhds.continuousAt.tendsto
      rw [hψ0] at h
      exact h.comp hct'
    filter_upwards [hct'.eventually hψC, hcb, h0.eventually hUc] with b h1 h2 h3 hb
    rw [← h3, h1 (by rw [h2, hb]), h2]

end FurtherTheory.Faithful
