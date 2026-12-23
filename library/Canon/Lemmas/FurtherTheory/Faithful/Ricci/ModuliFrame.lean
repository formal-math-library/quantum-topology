/-
Connection frames along holomorphic coordinates of the irreducible locus.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.ConnectionFrame
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.KahlerForm
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.SurfaceFamily
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TangentSum

/-!
# Connection frames along holomorphic coordinates

At a point of Teichmüller space let coordinates of the irreducible locus be holomorphic for the
complex structure.  Representations in the classes with these coordinates can be chosen smoothly,
and the connection forms of the chosen family are holomorphic on the surface: they make up a
connection frame.  Its forms represent the coordinate vectors.

## Main results

* `FurtherTheory.Faithful.exists_isConnectionFrame`: the frame.
* `FurtherTheory.Faithful.IsConnectionFrame.isTangentForm`: the forms of the coordinate vectors.
-/

open Complex Matrix Set Filter Topology FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n m : ℕ} {d : ZMod n} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]

variable [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)]

/-- **Connection frames along holomorphic coordinates** of the irreducible locus. -/
theorem exists_isConnectionFrame (hA : IsModuliAtlas g n d) (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    {J : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ]
      EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hJ : ∀ x, IsRotationBy (IsHarmonicPair h hh x) (J x))
    {τ : (Fin m → ℂ) → irreducibleModuli g n d} {s₀ : Fin m → ℂ}
    (hτ : IsHolomorphicParam (𝓡 (moduliDim g n)) (fun x => J x) τ s₀) :
    ∃ (F : (Fin m → ℂ) → IrreducibleRep g n d) (U : Set (Fin m → ℂ))
      (B : Fin m → (Fin m → ℂ) × ℂ → Matrix (Fin n) (Fin n) ℂ), s₀ ∈ U ∧
      IsConnectionFrame h F U B ∧ ∀ s ∈ U, (F s).toModuli = τ s := by
  have hg0 : 0 < g := by omega
  obtain ⟨ρ, hρ⟩ := isOpenQuotientMap_toModuli.surjective (τ s₀)
  obtain ⟨V, σ, hV, hV0, -, hσ⟩ := hA.exists_section hg0 ρ
  obtain ⟨U, hU, hUo, hs₀⟩ := mem_nhds_iff.1 (hτ.eventually.and
    (hτ.contMDiffAt.self_of_nhds.continuousAt.eventually (hV.mem_nhds (hρ ▸ hV0))))
  have hU' : ∀ s ∈ U, IsHolomorphicParam (𝓡 (moduliDim g n)) (fun x => J x) τ s ∧ τ s ∈ V :=
    fun s hs => hU hs
  let F : (Fin m → ℂ) → IrreducibleRep g n d := fun s => σ (τ s)
  have hF : ∀ s ∈ U, IsSmoothFamilyAt 𝓘(ℝ, Fin m → ℂ) F s := fun s hs =>
    (hσ _ (hU' s hs).2).2.comp (hU' s hs).1.contMDiffAt.self_of_nhds
  have hFτ : ∀ s ∈ U, (F s).toModuli = τ s := fun s hs => (hσ _ (hU' s hs).2).1
  have hS : IsSurfaceFamily (fun _ => h) F U :=
    ⟨hUo, fun _ _ => hh, fun _ _ _ _ _ => contDiffAt_const, hF⟩
  choose Ψ hΨs hΨ using fun e : Fin m → ℂ => hS.exists_harmonicPrimitive_variation hg e
  have hd : ∀ e, ∀ s ∈ U, ∀ z ∈ upperHalfPlaneSet, DifferentiableAt ℝ (Ψ e s) z :=
    fun e s hs z hz => differentiableAt_of_contDiffOn (hΨ e s hs).contDiffOn hz
  -- the forms of the coordinate vectors
  let f : (Fin m → ℂ) → (Fin m → ℂ) → ℂ → Matrix (Fin n) (Fin n) ℂ := fun s e z =>
    matCLM n (dz (Ψ e s) z)
  have hfd : ∀ s ∈ U, ∀ e, DifferentiableOn ℂ (f s e) upperHalfPlaneSet := fun s hs e =>
    (matCLM n).differentiable.comp_differentiableOn (hΨ e s hs).differentiableOn
  have hf : ∀ s ∈ U, ∀ e, IsTangentForm h (F s)
      (mfderiv 𝓘(ℝ, Fin m → ℂ) (𝓡 (moduliDim g n)) τ s e) (f s e) := fun s hs e => by
    have h1 := (hΨ e s hs).isTangentForm hA hg0 (eventually_of_mem (hUo.mem_nhds hs) hF)
    have h2 : (fun q => (F q).toModuli) =ᶠ[𝓝 s] τ := eventually_of_mem (hUo.mem_nhds hs) hFτ
    rwa [h2.mfderiv_eq] at h1
  have hJ' : ∀ s ∈ U, IsRotationBy (IsHarmonicPair h hh (F s).toModuli) (J (τ s)) := fun s hs => by
    rw [hFτ s hs]
    exact hJ _
  have hfI : ∀ s ∈ U, ∀ e, ∀ z ∈ upperHalfPlaneSet, dz (Ψ (I • e) s) z = I • dz (Ψ e s) z :=
    fun s hs e z hz => by
    have h1 := hf s hs (I • e)
    rw [(hU' s hs).1.map_smul_I.self_of_nhds] at h1
    have h2 := h1.eqOn hg hh ((hf s hs e).I_smul hg hh (hJ' s hs)) (hfd s hs _)
      ((hfd s hs e).const_smul I) hz
    exact toVec.symm.injective (h2.trans (map_smul _ I _).symm)
  let e : Fin m → Fin m → ℂ := fun a => Pi.single a 1
  let B : Fin m → (Fin m → ℂ) × ℂ → Matrix (Fin n) (Fin n) ℂ := fun a p =>
    matCLM n ((2⁻¹ : ℂ) • (Ψ (e a) p.1 p.2 + (-I) • Ψ (I • e a) p.1 p.2))
  have hB : ∀ a, ∀ s ∈ U, ∀ z ∈ upperHalfPlaneSet, dz (fun w => B a (s, w)) z = f s (e a) z ∧
      dzbar (fun w => B a (s, w)) z = 0 := fun a s hs z hz => by
    have h1 := hd (e a) s hs z hz
    have h2 := hd (I • e a) s hs z hz
    have h3 := dz_clm (matCLM n) ((h1.add (h2.const_smul (-I))).const_smul (2⁻¹ : ℂ))
    have h4 := dz_const_smul (2⁻¹ : ℂ) (h1.add (h2.const_smul (-I)))
    have h5 := dz_add h1 (h2.const_smul (-I))
    have h6 := dz_const_smul (-I) h2
    refine ⟨h3.1.trans (congrArg (matCLM n) (h4.1.trans ?_)),
      h3.2.trans ((congrArg (matCLM n) (h4.2.trans ?_)).trans (map_zero _))⟩
    · refine (congrArg ((2⁻¹ : ℂ) • ·) (h5.1.trans (congrArg (_ + ·) h6.1))).trans ?_
      rw [hfI s hs _ z hz, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul, ← two_smul ℂ, smul_smul,
        inv_mul_cancel₀ two_ne_zero, one_smul]
    · refine (congrArg ((2⁻¹ : ℂ) • ·) (h5.2.trans (congrArg (_ + ·) h6.2))).trans ?_
      rw [(hΨ _ s hs).dzbar_eq hz, (hΨ _ s hs).dzbar_eq hz, hfI s hs _ z hz, starVec_smul, conj_I,
        smul_neg, smul_smul]
      simp
  have hL := fun s => hA.exists_isTangentMap hg0 (F s)
  have hsum : ∀ s ∈ U, ∀ c : Fin m → ℂ, IsTangentForm h (F s)
      (mfderiv 𝓘(ℝ, Fin m → ℂ) (𝓡 (moduliDim g n)) τ s c)
        fun z => ∑ a, c a • dz (fun w => B a (s, w)) z := fun s hs c => by
    obtain ⟨L, hL⟩ := hL s
    exact (IsTangentForm.sum hg hh hL (hJ' s hs) (hU' s hs).1.map_smul_I.self_of_nhds
      (fun a => hf s hs (e a)) c).congr fun z hz =>
        Finset.sum_congr rfl fun a _ => congrArg (c a • ·) (hB a s hs z hz).1.symm
  refine ⟨F, U, B, hs₀, ⟨hUo, hF, fun a => ?_, fun a p hp => ?_,
    fun a s hs z hz => (hB a s hs z hz).2, fun a s hs x z hz => ?_, fun s hs c hc => ?_,
    fun s hs b hb => ?_⟩, hFτ⟩
  · exact ((matCLM n).restrictScalars ℝ).contDiff.comp_contDiffOn
      (((hΨs (e a)).add ((hΨs (I • e a)).const_smul (-I))).const_smul (2⁻¹ : ℂ))
  · have h1 := (hΨ (e a) p.1 hp.1).mem p.2 hp.2
    have h2 := (hΨ (I • e a) p.1 hp.1).mem p.2 hp.2
    exact mem_traceFreeSpace.1 (Submodule.smul_mem _ _ (Submodule.add_mem _ h1
      (Submodule.smul_mem _ _ h2)))
  · have h1 : ∀ v, matCLM n (Ψ v s (moebius (markedGenerator h x) z)) =
        fderiv ℝ (fun q => (F q).holonomy (FreeGroup.of x)) s v *
          star ((F s).holonomy (FreeGroup.of x)) +
        (F s).holonomy (FreeGroup.of x) * matCLM n (Ψ v s z) *
          star ((F s).holonomy (FreeGroup.of x)) := fun v =>
      ((hΨ v s hs).isAffineSection.apply_moebius x z hz).trans
        (congrArg (fun A => _ * A + _) (holonomy_inv (F s) (FreeGroup.of x)))
    have h2 : ∀ w, B a (s, w) = (2⁻¹ : ℂ) • (matCLM n (Ψ (e a) s w) +
        (-I) • matCLM n (Ψ (I • e a) s w)) := fun w => by
      rw [← map_smul, ← map_add, ← map_smul]
    rw [h2, h2, h1, h1, dHol, wirtinger]
    simp only [Matrix.smul_mul, Matrix.mul_smul, mul_add, add_mul, smul_add]
    abel
  · have h1 := hsum s hs c
    refine (hU' s hs).1.bijective.1 ((h1.eq hg hh (h1.sub h1) fun z hz => ?_).trans
      ((sub_self _).trans (map_zero _).symm))
    rw [hc z hz]
    simp
  · obtain ⟨L, hL⟩ := hL s
    obtain ⟨v, hv⟩ := IsTangentForm.exists_of_isAdjointDifferential hg hh hL hb
    obtain ⟨c, rfl⟩ := (hU' s hs).1.bijective.2 v
    refine ⟨c, hv.eqOn hg hh (hsum s hs c) (differentiableOn_of_isAdjointDifferential hb) ?_⟩
    exact (DifferentiableOn.fun_sum fun a _ => (hfd s hs (e a)).const_smul (c a)).congr fun z hz =>
      Finset.sum_congr rfl fun a _ => congrArg (c a • ·) (hB a s hs z hz).1

/-- **The forms of a connection frame** represent the coordinate vectors. -/
theorem IsConnectionFrame.isTangentForm {F : (Fin m → ℂ) → IrreducibleRep g n d}
    {U : Set (Fin m → ℂ)} {B : Fin m → (Fin m → ℂ) × ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hB : IsConnectionFrame h F U B) (hA : IsModuliAtlas g n d) (hg : 0 < g) {s : Fin m → ℂ}
    (hs : s ∈ U) (a : Fin m) :
    IsTangentForm h (F s) (mfderiv 𝓘(ℝ, Fin m → ℂ) (𝓡 (moduliDim g n)) (fun q => (F q).toModuli) s
      (Pi.single a 1)) fun z => IsConnectionFrame.form B a (s, z) := by
  obtain ⟨L, hL⟩ := hA.exists_isTangentMap hg (F s)
  have hF := eventually_of_mem (hB.isOpen.mem_nhds hs) hB.isSmoothFamilyAt
  have hsm : ContDiffOn ℝ ∞ (fun z => B a (s, z)) upperHalfPlaneSet :=
    (hB.contDiffOn a).comp (f := fun z => (s, z)) (by fun_prop) fun z hz => ⟨hs, hz⟩
  let S : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] _).toContinuousLinearMap
  have hS : ∀ A, S A = star A := fun _ => rfl
  refine (IsTangentForm.of_family (P := fun z => B a (s, z) - S (B a (s, z))) hL hF
    ((hA.contMDiffAt_toModuli hg hF.self_of_nhds).mdifferentiableAt (by simp))
      ⟨hsm.sub (S.contDiff.comp_contDiffOn hsm), fun x z hz => ?_⟩).congr fun z hz => ?_
  · have h1 : ∀ v, (F s).holonomy (FreeGroup.of x) *
        star (fderiv ℝ (fun q => (F q).holonomy (FreeGroup.of x)) s v) =
          -(fderiv ℝ (fun q => (F q).holonomy (FreeGroup.of x)) s v *
            star ((F s).holonomy (FreeGroup.of x))) := fun v => by
      have h2 : star (fderiv ℝ (fun q => (F q).holonomy (FreeGroup.of x)) s v *
          (F s).holonomy (FreeGroup.of x)⁻¹) = -(fderiv ℝ (fun q => (F q).holonomy (FreeGroup.of x))
            s v * (F s).holonomy (FreeGroup.of x)⁻¹) :=
        ((variation_mem_tangentCocycles hF v).1 (FreeGroup.of x)).1
      rwa [holonomy_inv, star_mul, star_star] at h2
    rw [hS, hS, hB.apply_moebius a s hs x z hz, logVariation, cderiv, dHol, wirtinger]
    simp only [star_add, star_mul, star_smul, star_star, map_zero, smul_zero, add_zero, mul_sub,
      sub_mul, add_mul, Matrix.smul_mul, smul_add]
    rw [h1, h1, ← mul_assoc _ (star (B a (s, z))), show star (2⁻¹ : ℂ) = 2⁻¹ by simp,
      show star (-I) = I by simp]
    module
  · have hd := differentiableAt_of_contDiffOn hsm hz
    have h1 : DifferentiableAt ℝ (fun w => S (B a (s, w))) z := S.differentiableAt.comp z hd
    have h2 := dz_sub hd h1
    have h3 : dz (fun w => S (B a (s, w))) z = 0 :=
      (dz_eq_of_hasFDerivAt (S.hasFDerivAt.comp z hd.hasFDerivAt)
        (b := S (dz (fun w => B a (s, w)) z)) fun v => by
          rw [ContinuousLinearMap.comp_apply, fderiv_apply_eq_dz, hB.dzbar_eq_zero a s hs z hz,
            smul_zero, add_zero, smul_zero, zero_add, hS, hS, star_smul]
          rfl).1
    rw [h2, h3, sub_zero, hB.form_eq_dz a hs hz]

end FurtherTheory.Faithful
