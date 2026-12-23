/-
Spin structures of simply connected, stably framed Lagrangian submanifolds.
-/
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.Caps
import Canon.Lemmas.Links2.SpinStructure.FramingClass
import Canon.Lemmas.Manifold.EmbeddedFactor
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.OrientationCover.SimplyConnected
import Canon.Lemmas.FurtherNotions.KahlerFloer.OrientationSigns
import Canon.Lemmas.FurtherNotions.SingularManifold.SubmanifoldCharts
import Canon.Lemmas.SpinTQFT.Rigid.Transport

/-!
# Existence of spin structures

The Lagrangian submanifolds of Seidel and Smith are products of spheres.  They are simply connected,
and their tangent bundles are trivial after two directions are added.  Such submanifolds have spin
structures.

## Main results

* `Manifold.RigidSpinStructure.nonempty_of_isStablyFramed`: the spin structure of a stable framing.
* `SpinFloer.nonempty_spinSubmanifold`: the submanifolds have spin structures.
* `SpinFloer.nonempty_caps_of_floerData`, `SpinFloer.exists_caps`: the choices at the common points.
-/

open EmbeddedKahler Function Module SeidelSmith Set
open scoped Manifold ContDiff

noncomputable section

/-- The paths of matrices of positive determinant have a transport that is `-1` on the turns of two
columns. -/
theorem Matrix.exists_turnTransport (n : ℕ) : ∃ τ : PathTransport ↥(DetPos (Fin n)) ℤˣ,
    ∀ (A : ↥(DetPos (Fin n))) (i j : Fin n) (h : i ≠ j), τ.toFun (FundamentalGroup.circleLoop
      (ContinuousMap.const Circle A * rotationLoop i j h)) = -1 := by
  obtain ⟨χ, hχ⟩ := Published2.SpinStructure.exists_turnCharacter n
  have : PathConnectedSpace ↥(DetPos (Fin n)) :=
    isPathConnected_iff_pathConnectedSpace.1 isPathConnected_detPos
  let e : ℤˣ ≃* ℤˣᵐᵒᵖ :=
    { MulOpposite.opEquiv with map_mul' := fun a b => congrArg MulOpposite.op (mul_comm a b) }
  refine ⟨.ofMonoidHom (e.toMonoidHom.comp χ), fun A i j h => ?_⟩
  let γ : C(Circle, ↥(DetPos (Fin n))) := ContinuousMap.const Circle A * rotationLoop i j h
  let q : Path (1 : ↥(DetPos (Fin n))) (γ 1) := PathConnectedSpace.somePath 1 (γ 1)
  let g := (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop γ)))
  have hg : FundamentalGroup.RepresentsLoop g γ := ⟨q, MulEquiv.apply_symm_apply _ _⟩
  let r : Path 1 A := PathConnectedSpace.somePath _ _
  have h1 : (rotationLoop i j h).Homotopic γ :=
    ⟨⟨⟨fun z => r z.1 * rotationLoop i j h z.2, by fun_prop⟩, fun z => by simp,
      fun z => by simp [γ]⟩⟩
  have h2 : χ g = -1 := (hg.map_eq χ
    ((FundamentalGroup.representsLoop_cast_circleLoop _ _).of_homotopic h1)).trans (hχ i j h)
  exact h2

namespace Manifold.RigidSpinStructure

open OrientedFrameBundle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {L : Set E} {X : Type}
  [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [IsManifold (𝓡 d) 1 X]
  (o : Manifold.Orientation (𝓡 d) X) {ι : X → E}

/-- **A stably framed submanifold has a spin structure.** -/
theorem nonempty_of_isStablyFramed (h : IsStablyFramed d L) (hι : ContMDiff (𝓡 d) 𝓘(ℝ, E) 1 ι)
    (hinj : ∀ x, Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) ι x)) (hL : ∀ x, ι x ∈ L)
    (htan : ∀ x v, (mfderiv (𝓡 d) 𝓘(ℝ, E) ι x v : E) ∈ tangent L (ι x)) :
    Nonempty (RigidSpinStructure o) := by
  obtain ⟨F, hF, hbij⟩ := h
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  let κ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))) ≃ Fin d := finCongr hd
  let D : X → EuclideanSpace ℝ (Fin d) →L[ℝ] E := fun x => mfderiv (𝓡 d) 𝓘(ℝ, E) ι x
  let c : OrientedFrameBundle o → Fin (d + 2) → E × (Fin 2 → ℝ) := fun p =>
    Fin.append (fun k => (D p.1.1 (vec p (κ.symm k)), 0)) fun j => (0, Pi.single j 1)
  let G : E × (Fin 2 → ℝ) →ₗ[ℝ] E × (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b => (inner ℂ a.1 b.1).re + a.2 ⬝ᵥ b.2)
      (fun a a' b => by simp [add_dotProduct]; ring)
      (fun t a b => by simp [← Complex.coe_smul]; ring)
      (fun a b b' => by simp [dotProduct_add]; ring)
      (fun t a b => by simp [← Complex.coe_smul]; ring)
  let m : OrientedFrameBundle o → Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ := fun p i k =>
    G (F (ι p.1.1) (Pi.single i 1)) (c p k)
  have hc : ∀ k, Continuous fun p => c p k := fun k => by
    refine Fin.addCases (fun k => ?_) (fun j => ?_) k
    · have h1 : Continuous fun p : OrientedFrameBundle o =>
          tangentMap (𝓡 d) 𝓘(ℝ, E) ι (p.1.2 (κ.symm k)) :=
        (hι.continuous_tangentMap le_rfl).comp
          ((continuous_apply _).comp (continuous_snd.comp continuous_subtype_val))
      simp only [c, Fin.append_left]
      refine .prodMk ((continuous_snd.comp ((tangentBundleModelSpaceHomeomorph
        𝓘(ℝ, E)).continuous.comp h1)).congr fun p => ?_) continuous_const
      obtain ⟨b, -, hv⟩ := p.2
      change (tangentMap (𝓡 d) 𝓘(ℝ, E) ι (p.1.2 (κ.symm k))).2 = D p.1.1 (p.1.2 (κ.symm k)).2
      rw [hv]
      rfl
    · simp only [c, Fin.append_right]
      exact continuous_const
  have hm : Continuous m := continuous_pi fun i => continuous_pi fun k => by
    have h1 : Continuous fun p : OrientedFrameBundle o => F (ι p.1.1) (Pi.single i 1) :=
      (hF.continuous.comp (hι.continuous.comp (continuous_fst.comp
        continuous_subtype_val))).clm_apply continuous_const
    exact (Complex.continuous_re.comp ((continuous_fst.comp h1).inner
      (continuous_fst.comp (hc k)))).add ((continuous_snd.comp h1).dotProduct
        (continuous_snd.comp (hc k)))
  have hdet : ∀ p, (m p).det ≠ 0 := fun p h0 => by
    obtain ⟨b, -, hv⟩ := p.2
    let b' : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
      (show Basis _ ℝ (EuclideanSpace ℝ (Fin d)) from b).reindex κ
    have hb : ∀ k, vec p (κ.symm k) = b' k := fun k => by
      change (p.1.2 (κ.symm k)).2 = _
      rw [hv, Basis.reindex_apply]
      rfl
    obtain ⟨u, hu, hmu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    let w : E × (Fin 2 → ℝ) := ∑ k, u k • c p k
    have hw (i : Fin (d + 2)) : G (F (ι p.1.1) (Pi.single i 1)) w = 0 := by
      rw [map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (congrFun hmu i)
      rw [map_smul, smul_eq_mul, mul_comm]
    have hw1 : w.1 = D p.1.1 (∑ k : Fin d, u (Fin.castAdd 2 k) • b' k) := by
      simp [w, c, Fin.sum_univ_add, hb, Prod.fst_sum]
    have hw2 (j : Fin 2) : w.2 j = u (Fin.natAdd d j) := by
      fin_cases j <;> simp [w, c, Fin.sum_univ_add, Prod.snd_sum]
    obtain ⟨a, -, ha⟩ := (hbij _ (hL p.1.1)).surjOn
      (show w.1 ∈ tangent L (ι p.1.1) from hw1 ▸ htan _ _)
    have hz : (G.flip w).comp (F (ι p.1.1)).toLinearMap = 0 :=
      LinearMap.pi_ext' fun i => LinearMap.ext_ring (hw i)
    have h1 : (inner ℂ w.1 w.1).re + w.2 ⬝ᵥ w.2 = 0 := ha ▸ LinearMap.congr_fun hz a
    have h2 : 0 ≤ (inner ℂ w.1 w.1).re := inner_self_nonneg (𝕜 := ℂ)
    have h3 : 0 ≤ w.2 ⬝ᵥ w.2 := dotProduct_star_self_nonneg w.2
    have h4 : w.1 = 0 := (re_inner_self_nonpos (𝕜 := ℂ)).1
      (show (inner ℂ w.1 w.1).re ≤ 0 by linarith)
    have h5 : w.2 = 0 := dotProduct_self_eq_zero.1 (by linarith)
    have h6 := Fintype.linearIndependent_iff.1 b'.linearIndependent _
      (hinj p.1.1 ((hw1.symm.trans h4).trans (map_zero (D p.1.1)).symm))
    refine hu (funext fun k => Fin.addCases h6 (fun j => ?_) k)
    rw [← hw2, h5]
    rfl
  obtain ⟨τ, hτ⟩ := Matrix.exists_turnTransport (d + 2)
  let s : OrientedFrameBundle o → Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ := fun p =>
    Matrix.diagonal (update 1 0 ((m p).det / |(m p).det|))
  let f : C(OrientedFrameBundle o, ↥(Matrix.DetPos (Fin (d + 2)))) :=
    ⟨fun p => ⟨s p * m p, by
      show 0 < (s p * m p).det
      rw [Matrix.det_mul, Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
      simp only [Pi.one_apply, Finset.prod_const_one, mul_one, div_mul_eq_mul_div]
      exact div_pos (mul_self_pos.2 (hdet p)) (abs_pos.2 (hdet p))⟩, by
      refine Continuous.subtype_mk (Continuous.matrix_mul (Continuous.matrix_diagonal ?_) hm) _
      exact continuous_const.update 0
        ((hm.matrix_det).div₀ hm.matrix_det.abs fun p => abs_ne_zero.2 (hdet p))⟩
  refine ⟨.ofTransport (τ.comap f) fun p i j h => (τ.toFun_congr
    ((FundamentalGroup.circleLoop (rotationLoop p i j h)).map f.continuous) _ fun t => ?_).trans
      (hτ (f p) (Fin.castAdd 2 (κ i)) (Fin.castAdd 2 (κ j)) fun e =>
        h (κ.injective (Fin.castAdd_injective d 2 e)))⟩
  have hij : Fin.castAdd 2 (κ i) ≠ Fin.castAdd 2 (κ j) := fun e =>
    h (κ.injective (Fin.castAdd_injective d 2 e))
  let P : Circle → Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ := fun z =>
    Matrix.planeRotation (Fin.castAdd 2 (κ i)) (Fin.castAdd 2 (κ j)) (z : ℂ)
  have hne (a : Fin d) (b : Fin 2) : Fin.castAdd 2 a ≠ Fin.natAdd d b := fun e => by
    simpa [Fin.ext_iff] using (a.2.trans_le (Nat.le_add_right d b)).ne (congrArg Fin.val e)
  have hne' (a : Fin d) (b : Fin 2) : Fin.natAdd d b ≠ Fin.castAdd 2 a := (hne a b).symm
  have hR (z : Circle) (k : Fin (d + 2)) : c (rotationLoop p i j h z) k =
      ∑ l, P z l k • c p l := by
    have hv (k : Fin d) : D (rotationLoop p i j h z).1.1 (vec (rotationLoop p i j h z) (κ.symm k)) =
        ∑ l, Matrix.planeRotation (κ i) (κ j) (z : ℂ) l k • D p.1.1 (vec p (κ.symm l)) := by
      rw [← frameOfMatrix_rotationLoop]
      let v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d) := vec p
      change D p.1.1 (∑ l, Matrix.planeRotation i j (z : ℂ) l (κ.symm k) • v l) = _
      rw [map_sum, ← Equiv.sum_comp κ.symm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul]
      simp only [Matrix.planeRotation_apply, Equiv.symm_apply_eq, Equiv.eq_symm_apply,
        Equiv.apply_symm_apply]
      rfl
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · have h1 (l : Fin d) : P z (Fin.castAdd 2 l) (Fin.castAdd 2 k) =
          Matrix.planeRotation (κ i) (κ j) (z : ℂ) l k := by simp [P, Matrix.planeRotation_apply]
      have h2 (b : Fin 2) : P z (Fin.natAdd d b) (Fin.castAdd 2 k) = 0 := by
        simp [P, Matrix.planeRotation_apply, hne']
      refine (Fin.append_left _ _ k).trans (Prod.ext ?_ ?_) <;>
        simp [c, hv, Fin.sum_univ_add, Prod.fst_sum, Prod.snd_sum, h1, h2]
    · refine (Fin.append_right _ _ k).trans ?_
      simp [c, P, Fin.sum_univ_add, Matrix.planeRotation_apply, hne', hne]
  have hrot (z : Circle) : m (rotationLoop p i j h z) = m p * P z := by
    ext a k
    rw [Matrix.mul_apply]
    refine Eq.trans (congrArg (G (F (ι p.1.1) (Pi.single a 1))) (hR z k)) ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hs (z : Circle) : s (rotationLoop p i j h z) = s p := by
    have hpos := Matrix.det_planeRotation_pos hij z
    simp only [s, hrot, P, Matrix.det_mul, abs_mul, abs_of_pos hpos]
    rw [mul_div_mul_right _ _ hpos.ne']
  have key (z : Circle) : f (rotationLoop p i j h z) = f p * Matrix.rotationLoop _ _ hij z := by
    refine Subtype.ext ?_
    rw [Matrix.DetPos.coe_mul]
    show s _ * m _ = s p * m p * P z
    rw [hs, hrot, Matrix.mul_assoc]
  exact key _

end Manifold.RigidSpinStructure

namespace SpinFloer

open Manifold FurtherNotions.KahlerFloer

section Submanifold

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E] {d : ℕ}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E} {L : Set E}

theorem nonempty_spinSubmanifold (hι : IsSmoothEmbedding 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι)
    (hL : L ⊆ range ι) (hd : HigherBord.IsSubmanifold d L) (hf : IsStablyFramed d L)
    [SimplyConnectedSpace L] : Nonempty (SpinSubmanifold d (ι ⁻¹' L)) := by
  let S := ↥(ι ⁻¹' L)
  let j : S → E := ι ∘ Subtype.val
  have hj : Topology.IsEmbedding j := hι.isEmbedding.comp .subtypeVal
  have hr : range j = L := by
    rw [range_comp, Subtype.range_coe, image_preimage_eq_of_subset hL]
  obtain ⟨_, _, hs, hinj, -, -⟩ := HigherBord.exists_chartedSpace_of_isSubmanifold hj (hr.symm ▸ hd)
  have hv : ContMDiff (𝓡 d) 𝓘(ℝ, Fin d → ℂ) ∞ (Subtype.val : S → M) :=
    contMDiff_of_comp_embedding hι.contMDiff hι.isEmbedding
      (hι.isImmersion.injective_mfderiv (by simp)) hs
  have : SimplyConnectedSpace S := simplyConnectedSpace_preimage hι.isEmbedding hL
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin d)) S
  have : IsManifold (𝓡 d) 1 S := .of_le (n := ∞) (by simp)
  obtain ⟨o⟩ := nonempty_orientation_of_simplyConnectedSpace (I := 𝓡 d) (S := S)
  have ht (x : S) (v : EuclideanSpace ℝ (Fin d)) :
      (mfderiv (𝓡 d) 𝓘(ℝ, E) j x v : E) ∈ tangent L (j x) := by
    have h : HasFDerivWithinAt (j ∘ (extChartAt (𝓡 d) x).symm) (mfderiv (𝓡 d) 𝓘(ℝ, E) j x)
        (range (𝓡 d)) (extChartAt (𝓡 d) x x) :=
      ((hs x).mdifferentiableAt (by simp)).hasMFDerivAt.2
    have h1 := h.mapsTo_tangent_cone (show v ∈ _ by simp)
    rw [comp_apply, extChartAt_to_inv] at h1
    exact Submodule.subset_span (tangentConeAt_mono
      (image_subset_iff.2 fun y _ => ((extChartAt (𝓡 d) x).symm y).2) h1)
  obtain ⟨q⟩ := RigidSpinStructure.nonempty_of_isStablyFramed o hf (hs.of_le (by simp)) hinj
    (fun x => x.2) ht
  refine ⟨⟨S, Subtype.val, ⟨isImmersion_of_injective_mfderiv (by simp) hv fun x => ?_, .subtypeVal⟩,
    Subtype.range_coe, o, q⟩⟩
  have h := hinj x
  rw [show j = ι ∘ Subtype.val from rfl, mfderiv_comp x ((hι.contMDiff _).mdifferentiableAt
    (by simp)) ((hv x).mdifferentiableAt (by simp))] at h
  exact fun v w e => h (congrArg (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ι x) e)

end Submanifold

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {Y L₀ L₁ : Set E}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {θ₀ θ₁ : E → ℝ} (D : FloerData Y η L₀ θ₀ L₁ θ₁) (hd : 2 ≤ d)
include hd

/-- **Choices at the common points exist** for spin structures of connected submanifolds. -/
theorem nonempty_caps_of_floerData [ConnectedSpace L₀] [ConnectedSpace L₁]
    (A₀ : SpinSubmanifold d D.firstSet) (A₁ : SpinSubmanifold d D.secondSet) :
    Nonempty (Caps A₀ A₁) := by
  have := D.finiteDimensional
  have hι := D.isKahlerEmbedding
  obtain ⟨-, θ, h₁, -⟩ := exists_isGradedLagrangian D
  have h₀ := D.isGradedLagrangian_fst
  rw [← D.range_eq] at h₀
  obtain ⟨deg, hdeg⟩ := exists_maslovDegree hι h₀ h₁ D.isRegularPath.2.1
  have key {L : Set E} (hL : L ⊆ range D.ι) (A : SpinSubmanifold d (D.ι ⁻¹' L))
      (h : IsConnected L) : ConnectedSpace A.S := by
    have h1 : IsConnected (range A.incl) := by
      rw [A.range_eq]
      exact ⟨h.1.preimage' hL, hι.1.isEmbedding.isInducing.isPreconnected_image.1
        ((image_preimage_eq_of_subset hL).symm ▸ h.2)⟩
    have := isConnected_iff_connectedSpace.1 h1
    let e := A.isSmoothEmbedding.isEmbedding.toHomeomorph
    exact e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨f, -, hf, -, -, -, h⟩ := exists_eqOn_flow_one D
  have := key h₀.1 A₀ (isConnected_iff_connectedSpace.2 ‹_›)
  have := key h₁.1 A₁
    (h ▸ (isConnected_iff_connectedSpace.2 ‹_›).image f hf.continuous.continuousOn)
  refine nonempty_caps hd fun z hz => ?_
  obtain ⟨B, φ, hB, -⟩ := exists_isEndBasis_of_hasMaslovDegree hι h₀.2.1 h₁.2.1 h₀.1 h₁.1 hz
    (hdeg z hz)
  exact ⟨B, φ, hB⟩

/-- **The signs of the spin structures exist** for simply connected, stably framed submanifolds. -/
theorem exists_caps [SimplyConnectedSpace L₀] [SimplyConnectedSpace L₁]
    (hf₀ : IsStablyFramed d L₀) (hf₁ : IsStablyFramed d L₁) :
    ∃ (A₀ : SpinSubmanifold d D.firstSet) (A₁ : SpinSubmanifold d D.secondSet),
      Nonempty (Caps A₀ A₁) := by
  have := D.finiteDimensional
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have := simplyConnectedSpace_flow D
  have hι := D.isKahlerEmbedding.1
  have : T2Space D.M := hι.isEmbedding.t2Space
  obtain ⟨-, θ, h₁, -⟩ := exists_isGradedLagrangian D
  have h₀ := D.isGradedLagrangian_fst
  rw [← D.range_eq] at h₀
  obtain ⟨A₀⟩ := nonempty_spinSubmanifold hι h₀.1 h₀.2.1 hf₀
  obtain ⟨A₁⟩ := nonempty_spinSubmanifold hι h₁.1 h₁.2.1 (isStablyFramed_flow D hf₁)
  exact ⟨A₀, A₁, nonempty_caps_of_floerData D hd A₀ A₁⟩

end SpinFloer
