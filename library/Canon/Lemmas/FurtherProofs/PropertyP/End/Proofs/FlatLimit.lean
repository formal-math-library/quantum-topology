/-
Solutions on long necks with energy below the first level of the Chern-Simons function.
-/
import Canon.Lemmas.Manifold.FrameIdentification.OpenPiece
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.TwistedDegree
import Canon.Lemmas.FurtherProofs.PropertyP.End.Conditions
import Canon.Lemmas.FurtherProofs.PropertyP.End.LayerFrame
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Energy
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Part
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Space
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.NearFlat
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.NeckTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.Proofs.CylinderQuiet
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.QuietParts

/-!
# Solutions on long necks with energy below the first level

Let the values of the Chern-Simons function at the flat twisted connections of a three-manifold be
multiples of the order of the group.  Then anti-self-dual connections on a long part of the
cylinder, with energy bounded below the first of these levels, are near one flat connection in the
middle.  The flat connections need not be isolated, and the three-manifold may have several
components which the group permutes.

## Main results

* `FurtherProofs.PropertyP.exists_flat_near_middle`: connections on the cylinder.
* `FurtherProofs.PropertyP.exists_flat_near_neck`: connections on a neck of a twisted space.
-/

open scoped Manifold ContDiff Quaternion Topology Pointwise
open Set Filter Manifold MeasureTheory FarTopology.InstantonClosed TopologicalSpace
open InstantonFloer (isLocalFrameOn_cylinderFrame)
open InstantonFloer.Closed (Form OrientedFrame vectorField l2Inner starCurvature loopFreeFamily
  chernSimons)

noncomputable section

namespace FurtherProofs.PropertyP

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {G : Type*} [Group G] [Finite G] [MulAction G M] {q : G → ℍ[ℝ]} {A : ℕ → ℝ → Form M}

omit [T2Space M] in
/-- The Chern-Simons function without perturbation. -/
private theorem perturbedChernSimons_loopFreeFamily (B : Form M) :
    perturbedChernSimons (loopFreeFamily e) 0 B = chernSimons e B := by
  simp [perturbedChernSimons, InstantonFloer.Closed.PerturbationFamily.eval, loopFreeFamily,
    InstantonFloer.Closed.PerturbationFamily.ofConstant, InstantonFloer.Closed.loopFreeData,
    InstantonFloer.Closed.CylinderData.eval]

/-- The slices of gradient lines at times of less and less energy have a limit. -/
private theorem exists_subseq_connected [ConnectedSpace M] (ht : IsTwist e.toFun q)
    (hA : ∀ n, IsConnectionPath (𝓡 3) q (A n)) {t : ℕ → ℝ}
    (hflow : ∀ n, ∀ s ∈ Ioo (t n - 1) (t n + 1), formVelocity (A n) s = starCurvature e (A n s))
    (hE : Tendsto (fun n => ∫ s in Icc (t n - 1) (t n + 1),
      l2Inner e (formVelocity (A n) s) (formVelocity (A n) s)) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (u : ℕ → M → ℍ[ℝ]) (β : Form M), StrictMono φ ∧
      (∀ n, u n ∈ gaugeGroup (𝓡 3) q) ∧ IsConnection (𝓡 3) q β ∧ starCurvature e β = 0 ∧
        ∀ δ > 0, ∀ᶠ n in atTop, ∀ i y,
          ‖gaugeTransform e.toFun (u n) (A (φ n) (t (φ n))) i y - β i y‖ ≤ δ := by
  simp only [← vectorField_loopFreeFamily 0] at hflow ⊢
  obtain ⟨ε₁, hε₁, C, hC, h₁⟩ := exists_slow_of_energy (loopFreeFamily e) 0
  obtain ⟨ε₂, hε₂, B, h₂⟩ := exists_jets_of_energy (loopFreeFamily e) 0
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hE.eventually (ge_mem_nhds hε₂))
  have hA' := fun n t => ((hA n).isConnection t).closed
  have htail : Tendsto (fun n => n + m) atTop atTop := tendsto_add_atTop_nat m
  obtain ⟨φ, u, β, hφ, hu, hβ, hβ0, hlim⟩ := exists_subseq_tendsto_critical
    (P := loopFreeFamily e) (π := 0) ht (X := fun n => A (n + m) (t (n + m)))
    (fun n => (hA _).isConnection _) (B := B 0) (fun n => by
      obtain ⟨g, hg, hg'⟩ := h₂ _ (hA (n + m)).contMDiff (hA' _) _ (hflow _)
        (hm (n + m) (Nat.le_add_left m n))
      exact ⟨g, hg, fun w i y => hg' _ ⟨by linarith, by linarith⟩ 0 w i y⟩) fun ε hε => by
        have h3 : 0 < min ε₁ (ε ^ 2 / C) := lt_min hε₁ (by positivity)
        filter_upwards [htail.eventually (hE.eventually (ge_mem_nhds h3))] with n hn i y
        have h4 := h₁ _ (hA (n + m)).contMDiff (hA' _) _ _ (hflow _) (min_le_left _ _) hn
          (t (n + m)) (by norm_num) i y
        rw [← hflow (n + m) _ ⟨by linarith, by linarith⟩]
        refine le_of_sq_le_sq (h4.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _)
          hC.le).trans_eq ?_)) hε.le
        field_simp
  obtain ⟨K, hK, hKb⟩ := exists_norm_le_jetNorm (V := ℍ[ℝ]) e.isFrame finrank_euclideanSpace_fin
  refine ⟨fun n => φ n + m, u, β, fun _ _ h => Nat.add_lt_add_right (hφ h) m, hu, hβ, hβ0,
    fun δ hδ => ?_⟩
  have h3 : ∀ i, Tendsto (fun n => K * jetNorm e.toFun 2
      (gaugeTransform e.toFun (u n) (A (φ n + m) (t (φ n + m))) i - β i)) atTop (𝓝 0) := fun i => by
    simpa only [mul_zero] using (hlim i 2).const_mul K
  filter_upwards [eventually_all.2 fun i => (h3 i).eventually (ge_mem_nhds hδ)] with n hn i y
  exact (hKb _ ((((hA _).isConnection _).gaugeTransform ht e.isFrame (hu n) i).1.sub (hβ i).1)
    y).trans (hn i)

section Part

variable {K : Type} [TopologicalSpace K] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) K]
  [IsManifold (𝓡 3) ∞ K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K] [ConnectedSpace K]
  {o' : Manifold.Orientation (𝓡 3) K} {e' : OrientedFrame o'} {H : Subgroup G} [MulAction H K]
  {φ : K → M} (h : IsFrameEmbedding (𝓡 3) (𝓡 3) H e'.toFun e.toFun φ)

/-- The slices have a limit if a connected part has translates which cover the manifold. -/
private theorem exists_subseq_of_part (h : IsFrameEmbedding (𝓡 3) (𝓡 3) H e'.toFun e.toFun φ)
    (ht : IsTwist e.toFun q) (ht' : IsTwist e'.toFun fun g : H => q g)
    (hφ : ∀ x, ∃ g : G, g • x ∈ range φ)
    (hH : ∀ (g : G), ∀ x ∈ range φ, g • x ∈ range φ → g ∈ H)
    (hA : ∀ n, IsConnectionPath (𝓡 3) q (A n)) {t : ℕ → ℝ}
    (hflow : ∀ n, ∀ s ∈ Ioo (t n - 1) (t n + 1), formVelocity (A n) s = starCurvature e (A n s))
    (hE : Tendsto (fun n => ∫ s in Icc (t n - 1) (t n + 1),
      l2Inner e (formVelocity (A n) s) (formVelocity (A n) s)) atTop (𝓝 0)) :
    ∃ (ψ : ℕ → ℕ) (u : ℕ → M → ℍ[ℝ]) (β : Form M), StrictMono ψ ∧
      (∀ n, u n ∈ gaugeGroup (𝓡 3) q) ∧ IsConnection (𝓡 3) q β ∧ starCurvature e β = 0 ∧
        ∀ δ > 0, ∀ᶠ n in atTop, ∀ i y,
          ‖gaugeTransform e.toFun (u n) (A (ψ n) (t (ψ n))) i y - β i y‖ ≤ δ := by
  have hs := h.isLocalDiffeomorph.contMDiff
  have : T2Space K := .of_injective_continuous h.injective hs.continuous
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have hcurv : ∀ {B : Form M}, IsConnection (𝓡 3) q B → ∀ i y,
      starCurvature e' (fun i y => B i (φ y)) i y = starCurvature e B i (φ y) := fun hB i y =>
    curvature_eq_of_mfderiv e.isFrame e'.isFrame hs (fun y i => h.mfderiv_eq i y)
      (fun i => (hB i).1.mdifferentiable (by simp) _) _ _
  -- the gradient lines on the part
  let A' : ℕ → ℝ → Form K := fun n s i y => A n s i (φ y)
  have hA' : ∀ n, IsConnectionPath (𝓡 3) (fun g : H => q g) (A' n) := fun n =>
    ⟨fun s i => ⟨((hA n).isConnection s i).1.comp hs, fun y => ((hA n).isConnection s i).2.1 _,
      fun g y => (congrArg (A n s i) (h.map_smul g y)).trans (((hA n).isConnection s i).2.2 g _)⟩,
      fun i => ((hA n).contMDiff i).comp (contMDiff_id.prodMap hs)⟩
  have hv : ∀ n s, formVelocity (A' n) s = fun i y => formVelocity (A n) s i (φ y) := fun _ _ => rfl
  have hle : ∀ n s, l2Inner e' (formVelocity (A' n) s) (formVelocity (A' n) s) ≤
      l2Inner e (formVelocity (A n) s) (formVelocity (A n) s) := fun n s => by
    have h1 : Continuous fun x => ∑ i,
        inner ℝ (formVelocity (A n) s i x) (formVelocity (A n) s i x) :=
      continuous_finsetSum _ fun i _ => by
        have h2 := (((hA n).velocity).isConnection s i).1.continuous
        exact h2.inner h2
    refine (integral_map hs.continuous.aemeasurable h1.aestronglyMeasurable).symm.trans_le ?_
    rw [h.map_frameVolume]
    exact setIntegral_le_integral (h1.integrable_of_hasCompactSupport (.of_compactSpace _))
      (.of_forall fun x => Finset.sum_nonneg fun _ _ => real_inner_self_nonneg)
  obtain ⟨ψ, u, β, hψ, hu, hβ, hβ0, hlim⟩ := exists_subseq_connected ht' hA' (t := t)
    (fun n s hs => by
      rw [hv, hflow n s hs]
      exact funext fun i => funext fun y => (hcurv ((hA n).isConnection s) i y).symm)
    (squeeze_zero (fun n => setIntegral_nonneg measurableSet_Icc fun s _ => l2Inner_self_nonneg _)
      (fun n => setIntegral_mono (continuous_energy e' (hA' n).contMDiff).integrableOn_Icc
        (continuous_energy e (hA n).contMDiff).integrableOn_Icc (hle n)) hE)
  -- twisted functions on the part
  have hext : ∀ v : K → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v → IsTwisted (fun g : H => q g) v →
      ∃ w : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ w ∧ IsTwisted q w ∧ ∀ y, w (φ y) = v y :=
    fun v hv hvt => by
      obtain ⟨w, hw, hwv⟩ := ht.exists_isTwisted_eqOn hφ (v := Function.extend φ v 0) (by
        rintro g _ ⟨y, rfl⟩ hg
        have h1 := h.map_smul ⟨g, hH g _ (mem_range_self y) hg⟩ y
        rw [show g • φ y = _ from h1.symm, h.injective.extend_apply, h.injective.extend_apply]
        exact hvt ⟨g, _⟩ y)
      have hwφ : ∀ y, w (φ y) = v y := fun y =>
        (hwv (mem_range_self y)).trans (h.injective.extend_apply _ _ _)
      refine ⟨w, hw.contMDiff_of_part ht hφ ?_, hw, hwφ⟩
      rintro _ ⟨y, rfl⟩
      exact contMDiffAt_of_comp_isLocalDiffeomorphAt (h.isLocalDiffeomorph y)
        ((hv y).congr_of_eventuallyEq (.of_forall hwφ))
  have hnorm : ∀ {w : M → ℍ[ℝ]}, IsTwisted q w → ∀ x, ∃ y, ‖w x‖ = ‖w (φ y)‖ := fun hw x => by
    obtain ⟨g, y, hy⟩ := hφ x
    refine ⟨y, ?_⟩
    rw [hy, hw g x, norm_mul, norm_mul, norm_inv, ht.norm_eq_one, inv_one, one_mul, mul_one]
  choose w hw hwt hwu using fun n => hext (u n) (hu n).1 (isTwisted_of_mem_gaugeGroup ht' (hu n))
  choose b hb hbt hbβ using fun i => hext (β i) (hβ i).1 (hβ i).2.2
  have hwg : ∀ n, w n ∈ gaugeGroup (𝓡 3) q := fun n => ⟨hw n, fun x => by
    obtain ⟨y, hy⟩ := hnorm (hwt n) x
    rw [hy, hwu, (hu n).2.1], fun g x => by rw [hwt n g x, inv_mul_cancel_right₀ (ht.ne_zero g)]⟩
  have hbc : IsConnection (𝓡 3) q b := fun i => ⟨hb i, fun x => by
    obtain ⟨g, y, hy⟩ := hφ x
    have h1 : (b i (g • x)).re = 0 := by rw [← hy, hbβ, (hβ i).2.1]
    rwa [hbt i g x, re_mul_comm, ← mul_assoc, inv_mul_cancel₀ (ht.ne_zero g), one_mul] at h1, hbt i⟩
  refine ⟨ψ, w, b, hψ, hwg, hbc, funext fun i => funext fun x => ?_, fun δ hδ => ?_⟩
  · obtain ⟨y, hy⟩ := hnorm (hbc.isTwisted_curvature (he := e.isFrame) ht (i + 1) (i + 2)) x
    have h1 := hcurv hbc i y
    simp only [hbβ, hβ0] at h1
    exact norm_eq_zero.1 (hy.trans (norm_eq_zero.2 h1.symm))
  · filter_upwards [hlim δ hδ] with n hn i x
    have hg := ((hA (ψ n)).isConnection (t (ψ n))).gaugeTransform ht e.isFrame (hwg n)
    obtain ⟨y, hy⟩ := hnorm ((hg i).2.2.sub (hbt i)) x
    refine hy.trans_le (le_of_eq_of_le ?_ (hn i y))
    have h1 := frameDeriv_eq_of_mfderiv (h.isLocalDiffeomorph.mdifferentiable (by simp) y)
      (h.mfderiv_eq i y) ((hw n).mdifferentiable (by simp) _)
    simp only [hwu] at h1
    simp only [gaugeTransform, ← h1, hwu, hbβ, A']

end Part

/-- The slices have a limit if the group permutes the components of the manifold. -/
private theorem exists_subseq (ht : IsTwist e.toFun q)
    (hG : ∀ x y : M, ∃ g : G, g • x ∈ connectedComponent y)
    (hA : ∀ n, IsConnectionPath (𝓡 3) q (A n)) {t : ℕ → ℝ}
    (hflow : ∀ n, ∀ s ∈ Ioo (t n - 1) (t n + 1), formVelocity (A n) s = starCurvature e (A n s))
    (hE : Tendsto (fun n => ∫ s in Icc (t n - 1) (t n + 1),
      l2Inner e (formVelocity (A n) s) (formVelocity (A n) s)) atTop (𝓝 0)) :
    ∃ (ψ : ℕ → ℕ) (u : ℕ → M → ℍ[ℝ]) (β : Form M), StrictMono ψ ∧
      (∀ n, u n ∈ gaugeGroup (𝓡 3) q) ∧ IsConnection (𝓡 3) q β ∧ starCurvature e β = 0 ∧
        ∀ δ > 0, ∀ᶠ n in atTop, ∀ i y,
          ‖gaugeTransform e.toFun (u n) (A (ψ n) (t (ψ n))) i y - β i y‖ ≤ δ := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨y₀⟩⟩
  · exact ⟨id, 1, 0, strictMono_id, fun _ => one_mem _, fun i => ⟨contMDiff_const, isEmptyElim,
      fun _ => isEmptyElim⟩, funext fun i => funext isEmptyElim,
      fun δ _ => .of_forall fun _ _ => isEmptyElim⟩
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  let U : Opens M := ⟨connectedComponent y₀, isOpen_connectedComponent⟩
  have hU : ∀ g : G, ∀ x ∈ U, g • x ∈ U → ∀ y ∈ U, g • y ∈ U := fun g x hx hgx y hy => by
    have h1 := (isPreconnected_connectedComponent (x := y₀)).image (fun x => g • x)
      (ht.contMDiff_smul g).continuous.continuousOn
    have h2 := h1.subset_connectedComponent (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    exact (connectedComponent_eq hgx).superset h2
  let H : Subgroup G :=
    { carrier := {g | ∀ y, g • y ∈ U ↔ y ∈ U}
      mul_mem' := fun hg hh y => by rw [mul_smul, hg, hh]
      one_mem' := fun y => by rw [one_smul]
      inv_mem' := fun {g} hg y => by rw [← hg, smul_inv_smul] }
  let act : MulAction H U :=
    { smul := fun g y => ⟨(g : G) • (y : M), (g.2 y).2 y.2⟩
      one_smul := fun y => Subtype.ext (one_smul G (y : M))
      mul_smul := fun g h y => Subtype.ext (mul_smul (g : G) (h : G) (y : M)) }
  have hsmul : ∀ g : H, ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : U => g • y := fun g =>
    (ContMDiff.subtypeVal_comp_iff U _).1 ((ht.contMDiff_smul g).comp contMDiff_subtype_val)
  have hframe := isLocalFrameOn_opens (S := U) e.isFrame (a := fun _ _ => 1)
    (fun _ => contMDiff_const) fun _ _ => one_ne_zero
  simp only [one_smul] at hframe
  obtain ⟨o', e', he'⟩ := exists_orientedFrame hframe
  have hval : ∀ i (y : U), (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) y (e'.toFun i y) :
      EuclideanSpace ℝ (Fin 3)) = e.toFun i y := fun i y => by
    rw [mfderiv_opens_subtype_val, he']
    rfl
  have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  refine exists_subseq_of_part (K := U) (H := H) (φ := Subtype.val) (e' := e')
    ⟨isLocalDiffeomorph_subtype_val U, Subtype.val_injective, fun _ _ => rfl, hval⟩ ht
    ⟨hsmul, fun g y h => Subtype.ext (ht.eq_one_of_smul_eq g y (congrArg Subtype.val h)),
      fun g i y => ?_, fun g => ht.norm_eq_one g, fun g h => ht.mul g h⟩ (fun x => ?_)
    (fun g x hx hgx => ?_) hA hflow hE
  · have h1 := mfderiv_comp_apply y (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3)
      (g := (Subtype.val : U → M)) (f := fun x : U => g • x)
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      ((hsmul g).mdifferentiableAt (by simp)) (e'.toFun i y)
    have h2 := mfderiv_comp_apply y (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3)
      (g := fun x : M => g • x) (f := (Subtype.val : U → M))
      ((ht.contMDiff_smul g).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)) (e'.toFun i y)
    rw [mfderiv_opens_subtype_val] at h1 h2
    rw [he'] at h1 h2 ⊢
    exact (h1.symm.trans h2).trans (ht.mfderiv_smul g i y)
  · obtain ⟨g, hg⟩ := hG x y₀
    exact ⟨g, ⟨g • x, hg⟩, rfl⟩
  · obtain ⟨x, rfl⟩ := hx
    obtain ⟨z, hz⟩ := hgx
    have h1 : g • (x : M) ∈ U := hz ▸ z.2
    refine fun y => ⟨fun hy => ?_, hU g x x.2 h1 y⟩
    have h2 := hU g⁻¹ _ h1 (by rw [inv_smul_smul]; exact x.2) _ hy
    rwa [inv_smul_smul] at h2

section Levels

variable (ht : IsTwist e.toFun q) (hG : ∀ x y : M, ∃ g : G, g • x ∈ connectedComponent y)
  (hlev : ∀ B, IsConnection (𝓡 3) q B → (∀ i k y, curvature e.isFrame B i k y = 0) →
    ∃ k : ℤ, chernSimons e B = Nat.card G * k)
include ht hG hlev

/-- The values of the Chern-Simons function at times of little energy are near the levels. -/
private theorem exists_level_near {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ A, IsConnectionPath (𝓡 3) q A → ∀ t,
      (∀ s ∈ Ioo (t - 1) (t + 1), formVelocity A s = starCurvature e (A s)) →
        ∫ s in Icc (t - 1) (t + 1), l2Inner e (formVelocity A s) (formVelocity A s) ≤ η →
          ∃ k : ℤ, |chernSimons e (A t) - Nat.card G * k| ≤ ε := by
  by_contra! hne
  choose A hA t hflow hE hfar using fun n : ℕ => hne _ (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨φ, u, β, hφ, hu, hβ, hβ0, hlim⟩ := exists_subseq ht hG hA hflow
    (squeeze_zero (fun n => setIntegral_nonneg measurableSet_Icc fun s _ => l2Inner_self_nonneg _)
      hE tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨ε₁, hε₁, C, hC, h₁⟩ := exists_slow_of_energy (loopFreeFamily e) 0
  obtain ⟨K, hK, hKb⟩ := exists_abs_perturbedChernSimons_sub_le_of_vectorField (loopFreeFamily e) 0
  simp only [vectorField_loopFreeFamily, perturbedChernSimons_loopFreeFamily] at h₁ hKb
  have h3 : 0 < min ε₁ (1 / C) := lt_min hε₁ (by positivity)
  have h4 : 0 < min 1 (ε / (3 * K + 1)) := lt_min one_pos (by positivity)
  obtain ⟨n, hn, hnE⟩ := ((hlim _ h4).and ((tendsto_one_div_add_atTop_nhds_zero_nat.comp
    hφ.tendsto_atTop).eventually (ge_mem_nhds h3))).exists
  have hAc := ((hA (φ n)).isConnection (t (φ n))).closed
  have huc := mem_closed_gaugeGroup (hu n)
  have h5 := hKb β (gaugeTransform e.toFun (u n) (A (φ n) (t (φ n)))) 1 _ hβ.closed
    (((hA _).isConnection _).gaugeTransform ht e.isFrame (hu n)).closed zero_le_one h4.le
    (fun i y => by simp [hβ0]) (fun i y => ?_) hn
  · have h6 : chernSimons e (gaugeTransform e.toFun (u n) (A (φ n) (t (φ n)))) = _ :=
      InstantonFloer.Closed.chernSimons_gaugeTransform e hAc huc
    obtain ⟨k, hk⟩ := exists_gaugeDegree_eq_card_mul ht (hu n)
    obtain ⟨l, hl⟩ := hlev β hβ fun i k y =>
      curvature_eq_zero_of_cyclic (fun i => congrFun (congrFun hβ0 i) y) i k
    refine (hfar (φ n) (l - k)).not_ge ?_
    rw [h6, hk, hl] at h5
    push_cast
    rw [show ∀ a b c d : ℝ, a - b * (c - d) = a + b * d - b * c by intros; ring]
    refine h5.trans ?_
    have h7 := min_le_left 1 (ε / (3 * K + 1))
    have h8 := min_le_right 1 (ε / (3 * K + 1))
    calc K * (1 + 1 + min 1 (ε / (3 * K + 1)) ^ 2) * min 1 (ε / (3 * K + 1))
        ≤ K * (1 + 1 + 1) * (ε / (3 * K + 1)) := by
          gcongr
          exact pow_le_one₀ h4.le h7
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  · have h5 := norm_vectorField_gaugeTransform (loopFreeFamily e) 0 hAc huc i y
    rw [vectorField_loopFreeFamily, vectorField_loopFreeFamily] at h5
    refine h5.trans_le ?_
    rw [← hflow (φ n) _ ⟨by linarith, by linarith⟩]
    have h6 := h₁ _ (hA (φ n)).contMDiff (fun s => ((hA (φ n)).isConnection s).closed) _ _
      (hflow (φ n)) (min_le_left _ _) ((hE (φ n)).trans hnE) (t (φ n)) (by norm_num) i y
    refine (sq_le_one_iff₀ (norm_nonneg _)).1 (h6.trans ?_)
    calc C * min ε₁ (1 / C) ≤ C * (1 / C) := by gcongr; exact min_le_right _ _
      _ = 1 := mul_one_div_cancel hC.ne'

variable {E : ℝ} (hE : E < 2 * Real.pi ^ 2 * Nat.card G)
include hE

/-- In the middle of long intervals on which the energy is below the first level there is little
energy. -/
private theorem exists_integral_le {ε : ℝ} (hε : 0 < ε) (L : ℝ) :
    ∃ D ≥ L, ∀ A, IsConnectionPath (𝓡 3) q A → ∀ t,
      (∀ s ∈ Icc (t - D) (t + D), formVelocity A s = starCurvature e (A s)) →
        ∫ s in Icc (t - D) (t + D), l2Inner e (formVelocity A s) (formVelocity A s) ≤ E →
          ∫ s in Icc (t - L) (t + L), l2Inner e (formVelocity A s) (formVelocity A s) ≤ ε := by
  set d := 2 * Real.pi ^ 2
  have hd : 0 < d := by positivity
  -- the level nearest to the energy
  set ε' := min (ε / (2 * d)) ((d * Nat.card G - E) / (4 * d)) with hε'
  have hε0 : 0 < ε' := lt_min (by positivity) (div_pos (sub_pos.2 hE) (by positivity))
  obtain ⟨η, hη, h⟩ := exists_level_near ht hG hlev hε0
  obtain ⟨m, hm⟩ := exists_nat_gt (max (E / η) 0)
  have hm0 : 0 < m := by exact_mod_cast (le_max_right _ _).trans_lt hm
  have hmE : E ≤ m * η := ((div_lt_iff₀ hη).1 ((le_max_left _ _).trans_lt hm)).le
  have hLa := le_abs_self L
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  refine ⟨|L| + 2 * m, by linarith, fun A hA t hflow hAE => ?_⟩
  have hL0 := abs_nonneg L
  have hAc := fun s => (hA.isConnection s).closed
  have hmono : ∀ {a b a' b'}, a' ≤ a → b ≤ b' →
      ∫ s in Icc a b, l2Inner e (formVelocity A s) (formVelocity A s) ≤
        ∫ s in Icc a' b', l2Inner e (formVelocity A s) (formVelocity A s) := fun ha hb =>
    setIntegral_mono_set (continuous_energy e hA.contMDiff).integrableOn_Icc
      (.of_forall fun s => l2Inner_self_nonneg _) (Icc_subset_Icc ha hb).eventuallyLE
  simp only [← vectorField_loopFreeFamily 0] at hflow
  have hquiet : ∀ c, t - (|L| + 2 * m) ≤ c → c + 2 * m ≤ t + (|L| + 2 * m) →
      ∃ s ∈ Icc c (c + 2 * m), ∃ k : ℤ, |chernSimons e (A s) - Nat.card G * k| ≤ ε' :=
    fun c hc hc' => by
      have hf : ∀ s ∈ Icc c (c + 2 * m),
          formVelocity A s = vectorField (loopFreeFamily e) 0 (A s) := fun s hs =>
        hflow s ⟨hc.trans hs.1, hs.2.trans hc'⟩
      obtain ⟨s, hs, hsE⟩ := exists_integral_le_of_mul_le hA.contMDiff hAc hm0 hmE hf
        ((hmono hc hc').trans hAE)
      refine ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, h A hA s (fun r hr => ?_) hsE⟩
      rw [hf r ⟨by linarith [hs.1, hr.1], by linarith [hs.2, hr.2]⟩, vectorField_loopFreeFamily]
  obtain ⟨s₁, hs₁, k₁, hk₁⟩ := hquiet (t - (|L| + 2 * m)) le_rfl (by linarith)
  obtain ⟨s₂, hs₂, k₂, hk₂⟩ := hquiet (t + |L|) (by linarith) (by linarith)
  have hs : s₁ ≤ s₂ := by linarith [hs₁.2, hs₂.1]
  have h1 := integral_Icc_energy hA.contMDiff hAc hs fun s hs => hflow s
    ⟨by linarith [hs.1, hs₁.1], by linarith [hs.2, hs₂.2]⟩
  rw [perturbedChernSimons_loopFreeFamily, perturbedChernSimons_loopFreeFamily] at h1
  have h2 : d * (chernSimons e (A s₁) - chernSimons e (A s₂)) ≤ E :=
    h1.symm.trans_le ((hmono (by linarith [hs₁.1]) (by linarith [hs₂.2])).trans hAE)
  refine (hmono (by linarith [hs₁.2]) (by linarith [hs₂.1])).trans (h1.trans_le ?_)
  have h3 : 4 * d * ε' ≤ d * Nat.card G - E :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have h4 : 2 * d * ε' ≤ ε := (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq
    (mul_div_cancel₀ _ (by positivity))
  have h5 : k₁ - k₂ ≤ 0 := by
    by_contra! h5
    have h6 : (1 : ℝ) ≤ k₁ - k₂ := by exact_mod_cast h5
    have h7 : (0 : ℝ) ≤ Nat.card G := Nat.cast_nonneg _
    nlinarith [abs_le.1 hk₁, abs_le.1 hk₂, mul_le_mul_of_nonneg_left h6 h7]
  have h6 : (k₁ : ℝ) - k₂ ≤ 0 := by exact_mod_cast h5
  have h7 : (0 : ℝ) ≤ Nat.card G := Nat.cast_nonneg _
  nlinarith [abs_le.1 hk₁, abs_le.1 hk₂, mul_nonneg h7 (sub_nonneg.2 h6)]

/-- In the middle of long intervals on which the energy is below the first level gradient lines are
near one flat connection. -/
private theorem exists_near_line {δ : ℝ} (hδ : 0 < δ) (L : ℝ) :
    ∃ D ≥ 0, ∀ A, IsConnectionPath (𝓡 3) q A → ∀ t,
      (∀ s ∈ Icc (t - D) (t + D), formVelocity A s = starCurvature e (A s)) →
        ∫ s in Icc (t - D) (t + D), l2Inner e (formVelocity A s) (formVelocity A s) ≤ E →
          ∃ u ∈ gaugeGroup (𝓡 3) q, ∃ β, IsConnection (𝓡 3) q β ∧ starCurvature e β = 0 ∧
            ∀ s ∈ Icc (t - L) (t + L), ∀ i y, ‖gaugeTransform e.toFun u (A s) i y - β i y‖ ≤ δ := by
  by_contra! hne
  choose D hDL hD using fun n : ℕ =>
    exists_integral_le ht hG hlev hE (Nat.one_div_pos_of_nat (n := n)) (|L| + 1)
  have hL := abs_nonneg L
  choose A hA t hflow hAE hfar using fun n => hne (D n) (by linarith [hDL n])
  have hmono : ∀ n {a b}, t n - (|L| + 1) ≤ a → b ≤ t n + (|L| + 1) →
      ∫ s in Icc a b, l2Inner e (formVelocity (A n) s) (formVelocity (A n) s) ≤ 1 / (n + 1) :=
    fun n a b ha hb => (setIntegral_mono_set (continuous_energy e (hA n).contMDiff).integrableOn_Icc
      (.of_forall fun s => l2Inner_self_nonneg _) (Icc_subset_Icc ha hb).eventuallyLE).trans
        (hD n (A n) (hA n) (t n) (hflow n) (hAE n))
  have hflow' : ∀ n, ∀ s ∈ Icc (t n - (|L| + 1)) (t n + (|L| + 1)),
      formVelocity (A n) s = starCurvature e (A n s) := fun n s hs =>
    hflow n s ⟨by linarith [hs.1, hDL n], by linarith [hs.2, hDL n]⟩
  obtain ⟨φ, u, β, hφ, hu, hβ, hβ0, hlim⟩ := exists_subseq ht hG hA (t := t)
    (fun n s hs => hflow' n s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (squeeze_zero (fun n => setIntegral_nonneg measurableSet_Icc fun s _ => l2Inner_self_nonneg _)
      (fun n => hmono n (by linarith) (by linarith)) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨ε₁, hε₁, C, hC, h₁⟩ := exists_slow_of_energy (loopFreeFamily e) 0
  simp only [vectorField_loopFreeFamily] at h₁
  set η := δ / (2 * (|L| + 1))
  have hη : 0 < η := by positivity
  have h2 : 0 < min ε₁ (η ^ 2 / C) := lt_min hε₁ (by positivity)
  obtain ⟨n, hn, hnE⟩ := ((hlim _ (half_pos hδ)).and
    ((tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).eventually
      (ge_mem_nhds h2))).exists
  obtain ⟨s, hs, i, y, hy⟩ := hfar (φ n) (u n) (hu n) β hβ hβ0
  refine hy.not_ge ?_
  have hv : ∀ r ∈ Icc (t (φ n) - |L|) (t (φ n) + |L|), ‖formVelocity (A (φ n)) r i y‖ ≤ η :=
    fun r hr => le_of_sq_le_sq ((h₁ _ (hA (φ n)).contMDiff
      (fun s => ((hA (φ n)).isConnection s).closed) r _ (fun s hs => hflow' (φ n) s
        ⟨by linarith [hs.1, hr.1], by linarith [hs.2, hr.2]⟩) (min_le_left _ _)
      ((hmono (φ n) (by linarith [hr.1]) (by linarith [hr.2])).trans hnE) r (by simp) i y).trans
        ((mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq (by field_simp))) hη.le
  have h3 : ‖A (φ n) s i y - A (φ n) (t (φ n)) i y‖ ≤ δ / 2 := by
    have hLa := le_abs_self L
    have h4 := (convex_Icc (t (φ n) - |L|)
      (t (φ n) + |L|)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => A (φ n) r i y)
      (fun r _ => (hasDerivAt_formVelocity (hA (φ n)).contMDiff r i y).hasDerivWithinAt) hv
      (x := t (φ n)) (y := s) ⟨by linarith, by linarith⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine h4.trans ?_
    have h5 : ‖s - t (φ n)‖ ≤ |L| := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    calc η * ‖s - t (φ n)‖ ≤ η * (|L| + 1) := by gcongr; linarith
      _ = δ / 2 := by simp only [η]; field_simp
  have h4 : gaugeTransform e.toFun (u n) (A (φ n) s) i y - β i y =
      (u n y)⁻¹ * (A (φ n) s i y - A (φ n) (t (φ n)) i y) * u n y +
        (gaugeTransform e.toFun (u n) (A (φ n) (t (φ n))) i y - β i y) := by
    simp only [gaugeTransform, mul_sub, sub_mul]
    abel
  rw [h4, ← add_halves δ]
  refine norm_add_le_of_le ?_ (hn i y)
  rwa [norm_mul, norm_mul, norm_inv, (hu n).2.1, inv_one, one_mul, mul_one]

/-- **Solutions with energy below the first level are near one flat connection** in the middle of
long parts of a cylinder. -/
theorem exists_flat_near_middle {δ : ℝ} (hδ : 0 < δ) (L : ℝ) :
    ∃ D ≥ 0, ∀ (O : Set ℝ) (B : Fin 4 → ℝ × M → ℍ[ℝ]) (s : ℝ), IsOpen O → Icc (s - D) (s + D) ⊆ O →
      IsConnectionOver (𝓡 3) q O B →
      (∀ t ∈ Icc (s - D) (s + D), ∀ i y,
        selfDualCurvature (isLocalFrameOn_cylinderFrame e.isFrame) B i (t, y) = 0) →
      ∫ t in (s - D)..(s + D), ∫ y, ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame e.isFrame)
        B 0 i.succ (t, y)‖ ^ 2 ∂frameVolume e.toFun ≤ E →
      ∃ β, IsConnection (𝓡 3) q β ∧ (∀ i k y, curvature e.isFrame β i k y = 0) ∧
        ∀ t ∈ Icc (s - L) (s + L), ∃ u ∈ gaugeGroup (𝓡 3) q, ∀ i y,
          ‖gaugeTransform e.toFun u (timeSlice B t) i y - β i y‖ ≤ δ := by
  obtain ⟨D, hD0, hD⟩ := exists_near_line ht hG hlev hE hδ L
  refine ⟨max D L, le_max_of_le_left hD0, fun O B s hO hDO hB hB0 hBE => ?_⟩
  have hD1 := le_max_left D L
  have hD2 := le_max_right D L
  obtain ⟨u, C, -, hu, hC, h1⟩ := hB.exists_gradientLine (P := loopFreeFamily e) (π := 0) ht hO
    isClosed_Icc hDO fun t ht i y => by
      rw [gradient_loopFreeFamily]
      exact (add_zero _).trans (hB0 t ht i y)
  have hflow : ∀ r ∈ Icc (-s - D) (-s + D), formVelocity C r = starCurvature e (C r) :=
    fun r hr => by
      have h2 := (h1 (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩).2.2.1
      rwa [neg_neg, vectorField_loopFreeFamily] at h2
  have hE' : ∫ r in Icc (-s - D) (-s + D), l2Inner e (formVelocity C r) (formVelocity C r) ≤ E := by
    have h2 := integral_l2Inner_velocity_eq (B := B) (C := C) (a := s - max D L)
      (b := s + max D L) (by linarith) fun t ht => (h1 t ht).2.2.2
    refine (setIntegral_mono_set (continuous_energy e hC.contMDiff).integrableOn_Icc
      (.of_forall fun s => l2Inner_self_nonneg _) (Icc_subset_Icc ?_ ?_).eventuallyLE).trans
        (h2.trans_le hBE) <;> linarith
  obtain ⟨v, hv, β, hβ, hβ0, hnear⟩ := hD C hC (-s) hflow hE'
  refine ⟨β, hβ, fun i k y => curvature_eq_zero_of_cyclic (fun i => congrFun (congrFun hβ0 i) y)
    i k, fun t htL => ⟨u t * v, mul_mem (hu t) hv, fun i y => ?_⟩⟩
  have h2 := (h1 t ⟨by linarith [htL.1], by linarith [htL.2]⟩).2.1
  rw [gaugeTransform_mul ((hu t).1.mdifferentiable (by simp)) (hv.1.mdifferentiable (by simp))
    (ne_zero_of_mem_gaugeGroup (hu t))]
  refine (le_of_eq ?_).trans (hnear (-t) ⟨by linarith [htL.2], by linarith [htL.1]⟩ i y)
  rw [h2]
  rfl

end Levels

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [MulAction (Fin 2 → ℤˣ) N]

/-- **Solutions on a long neck with energy below the first level are near one flat connection.** -/
theorem exists_flat_near_neck (ht : IsTwist f.toFun pairTwist)
    (hG : ∀ x y : N, ∃ g : Fin 2 → ℤˣ, g • x ∈ connectedComponent y)
    (hlev : ∀ B, IsConnection (𝓡 3) pairTwist B → (∀ i k y, curvature f.isFrame B i k y = 0) →
      ∃ k : ℤ, chernSimons f B = 4 * k) {E : ℝ} (hE : E < 8 * Real.pi ^ 2) {δ : ℝ} (hδ : 0 < δ)
    (L : ℝ) : ∃ D ≥ 0, ∀ (X : TwistedSpace) (O : Set ℝ) (τ : X → ℝ)
      (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : OpenPartialHomeomorph (ℝ × N) X)
      (A : Fin 4 → X → ℍ[ℝ]) (s : ℝ),
      IsProductPart (Fin 2 → ℤˣ) f.toFun X.frame O τ R j → IsOpen O → Measurable τ →
      Icc (s - D) (s + D) ⊆ O → IsConnection (𝓡 4) pairTwist A →
      (∀ i x, τ x ∈ Icc (s - D) (s + D) → selfDualCurvature X.isLocalFrameOn A i x = 0) →
      ∫ x in τ ⁻¹' Ioc (s - D) (s + D),
        chargeDensity X.isLocalFrameOn A x ∂frameVolume X.frame ≤ E →
      ∃ β, IsConnection (𝓡 3) pairTwist β ∧ (∀ i k y, curvature f.isFrame β i k y = 0) ∧
        ∀ t ∈ Icc (s - L) (s + L), ∃ u ∈ gaugeGroup (𝓡 3) pairTwist, ∀ i y,
          ‖gaugeTransform f.toFun u (fun i y => productForm R j A i.succ (t, y)) i y - β i y‖ ≤
            δ := by
  have hc : Nat.card (Fin 2 → ℤˣ) = 4 := by simp
  obtain ⟨D, hD0, hD⟩ := exists_flat_near_middle ht hG (fun B hB hB0 => by
    rw [hc]
    exact_mod_cast hlev B hB hB0) (E := E) (by rw [hc]; push_cast; linarith) hδ L
  refine ⟨D, hD0, fun X O τ R j A s h hO hτ hDO hA hA0 hAE => ?_⟩
  have hd (k : Fin 4) (x : X) : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) (A k) x :=
    (hA k).1.mdifferentiable (by simp) x
  have h0 : ∀ t ∈ Icc (s - D) (s + D), ∀ (i : Fin 3) y,
      ∑ k, selfDualTurn (R y) i k • selfDualCurvature X.isLocalFrameOn A k (j (t, y)) = 0 :=
    fun t hs i y => Finset.sum_eq_zero fun k _ => by
      rw [hA0 k _ (by rw [h.height (t, y) (hDO hs)]; exact hs), smul_zero]
  have h1 : ∀ t ∈ Icc (s - D) (s + D), ∀ i y,
      selfDualCurvature (isLocalFrameOn_cylinderFrame f.isFrame) (productForm R j A) i (t, y) = 0 :=
    fun t hs i y => by
      rw [h.selfDualCurvature_productForm (p := (t, y)) f.isFrame X.isLocalFrameOn (hDO hs)
        fun k => hd k _]
      exact h0 t hs i y
  have h2 := h.integral_mixed_le (he := X.isLocalFrameOn) (0 : SliceTerm f.isFrame pairTwist) hO
    X.isTwist ht hτ (ρ := fun _ => 1) (β := 0) contDiff_const monotone_const
    (fun B _ => by
      have h3 : ∀ B : Fin 3 → N → ℍ[ℝ], (0 : SliceTerm f.isFrame pairTwist).toFun B = 0 :=
        fun _ => rfl
      simp [SliceTerm.function, h3]) hA (a := s - D) (b := s + D) (by linarith) hDO zero_le_one
    fun t hs i y => by
      rw [h0 t hs, one_smul, zero_add]
      rfl
  rw [mul_zero, zero_mul, add_zero] at h2
  exact hD O (productForm R j A) s hO hDO
    (h.isConnectionOver X.isLocalFrameOn X.isTwist ht hA) h1 (h2.trans hAE)

end FurtherProofs.PropertyP
