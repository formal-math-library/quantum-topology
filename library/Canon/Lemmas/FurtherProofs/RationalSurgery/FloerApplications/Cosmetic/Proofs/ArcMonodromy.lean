/-
The root monodromy of two generators joined by an arc of a lower circle.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerApplications.Cosmetic.Proofs.FieldRootsClasses
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerApplications.Cosmetic.Proofs.RootDegree
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerApplications.Cosmetic.TransitionClass
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.LSP.Proofs.HatRank
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.JoinedGenerators
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.Proofs.CompatibleFieldExists

/-!
# Monodromy along an arc

Let two generators of a Heegaard diagram of a rational homology sphere with `p` elements in the
first homology differ at one point, the two points joined by an arc of a lower circle off the
upper ones, and let their classes differ.  A class on the surface with degree zero along the lower
circles and plus or minus `p` along the upper circle of that point, zero along the others, has
along each loop of the surface the monodromy of the two classes, up to one sign.

## Main results

* `FarFloer.Cosmetic.exists_hasRootMonodromy_of_arc`: for tuples with given fields.
* `FarFloer.Cosmetic.exists_hasRootMonodromy_of_generators`: for generators with given classes.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer HeegaardFloer.IsGeneratorSpinClass FloerAnalysis
  FloerAnalysis.SpinClass FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
  FurtherProofs.RationalSurgery.SpinorCocycle PoleDegree EulerVect Bruschlinsky AlgebraicTopology
  SingularSimplex

noncomputable section

namespace FurtherProofs.RationalSurgery.FarFloer.Cosmetic

open FurtherProofs.RationalSurgery

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {g : ℕ} {H₁ H₂ : Set M}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [PreconnectedSpace S] {ι : S → M} {a b : Fin g → Circle → S} {z : S} {x y : Fin g → S}
  {w v v' : ∀ q : M, TangentSpace (𝓡 3) q}

/-- **Monodromy along an arc.** -/
theorem exists_hasRootMonodromy_of_arc (o : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hd : Manifold3.IsHeegaardDiagram g H₁ H₂ (fun i => ι ∘ a i) (fun j => ι ∘ b j))
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x)) (hrange : range ι = H₁ ∩ H₂)
    (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hab : CurveFamily.Crosses a b)
    (hw : IsCompatibleField H₁ H₂ (fun i => ι ∘ a i) (fun j => ι ∘ b j) w)
    (hza : ∀ i, z ∉ range (a i)) (hzb : ∀ j, z ∉ range (b j))
    (σ : Equiv.Perm (Fin g)) {s s' : Fin g → ℝ} {i₀ : Fin g} {t₀ t₀' : ℝ}
    (hs : ∀ k, a k (Circle.exp (s k)) = x k) (hs' : ∀ k, b k (Circle.exp (s' k)) = x (σ k))
    (hy : ∀ k, k ≠ i₀ → y k = x k) (hya : a i₀ (Circle.exp t₀) = y i₀)
    (hyb : b (σ.symm i₀) (Circle.exp t₀') = y i₀) (hne : t₀ ≠ s i₀)
    (hlt : |t₀ - s i₀| < 2 * π)
    (harc : ∀ r ∈ uIoo (s i₀) t₀, ∀ j, a i₀ (Circle.exp r) ∉ range (b j))
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (hv' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v')
    (h : SpinBalls.IsBallChange w (ι z) (ι ∘ x) v)
    (h' : SpinBalls.IsBallChange w (ι z) (ι ∘ y) v')
    (hcls : Manifold.VectorFieldClass.mk v hv ≠ Manifold.VectorFieldClass.mk v' hv')
    {p : ℕ} (hp : p ≠ 0) (hcard : Manifold3.firstHomologyOrder M = p)
    {f : H1 ↥(H₁ ∩ H₂)}
    (hfa : ∀ i (l : C(Circle, ↥(H₁ ∩ H₂))), (∀ c, (l c : M) = ι (a i c)) →
      Bruschlinsky.degree l f = 0)
    {d : ℤ} (hpd : d.natAbs = p)
    (hfb : ∀ j (l : C(Circle, ↥(H₁ ∩ H₂))), (∀ c, (l c : M) = ι (b j c)) →
      Bruschlinsky.degree l f = if j = σ.symm i₀ then d else 0)
    (l : C(Circle, ↥(H₁ ∩ H₂))) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ γ : Path (l 1) (l 1),
      (∀ t : unitInterval, γ t = l (Circle.exp (2 * π * t))) →
      HasRootMonodromy he p (Manifold.VectorFieldClass.mk v hv)
        (Manifold.VectorFieldClass.mk v' hv') (γ.map continuous_subtype_val)
        ((ε * Bruschlinsky.degree l f : ℤ) : ZMod p) := by
  have : ConnectedSpace M := hM.2.2.2.2.1
  have hH : H₁ ∪ H₂ = univ := hd.isHeegaardSplitting.union_eq_univ
  obtain ⟨F, hFb, hFl, hFc⟩ := exists_lowerFlow hw hH
  obtain ⟨G, hGb, hGl, hGc⟩ := exists_lowerFlow (isCompatibleField_neg hw)
    ((union_comm _ _).trans hH)
  -- the circles on the level
  have hmem : ∀ q : S, ι q ∈ H₁ ∩ H₂ := fun q => hrange.le (mem_range_self q)
  let Tr : C(↥(H₁ ∩ H₂), F.level) := ⟨fun q => ⟨q, hFl.ge q.2⟩, by fun_prop⟩
  let A : Fin g → C(Circle, ↥(H₁ ∩ H₂)) := fun i =>
    ⟨fun c => ⟨ι (a i c), hmem _⟩, (hemb.continuous.comp (ha.continuous i)).subtype_mk _⟩
  let B : Fin g → C(Circle, ↥(H₁ ∩ H₂)) := fun j =>
    ⟨fun c => ⟨ι (b j c), hmem _⟩, (hemb.continuous.comp (hb.continuous j)).subtype_mk _⟩
  obtain ⟨u, u', hu, hu', hcu, hcu', hG3⟩ := exists_transition_class he hH hι hemb hdι hrange ha hb
    hab hw hza hzb σ hs hs' hy hya hyb hne hlt harc hv hv' h h' hcls F G hFb hFl hFc hGb hGl hGc
    (a' := fun i => Tr.comp (A i)) (b' := fun j => Tr.comp (B j)) (fun _ _ => rfl) fun _ _ => rfl
  -- unit lifts on the two sides
  set K : C(M, ℝ × ℂ) := fieldMap he u hu with hK
  set K' : C(M, ℝ × ℂ) := fieldMap he u' hu' with hK'
  have hK0 : ∀ q, K q ≠ 0 := fieldMap_ne_zero he hu
  have hK0' : ∀ q, K' q ≠ 0 := fieldMap_ne_zero he hu'
  obtain ⟨r₁, hr₁, hl₁⟩ := F.exists_lift_below K.continuous hK0
  obtain ⟨r₂, hr₂, hl₂⟩ := G.exists_lift_below K.continuous hK0
  obtain ⟨r₃, hr₃, hl₃⟩ := F.exists_lift_below K'.continuous hK0'
  obtain ⟨r₄, hr₄, hl₄⟩ := G.exists_lift_below K'.continuous hK0'
  rw [hFb] at hr₁ hl₁ hr₃ hl₃
  rw [hGb] at hr₂ hl₂ hr₄ hl₄
  obtain ⟨s₁, hs₁, n₁⟩ := exists_unit_lift hK0 hr₁ hl₁
  obtain ⟨s₂, hs₂, n₂⟩ := exists_unit_lift hK0 hr₂ hl₂
  obtain ⟨t₁, ht₁, m₁⟩ := exists_unit_lift hK0' hr₃ hl₃
  obtain ⟨t₂, ht₂, m₂⟩ := exists_unit_lift hK0' hr₄ hl₄
  obtain ⟨c, hc⟩ := exists_factor_circleMap (hs₁.mono inter_subset_left)
    (hs₂.mono inter_subset_right) (fun q hq => n₁ q hq.1) fun q hq => n₂ q hq.2
  obtain ⟨c', hc'⟩ := exists_factor_circleMap (ht₁.mono inter_subset_left)
    (ht₂.mono inter_subset_right) (fun q hq => m₁ q hq.1) fun q hq => m₂ q hq.2
  let Ts : C(F.level, ↥(H₁ ∩ H₂)) := ⟨fun q => ⟨q, hFl.le q.2⟩, by fun_prop⟩
  obtain ⟨xA, hxA, ε, hε, hdeg⟩ := hG3 (hFb ▸ hs₁.continuousOn) (hGb ▸ hs₂.continuousOn)
    (hFb ▸ ht₁.continuousOn) (hGb ▸ ht₂.continuousOn) (fun q hq => (hs₁.lifts q (hFb ▸ hq)).2)
    (fun q hq => (hs₂.lifts q (hGb ▸ hq)).2) (fun q hq => (ht₁.lifts q (hFb ▸ hq)).2)
    (fun q hq => (ht₂.lifts q (hGb ▸ hq)).2) (c.comp Ts) (c'.comp Ts)
    (fun q => by
      rw [show spinorFactor (s₁ (q : M)) (s₂ q) = c (Ts q) from (hc (Ts q)).symm, Circle.norm_coe,
        Complex.ofReal_one, one_mul]
      rfl)
    fun q => by
      rw [show spinorFactor (t₁ (q : M)) (t₂ q) = c' (Ts q) from (hc' (Ts q)).symm, Circle.norm_coe,
        Complex.ofReal_one, one_mul]
      rfl
  set xA' : H1 ↥(H₁ ∩ H₂) := Bruschlinsky.pullback Tr xA
  set f' : H1 ↥(H₁ ∩ H₂) := (ε * d.sign) • f
  have hxA' : xA' ∈ degreeKer A := LinearMap.mem_ker.2 <| funext fun i => by
    simpa [xA', Bruschlinsky.degree_pullback] using congrFun (LinearMap.mem_ker.1 hxA) i
  have hf' : f' ∈ degreeKer A := LinearMap.mem_ker.2 <| funext fun i => by
    simp [f', hfa i (A i) fun _ => rfl]
  have hdeg' : (p : ℤ) • (cls c - cls c' - xA') - f' ∈ degreeKer B :=
    LinearMap.mem_ker.2 <| funext fun j => by
      have h1 := hdeg j
      rw [map_sub, map_sub, degree_cls, degree_cls] at h1
      simp only [LinearMap.pi_apply, Pi.zero_apply, map_sub, map_smul, smul_eq_mul, f', xA',
        Bruschlinsky.degree_pullback, hfb j (B j) fun _ => rfl, degree_cls]
      rw [show (c.comp (B j)) = (c.comp Ts).comp (Tr.comp (B j)) from
          ContinuousMap.ext fun _ => rfl,
        show (c'.comp (B j)) = (c'.comp Ts).comp (Tr.comp (B j)) from
          ContinuousMap.ext fun _ => rfl, h1]
      split_ifs
      · rw [← hpd, mul_assoc, ← Int.abs_eq_natAbs, Int.sign_mul_self_eq_abs]
        ring
      · ring
  refine ⟨ε * d.sign, ?_, fun γ hγ => ?_⟩
  · rcases Int.natAbs_eq d with hd' | hd' <;> rcases hε with rfl | rfl <;>
      rcases lt_or_gt_of_ne (show d ≠ 0 by omega) with h0 | h0 <;>
      simp [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h0]
  obtain ⟨θ, hθ⟩ := exists_hasRootMonodromy (he := he) o hp hcard
    (Manifold.VectorFieldClass.mk v hv) (Manifold.VectorFieldClass.mk v' hv') (l 1 : M)
  have H := hθ (γ.map continuous_subtype_val)
  have hk := eq_degree_of_isRootMonodromy hM hd hw (a := A) (b := B)
    (fun i u₁ u₂ e => (ha.injective i) (hemb.injective (congrArg Subtype.val e)))
    (fun j u₁ u₂ e => (hb.injective j) (hemb.injective (congrArg Subtype.val e)))
    (fun _ _ => rfl) (fun _ _ => rfl) (hmem z)
    (fun i ⟨u₁, e⟩ => hza i ⟨u₁, hemb.injective e⟩) (fun j ⟨u₁, e⟩ => hzb j ⟨u₁, hemb.injective e⟩)
    hs₁ hs₂ ht₁ ht₂ hc hc' hxA' hf' hdeg' l hγ (H.isRootMonodromy o hcu hcu')
  rw [hk] at H
  simpa [f', mul_comm, mul_assoc] using H

/-- **Monodromy of two generators** with different classes, on a diagram with analytic data. -/
theorem exists_hasRootMonodromy_of_generators
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M) (D : AnalyticDiagram o)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {cx cy : Manifold.VectorFieldClass (𝓡 3) M} {gx gy : D.Generator}
    (hx : gx ∈ D.spinGenerators cx) (hy : gy ∈ D.spinGenerators cy) (hcls : cx ≠ cy)
    {P Q : Fin (D.genus + 1 - 1) → D.Surface} (hP : SymmetricProductSpace.mk P = gx.1)
    (hQ : SymmetricProductSpace.mk Q = gy.1) (σ : Equiv.Perm (Fin (D.genus + 1 - 1)))
    {s s' : Fin (D.genus + 1 - 1) → ℝ} {i₀ : Fin (D.genus + 1 - 1)} {t₀ t₀' : ℝ}
    (hs : ∀ k, D.lower k (Circle.exp (s k)) = P k)
    (hs' : ∀ k, D.upper k (Circle.exp (s' k)) = P (σ k)) (hPQ : ∀ k, k ≠ i₀ → Q k = P k)
    (hya : D.lower i₀ (Circle.exp t₀) = Q i₀) (hyb : D.upper (σ.symm i₀) (Circle.exp t₀') = Q i₀)
    (hne : t₀ ≠ s i₀) (hlt : |t₀ - s i₀| < 2 * π)
    (harc : ∀ r ∈ uIoo (s i₀) t₀, ∀ j, D.lower i₀ (Circle.exp r) ∉ range (D.upper j))
    {p : ℕ} (hp : p ≠ 0) (hcard : Manifold3.firstHomologyOrder M = p)
    {f : H1 ↥(D.lowerBody ∩ D.upperBody)}
    (hfa : ∀ i (l : C(Circle, ↥(D.lowerBody ∩ D.upperBody))),
      (∀ c, (l c : M) = D.inclusion (D.lower i c)) → Bruschlinsky.degree l f = 0)
    {d : ℤ} (hpd : d.natAbs = p)
    (hfb : ∀ j (l : C(Circle, ↥(D.lowerBody ∩ D.upperBody))),
      (∀ c, (l c : M) = D.inclusion (D.upper j c)) →
      Bruschlinsky.degree l f = if j = σ.symm i₀ then d else 0)
    (l : C(Circle, ↥(D.lowerBody ∩ D.upperBody))) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ γ : Path (l 1) (l 1),
      (∀ t : unitInterval, γ t = l (Circle.exp (2 * π * t))) →
      HasRootMonodromy he p cx cy (γ.map continuous_subtype_val)
        ((ε * Bruschlinsky.degree l f : ℤ) : ZMod p) := by
  obtain ⟨hA, hB, hAB⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  have hD := D.isDiagram.isPointed
  have hC := D.isDiagram.complexStructure
  have hsurf : PreconnectedSpace D.Surface := by
    refine ⟨hC.isEmbedding.isInducing.isPreconnected_image.1 ?_⟩
    rw [image_univ, hC.range_eq]
    exact hD.isHeegaardSplitting.isConnected_inter.isPreconnected
  obtain ⟨w, hw⟩ := exists_isCompatibleField D
  have hz : ∀ i, D.basepoint ∉ range (D.lower i) ∧ D.basepoint ∉ range (D.upper i) := fun i =>
    ⟨fun ⟨u, hu⟩ => (basepoint_notMem_circles D i).1 ⟨u, congrArg D.inclusion hu⟩,
      fun ⟨u, hu⟩ => (basepoint_notMem_circles D i).2 ⟨u, congrArg D.inclusion hu⟩⟩
  -- fields of the two tuples over one compatible field
  have key : ∀ (R : Fin (D.genus + 1 - 1) → D.Surface) (z : D.Generator)
      (c : Manifold.VectorFieldClass (𝓡 3) M), SymmetricProductSpace.mk R = z.1 →
      z ∈ D.spinGenerators c → (∀ k, R k ∈ range (D.lower k)) →
      (∀ k, R k ∈ range (D.upper (σ.symm k))) →
      ∃ (v : ∀ q : M, TangentSpace (𝓡 3) q)
        (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v),
        SpinBalls.IsBallChange w (D.inclusion D.basepoint) (D.inclusion ∘ R) v ∧
          Manifold.VectorFieldClass.mk v hv = c := fun R z c hR hc hα hβ => by
    obtain ⟨v, hv, hball⟩ := exists_isBallChange hw hD.isHeegaardSplitting.union_eq_univ
      (x := D.inclusion ∘ R) (Equiv.refl _) σ.symm
      (fun k => (hα k).imp fun u hu => congrArg D.inclusion hu)
      (fun k => (hβ k).imp fun u hu => congrArg D.inclusion hu) (hD.basepoint_mem 0).1
      (fun i => (basepoint_notMem_circles D i).1) fun i => (basepoint_notMem_circles D i).2
    exact ⟨v, hv, hball, eq_of_mem_spinGenerators he D
      ⟨R, hR, SpinBalls.isGeneratorSpinClass_iff.2 ⟨w, hw, v, hv, hball, rfl⟩⟩ hc⟩
  obtain ⟨v, hv, hball, rfl⟩ := key P gx cx hP hx (fun k => ⟨_, hs k⟩)
    fun k => ⟨_, (hs' (σ.symm k)).trans (by rw [Equiv.apply_symm_apply])⟩
  obtain ⟨v', hv', hball', rfl⟩ := key Q gy cy hQ hy
    (fun k => (eq_or_ne k i₀).elim (fun e => e ▸ ⟨_, hya⟩)
      fun e => ⟨_, (hs k).trans (hPQ k e).symm⟩)
    fun k => (eq_or_ne k i₀).elim (fun e => e ▸ ⟨_, hyb⟩) fun e =>
      ⟨_, (hs' (σ.symm k)).trans (by rw [Equiv.apply_symm_apply, hPQ k e])⟩
  exact exists_hasRootMonodromy_of_arc o hM he
    (HeegaardFloer.isHeegaardDiagram_of_isPointed rfl rfl hD) hC.contMDiff hC.isEmbedding
    hC.injective_mfderiv hC.range_eq hA hB hAB hw (fun i => (hz i).1) (fun j => (hz j).2) σ hs hs'
    hPQ hya hyb hne hlt harc hv hv' hball hball' hcls hp hcard hfa hpd hfb l

end FurtherProofs.RationalSurgery.FarFloer.Cosmetic

end
