/-
The transition class of two generators differing on an arc of a lower circle.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerApplications.Cosmetic.ClassesOfDegrees
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerApplications.Cosmetic.EdgeTurns
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerApplications.Cosmetic.TransitionTwist

/-!
# The transition class of two neighbouring generators

Let two tuples of different classes differ in one point, and let the two points be joined by an
arc of a lower circle with no upper circle between them, both on one upper circle.  The difference
of the transition classes of their fields is, up to a class of degree zero along the lower circles,
of degree zero along the other upper circles and of degree one, up to sign, along this one.

Turaev, *A combinatorial formulation for the Seiberg–Witten invariants of 3-manifolds*;
Ozsváth–Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, 2.6.

## Main results

* `FarFloer.Cosmetic.exists_transition_class`: the class.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree EulerVect HeegaardFloer HeegaardFloer.CurveFamily
  HeegaardFloer.IsGeneratorSpinClass FloerAnalysis FloerAnalysis.SpinClass
  FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

noncomputable section

namespace FurtherProofs.RationalSurgery.FarFloer.Cosmetic

open FurtherProofs.RationalSurgery

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {g : ℕ} {H₁ H₂ : Set M}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [PreconnectedSpace S]
  {ι : S → M} {a b : Fin g → Circle → S} {z : S} {x y : Fin g → S}
  {w v v' : ∀ q : M, TangentSpace (𝓡 3) q}

/-- **The transition class of two generators differing on an arc.**  For two tuples of different
classes which differ in one point, the two points bounding an arc of a lower circle which meets
the upper ones in these points only, both on one upper circle, the transition classes differ, up
to a class of degree zero along the lower circles, by a class of degree `±1` along that upper
circle and zero along the others. -/
theorem exists_transition_class
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hH : H₁ ∪ H₂ = univ)
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x)) (hrange : range ι = H₁ ∩ H₂)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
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
    (F : LowerFlow w g) (G : LowerFlow (fun q => -w q) g)
    (hFb : F.below = H₁) (hFl : F.level = H₁ ∩ H₂) (hFc : ∀ i, F.circle i = range (ι ∘ a i))
    (hGb : G.below = H₂) (hGl : G.level = H₂ ∩ H₁) (hGc : ∀ j, G.circle j = range (ι ∘ b j))
    {a' b' : Fin g → C(Circle, F.level)} (ha' : ∀ i r, (a' i r : M) = ι (a i r))
    (hb' : ∀ j r, (b' j r : M) = ι (b j r)) :
    ∃ (u u' : ∀ q : M, TangentSpace (𝓡 3) q)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
      (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u'),
      Manifold.VectorFieldClass.mk u hu = Manifold.VectorFieldClass.mk v hv ∧
      Manifold.VectorFieldClass.mk u' hu' = Manifold.VectorFieldClass.mk v' hv' ∧
      ∀ {s₁ s₂ t₁ t₂ : M → ℂ × ℂ}, ContinuousOn s₁ F.below → ContinuousOn s₂ G.below →
        ContinuousOn t₁ F.below → ContinuousOn t₂ G.below →
        (∀ q ∈ F.below, IsSpinor (frameCoord he q (u q)) (s₁ q) ∧ s₁ q ≠ 0) →
        (∀ q ∈ G.below, IsSpinor (frameCoord he q (u q)) (s₂ q) ∧ s₂ q ≠ 0) →
        (∀ q ∈ F.below, IsSpinor (frameCoord he q (u' q)) (t₁ q) ∧ t₁ q ≠ 0) →
        (∀ q ∈ G.below, IsSpinor (frameCoord he q (u' q)) (t₂ q) ∧ t₂ q ≠ 0) →
        ∀ c c' : C(F.level, Circle),
          (∀ q : F.level, spinorFactor (s₁ q) (s₂ q) = ‖spinorFactor (s₁ q) (s₂ q)‖ * c q) →
          (∀ q : F.level, spinorFactor (t₁ q) (t₂ q) = ‖spinorFactor (t₁ q) (t₂ q)‖ * c' q) →
          ∃ xA ∈ degreeKer a', ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
            ∀ j, Bruschlinsky.degree (b' j) (Bruschlinsky.cls c - Bruschlinsky.cls c' - xA) =
              if j = σ.symm i₀ then ε else 0 := by
  classical
  have : Nonempty S := ⟨z⟩
  have hlev : G.level = F.level := by rw [hGl, hFl, inter_comm]
  have hLi : ∀ q, Injective (frameMap he q) := injective_frameMap he
  have hLc := continuous_frameMap he
  set L₂ : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ := fun q => -frameMap he q
  have hLi₂ : ∀ q, Injective (L₂ q) := fun q => neg_injective.comp (hLi q)
  have hrange' : range ι = F.level := hrange.trans hFl.symm
  obtain ⟨τ, hτ, hsign⟩ := exists_surfaceSign hι hdι hLc hLi F.f_smooth
    (fun p => show ι p ∈ F.level from hrange'.le (mem_range_self p))
    (V := w) (continuous_frame hLc hw.1.continuous)
    fun p => (F.increasing _ (F.ne_zero_of_level (hrange'.le (mem_range_self p)))).ne'
  have hsign₂ : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L₂ (fun q => -w q) (chartAt ℂ p₀) u := fun p₀ u hu => by
    refine (hsign p₀ u hu).trans_eq ?_
    have hneg : ∀ c : ℂ, chartVel ι L₂ (chartAt ℂ p₀) u c =
        -chartVel ι (frameMap he) (chartAt ℂ p₀) u c := fun c => rfl
    have htn : ∀ N A B : ℝ × ℂ, triple N (-A) (-B) = triple N A B := fun N A B => by
      simp [triple]
      ring
    simp only [surfaceTriple, hneg, L₂, LinearMap.neg_apply, map_neg, neg_neg]
    exact congrArg _ (htn _ _ _).symm
  have hFc' : ∀ i, range (fun c => ι (a i c)) = F.circle i := fun i => (hFc i).symm
  have hGc' : ∀ j, range (fun c => ι (b j c)) = G.circle j := fun j => (hGc j).symm
  have hC : ∀ i, IsCompact (F.circle i) := fun i =>
    hFc' i ▸ isCompact_range (hemb.continuous.comp (ha.continuous i))
  have hne' : ∀ i, (F.circle i).Nonempty := fun i => hFc' i ▸ range_nonempty _
  have hC' : ∀ j, IsCompact (G.circle j) := fun j =>
    hGc' j ▸ isCompact_range (hemb.continuous.comp (hb.continuous j))
  have hne'' : ∀ j, (G.circle j).Nonempty := fun j => hGc' j ▸ range_nonempty _
  have hzc : ∀ i, ι z ∉ F.circle i := fun i h => by
    obtain ⟨r, hr⟩ := (hFc' i).ge h
    exact hza i ⟨r, hemb.injective hr⟩
  have hzc' : ∀ j, ι z ∉ G.circle j := fun j h => by
    obtain ⟨r, hr⟩ := (hGc' j).ge h
    exact hzb j ⟨r, hemb.injective hr⟩
  have hzF : ι z ∈ F.level := hrange'.le (mem_range_self z)
  have hzU : ι z ∈ ((⋃ i, F.circle i) ∪ ⋃ j, G.circle j)ᶜ := by simp [hzc, hzc']
  have hUo : IsOpen ((⋃ i, F.circle i) ∪ ⋃ j, G.circle j)ᶜ :=
    ((isCompact_iUnion hC).union (isCompact_iUnion hC')).isClosed.isOpen_compl
  -- discs and bands beside them
  obtain ⟨O₂, D₂, hzO₂, hOD₂, hD₂, hD₂c, hO₂, -, -, -, hext₂⟩ :=
    G.exists_sourceDisc (hlev.ge hzF) ((G.tendsto_atBot_of_level (hlev.ge hzF)).resolve_right
      fun ⟨j, hj⟩ => hzc' j hj) hUo hzU
  obtain ⟨O₁, D₁, hzO₁, hOD₁, hD₁, hD₁c, hO₁, -, -, -, hext₁⟩ :=
    F.exists_sourceDisc hzF ((F.tendsto_atBot_of_level hzF).resolve_right
      fun ⟨i, hi⟩ => hzc i hi) hUo hzU
  have hcd : Pairwise fun i j => Disjoint (F.circle i) (F.circle j) := fun i j hij =>
    disjoint_left.2 fun q hqi hqj => hij (F.injective (tendsto_nhds_unique hqi.2 hqj.2))
  have hcd' : Pairwise fun i j => Disjoint (G.circle i) (G.circle j) := fun i j hij =>
    disjoint_left.2 fun q hqi hqj => hij (G.injective (tendsto_nhds_unique hqi.2 hqj.2))
  obtain ⟨V, hV, hCV, hVD, hVd⟩ := exists_pairwise_separated hC hD₁c hcd fun i =>
    disjoint_left.2 fun q hq hqD => (hD₁ hqD).2 (Or.inl (mem_iUnion.2 ⟨i, hq⟩))
  obtain ⟨B₀, hB₀V⟩ := F.exists_bands (L := frameMap he) hLc hLi hC hne' hV hCV hVd
  obtain ⟨V', hV', hCV', hVD', hVd'⟩ := exists_pairwise_separated hC' (hD₁c.union hD₂c) hcd'
    fun j => disjoint_left.2 fun q hq hqD => hqD.elim
      (fun h => (hD₁ h).2 (Or.inr (mem_iUnion.2 ⟨j, hq⟩)))
      fun h => (hD₂ h).2 (Or.inr (mem_iUnion.2 ⟨j, hq⟩))
  obtain ⟨B'₀, hB'₀V⟩ := G.exists_bands (L := L₂) hLc.neg hLi₂ hC' hne'' hV' hCV' hVd'
  -- the angles
  choose Φ ρ hρ hsurj hper hmono hΦ _ using fun i => B₀.exists_surface_angle hι hemb hdι hrange'
    hLc hLi i hτ hsign (ha.injective i) (ha.contMDiff i) (ha.velocity_ne_zero i) (hFc' i)
  choose Φ' ρ' hρ' hsurj' hper' hmono' hΦ' _ using fun j => B'₀.exists_surface_angle hι hemb hdι
    (hrange'.trans hlev.symm) hLc.neg hLi₂ j hτ hsign₂ (hb.injective j) (hb.contMDiff j)
    (hb.velocity_ne_zero j) (hGc' j)
  choose θx hθx using fun i => hsurj i (s i)
  obtain ⟨θt, hθt⟩ := hsurj i₀ t₀
  choose θx' hθx' using fun j => hsurj' j (s' j)
  set j₀ := σ.symm i₀ with hj₀
  obtain ⟨θt', hθt'⟩ := hsurj' j₀ t₀'
  have hσ : σ j₀ = i₀ := by simp [j₀]
  set θy := update θx i₀ θt with hθy
  set θy' := update θx' j₀ θt' with hθy'
  have hx0 : a i₀ (Circle.exp (Φ i₀ (θx i₀))) = b j₀ (Circle.exp (s' j₀)) := by
    rw [hθx, hs, hs', hσ]
  have hy0 : a i₀ (Circle.exp (Φ i₀ (θy i₀))) = b j₀ (Circle.exp t₀') := by
    rw [hθy, update_self, hθt, hya, hyb]
  obtain ⟨B, B', η, hp, hband, hp', hband', hη0, hη, hedge, hother, hsum⟩ :=
    exists_bands_edge_turns B₀ B'₀ hemb hrange' hlev ha hb hab hFc' hGc' (hρ i₀) (hper i₀)
      (hmono i₀) (hΦ i₀) (θx := θx) (θy := θy) (fun i hi => update_of_ne hi _ _)
      (by rw [hθy, update_self, hθt, hθx]; exact hne)
      (by rw [hθy, update_self, hθt, hθx]; exact hlt)
      (by rw [hθy, update_self, hθt, hθx]; exact harc)
      (fun i => ⟨σ.symm i, by
        rw [← hΦ, hθx, hs, show x i = x (σ (σ.symm i)) by rw [Equiv.apply_symm_apply], ← hs']
        exact hGc' _ ▸ mem_range_self _⟩)
      hx0 (ν₀ := θx' j₀) (φ₀ := s' j₀) (by rw [← hΦ', hθx']) hy0 (ν₁ := θt') (φ₁ := t₀')
      (by rw [← hΦ', hθt'])
  have hOb : ∀ i, Disjoint O₁ (B.band i) := fun i =>
    ((hVD i).symm.mono hOD₁ ((hband i).trans (hB₀V i)))
  have hOb' : ∀ j, Disjoint (O₁ ∪ O₂) (B'.band j) := fun j =>
    ((hVD' j).symm.mono (union_subset_union hOD₁ hOD₂) ((hband' j).trans (hB'₀V j)))
  obtain ⟨u, u', hu, hu', hcu, hcu', htwist⟩ := exists_twisted_fields (x := ι ∘ x) (y := ι ∘ y)
    he hw
    (hFl ▸ hzF) hlev hFc hGc hC hC' B B' hO₁ hzO₁ hOb hO₂ hzO₂
    (fun j => (hOb' j).mono_left subset_union_right) hext₁ hext₂ hη0 hη one_pos
    (by linarith [Real.pi_gt_three]) σ (θx := θx) (θy := θy) (θx' := θx') (θy' := θy')
    (fun k => by rw [hp, ← hΦ, hθx, hs]; rfl)
    (fun k => by
      by_cases hk : k = i₀
      · subst hk
        rw [hp, hθy, update_self, ← hΦ, hθt, hya]
        rfl
      · rw [hp, hθy, update_of_ne hk, ← hΦ, hθx, hs, comp_apply, hy k hk])
    (fun k => by rw [hp', ← hΦ', hθx', hs']; rfl)
    (fun k => by
      by_cases hk : k = j₀
      · subst hk
        rw [hp', hθy', update_self, ← hΦ', hθt', hyb, hσ]
        rfl
      · rw [hp', hθy', update_of_ne hk, ← hΦ', hθx', hs', comp_apply,
          hy _ fun e => hk (by rw [hj₀, ← e, Equiv.symm_apply_apply])])
    (fun j δ θ hδ => ⟨fun h => disjoint_left.1 (hOb' j) (Or.inl h)
      ⟨(δ, θ), ⟨abs_le.1 hδ.le, mem_univ _⟩, rfl⟩, hedge j δ θ hδ⟩)
    hρ hρ' hsurj hsurj' hper hper' hmono hmono' (a' := a') (b' := b')
    (fun i θ => by rw [ha', hp, hΦ]) (fun j θ => by rw [hb', hp', hΦ']) hv hv' h h'
  refine ⟨u, u', hu, hu', hcu, hcu',
    fun {s₁ s₂ t₁ t₂} hs₁ hs₂ ht₁ ht₂ l₁ l₂ l₁' l₂' c c' hc hc' => ?_⟩
  obtain ⟨xA, hxA, hw'⟩ := htwist hs₁ hs₂ ht₁ ht₂ l₁ l₂ l₁' l₂' c c' hc hc'
  refine ⟨xA, hxA, ?_⟩
  set d : Fin g → ℤ := fun j =>
    Bruschlinsky.degree (b' j) (Bruschlinsky.cls c - Bruschlinsky.cls c' - xA)
  have habs : ∀ j, |ρ' j * d j| = |d j| := fun j => by
    rw [abs_mul]
    rcases hρ' j with e | e <;> simp [e]
  have hzero : ∀ j, j ≠ j₀ → d j = 0 := fun j hj => by
    rw [← abs_eq_zero, ← habs, abs_eq_zero]
    exact hother j hj _ (hw' j _ (abs_of_pos (B'.ε_pos j)))
  have hle : |d j₀| ≤ 1 := by
    have := hsum _ _ (hw' j₀ _ (abs_of_pos (B'.ε_pos j₀)))
      (hw' j₀ _ (by rw [abs_neg, abs_of_pos (B'.ε_pos j₀)]))
    rw [habs] at this
    linarith
  have hne0 : d j₀ ≠ 0 := fun e => hcls <| by
    rw [← hcu, ← hcu']
    refine mk_eq_mk_of_degreeKer he F G (hFb ▸ hGb ▸ hH) (by rw [hFb, hGb, hFl]) hlev (a := a')
      (b := b') (fun i r r' hr => ha.injective i (hemb.injective (by
        rw [← ha', ← ha', hr]))) (fun j r r' hr => hb.injective j (hemb.injective (by
        rw [← hb', ← hb', hr]))) (fun i => ?_) (fun j => ?_) hzF hzc hzc' hu hu' hs₁ hs₂ ht₁ ht₂
      l₁ l₂ l₁' l₂' hc hc' hxA ?_
    · rw [← hFc']
      exact congrArg range (funext (ha' i))
    · rw [← hGc']
      exact congrArg range (funext (hb' j))
    · obtain ⟨v, hv⟩ := Bruschlinsky.cls_surjective (Bruschlinsky.cls c - Bruschlinsky.cls c' - xA)
      rw [← hv]
      refine mem_degreeKer.2 fun j => ?_
      rw [← Bruschlinsky.degree_cls, hv]
      by_cases hj : j = j₀
      exacts [hj ▸ e, hzero j hj]
  refine ⟨d j₀, ?_, fun j => ?_⟩
  · have := abs_le.1 hle
    omega
  · split_ifs with hj
    exacts [hj ▸ rfl, hzero j hj]

end FurtherProofs.RationalSurgery.FarFloer.Cosmetic

end
