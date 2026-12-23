/-
Small squares of tamed strip maps for nearby complex structures carry little energy.
-/
import Canon.Lemmas.FloerAnalysis.CONT.UniformSmallEnergy

/-!
# Small squares of tamed strip maps near a parameter

Let `Φ t` identify the symmetric products of the surfaces `T t` of a trivialised family with that of
the fixed surface.  Strip maps with their edges on two tori that are tamed on `T t` with one
constant, and stay, after comparison, where the area form has primitives that vanish on the curves,
carry little energy on small squares, with one radius for all parameters near the base.  For the
discs of pulled back paths this is
`FloerAnalysis.IsTrivialisedFamily.exists_eventually_small_energy`.

## Main results

* `FurtherTheory.FloerNaturality.exists_eventually_small_squares`: the bound.
-/

open scoped Manifold ContDiff Topology ENNReal
open HeegaardFloer HeegaardFloer.ModuliTransport Set Filter Function Metric MeasureTheory
  SymmetricProductSpace FloerAnalysis

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : P → Type*}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)]
  {h : ∀ a, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (T a) d}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set P} {a₀ : P} {W : Set (SymmetricProductSpace S d)}
  (hF : IsTrivialisedFamily h Φ g g' U a₀ W)
  {O : Set S} {lamA lamB : S → ℂ →L[ℝ] ℝ} {a b : Fin d → Set S}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {e : SymmetricProductSpace S d → X}

include hF

/-- **Small squares near a parameter carry little energy**: one radius serves, for the parameters
near the base, all strip maps on open sets that are tamed on the surfaces with the constant `C₁` and
stay, after comparison, in `O`. -/
theorem exists_eventually_small_squares (hg : IsInvariantI g)
    (haW : Disjoint (torus a) W) (hbW : Disjoint (torus b) W)
    (ha : ∀ k, IsClosed (a k)) (hb : ∀ k, IsClosed (b k))
    (had : Pairwise fun i j => Disjoint (a i) (a j))
    (hbd : Pairwise fun i j => Disjoint (b i) (b j))
    (hlA : IsAreaPrimitive g O lamA) (hlB : IsAreaPrimitive g O lamB) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hbA : ∀ p ∈ O, ∀ ζ, lamA p ζ ^ 2 ≤ C₀ * metricAt g p ζ ζ)
    (hbB : ∀ p ∈ O, ∀ ζ, lamB p ζ ^ 2 ≤ C₀ * metricAt g p ζ ζ)
    (htA : ∀ i, ∀ (p : S) (ζ : ℂ), IsTangentVector (a i) p ζ → lamA p ζ = 0)
    (htB : ∀ i, ∀ (p : S) (ζ : ℂ), IsTangentVector (b i) p ζ → lamB p ζ = 0)
    (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, X) ∞ e) {C₁ : ℝ} (hC₁ : 0 < C₁) {η : ℝ} (hη : 0 < η)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > (0 : ℝ), ∀ᶠ t in 𝓝 a₀, ∀ {D : Set (ℝ × ℝ)} {v : ℝ × ℝ → SymmetricProductSpace S d},
      IsOpen D → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v (D ∩ Icc (0 : ℝ) 1 ×ˢ univ) →
      (∀ w ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, ∀ p ∈ points (comparisonMap h Φ t (v w)), p ∈ O) →
      (∀ s : ℝ, ((0, s) : ℝ × ℝ) ∈ D → v (0, s) ∈ torus b) →
      (∀ s : ℝ, ((1, s) : ℝ × ℝ) ∈ D → v (1, s) ∈ torus a) →
      (∀ w ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ, IsTamedAt (g' t) C₁ (fun w => Φ t (v w)) w ∧
        ∀ᶠ w' in 𝓝[≠] w, (points (Φ t (v w'))).Nodup) →
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z δ ⊆ D → ∀ s ≤ r,
        ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
          ENNReal.ofReal (‖fderiv ℝ (fun w => e (v w)) w‖ ^ 2) ≤ ENNReal.ofReal η := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : Subsingleton (SymmetricProductSpace S 0) := mk_surjective.subsingleton
    refine ⟨1, one_pos, Eventually.of_forall fun t {D v} _ _ _ _ _ _ z _ _ s _ => ?_⟩
    have hconst : (fun w => e (v w)) = fun _ => e (v 0) :=
      funext fun w => congrArg e (Subsingleton.elim _ _)
    simp [hconst]
  have : NeZero d := ⟨hd.ne'⟩
  have : CompactSpace (SymmetricProductSpace S d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (E := Fin d → ℂ) (M := SymmetricProductSpace S d)
  obtain ⟨Ce, hCe0, hCe⟩ := exists_forall_sq_norm_mfderiv_le G he isCompact_univ
  obtain ⟨CG, hCG0, hCG⟩ := exists_eventually_inner_mfderiv_le (g := g) G hF.isOpen_params
    hF.base_mem hF.contMDiffOn_tupleMap
  obtain ⟨C, hC0, hC⟩ := hF.exists_eventually_inner_le hg
  obtain ⟨r, hr, hmain⟩ := FloerAnalysis.exists_small_energy (W := X) (d := d)
    (C₁ := C₁) (C₂ := C₀ * C) (C₃ := Ce * CG * C + 1) hC₁ (by positivity)
    (by positivity) hδ hη
  refine ⟨r, hr, ?_⟩
  filter_upwards [hCG, hC, hF.isOpen_params.mem_nhds hF.base_mem]
    with t hG hg₂ ht D v hDo hv hO hv₀ hv₁ hgood z hz hzD s hs
  set dh : S → ℂ → ℂ := fun p v => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h t) p v with hdh
  set e' : SymmetricProductSpace (T t) d → X := e ∘ (Φ t).symm with he'
  -- the tuples of `T t`
  have htuple : ∀ q : Fin d → T t, ∃ p : Fin d → S, (fun k => h t (p k)) = q := fun q =>
    ⟨fun k => (h t).symm (q k), funext fun k => (h t).apply_symm_apply (q k)⟩
  have hvec : ∀ (p : Fin d → S) (ξ : Fin d → ℂ), ∃ χ : Fin d → ℂ,
      (fun k => dh (p k) (χ k)) = ξ := fun p ξ => by
    choose χ hχ using fun k => ModuliTransport.mfderiv_surjective (h t) (p k) (ξ k)
    exact ⟨χ, funext hχ⟩
  have hσ : ∀ (p : S) (χ : ℂ), (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h t).symm (h t p)
      (dh p χ)) = χ := fun p χ => by
    have h1 := ContinuousLinearMap.ext_iff.1 (mfderiv_comp p
      ((h t).symm.mdifferentiable (by simp) (h t p)) ((h t).mdifferentiable (by simp) p)) χ
    rw [show ((h t).symm ∘ h t) = id from funext (h t).symm_apply_apply, mfderiv_id] at h1
    exact h1.symm
  have hin : ∀ (q : T t) (ζ : ℂ), ∃ (p : S) (χ : ℂ), h t p = q ∧ dh p χ = ζ := fun q ζ =>
    ⟨(h t).symm q, by
      obtain ⟨χ, hχ⟩ := ModuliTransport.mfderiv_surjective (h t) ((h t).symm q) ζ
      exact ⟨χ, (h t).apply_symm_apply q, hχ⟩⟩
  have hbound : ∀ {lam : S → ℂ →L[ℝ] ℝ}, (∀ p ∈ O, ∀ ζ, lam p ζ ^ 2 ≤ C₀ * metricAt g p ζ ζ) →
      ∀ q ∈ (h t).symm ⁻¹' O, ∀ ζ,
        CPT.formComap (h t).symm lam q ζ ^ 2 ≤ C₀ * C * metricAt (g' t) q ζ ζ := by
    intro lam hb q hq ζ
    obtain ⟨p, χ, rfl, rfl⟩ := hin q ζ
    rw [CPT.formComap_apply, mul_assoc]
    erw [(h t).symm_apply_apply]
    erw [congrArg (lam p) (hσ p χ)]
    exact (hb p (by simpa using hq) χ).trans (mul_le_mul_of_nonneg_left (hg₂ p χ).1 hC₀.le)
  have hvanish : ∀ {c : Fin d → Set S} {lam : S → ℂ →L[ℝ] ℝ},
      (∀ i, ∀ (p : S) (ζ : ℂ), IsTangentVector (c i) p ζ → lam p ζ = 0) →
      ∀ k, ∀ (q : T t) (ζ : ℂ), IsTangentVector (h t '' c k) q ζ →
        CPT.formComap (h t).symm lam q ζ = 0 := by
    intro c lam htc k q ζ hζ
    refine htc k _ _ (CPT.isTangentVector_mfderiv (fun q' hq' => ?_)
      ((h t).symm.mdifferentiable (by simp) q) hζ)
    obtain ⟨p, hp, rfl⟩ := hq'
    rwa [(h t).symm_apply_apply]
  have hlam : ∀ {lam : S → ℂ →L[ℝ] ℝ}, IsAreaPrimitive g O lam →
      IsAreaPrimitive (g' t) ((h t).symm ⁻¹' O) (CPT.formComap (h t).symm lam) := fun hl => by
    refine hl.comap hg (hF.invariant t ht) fun q v w => ?_
    obtain ⟨p, χ, rfl, rfl⟩ := hin q v
    obtain ⟨χ', rfl⟩ := ModuliTransport.mfderiv_surjective (h t) p w
    erw [(h t).symm_apply_apply, hσ p χ, hσ p χ']
    exact (hF.area_eq t ht p χ χ').symm
  have hedge : ∀ {c : Fin d → Set S}, Disjoint (torus c) W → ∀ q ∈ torus c,
      Φ t q ∈ torus fun k => h t '' c k := by
    rintro c hc _ ⟨p, hp, rfl⟩
    rw [hF.apply_of_notMem t ht p (disjoint_left.1 hc ⟨p, hp, rfl⟩)]
    exact ⟨fun k => h t (p k), fun k => mem_image_of_mem _ (hp k), rfl⟩
  have hdisj : ∀ {c : Fin d → Set S}, (Pairwise fun i j => Disjoint (c i) (c j)) →
      Pairwise fun i j => Disjoint (h t '' c i) (h t '' c j) := fun hc i j hij =>
    (hc hij).image (h t).injective.injOn (subset_univ _) (subset_univ _)
  have hebd : ∀ (q : Fin d → T t) (ξ : Fin d → ℂ), Injective q →
      ‖embedDeriv e' (SymmetricProductSpace.mk q) (mkDeriv q ξ)‖ ^ 2 ≤
        (Ce * CG * C + 1) * ∑ k, metricAt (g' t) (q k) (ξ k) (ξ k) := by
    intro q ξ _
    obtain ⟨p, rfl⟩ := htuple q
    obtain ⟨χ, rfl⟩ := hvec p ξ
    set X₀ : Fin d → ℂ := mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) (tupleMap h Φ t) p χ with hX₀
    have hd' : embedDeriv e' (SymmetricProductSpace.mk fun k => h t (p k))
        (mkDeriv (fun k => h t (p k)) fun k => dh (p k) (χ k)) =
        embedDeriv e (tupleMap h Φ t p) X₀ := by
      have hback : (show Fin d → ℂ from mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Φ t).symm
          (SymmetricProductSpace.mk fun k => h t (p k))
          (mkDeriv (fun k => h t (p k)) fun k => dh (p k) (χ k))) = X₀ := by
        have hθ : Φ t (tupleMap h Φ t p) = SymmetricProductSpace.mk fun k => h t (p k) :=
          (Φ t).apply_symm_apply _
        erw [← mfderiv_apply_tupleMap (h := h) (Φ := Φ) t p χ, ← hθ]
        have h1 := ContinuousLinearMap.ext_iff.1 (mfderiv_comp (tupleMap h Φ t p)
          ((Φ t).symm.mdifferentiable (by simp) _)
          ((Φ t).mdifferentiable (by simp) (tupleMap h Φ t p))) X₀
        rw [show ((Φ t).symm ∘ Φ t) = id from funext (Φ t).symm_apply_apply, mfderiv_id] at h1
        exact h1.symm
      have h1 := ContinuousLinearMap.ext_iff.1 (mfderiv_comp
        (SymmetricProductSpace.mk fun k => h t (p k))
        ((he _).mdifferentiableAt (by simp))
        ((Φ t).symm.mdifferentiable (by simp) _))
        (mkDeriv (fun k => h t (p k)) fun k => dh (p k) (χ k))
      refine h1.trans ?_
      exact congrArg (embedDeriv e (tupleMap h Φ t p)) hback
    rw [hd']
    have hs : ∑ k, g.inner (p k) (χ k) (χ k) ≤
        C * ∑ k, metricAt (g' t) (h t (p k)) (dh (p k) (χ k)) (dh (p k) (χ k)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => (hg₂ (p k) (χ k)).1
    have hnn : 0 ≤ ∑ k, metricAt (g' t) (h t (p k)) (dh (p k) (χ k)) (dh (p k) (χ k)) :=
      Finset.sum_nonneg fun k _ => inner_surface_self_nonneg _ _ _
    refine (hCe _ (mem_univ _) X₀).trans ((mul_le_mul_of_nonneg_left ((hG p χ).trans
      (mul_le_mul_of_nonneg_left hs hCG0)) hCe0).trans ?_)
    linarith
  refine le_of_eq_of_le ?_ (hmain (S := T t) (O := (h t).symm ⁻¹' O)
    (lam₀ := CPT.formComap (h t).symm lamB) (lam₁ := CPT.formComap (h t).symm lamA)
    (A₀ := fun k => h t '' b k) (A₁ := fun k => h t '' a k) (D := D) (v := fun w => Φ t (v w))
    (e := e')
    (hF.invariant t ht) (hlam hlB) (hlam hlA) (hbound hbB) (hbound hbA)
    (fun k => ((h t).toHomeomorph.isClosedMap _ (hb k)))
    (fun k => ((h t).toHomeomorph.isClosedMap _ (ha k))) (hdisj hbd) (hdisj had)
    (hvanish htB) (hvanish htA)
    ((he.comp (Φ t).symm.contMDiff).mdifferentiable (by simp)) hebd hDo
    ((Φ t).contMDiff.comp_contMDiffOn hv) (fun w hw q hq => ?_)
    (fun c hc => hedge hbW _ (hv₀ c hc)) (fun c hc => hedge haW _ (hv₁ c hc))
    (fun w hw => (hgood w hw).2) (fun w hw => (hgood w hw).1) z hz hzD s hs)
  · simp only [e', comp_apply, (Φ t).symm_apply_apply]
  · rw [← map_comparisonMap (h := h) t (v w), points_map, Multiset.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    rw [mem_preimage, (h t).symm_apply_apply]
    exact hO w hw p hp

end FurtherTheory.FloerNaturality
