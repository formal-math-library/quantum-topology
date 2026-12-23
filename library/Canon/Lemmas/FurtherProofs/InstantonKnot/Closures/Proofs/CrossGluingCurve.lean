/-
Maps to the circle and closed curves on crosswise gluings.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.BundleSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.Arcs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.Surgered

/-!
# Maps and curves on crosswise gluings

Two 3-manifolds are cut along a surface each and glued crosswise.  Next to each of its points the
new manifold looks like one of the two, also in view of functions and of sets that agree next to the
cuts.  So two such maps to the circle make up one, and so do two closed curves.

## Main results

* `InstantonKnot.IsCrossGluing.stretch`: the collars may be made shorter.
* `InstantonKnot.IsCrossGluing.exists_isLocalDiffeomorphAt`: the gluing next to a point.
* `InstantonKnot.IsCrossGluing.isCircleMap`: maps to the circle.
* `InstantonKnot.IsCrossGluing.isTransverseCurve`: closed curves.
-/

open scoped Manifold ContDiff
open Set Topology Function
open InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S Y₁ Y₂ Z : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₁] [IsManifold (𝓡 3) ∞ Y₁]
  [TopologicalSpace Y₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₂] [IsManifold (𝓡 3) ∞ Y₂]
  [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
  {o₁ : Manifold.Orientation (𝓡 3) Y₁} {o₂ : Manifold.Orientation (𝓡 3) Y₂}
  {o : Manifold.Orientation (𝓡 3) Z} {u₁ : S × ℝ → Y₁} {u₂ : S × ℝ → Y₂} {v₁ v₂ : S × ℝ → Z}
  {Ψ : Y₁ ⊕ Y₂ ≃ Z}

/-- Two local diffeomorphisms from one manifold compare the functions on their targets. -/
private theorem exists_isLocalDiffeomorphAt_of_comp {E H M Y Z α : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] {u : M → Y} {v : M → Z} {q : M}
    {f : Y → α} {F : Z → α} (hu : IsLocalDiffeomorphAt I (𝓡 3) ∞ u q)
    (hv : IsLocalDiffeomorphAt I (𝓡 3) ∞ v q) (h : ∀ᶠ x in 𝓝 q, F (v x) = f (u x)) :
    ∃ g : Z → Y, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g (v q) ∧ F =ᶠ[𝓝 (v q)] f ∘ g := by
  have hq : hv.localInverse (v q) = q := hv.localInverse_left_inv hv.localInverse_mem_target
  refine ⟨u ∘ hv.localInverse,
    hv.localInverse_isLocalDiffeomorphAt.comp _ _ (hq.symm ▸ hu), ?_⟩
  have h1 := hv.localInverse_contMDiffAt.continuousAt.tendsto
  rw [hq] at h1
  filter_upwards [hv.localInverse_eventuallyEq_right, h1.eventually h] with z h2 h3
  exact (congrArg F h2).symm.trans h3

/-- A map to the circle is regular if it is so in coordinates. -/
private theorem angularForm_eq_zero {Y Z : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] {g : Z → Y} {z : Z} {θ : Y → ℂ} {η : Z → ℂ}
    (hg : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g z)
    (hθ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) θ (g z)) (h : η =ᶠ[𝓝 z] θ ∘ g)
    (h0 : Manifold.angularForm (𝓡 3) η z = 0) : Manifold.angularForm (𝓡 3) θ (g z) = 0 := by
  refine ContinuousAlternatingMap.ext fun V => ?_
  obtain ⟨v, hv⟩ := (hg.mfderivToContinuousLinearEquiv (by simp)).surjective (V 0)
  have h1 := angularForm_apply_mfderiv (hg.mdifferentiableAt (by simp)) hθ h.symm v
  rw [h0] at h1
  exact (congrArg _ (funext fun i => by rw [Subsingleton.elim i 0]; exact hv.symm)).trans h1

/-- A closed curve is a closed set and a smooth curve. -/
private theorem isClosed_and_isLocalCurve {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {θ : Y → ℂ} {w : Set Y}
    (hw : IsTransverseCurve (𝓡 3) θ w) : IsClosed w ∧ IsLocalCurve w := by
  obtain ⟨n, c, hc, hd, hcw, h⟩ := hw
  have h : IsCircles w c := ⟨hc, hd, hcw, fun k t => (h k t).1⟩
  exact ⟨h.isCompact.isClosed, h.isLocalCurve⟩

/-- Whether a smooth curve is transverse to a surface is seen on any arc of it. -/
theorem IsLocalCurve.angularForm_ne_zero {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {θ : Y → ℂ} {w : Set Y} {γ γ' : ℝ → Y} {t t' : ℝ}
    (hw : IsLocalCurve w) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ t)
    (hγ' : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ' t') (hγw : ∀ᶠ r in 𝓝 t, γ r ∈ w)
    (hγw' : ∀ᶠ r in 𝓝 t', γ' r ∈ w) (ht : γ' t' = γ t)
    (h0 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ) ≠ 0)
    (h1 : Manifold.angularForm (𝓡 3) θ (γ' t')
      (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ' t' (1 : ℝ)) ≠ 0) :
    Manifold.angularForm (𝓡 3) θ (γ t) (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)) ≠ 0 := by
  obtain ⟨a, ha⟩ := hw.exists_smul_eq hγ hγ' hγw hγw' ht h0
  intro h2
  rw [ht] at h1
  refine h1 ((congrArg (fun v => Manifold.angularForm (𝓡 3) θ (γ t) fun _ => v) ha.symm).trans
    (((Manifold.angularForm (𝓡 3) θ (γ t)).map_smul_univ (fun _ => a) _).trans ?_))
  exact (congrArg _ h2).trans (smul_zero _)

/-- A set that looks like a closed curve in coordinates is a smooth curve, transverse to the fibre
over `1` if the closed curve is so. -/
private theorem exists_submersion {Y Z : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] {g : Z → Y} {z : Z} {θ : Y → ℂ} {η : Z → ℂ}
    {w : Set Y} {κ : Set Z} (hg : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g z)
    (hw : IsTransverseCurve (𝓡 3) θ w) (h : η =ᶠ[𝓝 z] θ ∘ g) (hκ : ∀ᶠ x in 𝓝 z, x ∈ κ ↔ g x ∈ w)
    (hz : z ∈ κ) :
    (∃ f : Z → ℝ × ℝ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ f z ∧
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) f z) ∧ ∀ᶠ x in 𝓝 z, x ∈ κ ↔ f x = 0) ∧
    ∀ (γ : ℝ → Z) (t : ℝ), γ t = z → MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ t → (∀ r, γ r ∈ κ) →
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ) ≠ 0 → η (γ t) = 1 → Manifold.angularForm (𝓡 3) η (γ t)
        (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)) ≠ 0 := by
  have hgd := hg.mdifferentiableAt (by simp)
  have hgz : g z ∈ w := hκ.self_of_nhds.1 hz
  obtain ⟨c, hc, -, hc0, hcw, -, h0⟩ := exists_arc_of_isTransverseCurve hw hgz
  have hl := (isClosed_and_isLocalCurve hw).2
  refine ⟨?_, ?_⟩
  · obtain ⟨f, hf, hs, hfw⟩ := hl _ hgz
    refine ⟨f ∘ g, hf.comp z hg.contMDiffAt, ?_, ?_⟩
    · rw [mfderiv_comp z (hf.mdifferentiableAt (by simp)) hgd]
      exact hs.comp (hg.mfderivToContinuousLinearEquiv (by simp)).surjective
    · exact (hκ.and (hg.contMDiffAt.continuousAt.eventually hfw)).mono fun x hx => hx.1.trans hx.2
  · rintro γ t rfl hγ hγκ hγ0 h1
    have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g ∘ γ) t (1 : ℝ) =
        mfderiv (𝓡 3) (𝓡 3) g (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)) :=
      congrArg (fun A => A (1 : ℝ)) (mfderiv_comp t hgd hγ)
    have h3 := (h0 0).2 (by rw [hc0]; exact h.self_of_nhds.symm.trans h1)
    have hθ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) θ (g (γ t)) := by_contra fun hn => h3 <| by
      rw [← hc0] at hn
      have h4 : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ (c 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c 0 (1 : ℝ)) = (0 : ℂ) :=
        DFunLike.congr_fun (mfderiv_zero_of_not_mdifferentiableAt hn) _
      exact (congrArg (fun b : ℂ => (2 * Real.pi)⁻¹ * (starRingEnd ℂ (θ (c 0)) * b).im)
        h4).trans (by simp)
    have h4 := hl.angularForm_ne_zero (γ := g ∘ γ) (hgd.comp t hγ)
      ((hc 0).mdifferentiableAt (by simp))
      ((hγ.continuousAt.eventually hκ).mono fun r hr => hr.1 (hγκ r))
      (.of_forall fun r => hcw ⟨r, rfl⟩) hc0 (by
        rw [h2]
        exact fun h5 => hγ0 ((hg.mfderivToContinuousLinearEquiv (by simp)).injective
          (h5.trans (map_zero _).symm))) h3
    rw [h2] at h4
    exact (angularForm_apply_mfderiv hgd hθ h.symm _).symm.trans_ne h4

namespace IsCrossGluing

/-- The collars are embedded, those of the new manifold disjointly. -/
theorem injective (X : IsCrossGluing o₁ o₂ o u₁ u₂ v₁ v₂ Ψ) :
    Injective u₁ ∧ Injective u₂ ∧ Injective (Sum.elim v₁ v₂) := by
  have h₁ := X.isReglued.isOpenEmbedding_source.injective
  have h₂ := X.isReglued.isOpenEmbedding_target.injective
  refine ⟨fun x y h => ?_, fun x y h => ?_, fun x y h => ?_⟩
  · have := h₁ (a₁ := (.inl x.1, x.2)) (a₂ := (.inl y.1, y.2)) (congrArg Sum.inl h)
    simpa [Prod.ext_iff] using this
  · have := h₁ (a₁ := (.inr x.1, x.2)) (a₂ := (.inr y.1, y.2)) (congrArg Sum.inr h)
    simpa [Prod.ext_iff] using this
  · refine Homeomorph.sumProdDistrib.symm.injective (h₂ ?_)
    rcases x with x | x <;> rcases y with y | y <;> exact h

/-- The collars may be made shorter. -/
theorem stretch (X : IsCrossGluing o₁ o₂ o u₁ u₂ v₁ v₂ Ψ) {a : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hd : ∀ t, 0 < deriv a t) (h0 : a 0 = 0) :
    IsCrossGluing o₁ o₂ o (fun p => u₁ (p.1, a p.2)) (fun p => u₂ (p.1, a p.2))
      (fun p => v₁ (p.1, a p.2)) (fun p => v₂ (p.1, a p.2)) Ψ := by
  have hm := strictMono_of_deriv_pos hd
  have hi : Injective fun p : S × ℝ => (p.1, a p.2) := injective_id.prodMap hm.injective
  have hn : ∀ t ≤ 0, a t ≤ 0 := fun t ht => h0 ▸ hm.monotone ht
  have hp : ∀ t > 0, a t > 0 := fun t ht => h0 ▸ hm ht
  obtain ⟨i₁, i₂, i₃⟩ := X.injective
  refine isCrossGluing_of_isLocalDiffeomorphAt
    (isLocalDiffeomorph_comp_stretch X.isLocalDiffeomorph_left (.refl _ _ _) ha hd) (i₁.comp hi)
    (isLocalDiffeomorph_comp_stretch X.isLocalDiffeomorph_right (.refl _ _ _) ha hd) (i₂.comp hi)
    (isLocalDiffeomorph_comp_stretch X.isLocalDiffeomorph_fst (.refl _ _ _) ha hd)
    (isLocalDiffeomorph_comp_stretch X.isLocalDiffeomorph_snd (.refl _ _ _) ha hd) ?_
    (fun p t ht => X.isReglued.apply_of_nonpos (.inl p) _ (hn t ht))
    (fun p t ht => X.isReglued.apply_of_pos (.inl p) _ (hp t ht))
    (fun p t ht => X.isReglued.apply_of_nonpos (.inr p) _ (hn t ht))
    (fun p t ht => X.isReglued.apply_of_pos (.inr p) _ (hp t ht)) ?_ ?_
  · convert i₃.comp (Sum.map_injective.2 ⟨hi, hi⟩) using 1
    ext (x | x) <;> rfl
  · simp only [h0]
    exact fun y hy => ⟨X.isLocalDiffeomorphAt_inl y hy, X.preservesAt_inl y hy⟩
  · simp only [h0]
    exact fun y hy => ⟨X.isLocalDiffeomorphAt_inr y hy, X.preservesAt_inr y hy⟩

/-- Next to each of its points the manifold looks like one of the two that it is made of, also in
view of functions that agree next to the cuts. -/
theorem exists_isLocalDiffeomorphAt {α : Type*} {f₁ : Y₁ → α} {f₂ : Y₂ → α}
    (X : IsCrossGluing o₁ o₂ o u₁ u₂ v₁ v₂ Ψ)
    (h : ∀ p, ∀ᶠ x in 𝓝 (p, (0 : ℝ)), f₁ (u₁ x) = f₂ (u₂ x)) (z : Z) :
    (∃ g : Z → Y₁, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g z ∧
        Sum.elim f₁ f₂ ∘ Ψ.symm =ᶠ[𝓝 z] f₁ ∘ g) ∨
      ∃ g : Z → Y₂, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g z ∧
        Sum.elim f₁ f₂ ∘ Ψ.symm =ᶠ[𝓝 z] f₂ ∘ g := by
  have h₁ : ∀ y, (Sum.elim f₁ f₂ ∘ Ψ.symm) (Ψ (.inl y)) = f₁ y := fun y => by simp
  have h₂ : ∀ y, (Sum.elim f₁ f₂ ∘ Ψ.symm) (Ψ (.inr y)) = f₂ y := fun y => by simp
  obtain ⟨y | y, rfl⟩ := Ψ.surjective z
  · left
    by_cases hy : y ∈ range fun p => u₁ (p, 0)
    · obtain ⟨p, rfl⟩ := hy
      rw [show Ψ (.inl (u₁ (p, 0))) = v₁ (p, 0) from X.isReglued.apply_of_nonpos (.inl p) 0 le_rfl]
      refine exists_isLocalDiffeomorphAt_of_comp (X.isLocalDiffeomorph_left _)
        (X.isLocalDiffeomorph_fst _) ((h p).mono fun x hx => ?_)
      rcases le_or_gt x.2 0 with ht | ht
      · exact (congrArg _ (X.isReglued.apply_of_nonpos (.inl x.1) _ ht)).symm.trans (h₁ _)
      · exact ((congrArg _ (X.isReglued.apply_of_pos (.inr x.1) _ ht)).symm.trans (h₂ _)).trans
          hx.symm
    · exact exists_isLocalDiffeomorphAt_of_comp (v := fun x => Ψ (.inl x))
        ((Diffeomorph.refl (𝓡 3) Y₁ ∞).isLocalDiffeomorph y) (X.isLocalDiffeomorphAt_inl y hy)
        (.of_forall h₁)
  · right
    by_cases hy : y ∈ range fun p => u₂ (p, 0)
    · obtain ⟨p, rfl⟩ := hy
      rw [show Ψ (.inr (u₂ (p, 0))) = v₂ (p, 0) from X.isReglued.apply_of_nonpos (.inr p) 0 le_rfl]
      refine exists_isLocalDiffeomorphAt_of_comp (X.isLocalDiffeomorph_right _)
        (X.isLocalDiffeomorph_snd _) ((h p).mono fun x hx => ?_)
      rcases le_or_gt x.2 0 with ht | ht
      · exact (congrArg _ (X.isReglued.apply_of_nonpos (.inr x.1) _ ht)).symm.trans (h₂ _)
      · exact ((congrArg _ (X.isReglued.apply_of_pos (.inl x.1) _ ht)).symm.trans (h₁ _)).trans hx
    · exact exists_isLocalDiffeomorphAt_of_comp (v := fun x => Ψ (.inr x))
        ((Diffeomorph.refl (𝓡 3) Y₂ ∞).isLocalDiffeomorph y) (X.isLocalDiffeomorphAt_inr y hy)
        (.of_forall h₂)

/-- **Two maps to the circle that agree next to the cuts make up one.**  It is regular if the two
are so. -/
theorem isCircleMap {θ₁ : Y₁ → ℂ} {θ₂ : Y₂ → ℂ} (X : IsCrossGluing o₁ o₂ o u₁ u₂ v₁ v₂ Ψ)
    (h₁ : IsCircleMap θ₁) (h₂ : IsCircleMap θ₂)
    (h : ∀ p, ∀ᶠ x in 𝓝 (p, (0 : ℝ)), θ₁ (u₁ x) = θ₂ (u₂ x)) :
    IsCircleMap (Sum.elim θ₁ θ₂ ∘ Ψ.symm) ∧
      ((∀ y, θ₁ y = 1 → Manifold.angularForm (𝓡 3) θ₁ y ≠ 0) →
        (∀ y, θ₂ y = 1 → Manifold.angularForm (𝓡 3) θ₂ y ≠ 0) →
          ∀ z, (Sum.elim θ₁ θ₂ ∘ Ψ.symm) z = 1 →
            Manifold.angularForm (𝓡 3) (Sum.elim θ₁ θ₂ ∘ Ψ.symm) z ≠ 0) := by
  have hz := X.exists_isLocalDiffeomorphAt h
  refine ⟨⟨fun z => ?_, fun z => ?_⟩, fun k₁ k₂ z hz1 h0 => ?_⟩
  · obtain ⟨g, hg, hgz⟩ | ⟨g, hg, hgz⟩ := hz z
    exacts [(h₁.contMDiff.contMDiffAt.comp z hg.contMDiffAt).congr_of_eventuallyEq hgz,
      (h₂.contMDiff.contMDiffAt.comp z hg.contMDiffAt).congr_of_eventuallyEq hgz]
  · rw [comp_apply]
    rcases Ψ.symm z with y | y
    exacts [h₁.norm_eq_one y, h₂.norm_eq_one y]
  · obtain ⟨g, hg, hgz⟩ | ⟨g, hg, hgz⟩ := hz z
    · exact k₁ (g z) (hgz.self_of_nhds.symm.trans hz1)
        (angularForm_eq_zero hg (h₁.contMDiff.mdifferentiable (by simp) _) hgz h0)
    · exact k₂ (g z) (hgz.self_of_nhds.symm.trans hz1)
        (angularForm_eq_zero hg (h₂.contMDiff.mdifferentiable (by simp) _) hgz h0)

/-- **Two closed curves that cross the cuts in the same straight lines make up one.** -/
theorem isTransverseCurve [T2Space Y₁] [T2Space Y₂] [T2Space Z] [CompactSpace Z] {θ₁ : Y₁ → ℂ}
    {θ₂ : Y₂ → ℂ} {w₁ : Set Y₁} {w₂ : Set Y₂} {P : Set S}
    (X : IsCrossGluing o₁ o₂ o u₁ u₂ v₁ v₂ Ψ)
    (h : ∀ p, ∀ᶠ x in 𝓝 (p, (0 : ℝ)), θ₁ (u₁ x) = θ₂ (u₂ x))
    (h₁ : IsTransverseCurve (𝓡 3) θ₁ w₁) (h₂ : IsTransverseCurve (𝓡 3) θ₂ w₂)
    (hw₁ : u₁ ⁻¹' w₁ = P ×ˢ univ) (hw₂ : u₂ ⁻¹' w₂ = P ×ˢ univ) :
    IsTransverseCurve (𝓡 3) (Sum.elim θ₁ θ₂ ∘ Ψ.symm) (Ψ '' (Sum.inl '' w₁ ∪ Sum.inr '' w₂)) := by
  have hw : ∀ z, Sum.elim (· ∈ w₁) (· ∈ w₂) (Ψ.symm z) ↔
      z ∈ Ψ '' (Sum.inl '' w₁ ∪ Sum.inr '' w₂) := fun z => by
    obtain ⟨y | y, rfl⟩ := Ψ.surjective z <;> simp
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = Ψ '' (Sum.inl '' w₁ ∪ Sum.inr '' w₂) := ⟨_, rfl⟩
  rw [← hκ] at hw ⊢
  have key := X.exists_isLocalDiffeomorphAt (f₁ := fun y => (θ₁ y, y ∈ w₁))
    (f₂ := fun y => (θ₂ y, y ∈ w₂)) fun p => (h p).mono fun x hx =>
      Prod.ext hx ((Set.ext_iff.1 hw₁ x).trans (Set.ext_iff.1 hw₂ x).symm).eq
  have hF : ∀ z, (Sum.elim (fun y => (θ₁ y, y ∈ w₁)) (fun y => (θ₂ y, y ∈ w₂)) ∘ Ψ.symm) z =
      ((Sum.elim θ₁ θ₂ ∘ Ψ.symm) z, z ∈ κ) := fun z => by
    rw [← hw, comp_apply, comp_apply]
    rcases Ψ.symm z <;> rfl
  have key : ∀ z, (∃ g : Z → Y₁, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g z ∧
      Sum.elim θ₁ θ₂ ∘ Ψ.symm =ᶠ[𝓝 z] θ₁ ∘ g ∧ ∀ᶠ x in 𝓝 z, x ∈ κ ↔ g x ∈ w₁) ∨
      ∃ g : Z → Y₂, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g z ∧
        Sum.elim θ₁ θ₂ ∘ Ψ.symm =ᶠ[𝓝 z] θ₂ ∘ g ∧ ∀ᶠ x in 𝓝 z, x ∈ κ ↔ g x ∈ w₂ := fun z => by
    refine (key z).imp (fun ⟨g, hg, h⟩ => ⟨g, hg, ?_, ?_⟩) fun ⟨g, hg, h⟩ => ⟨g, hg, ?_, ?_⟩
    exacts [h.mono fun x hx => congrArg Prod.fst ((hF x).symm.trans hx),
      h.mono fun x hx => (congrArg Prod.snd ((hF x).symm.trans hx)).to_iff,
      h.mono fun x hx => congrArg Prod.fst ((hF x).symm.trans hx),
      h.mono fun x hx => (congrArg Prod.snd ((hF x).symm.trans hx)).to_iff]
  have hclosed : IsClosed κ := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)
    obtain ⟨g, hg, -, h⟩ | ⟨g, hg, -, h⟩ := key z
    · filter_upwards [h, hg.contMDiffAt.continuousAt.eventually
        ((isClosed_and_isLocalCurve h₁).1.isOpen_compl.mem_nhds fun h' =>
          hz (h.self_of_nhds.2 h'))] with x h1 h2 h3 using h2 (h1.1 h3)
    · filter_upwards [h, hg.contMDiffAt.continuousAt.eventually
        ((isClosed_and_isLocalCurve h₂).1.isOpen_compl.mem_nhds fun h' =>
          hz (h.self_of_nhds.2 h'))] with x h1 h2 h3 using h2 (h1.1 h3)
  have hlocal := fun z hz => (key z).elim
    (fun ⟨g, hg, h, h'⟩ => exists_submersion hg h₁ h h' hz)
    fun ⟨g, hg, h, h'⟩ => exists_submersion hg h₂ h h' hz
  obtain ⟨n, c, hc⟩ := IsLocalCurve.exists_isCircles (fun z hz => (hlocal z hz).1) hclosed.isCompact
  have hcκ (k : Fin n) (r : ℝ) : c k (Circle.exp r) ∈ κ :=
    hc.eq_iUnion ▸ mem_iUnion.2 ⟨k, _, rfl⟩
  exact ⟨n, c, hc.isEmbedding, hc.pairwise_disjoint, hc.eq_iUnion, fun k t =>
    ⟨hc.mfderiv_ne_zero k t, (hlocal _ (hcκ k t)).2 _ t rfl
      (((c k).contMDiff.comp contMDiff_circleExp).mdifferentiable (by simp) t) (hcκ k)
      (hc.mfderiv_ne_zero k t)⟩⟩

end IsCrossGluing

end FurtherProofs.InstantonKnot
