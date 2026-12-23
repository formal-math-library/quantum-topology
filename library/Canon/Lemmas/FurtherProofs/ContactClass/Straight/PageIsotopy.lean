/-
Isotopies of a closed manifold inside the pages of an open book.
-/
import Canon.Lemmas.Manifold.DerivativeAlongField
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.Manifold.SupportedExtension
import Canon.Lemmas.Manifold.VectorBundle.SmoothExtension
import Canon.Manifold.CompactIsotopy
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Isotopies inside the pages

Let the angle `π` of an open book be defined off the binding `B`.  An isotopy of a piece of the page
of angle `π` with compact support extends to an isotopy of the manifold that keeps all pages: a
field across the pages gives coordinates near the piece in which the pages are planes, and there
the planes move less and less with the distance from the page.

## Main results

* `FurtherProofs.ContactClass.exists_unitField`: a field along which a function grows at unit
  speed.
* `FurtherProofs.ContactClass.exists_slab`: coordinates near a compact piece of a level surface.
* `FurtherProofs.ContactClass.exists_isotopy_of_page`: isotopies of finitely many pieces of a page
  extend to an isotopy that keeps the pages.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

/-- A bijection that moves only points of a part of a set maps the set to itself. -/
private theorem apply_mem_of_eq_off {α : Type*} {g : α → α} (hg : Injective g) {K R : Set α}
    (hgK : ∀ p ∉ K, g p = p) (hKR : K ⊆ R) {p : α} (hp : p ∈ R) : g p ∈ R := by
  by_cases h : g p ∈ K
  · exact hKR h
  · rwa [hg (hgK _ h)]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A function whose derivative has no zeros on a compact set grows at unit speed along a smooth
field near it. -/
theorem exists_unitField {S C : Set M} (hS : IsOpen S) (hC : IsCompact C) (hCS : C ⊆ S)
    {s : M → ℝ} (hs : ∀ x ∈ S, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ s x)
    (hs' : ∀ x ∈ C, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s x ≠ 0) :
    ∃ (v : (x : M) → TangentSpace (𝓡 3) x) (O : Set M), IsOpen O ∧ C ⊆ O ∧ O ⊆ S ∧
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M)) ∧
      ∀ x ∈ O, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s x (v x)) = 1 := by
  let S' : Set M := {x | x ∈ S ∧ ∃ σ : (x : M) → TangentSpace (𝓡 3) x,
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, σ x⟩ : TangentBundle (𝓡 3) M)) ∧
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s x (σ x)) ≠ 0}
  have hS' : ∀ x ∈ S', ∃ (σ : (x : M) → TangentSpace (𝓡 3) x) (U : Set M), IsOpen U ∧ x ∈ U ∧
      U ⊆ S ∧ ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, σ x⟩ : TangentBundle (𝓡 3) M)) ∧
      ∀ y ∈ U, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s y (σ y)) ≠ 0 := by
    rintro x ⟨hx, σ, hσ, hσx⟩
    have hc : ContinuousOn (fun y => (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s y (σ y))) S :=
      fun y hy => (Manifold.contMDiffAt_mfderiv_apply (hs y hy)
        (hσ y)).continuousAt.continuousWithinAt
    exact ⟨σ, _, hc.isOpen_inter_preimage hS isOpen_compl_singleton, ⟨hx, hσx⟩, inter_subset_left,
      hσ, fun y hy => hy.2⟩
  have hS'o : IsOpen S' := isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨σ, U, hU, hxU, hUS, hσ, hσU⟩ := hS' x hx
    exact mem_of_superset (hU.mem_nhds hxU) fun y hy => ⟨hUS hy, σ, hσ, hσU y hy⟩
  have hCS' : C ⊆ S' := fun x hx => by
    obtain ⟨w, hw⟩ : ∃ w, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s x w ≠ 0 := by
      by_contra! h
      exact hs' x hx (ContinuousLinearMap.ext h)
    obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_vectorField_eq (𝓡 3) w
    exact ⟨hCS hx, σ, hσ, hw⟩
  obtain ⟨L, hL, hCL, hLS⟩ := exists_compact_between hC hS'o hCS'
  refine (exists_contMDiffSection_forall_mem_convex_of_local (n := ⊤) (𝓡 3)
    (F_fiber := EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3) : M → Type _)
    (fun x => {u | x ∈ L → (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s x u) = 1})
    (fun x u hu u' hu' a b _ _ hab hx => ?_) fun x₀ => ?_).elim fun v hv =>
      ⟨v, interior L, isOpen_interior, hCL, (interior_subset.trans hLS).trans fun x hx => hx.1,
        v.contMDiff, fun x hx => hv x (interior_subset hx)⟩
  · show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s x (a • u + b • u') = (1 : ℝ)
    rw [map_add, map_smul, map_smul]
    show a • (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s x u) +
      b • (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s x u') = _
    rw [hu hx, hu' hx, ← add_smul, hab, one_smul]
  · by_cases hx : x₀ ∈ L
    · obtain ⟨σ, U, hU, hxU, hUS, hσ, hσU⟩ := hS' x₀ (hLS hx)
      refine ⟨U, hU.mem_nhds hxU,
        fun y => (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s y (σ y))⁻¹ • σ y, fun y hy => ?_,
        fun y hy _ => ?_⟩
      · exact (ContMDiffAt.smul_section ((contDiffAt_inv ℝ (hσU y hy)).contMDiffAt.comp y
          (Manifold.contMDiffAt_mfderiv_apply (hs y (hUS hy)) (hσ y))) (hσ y)).contMDiffWithinAt
      · show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s y (_ • σ y) = (1 : ℝ)
        rw [map_smul]
        exact inv_mul_cancel₀ (hσU y hy)
    · exact ⟨Lᶜ, hL.isClosed.isOpen_compl.mem_nhds hx, fun _ => 0,
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) : M → Type _)).contMDiffOn,
        fun y hy hy' => absurd hy' hy⟩

/-- **Slabs.**  The flow of a field of unit speed gives coordinates near a compact piece of a
surface in the zero level of a function, in which the function is the first coordinate. -/
theorem exists_slab {O : Set M} (hO : IsOpen O) {s : M → ℝ}
    (hs : ∀ x ∈ O, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ s x) {v : (x : M) → TangentSpace (𝓡 3) x}
    (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M)))
    (hsv : ∀ x ∈ O, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s x (v x)) = 1) {f : ℝ × ℝ → M}
    {R : Set (ℝ × ℝ)} (hR : IsOpen R) (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ f R)
    (hf' : ∀ p ∈ R, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f p)) (hi : InjOn f R)
    (h0 : ∀ p ∈ R, s (f p) = 0) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKR : K ⊆ R)
    (hKO : f '' K ⊆ O) :
    ∃ (e : ℝ) (R' : Set (ℝ × ℝ)) (Ψ : ℝ × (ℝ × ℝ) → M), 0 < e ∧ IsOpen R' ∧ K ⊆ R' ∧ R' ⊆ R ∧
      (∀ p ∈ R', Ψ (0, p) = f p) ∧ InjOn Ψ (Ioo (-e) e ×ˢ R') ∧
      ∀ a ∈ Ioo (-e) e ×ˢ R', Ψ a ∈ O ∧ s (Ψ a) = a.1 ∧
        ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 3) ∞ Ψ a ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 3) Ψ a) := by
  obtain ⟨Θ, hΘ, hΘ0, hΘc, hΘadd, -, -, -⟩ := Manifold.exists_contMDiff_flow hv isCompact_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  have hΘt : ∀ t, ContMDiff (𝓡 3) (𝓡 3) ∞ (Θ t) := fun t =>
    hΘ.comp (contMDiff_const.prodMk contMDiff_id)
  let Ψ : ℝ × (ℝ × ℝ) → M := fun a => Θ a.1 (f a.2)
  have hΨ : ∀ a : ℝ × (ℝ × ℝ), a.2 ∈ R → ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 3) ∞ Ψ a :=
    fun a ha => (hΘ _).comp a ((contDiff_fst.contMDiff a).prodMk
      ((hf.contMDiffAt (hR.mem_nhds ha)).comp a (contDiff_snd.contMDiff a)))
  have hn : IsOpen ((univ ×ˢ R) ∩ Ψ ⁻¹' O) := ContinuousOn.isOpen_inter_preimage
    (fun a ha => (hΨ a ha.2).continuousAt.continuousWithinAt) (isOpen_univ.prod hR) hO
  obtain ⟨u, R', hu, hR', hu0, hKR', hn'⟩ := generalized_tube_lemma isCompact_singleton hK hn
    (show {(0 : ℝ)} ×ˢ K ⊆ _ by
      rintro ⟨t, p⟩ ⟨rfl : t = 0, hp⟩
      exact ⟨⟨trivial, hKR hp⟩, by simpa [Ψ, hΘ0] using hKO (mem_image_of_mem f hp)⟩)
  obtain ⟨e, he, heu⟩ := Metric.isOpen_iff.1 hu 0 (hu0 rfl)
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at heu
  have hW : ∀ a ∈ Ioo (-e) e ×ˢ R', a.2 ∈ R ∧ Ψ a ∈ O := fun a ha =>
    ⟨(hn' ⟨heu ha.1, ha.2⟩).1.2, (hn' ⟨heu ha.1, ha.2⟩).2⟩
  have h0e : (0 : ℝ) ∈ Ioo (-e) e := ⟨neg_lt_zero.2 he, he⟩
  have hRR : R' ⊆ R := fun p hp => (hW (0, p) ⟨h0e, hp⟩).1
  have hsΨ : ∀ a ∈ Ioo (-e) e ×ˢ R', s (Ψ a) = a.1 := by
    rintro ⟨t, p⟩ ⟨ht, hp⟩
    have hd : ∀ r ∈ Ioo (-e) e, HasDerivAt (fun r => s (Θ r (f p))) 1 r := fun r hr => by
      have hO' := (hW (r, p) ⟨hr, hp⟩).2
      have h1 := ((hs _ hO').mdifferentiableAt (by simp)).hasMFDerivAt.comp r (hΘc (f p) r)
      have h2 : HasFDerivAt (fun r => s (Θ r (f p)))
          ((show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s (Θ r (f p))).comp
            ((1 : ℝ →L[ℝ] ℝ).smulRight (show EuclideanSpace ℝ (Fin 3) from v (Θ r (f p))))) r :=
        hasMFDerivAt_iff_hasFDerivAt.1 h1
      refine h2.hasDerivAt.congr_deriv ?_
      show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s (Θ r (f p)) ((1 : ℝ) • v (Θ r (f p))) = (1 : ℝ)
      rw [one_smul]
      exact hsv _ hO'
    refine isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
      (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt) differentiableOn_id
      (fun r hr => ?_) h0e ?_ ht
    · rw [(hd r hr).deriv, deriv_id]
    · simp [hΘ0, h0 p (hRR hp)]
  have hinj : InjOn Ψ (Ioo (-e) e ×ˢ R') := fun a ha b hb hab => by
    have h1 : a.1 = b.1 := by rw [← hsΨ a ha, ← hsΨ b hb, hab]
    refine Prod.ext h1 (hi (hRR ha.2) (hRR hb.2) ?_)
    have h2 := congrArg (Θ (-a.1)) (show Θ a.1 (f a.2) = Θ b.1 (f b.2) from hab)
    rwa [← h1, ← hΘadd, ← hΘadd, neg_add_cancel, hΘ0, hΘ0] at h2
  refine ⟨e, R', Ψ, he, hR', hKR', hRR, fun p _ => hΘ0 _, hinj, fun a ha =>
    ⟨(hW a ha).2, hsΨ a ha, hΨ a (hW a ha).1, ?_⟩⟩
  have hfin : Module.finrank ℝ (ℝ × (ℝ × ℝ)) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp
  have hΨd := (hΨ a (hW a ha).1).mdifferentiableAt (by simp)
  suffices h : Injective (mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 3) Ψ a) from
    ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (show (ℝ × (ℝ × ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) from
        (mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 3) Ψ a).toLinearMap)) hfin).1 h⟩
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have hw1 : w.1 = 0 := by
    have h1 : s ∘ Ψ =ᶠ[𝓝 a] Prod.fst :=
      eventually_of_mem ((isOpen_Ioo.prod hR').mem_nhds ha) fun b hb => hsΨ b hb
    have h2 := mfderiv_comp_apply a ((hs _ (hW a ha).2).mdifferentiableAt (by simp)) hΨd w
    rw [h1.mfderiv_eq, hw, map_zero, mfderiv_eq_fderiv, fderiv_fst] at h2
    exact h2
  have hw2 : w.2 = 0 := by
    have hfa := (hf.contMDiffAt (hR.mem_nhds (hW a ha).1)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp_apply (f := fun p : ℝ × ℝ => (a.1, p)) a.2
      (show MDifferentiableAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 3) Ψ (a.1, a.2) from hΨd)
      (hasFDerivAt_prodMk_right a.1 a.2).differentiableAt.mdifferentiableAt w.2
    have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × (ℝ × ℝ)) (fun p : ℝ × ℝ => (a.1, p)) a.2 w.2 = w := by
      rw [mfderiv_eq_fderiv, (hasFDerivAt_prodMk_right a.1 a.2).fderiv]
      exact Prod.ext hw1.symm rfl
    rw [h2] at h1
    have h3 : Ψ ∘ (fun p : ℝ × ℝ => (a.1, p)) = Θ a.1 ∘ f := rfl
    rw [h3] at h1
    have h4 := mfderiv_comp_apply (f := Θ a.1 ∘ f) (g := Θ (-a.1)) a.2
      ((hΘt _).mdifferentiableAt (by simp))
      (((hΘt _).mdifferentiableAt (by simp)).comp a.2 hfa) w.2
    have h5 : Θ (-a.1) ∘ Θ a.1 ∘ f = f := funext fun p => by
      simp only [comp_apply]
      rw [← hΘadd, neg_add_cancel, hΘ0]
    rw [h5, h1] at h4
    refine (injective_iff_map_eq_zero _).1 (hf' a.2 (hW a ha).1) w.2 (h4.trans ?_)
    exact (congrArg _ hw).trans (map_zero _)
  exact Prod.ext hw1 hw2

/-- The isotopy in the coordinates of a slab: the plane at the height `τ` moves by `g (t * β τ)`
with a bump function `β`. -/
private theorem exists_isotopy_of_slab {g : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hg : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => g q.1 q.2) (hg0 : ∀ p, g 0 p = p)
    (hgb : ∀ t, Bijective (g t)) (hgd : ∀ t p, Bijective (fderiv ℝ (g t) p)) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hgK : ∀ t, ∀ p ∉ K, g t p = p) {e : ℝ} (he : 0 < e) {R : Set (ℝ × ℝ)}
    (hR : IsOpen R) (hKR : K ⊆ R) {Ψ : ℝ × (ℝ × ℝ) → M} (hi : InjOn Ψ (Ioo (-e) e ×ˢ R))
    (hΨ : ∀ a ∈ Ioo (-e) e ×ˢ R, ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 3) ∞ Ψ a ∧
      Bijective (mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 3) Ψ a)) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      (∀ t x, ψ t x = x ∨ ∃ τ ∈ Ioo (-e) e, ∃ p ∈ K, ∃ p' ∈ R, x = Ψ (τ, p) ∧ ψ t x = Ψ (τ, p')) ∧
      ∀ p ∈ R, ψ 1 (Ψ (0, p)) = Ψ (0, g 1 p) := by
  have hgR : ∀ t, ∀ p ∈ R, g t p ∈ R := fun t p hp =>
    apply_mem_of_eq_off (hgb t).1 (hgK t) hKR hp
  let β : ContDiffBump (0 : ℝ) := ⟨e / 4, e / 2, by positivity, by linarith⟩
  have hβ : ∀ τ, τ ∉ Icc (-(e / 2)) (e / 2) → β τ = 0 := fun τ hτ => β.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero]
    exact le_of_lt (not_le.1 fun h => hτ (abs_le.1 h)))
  -- the family on the whole space
  let Γ : ℝ → ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun t a => (a.1, g (t * β a.1) a.2)
  have hΓ : ContDiff ℝ ∞ fun q : ℝ × (ℝ × (ℝ × ℝ)) => Γ q.1 q.2 :=
    (contDiff_fst.comp contDiff_snd).prodMk (hg.comp ((contDiff_fst.mul
      (β.contDiff.comp (contDiff_fst.comp contDiff_snd))).prodMk
        (contDiff_snd.comp contDiff_snd)))
  have hΓt : ∀ t, ContDiff ℝ ∞ (Γ t) := fun t => hΓ.comp (contDiff_const.prodMk contDiff_id)
  have hΓd : ∀ t a, Bijective (fderiv ℝ (Γ t) a) := fun t a => by
    suffices h : Injective (fderiv ℝ (Γ t) a) from
      ⟨h, (LinearMap.injective_iff_surjective (f := (fderiv ℝ (Γ t) a).toLinearMap)).1 h⟩
    have hd := (hΓt t).differentiable (by simp) a
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have h1 : w.1 = 0 := by
      have h1 := congrArg Prod.fst hw
      have h2 : fderiv ℝ (fun b => (Γ t b).1) a w = (fderiv ℝ (Γ t) a w).1 := by
        rw [fderiv.fst hd]
        rfl
      rw [← h2, show (fun b => (Γ t b).1) = Prod.fst from rfl, fderiv_fst] at h1
      exact h1
    have h2 : w.2 = 0 := by
      refine (injective_iff_map_eq_zero _).1 (hgd (t * β a.1) a.2).1 w.2 ?_
      have h3 : HasFDerivAt (fun p : ℝ × ℝ => (Γ t (a.1, p)).2)
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp ((fderiv ℝ (Γ t) a).comp
            (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))) a.2 :=
        hasFDerivAt_snd.comp a.2 (HasFDerivAt.comp a.2
          (show HasFDerivAt (Γ t) (fderiv ℝ (Γ t) a) (a.1, a.2) from hd.hasFDerivAt)
          (hasFDerivAt_prodMk_right a.1 a.2))
      rw [show g (t * β a.1) = fun p : ℝ × ℝ => (Γ t (a.1, p)).2 from rfl, h3.fderiv]
      show (fderiv ℝ (Γ t) a ((0 : ℝ), w.2)).2 = 0
      rw [show ((0 : ℝ), w.2) = w from Prod.ext h1.symm rfl, hw]
      rfl
    exact Prod.ext h1 h2
  -- its restriction to the slab
  let W : TopologicalSpace.Opens (ℝ × (ℝ × ℝ)) := ⟨Ioo (-e) e ×ˢ R, isOpen_Ioo.prod hR⟩
  have h0e : (0 : ℝ) ∈ Ioo (-e) e := ⟨neg_lt_zero.2 he, he⟩
  rcases R.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨fun _ => Diffeomorph.refl _ M ∞, ⟨contMDiff_snd, rfl, ∅, isCompact_empty,
      fun _ _ _ => rfl⟩, fun _ _ => Or.inl rfl, fun p hp => absurd hp (notMem_empty p)⟩
  have : Nonempty W := ⟨⟨(0, p₀), h0e, hp₀⟩⟩
  let G : ℝ → W → W := fun t a => ⟨Γ t a, a.2.1, hgR _ _ a.2.2⟩
  have hval : ∀ a : W, MDifferentiableAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, ℝ × (ℝ × ℝ))
    (Subtype.val : W → ℝ × (ℝ × ℝ)) a := fun a =>
      (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × (ℝ × ℝ))) 𝓘(ℝ, ℝ × (ℝ × ℝ)) ∞
      fun q : ℝ × W => G q.1 q.2 :=
    (ContMDiff.subtypeVal_comp_iff W _).1 (hΓ.contMDiff.comp
      (contMDiff_fst.prodMk_space (contMDiff_subtype_val.comp contMDiff_snd)))
  have hGd : ∀ t a, Bijective (mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, ℝ × (ℝ × ℝ)) (G t) a) := fun t a => by
    have hGt : MDifferentiableAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, ℝ × (ℝ × ℝ)) (G t) a :=
      (hG.comp (contMDiff_const.prodMk contMDiff_id) :
        ContMDiff _ _ ∞ (G t)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp a (hval (G t a)) hGt
    have h2 := mfderiv_comp a
      ((hΓt t).contMDiff.mdifferentiableAt (by simp) : MDifferentiableAt _ _ (Γ t) a) (hval a)
    rw [show Subtype.val ∘ G t = Γ t ∘ Subtype.val from rfl, h2] at h1
    rw [Manifold.mfderiv_opens_subtype_val, Manifold.mfderiv_opens_subtype_val,
      mfderiv_eq_fderiv] at h1
    have h3 : mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, ℝ × (ℝ × ℝ)) (G t) a = fderiv ℝ (Γ t) a := h1.symm
    rw [h3]
    exact hΓd t a
  have hGb : ∀ t, Bijective (G t) := fun t => by
    refine ⟨fun a b hab => ?_, fun b => ?_⟩
    · have h1 : Γ t a = Γ t b := congrArg Subtype.val hab
      have h2 : a.1.1 = b.1.1 := (congrArg Prod.fst h1 :)
      refine Subtype.ext (Prod.ext h2 ((hgb (t * β a.1.1)).1 ?_))
      rw [show g (t * β a.1.1) a.1.2 = g (t * β b.1.1) b.1.2 from congrArg Prod.snd h1, h2]
    · obtain ⟨p, hp⟩ := (hgb (t * β b.1.1)).2 b.1.2
      have hpR : p ∈ R := by
        by_cases h : p ∈ K
        · exact hKR h
        · rw [← hgK _ p h, hp]
          exact b.2.2
      exact ⟨⟨(b.1.1, p), b.2.1, hpR⟩, Subtype.ext (Prod.ext rfl hp)⟩
  have hC : IsCompact (Subtype.val ⁻¹' (Icc (-(e / 2)) (e / 2) ×ˢ K) : Set W) := by
    refine Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_Icc.prod hK) ?_
    rw [Subtype.range_coe]
    exact prod_mono (Icc_subset_Ioo (by linarith) (by linarith)) hKR
  have hΨd : ∀ a : W, Bijective (mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 3) (Ψ ∘ Subtype.val) a) := fun a => by
    rw [mfderiv_comp a ((hΨ a a.2).1.mdifferentiableAt (by simp)) (hval a),
      Manifold.mfderiv_opens_subtype_val]
    exact (hΨ a a.2).2
  have hΨs : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 3) ∞ (Ψ ∘ Subtype.val : W → M) := fun a =>
    (hΨ a a.2).1.comp a (contMDiff_subtype_val a)
  have hGC : ∀ t (a : W), a ∉ (Subtype.val ⁻¹' (Icc (-(e / 2)) (e / 2) ×ˢ K) : Set W) →
      G t a = a := fun t a ha => by
    refine Subtype.ext (Prod.ext rfl ?_)
    show g (t * β a.1.1) a.1.2 = a.1.2
    by_cases hK' : a.1.2 ∈ K
    · rw [hβ a.1.1 fun h => ha ⟨h, hK'⟩, mul_zero, hg0]
    · exact hgK _ _ hK'
  obtain ⟨φ, hφ, hφΨ, hφ0, hφC⟩ := Manifold.exists_diffeomorph_family_extend (P := ℝ)
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hΨs.continuous
      (fun a b hab => Subtype.ext (hi a.2 b.2 hab))
      (Manifold.isOpenMap_of_bijective_mfderiv (hΨs.of_le (by simp)) hΨd)) hΨs hΨd hG hGb hGd hC
    hGC
  refine ⟨φ, ⟨hφ, Diffeomorph.ext (hφ0 0 (funext fun a => Subtype.ext (Prod.ext rfl ?_))), univ,
    isCompact_univ, fun t x hx => absurd trivial hx⟩, fun t x => ?_, fun p hp => ?_⟩
  · show g (0 * β a.1.1) a.1.2 = a.1.2
    rw [zero_mul, hg0]
  · by_cases hx : x ∈ (Ψ ∘ Subtype.val) '' (Subtype.val ⁻¹' (Icc (-(e / 2)) (e / 2) ×ˢ K) : Set W)
    · obtain ⟨a, ha, rfl⟩ := hx
      exact Or.inr ⟨a.1.1, a.2.1, a.1.2, ha.2, _, hgR _ _ a.2.2, rfl, hφΨ t a⟩
    · exact Or.inl (hφC t x hx)
  · refine (hφΨ 1 ⟨(0, p), h0e, hp⟩).trans (congrArg (fun r => Ψ (0, g r p)) ?_)
    rw [one_mul]
    exact β.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))

/-- One piece: besides, the isotopy rests on the rest of the page. -/
private theorem exists_isotopy_of_piece {B : Set M} (hB : IsClosed B) {π : M → ℂ}
    (hsm : ∀ x ∉ B, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0) {f : ℝ × ℝ → M} {R : Set (ℝ × ℝ)} (hR : IsOpen R)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ f R)
    (hf' : ∀ p ∈ R, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f p)) (hi : InjOn f R)
    (hpage : ∀ p ∈ R, π (f p) = -1 ∧ f p ∉ B) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKR : K ⊆ R)
    {g : ℝ → ℝ × ℝ → ℝ × ℝ} (hg : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => g q.1 q.2)
    (hg0 : ∀ p, g 0 p = p) (hgb : ∀ t, Bijective (g t)) (hgd : ∀ t p, Bijective (fderiv ℝ (g t) p))
    (hgK : ∀ t, ∀ p ∉ K, g t p = p) {N : Set M} (hN : IsOpen N) (hKN : f '' K ⊆ N) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      (∀ t, ∀ x ∉ N, ψ t x = x) ∧ (∀ t, ∀ x ∈ B, ψ t x = x) ∧
      (∀ t, ∀ x ∉ B, ψ t x ∉ B ∧ π (ψ t x) = π x) ∧
      (∀ t, ∀ x ∉ B, π x = -1 → x ∉ f '' K → ψ t x = x) ∧ ∀ p ∈ R, ψ 1 (f p) = f (g 1 p) := by
  let S : Set M := (Bᶜ ∩ {x | (π x).re < 0}) ∩ N
  have hS : IsOpen S := (ContinuousOn.isOpen_inter_preimage
    (fun x hx => (hsm x hx).1.continuousAt.continuousWithinAt) hB.isOpen_compl
      (isOpen_lt Complex.continuous_re continuous_const)).inter hN
  have hs : ∀ x ∈ S, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => (π x).im) x := fun x hx =>
    Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp x (hsm x hx.1.1).1
  have hCS : f '' K ⊆ S := by
    rintro _ ⟨p, hp, rfl⟩
    have h := hpage p (hKR hp)
    exact ⟨⟨h.2, by simp [h.1]⟩, hKN (mem_image_of_mem f hp)⟩
  -- the height above the page has no critical points on the page
  have hs' : ∀ x ∈ f '' K, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => (π x).im) x ≠ 0 := by
    rintro _ ⟨p, hp, rfl⟩ h
    obtain ⟨hπ, hpB⟩ := hpage p (hKR hp)
    obtain ⟨h1, -, h2⟩ := hsm _ hpB
    have hd := h1.mdifferentiableAt (by simp)
    refine h2 (ContinuousLinearMap.ext fun u => ?_)
    obtain ⟨d, hdu⟩ : ∃ d : ℂ, d = mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (f p) u := ⟨_, rfl⟩
    suffices d = 0 from hdu.symm.trans this
    refine Complex.ext ?_ ?_
    · have h3 := mfderiv_comp_apply (g := fun z : ℂ => ‖z‖ ^ 2) (f := π) (f p)
        (differentiableAt_id.norm_sq ℝ).mdifferentiableAt hd u
      have h4 : (fun z : ℂ => ‖z‖ ^ 2) ∘ π =ᶠ[𝓝 (f p)] fun _ => (1 : ℝ) := by
        filter_upwards [hB.isOpen_compl.mem_nhds hpB] with z hz
        rw [comp_apply, (hsm z hz).2.1, one_pow]
      rw [h4.mfderiv_eq, mfderiv_const, mfderiv_eq_fderiv, fderiv_norm_sq_apply, hπ] at h3
      have h5 : (0 : ℝ) = (2 • innerSL ℝ (-1 : ℂ)) d := by
        rw [hdu]
        exact h3
      simpa [Complex.inner] using h5
    · have h3 := mfderiv_comp_apply (g := Complex.imCLM) (f := π) (f p)
        Complex.imCLM.mdifferentiableAt hd u
      rw [Complex.imCLM.mfderiv_eq] at h3
      rw [hdu]
      exact h3.symm.trans (DFunLike.congr_fun h u)
  obtain ⟨v, O, hO, hCO, hOS, hv, hvO⟩ := exists_unitField hS
    (hK.image_of_continuousOn (hf.continuousOn.mono hKR)) hCS hs hs'
  obtain ⟨e, R', Ψ, he, hR', hKR', hRR, hΨ0, hΨi, hΨ⟩ := exists_slab hO
    (fun x hx => hs x (hOS hx)) hv hvO hR hf hf' hi (fun p hp => by simp [(hpage p hp).1]) hK
    hKR hCO
  obtain ⟨ψ, hψ, hψx, hψ1⟩ := exists_isotopy_of_slab hg hg0 hgb hgd hK hgK he hR' hKR' hΨi
    fun a ha => (hΨ a ha).2.2
  have hfix : ∀ t, ∀ x ∉ S, ψ t x = x := fun t x hx => (hψx t x).resolve_right (by
    rintro ⟨τ, hτ, p, hp, p', hp', rfl, -⟩
    exact hx (hOS (hΨ (τ, p) ⟨hτ, hKR' hp⟩).1))
  have hpg : ∀ t, ∀ x ∉ B, π x = -1 → x ∉ f '' K → ψ t x = x := fun t x _ hx hxK =>
    (hψx t x).resolve_right (by
      rintro ⟨τ, hτ, p, hp, p', hp', rfl, -⟩
      have h := (hΨ (τ, p) ⟨hτ, hKR' hp⟩).2.1
      rw [hx] at h
      obtain rfl : 0 = τ := by simpa using h
      exact hxK ⟨p, hp, (hΨ0 p (hKR' hp)).symm⟩)
  refine ⟨ψ, hψ, fun t x hx => hfix t x fun h => hx h.2, fun t x hx => hfix t x fun h => h.1.1 hx,
    fun t x hx => ?_, hpg, fun p hp => ?_⟩
  · rcases hψx t x with h | ⟨τ, hτ, p, hp, p', hp', rfl, h⟩
    · rw [h]
      exact ⟨hx, rfl⟩
    · obtain ⟨h1, h2, -⟩ := hΨ (τ, p) ⟨hτ, hKR' hp⟩
      obtain ⟨h3, h4, -⟩ := hΨ (τ, p') ⟨hτ, hp'⟩
      rw [h]
      refine ⟨(hOS h3).1.1, ?_⟩
      have hre : ∀ y ∈ S, (π y).re = -√(1 - (π y).im ^ 2) := fun y hy => by
        have h5 := (hsm y hy.1.1).2.1
        rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply] at h5
        rw [show 1 - (π y).im ^ 2 = (π y).re ^ 2 by linarith, Real.sqrt_sq_eq_abs,
          abs_of_neg hy.1.2, neg_neg]
      have him : (π (Ψ (τ, p'))).im = (π (Ψ (τ, p))).im := h4.trans h2.symm
      exact Complex.ext (by rw [hre _ (hOS h3), hre _ (hOS h1), him]) him
  · by_cases h : p ∈ R'
    · rw [← hΨ0 p h, hψ1 p h, hΨ0 _ (apply_mem_of_eq_off (hgb 1).1 (hgK 1) hKR' h)]
    · have hpK : p ∉ K := fun hp' => h (hKR' hp')
      rw [hgK 1 p hpK]
      refine hpg 1 _ (hpage p hp).2 (hpage p hp).1 ?_
      rintro ⟨q, hq, hqp⟩
      exact hpK (hi (hKR hq) hp hqp ▸ hq)

/-- **Isotopies inside the pages.**  Compactly supported isotopies of disjoint pieces of the page
of angle `π` extend to an isotopy of the manifold that keeps every page and moves no point far from
the pieces. -/
theorem exists_isotopy_of_page {B : Set M} (hB : IsClosed B) {π : M → ℂ}
    (hsm : ∀ x ∉ B, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0) {ι : Type*} [Finite ι] {f : ι → ℝ × ℝ → M}
    {R : Set (ℝ × ℝ)} (hR : IsOpen R) (hf : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (f i) R)
    (hf' : ∀ i, ∀ p ∈ R, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (f i) p))
    (hi : ∀ i, InjOn (f i) R) (hpage : ∀ i, ∀ p ∈ R, π (f i p) = -1 ∧ f i p ∉ B)
    (hdisj : Pairwise fun i j => Disjoint (f i '' R) (f j '' R)) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKR : K ⊆ R) {g : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hg : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => g q.1 q.2) (hg0 : ∀ p, g 0 p = p)
    (hgb : ∀ t, Bijective (g t)) (hgd : ∀ t p, Bijective (fderiv ℝ (g t) p))
    (hgK : ∀ t, ∀ p ∉ K, g t p = p) {N : Set M} (hN : IsOpen N) (hKN : ∀ i, f i '' K ⊆ N) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      (∀ t, ∀ x ∉ N, ψ t x = x) ∧ (∀ t, ∀ x ∈ B, ψ t x = x) ∧
      (∀ t, ∀ x ∉ B, ψ t x ∉ B ∧ π (ψ t x) = π x) ∧ ∀ i, ∀ p ∈ R, ψ 1 (f i p) = f i (g 1 p) := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧ (∀ t, ∀ x ∉ N, ψ t x = x) ∧
      (∀ t, ∀ x ∈ B, ψ t x = x) ∧ (∀ t, ∀ x ∉ B, ψ t x ∉ B ∧ π (ψ t x) = π x) ∧
      ∀ i, ∀ p ∈ R, ψ 1 (f i p) = f i (if i ∈ s then g 1 p else p) by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => Diffeomorph.refl _ M ∞, ⟨contMDiff_snd, rfl, ∅, isCompact_empty,
      fun _ _ _ => rfl⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ hx => ⟨hx, rfl⟩,
      fun _ _ _ => by simp⟩
  | insert i s his ih =>
    obtain ⟨ψ, ⟨hψ, hψ0, -⟩, hψN, hψB, hψπ, hψf⟩ := ih
    obtain ⟨φ, ⟨hφ, hφ0, -⟩, hφN, hφB, hφπ, hφK, hφf⟩ := exists_isotopy_of_piece hB hsm hR (hf i)
      (hf' i) (hi i) (hpage i) hK hKR hg hg0 hgb hgd hgK hN (hKN i)
    refine ⟨fun t => (ψ t).trans (φ t), ⟨hφ.comp (contMDiff_fst.prodMk hψ), ?_, univ,
      isCompact_univ, fun t x hx => absurd trivial hx⟩, fun t x hx => ?_, fun t x hx => ?_,
      fun t x hx => ?_, fun j p hp => ?_⟩
    · show (ψ 0).trans (φ 0) = _
      rw [hψ0, hφ0]
      rfl
    · simp [hψN t x hx, hφN t x hx]
    · simp [hψB t x hx, hφB t x hx]
    · obtain ⟨h1, h2⟩ := hψπ t x hx
      obtain ⟨h3, h4⟩ := hφπ t _ h1
      exact ⟨h3, h4.trans h2⟩
    · show φ 1 (ψ 1 (f j p)) = _
      rw [hψf j p hp]
      rcases eq_or_ne j i with rfl | hji
      · simp [his, hφf p hp]
      · have hq : (if j ∈ s then g 1 p else p) ∈ R := by
          split_ifs
          · exact apply_mem_of_eq_off (hgb 1).1 (hgK 1) hKR hp
          · exact hp
        rw [hφK 1 _ (hpage j _ hq).2 (hpage j _ hq).1 fun h => disjoint_left.1 (hdisj hji)
          (mem_image_of_mem _ hq) (image_mono hKR h)]
        simp [hji]

end FurtherProofs.ContactClass
