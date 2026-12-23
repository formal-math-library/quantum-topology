/-
Closed surfaces dual to double covers of closed 3-manifolds.
-/
import Canon.InstantonFloer.Admissible.Sutured
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CrossesTransversely
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CurveSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.DualSurface.CircleParity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.DualSurface.LevelSurface

/-!
# Dual surfaces modulo two

A double cover of a closed 3-manifold is given by the crossings with a closed surface, the zeros of
a twisted function.  The surface avoids closed sets near which the cover is trivial.

## Main results

* `InstantonKnot.exists_dualSurface`: the surface.
-/

open scoped Manifold ContDiff
open Set Topology Function
open InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A line is transverse to a plane if and only if a functional that vanishes on the plane does not
vanish on the line. -/
theorem surjective_coprod_iff {A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hA : Injective A) {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} (hℓ : ℓ ≠ 0) (hAℓ : ∀ u, ℓ (A u) = 0)
    (B : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) : Surjective (A.coprod B) ↔ ℓ (B 1) ≠ 0 := by
  have hB : ∀ r, B r = r • B 1 := fun r => by rw [← map_smul, smul_eq_mul, mul_one]
  refine ⟨fun h h0 => hℓ (LinearMap.ext fun w => ?_), fun h => ?_⟩
  · obtain ⟨p, rfl⟩ := h w
    simp [hAℓ, hB p.2, h0]
  · refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 ?_
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    have h1 := congrArg ℓ hp
    simp only [LinearMap.coprod_apply, map_add, hAℓ, hB p.2, map_smul, zero_add, map_zero,
      smul_eq_mul] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_right h
    refine Prod.ext (hA ?_) h2
    simpa [h2] using hp

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

/-- **Dual surfaces modulo two.**  A double cover of a closed 3-manifold, trivial near a closed set,
is given by the crossings with a closed surface off this set.  The surface is transverse to given
arcs. -/
theorem exists_dualSurface (ρ : PathTransport Y ℤˣ) {K : Set Y} (hK : IsClosed K) {s : Y → ℤˣ}
    (hs : ∀ z ∈ K, ∃ N ∈ 𝓝 z, ∀ (x y : Y) (p : Path x y), (∀ t, p t ∈ N) →
      ρ.toFun p = s x * s y) {ι : Type*} [Countable ι] {c : ι → ℝ → Y} {W : ι → Set ℝ}
    (hW : ∀ j, IsOpen (W j)) (hc : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c j) (W j)) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F)
      (_ : IsManifold (𝓡 2) ∞ F) (g : C^∞⟮𝓡 2, F; 𝓡 3, Y⟯), CompactSpace F ∧ T2Space F ∧
        IsEmbedding g ∧ Disjoint (range g) K ∧
        (∀ j, ∀ t ∈ W j, ∀ a, g a = c j t →
          Surjective (Manifold.sumDeriv (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) g (c j) a t)) ∧
        ∀ θ w, IsTransverseCurve (𝓡 3) θ w → CrossesTransversely (𝓡 3) g w →
          HasSign ρ w ((-1) ^ (g ⁻¹' w).ncard) := by
  choose! N hN hNs using hs
  have hpot : ρ.IsPotentialOn (⋃ z : K, interior (N z)) s :=
    PathTransport.IsPotentialOn.iUnion (fun z => isOpen_interior) fun z x y p hp => by
      rw [hNs z z.2 x y p fun t => interior_subset (hp t), Int.units_inv_eq_self]
  obtain ⟨f, hf, hfK, hreg, hfc⟩ := exists_isTwisted ρ hK (isOpen_iUnion fun z => isOpen_interior)
    (fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, mem_interior_iff_mem_nhds.2 (hN z hz)⟩) hpot hW hc
  -- the zeros are a closed surface
  have hu0 : ∀ ε : ℤˣ, ((ε : ℤ) : ℝ) ≠ 0 := fun ε => by simp
  set S : Set Y := {y | f y = 0}
  have habs : Continuous fun y => |f y| := continuous_iff_continuousAt.2 fun y => by
    obtain ⟨P, u, hP, hyP, hu⟩ := exists_isPotentialOn_nhds ρ y
    refine ((hf hP hu).contMDiffAt (hP.mem_nhds hyP)).continuousAt.abs.congr
      (Filter.Eventually.of_forall fun z => ?_)
    rcases Int.units_eq_one_or (u z) with h | h <;> simp [h]
  have hS : IsClosed S := by
    convert! isClosed_singleton (x := (0 : ℝ)).preimage habs
    ext y
    simp [S]
  obtain ⟨cs, hm, hval, hinj⟩ := exists_surface_of_slice (S := S) fun x hx => by
    obtain ⟨P, u, hP, hxP, hu⟩ := exists_isPotentialOn_nhds ρ x
    obtain ⟨e, he, hxe, heP, hef⟩ := Manifold.exists_mem_maximalAtlas_of_mfderiv_ne_zero hP hxP
      (hf hP hu) (hreg x hx hP hu hxP)
    refine ⟨e, he, hxe, fun y hy => ?_⟩
    rw [hef y hy, mul_eq_zero, or_iff_right (hu0 _)]
    rfl
  have hScomp : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  -- transversality is regularity along the curve
  have htrans : ∀ {γ : ℝ → Y} {a : S} {t : ℝ}, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ t → (a : Y) = γ t →
      (Surjective (Manifold.sumDeriv (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) (Subtype.val : S → Y) γ a t) ↔
        IsRegularAlong ρ f γ t) := fun {γ a t} hγ hat => by
    obtain ⟨P, u, hP, htP, hu⟩ := exists_isPotentialOn_nhds ρ (γ t)
    set h : Y → ℝ := fun y => ((u y : ℤ) : ℝ) * f y
    have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h (γ t) :=
      ((hf hP hu).contMDiffAt (hP.mem_nhds htP)).mdifferentiableAt (by simp)
    have h0 : f (γ t) = 0 := hat ▸ a.2
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 2) (𝓡 3) (Subtype.val : S → Y) a
    let B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t
    let ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ t)
    have hℓ : ℓ ≠ 0 := hreg _ h0 hP hu htP
    have hA : ∀ v, ℓ (A v) = 0 := fun v => by
      have h1 := mfderiv_comp a (hat ▸ hd) ((hval a).mdifferentiableAt (by simp))
      rw [show h ∘ (Subtype.val : S → Y) = fun _ => 0 from
        funext fun y => mul_eq_zero_of_right _ y.2, mfderiv_const, hat] at h1
      exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v) h1).symm
    have hB : fderiv ℝ (fun t => ((u (γ t) : ℤ) : ℝ) * f (γ t)) t = ℓ.comp B := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp t hd (hγ.mdifferentiableAt (by simp))
    refine (surjective_coprod_iff (A := A.toLinearMap) (ℓ := ℓ.toLinearMap) (hinj a)
      (fun h => hℓ (ContinuousLinearMap.coe_injective h)) hA B.toLinearMap).trans ⟨fun h1 => ?_,
        fun h1 h2 => h1 h0 hP hu htP ?_⟩
    · refine IsRegularAlong.of_exists hγ.continuousAt hP hu htP fun _ h2 =>
        h1 ?_
      rw [hB] at h2
      exact congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h2
    · rw [hB]
      exact ContinuousLinearMap.ext_ring h2
  refine ⟨S, inferInstance, cs, hm, ⟨Subtype.val, hval⟩, hScomp, inferInstance,
    IsEmbedding.subtypeVal, disjoint_left.2 ?_, fun j t ht a hat =>
      (htrans ((hc j).contMDiffAt ((hW j).mem_nhds ht)) hat).2 (hfc j t ht), fun θ w hw hcr => ?_⟩
  · rintro _ ⟨a, rfl⟩ ha
    exact hfK _ ha a.2
  obtain ⟨n, k, hk, hdisj, rfl, himm⟩ := hw
  have key := hf.hasSign (k := fun i => ⟨k i, (k i).contMDiff.continuous⟩) hk hdisj
    (fun i => (k i).contMDiff.comp contMDiff_circleExp) fun i t h0 =>
      (htrans (((k i).contMDiff.comp contMDiff_circleExp) t) (a := ⟨_, h0⟩) rfl).1 (hcr
        ⟨fun s => k i (Circle.exp s), (k i).contMDiff.comp contMDiff_circleExp⟩
          (fun s => mem_iUnion.2 ⟨i, mem_range_self _⟩) (fun s => (himm i s).1) _ t rfl) h0
  rwa [inter_comm, ← Subtype.image_preimage_coe, ncard_image_of_injective _
    Subtype.val_injective] at key

end FurtherProofs.InstantonKnot
