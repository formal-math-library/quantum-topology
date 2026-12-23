/-
Surfaces in a sutured manifold that cross curves in its closures.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CrossesTransversely
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.Arcs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.ClosureOrientation

/-!
# Crossings in the interior of a sutured manifold

Over its interior all closures of a sutured manifold are the same.  So a surface there is transverse
to a curve in one closure if it is transverse to the image of the curve in another one.

## Main results

* `InstantonKnot.crossesTransversely_of_exists`: it is enough to look at one arc of the curve at
  each crossing.
* `InstantonKnot.exists_transition`: the map from one closure to another one.
* `InstantonKnot.exists_lift`: surfaces in the image of the interior.
-/

open Set Topology Function Filter
open scoped Manifold ContDiff
open InstantonFloer.Admissible Sutured

noncomputable section

namespace FurtherProofs.InstantonKnot

section

variable {F Y Z : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] {g : F → Y}

/-- Transversality is kept by local diffeomorphisms. -/
theorem surjective_sumDeriv_comp_iff {a : F} {γ : ℝ → Y} {t : ℝ} {Φ : Y → Z}
    (hΦ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Φ (g a)) (hat : g a = γ t)
    (hg : MDifferentiableAt (𝓡 2) (𝓡 3) g a) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ t) :
    Surjective (Manifold.sumDeriv (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) (Φ ∘ g) (Φ ∘ γ) a t) ↔
      Surjective (Manifold.sumDeriv (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) g γ a t) := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) Φ (g a)
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 2) (𝓡 3) g a
  let A' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 2) (𝓡 3) (Φ ∘ g) a
  let B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t
  let B' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Φ ∘ γ) t
  have hL : Bijective L := by
    show Bijective (mfderiv (𝓡 3) (𝓡 3) Φ (g a))
    rw [← hΦ.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (hΦ.mfderivToContinuousLinearEquiv (by simp)).bijective
  have hd := hΦ.mdifferentiableAt (by simp)
  have hA : A' = L.comp A := mfderiv_comp a hd hg
  have hB : B' = L.comp B := by
    have h := mfderiv_comp t (hat ▸ hd) hγ
    rwa [← hat] at h
  have h : ⇑(A'.toLinearMap.coprod B'.toLinearMap) = L ∘ A.toLinearMap.coprod B.toLinearMap :=
    funext fun p => by simp [hA, hB]
  show Surjective (A'.toLinearMap.coprod B'.toLinearMap) ↔ _
  rw [h]
  exact (Equiv.ofBijective L hL).comp_surjective _

/-- A surface is transverse to a curve if at each crossing it is transverse to one arc of it. -/
theorem crossesTransversely_of_exists [IsManifold (𝓡 2) ∞ F] [IsManifold (𝓡 3) ∞ Y] {w : Set Y}
    (hw : IsLocalCurve w)
    (hg : ∀ a, g a ∈ w → ∃ (γ : ℝ → Y) (t : ℝ), g a = γ t ∧ MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ t ∧
      (∀ᶠ r in 𝓝 t, γ r ∈ w) ∧ Surjective (Manifold.sumDeriv (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) g γ a t)) :
    CrossesTransversely (𝓡 3) g w := by
  intro c hc hc0 a t hat
  obtain ⟨γ, s, has, hγ, hγw, hs⟩ := hg a (hat ▸ hc t)
  obtain ⟨b, hb⟩ := hw.exists_smul_eq ((c.contMDiff t).mdifferentiableAt (by simp)) hγ
    (.of_forall hc) hγw (has.symm.trans hat) (hc0 t)
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 2) (𝓡 3) g a
  let B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t
  let B' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s
  have h1 (L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (r : ℝ) : L r = r • L 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  intro v
  obtain ⟨⟨u, r⟩, rfl⟩ := hs v
  refine ⟨(u, r * b), ?_⟩
  show A u + B (r * b) = A u + B' r
  rw [h1 B, h1 B', mul_smul, show b • B 1 = B' 1 from hb]

/-- A closed curve is the zero set of a submersion near each of its points. -/
theorem _root_.InstantonFloer.Admissible.IsTransverseCurve.isLocalCurve [IsManifold (𝓡 3) ∞ Y]
    [T2Space Y] {θ : Y → ℂ} {w : Set Y} (hw : IsTransverseCurve (𝓡 3) θ w) : IsLocalCurve w := by
  obtain ⟨n, c, hc, hd, hcw, h⟩ := hw
  exact IsCircles.isLocalCurve ⟨hc, hd, hcw, fun k t => (h k t).1⟩

end

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {Y Z : Type*} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
  {oZ : Manifold.Orientation (𝓡 3) Z}

/-- No two points of the interior are identified in a closure. -/
theorem injOn_inclM_interior (C : γ.Closure oY) : InjOn C.inclM ((𝓡∂ 3).interior M) :=
  C.injOn_inclM_plus.mono fun x hx h => ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint x).1
    (γ.boundary_eq.superset (.inl (.inl (.inr h)))) hx

/-- Open subsets of the interior are open in a closure. -/
theorem isOpen_image_inclM (C : γ.Closure oY) {O : Set M} (hO : IsOpen O)
    (hOM : O ⊆ (𝓡∂ 3).interior M) : IsOpen (C.inclM '' O) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  have h := isLocalDiffeomorphAt_inclM C (hOM hx)
  have h1 := h.localInverse_left_inv h.localInverse_mem_target
  filter_upwards [h.localInverse_open_source.mem_nhds h.localInverse_mem_source,
    h.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds
      (hO.mem_nhds (mem_of_eq_of_mem h1 hx))] with y hy hy'
  exact ⟨_, hy', h.localInverse_right_inv hy⟩

/-- A surface in the interior is differentiable as a surface in a closure. -/
theorem mdifferentiableAt_inclM_comp (C : γ.Closure oY) {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] (f : C^∞⟮𝓡 2, F; 𝓡∂ 3, M⟯) {a : F}
    (ha : f a ∈ (𝓡∂ 3).interior M) : MDifferentiableAt (𝓡 2) (𝓡 3) (C.inclM ∘ f) a :=
  ((isLocalDiffeomorphAt_inclM C ha).mdifferentiableAt (by simp)).comp a
    ((f.contMDiff a).mdifferentiableAt (by simp))

/-- Over the interior of the sutured manifold two closures are the same. -/
theorem exists_transition [Nonempty Z] (C : γ.Closure oY) (D : γ.Closure oZ) :
    ∃ Φ : Y → Z, ∀ x ∈ (𝓡∂ 3).interior M,
      Φ (C.inclM x) = D.inclM x ∧ IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Φ (C.inclM x) := by
  let e : (𝓡∂ 3).interior M → Y := fun x => C.inclM x
  have he : Injective e := injOn_iff_injective.1 (injOn_inclM_interior C)
  let Φ : Y → Z := extend e (fun x => D.inclM x) fun _ => Classical.arbitrary Z
  have hΦ : ∀ x ∈ (𝓡∂ 3).interior M, Φ (C.inclM x) = D.inclM x := fun x hx =>
    he.extend_apply _ _ ⟨x, hx⟩
  exact ⟨Φ, fun x hx => ⟨hΦ x hx, Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
    (isLocalDiffeomorphAt_inclM C hx) (isLocalDiffeomorphAt_inclM D hx)
      (eventually_of_mem (((𝓡∂ 3).isOpen_interior (n := ∞) (by simp)).mem_nhds hx) hΦ)⟩⟩

/-- A surface in the image of the interior comes from a surface in the interior. -/
theorem exists_lift (D : γ.Closure oZ) {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] (g : C^∞⟮𝓡 2, F; 𝓡 3, Z⟯)
    (hg : range g ⊆ D.inclM '' (𝓡∂ 3).interior M) :
    ∃ f : C^∞⟮𝓡 2, F; 𝓡∂ 3, M⟯, range f ⊆ (𝓡∂ 3).interior M ∧ D.inclM ∘ f = g := by
  choose f hf hfg using fun a => hg (mem_range_self a)
  refine ⟨⟨f, fun a => ?_⟩, range_subset_iff.2 hf, funext hfg⟩
  have h := isLocalDiffeomorphAt_inclM D (hf a)
  have h1 := h.localInverse_contMDiffAt
  have h2 := h.localInverse_mem_source
  have h3 := h.localInverse_left_inv h.localInverse_mem_target
  rw [hfg] at h1 h2 h3
  have h4 := h1.comp a (g.contMDiff a)
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [g.contMDiff.continuous.continuousAt.preimage_mem_nhds
    (h.localInverse_open_source.mem_nhds h2), h4.continuousAt.preimage_mem_nhds
      (((𝓡∂ 3).isOpen_interior (n := ∞) (by simp)).mem_nhds (mem_of_eq_of_mem h3 (hf a)))]
    with b hb hb'
  exact injOn_inclM_interior D (hf b) hb' ((hfg b).trans (h.localInverse_right_inv hb).symm)

end FurtherProofs.InstantonKnot
