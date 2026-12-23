/-
Families of surfaces with one incoming and one outgoing boundary on each component.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Strips

/-!
# Surfaces with two boundaries on each component

Open parts of the half-plane, each with the collars of one incoming and one outgoing boundary, form
a family of surfaces.

## Main results

* `FurtherNotions.OpenClosedModuli.exists_of_pieces`
-/

open Set Filter Topology Function Manifold TopologicalSpace StatementNotions.OpenModuli
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ}

/-- The collar of a closed boundary is not empty. -/
theorem nonempty_collar {c o : ℕ} (k : Fin c) : Nonempty (collar (.inl k : Fin c ⊕ Fin o)) :=
  ⟨⟨⟨!₂[11, 0], by norm_num⟩, by
    have h : (!₂[11, 0] - !₂[9, 0] : Plane) = (2 : ℝ) • !₂[1, 0] := by
      ext i
      fin_cases i <;> norm_num
    show 1 < ‖(!₂[11, 0] - !₂[9, 0] : Plane)‖ ∧ ‖(!₂[11, 0] - !₂[9, 0] : Plane)‖ < 8
    rw [h, norm_smul]
    norm_num [EuclideanSpace.norm_eq]⟩⟩

/-- The labels of the two sides of a half-annulus. -/
theorem isLocallyConstant_side (s t : L) : IsLocallyConstant fun x : (𝓡∂ 2).boundary halfAnnulus =>
    if x.1.1.1 1 < 0 then s else t := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun ⟨z, hz⟩ => ?_
  have h1 : Continuous fun w : (𝓡∂ 2).boundary halfAnnulus => w.1.1.1 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))
  have h0 : z.1.1 1 ≠ 0 := fun h0 => by
    have h3 : 1 < ‖z.1.1‖ := z.2.1
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, mem_boundary_halfAnnulus.1 hz, h0] at h3
    norm_num at h3
  rcases lt_or_gt_of_ne h0 with h0 | h0
  · filter_upwards [h1.continuousAt.eventually_lt_const h0] with w hw
    exact (if_pos hw).trans (if_pos h0).symm
  · filter_upwards [h1.continuousAt.eventually_const_lt h0] with w hw
    exact (if_neg hw.not_gt).trans (if_neg h0.not_gt).symm

/-- Connected pieces with one incoming and one outgoing collar each form a family of surfaces. -/
theorem exists_of_pieces
    (e : Fin β.numClosed ⊕ Fin β.numOpen ≃ Fin α.numClosed ⊕ Fin α.numOpen)
    {U : Fin α.numClosed ⊕ Fin α.numOpen → Opens (EuclideanHalfSpace 2)}
    [∀ k, PreconnectedSpace (U k)]
    (hU : ∀ k, ((𝓡∂ 2).boundary (U (.inr k))).Nonempty)
    {I : ∀ k, ExtendedSimplex n → ∀ x : U k, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    (hI : ∀ k, IsComplexFamily (I k)) {c : ∀ k, ExtendedSimplex n → collar k → U k}
    {d : ∀ j, ExtendedSimplex n → collar j → U (e j)}
    (hc : ∀ k, IsCollar (I k) (c k) {z | collarRadius k z < 2})
    (hd : ∀ j, IsCollar (I (e j)) (d j) {z | 4 < collarRadius j z})
    (hc' : ∀ k b, Tendsto (c k b) (comap (fun z => collarRadius k z) (𝓝[>] 1)) (cocompact (U k)))
    (hd' : ∀ j b, Tendsto (d j b) (comap (fun z => collarRadius j z) (𝓝[<] 8))
      (cocompact (U (e j))))
    (hcd : ∀ j b z w, c (e j) b z = d j b w → collarRadius j w ≤ collarRadius (e j) z)
    (hK : ∀ j b, IsCompact (c (e j) b '' {z | collarRadius (e j) z < 2} ∪
      d j b '' {z | 4 < collarRadius j z})ᶜ)
    {l : ∀ k, (𝓡∂ 2).boundary (U k) → L} (hl : ∀ k, IsLocallyConstant (l k))
    (hlc : ∀ k b z (x : (𝓡∂ 2).boundary (U (.inr k))), x.1 = c (.inr k) b z →
      l _ x = if z.1.1 1 < 0 then α.src k else α.tgt k)
    (hld : ∀ k b z (x : (𝓡∂ 2).boundary (U (e (.inr k)))), x.1 = d (.inr k) b z →
      l _ x = if z.1.1 1 < 0 then β.src k else β.tgt k) :
    ∃ (X : OpenClosedFamily α β n) (a : ∀ k, U k → X.carrier),
      (∀ k, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (a k)) ∧
      (∀ k k' x x', a k x = a k' x' → (⟨k, x⟩ : Σ k, U k) = ⟨k', x'⟩) ∧ (∀ y, ∃ k x, a k x = y) ∧
      (∀ k b x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) (a k) x (I k b x v) =
        X.J b (a k x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (a k) x v)) ∧
      (∀ k b z, X.incoming k b z = a k (c k b z)) ∧
        ∀ j b z, X.outgoing j b z = a (e j) (d j b z) := by
  let _ : ChartedSpace (EuclideanHalfSpace 2) (Σ k, U k) := FieldTheoryResults.RTDefect.sigmaChartedSpace _
  have : IsManifold (𝓡∂ 2) ∞ (Σ k, U k) := FieldTheoryResults.RTDefect.isManifold_sigmaChartedSpace _ _
  have hloc : ∀ k, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (fun z : U k => (⟨k, z⟩ : Σ k, U k)) :=
    FieldTheoryResults.RTDefect.isLocalDiffeomorph_sigmaMk (fun k => U k) (𝓡∂ 2) (n := ∞)
  let i : ∀ k, ExtendedSimplex n → U k → Σ k, U k := fun k _ z => ⟨k, z⟩
  have hinj : ∀ k b, Injective (i k b) := fun k b z z' h => eq_of_heq (Sigma.mk.inj h).2
  have hi : ∀ k, IsEmbeddingFamily (i k) := fun k =>
    .const n (hloc k) (hinj k (Classical.arbitrary _))
  obtain ⟨J, hJ, h⟩ := exists_isComplexFamily hi hI
    (fun b w => ⟨w.1, w.2, rfl⟩) fun b k k' z z' hz v v' hv => by
      obtain ⟨rfl, hz'⟩ := Sigma.mk.inj hz
      obtain rfl := eq_of_heq hz'
      rw [((hi k).isLocalDiffeomorph_apply b z |>.mfderivToContinuousLinearEquiv
        (by simp)).injective hv]
  have hcol : ∀ {W : Opens (EuclideanHalfSpace 2)} (k) {f : ExtendedSimplex n → W → U k} {E},
      IsCollar (I k) f E → IsCollar J (fun b z => i k b (f b z)) E := fun {W} k {f E} hc =>
    ⟨(hi k).comp hc.1, fun b z v => by
      have h1 := mfderiv_comp z ((hi k).mdifferentiableAt b (f b z)) (hc.1.mdifferentiableAt b z)
      exact (DFunLike.congr_fun h1 _).trans (((congrArg _ (hc.2.1 b z v)).trans
        (h k b _ _)).trans (congrArg _ (DFunLike.congr_fun h1 v).symm)),
      fun b b' z hz => congrArg (Sigma.mk k) (hc.2.2 b b' z hz)⟩
  have hemb : ∀ k, IsClosedEmbedding fun z : U k => (⟨k, z⟩ : Σ k, U k) := fun k =>
    IsClosedEmbedding.sigmaMk (σ := fun k => U k)
  have hbd : ∀ {k} {z : U k}, (⟨k, z⟩ : Σ k, U k) ∈ (𝓡∂ 2).boundary (Σ k, U k) ↔
      z ∈ (𝓡∂ 2).boundary (U k) := fun {k z} =>
    (hi k).mem_boundary_iff (Classical.arbitrary _)
  let X : OpenClosedFamily α β n :=
    { carrier := Σ k, U k
      J := J
      isComplexFamily := hJ
      incoming := fun k b z => i k b (c k b z)
      isCollar_incoming := fun k => hcol k (hc k)
      tendsto_incoming := fun k b => (hemb k).tendsto_cocompact.comp (hc' k b)
      incoming_ne := fun k k' hk b z z' h => hk (Sigma.mk.inj h).1
      outgoing := fun j b z => i (e j) b (d j b z)
      isCollar_outgoing := fun j => hcol _ (hd j)
      tendsto_outgoing := fun j b => (hemb _).tendsto_cocompact.comp (hd' j b)
      outgoing_ne := fun j j' hj b z z' h => hj (e.injective (Sigma.mk.inj h).1)
      radius_le_radius := fun k j b z w h => by
        obtain ⟨rfl, h'⟩ := Sigma.mk.inj h
        exact hcd j b z w (eq_of_heq h')
      isCompact_core := fun b => by
        convert isCompact_iUnion fun j => (hK j b).image (hemb (e j)).continuous using 1
        ext ⟨k, z⟩
        obtain ⟨j, rfl⟩ := e.surjective k
        have h1 : ∀ T : ∀ j, Set (U (e j)),
            (⟨e j, z⟩ : Σ k, U k) ∈ ⋃ j, (fun z => (⟨e j, z⟩ : Σ k, U k)) '' T j ↔ z ∈ T j :=
          fun T => ⟨fun h => by
            obtain ⟨j', y, hy, h⟩ := mem_iUnion.1 h
            obtain rfl := e.injective (Sigma.mk.inj h).1
            exact eq_of_heq (Sigma.mk.inj h).2 ▸ hy, fun h => mem_iUnion.2 ⟨j, z, h, rfl⟩⟩
        rw [h1, ← e.surjective.iUnion_comp, mem_compl_iff, mem_union, mem_compl_iff, mem_union]
        refine not_congr (or_congr ?_ ?_)
        · rw [← h1 fun j => c (e j) b '' {z | collarRadius (e j) z < 2}]
          simp only [image_image, i]
        · rw [← h1 fun j => d j b '' {z | 4 < collarRadius j z}]
          simp only [image_image, i]
      nonempty_boundary := fun b ⟨k, z⟩ => by
        have h1 : ∀ y : U k, (⟨k, y⟩ : Σ k, U k) ∈ connectedComponent (⟨k, z⟩ : Σ k, U k) :=
          fun y => ((isPreconnected_univ (α := U k)).image _
            (hemb k).continuous.continuousOn).subset_connectedComponent ⟨z, trivial, rfl⟩
              ⟨y, trivial, rfl⟩
        rcases k with k | k
        · obtain ⟨y⟩ := nonempty_collar k
          exact .inr ⟨k, y, h1 _⟩
        · obtain ⟨y, hy⟩ := hU k
          exact .inl ⟨_, h1 y, hbd.2 hy⟩
      label := fun x => l x.1.1 ⟨x.1.2, hbd.1 x.2⟩
      isLocallyConstant_label := by
        refine (IsLocallyConstant.iff_eventually_eq _).2 fun ⟨⟨k, z⟩, hx⟩ => ?_
        have h1 := (hl k).eventually_eq ⟨z, hbd.1 hx⟩
        rw [nhds_subtype_eq_comap, eventually_comap] at h1 ⊢
        rw [← (IsOpenEmbedding.sigmaMk (σ := fun k => U k)).map_nhds_eq z, eventually_map]
        filter_upwards [h1] with y hy
        rintro ⟨_, hx'⟩ rfl
        exact hy _ rfl
      label_incoming := fun k b z x hx => by
        obtain ⟨x, hx'⟩ := x
        obtain rfl : x = _ := hx
        exact hlc k b z _ rfl
      label_outgoing := fun k b z x hx => by
        obtain ⟨x, hx'⟩ := x
        obtain rfl : x = _ := hx
        exact hld k b z _ rfl }
  exact ⟨X, fun k z => ⟨k, z⟩, hloc, fun _ _ _ _ h => h, fun y => ⟨y.1, y.2, rfl⟩, h,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

end FurtherNotions.OpenClosedModuli

end
