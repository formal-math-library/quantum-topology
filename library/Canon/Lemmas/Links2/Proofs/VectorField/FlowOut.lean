/-
Positive transversal sections and the maps which they sweep out along the flow.
-/
import Canon.Lemmas.Links2.Proofs.LevelSurface.Outward
import Canon.Lemmas.Links2.Proofs.VectorField.FlowSlice
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.Transfer

/-!
# The flow-out of a surface

The proofs cut a three-manifold with a vector field along a surface `S` by means of the map of
`S × ℝ` that follows the orbits. This map is an orientation-preserving local diffeomorphism exactly
when the surface is an official positive transversal section of the field.

## Main results

* `Published2.Links.VectorField.isPositiveSection_iff_flowOut`
-/

noncomputable section

open Canon Module Function
open scoped Manifold ContDiff

namespace Published2.Links.VectorField

/-- A map of a space of even dimension and a further vector preserve orientations exactly when they
span complementary subspaces and the vector, followed by the images of bases, decides the
orientation. -/
theorem preservesOrientation_coprod_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hE : Even (finrank ℝ E)) (A : E →L[ℝ] F) (w : F) (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (p : Orientation ℝ F (Fin (finrank ℝ F))) (h : finrank ℝ E + 1 = finrank ℝ F) :
    PreservesOrientation (A.coprod (ContinuousLinearMap.toSpanSingleton ℝ w)).toLinearMap
        (prodOrientation o realOrientation) p ↔
      Injective A ∧ w ≠ 0 ∧ IsCompl (LinearMap.range A.toLinearMap) (Submodule.span ℝ {w}) ∧
        ∀ (b : Basis (Fin (finrank ℝ E)) ℝ E) (c : Basis (Fin (finrank ℝ F)) ℝ F),
          c (Fin.cast h 0) = w → (∀ i : Fin (finrank ℝ E), c (Fin.cast h i.succ) = A (b i)) →
            (b.orientation = o ↔ c.orientation = p) := by
  constructor
  · intro H
    have hinj : ∀ u (r : ℝ), A u + r • w = 0 → u = 0 ∧ r = 0 := fun u r hur => by
      have := H.bijective.1 (a₁ := (u, r)) (a₂ := 0) (by simpa using hur)
      exact Prod.mk_eq_zero.1 this
    refine ⟨(injective_iff_map_eq_zero A).2 fun u hu => (hinj u 0 (by simpa using hu)).1,
      fun hw => one_ne_zero (hinj 0 1 (by simpa using hw)).2, ⟨?_, ?_⟩, fun b c h0 hc => ?_⟩
    · rw [Submodule.disjoint_def]
      rintro _ ⟨u, rfl⟩ hu
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hu
      have := (hinj u (-r) (by rw [neg_smul, hr]; exact add_neg_cancel _)).1
      rw [this, map_zero]
    · rw [Submodule.codisjoint_iff_exists_add_eq]
      intro y
      obtain ⟨⟨u, r⟩, rfl⟩ := H.bijective.2 y
      exact ⟨A u, r • w, ⟨u, rfl⟩, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w),
        by simp⟩
    · subst h0
      exact (LevelSurface.preservesOrientation_coprod_iff hE A o p h b c hc).1 H
  · rintro ⟨hA, hw, hc, ho⟩
    let b := finBasis ℝ E
    have hli := (FlowSlice.linearIndependent_complete_iff h A.toLinearMap w b).2
      ⟨b.linearIndependent.map' A.toLinearMap (LinearMap.ker_eq_bot.2 hA), fun h' =>
        (Submodule.disjoint_span_singleton' hw).1 hc.disjoint <| by
          rwa [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_top] at h'⟩
    have : Nonempty (Fin (finrank ℝ F)) := ⟨Fin.cast h 0⟩
    let c := basisOfLinearIndependentOfCardEqFinrank hli (Fintype.card_fin _)
    have hcb : ⇑c = FlowSlice.complete h A.toLinearMap w b :=
      coe_basisOfLinearIndependentOfCardEqFinrank _ _
    have h0 : c (Fin.cast h 0) = w := by rw [hcb]; rfl
    have h1 : ∀ i : Fin (finrank ℝ E), c (Fin.cast h i.succ) = A (b i) := fun i => by rw [hcb]; rfl
    have := (LevelSurface.preservesOrientation_coprod_iff hE A o p h b c h1).2 (ho b c h0 h1)
    rwa [h0] at this

variable {S M : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {v : M → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → M → M} {κ : S → M}

/-- The differential of the flow-out of a surface. -/
theorem differential_flowOut (hφ : IsFlowOf φ v) (hκ : ContMDiff (𝓡 2) (𝓡 3) ∞ κ) (z : S × ℝ) :
    differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (fun z : S × ℝ => φ z.2 (κ z.1)) z =
      (differential (𝓡 3) (𝓡 3) (φ z.2) (κ z.1)).comp
        ((differential (𝓡 2) (𝓡 3) κ z.1).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ (v (κ z.1)))) := by
  obtain ⟨x, t⟩ := z
  have hG : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (fun z : S × ℝ => φ (z.2 - t) (κ z.1))
      (x, t) := (hφ.contMDiff.comp ((contMDiff_snd.sub contMDiff_const).prodMk
    (hκ.comp contMDiff_fst))).mdifferentiable (by simp) _
  have e : (fun z : S × ℝ => φ z.2 (κ z.1)) = φ t ∘ fun z : S × ℝ => φ (z.2 - t) (κ z.1) :=
    funext fun z => by rw [comp_apply, ← hφ.map_add, add_sub_cancel]
  have h0 : φ (t - t) (κ x) = κ x := by rw [sub_self, hφ.map_zero]
  rw [e, differential_comp ((hφ.contMDiff_time t).mdifferentiable (by simp) _) hG, h0]
  refine congrArg _ (ContinuousLinearMap.ext fun w => (mfderiv_prod_eq_add_apply hG).trans
    (congrArg₂ (· + ·) ?_ ?_))
  · exact congrArg (fun k => mfderiv (𝓡 2) (𝓡 3) k x w.1)
      (funext fun z => by rw [sub_self, hφ.map_zero])
  · have h1 := ((hφ.isIntegralCurve (κ x)).comp_add (-t) t).mfderiv
    refine (DFunLike.congr_fun h1 w.2).trans ?_
    show w.2 • v (φ (t + -t) (κ x)) = w.2 • v (κ x)
    rw [add_neg_cancel, hφ.map_zero]

/-- **The flow-out.** For a vector field with a flow, a map of an oriented surface is an official
positive transversal section exactly when following the orbits from it is an orientation-preserving
local diffeomorphism of the product of the surface and the line. -/
theorem isPositiveSection_iff_flowOut [IsManifold (𝓡 2) ∞ S] (hφ : IsFlowOf φ v)
    (oS : ManifoldOrientation (𝓡 2) S) (oM : ManifoldOrientation (𝓡 3) M) :
    Published2.VectorField.IsPositiveSection (.ofOther oS) κ v (.ofOther oM) ↔
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (fun z : S × ℝ => φ z.2 (κ z.1)) ∧
        ∀ z : S × ℝ, PreservesOrientation
          (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (fun z : S × ℝ => φ z.2 (κ z.1)) z).toLinearMap
          (prodOrientation (oS.orient z.1) realOrientation) (oM.orient (φ z.2 (κ z.1))) := by
  have h : finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp
  have key := fun x => preservesOrientation_coprod_iff (by simp) (differential (𝓡 2) (𝓡 3) κ x)
    (v (κ x)) (oS.orient x) (oM.orient (κ x)) h
  constructor
  · intro H
    have hs : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ fun z : S × ℝ => φ z.2 (κ z.1) :=
      hφ.contMDiff.comp (contMDiff_snd.prodMk (H.contMDiff.comp contMDiff_fst))
    obtain ⟨_, ho⟩ := H.orientation_eq_iff
    have hp : ∀ z : S × ℝ, PreservesOrientation
        (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (fun z : S × ℝ => φ z.2 (κ z.1)) z).toLinearMap
        (prodOrientation (oS.orient z.1) realOrientation) (oM.orient (φ z.2 (κ z.1))) := fun z => by
      rw [differential_flowOut hφ H.contMDiff]
      exact ((key z.1).2 ⟨H.injective_mfderiv z.1, H.ne_zero z.1, H.isCompl z.1, ho z.1⟩).comp
        (hφ.preservesOrientationAt_time oM z.2 (κ z.1))
    exact ⟨fun z => isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
      BoundarylessManifold.isInteriorPoint Filter.univ_mem hs.contMDiffOn (hp z).bijective, hp⟩
  · rintro ⟨hs, hp⟩
    have hκ : ContMDiff (𝓡 2) (𝓡 3) ∞ κ := by
      have := hs.contMDiff.comp (contMDiff_id.prodMk (contMDiff_const (c := (0 : ℝ))))
      exact this.congr fun x => (hφ.map_zero _).symm
    have H := fun x => (key x).1 <| by
      have := hp (x, 0)
      rw [differential_flowOut hφ hκ] at this
      exact PreservesOrientation.of_comp_left (hφ.preservesOrientationAt_time oM 0 (κ x)) this
    exact
      { contMDiff := hκ
        injective_mfderiv := fun x => (H x).1
        ne_zero := fun x => (H x).2.1
        isCompl := fun x => (H x).2.2.1
        orientation_eq_iff := ⟨h, fun x => (H x).2.2.2⟩ }

end Published2.Links.VectorField
