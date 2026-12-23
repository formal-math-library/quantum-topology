/-
The product of the segment and the framing of a link.
-/
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.CollarFrames
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.FramingField

/-!
# Product framings

The product of the segment and the framing of a link is a framing of the product surface.

## Main definitions and results

* `FurtherTheorems.LinksInSpheres.productFraming`: the product framing.
* `FurtherTheorems.LinksInSpheres.IsProductSurface.exists_surface`: the framed product surface.
* `FurtherTheorems.LinksInSpheres.IsFramedInCollar`: framings that are products in a collar.
-/

open scoped Manifold ContDiff EuclideanSpace Topology
open Set Function Filter Metric Manifold FoamCat Lasagna

noncomputable section

namespace FurtherTheorems.LinksInSpheres

variable {W N : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] (e : W ≃ₘ^∞⟮𝓡∂ 4, (𝓡∂ 1).prod (𝓡 3)⟯ (Icc (0 : ℝ) 1 × N))

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- The product of the segment and the framing of the link `K`, in product coordinates: the vectors
over the framing that keep the height. -/
def productFraming (K : OrientedFramedLink (𝓡 3) N) : Set (TangentBundle (𝓡∂ 4) W) :=
  {p | mvfderiv (𝓡∂ 4) (height e) p.proj p.2 = 0 ∧
    tangentMap (𝓡∂ 4) (𝓡 3) (foot e) p ∈ K.framing}

variable {e}

/-- The product framing is a framing of the product surface. -/
theorem IsProductSurface.exists_surface [T2Space W]
    (ν : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {K : OrientedFramedLink (𝓡 3) N}
    {P : OrientedSurface (𝓡∂ 4) W} (hP : IsProductSurface e K P) :
    ∃ S : Surface (𝓡∂ 4) W, S.carrier = P.carrier ∧ S.boundary = P.boundary ∧
      S.frames = P.frames ∧ S.normal = productFraming e K := by
  refine exists_surface_of_forall_along ?_ ?_ ?_
  · rintro ⟨w, u⟩ ⟨hu, hu'⟩ ⟨w', v⟩ ⟨hv, hv'⟩ (rfl : w = w')
    have h := (eq_and_exists_of_mem_framing hv').1 _ hu' rfl
    exact congrArg _ (tangent_ext e ν (hu.trans hv.symm)
      (eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h).2))
  · rintro ⟨w, n⟩ ⟨hn, hn'⟩
    obtain ⟨-, κ, hκ, hoff⟩ := eq_and_exists_of_mem_framing hn'
    obtain ⟨u, hu, hu'⟩ := exists_tangent e ν w 1 0
    obtain ⟨v, hv, hv'⟩ := exists_tangent e ν w 0 κ
    refine ⟨u, v, hP.2.2 w u v hu' (hu ▸ one_pos) hv (hv' ▸ hκ), fun a b h => hoff b ?_⟩
    have h1 := congrArg (mvfderiv (𝓡∂ 4) (height e) w) h
    have h2 := congrArg (mfderiv (𝓡∂ 4) (𝓡 3) (foot e) w) h
    rw [map_add, map_smul, map_smul, hu, hv] at h1
    rw [map_add, map_smul, map_smul, hu', hv', smul_zero, zero_add] at h2
    exact h2
  · intro S _ _ _ ι hι hmem s₀
    obtain ⟨Ψ, hΨ, hΨK⟩ := exists_framing_along K (q₀ := s₀) (y := foot e ∘ ι) <|
      Eventually.of_forall fun s => ⟨((contMDiff_foot e).comp hι) s, (hP.1 _).1 (hmem s)⟩
    refine ⟨_, contMDiffAt_tangentMap_prod e.symm.contMDiff
      ((contMDiff_fst.comp (e.contMDiff.comp hι)) s₀) hΨ, ?_⟩
    filter_upwards [hΨK] with s hs
    have he := e.symm.mdifferentiable (by simp)
    set x : Icc (0 : ℝ) 1 × N := ((e (ι s)).1, (Ψ s).proj)
    have h1 : ∀ u : TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x, u.1 = 0 → mvfderiv (𝓡∂ 4) (height e)
        (e.symm x) (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) e.symm x u) = 0 := fun u hu => by
      rw [← mvfderiv_comp_vec ((contMDiff_height e _).mdifferentiableAt (by simp)) (he x),
        show height e ∘ e.symm = Subtype.val ∘ Prod.fst from funext fun p => by
          simp [height], mvfderiv_comp_vec (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := ∞)
            (by simp)) mdifferentiableAt_fst, mfderiv_fst]
      exact (congrArg _ hu).trans (map_zero _)
    have h2 : tangentMap (𝓡∂ 4) (𝓡 3) (foot e) (tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) e.symm
        ⟨x, ((0 : EuclideanSpace ℝ (Fin 1)), (Ψ s).2)⟩) = Ψ s := by
      rw [← tangentMap_comp_at _ ((contMDiff_foot e _).mdifferentiableAt (by simp)) (he x),
        show foot e ∘ e.symm = Prod.snd from funext fun p => by simp [foot], tangentMap_prodSnd]
    exact ⟨⟨h1 _ rfl, h2.symm ▸ hs.1⟩, (congrArg e.symm (show x = e (ι s) from
      Prod.ext rfl hs.2)).trans (e.symm_apply_apply _)⟩

/-- In the whole collar `c` of an end the framing `F` is the product of the half line with the
framing of the link `K` of this end. -/
def IsFramedInCollar (K : OrientedFramedLink (𝓡 3) N) (c : EuclideanHalfSpace 1 × N → W)
    (F : Set (TangentBundle (𝓡∂ (3 + 1)) W)) : Prop :=
  ∀ (t : EuclideanHalfSpace 1), ∀ v ∈ K.framing, tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) c
    ⟨(t, v.proj), ((0 : EuclideanSpace ℝ (Fin 1)), v.2)⟩ ∈ F

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- The product framing is a product in a collar that keeps the points of the 3-sphere. -/
theorem isFramedInCollar_of_height (K : OrientedFramedLink (𝓡 3) N)
    {c : EuclideanHalfSpace 1 × N → W} (hc : MDifferentiable ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) c)
    (hfoot : ∀ p, foot e (c p) = p.2) {κ κ' : ℝ → ℝ}
    (hκ : ∀ p, height e (c p) = κ (halfLineCoord p.1))
    (hκ' : ∀ t, 0 ≤ t → HasDerivAt κ (κ' t) t) : IsFramedInCollar K c (productFraming e K) := by
  intro t v hv
  have h := mfderiv_collar e hc hfoot hκ (t, v.proj) (hκ' _ (halfLineCoord_nonneg t))
    ((0 : EuclideanSpace ℝ (Fin 1)), v.2)
  exact ⟨h.1.trans (by simp), mem_of_eq_of_mem h.2 hv⟩

end FurtherTheorems.LinksInSpheres

end
