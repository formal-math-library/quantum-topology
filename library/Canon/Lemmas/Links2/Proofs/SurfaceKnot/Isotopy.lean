import Canon.Lemmas.Links.Geometry.EmbeddingIsotopy
import Canon.Lemmas.Links2.Proofs.SurfaceKnot.Member

/-!
# Families of surfaces are isotopies of embeddings

The proof of the invariance of the state sum moves a surface by a family of embeddings in four-space
for all real times (`SurfaceKnot.Family`). For a compact surface a map is such a family exactly when
it is an official isotopy of embeddings on every compact interval of time.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Published2.Links.SurfaceKnot

open _root_.SurfaceKnot (Atlas Family E2 E3 E4)
open Published.Geometry

variable {M : Type*} [TopologicalSpace M] {A : Atlas M}

/-- A family is smooth in the point and the time together. -/
theorem contMDiff_uncurry (e : Family A) :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 4) ∞ fun p : Surface A × ℝ => e.toFun p.2 p.1 := by
  rintro ⟨a, t⟩
  have hx : A.chart a a ∈ (A.chart a).target := (A.chart a).map_source (A.mem_source a)
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × E2) (𝓡 4) ∞
      (fun p : ℝ × E2 => e.toFun p.1 ((A.chart a).symm p.2)) (t, A.chart a a) :=
    ((e.contDiffOn a).contDiffAt
      ((isOpen_univ.prod (A.chart a).open_target).mem_nhds ⟨mem_univ t, hx⟩)).contMDiffAt
  have h2 : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × E2) ∞
      (fun p : Surface A × ℝ => (p.2, extChartAt (𝓡 2) a p.1)) (a, t) :=
    contMDiffAt_snd.prodMk_space
      (ContMDiffAt.comp (a, t) (contMDiffAt_extChartAt (M := Surface A) (x := a)) contMDiffAt_fst)
  refine (ContMDiffAt.comp (a, t) h1 h2).congr_of_eventuallyEq ?_
  have hev : ∀ᶠ p : Surface A × ℝ in 𝓝 (a, t), p.1 ∈ (A.chart a).source :=
    continuous_fst.continuousAt.eventually ((A.chart a).open_source.mem_nhds (A.mem_source a))
  exact hev.mono fun p hp => congrArg (e.toFun p.2) ((A.chart a).left_inv hp).symm

/-- The coordinate tangent vectors of a map with an injective differential are independent. -/
theorem linearIndependent_tangent {g : M → E4} (hg : ContMDiff (M := Surface A) (𝓡 2) (𝓡 4) ∞ g)
    {a : M} (ha : Function.Injective (mfderiv (M := Surface A) (𝓡 2) (𝓡 4) g a)) :
    LinearIndependent ℝ (A.tangent g a) := by
  have h : mfderiv (M := Surface A) (𝓡 2) (𝓡 4) g a =
      fderiv ℝ (g ∘ (A.chart a).symm) (A.chart a a) := by
    refine ((hg a).mdifferentiableAt (by simp)).mfderiv.trans ?_
    rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rfl
  have ha' : Function.Injective (fderiv ℝ (g ∘ (A.chart a).symm) (A.chart a a)) :=
    (congrArg (fun L : E2 →L[ℝ] E4 => Function.Injective L) h).mp ha
  have hb := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent.map'
    (fderiv ℝ (g ∘ (A.chart a).symm) (A.chart a a) : E2 →ₗ[ℝ] E4) (LinearMap.ker_eq_bot.2 ha')
  have hb' : A.tangent g a = (fderiv ℝ (g ∘ (A.chart a).symm) (A.chart a a)) ∘
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := funext fun i => by simp [Atlas.tangent]
  rw [hb']
  exact hb

/-- **Families are isotopies.** For every compact surface, a map from the real times to the maps of
the surface to four-space is a family in the sense of the proof exactly when it is an official
isotopy of embeddings on every compact interval of time. -/
theorem exists_family_iff [CompactSpace M] [T2Space M] (f : ℝ → M → E4) :
    (∃ e : Family A, e.toFun = f) ↔ ∀ a b : ℝ, a < b → IsEmbeddingIsotopy (𝓡 2) (𝓡 4)
      fun p : Surface A × unitInterval => f (a + p.2 * (b - a)) p.1 := by
  refine Iff.trans ?_ (Published.Links.EmbeddingIsotopy.forall_segment_iff (M := Surface A) f).symm
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨contMDiff_uncurry e, fun t => Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp)
      (contMDiff_toFun e t) (e.injective t) (member e t).mfderiv_injective⟩
  · rintro ⟨hsm, hemb⟩
    refine ⟨⟨f, ?_, fun t => (hemb t).isEmbedding.injective, fun a => ?_, fun t a => ?_⟩, rfl⟩
    · exact hsm.continuous.comp continuous_swap
    · intro p hp
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ × E2) ((𝓡 2).prod 𝓘(ℝ)) ∞
          (fun p : ℝ × E2 => ((extChartAt (M := Surface A) (𝓡 2) a).symm p.2, p.1)) p := by
        have hp' : p.2 ∈ (extChartAt (M := Surface A) (𝓡 2) a).target := by
          simpa [extChartAt_target] using! hp.2
        have h2 : ContMDiffAt 𝓘(ℝ, E2) (𝓡 2) ∞ (extChartAt (M := Surface A) (𝓡 2) a).symm p.2 :=
          (contMDiffOn_extChartAt_symm (M := Surface A) a).contMDiffAt
            ((isOpen_extChartAt_target (M := Surface A) a).mem_nhds hp')
        exact (ContMDiffAt.comp p h2 contDiff_snd.contMDiff.contMDiffAt).prodMk
          contDiff_fst.contMDiff.contMDiffAt
      exact (ContMDiffAt.comp p (hsm _) h1).contDiffAt.contDiffWithinAt
    · have := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 (hemb t)
      exact linearIndependent_tangent this.1 (this.2.2 a)

end Published2.Links.SurfaceKnot
