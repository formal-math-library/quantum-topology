/-
The framing of a surface as a field, and other framings.
-/
import Canon.Lasagna.Filling
import Canon.Lemmas.Lasagna.Transport.Pushforward

/-!
# The framing of a surface

The framing of a surface is the image of its points under a continuous field which is nowhere
tangent to it.  In a vector space every smooth map which gives at each point a vector off the
tangent plane is the framing of a surface with the same points and positive bases.

## Main results

* `Lasagna.Surface.exists_continuousOn_field`: the framing as a field.
* `Lasagna.Surface.exists_field`: the surface with another framing.
-/

open scoped Manifold ContDiff
open Module Set Function Topology

noncomputable section

namespace Lasagna

section Field

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W]

/-- **The framing as a field** on the points of the surface. -/
theorem Surface.exists_continuousOn_field (S : Surface I W) :
    ∃ N : W → TangentBundle I W, ContinuousOn N S.carrier ∧ (∀ x ∈ S.carrier, (N x).proj = x) ∧
      S.normal = N '' S.carrier ∧ ∀ p ∈ S.frames,
        ((N p.1.proj).snd : E) ∉ Submodule.span ℝ ({p.1.snd, p.2.snd} : Set E) := by
  classical
  obtain ⟨X, _, _, _, _, _, oX, i, ν, hi, hinj, -, hν, hνp, hνn, hc, -, hfr, hn⟩ :=
    S.exists_parametrization'
  let N : W → TangentBundle I W := fun x =>
    if hx : x ∈ range i then ν hx.choose else ⟨x, 0⟩
  have hN : ∀ σ, N (i σ) = ν σ := fun σ => by
    simp only [N, dif_pos (mem_range_self σ)]
    exact congrArg ν (hinj (mem_range_self σ).choose_spec)
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · rw [hc, continuousOn_iff_continuous_domRestrict]
    let e := (hi.continuous.isClosedEmbedding hinj).isEmbedding.toHomeomorph
    have : (range i).domRestrict N ∘ e = ν := funext fun σ => hN σ
    rw [← e.comp_continuous_iff', this]
    exact hν.continuous
  · rw [hc]
    rintro _ ⟨σ, rfl⟩
    rw [hN, hνp]
  · rw [hn, hc, ← range_comp]
    exact congrArg range (funext fun σ => (hN σ).symm)
  · rw [hfr]
    rintro _ ⟨σ, b, -, rfl⟩ h
    change ((N (i σ)).snd : E) ∈ Submodule.span ℝ ({(mfderiv (𝓡∂ 2) I i σ (b 0) : E),
      (mfderiv (𝓡∂ 2) I i σ (b 1) : E)} : Set E) at h
    rw [hN] at h
    obtain ⟨u, v, he⟩ := (Submodule.mem_span_pair (R := ℝ) (M := E)).1 h
    refine hνn σ (u • b 0 + v • b 1) (Bundle.TotalSpace.ext (hνp σ) (heq_of_eq ?_))
    rw [map_add, map_smul, map_smul]
    exact he.symm

end Field

section NewField

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Another framing.** -/
theorem Surface.exists_field (S : Surface 𝓘(ℝ, V) V) {N : V → V} (hN : ContDiff ℝ ∞ N)
    (ht : ∀ q ∈ S.frames, N q.1.proj ∉ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set V)) :
    ∃ S' : Surface 𝓘(ℝ, V) V, S'.carrier = S.carrier ∧ S'.boundary = S.boundary ∧
      S'.frames = S.frames ∧
      S'.normal = (fun x => (⟨x, N x⟩ : TangentBundle 𝓘(ℝ, V) V)) '' S.carrier := by
  classical
  obtain ⟨X, _, _, _, _, _, oX, i, ν, hi, hii, hid, -, -, -, hc, hb, hf, -⟩ :=
    S.exists_parametrization'
  refine ⟨{
    carrier := S.carrier
    boundary := S.boundary
    frames := S.frames
    normal := (fun x => (⟨x, N x⟩ : TangentBundle 𝓘(ℝ, V) V)) '' S.carrier
    exists_parametrization' := ⟨X, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, oX, i, fun s => ⟨i s, N (i s)⟩, hi, hii, hid, ?_, fun _ => rfl,
      fun s w h => ?_, hc, hb, hf, by rw [hc, ← range_comp]; rfl⟩ }, rfl, rfl, rfl, rfl⟩
  · intro s
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨hi s, ?_⟩
    exact ((hN.contMDiff.comp hi) s).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by simp)
  · let o₂ := _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oX.toFun s)
    let c : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s) :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    set b := c.adjustToOrientation o₂
    have hq : ((⟨i s, mfderiv (𝓡∂ 2) 𝓘(ℝ, V) i s (b 0)⟩ : TangentBundle 𝓘(ℝ, V) V),
        (⟨i s, mfderiv (𝓡∂ 2) 𝓘(ℝ, V) i s (b 1)⟩ : TangentBundle 𝓘(ℝ, V) V)) ∈ S.frames :=
      hf.ge ⟨s, b, c.orientation_adjustToOrientation o₂, rfl⟩
    refine ht _ hq ?_
    rw [show N (i s) = mfderiv (𝓡∂ 2) 𝓘(ℝ, V) i s w from
      eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h).2]
    have e : mfderiv (𝓡∂ 2) 𝓘(ℝ, V) i s w = b.repr w 0 • mfderiv (𝓡∂ 2) 𝓘(ℝ, V) i s (b 0) +
        b.repr w 1 • mfderiv (𝓡∂ 2) 𝓘(ℝ, V) i s (b 1) := by
      have hw : b.repr w 0 • b 0 + b.repr w 1 • b 1 = w := by
        rw [← Fin.sum_univ_two (f := fun j => b.repr w j • b j)]
        exact b.sum_repr w
      conv_lhs => rw [← hw]
      rw [map_add, map_smul, map_smul]
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))

end NewField

end Lasagna

end
