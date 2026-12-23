/-
Framings of the normal bundle of a submanifold are its trivialisations.
-/
import Canon.FurtherTheorems.NormalTangle
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Framings of the normal bundle are its trivialisations

A basis of each normal space of `M` that depends continuously on the point is the same as a
homeomorphism of `M × ℝ^k` with the normal bundle that is linear on the fibres.

## Main results

* `FurtherTheorems.NormalFraming.existsUnique_homeomorph`: the trivialisation of a framing.
* `FurtherTheorems.NormalFraming.existsUnique_of_homeomorph`: every trivialisation is that of a unique
  framing.
-/

open Set

namespace FurtherTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ} {M : Set E}

/-- The coordinates of a vector of the span of a continuous family of linearly independent vectors
depend continuously on the vector and the parameter. -/
theorem exists_continuous_coordinates {X : Type*} [TopologicalSpace X] {f : X → Fin k → E}
    (hf : Continuous f) (hi : ∀ x, LinearIndependent ℝ (f x)) :
    ∃ g : X × E → Fin k → ℝ, Continuous g ∧ ∀ x t, g (x, ∑ i, t i • f x i) = t := by
  have hG : Continuous fun x => Matrix.gram ℝ (f x) := continuous_matrix fun i j =>
    ((continuous_apply i).comp hf).inner ((continuous_apply j).comp hf)
  have hd : ∀ x, (Matrix.gram ℝ (f x)).det ≠ 0 := fun x =>
    Matrix.det_gram_ne_zero_iff_linearIndependent.2 (hi x)
  refine ⟨fun p => ((Matrix.gram ℝ (f p.1)).det⁻¹ • (Matrix.gram ℝ (f p.1)).adjugate).mulVec
    fun i => inner ℝ (f p.1 i) p.2, ?_, fun x t => ?_⟩
  · refine Continuous.matrix_mulVec (((hG.matrix_det.comp continuous_fst).inv₀ fun p => hd p.1).smul
      (hG.matrix_adjugate.comp continuous_fst)) (continuous_pi fun i => ?_)
    exact ((continuous_apply i).comp (hf.comp continuous_fst)).inner continuous_snd
  · have h : (fun i => inner ℝ (f x i) (∑ j, t j • f x j)) = (Matrix.gram ℝ (f x)).mulVec t := by
      ext i
      simp [inner_sum, inner_smul_right, Matrix.mulVec, dotProduct, mul_comm]
    show _ = _
    simp only [h, Matrix.mulVec_mulVec, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul,
      inv_mul_cancel₀ (hd x), one_smul, Matrix.one_mulVec]

namespace NormalFraming

/-- A framing is a trivialisation of the normal bundle: the map that takes `(x, t)` to the vector
with coordinates `t` in the basis at `x` is a homeomorphism of `M × ℝ^k` with the normal bundle. -/
theorem existsUnique_homeomorph (F : NormalFraming k M) :
    ∃! e : M × (Fin k → ℝ) ≃ₜ {p : M × E // p.2 ∈ (HigherBord.tangentSpace M (p.1 : E))ᗮ},
      ∀ x t, (e (x, t)).1 = (x, ∑ i, t i • F.frame x i) := by
  obtain ⟨g, hg, hgf⟩ := exists_continuous_coordinates F.continuous_frame F.linearIndependent_frame
  have hmem : ∀ (x : M) (t : Fin k → ℝ),
      ∑ i, t i • F.frame x i ∈ (HigherBord.tangentSpace M (x : E))ᗮ := fun x t => by
    rw [← F.span_frame x]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨⟨⟨fun p => ⟨(p.1, ∑ i, p.2 i • F.frame p.1 i), hmem _ _⟩, fun q => (q.1.1, g q.1),
    fun p => Prod.ext rfl (hgf p.1 p.2), ?_⟩, ?_, ?_⟩, fun _ _ => rfl, fun e he =>
      Homeomorph.ext fun p => Subtype.ext (he p.1 p.2)⟩
  · rintro ⟨⟨x, v⟩, hv⟩
    obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((F.span_frame x).symm ▸ hv)
    exact Subtype.ext (Prod.ext rfl (by simp only [hgf]))
  · refine (continuous_fst.prodMk (continuous_finsetSum _ fun i _ => ?_)).subtype_mk _
    exact ((continuous_apply i).comp continuous_snd).smul
      ((continuous_apply i).comp (F.continuous_frame.comp continuous_fst))
  · exact (continuous_fst.comp continuous_subtype_val).prodMk (hg.comp continuous_subtype_val)

/-- Every trivialisation of the normal bundle of a submanifold of codimension `k`, a homeomorphism
of `M × ℝ^k` with the normal bundle over `M` that is linear on the fibres, is that of a unique
framing. -/
theorem existsUnique_of_homeomorph
    (hM : ∀ x ∈ M, ∃ F : E → Fin k → ℝ, HigherBord.IsLocalEquation M x F)
    (e : M × (Fin k → ℝ) ≃ₜ {p : M × E // p.2 ∈ (HigherBord.tangentSpace M (p.1 : E))ᗮ})
    (he : ∀ x t, (e (x, t)).1.1 = x) (hl : ∀ x, IsLinearMap ℝ fun t => (e (x, t)).1.2) :
    ∃! F : NormalFraming k M, ∀ x t, (e (x, t)).1 = (x, ∑ i, t i • F.frame x i) := by
  have hsum : ∀ x t, (e (x, t)).1.2 = ∑ i, t i • (e (x, Pi.single i 1)).1.2 := fun x t => by
    refine ((hl x).mk'.pi_apply_eq_sum_univ t).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [show (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 from
      funext fun j => by simp [Pi.single_apply, eq_comm]]
    rfl
  have hi : ∀ x, LinearIndependent ℝ fun i => (e (x, Pi.single i 1)).1.2 := fun x =>
    Fintype.linearIndependent_iff.2 fun t ht => by
      have h : e (x, t) = e (x, 0) := Subtype.ext (Prod.ext ((he _ _).trans (he _ _).symm)
        ((hsum x t).trans (ht.trans (hl x).map_zero.symm)))
      exact fun i => congrFun (congrArg Prod.snd (e.injective h)) i
  refine ⟨⟨hM, fun x i => (e (x, Pi.single i 1)).1.2, continuous_pi fun i => continuous_snd.comp
    (continuous_subtype_val.comp (e.continuous.comp (continuous_id.prodMk continuous_const))), hi,
    fun x => le_antisymm (Submodule.span_le.2 ?_) fun v hv => ?_⟩,
    fun x t => Prod.ext (he x t) (hsum x t),
    fun F hF => NormalFraming.ext (funext fun x => funext fun i => ?_)⟩
  · rintro _ ⟨i, rfl⟩
    have h := (e (x, Pi.single i 1)).2
    rwa [he] at h
  · obtain ⟨⟨y, t⟩, hy⟩ := e.surjective ⟨(x, v), hv⟩
    obtain rfl : y = x := (he y t).symm.trans (congrArg (fun q => q.1.1) hy)
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨t, (hsum y t).symm.trans ?_⟩
    exact congrArg (fun q => q.1.2) hy
  · have h := congrArg Prod.snd (hF x (Pi.single i 1))
    simpa [Pi.single_apply] using h.symm

end NormalFraming

end FurtherTheorems
