/-
Two-sided surfaces of the proofs and of the library.
-/
import Canon.Bridge.Proofs.Manifold3.TwoSided
import Canon.Lemmas.Port.Notions.Manifold.ThreeManifold.EmbeddedSurface
import Canon.Lemmas.Topology.EquivariantMap
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Two-sidedness of the proofs and the official one

`Canon.IsTwoSided S` and its copy `Port.IsTwoSided S` ask for an open embedding of `S × (-1, 1)`,
and `Manifold3.IsTwoSided S` for an embedding of `S × [-1, 1]` onto a neighbourhood of `S` that
respects the boundary. They agree for all subsets of topological 3-manifolds: a closed bicollar
contains an open one whose width is a continuous function on `S`.

## Main statements

* `Published2.Links.ThreeManifold.isTwoSided_iff`,
  `Published2.Links.ThreeManifold.portIsTwoSided_iff`: agreement in 3-manifolds.
* `Published2.Links.ThreeManifold.isTwoSided_iff_of_paracompactSpace`: agreement for paracompact
  Hausdorff subsets of any space.
-/

open Set Topology

namespace Published2.Links.ThreeManifold

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- A neighbourhood of the middle level of `S × [-1, 1]` contains the points closer to the middle
level than some positive continuous function of the point of `S`. -/
theorem exists_width [T2Space S] [ParacompactSpace S] {V : Set (S × Icc (-1 : ℝ) 1)}
    (hV : IsOpen V) (h0 : ∀ x : S, (x, ⟨0, by simp⟩) ∈ V) :
    ∃ f : C(S, ℝ), ∀ x, (0 < f x ∧ f x ≤ 1) ∧
      ∀ t : Icc (-1 : ℝ) 1, |(t : ℝ)| < f x → (x, t) ∈ V := by
  refine exists_continuous_forall_mem_convex_of_local_const
    (t := fun x => {r : ℝ | (0 < r ∧ r ≤ 1) ∧ ∀ t : Icc (-1 : ℝ) 1, |(t : ℝ)| < r → (x, t) ∈ V})
    (fun x => ?_) (fun x => ?_)
  · exact Set.OrdConnected.convex ⟨fun a ha b hb r hr =>
      ⟨⟨ha.1.1.trans_le hr.1, hr.2.trans hb.1.2⟩, fun t ht => hb.2 t (ht.trans_le hr.2)⟩⟩
  · obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (hV.mem_nhds (h0 x))
    obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 hB
    refine ⟨min r 1, Filter.mem_of_superset hA fun y hy =>
      ⟨⟨lt_min hr one_pos, min_le_right _ _⟩, fun t ht => hAB ⟨hy, hrB ?_⟩⟩⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero]
    exact ht.trans_le (min_le_left _ _)

/-- An embedding of `S × [-1, 1]` onto a neighbourhood of `S` with `S` as its middle level gives an
open embedding of `S × (-1, 1)` with the same middle level. -/
theorem exists_open_bicollar [T2Space S] [ParacompactSpace S] {h : S × Icc (-1 : ℝ) 1 → M}
    (hh : IsEmbedding h) (h0 : ∀ x : S, h (x, ⟨0, by simp⟩) = x) (hn : range h ∈ 𝓝ˢ S) :
    ∃ c : S × Ioo (-1 : ℝ) 1 → M, IsOpenEmbedding c ∧ ∀ x : S, c (x, ⟨0, by simp⟩) = x := by
  obtain ⟨W, hW, hSW, hWh⟩ := mem_nhdsSet_iff_exists.1 hn
  obtain ⟨f, hf⟩ := exists_width (hW.preimage hh.continuous) fun x => by
    rw [mem_preimage, h0]
    exact hSW x.2
  have hlt : ∀ p : S × Ioo (-1 : ℝ) 1, |f p.1 * (p.2 : ℝ)| < f p.1 := fun p => by
    rw [abs_mul, abs_of_pos (hf p.1).1.1]
    exact mul_lt_of_lt_one_right (hf p.1).1.1 (abs_lt.2 p.2.2)
  let s : S × Ioo (-1 : ℝ) 1 → S × Icc (-1 : ℝ) 1 := fun p =>
    (p.1, ⟨f p.1 * (p.2 : ℝ), abs_le.1 ((hlt p).le.trans (hf p.1).1.2)⟩)
  let g : S × Icc (-1 : ℝ) 1 → S × ℝ := Prod.map id Subtype.val
  have hg : IsEmbedding g := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  let σ : S × ℝ ≃ₜ S × ℝ :=
    { toFun := fun p => (p.1, f p.1 * p.2)
      invFun := fun p => (p.1, (f p.1)⁻¹ * p.2)
      left_inv := fun p => Prod.ext rfl (inv_mul_cancel_left₀ (hf p.1).1.1.ne' p.2)
      right_inv := fun p => Prod.ext rfl (mul_inv_cancel_left₀ (hf p.1).1.1.ne' p.2)
      continuous_toFun := by fun_prop
      continuous_invFun := continuous_fst.prodMk (((f.continuous.comp continuous_fst).inv₀
        fun p => (hf p.1).1.1.ne').mul continuous_snd) }
  have hgs : IsOpenEmbedding (g ∘ s) :=
    σ.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)
  have hs : IsEmbedding s := hgs.isEmbedding.of_comp (by fun_prop) hg.continuous
  have hso : IsOpen (range s) := by
    rw [← hg.injective.preimage_image (range s), ← range_comp]
    exact hgs.isOpen_range.preimage hg.continuous
  refine ⟨h ∘ s, ⟨hh.comp hs, ?_⟩, fun x => ?_⟩
  · obtain ⟨O, hO, hOs⟩ := hh.isInducing.isOpen_iff.1 hso
    have : range (h ∘ s) = O ∩ W := by
      rw [range_comp, ← hOs]
      refine Subset.antisymm ?_ fun y hy => ?_
      · rintro - ⟨p, hp, rfl⟩
        obtain ⟨q, rfl⟩ := hOs.subset hp
        exact ⟨hp, (hf q.1).2 _ (hlt q)⟩
      · obtain ⟨p, rfl⟩ := hWh hy.2
        exact ⟨p, hy.1, rfl⟩
    exact this ▸ hO.inter hW
  · rw [← h0 x]
    simp [s]

/-- A paracompact Hausdorff subset of any space is two-sided in the sense of the proofs exactly when
it is two-sided in the official sense. -/
theorem isTwoSided_iff_of_paracompactSpace [T2Space S] [ParacompactSpace S] :
    Canon.IsTwoSided S ↔ Manifold3.IsTwoSided S :=
  ⟨fun h => h.toManifold3, fun ⟨_, hh, h0, hn, _⟩ =>
    exists_open_bicollar hh (fun x => h0 x _ rfl) hn⟩

/-- In a topological 3-manifold every subset is two-sided in the sense of the proofs exactly when it
is two-sided in the official sense. -/
theorem isTwoSided_iff (hM : TopManifold.IsTopologicalManifold 3 M) :
    Canon.IsTwoSided S ↔ Manifold3.IsTwoSided S := by
  have := hM.t2Space
  have := hM.secondCountableTopology
  have := hM.normalSpace
  let := TopologicalSpace.metrizableSpaceMetric M
  exact isTwoSided_iff_of_paracompactSpace

/-- The same for the other copy of the notion of the proofs: in a topological 3-manifold every
subset is two-sided in its sense exactly when it is two-sided in the official sense. -/
theorem portIsTwoSided_iff (hM : TopManifold.IsTopologicalManifold 3 M) :
    Port.IsTwoSided S ↔ Manifold3.IsTwoSided S :=
  isTwoSided_iff hM

end Published2.Links.ThreeManifold
