import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Degree
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Frame.Adapted

/-!
# Frames exist

Two systems of circles that cross on a pointed surface are read in a model whose disc lies in a
round one off the standard circles: the first is carried to the standard system, and the choice
is then altered by diffeomorphisms that keep the standard circles, so that the base points leave
the second system, this system leaves the disc and none of its circles lies in the stems.  The
diffeomorphism that carries the standard system to the second one then fixes the disc, and turning
the standard circles and moving finitely many points off the stems before it puts it in the
position of a degree.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.exists_general`: the frame of
  two crossing systems.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_isFrame`: every diagram with one
  basepoint has a frame. -/

open Set Function Metric Topology HeegaardFloer FloerAnalysis

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

namespace GradingModel

variable {n : ℕ} (M : GradingModel n)

/-- **Two crossing systems in a model**: a diffeomorphism from the model carries the standard
system to the first and, after a diffeomorphism in general position, to the second. -/
theorem exists_general {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {z : S} {a b : Fin n → Circle → S} (ha : IsPointedSystem z a) (hb : IsPointedSystem z b)
    (hab : CurveFamily.Crosses a b)
    (hround : ∃ r R : ℝ, M.IsRound r R) :
    ∃ (e : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S)
      (s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface),
      IsOrientationPreservingOn e univ ∧ M.IsGeneral s ∧ e M.base = z ∧
      (∀ i, range (e ∘ M.circle i) = range (a i)) ∧
      ∀ i, range (e ∘ M.movedCircle s i) = range (b i) := by
  obtain ⟨r, R, hR⟩ := hround
  set A := ⋃ i, range (a i)
  set B := ⋃ i, range (b i)
  have hfin : (A ∩ B).Finite := finite_curves_inter
    (Diag.isCurveFamily_of_isSmoothEmbedding ha.isSmoothEmbedding ha.disjoint)
    (Diag.isCurveFamily_of_isSmoothEmbedding hb.isSmoothEmbedding hb.disjoint) hab
  have := hb.isOfType.compactSpace
  have hv : ∀ j, ∃ v, b j v ∉ A := fun j => exists_notMem_of_finite
    (hb.isSmoothEmbedding j).isEmbedding.injective
    (hfin.subset fun x hx => ⟨hx.2, mem_iUnion.2 ⟨j, hx.1⟩⟩)
  choose v hv using hv
  obtain ⟨e, he, hez, hea, heP, heD, heQ⟩ := exists_carrier hR ha hb.isClosed_iUnion
    (fun h => (mem_iUnion.1 h).elim hb.notMem) hfin (finite_range fun j => b j (v j))
    (range_subset_iff.2 fun j => mem_iUnion.2 ⟨j, mem_range_self _⟩)
    (disjoint_left.2 fun _ ⟨j, hj⟩ h => hv j (by rw [← hj] at h; exact h))
  have hb' : IsPointedSystem M.base fun i => e.symm ∘ b i := by
    have h := hb.diffeomorph_comp e.symm
    rwa [← hez, e.symm_apply_apply] at h
  have hoffB : ∀ {p}, p ∈ ⋃ i, range (e.symm ∘ b i) → e p ∈ B := fun hp => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    exact mem_iUnion.2 ⟨i, (mem_range_symm_comp e _).1 hi⟩
  obtain ⟨s, hs, hsc, hsP, hsQ⟩ := exists_mover hR hb' (fun x hx h => heD x hx (hoffB h))
    (y := fun j => e.symm (b j (v j))) (fun j => mem_range_self (v j)) (finite_range M.basePoint)
    (disjoint_left.2 fun _ ⟨i, hi⟩ h => heP i (hoffB (hi.symm ▸ h)))
    (disjoint_left.2 fun _ ⟨i, hi⟩ h =>
      hR.notMem_circle hR.lt.le (hi.symm ▸ h) (mem_iUnion.2 ⟨i, mem_range_self _⟩))
  have hae : ∀ i, range (e ∘ M.circle i) = range (a i) := fun i => by rw [range_comp, hea]
  have hsb : ∀ i, range (e ∘ M.movedCircle s i) = range (b i) := fun i => by
    rw [range_comp, hsc, ← range_comp, ← comp_assoc,
      show ⇑e ∘ ⇑e.symm = id from funext e.apply_symm_apply, id_comp]
  refine ⟨e, s, fun x _ => he x, ⟨hs, isTransversePair_of_ranges ha hb hab hae hsb,
    fun i j h => ?_, fun i j h => ?_⟩, hez, hae, hsb⟩
  · rcases h with h | h
    · rw [hsc] at h
      exact heP i (hoffB (mem_iUnion.2 ⟨j, h⟩))
    · exact hsQ _ (mem_range_self i) j h
  · rw [hsP] at h
    rcases h with h | h
    · refine hv i (mem_iUnion.2 ⟨j, ?_⟩)
      rw [← hea j, ← e.apply_symm_apply (b i (v i))]
      exact mem_image_of_mem e h
    · exact heQ _ (mem_range_self i) (mem_iUnion.2 ⟨j, h⟩)

end GradingModel

/-- The lower circles of a diagram with one basepoint form a system pointed there, and so do the
upper ones. -/
theorem isPointedSystem_of_k_eq_one (E : PointedDiagram) (hk : E.k = 1) (m : Fin E.k) :
    IsPointedSystem (E.w m) E.lower ∧ IsPointedSystem (E.w m) E.upper := by
  have : Subsingleton (Fin E.k) := by rw [hk]; infer_instance
  have hT : Surface.IsOfType E.Surface E.d 0 0 := by
    rw [show E.d = E.genus by have := E.d_add_one; omega]
    exact E.isOfType
  have hconn : ∀ c : Fin E.d → Circle → E.Surface, E.w m ∉ (⋃ i, range (c i)) →
      (∀ p ∉ ⋃ i, range (c i), ∃! l, E.w l ∈ connectedComponentIn (⋃ i, range (c i))ᶜ p) →
      IsConnected (⋃ i, range (c i))ᶜ := fun c hw hc =>
    Manifold3.isConnected_of_forall_mem_connectedComponentIn hw fun p hp => by
      obtain ⟨l, hl, -⟩ := hc p hp
      exact Subsingleton.elim l m ▸ hl
  have hw := E.w_notMem m
  exact ⟨⟨hT, E.lower_isSmoothEmbedding, E.lower_disjoint,
      fun i h => hw (Or.inl (mem_iUnion.2 ⟨i, h⟩)),
      hconn _ (fun h => hw (Or.inl h)) E.lower_component⟩,
    ⟨hT, E.upper_isSmoothEmbedding, E.upper_disjoint,
      fun i h => hw (Or.inr (mem_iUnion.2 ⟨i, h⟩)),
      hconn _ (fun h => hw (Or.inr h)) E.upper_component⟩⟩

/-- **Every pointed diagram with one basepoint has a frame** in a model whose disc lies in a round
one off the standard circles. -/
theorem exists_isFrame (E : PointedDiagram) (hk : E.k = 1) (M : GradingModel E.d)
    (hround : ∃ r R : ℝ, M.IsRound r R) :
    ∃ e s, IsFrame E M e s := by
  have : Subsingleton (Fin E.k) := by rw [hk]; infer_instance
  let m : Fin E.k := Fin.cast hk.symm 0
  obtain ⟨hl, hu⟩ := isPointedSystem_of_k_eq_one E hk m
  obtain ⟨e, s, he, hs, hz, hea, hsb⟩ := M.exists_general hl hu E.transverse hround
  refine ⟨e, s, he, hs, ?_, congrArg range (funext hea), congrArg range (funext hsb)⟩
  refine eq_singleton_iff_unique_mem.2 ⟨⟨m, hz.symm⟩, ?_⟩
  rintro _ ⟨l, rfl⟩
  rw [hz, Subsingleton.elim l m]

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
