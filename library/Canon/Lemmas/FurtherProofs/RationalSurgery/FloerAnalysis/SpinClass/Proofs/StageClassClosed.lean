/-
The generators of a Spin^c structure on a stage are closed under classes of discs.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.JoinedClass
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.Proofs.BendStage

/-!
# Classes of discs keep the class

On a stage at a side two generators joined by a class of Whitney discs have one class: the
domain of the class jumps across the circles by its edges, which compares the two fields without
zeros (Ozsváth and Szabó, Lemma 2.19).

## Main results

* `FloerAnalysis.MOV.Stage.isClassClosed_spinSet`: the set of a class is closed.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter HeegaardFloer HeegaardFloer.IsGeneratorSpinClass SymmetricProductSpace
  Canon

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Stage

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV
open FurtherProofs.RationalSurgery

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}

/-- A generator joined by a class of discs to one of the class is of the class. -/
private theorem mem_spinSet_of_cls [ConnectedSpace M.carrier] (hA : IsSide A.side)
    {x y : A.diagram.Generator} (hx : x ∈ A.spinSet s)
    (φ : WhitneyClass (torus (range ∘ A.diagram.lower)) (torus (range ∘ A.diagram.upper))
      x.1 y.1) : y ∈ A.spinSet s := by
  have hlo := A.diagram.isCurveFamily_lower
  have hup := A.diagram.isCurveFamily_upper
  have hC := (A.isComplexHeegaardDiagram hA).complexStructure
  have hsurf : PreconnectedSpace A.diagram.Surface := by
    refine ⟨hC.isEmbedding.isInducing.isPreconnected_image.1 ?_⟩
    rw [image_univ, hC.range_eq]
    exact hC.isHeegaardSplitting.isConnected_inter.isPreconnected
  have : LocallyConnectedSpace A.diagram.Surface :=
    ChartedSpace.locallyConnectedSpace ℂ A.diagram.Surface
  obtain ⟨fr, hfr⟩ := SpinClass.exists_isLocalFrameOn
    (_root_.Manifold.Orientation.ofOther M.orientation)
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨s₀, t₀, s₁, t₁, hs, ht, hs', ht', hja, hjb⟩ := exists_boundary_jumps hlo hup hf
  set x₀ := fun k => A.diagram.lower k (Circle.exp (s₀ k))
  set y₀ := fun k => A.diagram.lower k (Circle.exp (t₀ k))
  set m : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  have hH : closure A.side ∪ A.sideᶜ = univ :=
    eq_univ_of_subset (union_subset_union_left _ subset_closure) (union_compl_self A.side)
  obtain ⟨p, hpx, hp⟩ := hx
  obtain ⟨π, hπ⟩ := (mk_eq_mk_iff p x₀).1 (hpx.trans hs.symm)
  obtain ⟨πy, hπy⟩ := (mk_eq_mk_iff y₀ _).1 (ht.trans hs'.symm)
  obtain ⟨πx, hπx⟩ := (mk_eq_mk_iff x₀ _).1 (hs.trans ht'.symm)
  have hp₀ := SpinClass.isGeneratorSpinClass_comp_perm π hp
  rw [show (A.map ∘ p) ∘ π = A.map ∘ x₀ by rw [hπ]; rfl,
    SpinBalls.isGeneratorSpinClass_iff] at hp₀
  obtain ⟨w, hw, v, hv, hball, rfl⟩ := hp₀
  obtain ⟨v', hv', hball'⟩ := SpinClass.exists_isBallChange hw hH (x := A.map ∘ y₀)
    (Equiv.refl _) πy.symm (fun k => ⟨_, rfl⟩)
    (fun k => ⟨Circle.exp (s₁ (πy.symm k)), congrArg A.map
      ((congrFun hπy (πy.symm k)).trans (congrArg y₀ (πy.apply_symm_apply k)))⟩)
    (A.map_mem_level (A.diagram.w m)) (fun i => (A.map_basepoint_notMem i m).1)
    fun i => (A.map_basepoint_notMem i m).2
  refine ⟨y₀, ht, SpinBalls.isGeneratorSpinClass_iff.2 ⟨w, hw, v', hv', hball', ?_⟩⟩
  refine (SpinClass.mk_eq_mk_of_jumps hfr hH A.placed.contMDiff A.placed.isEmbedding
    A.placed.injective_mfderiv hC.range_eq hlo hup
    (fun i j => (finite_curves_inter hlo hup A.diagram.crosses).subset
      (inter_subset_inter (subset_iUnion (fun i => range (A.diagram.lower i)) i)
        (subset_iUnion (fun j => range (A.diagram.upper j)) j)))
    hw (fun i => (A.diagram.w_notMem_circle m i).1) (fun j => (A.diagram.w_notMem_circle m j).2)
    (f := f) (fun q hq => ?_) πx πy (fun _ => rfl) (fun _ => rfl) (fun k => congrFun hπy k)
    (fun k => congrFun hπx k) hja hjb hv hv' hball hball').symm
  have hcl := fun k => A.diagram.isClosed_circles k
  have hq' : q ∈ offCurves (range ∘ A.diagram.lower) (range ∘ A.diagram.upper) := hq
  filter_upwards [((isOpen_offCurves (fun k => (hcl k).1) fun k => (hcl k).2).connectedComponentIn
    ).mem_nhds (mem_connectedComponentIn hq')] with r hr
  exact hf.eq_of_mem_connectedComponentIn (fun k => (hcl k).1) (fun k => (hcl k).2) hq' hr

/-- **The set of a class is closed under classes of discs.** -/
theorem isClassClosed_spinSet [ConnectedSpace M.carrier] (hA : IsSide A.side)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier) :
    FlavourLevels.IsClassClosed A.diagram (A.spinSet s) := by
  rintro x y ⟨φ⟩
  refine ⟨fun hx => mem_spinSet_of_cls hA hx φ, fun hy => ?_⟩
  obtain ⟨t, ht, -⟩ := existsUnique_mem_spinSet hA x
  obtain rfl : t = s := (existsUnique_mem_spinSet hA y).unique (mem_spinSet_of_cls hA ht φ) hy
  exact ht

end FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Stage
