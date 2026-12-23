/-
The space glued from a 3-manifold and solid tori is a Dehn filling.
-/
import Canon.Lemmas.Topology.GluedSpace
import Canon.Published2.DehnFilling
import Canon.Topology.ThreeManifold.TuraevViro.Growth

/-!
# The glued space of a Dehn filling

`DehnFilling b` is the quotient space of a space and of solid tori that are attached along maps `b`
of their boundaries. If the space is a 3-manifold and the maps parametrise different components of
its boundary, then the inclusions of the pieces exhibit the quotient as a Dehn filling.

## Main statements

* `Published2.DehnFilling.isDehnFillingGluing_ofSpace`
* `Published2.DehnFilling.isFillingBy_ofSpace`
-/

open Function Metric Set Topology

noncomputable section

namespace Published2.DehnFilling

variable {S ι : Type*} [TopologicalSpace S]

/-- The boundary points of the solid tori, as points of the solid tori. -/
def boundaryPoint (p : Σ _ : ι, Circle × Circle) : Σ _ : ι, Circle × closedBall (0 : ℂ) 1 :=
  ⟨p.1, p.2.1, ⟨p.2.2, mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩⟩

/-- The Dehn filling is glued from the two pieces along the boundary of the solid tori. -/
def gluedHomeomorph (b : ι → C(Circle × Circle, S)) :
    GluedSpace (fun p : Σ _ : ι, Circle × Circle => b p.1 p.2) boundaryPoint ≃ₜ
      _root_.DehnFilling b where
  toFun := GluedSpace.desc (_root_.DehnFilling.ofSpace b)
    (fun p => _root_.DehnFilling.ofSolidTorus b p.1 p.2)
    fun p => (Quot.sound ⟨p.1, p.2.1, p.2.2, rfl, rfl⟩ : _ = _).symm
  invFun := Quot.lift (Sum.elim (GluedSpace.inl _ _) (GluedSpace.inr _ _)) (by
    rintro _ _ ⟨i, z, u, rfl, rfl⟩
    exact (GluedSpace.inl_seam (a := fun p : Σ _ : ι, Circle × Circle => b p.1 p.2)
      ⟨i, z, u⟩).symm)
  left_inv x := by obtain ⟨x | p, rfl⟩ := GluedSpace.mk_surjective x <;> rfl
  right_inv := by rintro ⟨x | p⟩ <;> rfl
  continuous_toFun := GluedSpace.continuous_desc _ (continuous_quot_mk.comp continuous_inl)
    (continuous_quot_mk.comp continuous_inr)
  continuous_invFun := continuous_quot_lift _
    (continuous_sumElim.2 ⟨GluedSpace.continuous_inl, GluedSpace.continuous_inr⟩)

/-- **The solid tori are attached along the given tori**: for a Hausdorff space `S` the inclusions
of `S` and of the solid tori embed them as closed subsets of `DehnFilling b`, which meet in the tori
that the maps `b i` parametrise. -/
theorem isDehnFillingGluing_ofSpace [Finite ι] [T2Space S] {b : ι → C(Circle × Circle, S)}
    (hb : Injective fun p : Σ _ : ι, Circle × Circle => b p.1 p.2) :
    Manifold3.IsDehnFillingGluing (_root_.DehnFilling.ofSpace b)
      (fun i p => _root_.DehnFilling.ofSolidTorus b i p.swap) (fun i => range (b i))
      fun i u => b i (1, u) := by
  have hc : IsClosedEmbedding fun p : Σ _ : ι, Circle × Circle => b p.1 p.2 :=
    (continuous_sigma fun i => (b i).continuous).isClosedEmbedding hb
  have hi : Injective (boundaryPoint (ι := ι)) := by
    rintro ⟨i, z, u⟩ ⟨i', z', u'⟩ h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl : z = z' := congrArg Prod.fst (eq_of_heq h)
    obtain rfl : u = u' := Circle.ext
      (congrArg (fun v : Circle × closedBall (0 : ℂ) 1 => (v.2 : ℂ)) (eq_of_heq h))
    rfl
  have hc' : IsClosedEmbedding (boundaryPoint (ι := ι)) :=
    Continuous.isClosedEmbedding (continuous_sigma fun i => continuous_sigmaMk.comp
      (continuous_fst.prodMk (by fun_prop))) hi
  have hl : IsClosedEmbedding (_root_.DehnFilling.ofSpace b) :=
    (gluedHomeomorph b).isClosedEmbedding.comp (GluedSpace.isClosedEmbedding_inl hc hc')
  have hr : IsClosedEmbedding fun p : Σ _ : ι, Circle × closedBall (0 : ℂ) 1 =>
      _root_.DehnFilling.ofSolidTorus b p.1 p.2 :=
    (gluedHomeomorph b).isClosedEmbedding.comp (GluedSpace.isClosedEmbedding_inr hc hc')
  have he (i : ι) (z u : Circle) : _root_.DehnFilling.ofSpace b (b i (z, u)) =
      _root_.DehnFilling.ofSolidTorus b i (boundaryPoint ⟨i, z, u⟩).2 :=
    (Quot.sound ⟨i, z, u, rfl, rfl⟩ : _ = _).symm
  have hq {x : S} {i : ι} {p : Circle × closedBall (0 : ℂ) 1} (h : _root_.DehnFilling.ofSpace b x =
      _root_.DehnFilling.ofSolidTorus b i p) :
      ∃ z u : Circle, x = b i (z, u) ∧ p = (boundaryPoint ⟨i, z, u⟩).2 := by
    obtain ⟨⟨i', z, u⟩, rfl, h'⟩ := (GluedSpace.inl_eq_inr_iff hb hi).1
      ((gluedHomeomorph b).injective (a₁ := .inl _ _ x) (a₂ := .inr _ _ ⟨i, p⟩) h)
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h'
    exact ⟨z, u, rfl, eq_of_heq h'⟩
  refine ⟨hl, fun i => hr.comp ((IsClosedEmbedding.sigmaMk (i := i)).comp
    (Homeomorph.prodComm _ _).isClosedEmbedding), fun i k hik => ?_, ?_, fun i => ?_, fun i => ?_,
    fun i u => (he i 1 u).symm⟩
  · rw [disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, h⟩
    exact hik (Sigma.mk.inj_iff.1 (hr.injective (a₁ := ⟨k, q.swap⟩) (a₂ := ⟨i, p.swap⟩) h)).1.symm
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨x | ⟨i, p⟩, rfl⟩ := Quot.exists_rep x
    · exact .inl ⟨x, rfl⟩
    · exact .inr (mem_iUnion.2 ⟨i, p.swap, rfl⟩)
  · ext x
    constructor
    · rintro ⟨⟨x, rfl⟩, p, h⟩
      obtain ⟨z, u, rfl, -⟩ := hq h.symm
      exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨z, u⟩, rfl⟩, rfl⟩
      exact ⟨⟨_, rfl⟩, (boundaryPoint ⟨i, z, u⟩).2.swap, (he i z u).symm⟩
  · ext x
    constructor
    · rintro ⟨⟨v, z⟩, hv, rfl⟩
      exact ⟨_, ⟨(z, ⟨v, mem_sphere_zero_iff_norm.2 hv⟩), rfl⟩, he i z _⟩
    · rintro ⟨_, ⟨⟨z, u⟩, rfl⟩, rfl⟩
      exact ⟨(boundaryPoint ⟨i, z, u⟩).2.swap, Circle.norm_coe u, (he i z u).symm⟩

/-- **The glued space is a Dehn filling**: if `S` is a 3-manifold and the maps `b i` parametrise
different components of its boundary, then the inclusions of `S` and of the solid tori exhibit
`DehnFilling b` as the filling of `S` along the curves `u ↦ b i (1, u)`. -/
theorem isFillingBy_ofSpace [Finite ι] {b : ι → C(Circle × Circle, S)}
    (hS : TopManifold.IsTopologicalManifold 3 S)
    (hb : Injective fun p : Σ _ : ι, Circle × Circle => b p.1 p.2)
    (hT : ∀ i, ∃ x ∈ TopManifold.boundary 3 S,
      range (b i) = connectedComponentIn (TopManifold.boundary 3 S) x) :
    IsFillingBy (fun i => range (b i)) (fun i u => b i (1, u)) (_root_.DehnFilling.ofSpace b)
      fun i p => _root_.DehnFilling.ofSolidTorus b i p.swap :=
  have := hS.2.1
  ⟨hS, hT, isDehnFillingGluing_ofSpace hb⟩

end Published2.DehnFilling
