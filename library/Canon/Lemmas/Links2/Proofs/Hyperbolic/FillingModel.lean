import Canon.Lemmas.Hyperbolic.PinchedFilling.Setup
import Canon.Topology.ThreeManifold.TuraevViro.Growth

/-!
# The model of a filled hyperbolic manifold as a Dehn filling

`Hyperbolic.CompleteStructure.FillingData.Model` attaches solid tori to the part of a cusped
hyperbolic manifold below a height.  It is the official `DehnFilling` of that part along its
boundary tori.

## Main definition

* `Published2.Links.Hyperbolic.modelHomeomorph`: the homeomorphism of the two spaces, the identity
  on the part of the manifold and on the solid tori.
-/

open Hyperbolic.CompleteStructure Metric

noncomputable section

namespace Published2.Links.Hyperbolic

variable {X : Type*} [TopologicalSpace X] {S : _root_.Hyperbolic.CompleteStructure X} {ι : Type}
  (D : S.FillingData ι)

/-- The boundary tori along which the solid tori are attached, parametrised so that the circles in
the second factor bound discs. -/
def boundaryTorus (i : ι) : C(Circle × Circle, D.core 2) where
  toFun p := D.seamCore (i, p.swap)
  continuous_toFun := Continuous.subtype_mk ((D.chart i).isClosedEmbedding.continuous.comp
    (continuous_snd.prodMk (continuous_fst.prodMk continuous_const))) _

variable [TopologicalSpace ι] [DiscreteTopology ι]

/-- **The model of a filled manifold is a Dehn filling.**  For every family of cusps, indexed by a
discrete space, the model of the filled manifold is the official Dehn filling of the part of the
manifold below the height two along its boundary tori. -/
def modelHomeomorph : D.Model ≃ₜ DehnFilling (boundaryTorus D) where
  toFun := GluedSpace.desc (DehnFilling.ofSpace _)
    (fun p => DehnFilling.ofSolidTorus _ p.1 p.2.swap)
    fun p => (Quot.sound ⟨p.1, p.2.2, p.2.1, rfl, rfl⟩ : _ = _).symm
  invFun := Quot.lift (Sum.elim (GluedSpace.inl _ _) fun p => GluedSpace.inr _ _ (p.1, p.2.swap))
    (by
      rintro _ _ ⟨i, z, u, rfl, rfl⟩
      exact (GluedSpace.inl_seam (a := D.seamCore) (i, u, z)).symm)
  left_inv x := by
    obtain ⟨x | ⟨i, p⟩, rfl⟩ := GluedSpace.mk_surjective x <;> rfl
  right_inv := by rintro ⟨x | ⟨i, p⟩⟩ <;> rfl
  continuous_toFun := GluedSpace.continuous_desc _ (continuous_quot_mk.comp continuous_inl)
    (continuous_prod_of_discrete_left.2 fun i => continuous_quot_mk.comp
      (continuous_inr.comp ((continuous_sigmaMk (i := i)).comp continuous_swap)))
  continuous_invFun := continuous_quot_lift _ (continuous_sumElim.2
    ⟨GluedSpace.continuous_inl, continuous_sigma fun _ =>
      GluedSpace.continuous_inr.comp (continuous_const.prodMk continuous_swap)⟩)

/-- The homeomorphism is the identity on the part of the manifold. -/
theorem modelHomeomorph_inl (x : D.core 2) :
    modelHomeomorph D (GluedSpace.inl _ _ x) = DehnFilling.ofSpace _ x :=
  rfl

/-- The homeomorphism is the identity on the solid tori, up to the order of the factors. -/
theorem modelHomeomorph_inr (i : ι) (p : closedBall (0 : ℂ) 1 × Circle) :
    modelHomeomorph D (GluedSpace.inr _ _ (i, p)) = DehnFilling.ofSolidTorus _ i p.swap :=
  rfl

end Published2.Links.Hyperbolic
