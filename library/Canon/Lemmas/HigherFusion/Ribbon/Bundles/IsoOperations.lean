import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Maps

/-!
# Operations on isomorphisms of families of manifolds with walls

Isomorphisms of families of manifolds with walls compose, restrict to parts of the parameters and to
open parts of the manifolds, and pull back along smooth maps of the parameters.

## Main definitions

* `HigherFusion.FramedFamily.Iso.trans`, `HigherFusion.FramedFamily.Iso.mono`
* `HigherFusion.FramedFamily.Iso.pull`, `HigherFusion.FramedFamily.Iso.inter`
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.FramedFamily.Iso

variable {Q R : ParameterSpace} {W W' W'' : FramedFamily Q} {C D : Set Q.Point}

/-- The inverse of an isomorphism. -/
def symm (e : W.Iso W' C) : W'.Iso W C where
  hom := e.inv
  homFrame := e.invFrame
  inv := e.hom
  invFrame := e.homFrame
  isFramedMap_hom := e.isFramedMap_inv
  isFramedMap_inv := e.isFramedMap_hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

/-- The map of a composite. -/
def transHom (e : W.Iso W' C) (e' : W'.Iso W'' C) : Q.Points W.dim → Fin W''.dim → ℝ :=
  {w ∈ W.space | w.2 ∈ C}.indicator fun w => e'.hom (e.hom w, w.2)

/-- The homotopy of frames of a composite. -/
def transFrame (e : W.Iso W' C) (e' : W'.Iso W'' C) :
    Q.Points W.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ :=
  {w ∈ W.space | w.2 ∈ C}.indicator fun w t => e'.homFrame (e.hom w, w.2) t * e.homFrame w t

/-- The map and the frames of a composite. -/
theorem transHom_eq (e : W.Iso W' C) (e' : W'.Iso W'' C) {w : Q.Points W.dim} (hw : w ∈ W.space)
    (hC : w.2 ∈ C) : transHom e e' w = e'.hom (e.hom w, w.2) ∧
      ∀ t, transFrame e e' w t = e'.homFrame (e.hom w, w.2) t * e.homFrame w t :=
  have h : w ∈ {w ∈ W.space | w.2 ∈ C} := ⟨hw, hC⟩
  ⟨indicator_of_mem h _, congrFun (indicator_of_mem h _)⟩

/-- The composite with the composite of the inverses is the identity. -/
theorem transHom_symm (e : W.Iso W' C) (e' : W'.Iso W'' C) {w : Q.Points W.dim}
    (hw : w ∈ W.space) (hC : w.2 ∈ C) :
    transHom e'.symm e.symm (transHom e e' w, w.2) = w.1 ∧
      ∀ t, transFrame e'.symm e.symm (transHom e e' w, w.2) t * transFrame e e' w t = 1 := by
  have h₁ : (e.hom w, w.2) ∈ W'.space := e.isFramedMap_hom.mapsTo w hw hC
  have h₂ : (e'.hom (e.hom w, w.2), w.2) ∈ W''.space := e'.isFramedMap_hom.mapsTo _ h₁ hC
  have h₃ : e'.inv (e'.hom (e.hom w, w.2), w.2) = e.hom w := (e'.hom_inv _ h₁ hC).1
  have h₄ := transHom_eq e'.symm e.symm h₂ hC
  rw [(transHom_eq e e' hw hC).1]
  refine ⟨h₄.1.trans ((congrArg (fun y => e.inv (y, w.2)) h₃).trans (e.hom_inv w hw hC).1),
    fun t => ?_⟩
  rw [(transHom_eq e e' hw hC).2, h₄.2, mul_assoc, ← mul_assoc (e'.symm.homFrame _ t)]
  exact (congrArg₂ (fun A y => e.invFrame (y, w.2) t * (A * e.homFrame w t))
    ((e'.hom_inv _ h₁ hC).2 t) h₃).trans ((congrArg _ (one_mul _)).trans ((e.hom_inv w hw hC).2 t))

/-- The composite of two isomorphisms. -/
def trans (e : W.Iso W' C) (e' : W'.Iso W'' C) (hW : W.wall ⊆ W.space)
    (hW'' : W''.wall ⊆ W''.space) : W.Iso W'' C where
  hom := transHom e e'
  homFrame := transFrame e e'
  inv := transHom e'.symm e.symm
  invFrame := transFrame e'.symm e.symm
  isFramedMap_hom :=
    e.isFramedMap_hom.comp e'.isFramedMap_hom Q.contDiff_vec_retract (mapsTo_id C) hW
  isFramedMap_inv :=
    e'.isFramedMap_inv.comp e.isFramedMap_inv Q.contDiff_vec_retract (mapsTo_id C) hW''
  hom_inv _ hw hC := transHom_symm e e' hw hC
  inv_hom _ hw hC := transHom_symm e'.symm e.symm hw hC

/-- The restriction of an isomorphism to a part of the parameters. -/
def mono (e : W.Iso W' C) (h : D ⊆ C) (hW : W.wall ⊆ W.space) (hW' : W'.wall ⊆ W'.space) :
    W.Iso W' D where
  hom := {w ∈ W.space | w.2 ∈ D}.indicator e.hom
  homFrame := {w ∈ W.space | w.2 ∈ D}.indicator e.homFrame
  inv := {w ∈ W'.space | w.2 ∈ D}.indicator e.inv
  invFrame := {w ∈ W'.space | w.2 ∈ D}.indicator e.invFrame
  isFramedMap_hom := e.isFramedMap_hom.mono h hW
  isFramedMap_inv := e.isFramedMap_inv.mono h hW'
  hom_inv w hw hD := by
    have h₁ : w ∈ {w ∈ W.space | w.2 ∈ D} := ⟨hw, hD⟩
    have h₂ : (e.hom w, w.2) ∈ {w ∈ W'.space | w.2 ∈ D} :=
      ⟨e.isFramedMap_hom.mapsTo w hw (h hD), hD⟩
    simp only [indicator_of_mem h₁, indicator_of_mem h₂]
    exact e.hom_inv w hw (h hD)
  inv_hom w hw hD := by
    have h₁ : w ∈ {w ∈ W'.space | w.2 ∈ D} := ⟨hw, hD⟩
    have h₂ : (e.inv w, w.2) ∈ {w ∈ W.space | w.2 ∈ D} :=
      ⟨e.isFramedMap_inv.mapsTo w hw (h hD), hD⟩
    simp only [indicator_of_mem h₁, indicator_of_mem h₂]
    exact e.inv_hom w hw (h hD)

/-- The isomorphism over the parameters `R` given by one over `Q`. -/
def pull (e : W.Iso W' C) {q : R.Point → Q.Point} (hq : ParameterSpace.IsSmooth q)
    (hW : W.wall ⊆ W.space) (hW' : W'.wall ⊆ W'.space) :
    (W.pull q).Iso (W'.pull q) (q ⁻¹' C) where
  hom w := e.hom (w.1, q w.2)
  homFrame w := e.homFrame (w.1, q w.2)
  inv w := e.inv (w.1, q w.2)
  invFrame w := e.invFrame (w.1, q w.2)
  isFramedMap_hom := e.isFramedMap_hom.pull hq (fun _ _ => rfl) hW
  isFramedMap_inv := e.isFramedMap_inv.pull hq (fun _ _ => rfl) hW'
  hom_inv w hw hC := e.hom_inv (w.1, q w.2) hw hC
  inv_hom w hw hC := e.inv_hom (w.1, q w.2) hw hC

/-- The restriction of an isomorphism to open parts that correspond to each other. -/
def inter (e : W.Iso W' univ) {S : Set (Q.Points W.dim)} {S' : Set (Q.Points W'.dim)}
    (hS : ∀ w ∈ W.space ∩ S, ∀ᶠ z in 𝓝[W.space] w, z ∈ S ↔ z.2 ∈ D)
    (h : ∀ w ∈ W'.space, w ∈ S' ↔ (e.inv w, w.2) ∈ S) (hW : W.wall ⊆ W.space)
    (hW' : W'.wall ⊆ W'.space) : (W.inter S).Iso (W'.inter S') univ :=
  have hm : ∀ w ∈ W'.space, (e.inv w, w.2) ∈ W.space := fun w hw =>
    e.isFramedMap_inv.mapsTo w hw (mem_univ _)
  have hS' : ∀ w ∈ W'.space ∩ S', ∀ᶠ z in 𝓝[W'.space] w, z ∈ S' ↔ z.2 ∈ D := by
    intro w hw
    have hc := (e.isFramedMap_inv.continuousOn_map.prodMk continuous_snd.continuousOn).mono
      (s := {w ∈ W'.space | w.2 ∈ univ}) (t := W'.space) fun w hw => ⟨hw, mem_univ _⟩
    filter_upwards [((hc w hw.1).tendsto_nhdsWithin hm).eventually
      (hS _ ⟨hm w hw.1, (h w hw.1).1 hw.2⟩), self_mem_nhdsWithin] with z hz hzW
    exact (h z hzW).trans hz
  have h' : ∀ w ∈ W.space, w ∈ S ↔ (e.hom w, w.2) ∈ S' := fun w hw => by
    have hw' : ((e.inv (e.hom w, w.2), w.2) : Q.Points W.dim) = w :=
      Prod.ext (e.hom_inv w hw (mem_univ _)).1 rfl
    exact ((h _ (e.isFramedMap_hom.mapsTo w hw (mem_univ _))).trans
      (congrArg (· ∈ S) hw').to_iff).symm
  { hom := S.indicator e.hom
    homFrame := S.indicator e.homFrame
    inv := S'.indicator e.inv
    invFrame := S'.indicator e.invFrame
    isFramedMap_hom := e.isFramedMap_hom.inter hS hS' (fun w hw _ => h' w hw) hW hW'
    isFramedMap_inv := e.isFramedMap_inv.inter hS' hS (fun w hw _ => h w hw) hW' hW
    hom_inv w hw hC := by
      simp only [indicator_of_mem hw.2, indicator_of_mem ((h' w hw.1).1 hw.2)]
      exact e.hom_inv w hw.1 hC
    inv_hom w hw hC := by
      simp only [indicator_of_mem hw.2, indicator_of_mem ((h w hw.1).1 hw.2)]
      exact e.inv_hom w hw.1 hC }

end HigherFusion.FramedFamily.Iso

end
