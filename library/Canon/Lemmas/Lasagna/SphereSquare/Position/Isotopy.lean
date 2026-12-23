/-
Labelled fillings moved by ambient isotopies.
-/
import Canon.Lasagna.HomologyClass
import Canon.Lemmas.Lasagna.Transport.SkeinModule
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Manifold.SphereIsometry

/-!
# Moving a filling by an ambient isotopy

An ambient isotopy that fixes the boundary carries a labelled filling without boundary link to
one with the same class and the same bidegree.  This is the step that every general position
argument for skein lasagna modules repeats.

## Main results

* `Lasagna.LabelledFilling.isotopyPush`: the moved filling.
* `Lasagna.SkeinModule.mk_isotopyPush`: it has the same class.
-/

open scoped Manifold ContDiff Topology
open Set Metric Bundle

noncomputable section

namespace Lasagna

universe u v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type u} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}
  {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N}

omit [FiniteDimensional ℝ E] in
/-- Every map carries the empty link to the empty link. -/
theorem OrientedFramedLink.empty_isMappedTo (f : W → W) :
    (OrientedFramedLink.empty I W).IsMappedTo f (OrientedFramedLink.empty I W) :=
  ⟨by simp [OrientedFramedLink.empty], by simp [OrientedFramedLink.empty]⟩

/-- A smooth family of diffeomorphisms of `W` which starts at the identity and fixes the
boundary. -/
structure IsFixingIsotopy (ψ : ℝ → W ≃ₘ^∞⟮I, I⟯ W) : Prop where
  /-- The family is smooth in the time and the point together. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × W => ψ q.1 q.2
  /-- It starts at the identity. -/
  apply_zero : ∀ x, ψ 0 x = x
  /-- It fixes the boundary. -/
  apply_boundary : ∀ u, ∀ x ∈ I.boundary W, ψ u x = x

namespace IsFixingIsotopy

variable {ψ ψ' : ℝ → W ≃ₘ^∞⟮I, I⟯ W}

omit [T2Space W] in
/-- Every stage preserves the orientation. -/
theorem preserves (h : IsFixingIsotopy ψ) (o : Manifold.Orientation I W) (u : ℝ) :
    o.Preserves o (ψ u) :=
  o.preserves_of_diffeomorph_family ψ h.contMDiff (Diffeomorph.ext h.apply_zero) u

omit [FiniteDimensional ℝ E] [IsManifold I ∞ W] [T2Space W] in
/-- Two isotopies run one after the other. -/
theorem trans (h : IsFixingIsotopy ψ) (h' : IsFixingIsotopy ψ') :
    IsFixingIsotopy fun u => (ψ u).trans (ψ' u) :=
  ⟨h'.contMDiff.comp (contMDiff_fst.prodMk h.contMDiff),
    fun x => by simp [h.apply_zero, h'.apply_zero],
    fun u x hx => by simp [h.apply_boundary u x hx, h'.apply_boundary u x hx]⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ W] [T2Space W] in
/-- An isotopy run along a smooth change of time which starts at `0`. -/
theorem reparam (h : IsFixingIsotopy ψ) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha0 : a 0 = 0) :
    IsFixingIsotopy fun u => ψ (a u) :=
  ⟨h.contMDiff.comp ((ha.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
    fun x => by simp [ha0, h.apply_zero], fun u => h.apply_boundary _⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ W] [T2Space W] in
/-- The constant isotopy. -/
theorem refl : IsFixingIsotopy fun _ : ℝ => Diffeomorph.refl I W ∞ :=
  ⟨contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl⟩

end IsFixingIsotopy

variable {ψ : ℝ → W ≃ₘ^∞⟮I, I⟯ W}

/-- The labelled filling moved by the end of an isotopy, with the same links and labels. -/
def LabelledFilling.isotopyPush (F : LabelledFilling A o (OrientedFramedLink.empty I W))
    (h : IsFixingIsotopy ψ) : LabelledFilling A o (OrientedFramedLink.empty I W) :=
  F.push (ψ 1) (h.preserves o 1) (OrientedFramedLink.empty_isMappedTo _)

/-- Moving a filling does not change its bidegree. -/
theorem LabelledFilling.degree_isotopyPush
    (F : LabelledFilling A o (OrientedFramedLink.empty I W)) (h : IsFixingIsotopy ψ) :
    (F.isotopyPush h).degree = F.degree :=
  LabelledFilling.degree_push (ψ 1) _ _ F

/-- **A moved filling has the same class.** -/
theorem SkeinModule.mk_isotopyPush (F : LabelledFilling A o (OrientedFramedLink.empty I W))
    (h : IsFixingIsotopy ψ) :
    SkeinModule.mk (F.isotopyPush h) = SkeinModule.mk F := by
  symm
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inl (Or.inr ?_)))
  have hid : ∀ i, (F.link i).IsMappedTo
      (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) (F.link i) :=
    fun i => by simp [OrientedFramedLink.IsMappedTo, Diffeomorph.coe_refl, tangentMap_id]
  refine ⟨F, F.isotopyPush h, ψ, Equiv.refl _, fun _ => Diffeomorph.refl _ _ ∞, h.contMDiff,
    h.apply_zero, h.apply_boundary,
    ⟨rfl, rfl, rfl, fun i => (Ball.image_push (ψ 1) (h.preserves o 1) (F.filling.ball i)).symm,
      fun i p => rfl,
      fun _ => Manifold.Orientation.preserves_diffeomorph_refl _, hid⟩, fun i => ?_,
    by erw [koszulSign_refl, Units.val_one, one_smul]⟩
  exact congrArg _ (A.transport_refl' _ _ _ _ _).symm

end Lasagna

end
