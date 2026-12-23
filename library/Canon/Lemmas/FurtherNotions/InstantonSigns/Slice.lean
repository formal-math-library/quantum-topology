/-
Tame auxiliary data of a link with an arc, read over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Clocks
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Bundle
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Involutive
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Detects
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TangentPath
import Canon.Lemmas.FurtherProofs.SingularForms.Part
import Canon.Lemmas.FurtherProofs.SingularForms.RegularSlice
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.SliceTerm
import Canon.Lemmas.FurtherProofs.SingularForms.UnitField
import Canon.Lemmas.FurtherProofs.SingularForms.Variation

/-!
# Tame auxiliary data over an orbifold

The three-sphere with a metric which has cone angle `π` along a link is an orbifold.  A tame
perturbation of singular connections is the function of a smooth slice term over it, and a vector
field tangent to the link gives a one-form of length one.  So the Floer complex of a link with an
arc can be studied over this orbifold.

## Main definition

* `FurtherNotions.InstantonSigns.IsRead`: the data of the Floer complex, read over an orbifold.

## Main result

* `FurtherNotions.InstantonSigns.exists_isRead`: **tame auxiliary data** are read over an orbifold.
-/

open scoped Manifold Quaternion
open SingularInstanton FurtherProofs.Orbifold

noncomputable section

namespace FurtherNotions.InstantonSigns

/-- The metric `G`, the function `f` of the connections near `A₀` and the vector field `w` over the
part `V` of the three-sphere, read over the orbifold `N`: the function is that of the perturbation
of `N`, and the field is the opposite of the one-form `v`, which a path joins to a smooth one. -/
structure IsRead (V : Set ℍ[ℝ]) (G : Gram) (A₀ : Form) (f : Form → ℝ) (w : Fin 3 → ℍ[ℝ] → ℝ)
    (N : SliceDatum (𝓡 3)) (R : Gram) (r : N.Slice → ℍ[ℝ]) (v : N.UnitForm) : Prop where
  compactSpace : CompactSpace (OrbifoldSpace.Cover (𝓡 3) N.Slice)
  connectedSpace : ConnectedSpace N.Slice
  isSphere : IsSphere V G A₀ R N.bundle r
  isTermOf : IsTermOf V R r G A₀ f N.term
  isSmoothTerm : N.term.IsSmoothTerm
  isRegular : N.term.IsRegular
  smoothOn_field (a : Fin 3) : SmoothOn (w a) V
  toFun_eq (x : N.Slice) : r x ∈ V → v.toFun x = -readField G R r w x
  exists_path : ∃ u : Set.Icc (0 : ℝ) 1 → N.UnitForm, (u ⟨0, by simp⟩).IsSmooth ∧
    u ⟨1, by simp⟩ = v ∧ Continuous (fun s => (u s).product) ∧
      Continuous fun s => (u s).jetStructure
  /-- Functions tell the critical connections apart. -/
  exists_isClock (s : N.CriticalClass) : ∃ S : SliceTerm N.bundle, S.IsSmoothTerm ∧ N.IsClock S s
  /-- Countably many functions detect the coclosed one-forms. -/
  exists_detects : ∃ 𝓣 : Set (SliceTerm N.bundle),
    𝓣.Countable ∧ (∀ S ∈ 𝓣, S.IsSmoothTerm) ∧ SliceTerm.Detects 𝓣

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A₀ : Form}

/-- **Tame auxiliary data** are read over the orbifold of the link with the arc, which does not
depend on the vector field. -/
theorem exists_isRead {a : AuxData Γ A₀}
    (ha : IsTame Γ.complement a.metric A₀ a.perturbation) :
    ∃ N R r, N.bundle.Presents Γ ∧ ∀ J : TangentField Γ.link, ∃ v,
      IsRead Γ.complement a.metric A₀ a.perturbation (unitField a.metric J.toFun) N R r v := by
  obtain ⟨hβ, -, hG, -, -, hA, -⟩ := a.isAdmissible
  obtain ⟨ζ, T, F, R, hζ, h⟩ := hG.exists_isSphere hA
  let _ : MeasurableSpace (ConeSphere ζ) := borel _
  have : BorelSpace (ConeSphere ζ) := ⟨rfl⟩
  obtain ⟨S, hS, hf⟩ := h.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ) ha
  have hT := h.isTermOf hf
  let N : SliceDatum (𝓡 3) := { Slice := ConeSphere ζ, frame := T, bundle := F, term := S }
  have : ConnectedSpace N.Slice := inferInstanceAs (ConnectedSpace (ConeSphere ζ))
  refine ⟨N, R, fun x => x.1, h.presents hζ hA, fun J => ?_⟩
  obtain ⟨u, hu, hv, hp, -, hj⟩ := SliceDatum.exists_unitForm_readField (N := N) (j := .refl _) hζ
    (fun _ => ⟨.refl _, contMDiffOn_id, contMDiffOn_id, Set.mem_univ _, rfl,
      fun _ => Set.mem_univ _, fun _ => rfl, fun _ => Iff.rfl⟩) h J
  obtain ⟨U, o, e, -, he⟩ := h.exists_isPart fun y => mem_regular_coneSphere hζ
  have hN : N.term.IsRegular := h.isRegular hT fun β hβ' => (hβ β hβ').1
  exact ⟨_, inferInstanceAs (CompactSpace (OrbifoldSpace.Cover _ _)), this, h, hT, hS, hN,
    h.isReading.smoothOn_unitField (fun x hx => mem_sphere_zero_iff_norm.2 hx.1) J, hv,
    ⟨u, hu, rfl, hp, hj⟩, QuaternionBundle.IsPart.exists_isClock (N := N) he hN,
    he.exists_countable_detects.imp fun _ h => ⟨h.1, h.2.1, fun a ha hi b hb => h.2.2 a b ha hb hi⟩⟩

end FurtherNotions.InstantonSigns
