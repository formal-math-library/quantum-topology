import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteClasses
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartPointArrows
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ChartCoverEdges
import Canon.Lemmas.InfinityCat.FibreTransports

/-!
# Maps of points to points over discrete algebras

In a left fibration over animated algebras, let `z` be a point over a discrete algebra. The maps
to `z` out of the end of a map are given by the maps out of its start and the map on `π₀`: a map
exists over every compatible map of the base, and two of them with one composite and one map on
`π₀` are equal, as a space of maps to a discrete algebra has no loops.

## Main results

* `LanglandsSpectral.exists_comp_eq_of_edge`: existence;
* `LanglandsSpectral.eq_of_comp_eq_of_piZero`: uniqueness.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry
open SSet.Truncated.HomotopyCategory (homMk)
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

section Existence

variable {X B : SSet.{u}} [Quasicategory X] [Quasicategory B] {p : X ⟶ B}

/-- An edge over a composite factors through an edge over its first part. -/
theorem exists_comp_eq_of_edge (hp : leftFibrations p) {x y z : X _⦋0⦌} (e : Edge x y)
    (f : Edge x z) (β : Edge (p.app _ y) (p.app _ z))
    (h : edgeClass (e.map p) ≫ edgeClass β = edgeClass (f.map p)) :
    ∃ t : Edge y z, edgeClass e ≫ edgeClass t = edgeClass f ∧ p.app _ t.edge = β.edge := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (e.map p) β (f.map p)).2 h
  obtain ⟨τ, h₂, h₁, hτ⟩ := hp.exists_triangle e.edge f.edge s.simplex
    (e.src_eq.trans f.src_eq.symm) s.d₂ s.d₁
  let t : Edge y z := Edge.mk (X.δ 0 τ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (X.δ 0) h₂).trans e.tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (X.δ 0) h₁).trans f.tgt_eq))
  refine ⟨t, (TwoCells.nonempty_compStruct_iff e t f).1 ⟨Edge.CompStruct.mk τ h₂ rfl h₁⟩, ?_⟩
  show p.app _ (X.δ 0 τ) = β.edge
  rw [δ_naturality_apply, hτ, s.d₀]

end Existence

variable {k : Type u} [CommRing k] {X : SSet.{u + 1}} [Quasicategory X]
  {q : X ⟶ animatedAlgebras k} (hq : leftFibrations q)

include hq

/-- **A loop over a discrete algebra fixing a map is trivial.** -/
theorem edgeClass_eq_id_of_comp_eq {x z : X _⦋0⦌} {R : CommAlgCat.{u} k}
    (hz : q.app _ z = discreteVertex R) (f : Edge x z) (w : Edge z z)
    (hw : q.app _ w.edge = (animatedAlgebras k).σ 0 (q.app _ z))
    (h : edgeClass f ≫ edgeClass w = edgeClass f) : edgeClass w = 𝟙 _ := by
  obtain ⟨hA, hN, ⟨adj⟩⟩ := exists_adjunction_piZero (k := k)
  have := animatedAlgebras.quasicategory k
  let s := altSlice.forget (SSet.const x : Δ[0] ⟶ X)
  obtain ⟨v, hv, hve⟩ := exists_slicePointEdge_eq f
  subst hv
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff (slicePointEdge v) w (slicePointEdge v)).2 (by
    rw [show slicePointEdge v = f from Edge.ext hve]
    exact h)
  obtain ⟨l, hl⟩ := exists_edge_of_compStruct_slicePointEdge t
  have hl' : (s ≫ q).app _ l.edge = (animatedAlgebras k).σ 0
      ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)) := by
    show q.app _ (s.app _ l.edge) = _
    rw [hl, hw, hz]
  have hid : (s ≫ q).app _ (Edge.id v).edge = (animatedAlgebras k).σ 0
      ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)) := by
    rw [Edge.id_edge, σ_naturality_apply (s ≫ q)]
    exact congrArg _ hz
  obtain ⟨c⟩ := adj.nonempty_compStruct_of_vertical (q := s ≫ q)
    ((altSlice.leftFibrations_forget _).comp hq) (HomInitial.isStronglyInitial_identity x)
    l (Edge.id v) (b := nerveEquiv.symm R) hz hz hl' hid
  have h₂ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨c.map s⟩
  rw [Edge.map_id, show l.map s = w from Edge.ext hl] at h₂
  exact ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (SSet.Truncated.HomotopyCategory.homMk_id
    (V := (truncation 2).obj X) _).symm)).trans (h₂.trans
        (SSet.Truncated.HomotopyCategory.homMk_id _))

/-- **Maps to a point over a discrete algebra** with one composite after a map and one map on
`π₀` are equal. -/
theorem eq_of_comp_eq_of_piZero_discrete {x y z : X _⦋0⦌} {R : CommAlgCat.{u} k}
    (hz : q.app _ z = discreteVertex R) (g : hoObj x ⟶ hoObj y) (r r' : hoObj y ⟶ hoObj z)
    (h : g ≫ r = g ≫ r')
    (hπ : (pointRingFunctor (animatedAlgebras.piZero k) q).map r =
      (pointRingFunctor (animatedAlgebras.piZero k) q).map r') : r = r' := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq r
  obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq r'
  rw [pointRingFunctor_map_homMk, pointRingFunctor_map_homMk] at hπ
  have key : ∀ {P : (animatedAlgebras k) _⦋0⦌} (_ : P = discreteVertex R)
      (a b : Edge (q.app _ y) P),
      edgeMap (animatedAlgebras.piZero k) a = edgeMap (animatedAlgebras.piZero k) b →
        edgeClass a = edgeClass b := by
    intro P hP a b hab
    subst hP
    exact edgeClass_eq_of_edgeMap_piZero_eq a b hab
  have hclass : edgeClass (e.map q) = edgeClass (e'.map q) :=
    key hz (e.map q) (e'.map q) hπ
  obtain ⟨w, hw, hwq⟩ := exists_comp_eq_of_edge hq e e' (Edge.id (q.app _ z))
    ((congrArg (_ ≫ ·) (SSet.Truncated.HomotopyCategory.homMk_id (V :=
        (truncation 2).obj (animatedAlgebras k))
      _)).trans ((Category.comp_id _).trans hclass))
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq (g ≫ homMk e.toTruncated)
  have hfw : edgeClass f ≫ edgeClass w = edgeClass f := by
    exact (congrArg (· ≫ edgeClass w) hf).trans ((Category.assoc _ _ _).trans
      ((congrArg (g ≫ ·) hw).trans (h.symm.trans hf.symm)))
  have hwid := edgeClass_eq_id_of_comp_eq hq hz f w (hwq.trans (Edge.id_edge _)) hfw
  exact ((congrArg (edgeClass e ≫ ·) hwid).trans (Category.comp_id _)).symm.trans hw

/-- The same when the algebra under the target is isomorphic to a discrete one. -/
theorem eq_of_comp_eq_of_piZero {x y z : X _⦋0⦌} {R : CommAlgCat.{u} k}
    (j : Edge (q.app _ z) (discreteVertex R)) (hj : IsInvertibleEdge j)
    (g : hoObj x ⟶ hoObj y) (r r' : hoObj y ⟶ hoObj z) (h : g ≫ r = g ≫ r')
    (hπ : (pointRingFunctor (animatedAlgebras.piZero k) q).map r =
      (pointRingFunctor (animatedAlgebras.piZero k) q).map r') : r = r' := by
  obtain ⟨z', c, hz', hc⟩ := hq.exists_edge_lift z j
  have hiso : IsIso (edgeClass c) := (SSet.isInvertibleEdge_iff_isIso_homMk c).1
    (hq.isInvertibleEdge_of_map (by
      rw [hc]
      exact (InfinityCat.isInvertibleEdge_iff_edge j).1 hj))
  refine (cancel_mono (edgeClass c)).1 (eq_of_comp_eq_of_piZero_discrete hq hz' g _ _ ?_ ?_)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ edgeClass c) h).trans
      (Category.assoc _ _ _))
  · exact ((pointRingFunctor _ q).map_comp r (edgeClass c)).trans
      ((congrArg (· ≫ (pointRingFunctor _ q).map (edgeClass c)) hπ).trans
        ((pointRingFunctor _ q).map_comp r' (edgeClass c)).symm)

end LanglandsSpectral

end
