/-
Bundles of two model connections over a cobordism are twists of each other.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.ConjugationTwists
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.MarkedNear
import Canon.Lemmas.FurtherProofs.SingularCobordism.ManyConnections

/-!
# Twists of bundles over a cobordism

The bundles of two model connections for one surface and one sheet in `ℝ × S³` are marked by the
sheet, so they are isomorphic near each point by conjugations with unit quaternions which are
continuous off the surface and the sheet.  Hence they are twists of each other, by functions which
are smooth off the surface and the sheet.

## Main result

* `FurtherProofs.Orbifold.IsCobordism.exists_isTwist`
-/

open scoped Manifold Quaternion Topology
open Filter Set SingularInstanton
open Metric (sphere)

namespace FurtherProofs.Orbifold

open OrbifoldSpace

attribute [local instance] fact_finrank_four

/-- **Bundles of two model connections** along one surface and one sheet which are the same near `C`
are twists of each other, by functions which are smooth over the complement. -/
theorem IsCobordism.exists_isTwist {S P : Set (ℝ × ℍ[ℝ])} {G R : Gram4} {A A' : PairPath}
    {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {T T' : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
    {F : QuaternionBundle T} {F' : QuaternionBundle T'} {C : Set (ConeManifold D)}
    (hD : IsStructureOf D S G) (hP : IsSheet S P) (hA : IsSingularModelAlong S P A)
    (hA' : IsSingularModelAlong S P A') (h : IsCobordism (sliceComplement S P) G A R F
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
    (h' : IsCobordism (sliceComplement S P) G A' R F'
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
    (hF : F'.IsRelative F C) :
    ∃ (κ : Type) (s : Option κ → Set (ConeManifold D)) (v : Option κ → ConeManifold D → ℍ[ℝ]),
      C ⊆ s none ∧ F'.IsTwist F s v ∧ (∀ x, v none x = 1) ∧ ∀ k, ∀ x ∈ s k,
        toQuaternion x.2 ∈ sliceComplement S P x.1 → F.IsSmoothAt (v k) x := by
  have hw := hD.isMarking hP
  have h1 := h.isMarked hD hP hA
  obtain ⟨K, hK, -, hKC, e⟩ := hF.exists_isIdentification
  choose O hO g hxO hg hgc using fun x => h1.exists_isConjugation_near ConeManifold.isLocallyDouble
    ConeManifold.isSharp hw (h'.isMarked hD hP hA') (j := .refl _) (fun x _ => ⟨_, isLift_refl x⟩)
    (fun _ _ => .rfl) (mem_univ x)
  set V : Set (ConeManifold D) := (singularSet 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) ∪
    {q : ConeManifold D | (q.1, toQuaternion q.2) ∈ P})ᶜ
  let s (k : Option (ConeManifold D)) : Set (ConeManifold D) := k.elim Kᶜ O
  let g' (k : Option (ConeManifold D)) : ConeManifold D → ℍ[ℝ] := k.elim (fun _ => 1) g
  have hs : ∀ k, IsOpen (s k) := by
    rintro (_ | x)
    exacts [hK.isOpen_compl, hO x]
  have hg' : ∀ k, F.IsConjugation F' (.ofSet (s k) (hs k)) V (g' k) := by
    rintro (_ | x)
    · exact ⟨fun _ => norm_one, _, e.symm.isCovered, fun _ _ _ => rfl, fun _ _ _ => by simp [g']⟩
    · exact (hg x).of_eqOn (fun y hy => ⟨mem_univ y, hy⟩) fun _ _ => rfl
  have hgc' : ∀ k, ContinuousOn (g' k) (s k ∩ V) := by
    rintro (_ | x)
    exacts [continuousOn_const, ((hgc x ()).mono fun y hy => ⟨⟨hy.1, mem_univ y⟩, hy.2⟩).congr
      fun y _ => by simp [g']]
  obtain ⟨v, hv, hv1, hvg⟩ := QuaternionBundle.exists_isTwist_of_isConjugation
    ConeManifold.isLocallyDouble
    (by rw [← preimage_compl, compl_compl]; exact hw.isNonseparating)
    (fun y hy => ConeManifold.isSharp y (by
      have h2 := mt proj_mem_singularSet.2 fun h => hy (.inl h)
      push Not at h2
      exact h2))
    (fun x hx q => ((h1.isUnitLift.isUnitFrame ()).2 x hx q).congr_of_eventuallyEq
      (.of_forall fun y => by simp))
    hF.isIdentification_frame (hs := hs) (fun x => ⟨some x, hxO x⟩) e hg' (fun _ => rfl)
    fun k l => (((hgc' k).mono fun x hx => ⟨hx.1.1, hx.2⟩).inv₀ fun x _ => (hg' k).ne_zero x).mul
      ((hgc' l).mono fun x hx => ⟨hx.1.2, hx.2⟩)
  refine ⟨ConeManifold D, s, v, fun x hx => disjoint_right.1 hKC hx, hv, hv1, fun k x hxs hx => ?_⟩
  have hV {y : ConeManifold D} (hy : toQuaternion y.2 ∈ sliceComplement S P y.1) : y ∈ V := by
    simpa [V, hD.singularSet_eq] using hy.2
  have h2 : s k ∩ {y | toQuaternion y.2 ∈ sliceComplement S P y.1} ∈ 𝓝 x :=
    ((hs k).inter h.isOpen_complement).mem_nhds ⟨hxs, hx⟩
  obtain ⟨U, b, hUv, hU⟩ := hv.exists_isBundleMap k
  refine h.isSmoothAt_of_conj hx ?_ (hv.norm_eq k) fun q => ?_
  · refine ContinuousAt.congr_of_eventuallyEq ?_ (eventually_of_mem h2 fun y hy =>
      hvg k y ⟨hy.1, hV hy.2⟩)
    exact ((hgc' k).continuousAt (mem_of_superset h2 fun y hy => ⟨hy.1, hV hy.2⟩)).inv₀
      ((hg' k).ne_zero x)
  · simp only [← hUv]
    exact QuaternionBundle.IsIsoOver.isSmoothAt ⟨_, b, hU⟩ hxs (h'.isSmoothAt_const hx q).1

end FurtherProofs.Orbifold
