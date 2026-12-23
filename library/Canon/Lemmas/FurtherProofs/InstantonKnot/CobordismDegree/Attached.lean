/-
Bordisms from compact oriented cobordisms with complex lines.
-/
import Canon.Lemmas.Manifold.HalfCylinders
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.SliceSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.ProductEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.ParallelUnit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.HomotopicLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OfOrientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrientedCylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrientedPositive

/-!
# Bordisms from compact cobordisms

A compact oriented cobordism with a field of complex lines, which belongs to the given bundles over
its ends, becomes a bordism when half-cylinders are attached to it.

## Main results

* `FurtherProofs.InstantonKnot.Bordism.exists_isCompletion`: the bordism.
* `FurtherProofs.InstantonKnot.Bordism.exists_isCompletion_isUnitSection`: its bundle is unitary.
-/

open scoped Manifold ContDiff Quaternion
open Set Function Manifold Module

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

section Restrict

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {A : Type*} [TopologicalSpace A] [ChartedSpace H A]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {V : Type*} [TopologicalSpace V] [ChartedSpace H' V]

/-- An injective local diffeomorphism on an open set, as a partial homeomorphism. -/
private theorem exists_openPartialHomeomorph [Nonempty A] {e : A → V}
    (he : IsLocalDiffeomorph I J ∞ e) (hi : Injective e) {S : Set A} (hS : IsOpen S) :
    ∃ φ : OpenPartialHomeomorph A V, (∀ x, φ x = e x) ∧ φ.source = S ∧ φ.target = e '' S ∧
      ContMDiffOn I J ∞ φ φ.source ∧ ContMDiffOn J I ∞ φ.symm φ.target := by
  have hemb : Topology.IsOpenEmbedding e := .of_continuous_injective_isOpenMap
    he.isLocalHomeomorph.continuous hi he.isLocalHomeomorph.isOpenMap
  let φ := (hemb.toOpenPartialHomeomorph e).restrOpen S hS
  have hs : φ.source = S := univ_inter S
  have ht : φ.target = e '' S := by
    rw [← φ.image_source_eq_target, hs]
    rfl
  refine ⟨φ, fun _ => rfl, hs, ht, he.contMDiff.contMDiffOn, ?_⟩
  rw [ht]
  rintro _ ⟨x, -, rfl⟩
  exact (contMDiffAt_of_leftInverse_of_isLocalDiffeomorph he
    (fun x => (hemb.toOpenPartialHomeomorph e).left_inv (mem_univ x)) x).contMDiffWithinAt

end Restrict

variable {N N' : FloerSlice} {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {j : N.Space ⊕ N'.Space → W} {m : ℕ}
  {P : W → Matrix (Fin m) (Fin m) ℂ}

/-- **Compact cobordisms with complex lines are bordisms**: half-cylinders can be attached to a
compact oriented cobordism, each component of which has a boundary, and the bundle of a field of
lines over it extends to them by the given bundles. -/
theorem exists_isCompletion
    (h : IsOrientedCobordism N.marked.orientation N'.marked.orientation oW j)
    (hj : ∀ w, ∃ z, j z ∈ connectedComponent w) (hP : IsLineField (𝓡∂ 4) P)
    (hN : N.bundle.IsOfLine fun y => P (j (.inl y)))
    (hN' : N'.bundle.IsOfLine fun y => P (j (.inr y))) :
    ∃ (X : Bordism (fun _ : Unit => N) fun _ : Unit => N') (f : W → X.Space)
      (Q : X.Space → Matrix (Fin m) (Fin m) ℂ) (R : W → Matrix (Fin m) (Fin m) ℂ),
      X.IsCompletion oW j f ∧ X.bundle.IsOfLine Q ∧
        (∀ a b, ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℂ) ∞ fun w => R w a b) ∧
          ∀ w, MapsLine (R w) (P w) (Q (f w)) := by
  obtain ⟨V⟩ := h.nonempty_halfCylinders
  obtain ⟨T, hT⟩ := MetricFrame.exists_isOriented (n := 4) V.orientation
    (by rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin]) (by norm_num)
  -- the ends with collars
  obtain ⟨φ, hφ, hφs, hφt, hφd, hφd'⟩ := exists_openPartialHomeomorph
    (V.preserves_incoming.isLocalDiffeomorph V.contMDiff_incoming) V.injective_incoming
    (S := {p | p.1 < 1}) (isOpen_lt continuous_fst continuous_const)
  obtain ⟨ψ, hψ, hψs, hψt, hψd, hψd'⟩ := exists_openPartialHomeomorph
    (V.preserves_outgoing.isLocalDiffeomorph V.contMDiff_outgoing) V.injective_outgoing
    (S := {p | -1 < p.1}) (isOpen_lt continuous_const continuous_fst)
  let S : Unit ⊕ Unit → FloerSlice := Sum.elim (fun _ => N) fun _ => N'
  let e : ∀ k, OpenPartialHomeomorph (ℝ × (S k).Space) V.carrier :=
    Sum.rec (fun _ => φ) fun _ => ψ
  have he : ∀ k, (S k).frame.cylinder.IsPositive T (e k) := by
    rintro (_ | _)
    · exact N.isOriented.cylinder.isPositive hT hφd hφd' fun p _ =>
        (V.preserves_incoming p).congr_of_eventuallyEq (.of_forall fun q => (hφ q).symm)
    · exact N'.isOriented.cylinder.isPositive hT hψd hψd' fun p _ =>
        (V.preserves_outgoing p).congr_of_eventuallyEq (.of_forall fun q => (hψ q).symm)
  have hPV : IsLineField (𝓘(ℝ, ℝ).prod (𝓡 3)) fun x => P (V.collapse x) :=
    ⟨fun a b => (hP.contMDiff a b).comp V.contMDiff_collapse, fun x => hP.exists_projectsOnto _⟩
  let P' : ∀ k, ℝ × (S k).Space → Matrix (Fin m) (Fin m) ℂ :=
    Sum.rec (fun _ p => P (j (.inl p.2))) fun _ p => P (j (.inr p.2))
  have hP' : ∀ k, (S k).bundle.cylinder.IsOfLine (P' k) := by
    rintro (_ | _)
    · exact hN.cylinder
    · exact hN'.cylinder
  let C : Unit ⊕ Unit → Set V.carrier :=
    Sum.elim (fun _ => V.incoming '' {p | p.1 ≤ 0}) fun _ => V.outgoing '' {p | 0 ≤ p.1}
  have hPe : ∀ k, ∀ x ∈ (e k).source, P (V.collapse (e k x)) = P' k x := by
    rintro (_ | _) x hx
    · exact congrArg P ((congrArg V.collapse (hφ x)).trans
        (V.collapse_incoming x.1 x.2 (hφs.le hx).le))
    · exact congrArg P ((congrArg V.collapse (hψ x)).trans
        (V.collapse_outgoing x.1 x.2 (hψs.le hx).le))
  have hd : Pairwise (onFun Disjoint fun k => (e k).target) := by
    have h1 : Disjoint φ.target ψ.target := by
      rw [hφt, hψt]
      exact V.disjoint.mono (image_subset_range _ _) (image_subset_range _ _)
    rintro (_ | _) (_ | _) hne
    · exact (hne rfl).elim
    · exact h1
    · exact h1.symm
    · exact (hne rfl).elim
  obtain ⟨T₁, F, hT₁, hF, hid⟩ := hPV.exists_extension T he hd hP' (R := P')
    (fun k a b => ((hP' k).isLineField.contMDiff a b).contMDiffOn) (fun k x hx => by
      obtain ⟨s, hs⟩ := (hP' k).isLineField.exists_projectsOnto x
      exact ⟨s, s, hPe k x hx ▸ hs, hs, hs.apply_eq⟩) (C := C) (by
      rintro (_ | _)
      · exact V.isClosed_incoming 0
      · exact V.isClosed_outgoing 0) (by
      rintro (_ | _)
      · refine (image_mono fun p hp => ?_).trans hφt.ge
        exact (show p.1 ≤ 0 from hp).trans_lt one_pos
      · refine (image_mono fun p hp => ?_).trans hψt.ge
        exact neg_one_lt_zero.trans_le (show 0 ≤ p.1 from hp))
  obtain ⟨s, hs, hCs, hid₁⟩ := hid (.inl ())
  obtain ⟨s', hs', hCs', hid₂⟩ := hid (.inr ())
  have h1 : ∀ p : ℝ × N.Space, p.1 ≤ 0 → p ∈ s := fun p hp => by
    have h2 := (hCs ⟨p, hp, rfl⟩).2
    have h3 : p ∈ φ.source := hφs.ge ((show p.1 ≤ 0 from hp).trans_lt one_pos)
    rw [← hφ] at h2
    exact Eq.subst (motive := (· ∈ s)) (φ.left_inv h3) h2
  have h1' : ∀ p : ℝ × N'.Space, 0 ≤ p.1 → p ∈ s' := fun p hp => by
    have h2 := (hCs' ⟨p, hp, rfl⟩).2
    have h3 : p ∈ ψ.source := hψs.ge (neg_one_lt_zero.trans_le (show 0 ≤ p.1 from hp))
    rw [← hψ] at h2
    exact Eq.subst (motive := (· ∈ s')) (ψ.left_inv h3) h2
  have hφi (A : Set (ℝ × N.Space)) : φ '' A = V.incoming '' A := image_congr fun p _ => hφ p
  have hψi (A : Set (ℝ × N'.Space)) : ψ '' A = V.outgoing '' A := image_congr fun p _ => hψ p
  have hfar (r : ℝ) : (⋃ _ : Unit, φ '' {p | p.1 < -r}) ∪ ⋃ _ : Unit, ψ '' {p | r < p.1} =
      V.incoming '' {p | p.1 < -r} ∪ V.outgoing '' {p | r < p.1} := by
    rw [iUnion_const, iUnion_const, hφi, hψi]
  have hm : IsOpen {p : ℝ × N.Space | p.1 < 0} := isOpen_lt continuous_fst continuous_const
  have hm' : IsOpen {p : ℝ × N'.Space | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have hsub : {p : ℝ × N.Space | p.1 < 0} ⊆ (φ.restrOpen s hs).source := fun p hp =>
    ⟨hφs.ge ((show p.1 < 0 from hp).trans one_pos), h1 p (le_of_lt hp)⟩
  have hsub' : {p : ℝ × N'.Space | 0 < p.1} ⊆ (ψ.restrOpen s' hs').source := fun p hp =>
    ⟨hψs.ge (neg_one_lt_zero.trans (show 0 < p.1 from hp)), h1' p (le_of_lt hp)⟩
  let X : Bordism (fun _ : Unit => N) fun _ : Unit => N' :=
    { Space := V.carrier
      frame := T₁
      bundle := F
      incoming := fun _ => (φ.restrOpen s hs).restrOpen _ hm
      outgoing := fun _ => (ψ.restrOpen s' hs').restrOpen _ hm'
      source_incoming := fun _ => inter_eq_right.2 hsub
      source_outgoing := fun _ => inter_eq_right.2 hsub'
      agreesAlong_incoming := fun _ =>
        ⟨(hid₁.restrOpen hm).toIsIdentification.isPositive, (hid₁.restrOpen hm).isCovered⟩
      agreesAlong_outgoing := fun _ =>
        ⟨(hid₂.restrOpen hm').toIsIdentification.isPositive, (hid₂.restrOpen hm').isCovered⟩
      isClosed_incoming := fun _ => (hφi _).symm ▸ V.isClosed_incoming (-1)
      isClosed_outgoing := fun _ => (hψi _).symm ▸ V.isClosed_outgoing 1
      disjoint := fun k l hkl => by
        have h2 := hd hkl
        rcases k with _ | _ <;> rcases l with _ | _ <;>
          exact h2.mono (fun x hx => hx.1.1) fun x hx => hx.1.1
      isCompact := fun r _ => (hfar r).symm ▸ V.isCompact r
      exists_mem_target := fun x => by
        obtain ⟨y, hy, h2⟩ := V.exists_mem_end hj x
        refine ⟨y, hy, h2.imp ?_ ?_⟩
        · rintro ⟨p, hp, rfl⟩
          exact ⟨(), hφ p ▸ ((φ.restrOpen s hs).restrOpen _ hm).map_source ⟨hsub hp, hp⟩⟩
        · rintro ⟨p, hp, rfl⟩
          exact ⟨(), hψ p ▸ ((ψ.restrOpen s' hs').restrOpen _ hm').map_source ⟨hsub' hp, hp⟩⟩ }
  obtain ⟨G, hG, hG', hG0, hG1⟩ := V.exists_homotopy
  obtain ⟨R, hR, hR'⟩ := hP.exists_mapsLine_of_homotopy hG hG'
  refine ⟨X, V.body, _, R, ⟨h, V.contMDiff_body, V.injective_body,
    ⟨V.orientation, ?_, V.preserves_body⟩, fun y => ?_, fun y => ?_, ?_⟩, hF, hR, fun w => ?_⟩
  · have h2 := hT₁.symm
    rw [OpenPartialHomeomorph.refl_symm] at h2
    exact hT.of_isPositive h2
  · exact (V.body_inl y).trans (hφ _).symm
  · exact (V.body_inr y).trans (hψ _).symm
  · rw [V.range_body, ← hφi, ← hψi]
    rfl
  · have h2 := hR' w
    rwa [hG0, hG1] at h2

/-- The bundle over the bordism has a section of imaginary units. -/
theorem exists_isCompletion_isUnitSection
    (h : IsOrientedCobordism N.marked.orientation N'.marked.orientation oW j)
    (hj : ∀ w, ∃ z, j z ∈ connectedComponent w) (hP : IsLineField (𝓡∂ 4) P)
    (hN : N.bundle.IsOfLine fun y => P (j (.inl y)))
    (hN' : N'.bundle.IsOfLine fun y => P (j (.inr y))) :
    ∃ (X : Bordism (fun _ : Unit => N) fun _ : Unit => N') (f : W → X.Space) (s : X.Space → ℍ[ℝ]),
      X.IsCompletion oW j f ∧ X.bundle.IsUnitSection s := by
  obtain ⟨X, f, Q, R, hf, hQ, -⟩ := exists_isCompletion h hj hP hN hN'
  obtain ⟨s, hs⟩ := hQ.exists_isUnitSection
  exact ⟨X, f, s, hf, hs⟩

end FurtherProofs.InstantonKnot.Bordism
