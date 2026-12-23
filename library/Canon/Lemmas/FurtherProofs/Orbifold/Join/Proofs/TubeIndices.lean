/-
The numbers of a cylinder over an orbifold without a tube.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Proofs.CylinderFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.CollaredPart
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Tube

/-!
# The numbers of cylinders without tubes

Several slices contain a collar of a closed two-orbifold `S`.  The cylinder over them consists of
the product of `S` and a disc and of the rest.  So the numbers of these two parts are opposite to
each other, if the limits of the rest at both ends are the same.

## Main results

* `FurtherProofs.Orbifold.Join.exists_lateCap`, `FurtherProofs.Orbifold.Join.exists_earlyCap`:
  the product of `S` and the disc as the second part or as the first one.
-/

open scoped Manifold Quaternion
open Function Set

noncomputable section

namespace FurtherProofs.Orbifold.Join

open InstantonKnot.Join (far)
open SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S Y : Type} [TopologicalSpace S] [CompactSpace S] [Nonempty S] [OrbifoldSpace J S]
  [TopologicalSpace Y] [T2Space Y] [OrbifoldSpace (𝓡 3) Y] {TS : MetricFrame J S 2}
  {G : QuaternionBundle TS} {T : MetricFrame (𝓡 3) Y 3} {F : QuaternionBundle T} {η : Type}
  [Finite η] {K : η → 𝒮} [∀ j, Nonempty (datum (K j)).Slice]
  {k : ∀ j, (datum (K j)).Slice → S × Circle} {n : ∀ j, (datum (K j)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {w : OpenPartialHomeomorph (ℝ × S) Y} {ι ι' : Type} [Finite ι'] {N : ι → 𝒮}
  {y : ∀ i, (datum (N i)).Slice → Y} {m : ∀ i, (datum (N i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {f : ι' → ι} [∀ i, Nonempty (datum (N (f i))).Slice]

/-- **The cylinder over several slices without a tube**, which is followed by the product of `S` and
a disc. -/
theorem exists_lateCap (hY : HasIndexStep (indexStep 𝒮) (𝓡 3) Y) (hy : IsDivision N F y m)
    (hf : Injective f) (hs : w.source = univ) (hw : G.cylinder.AgreesAlong F.toMetricBundle w)
    (hwy : ∀ p, ∃ i x, y (f i) x = w p) (hk : IsRing K G k n)
    (hN : ∀ i, (datum (N (f i))).term.IsRegular) (hK : ∀ j, (datum (K j)).term.IsRegular) {r : ℝ}
    (hr : far ≤ r)
    {L : Bordism (Sum.elim (fun i => N (f i)) noSlice) (Sum.elim (fun i => N (f i)) K)} {a V}
    (hL : L.IsPart F.cylinder {q | (∃ i x, y (f i) x = q.2) ∧ ∀ p, tube w p = q → 1 < ‖toPlane p‖}
      (Sum.rec (fun i p => (p.1 - r, y (f i) p.2)) fun i => i.elim)
      (Sum.rec (fun i p => (p.1 + r, y (f i) p.2))
        fun j p => tube w (polar false (k j) (-(1 + p.1)⁻¹, p.2)))
      (Sum.rec (fun i p => m (f i) p.2) fun i => i.elim)
      (Sum.rec (fun i p => m (f i) p.2) fun j p => n j p.2) a V) {c} (hc : L.HasIndices c) :
    ∃ (C : Bordism (Sum.elim noSlice K) (Sum.elim noSlice noSlice)) (a' : _) (V' : _),
      C.IsPart G.cylinder.cylinder {p | ‖toPlane p‖ < 1}
        (Sum.rec (fun i => i.elim) fun j p => polar false (k j) ((1 - p.1)⁻¹, p.2))
        (Sum.rec (fun i => i.elim) fun i => i.elim) (Sum.rec (fun i => i.elim) fun j p => n j p.2)
        (Sum.rec (fun i => i.elim) fun i => i.elim) a' V' ∧
      ∀ d, C.HasIndices d → ∀ (x : ∀ i, (datum (N (f i))).CriticalClass)
        (ξ : ∀ j, (datum (K j)).CriticalClass),
        c (Sum.rec x isEmptyElim) (Sum.rec x ξ) + d (Sum.rec isEmptyElim ξ) isEmptyElim = 0 := by
  obtain ⟨O, b, z, v, hO, hvs, hv, hz, hb, hbs, hbz, hbt, hbO⟩ :=
    exists_collaredPart hf hy hs hw hwy
  obtain ⟨X, L', C, left, right, e, e', a₀, a₁, a₂, V₀, V₁, V₂, h1, h2, h3, h4⟩ :=
    exists_lateCut (hY.openPart O) hz hvs hv hk hr
  obtain ⟨R, h5⟩ := hL.isIsomorphism ((h3.trans hb.isPositive (S := fun _ => .refl ℝ ℍ[ℝ])
    (fun _ _ _ => rfl) hb.isCovered fun q _ => hbs.ge trivial).congr hbO
      (Sum.rec (fun _ p _ => hbz _ _ _) fun i => i.elim)
      (Sum.rec (fun _ p _ => hbz _ _ _) fun j p _ => hbt _)
      (Sum.rec (fun _ _ => rfl) fun i => i.elim) (Sum.rec (fun _ _ => rfl) fun _ _ => rfl))
  have hts : (tube v).source = univ := eq_univ_of_forall fun p => ⟨mem_univ _, hvs ▸ mem_univ p.2⟩
  have htv (p) : (tube v).symm (tube v p) = p := (tube v).left_inv (hts.ge trivial)
  have ht := (agreesAlong_tube hv).symm
  refine ⟨C, _, _, (h4.trans (F' := G.cylinder.cylinder) ht.isPositive (S := fun _ => .refl ℝ ℍ[ℝ])
    (fun _ _ _ => rfl) ht.isCovered ?_).congr ?_ (Sum.rec (fun i => i.elim) fun j p _ => htv _)
      (Sum.rec (fun i => i.elim) fun i => i.elim) (Sum.rec (fun i => i.elim) fun _ _ => rfl)
      (Sum.rec (fun i => i.elim) fun i => i.elim), fun d hd x ξ => ?_⟩
  · rintro _ ⟨p, -, rfl⟩
    exact (tube v).map_source (hts.ge trivial)
  · rw [← image_comp]
    exact (image_congr fun p _ => htv p).trans (image_id _)
  · let X₀ : Bordism (fun i => N (f i)) fun i => N (f i) :=
      X.reindex (Equiv.sumEmpty ι' Empty).symm (Equiv.sumEmpty ι' Empty).symm
    have h6 : X₀.IsPart (F.onPart O).cylinder univ (fun i p => (p.1 - r, z i p.2))
        (fun i p => (p.1 + r, z i p.2)) (fun i p => m (f i) p.2) (fun i p => m (f i) p.2) a₀ V₀ :=
      h2.reindex _ _
    have : Nonempty O := ⟨v (0, Classical.arbitrary S)⟩
    have : Nonempty L'.Space := ⟨a₁.symm (0, Classical.arbitrary O)⟩
    have : Nonempty C.Space := ⟨a₂.symm (0, Classical.arbitrary O)⟩
    obtain ⟨q, hq⟩ := Bordism.exists_hasIndices hN hN X₀
    have h7 := h6.eq_zero_of_hasIndices ((Real.exp_pos _).le.trans hr) (hY.openPart O) hz hN hq x
    have h8 := h1.eq_add_of_hasIndices hN (fun i => i.elim) hN (fun i => i.elim) hK
      (Bordism.HasIndices.of_reindex hq)
      (h5.hasIndices (Sum.rec hN fun i => i.elim) (Sum.rec hN hK) hc) hd ξ x isEmptyElim x
      isEmptyElim
    exact (congrArg (fun o => _ + d _ o) (Subsingleton.elim _ _)).trans (h8.symm.trans h7)

/-- **The cylinder over several slices without a tube**, which follows the product of `S` and a
disc. -/
theorem exists_earlyCap (hY : HasIndexStep (indexStep 𝒮) (𝓡 3) Y) (hy : IsDivision N F y m)
    (hf : Injective f) (hs : w.source = univ) (hw : G.cylinder.AgreesAlong F.toMetricBundle w)
    (hwy : ∀ p, ∃ i x, y (f i) x = w p) (hk : IsRing K G k n)
    (hN : ∀ i, (datum (N (f i))).term.IsRegular) (hK : ∀ j, (datum (K j)).term.IsRegular) {r : ℝ}
    (hr : far ≤ r)
    {R : Bordism (Sum.elim (fun i => N (f i)) K) (Sum.elim (fun i => N (f i)) noSlice)} {a V}
    (hR : R.IsPart F.cylinder {q | (∃ i x, y (f i) x = q.2) ∧ ∀ p, tube w p = q → 1 < ‖toPlane p‖}
      (Sum.rec (fun i p => (p.1 - r, y (f i) p.2))
        fun j p => tube w (polar true (k j) ((1 - p.1)⁻¹, p.2)))
      (Sum.rec (fun i p => (p.1 + r, y (f i) p.2)) fun i => i.elim)
      (Sum.rec (fun i p => m (f i) p.2) fun j p => n j p.2)
      (Sum.rec (fun i p => m (f i) p.2) fun i => i.elim) a V) {c} (hc : R.HasIndices c) :
    ∃ (C : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice K)) (a' : _) (V' : _),
      C.IsPart G.cylinder.cylinder {p | ‖toPlane p‖ < 1}
        (Sum.rec (fun i => i.elim) fun i => i.elim)
        (Sum.rec (fun i => i.elim) fun j p => polar true (k j) (-(1 + p.1)⁻¹, p.2))
        (Sum.rec (fun i => i.elim) fun i => i.elim)
        (Sum.rec (fun i => i.elim) fun j p => n j p.2) a' V' ∧
      ∀ d, C.HasIndices d → ∀ (x : ∀ i, (datum (N (f i))).CriticalClass)
        (ξ : ∀ j, (datum (K j)).CriticalClass),
        d isEmptyElim (Sum.rec isEmptyElim ξ) + c (Sum.rec x ξ) (Sum.rec x isEmptyElim) = 0 := by
  obtain ⟨O, b, z, v, hO, hvs, hv, hz, hb, hbs, hbz, hbt, hbO⟩ :=
    exists_collaredPart hf hy hs hw hwy
  obtain ⟨X, C, R', left, right, e, e', a₀, a₁, a₂, V₀, V₁, V₂, h1, h2, h3, h4⟩ :=
    exists_earlyCut (hY.openPart O) hz hvs hv hk hr
  obtain ⟨S, h5⟩ := hR.isIsomorphism ((h4.trans hb.isPositive (S := fun _ => .refl ℝ ℍ[ℝ])
    (fun _ _ _ => rfl) hb.isCovered fun q _ => hbs.ge trivial).congr hbO
      (Sum.rec (fun _ p _ => hbz _ _ _) fun j p _ => hbt _)
      (Sum.rec (fun _ p _ => hbz _ _ _) fun i => i.elim)
      (Sum.rec (fun _ _ => rfl) fun _ _ => rfl) (Sum.rec (fun _ _ => rfl) fun i => i.elim))
  have hts : (tube v).source = univ := eq_univ_of_forall fun p => ⟨mem_univ _, hvs ▸ mem_univ p.2⟩
  have htv (p) : (tube v).symm (tube v p) = p := (tube v).left_inv (hts.ge trivial)
  have ht := (agreesAlong_tube hv).symm
  refine ⟨C, _, _, (h3.trans (F' := G.cylinder.cylinder) ht.isPositive (S := fun _ => .refl ℝ ℍ[ℝ])
    (fun _ _ _ => rfl) ht.isCovered ?_).congr ?_ (Sum.rec (fun i => i.elim) fun i => i.elim)
      (Sum.rec (fun i => i.elim) fun j p _ => htv _) (Sum.rec (fun i => i.elim) fun i => i.elim)
      (Sum.rec (fun i => i.elim) fun _ _ => rfl), fun d hd x ξ => ?_⟩
  · rintro _ ⟨p, -, rfl⟩
    exact (tube v).map_source (hts.ge trivial)
  · rw [← image_comp]
    exact (image_congr fun p _ => htv p).trans (image_id _)
  · let X₀ : Bordism (fun i => N (f i)) fun i => N (f i) :=
      X.reindex (Equiv.emptySum Empty ι').symm (Equiv.emptySum Empty ι').symm
    have h6 : X₀.IsPart (F.onPart O).cylinder univ (fun i p => (p.1 - r, z i p.2))
        (fun i p => (p.1 + r, z i p.2)) (fun i p => m (f i) p.2) (fun i p => m (f i) p.2) a₀ V₀ :=
      h2.reindex _ _
    have : Nonempty O := ⟨v (0, Classical.arbitrary _)⟩
    have : Nonempty C.Space := ⟨a₁.symm (0, Classical.arbitrary O)⟩
    have : Nonempty R'.Space := ⟨a₂.symm (0, Classical.arbitrary O)⟩
    obtain ⟨q, hq⟩ := Bordism.exists_hasIndices hN hN X₀
    have h7 := h6.eq_zero_of_hasIndices ((Real.exp_pos _).le.trans hr) (hY.openPart O) hz hN hq x
    have h8 := h1.eq_add_of_hasIndices (fun i => i.elim) hN (fun i => i.elim) hN hK
      (Bordism.HasIndices.of_reindex hq) hd
      (h5.hasIndices (Sum.rec hN hK) (Sum.rec hN fun i => i.elim) hc) ξ isEmptyElim x isEmptyElim x
    exact (congrArg (fun o => d o _ + _) (Subsingleton.elim _ _)).trans (h8.symm.trans h7)

end FurtherProofs.Orbifold.Join
