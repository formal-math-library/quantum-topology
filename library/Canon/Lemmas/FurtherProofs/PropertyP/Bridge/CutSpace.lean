/-
Twisted spaces are cut along a compact set and closed up by another piece.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartInverse
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.LaterEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FilledSpace

/-!
# Cut twisted spaces

An open part of a twisted space which is bounded by a compact set has torus ends, which are those of
the space, and other ends at the compact set.  These are closed up by another piece.

## Main definitions

* `FurtherProofs.PropertyP.Piece.HasEnds τ`: all components of the piece have ends.

## Main results

* `FurtherProofs.PropertyP.Piece.isFilling_codRestrict`: the other ends are closed up.
* `FurtherProofs.PropertyP.TwistedSpace.exists_ends`: the torus ends of the part.
* `FurtherProofs.PropertyP.TwistedSpace.isEndField`: its complex structure.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- The complex structure of a piece on an open part. -/
theorem Piece.IsEndField.restrict {X : Piece (Fin 2 → ℤˣ) pairTwist} {v : X → ℍ[ℝ]} {τ : X → ℝ}
    (h : Piece.IsEndField v τ) (V : Opens X) (hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V) (c : ℝ) :
    Piece.IsEndField (V := X.restrict V hV) (fun x : V => v x) fun x : V => τ x - c := by
  have h1 : ∀ x : X.restrict V hV, ∃ a : OpenPartialHomeomorph (X.restrict V hV) X,
      a.source = univ ∧ IsFrameIdentification (X.restrict V hV).frame X.frame a ∧
        ∀ y : V, a y = y.1 := fun x => by
    have : Nonempty (X.restrict V hV) := ⟨x⟩
    obtain ⟨a, ha, ha1, -, ha3⟩ := (Piece.isEmbedding_val V hV).exists_identification
    exact ⟨a, ha1, ha3, fun y => by rw [ha]⟩
  obtain ⟨C, hC⟩ := h.exists_bound
  obtain ⟨r, hr⟩ := h.exists_leftCommutator
  refine ⟨h.contMDiff.comp contMDiff_subtype_val, fun x => h.mul_self x.1, fun g x => h.smul g x.1,
    ⟨C, fun i x => ?_⟩, r - c, fun x hx => ?_⟩
  · obtain ⟨a, ha1, ha2, ha3⟩ := h1 x
    exact (congrArg norm (frameDeriv_eq_of_identification ha2 isOpen_univ ha1.superset h.contMDiff
      (fun y _ => (congrArg v (ha3 y)).symm) trivial i)).trans_le (hC i _)
  · obtain ⟨a, ha1, ha2, ha3⟩ := h1 x
    refine (leftCommutator_comp (he := X.isLocalFrameOn) ha2 h.contMDiff
      (fun y _ => congrArg v (ha3 y)) (ha1.superset trivial)).symm.trans (hr _ ?_)
    exact (sub_lt_sub_iff_right c).1 (hx.trans_eq (congrArg (τ · - c) (ha3 x)).symm)

/-- All components of the piece, up to the group, go out to late times. -/
def Piece.HasEnds {G : Type} [Group G] {q : G → ℍ[ℝ]} {V : Piece G q} (τ : V → ℝ) : Prop :=
  ∀ D : Set V, IsClopen D → (∀ (g : G), ∀ x ∈ D, g • x ∈ D) → D.Nonempty → ∀ t, ∃ x ∈ D, t < τ x

/-- The points to which one comes from the point `y`, up to the group. -/
theorem Piece.isClopen_joined {G : Type} [Group G] {q : G → ℍ[ℝ]} {V : Piece G q} (y : V) :
    IsClopen {x | ∃ g : G, Joined y (g • x)} := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) V
  have h1 : ∀ (g : G) {x z : V}, Joined x z → Joined (g • x) (g • z) := fun g x z hxz =>
    hxz.map (V.isTwist.contMDiff_smul g).continuous
  have h2 : ∀ {x : V}, ∀ᶠ z in 𝓝 x, Joined x z := fun {x} =>
    (IsOpen.pathComponent x).mem_nhds (mem_pathComponent_self x)
  constructor
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [h2 (x := x)] with z hz
    exact fun ⟨g, hg⟩ => hx ⟨g, hg.trans (h1 g hz).symm⟩
  · rw [isOpen_iff_mem_nhds]
    rintro x ⟨g, hg⟩
    filter_upwards [h2 (x := x)] with z hz
    exact ⟨g, hg.trans (h1 g hz)⟩

/-- One comes from every point of a connected piece to every other one, up to the group. -/
theorem Piece.IsConnected.exists_joined {G : Type} [Group G] {q : G → ℍ[ℝ]} {V : Piece G q}
    (hV : V.IsConnected) (x y : V) : ∃ g : G, Joined x (g • y) :=
  (hV _ (isClopen_joined x) (fun g z ⟨k, hk⟩ => ⟨k * g⁻¹, by rwa [mul_smul, inv_smul_smul]⟩)
    ⟨x, 1, by rw [one_smul]⟩).superset (mem_univ y)

/-- One comes from every point to late times, if all components of the piece go out that far. -/
theorem Piece.HasEnds.exists_joined {G : Type} [Group G] {q : G → ℍ[ℝ]} {V : Piece G q} {τ : V → ℝ}
    (h : Piece.HasEnds τ) (hτ : ∀ (g : G) x, τ (g • x) = τ x) (t : ℝ) (y : V) :
    ∃ x, t < τ x ∧ Joined y x := by
  obtain ⟨x, ⟨g, hx⟩, hx'⟩ := h _ (isClopen_joined y) (fun g x ⟨k, hk⟩ => ⟨k * g⁻¹, by
    rwa [mul_smul, inv_smul_smul]⟩) ⟨y, 1, by rw [one_smul]⟩ t
  exact ⟨g • x, by rwa [hτ], hx⟩

/-- **The part `V` of a piece is closed up at the compact set `Z`.** -/
theorem Piece.isFilling_codRestrict {G : Type} [Group G] {q : G → ℍ[ℝ]} {X W : Piece G q}
    {τ : X → ℝ} (hτ : Continuous τ) (hτc : ∀ r, IsCompact {x | τ x ≤ r}) {V : Opens X}
    {hV : ∀ (g : G), ∀ x ∈ V, g • x ∈ V} {Z : Set X} {c : ℝ} (hZ : ∀ z ∈ Z, τ z < c)
    (hVZ : Disjoint (V : Set X) Z) {U : Opens W} {hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U}
    (hUc : IsCompact (U : Set W)ᶜ) {m : W.restrict U hU → X} (hmV : ∀ x, m x ∈ V)
    (hm : Piece.IsPart (Y := X.restrict V hV) fun x => (⟨m x, hmV x⟩ : V))
    (h1 : ∀ O : Set X, IsOpen O → Z ⊆ O → ∀ᶠ x in 𝓝ˢ (U : Set W)ᶜ, ∀ h : x ∈ U, m ⟨x, h⟩ ∈ O)
    (h2 : ∀ O : Set W, IsOpen O → (U : Set W)ᶜ ⊆ O →
      IsClosed {y | y ∈ V ∧ ∀ (x : W) (h : x ∈ U), x ∈ O → m ⟨x, h⟩ ≠ y}) :
    Piece.IsFilling (V := X.restrict V hV) (fun x => (⟨m x, hmV x⟩ : V)) fun x : V => τ x - c where
  isPart := hm
  isCompact_compl := hUc
  eventually_notMem {P} hP := by
    have h3 : IsCompact ((Subtype.val : V → X) '' P) := hP.image continuous_subtype_val
    filter_upwards [h1 _ h3.isClosed.isOpen_compl fun z hz hz' => by
      obtain ⟨x, -, rfl⟩ := hz'
      exact disjoint_left.1 hVZ x.2 hz] with x hx h hP'
    exact hx h ⟨_, hP', rfl⟩
  eventually_le := by
    filter_upwards [h1 {x | τ x < c} (isOpen_lt hτ continuous_const) hZ] with x hx h
    exact (sub_neg.2 (hx h)).le
  isCompact {O} r hO hUO := by
    have h3 := (hτc (r + c)).inter_right (h2 O hO hUO)
    refine (Topology.IsInducing.subtypeVal (t := (V : Set X))).isCompact_iff.2 ?_
    convert h3 using 1
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      exact ⟨sub_le_iff_le_add.1 hx, x.2, fun z hz hzO h => hx' z hz hzO (Subtype.ext h)⟩
    · rintro ⟨hy, hy', hy''⟩
      exact ⟨⟨y, hy'⟩, ⟨sub_le_iff_le_add.2 hy, fun z hz hzO h => hy'' z hz hzO
        (congrArg Subtype.val h)⟩, rfl⟩

namespace TwistedSpace

variable {X : TwistedSpace} {V : Opens X.toPiece} (hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V)

/-- **The torus ends of a part** of a twisted space. -/
theorem exists_ends {c : ℝ} (hc : 0 ≤ c) (hVc : IsClosed {x : X.toPiece | x ∈ V ∨ X.time x ≤ c}) :
    ∃ (n : ℕ) (Φ : Fin n → TorusEnd (X.toPiece.restrict V hV).frame (Fin 2 → ℤˣ)),
      IsTorusTime (M := X.toPiece.restrict V hV) (fun x : V => X.time x.1 - c) Φ := by
  let Ψ₀ : Fin X.card → TorusEnd X.toPiece.frame (Fin 2 → ℤˣ) := X.ends
  let τ : X.toPiece → ℝ := X.time
  have h0 : IsTorusTime τ Ψ₀ := X.isEndSystem.toIsTorusTime
  have hVc' : {x : X.toPiece | x ∉ V ∧ c < τ x} = {x : X.toPiece | x ∈ V ∨ τ x ≤ c}ᶜ := by
    ext x
    simp
  obtain ⟨n, Ψ, h1, h2, h3⟩ := h0.exists_ends (V := V) hc
    (V.2.inter (isOpen_lt continuous_const h0.contMDiff.continuous)) (hVc' ▸ hVc.isOpen_compl)
  have hsm : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ fun x : V => τ x - c :=
    (h0.contMDiff.comp contMDiff_subtype_val).sub contMDiff_const
  rcases isEmpty_or_nonempty (X.toPiece.restrict V hV) with h4 | h4
  · exact ⟨0, finZeroElim, hsm, fun g x => isEmptyElim x, fun k => k.elim0, fun x =>
      isEmptyElim x, fun k => k.elim0⟩
  obtain ⟨a, ha, ha1, ha2, ha3⟩ := (Piece.isEmbedding_val V hV).exists_identification
  have ha4 : a.symm.source = V := by
    rw [OpenPartialHomeomorph.symm_source, ha2]
    exact Subtype.range_coe
  have ha5 : ∀ x ∈ V, (a.symm x).1 = x := fun x hx => by
    have := a.right_inv (x := x) (by rw [← OpenPartialHomeomorph.symm_source, ha4]; exact hx)
    rwa [ha] at this
  have ha6 : ∀ k t x, 0 < t → (Ψ k).toFun (t, x) ∈ a.symm.source := fun k t x ht => by
    rw [ha4]
    exact (h1 k t x ht).1
  have ha7 : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ a.symm.source, a.symm (g • x) = g • a.symm x :=
    fun g x hx => by
      rw [ha4] at hx
      exact Subtype.ext ((ha5 _ (hV g x hx)).trans (congrArg (g • ·) (ha5 x hx).symm))
  refine ⟨n, fun k => (Ψ k).map ha3.symm ha7 (ha6 k), hsm, fun g x => ?_, fun k t x ht => ?_,
    fun x hx => ?_, fun k l t x y ht h => ?_⟩
  · exact congrArg (· - c) (h0.smul g x.1)
  · show τ (a.symm ((Ψ k).toFun (t, x))).1 - c = t
    rw [ha5 _ (h1 k t x ht).1, (h1 k t x ht).2, add_sub_cancel_right]
  · obtain ⟨k, y, hk⟩ := h2 x.1 x.2 (by linarith)
    exact ⟨k, y, Subtype.ext ((ha5 _ (h1 k _ y hx).1).trans hk)⟩
  · refine h3 k l t x y ht ?_
    rw [← ha5 _ (h1 k t x ht).1, ← ha5 _ (h1 l t y ht).1]
    exact congrArg Subtype.val h

/-- The complex structure of a twisted space. -/
theorem isEndField (X : TwistedSpace) :
    Piece.IsEndField (V := X.toPiece) X.complexField X.time := by
  have h0 : IsComplexField X.toPiece.isLocalFrameOn (Fin 2 → ℤˣ) X.complexField := X.isComplexField
  obtain ⟨r, hr⟩ := (h0.hasCompactSupport.isCompact.image
    X.isEndSystem.contMDiff.continuous).bddAbove
  refine ⟨h0.contMDiff, h0.mul_self, h0.smul, h0.exists_bound, r, fun x hx => ?_⟩
  by_contra h
  exact (hr (mem_image_of_mem X.time (subset_closure h))).not_gt hx

end TwistedSpace

end FurtherProofs.PropertyP
