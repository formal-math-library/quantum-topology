/-
The complex structure of a double is changed along an edge.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CarriedPart
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.DoubleEdges
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.FrameRotation
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PlaneFields
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SumExchange

/-!
# The complex structure of a double along an edge

The two copies in a double are joined along an edge, and their union is a part over the plane.  The
space is changed in the middle of the edge, so that this part has the complex structure of the
product.

## Main results

* `FurtherProofs.PropertyP.TwistedSpace.IsConnected.exists_carriesField`: the change of a
  connected space.
* `FurtherProofs.PropertyP.SurfaceNeck.IsDouble.exists_carriesPlane`: the change of a double.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- **A connected twisted space is changed** in a compact subset of its part `W`, so that `W` has
its own complex structure. -/
theorem TwistedSpace.IsConnected.exists_carriesField {X : TwistedSpace} (hX : X.IsConnected)
    {W : Piece (Fin 2 → ℤˣ) pairTwist} (hW : W.IsConnected) {σ : W → X.toPiece}
    (hσ : Piece.IsPart σ) {w : W → ℍ[ℝ]} (hw : Piece.IsField w) {U : Opens W}
    {hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U} (hUc : IsCompact (U : Set W)ᶜ) {x₀ : W}
    (hx₀ : x₀ ∈ U) (hσw : Piece.CarriesField (X := W.restrict U hU) (fun x : U => σ x)
      (fun x : U => w x) X.complexField) {V : Opens X.toPiece}
    {hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V} (hVσ : ∀ x, x ∈ V ↔ x ∉ σ '' (U : Set W)ᶜ)
    (hVc : (X.toPiece.restrict V hV).IsConnected) :
    ∃ (Y : TwistedSpace) (g : X.toPiece → Y.toPiece), Piece.IsPart g ∧ Function.Surjective g ∧
      Piece.CarriesField (g ∘ σ) w Y.complexField ∧
      Piece.CarriesField (X := X.toPiece.restrict V hV) (fun x : V => g x)
        (fun x : V => X.complexField x.1) Y.complexField ∧
      ∃ C, IsCompact C ∧ ∀ x ∉ C, Piece.IsRotationAt g x := by
  have : Nonempty W := ⟨x₀⟩
  have hVe : (V : Set X.toPiece) = (σ '' (U : Set W)ᶜ)ᶜ := ext hVσ
  obtain ⟨Y, g, -, hg, hgs, hgσ, hgV, -, hgC⟩ :=
    TwistedSpace.exists_carriesField hσ hw hUc hσw fun z hz => by
    obtain ⟨k, hk⟩ := hW.exists_joined z x₀
    refine ⟨k • x₀, hU k _ hx₀, hk, fun t => ?_⟩
    obtain ⟨x, hx⟩ := exists_notMem_of_isCompact hX.1
      ((X.isEndSystem.isCompact_le t).union (hUc.image hσ.contMDiff.continuous))
    replace hx := not_or.1 hx
    have h1 : σ (k • x₀) ∈ V := (hVσ _).2 fun h =>
      hσ.injective.mem_set_image.1 h (hU k _ hx₀)
    obtain ⟨l, hl⟩ := hVc.exists_joined ⟨_, h1⟩ ⟨x, (hVσ x).2 hx.2⟩
    refine ⟨l • x, (not_le.1 hx.1).trans_eq (X.isEndSystem.smul l x).symm, ?_⟩
    rw [← hVe]
    exact (joinedIn_iff_joined h1 (hV l _ ((hVσ x).2 hx.2))).2 hl
  exact ⟨Y, g, hg, hgs, hgσ, hgV hV (hVe ▸ disjoint_compl_left), hgC⟩

namespace SurfaceNeck.IsDouble

variable {K : SurfaceNeck} {X : TwistedSpace} {O : Opens ℂ} {q ρ : ℝ}
  {h₀ : IsPlaneLabelling ![fun w => 1 - w, fun w => w] O} {χ : ℤˣ → K.planePiece h₀ → X.toPiece}
  (H : K.IsDouble X χ q ρ)

include H

theorem carriesPlane (s : ℤˣ) :
    CarriesPlane (χ s) X.complexField {w | ρ < ‖w‖ ∧ ‖w‖ < ρ⁻¹} := fun _ => H.carriesField s

/-- Doubles in another space. -/
theorem map {Y : TwistedSpace} {g : X.toPiece → Y.toPiece} (hg : Piece.IsPart g)
    (hgs : Function.Surjective g)
    (hgχ : ∀ s, CarriesPlane (g ∘ χ s) Y.complexField {w | ρ < ‖w‖ ∧ ‖w‖ < ρ⁻¹}) :
    K.IsDouble Y (fun s => g ∘ χ s) q ρ where
  pos := H.pos
  lt_sq := H.lt_sq
  radius_pos := H.radius_pos
  radius_lt_one := H.radius_lt_one
  mem_iff := H.mem_iff
  isPart s := hg.comp (H.isPart s)
  exists_inner x hx := (H.exists_inner x hx).imp fun y hy => ⟨congrArg g hy.1, hy.2⟩
  exists_outer x hx := (H.exists_outer x hx).imp fun y hy => ⟨congrArg g hy.1, hy.2⟩
  eq_or_eq x y h := H.eq_or_eq x y (hg.injective h)
  carriesField s := hgχ s _
  exists_rest := by
    obtain ⟨Z, ζ, hZ, hζ, h1, h2, h3⟩ := H.exists_rest
    refine ⟨Z, g ∘ ζ, hZ, hg.comp hζ, fun p => ?_, fun s => ?_, fun s z x h =>
      h3 s z x (hg.injective h)⟩
    · obtain ⟨p, rfl⟩ := hgs p
      exact (h1 p).imp (fun ⟨z, hz⟩ => ⟨z, congrArg g hz⟩) fun ⟨s, x, hx⟩ => ⟨s, x, congrArg g hx⟩
    · obtain ⟨z, x, hx⟩ := h2 s
      exact ⟨z, x, congrArg g hx⟩

/-- The double is connected without closed parts of the edges. -/
theorem isConnected_restrict {A : Opens ℂ} (hA : IsPreconnected (A : Set ℂ)) (hAO : A ≤ O)
    (hA' : ∀ w ∈ O, ρ < ‖w‖ → ‖w‖ < ρ⁻¹ → w ∈ A) {V : Opens X.toPiece}
    (hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V)
    (hVχ : ∀ s x, (K.planeBase h₀ x).1 ∈ A → χ s x ∈ V)
    (hVA : ∀ s x, χ s x ∈ V → ∃ t y, χ t y = χ s x ∧ (K.planeBase h₀ y).1 ∈ A)
    (hV' : ∀ y ∉ V, ∃ s, y ∈ range (χ s)) :
    (X.toPiece.restrict V hV).IsConnected := by
  obtain ⟨Z, ζ, hZ, hζ, hcov, hmeet, hζχ⟩ := H.exists_rest
  have hA₀ : IsPlaneLabelling ![fun w => 1 - w, fun w => w] A :=
    ⟨fun i => (h₀.contDiffOn i).mono hAO, fun i w hw => h₀.ne_zero i w (hAO hw)⟩
  obtain ⟨m, hmb, hm, -⟩ := exists_planeInclusion (K := K) h₀ hA₀ hAO
  have hmV : ∀ s x, χ s (m x) ∈ V := fun s x => hVχ s _ (by rw [hmb]; exact planeBase_mem x)
  have hζV : ∀ z, ζ z ∈ V := fun z => by
    by_contra h
    obtain ⟨s, x, hx⟩ := hV' _ h
    obtain ⟨h1, h2⟩ := hζχ s z x hx.symm
    exact h (hx ▸ hVχ s x (hA' _ (planeBase_mem x) h1 h2))
  let Q : Option ℤˣ → Piece (Fin 2 → ℤˣ) pairTwist := fun a => a.elim Z fun _ => K.planePiece hA₀
  let g : ∀ a, Q a → X.toPiece.restrict V hV
    | none => fun z => (⟨ζ z, hζV z⟩ : V)
    | some s => fun x => (⟨χ s (m x), hmV s x⟩ : V)
  have hmem : ∀ x, (K.planeBase h₀ x).1 ∈ A → ∃ y, m y = x := fun x hx => by
    obtain ⟨y, hy⟩ := exists_planeBase_eq (h := hA₀) (p := K.planeBase h₀ x) hx
    obtain ⟨e, he⟩ := planeBase_eq_iff.1 ((hmb y).trans hy)
    exact ⟨e • y, (hm.map_smul e y).trans he⟩
  refine Piece.isConnected_of_forall_exists (Q := Q) (g := g) ?_ ?_ ?_ none ?_
  · rintro (_ | s)
    exacts [hZ, isConnected_planePiece hA₀ hA]
  · rintro (_ | s)
    exacts [hζ.isPart_codRestrict V hV hζV, ((H.isPart s).comp hm).isPart_codRestrict V hV (hmV s)]
  · rintro ⟨y, hy⟩
    rcases hcov y with ⟨z, rfl⟩ | ⟨s, x, rfl⟩
    · exact ⟨none, z, rfl⟩
    · obtain ⟨t, z, hz, hzA⟩ := hVA s x hy
      obtain ⟨z, rfl⟩ := hmem z hzA
      exact ⟨some t, z, Subtype.ext hz⟩
  · rintro (_ | s)
    · obtain ⟨z, -, -⟩ := hmeet 1
      exact ⟨z, z, rfl⟩
    · obtain ⟨z, x, hx⟩ := hmeet s
      obtain ⟨h1, h2⟩ := hζχ s z x hx
      obtain ⟨x, rfl⟩ := hmem x (hA' _ (planeBase_mem x) h1 h2)
      exact ⟨x, z, Subtype.ext hx.symm⟩

/-- **The space is changed along an edge**, so that the part `σ` over the plane has the complex
structure of the product. -/
theorem exists_carriesPlane (hX : X.IsConnected) {F : Fin 2 → ℂ → ℂ} {O₁ : Opens ℂ}
    {h : IsPlaneLabelling F O₁} (hO₁ : IsPreconnected (O₁ : Set ℂ)) {σ : K.planePiece h → X.toPiece}
    (hσ : Piece.IsPart σ) {C : Set ℂ} (hC : IsCompact C) (hCO : C ⊆ O₁) {w₀ : ℂ} (hw₀ : w₀ ∈ O₁)
    (hw₀C : w₀ ∉ C) (hσC : CarriesPlane σ X.complexField Cᶜ) {A : Opens ℂ}
    (hA : IsPreconnected (A : Set ℂ)) (hAO : A ≤ O) (hA' : ∀ w ∈ O, ρ < ‖w‖ → ‖w‖ < ρ⁻¹ → w ∈ A)
    (hσχ : ∀ x, (K.planeBase h x).1 ∈ C → ∃ s y, χ s y = σ x)
    (hχA : ∀ s y, (K.planeBase h₀ y).1 ∈ A ↔ ∀ x, σ x = χ s y → (K.planeBase h x).1 ∉ C) :
    ∃ (Y : TwistedSpace) (g : X.toPiece → Y.toPiece), Piece.IsPart g ∧ Function.Surjective g ∧
      (∃ C, IsCompact C ∧ ∀ x ∉ C, Piece.IsRotationAt g x) ∧
      Piece.CarriesField (g ∘ σ) (fun x => normalField K.normal (K.planeBase h x).2)
        Y.complexField ∧
      ∀ {F' : Fin 2 → ℂ → ℂ} {O' : Opens ℂ} {h' : IsPlaneLabelling F' O'}
        {τ : K.planePiece h' → X.toPiece} {P : Set ℂ}, Piece.IsPart τ →
        CarriesPlane τ X.complexField P → (∀ x y, (K.planeBase h' x).1 ∈ P → σ y = τ x →
          (K.planeBase h y).1 ∉ C) → CarriesPlane (g ∘ τ) Y.complexField P := by
  let U : Opens (K.planePiece h) := planePart h ⟨Cᶜ, hC.isClosed.isOpen_compl⟩
  have hUC : (U : Set (K.planePiece h))ᶜ = K.planeBase h ⁻¹' (C ×ˢ univ) := by
    ext x
    show ¬(K.planeBase h x).1 ∈ Cᶜ ↔ _ ∧ _
    simp
  have hUc : IsCompact (U : Set (K.planePiece h))ᶜ := hUC ▸
    isCompact_preimage_planeBase (hC.prod isCompact_univ) fun p hp => hCO hp.1
  have hV₀ := (hUc.image hσ.contMDiff.continuous).isClosed
  let V : Opens X.toPiece := ⟨_, hV₀.isOpen_compl⟩
  have hVσ : ∀ y, y ∈ V ↔ ∀ x, σ x = y → (K.planeBase h x).1 ∉ C := fun y => by
    refine ⟨fun hy x hx hxC => hy ⟨x, not_not.2 hxC, hx⟩, fun hy ⟨x, hx, hxy⟩ => ?_⟩
    exact hy x hxy (not_not.1 hx)
  have hV : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V := fun g y hy => (hVσ _).2 fun x hx => by
    have h1 := (hVσ y).1 hy (g⁻¹ • x) (by rw [hσ.map_smul, hx, inv_smul_smul])
    rwa [planeBase_smul] at h1
  have hVc : (X.toPiece.restrict V hV).IsConnected := H.isConnected_restrict hA hAO hA' hV
    (fun s x hx => (hVσ _).2 ((hχA s x).1 hx))
    (fun s x hx => ⟨s, x, rfl, (hχA s x).2 ((hVσ _).1 hx)⟩) fun y hy => by
      obtain ⟨x, hx, rfl⟩ := not_not.1 hy
      exact hσχ x (not_not.1 hx)
  obtain ⟨s₀⟩ : Nonempty K := inferInstance
  obtain ⟨x₀, hx₀⟩ := exists_planeBase_eq (K := K) (h := h) (p := (w₀, s₀)) hw₀
  obtain ⟨Y, g, hg, hgs, hgσ, hgV, hgC⟩ := hX.exists_carriesField (isConnected_planePiece h hO₁) hσ
    (isField_planePiece h) (hU := smul_mem_planePart _) hUc (x₀ := x₀)
    (fun h1 => hw₀C (by rwa [hx₀] at h1)) (hσC _ _ fun _ hx => hx) (fun _ => Iff.rfl) hVc
  exact ⟨Y, g, hg, hgs, hgC, hgσ, fun hτ hτP hτV => hτP.map hτ hg hgV fun x hx =>
    (hVσ _).2 fun y hy => hτV x y hx hy⟩

end SurfaceNeck.IsDouble

end FurtherProofs.PropertyP
