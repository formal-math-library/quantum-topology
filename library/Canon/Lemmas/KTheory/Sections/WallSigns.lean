/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Sections.WallCrossing

/-!
# Translations of the classes of a cell across its walls

A homeomorphism of the base covered by a map of twistings along a homomorphism of the group
translates the suspended groups of the whole base.  If it exchanges an open cell with another one
across a wall, and the classes of the cell are boundaries of those of the wall, it sends the
extensions of the classes of the cell to the negatives of those of their images on the wall.

## Main definitions

* `KTheory.CompactOperatorBundle.pushTop`: extension by zero to the whole base.
* `KTheory.CompactOperatorBundle.IsBundleMapAlong.translateK`: the translation.

## Main results

* `KTheory.CompactOperatorBundle.IsBundleMapAlong.translateK_translateK`: translations compose.
* `KTheory.CompactOperatorBundle.IsBundleMapAlong.translateK_pushTop_eq_neg`: the sign of a wall.
-/

open Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}

omit [TopologicalSpace G] [ContinuousSMul G X] in
/-- A homeomorphism restricts to a proper map from the preimage of a part. -/
theorem isProperMap_restrict_homeomorph (e : X ≃ₜ X) {S S' : SubMulAction G X}
    (h : Set.MapsTo e S' S) (hpre : ∀ x, e x ∈ S → x ∈ S') :
    IsProperMap (h.restrict e S' S) :=
  Homeomorph.isProperMap
    { toFun := h.restrict e S' S
      invFun := fun y => ⟨e.symm y.1, hpre _ (by
        rw [e.apply_symm_apply]
        exact y.2)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      continuous_toFun := e.continuous.restrict h
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space X]

variable (τ) in
/-- Extension by zero from an open part to the whole base. -/
def pushTop {C : SubMulAction G X} (hC : IsOpen (C : Set X)) (j : ℕ) :
    τ.PartK C j →+ τ.PartK ⊤ j :=
  τ.isBundleMap_id.pushK (show (C : Set X) ⊆ (⊤ : SubMulAction G X) from fun _ _ => trivial)
    (IsOpenEmbedding.inclusion (fun _ _ => trivial) (hC.preimage continuous_subtype_val)) j

namespace IsBundleMapAlong

variable {φ φ' : G →* G} {e e' : X ≃ₜ X} {F F' : P → P}

/-- **The translation of the classes of the whole base.** -/
def translateK (hb : IsBundleMapAlong φ τ τ e F) (hφ : Continuous φ) (j : ℕ) :
    τ.PartK ⊤ j →+ τ.PartK ⊤ j :=
  hb.pullK hφ (show Set.MapsTo e (⊤ : SubMulAction G X) (⊤ : SubMulAction G X) from
    fun _ _ => trivial) (isProperMap_restrict_homeomorph e _ fun _ _ => trivial) j

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space X] in
/-- Maps of twistings over homeomorphisms compose. -/
theorem trans (hb : IsBundleMapAlong φ τ τ e F) (hb' : IsBundleMapAlong φ' τ τ e' F') :
    IsBundleMapAlong (φ.comp φ') τ τ (e'.trans e) (F ∘ F') :=
  hb.comp hb'

omit [T2Space X] in
/-- **Translations compose.** -/
theorem translateK_translateK (hb : IsBundleMapAlong φ τ τ e F)
    (hb' : IsBundleMapAlong φ' τ τ e' F') (hφ : Continuous φ) (hφ' : Continuous φ') (j : ℕ)
    (x : τ.PartK ⊤ j) :
    hb'.translateK hφ' j (hb.translateK hφ j x) =
      (hb.trans hb').translateK (hφ.comp hφ') j x :=
  hb.pullK_pullK hb' hφ hφ' _ _ _ _
    (isProperMap_restrict_homeomorph (e'.trans e)
      (show Set.MapsTo (e'.trans e) (⊤ : SubMulAction G X) (⊤ : SubMulAction G X) from
        fun _ _ => trivial) fun _ _ => trivial) j x

omit [T2Space X] in
/-- The translation by the identity is the identity. -/
theorem translateK_refl (hb : IsBundleMapAlong (MonoidHom.id G) τ τ (Homeomorph.refl X) id)
    (j : ℕ) (x : τ.PartK ⊤ j) : hb.translateK continuous_id j x = x :=
  pullK_id hb _ j x

omit [T2Space X] in
/-- Equal maps give equal translations. -/
theorem translateK_congr (hb : IsBundleMapAlong φ τ τ e F) (hb' : IsBundleMapAlong φ' τ τ e' F')
    (hφ : Continuous φ) (hφ' : Continuous φ') (h₁ : φ = φ') (h₂ : e = e') (h₃ : F = F') (j : ℕ)
    (x : τ.PartK ⊤ j) : hb.translateK hφ j x = hb'.translateK hφ' j x := by
  subst h₁ h₂ h₃
  rfl

variable {C D Z : SubMulAction G X}

/-- A translation of an extended class is the extension of the pull-back. -/
theorem translateK_pushTop (hb : IsBundleMapAlong φ τ τ e F) (hφ : Continuous φ)
    (hC : IsOpen (C : Set X)) (hD : IsOpen (D : Set X)) (h : Set.MapsTo e D C)
    (hpre : ∀ x, e x ∈ C → x ∈ D) (j : ℕ) (x : τ.PartK C j) :
    hb.translateK hφ j (τ.pushTop hC j x) =
      τ.pushTop hD j (hb.pullK hφ h (isProperMap_restrict_homeomorph e h hpre) j x) :=
  hb.pullK_pushK hφ _ _ _ _ _ h _ _ (fun x _ hx => hpre x hx) j x

/-- **The sign of a wall.**  A translation exchanges the cells `C` and `D` across the wall `Z`,
the classes `c` of `C` are `ε` times the boundaries of the classes `z` of the wall, and the
translation moves the classes of the wall by `s`. -/
theorem translateK_pushTop_eq_neg (hb : IsBundleMapAlong φ τ τ e F) (hφ : Continuous φ)
    [LocallyCompactSpace X] (hC : IsOpen (C : Set X)) (hD : IsOpen (D : Set X))
    (hV : IsOpen ((C ⊔ D ⊔ Z : SubMulAction G X) : Set X)) (hd : Disjoint (C : Set X) D)
    (hCZ : Disjoint (C : Set X) Z) (hDZ : Disjoint (D : Set X) Z)
    [LocallyCompactSpace (C ⊔ Z : SubMulAction G X)]
    [LocallyCompactSpace (D ⊔ Z : SubMulAction G X)] (hDC : Set.MapsTo e D C)
    (hpreC : ∀ x, e x ∈ C → x ∈ D) (hZ : Set.MapsTo e Z Z) (hpreZ : ∀ x, e x ∈ Z → x ∈ Z)
    (j : ℕ) {A : Type*} [AddCommGroup A] (c : A →+ τ.PartK C j) (z : A →+ τ.PartK Z (j + 1))
    (ε : ℤ) (hc : ∀ a, c a = ε • (isCut_side hC hCZ).boundary j (z a)) (s : A →+ A)
    (hs : ∀ a, hb.pullK hφ hZ (isProperMap_restrict_homeomorph e hZ hpreZ) (j + 1) (z a) = z (s a))
    (a : A) :
    hb.translateK hφ j (τ.pushTop hC j (c a)) = -τ.pushTop hC j (c (s a)) := by
  have hT : Set.MapsTo e (D ⊔ Z : SubMulAction G X) (C ⊔ Z : SubMulAction G X) := fun x hx =>
    hx.imp (fun h => hDC h) fun h => hZ h
  have key := hb.pullK_pushK_boundary hC hD hV hd hCZ hDZ
    (W := (⊤ : SubMulAction G X)) (fun _ _ => trivial) hφ (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ => trivial) (isProperMap_restrict_homeomorph e _ fun _ _ => trivial) hDC
    (isProperMap_restrict_homeomorph e hDC hpreC) hZ (isProperMap_restrict_homeomorph e hZ hpreZ)
    hT (isProperMap_restrict_homeomorph e hT fun x hx => hx.imp (hpreC x) (hpreZ x))
    (fun x _ hx => hpreC x hx) j (z a)
  have h₁ := (congrArg ((hb.translateK hφ j).comp (τ.pushTop hC j)) (hc a)).trans
    (map_zsmul ((hb.translateK hφ j).comp (τ.pushTop hC j)) ε _)
  have h₂ := (congrArg (τ.pushTop hC j) (hc (s a))).trans (map_zsmul (τ.pushTop hC j) ε _)
  refine h₁.trans (Eq.trans ?_ ((congrArg Neg.neg h₂).trans (smul_neg ε _).symm).symm)
  exact congrArg (ε • ·) (key.trans
    (congrArg (fun x => -τ.pushTop hC j ((isCut_side hC hCZ).boundary j x)) (hs a)))

end IsBundleMapAlong

end KTheory.CompactOperatorBundle
