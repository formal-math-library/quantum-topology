import Canon.Lemmas.InfinityCat.CoCartesianSectionsDescent
import Canon.Lemmas.InfinityCat.ProductDescent
import Canon.Lemmas.InfinityCat.CoCartesianSectionsUniversal

/-!
# Descent along a diagram in a base with a pairing

A pairing on `B` is a map `μ : B ⊗ B ⟶ B` with transformations `α` from the first and `β` from
the second projection, like a coproduct with its two inclusions.  For a diagram `j : K ⟶ B` it
gives every vertex `b` the cone `b ⟶ μ (j -, b)` and every value of `j` the cone
`j x ⟶ μ (j x, j -)`.  A left fibration with descent along all these cones is local along `j`,
and restriction along `j` is then a homotopy equivalence on the mapping spaces of coCartesian
sections.

## Main definitions and results

* `InfinityCat.cylinderCone K`: the cone on `K` made of a cylinder, with its apex and base.
* `InfinityCat.pairingConeRight`, `InfinityCat.pairingConeLeft`: the two families of cones.
* `SSet.isLocalAlong_of_pairing`: locality along `j`.
* `InfinityCat.isHomotopyEquivalence_mapSpaceMap_coCartesianSectionsRestrict_of_pairing`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {B K L : SSet.{u}}

/-- The cone on `K`: the cylinder with its start collapsed to a point. -/
abbrev cylinderCone (K : SSet.{u}) : SSet.{u} :=
  pushout (stdSimplex.isTerminalObj₀.from K) (ι₀ : K ⟶ K ⊗ Δ[1])

namespace cylinderCone

/-- The apex of the cone. -/
abbrev apex (K : SSet.{u}) : (cylinderCone K) _⦋0⦌ :=
  yonedaEquiv (pushout.inl _ _ : Δ[0] ⟶ cylinderCone K)

/-- The base of the cone. -/
abbrev base (K : SSet.{u}) : K ⟶ cylinderCone K :=
  ι₁ ≫ pushout.inr _ _

/-- The inclusion of the apex. -/
theorem const_apex (K : SSet.{u}) :
    (SSet.const (apex K) : Δ[0] ⟶ cylinderCone K) = pushout.inl _ _ :=
  yonedaEquiv.injective (yonedaEquiv_const _)

/-- The apex is left anodyne. -/
theorem leftAnodyne_const_apex (K : SSet.{u}) :
    leftAnodyne (SSet.const (apex K) : Δ[0] ⟶ cylinderCone K) := by
  rw [const_apex]
  exact MorphismProperty.of_isPushout (P := SSet.leftFibrations.{u}.llp)
    (IsPushout.of_hasPushout _ _) (leftAnodyne_ι₀ K)

/-- The map of cones of a map. -/
def map (f : K ⟶ L) : cylinderCone K ⟶ cylinderCone L :=
  pushout.desc (pushout.inl _ _) (f ▷ Δ[1] ≫ pushout.inr _ _) (by
    rw [ι₀_comp_assoc, ← pushout.condition, ← Category.assoc]
    congr 1)

/-- Maps out of a product with a cone are glued from the apex and the cylinder. -/
theorem isPushout_whiskerRight (K Z : SSet.{u}) :
    IsPushout (stdSimplex.isTerminalObj₀.from K ▷ Z) ((ι₀ : K ⟶ K ⊗ Δ[1]) ▷ Z)
      ((pushout.inl _ _ : Δ[0] ⟶ cylinderCone K) ▷ Z)
      ((pushout.inr _ _ : K ⊗ Δ[1] ⟶ cylinderCone K) ▷ Z) :=
  (IsPushout.of_hasPushout _ _).map (tensorRight Z)

end cylinderCone

variable {μ : B ⊗ B ⟶ B}

/-- The cone from `b` to its pairings `μ (j -, b)` with the values of `j`. -/
def pairingConeRight (β : (B ⊗ B) ⊗ Δ[1] ⟶ B) (h₀ : ι₀ ≫ β = snd B B) (j : K ⟶ B)
    (b : B _⦋0⦌) : cylinderCone K ⟶ B :=
  pushout.desc (SSet.const b) (lift (j) (SSet.const b) ▷ Δ[1] ≫ β) (by
    rw [ι₀_comp_assoc, h₀, lift_snd, comp_const])

/-- The cone from `b` to its pairings `μ (b, j -)` with the values of `j`. -/
def pairingConeLeft (α : (B ⊗ B) ⊗ Δ[1] ⟶ B) (h₀ : ι₀ ≫ α = fst B B) (j : K ⟶ B)
    (b : B _⦋0⦌) : cylinderCone K ⟶ B :=
  pushout.desc (SSet.const b) (lift (SSet.const b) j ▷ Δ[1] ≫ α) (by
    rw [ι₀_comp_assoc, h₀, lift_fst, comp_const])

end InfinityCat

namespace SSet

open InfinityCat

variable {B K : SSet.{u}} {W : Over B}

/-- **Descent along a diagram from descent along the cones of a pairing.** -/
theorem isLocalAlong_of_pairing [Quasicategory B] (hW : leftFibrations W.hom) (μ : B ⊗ B ⟶ B)
    (α β : (B ⊗ B) ⊗ Δ[1] ⟶ B) (α₀ : ι₀ ≫ α = fst B B) (α₁ : ι₁ ≫ α = μ)
    (β₀ : ι₀ ≫ β = snd B B) (β₁ : ι₁ ≫ β = μ) (j : K ⟶ B)
    (hpoint : ∀ b : B _⦋0⦌, IsLocalAlong (Over.homMk (cylinderCone.base K) rfl :
      Over.mk (cylinderCone.base K ≫ pairingConeRight β β₀ j b) ⟶
        Over.mk (pairingConeRight β β₀ j b)) W)
    (hvalue : ∀ x : K _⦋0⦌, IsLocalAlong (Over.homMk (cylinderCone.base K) rfl :
      Over.mk (cylinderCone.base K ≫ pairingConeLeft α α₀ j (j.app _ x)) ⟶
        Over.mk (pairingConeLeft α α₀ j (j.app _ x))) W) :
    IsLocalAlong (Over.homMk j : Over.mk j ⟶ Over.mk (𝟙 B)) W := by
  have : Mono (cylinderCone.base K) := mono_ι₁_inr _
  obtain ⟨G₁, hG₁a, hG₁b⟩ : ∃ G : cylinderCone K ⊗ B ⟶ B,
      (pushout.inl _ _ : Δ[0] ⟶ cylinderCone K) ▷ B ≫ G = snd _ _ ∧
        (pushout.inr _ _ : K ⊗ Δ[1] ⟶ cylinderCone K) ▷ B ≫ G =
          lift (lift (fst (K ⊗ Δ[1]) B ≫ fst K Δ[1] ≫ j) (snd _ _))
            (fst _ _ ≫ snd K Δ[1]) ≫ β :=
    ⟨(cylinderCone.isPushout_whiskerRight K B).desc (snd _ _)
        (lift (lift (fst (K ⊗ Δ[1]) B ≫ fst K Δ[1] ≫ j) (snd _ _))
          (fst _ _ ≫ snd K Δ[1]) ≫ β) (by
        have e : (ι₀ : K ⟶ K ⊗ Δ[1]) ▷ B ≫
            lift (lift (fst (K ⊗ Δ[1]) B ≫ fst K Δ[1] ≫ j) (snd _ _)) (fst _ _ ≫ snd K Δ[1]) =
            lift (fst K B ≫ j) (snd K B) ≫ ι₀ := rfl
        rw [whiskerRight_snd, reassoc_of% e, β₀, lift_snd]),
      (cylinderCone.isPushout_whiskerRight K B).inl_desc _ _ _,
      (cylinderCone.isPushout_whiskerRight K B).inr_desc _ _ _⟩
  obtain ⟨G₂, hG₂a, hG₂b⟩ : ∃ G : cylinderCone B ⊗ K ⟶ B,
      (pushout.inl _ _ : Δ[0] ⟶ cylinderCone B) ▷ K ≫ G = snd _ _ ≫ j ∧
        (pushout.inr _ _ : B ⊗ Δ[1] ⟶ cylinderCone B) ▷ K ≫ G =
          lift (lift (snd (B ⊗ Δ[1]) K ≫ j) (fst _ _ ≫ fst B Δ[1]))
            (fst _ _ ≫ snd B Δ[1]) ≫ α :=
    ⟨(cylinderCone.isPushout_whiskerRight B K).desc (snd _ _ ≫ j)
        (lift (lift (snd (B ⊗ Δ[1]) K ≫ j) (fst _ _ ≫ fst B Δ[1]))
          (fst _ _ ≫ snd B Δ[1]) ≫ α) (by
        have e : (ι₀ : B ⟶ B ⊗ Δ[1]) ▷ K ≫
            lift (lift (snd (B ⊗ Δ[1]) K ≫ j) (fst _ _ ≫ fst B Δ[1])) (fst _ _ ≫ snd B Δ[1]) =
            lift (snd B K ≫ j) (fst B K) ≫ ι₀ := rfl
        rw [whiskerRight_snd_assoc, reassoc_of% e, α₀, lift_fst]),
      (cylinderCone.isPushout_whiskerRight B K).inl_desc _ _ _,
      (cylinderCone.isPushout_whiskerRight B K).inr_desc _ _ _⟩
  have hφb : cylinderCone.base K ≫ cylinderCone.map j = j ≫ cylinderCone.base B := by
    rw [cylinderCone.map, Category.assoc, pushout.inr_desc, ι₁_comp_assoc]
  refine isLocalAlong_of_productDescent hW j (cylinderCone.base K) (cylinderCone.base B)
    (cylinderCone.leftAnodyne_const_apex K) (cylinderCone.leftAnodyne_const_apex B)
    (cylinderCone.map j) ?_ hφb G₁ G₂ ?_ ?_ ?_ (fun b => ?_) (fun x => ?_)
  · rw [cylinderCone.map, ← yonedaEquiv_comp, pushout.inl_desc]
  · have e : lift (SSet.const (cylinderCone.apex K)) (𝟙 B) =
        lift (stdSimplex.isTerminalObj₀.from B) (𝟙 B) ≫
          (pushout.inl _ _ : Δ[0] ⟶ cylinderCone K) ▷ B := by
      rw [← cylinderCone.const_apex, lift_whiskerRight, comp_const]
    rw [e, Category.assoc, hG₁a, lift_snd]
  · have e : lift (SSet.const (cylinderCone.apex B)) (𝟙 K) =
        lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K) ≫
          (pushout.inl _ _ : Δ[0] ⟶ cylinderCone B) ▷ K := by
      rw [← cylinderCone.const_apex, lift_whiskerRight, comp_const]
    rw [e, Category.assoc, hG₂a, lift_snd_assoc, Category.id_comp]
  · have e₁ : (ι₁ : K ⟶ K ⊗ Δ[1]) ▷ B ≫
        lift (lift (fst (K ⊗ Δ[1]) B ≫ fst K Δ[1] ≫ j) (snd _ _)) (fst _ _ ≫ snd K Δ[1]) =
        lift (fst K B ≫ j) (snd K B) ≫ ι₁ := rfl
    have e₂ : lift (snd K B ≫ cylinderCone.base B) (fst K B) =
        lift (snd K B ≫ ι₁) (fst K B) ≫ (pushout.inr _ _ : B ⊗ Δ[1] ⟶ cylinderCone B) ▷ K := by
      rw [lift_whiskerRight, Category.assoc]
    have e₃ : lift (snd K B ≫ (ι₁ : B ⟶ B ⊗ Δ[1])) (fst K B) ≫
        lift (lift (snd (B ⊗ Δ[1]) K ≫ j) (fst _ _ ≫ fst B Δ[1])) (fst _ _ ≫ snd B Δ[1]) =
        lift (fst K B ≫ j) (snd K B) ≫ ι₁ := rfl
    rw [comp_whiskerRight, Category.assoc, hG₁b, reassoc_of% e₁, β₁, e₂, Category.assoc, hG₂b,
      reassoc_of% e₃, α₁]
  · have h : lift (𝟙 (cylinderCone K)) (SSet.const b) ≫ G₁ = pairingConeRight β β₀ j b := by
      have e₀ : (pushout.inl _ _ : Δ[0] ⟶ cylinderCone K) ≫
          lift (𝟙 (cylinderCone K)) (SSet.const b) =
          lift (𝟙 _) (SSet.const b) ≫ (pushout.inl _ _ : Δ[0] ⟶ cylinderCone K) ▷ B := rfl
      have e₁ : (pushout.inr _ _ : K ⊗ Δ[1] ⟶ cylinderCone K) ≫
          lift (𝟙 (cylinderCone K)) (SSet.const b) =
          lift (𝟙 _) (SSet.const b) ≫ (pushout.inr _ _ : K ⊗ Δ[1] ⟶ cylinderCone K) ▷ B := rfl
      have e₂ : lift (𝟙 (K ⊗ Δ[1])) (SSet.const b) ≫
          lift (lift (fst (K ⊗ Δ[1]) B ≫ fst K Δ[1] ≫ j) (snd _ _)) (fst _ _ ≫ snd K Δ[1]) =
          lift j (SSet.const b) ▷ Δ[1] := rfl
      refine pushout.hom_ext ?_ ?_
      · rw [pairingConeRight, pushout.inl_desc, reassoc_of% e₀, hG₁a, lift_snd]
      · rw [pairingConeRight, pushout.inr_desc, reassoc_of% e₁, hG₁b, reassoc_of% e₂]
    rw [h]
    exact hpoint b
  · have h : lift (𝟙 (cylinderCone K)) (SSet.const x) ≫ cylinderCone.map j ▷ K ≫ G₂ =
        pairingConeLeft α α₀ j (j.app _ x) := by
      have e₀ : ∀ {A : SSet.{u}} (i : A ⟶ cylinderCone K),
          i ≫ lift (𝟙 (cylinderCone K)) (SSet.const x) ≫ cylinderCone.map j ▷ K =
          lift (i ≫ cylinderCone.map j) (SSet.const x) := fun i => rfl
      have e₁ : lift (j ▷ Δ[1]) (SSet.const x) ≫
          lift (lift (snd (B ⊗ Δ[1]) K ≫ j) (fst _ _ ≫ fst B Δ[1])) (fst _ _ ≫ snd B Δ[1]) =
          lift (lift (SSet.const x ≫ j) (fst _ _ ≫ j)) (snd _ _) := rfl
      have e₂ : lift (SSet.const (j.app _ x)) j ▷ Δ[1] =
          lift (lift (SSet.const (j.app _ x)) (fst K Δ[1] ≫ j)) (snd _ _) := rfl
      refine pushout.hom_ext ?_ ?_
      · rw [pairingConeLeft, pushout.inl_desc, reassoc_of% e₀, cylinderCone.map, pushout.inl_desc,
          show lift (pushout.inl _ _ : Δ[0] ⟶ cylinderCone B) (SSet.const x) =
            lift (𝟙 _) (SSet.const x) ≫ (pushout.inl _ _ : Δ[0] ⟶ cylinderCone B) ▷ K from rfl,
          Category.assoc, hG₂a, lift_snd_assoc, const_comp]
      · rw [pairingConeLeft, pushout.inr_desc, reassoc_of% e₀, cylinderCone.map, pushout.inr_desc,
          show lift (j ▷ Δ[1] ≫ (pushout.inr _ _ : B ⊗ Δ[1] ⟶ cylinderCone B)) (SSet.const x) =
            lift (j ▷ Δ[1]) (SSet.const x) ≫
              (pushout.inr _ _ : B ⊗ Δ[1] ⟶ cylinderCone B) ▷ K from rfl,
          Category.assoc, hG₂b, reassoc_of% e₁, const_comp, e₂]
    rw [h]
    exact hvalue x

end SSet

namespace InfinityCat

variable {B E T K L : SSet.{u}} {q : E ⟶ B}

/-- **Restriction along a diagram in a base with a pairing is a homotopy equivalence** on the
mapping space between two coCartesian sections at `t` when the arrows between their values have
descent along the cones of the pairing. -/
theorem isHomotopyEquivalence_mapSpaceMap_coCartesianSectionsRestrict_of_pairing [Quasicategory L]
    (hq : IsCoCartesianFibration q) (μ : L ⊗ L ⟶ L) (α β : (L ⊗ L) ⊗ Δ[1] ⟶ L)
    (α₀ : ι₀ ≫ α = fst L L) (α₁ : ι₁ ≫ α = μ) (β₀ : ι₀ ≫ β = snd L L) (β₁ : ι₁ ≫ β = μ)
    (j : K ⟶ L) (g : L ⊗ T ⟶ B) (t : T _⦋0⦌) (a b : (sectionsAt q g t : SSet.{u}) _⦋0⦌)
    (hpoint : ∀ l : L _⦋0⦌, IsLocalAlong (Over.homMk (cylinderCone.base K) rfl :
        Over.mk (cylinderCone.base K ≫ pairingConeRight β β₀ j l) ⟶
          Over.mk (pairingConeRight β β₀ j l))
      (Over.mk (sectionArrows.proj q (sectionsAt.value q g t a) (sectionsAt.value q g t b))))
    (hvalue : ∀ x : K _⦋0⦌, IsLocalAlong (Over.homMk (cylinderCone.base K) rfl :
        Over.mk (cylinderCone.base K ≫ pairingConeLeft α α₀ j (j.app _ x)) ⟶
          Over.mk (pairingConeLeft α α₀ j (j.app _ x)))
      (Over.mk (sectionArrows.proj q (sectionsAt.value q g t a) (sectionsAt.value q g t b)))) :
    IsHomotopyEquivalence (mapSpaceMap (fibreMap (coCartesianSectionsRestrict q g j)
      (coCartesianSectionsRestrict_proj q g j) t) a b) := by
  have hp := sectionArrows.leftFibrations_proj hq
    ((sectionsAt.value_comp a).trans (sectionsAt.value_comp b).symm)
    (sectionsAt.isCoCartesianEdge_value a) (sectionsAt.isCoCartesianEdge_value b)
  exact isHomotopyEquivalence_mapSpaceMap_fibreMap_coCartesianSectionsRestrict g t a b
    (isHomotopyEquivalence_restrict_of_isLocalAlong hp
      (isLocalAlong_of_pairing (W := Over.mk _) hp μ α β α₀ α₁ β₀ β₁ j hpoint hvalue))

end InfinityCat
