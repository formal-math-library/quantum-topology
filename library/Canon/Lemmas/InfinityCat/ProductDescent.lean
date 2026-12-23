import Canon.Lemmas.InfinityCat.CoCartesianMarkedFibrewise
import Canon.Lemmas.InfinityCat.EquivalencePrecomp
import Canon.Lemmas.InfinityCat.LeftFibrationLocality

/-!
# Descent along a diagram in a base with products

Let `W` be a left fibration over a quasicategory `B` and `j : K ⟶ B` a diagram.  Suppose given a
pairing of `K` with `B`, in the form of two maps out of cones `G₁ : C ⊗ B ⟶ B`, from the points
of `B` to their pairings with `K`, and `G₂ : D ⊗ K ⟶ B`, from the values of `j` to the same
pairings.  If `W` has descent along the cone of each point of `B` and along the cone of each
value of `j` restricted to `K`, then it is local along `j`: its global sections are its sections
over `K`.  This is the statement that a sheaf for the Čech nerve of a cover is right Kan extended
from it, with no straightening and no coherence data beyond the two maps; no diagonals are used,
so it applies to semisimplicial nerves.

The proof is the two-out-of-six property for the pairings of `K` with itself, the pairings of `K`
with `B`, the cone on the latter over `K`, and `B`.

## Main results

* `SSet.isLocalAlong_whiskerRight_of_forall_vertex`: locality along a product, fibre by fibre.
* `SSet.isLocalAlong_of_productDescent`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

noncomputable section

namespace SSet

variable {B C D K Y : SSet.{u}} {W : Over B}

/-- Tensoring a monomorphism on the right keeps it a monomorphism. -/
theorem mono_tensorRight (e : K ⟶ C) [Mono e] (Y : SSet.{u}) : Mono (e ▷ Y) :=
  (NatTrans.mono_iff_mono_app _).2 fun n => (mono_iff_injective _).2 fun _ _ h => Prod.ext
    ((mono_iff_injective _).1 (inferInstance : Mono (e.app n)) (congrArg Prod.fst h :))
    (congrArg Prod.snd h :)

/-- For a left fibration stable extension does not depend on the marking. -/
theorem leftFibrations.isStablyExtendable_iff_univ {X : SSet.{u}} {p : X ⟶ B}
    (hp : leftFibrations p) (A : C.Subcomplex) (M : Set (C _⦋1⦌)) (v : C ⟶ B) :
    IsStablyExtendable p A M v ↔ IsStablyExtendable p A Set.univ v := by
  constructor <;>
  · intro h T T' f hf _
    obtain ⟨g, hg, hgp, -⟩ := h T T' f hf fun x _ => hp.isCoCartesianEdge _
    exact ⟨g, hg, hgp, fun e _ => hp.isCoCartesianEdge _⟩

/-- Locality along a monomorphism is locality along the inclusion of its image. -/
theorem isLocalAlong_range_iff (hW : leftFibrations W.hom) (i : K ⟶ C) [Mono i] (v : C ⟶ B) :
    IsLocalAlong (Over.homMk i rfl : Over.mk (i ≫ v) ⟶ Over.mk v) W ↔
      IsLocalAlong (Over.homMk (Subcomplex.range i).ι rfl :
        Over.mk ((Subcomplex.range i).ι ≫ v) ⟶ Over.mk v) W := by
  let ε := (Over.isoMk (f := Over.mk (i ≫ v)) (g := Over.mk ((Subcomplex.range i).ι ≫ v))
    (asIso (Subcomplex.toRange i)) (Subcomplex.toRange_ι_assoc i v)).hom
  have hε := isLocalAlong_of_isIso hW ε
  have he : (Over.homMk i rfl : Over.mk (i ≫ v) ⟶ Over.mk v) =
      ε ≫ (Over.homMk (Subcomplex.range i).ι rfl :
        Over.mk ((Subcomplex.range i).ι ≫ v) ⟶ Over.mk v) :=
    Over.OverMorphism.ext (Subcomplex.toRange_ι i).symm
  rw [he]
  exact ⟨fun h => hε.of_comp_left h, fun h => hε.comp h⟩

/-- **Locality along a product, fibre by fibre.**  A left fibration over a quasicategory is local
along `e ▷ Y` if it is local along `e` at every vertex of `Y`. -/
theorem isLocalAlong_whiskerRight_of_forall_vertex [Quasicategory B] (hW : leftFibrations W.hom)
    (e : K ⟶ C) [Mono e] (G : C ⊗ Y ⟶ B)
    (h : ∀ y : Y _⦋0⦌, IsLocalAlong (Over.homMk e rfl :
      Over.mk (e ≫ lift (𝟙 C) (const y) ≫ G) ⟶ Over.mk (lift (𝟙 C) (const y) ≫ G)) W) :
    IsLocalAlong (Over.homMk (e ▷ Y) rfl : Over.mk (e ▷ Y ≫ G) ⟶ Over.mk G) W := by
  have := mono_tensorRight e Y
  have hr : Subcomplex.range (e ▷ Y) = (Subcomplex.range e).unionProd ⊥ := by
    ext Δ ⟨c, y⟩
    refine Iff.trans ⟨?_, ?_⟩ (Subcomplex.mem_unionProd_iff _ _ _).symm
    · rintro ⟨⟨a, b⟩, hab⟩
      exact Or.inr ⟨a, congrArg Prod.fst hab⟩
    · rintro (hy | ⟨a, ha⟩)
      · exact (hy : False).elim
      · exact ⟨(a, y), Prod.ext ha rfl⟩
  rw [isLocalAlong_range_iff hW, hr, isLocalAlong_iff_isStablyExtendable _ _ hW,
    ← hW.isStablyExtendable_iff_univ _ (markProd Set.univ Set.univ)]
  exact IsStablyExtendable.of_forall_vertex hW.isCoCartesianFibration fun y =>
    (isLocalAlong_iff_isStablyExtendable _ _ hW).1 ((isLocalAlong_range_iff hW e _).1 (h y))

/-- A left fibration over a quasicategory is local along the section at a left anodyne vertex of
the first factor of a product. -/
theorem isLocalAlong_lift_const [Quasicategory B] (hW : leftFibrations W.hom) {c : C _⦋0⦌}
    (hc : leftAnodyne (const c : Δ[0] ⟶ C)) (G : C ⊗ Y ⟶ B) :
    IsLocalAlong (Over.homMk (lift (const c) (𝟙 Y)) rfl :
      Over.mk (lift (const c) (𝟙 Y) ≫ G) ⟶ Over.mk G) W := by
  let η : Y ≅ Δ[0] ⊗ Y :=
    { hom := lift (stdSimplex.isTerminalObj₀.from Y) (𝟙 Y)
      inv := snd _ _
      hom_inv_id := lift_snd _ _
      inv_hom_id := CartesianMonoidalCategory.hom_ext _ _
        (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp) }
  have : Mono (const c : Δ[0] ⟶ C) :=
    ⟨fun _ _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have h := isLocalAlong_whiskerRight_of_forall_vertex hW (const c : Δ[0] ⟶ C) G fun y =>
    isLocalAlong_of_leftAnodyne _ hc hW
  have hη : η.hom ≫ (const c : Δ[0] ⟶ C) ▷ Y = lift (const c) (𝟙 Y) := by
    rw [lift_whiskerRight, comp_const]
  let ε := (Over.isoMk (f := Over.mk (lift (const c) (𝟙 Y) ≫ G))
    (g := Over.mk ((const c : Δ[0] ⟶ C) ▷ Y ≫ G)) η
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ G) hη))).hom
  convert (isLocalAlong_of_isIso hW ε).comp h using 1
  exact Over.OverMorphism.ext hη.symm

/-- Locality cancels to the middle of three maps when both composites of neighbours have it. -/
theorem IsLocalAlong.of_two_out_of_six {T₀ T₁ T₂ T₃ : Over B} {f : T₀ ⟶ T₁} {g : T₁ ⟶ T₂}
    {h : T₂ ⟶ T₃} (hfg : IsLocalAlong (f ≫ g) W) (hgh : IsLocalAlong (g ≫ h) W) :
    IsLocalAlong g W := by
  rw [isLocalAlong_iff_isEquivalence_precomp] at hfg hgh ⊢
  rw [precomp_comp] at hfg hgh
  exact IsEquivalence.of_two_out_of_six hgh hfg

/-- **Descent along a diagram from descent along its pairings.**  Let `j : K ⟶ B`, let `e : K ⟶ C`
and `e' : B ⟶ D` be the bases of cones with left anodyne apexes `c` and `d`, `φ` a map of cones
over `j`, `G₁` a family on `C` whose value at `c` is the identity of `B` and `G₂` one on `D` whose
value at `d` is `j`, with the same value `μ` on the bases.  A left fibration with descent along
the cone of every point and along that of every value of `j`, restricted along `φ`, is local
along `j`. -/
theorem isLocalAlong_of_productDescent [Quasicategory B] (hW : leftFibrations W.hom) (j : K ⟶ B)
    (e : K ⟶ C) [Mono e] (e' : B ⟶ D) {c : C _⦋0⦌} (hc : leftAnodyne (const c : Δ[0] ⟶ C))
    {d : D _⦋0⦌} (hd : leftAnodyne (const d : Δ[0] ⟶ D)) (φ : C ⟶ D) (hφd : φ.app _ c = d)
    (hφ : e ≫ φ = j ≫ e') (G₁ : C ⊗ B ⟶ B) (G₂ : D ⊗ K ⟶ B)
    (h₁ : lift (const c) (𝟙 B) ≫ G₁ = 𝟙 B) (h₂ : lift (const d) (𝟙 K) ≫ G₂ = j)
    (hG : e ▷ B ≫ G₁ = lift (snd K B ≫ e') (fst K B) ≫ G₂)
    (hpoint : ∀ b : B _⦋0⦌, IsLocalAlong (Over.homMk e rfl :
      Over.mk (e ≫ lift (𝟙 C) (const b) ≫ G₁) ⟶ Over.mk (lift (𝟙 C) (const b) ≫ G₁)) W)
    (hvalue : ∀ x : K _⦋0⦌, IsLocalAlong (Over.homMk e rfl :
      Over.mk (e ≫ lift (𝟙 C) (const x) ≫ φ ▷ K ≫ G₂) ⟶
        Over.mk (lift (𝟙 C) (const x) ≫ φ ▷ K ≫ G₂)) W) :
    IsLocalAlong (Over.homMk j : Over.mk j ⟶ Over.mk (𝟙 B)) W := by
  -- the family on the cone of the points, and the one of the values of `j`
  let F₁ : Over.mk G₁ ⟶ Over.mk (𝟙 B) := Over.homMk G₁ (Category.comp_id _)
  let F₂ : Over.mk G₂ ⟶ Over.mk (𝟙 B) := Over.homMk G₂ (Category.comp_id _)
  have hF₁ : IsLocalAlong F₁ W := by
    refine (isLocalAlong_lift_const hW hc G₁).of_comp_left ?_
    let ε := (Over.isoMk (f := Over.mk (lift (const c) (𝟙 B) ≫ G₁)) (g := Over.mk (𝟙 B))
      (Iso.refl B) h₁.symm).hom
    convert isLocalAlong_of_isIso hW ε using 1
    exact Over.OverMorphism.ext h₁
  -- the three maps
  have hfe : lift (snd K K) (fst K K ≫ j) ≫ lift (snd K B ≫ e') (fst K B) = e ▷ K ≫ φ ▷ K := by
    rw [← comp_whiskerRight, hφ, comp_whiskerRight]
    rfl
  let f : Over.mk (e ▷ K ≫ φ ▷ K ≫ G₂) ⟶ Over.mk (e ▷ B ≫ G₁) :=
    Over.homMk (lift (snd K K) (fst K K ≫ j)) (by
      change lift (snd K K) (fst K K ≫ j) ≫ e ▷ B ≫ G₁ = e ▷ K ≫ φ ▷ K ≫ G₂
      rw [hG, ← Category.assoc, hfe, Category.assoc])
  let g : Over.mk (e ▷ B ≫ G₁) ⟶ Over.mk G₂ :=
    Over.homMk (lift (snd K B ≫ e') (fst K B)) hG.symm
  have hgh : IsLocalAlong (g ≫ F₂) W := by
    have := (isLocalAlong_whiskerRight_of_forall_vertex hW e G₁ hpoint).comp hF₁
    convert this using 1
    exact Over.OverMorphism.ext hG.symm
  have hfg : IsLocalAlong (f ≫ g) W := by
    -- the cone of `K` maps to that of `B`, both with left anodyne apex
    let Φ : Over.mk (φ ▷ K ≫ G₂) ⟶ Over.mk G₂ := Over.homMk (φ ▷ K) rfl
    have hΦ : IsLocalAlong Φ W := by
      refine (isLocalAlong_lift_const hW hc (φ ▷ K ≫ G₂)).of_comp_left ?_
      have hcd : lift (const c) (𝟙 K) ≫ φ ▷ K = lift (const d) (𝟙 K) := by
        rw [lift_whiskerRight, const_comp, hφd]
      let ε := (Over.isoMk (f := Over.mk (lift (const c) (𝟙 K) ≫ φ ▷ K ≫ G₂))
        (g := Over.mk (lift (const d) (𝟙 K) ≫ G₂)) (Iso.refl K) (by
          change 𝟙 K ≫ lift (const d) (𝟙 K) ≫ G₂ = lift (const c) (𝟙 K) ≫ φ ▷ K ≫ G₂
          rw [Category.id_comp, reassoc_of% hcd])).hom
      convert (isLocalAlong_of_isIso hW ε).comp (isLocalAlong_lift_const hW hd G₂) using 1
      exact Over.OverMorphism.ext (hcd.trans (Category.id_comp _).symm)
    have hK := (isLocalAlong_whiskerRight_of_forall_vertex hW e (φ ▷ K ≫ G₂) hvalue).comp hΦ
    convert hK using 1
    exact Over.OverMorphism.ext hfe
  have hF₂ : IsLocalAlong F₂ W := (IsLocalAlong.of_two_out_of_six hfg hgh).of_comp_left hgh
  -- the diagram is the apex of the second cone
  let ε := (Over.isoMk (f := Over.mk j) (g := Over.mk (lift (const d) (𝟙 K) ≫ G₂)) (Iso.refl K)
    ((Category.id_comp _).trans h₂)).hom
  convert (isLocalAlong_of_isIso hW ε).comp ((isLocalAlong_lift_const hW hd G₂).comp hF₂) using 1
  exact Over.OverMorphism.ext (h₂.symm.trans (Category.id_comp _).symm)

end SSet
