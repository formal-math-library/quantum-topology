/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Lifts
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Morphisms to a stack are tested on an atlas

In a stack with schematic diagonal every morphism from a scheme is representable, and a property
that descends along fppf maps holds for it as soon as it holds for its base change to an atlas.

## Main results

* `CategoryTheory.Functor.IsFiberedInGroupoids.map_isPullback`
* `CategoryTheory.Functor.HasSchematicDiagonal.exists_product`
* `CategoryTheory.Functor.isSchematicAt_of_atlas`
-/

noncomputable section

universe w v w' v' u

open CategoryTheory Limits AlgebraicGeometry

namespace CategoryTheory.Functor

section General

variable {𝒮 : Type w'} [Category.{v'} 𝒮] {𝒳 : Type w} [Category.{v} 𝒳] {p : 𝒳 ⥤ 𝒮}
  [p.IsFiberedInGroupoids]

open IsFiberedInGroupoids

/-- The projection of a category fibred in groupoids preserves fibre products. -/
theorem IsFiberedInGroupoids.map_isPullback {a b c d : 𝒳} {f : a ⟶ b} {g : a ⟶ c} {h : b ⟶ d}
    {i : c ⟶ d} (H : IsPullback f g h i) :
    IsPullback (p.map f) (p.map g) (p.map h) (p.map i) := by
  have key {s : 𝒮} (u : s ⟶ p.obj b) (v : s ⟶ p.obj c) (e : u ≫ p.map h = v ≫ p.map i) :
      ∃! w : s ⟶ p.obj a, w ≫ p.map f = u ∧ w ≫ p.map g = v := by
    let m := restrictMap p b u
    have hm : p.map m = eqToHom (restrict_obj p b u) ≫ u := map_restrictMap p b u
    obtain ⟨n, ⟨hn, hni⟩, -⟩ := existsUnique_lift i (m ≫ h) (eqToHom (restrict_obj p b u) ≫ v)
      (by rw [p.map_comp, hm, Category.assoc, Category.assoc, e])
    have hl₁ : H.lift m n hni.symm ≫ f = m := H.lift_fst _ _ _
    have hl₂ : H.lift m n hni.symm ≫ g = n := H.lift_snd _ _ _
    refine ⟨eqToHom (restrict_obj p b u).symm ≫ p.map (H.lift m n hni.symm), ⟨?_, ?_⟩, ?_⟩
    · rw [Category.assoc, ← p.map_comp, hl₁, hm, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
    · rw [Category.assoc, ← p.map_comp, hl₂, hn, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
    · rintro w ⟨hw₁, hw₂⟩
      obtain ⟨l, ⟨hl, hlf⟩, -⟩ := existsUnique_lift f m (eqToHom (restrict_obj p b u) ≫ w)
        (by rw [hm, Category.assoc, hw₁])
      have hlg : l ≫ g = n := hom_ext (p := p) i
        (by rw [p.map_comp, hl, hn, Category.assoc, hw₂])
        (by rw [Category.assoc, ← H.w, ← Category.assoc, hlf, hni])
      rw [show H.lift m n hni.symm = l from H.hom_ext (hl₁.trans hlf.symm) (hl₂.trans hlg.symm), hl,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact ⟨⟨by rw [← p.map_comp, H.w, p.map_comp]⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => (key s.fst s.snd s.condition).choose)
    (fun s => (key s.fst s.snd s.condition).choose_spec.1.1)
    (fun s => (key s.fst s.snd s.condition).choose_spec.1.2)
    (fun s w h₁ h₂ => (key s.fst s.snd s.condition).choose_spec.2 w ⟨h₁, h₂⟩)⟩⟩

/-- The product with the source of a map is the base change of the product with its target. -/
theorem isPullback_of_isLimit {x t t' c c' : 𝒳} {φ : c ⟶ x} {ψ : c ⟶ t}
    (hc : IsLimit (BinaryFan.mk φ ψ)) {φ' : c' ⟶ x} {ψ' : c' ⟶ t'}
    (hc' : IsLimit (BinaryFan.mk φ' ψ')) (m : t' ⟶ t) {n : c' ⟶ c} (hφ : n ≫ φ = φ')
    (hψ : n ≫ ψ = ψ' ≫ m) : IsPullback n ψ' ψ m := by
  refine ⟨⟨hψ⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => (BinaryFan.IsLimit.lift' hc' (s.fst ≫ φ) s.snd).1) (fun s => ?_)
    (fun s => (BinaryFan.IsLimit.lift' hc' (s.fst ≫ φ) s.snd).2.2) (fun s w h₁ h₂ => ?_)⟩⟩
  · refine BinaryFan.IsLimit.hom_ext hc ?_ ?_
    · change (_ ≫ n) ≫ φ = s.fst ≫ φ
      rw [Category.assoc, hφ]
      exact (BinaryFan.IsLimit.lift' hc' (s.fst ≫ φ) s.snd).2.1
    · change (_ ≫ n) ≫ ψ = s.fst ≫ ψ
      rw [Category.assoc, hψ, s.condition, ← Category.assoc]
      exact congrArg (· ≫ m) (BinaryFan.IsLimit.lift' hc' (s.fst ≫ φ) s.snd).2.2
  · refine BinaryFan.IsLimit.hom_ext hc' ?_ ?_
    · refine Eq.trans ?_ (BinaryFan.IsLimit.lift' hc' (s.fst ≫ φ) s.snd).2.1.symm
      change w ≫ φ' = s.fst ≫ φ
      rw [← hφ, ← Category.assoc, h₁]
    · exact h₂.trans (BinaryFan.IsLimit.lift' hc' (s.fst ≫ φ) s.snd).2.2.symm

end General

section Scheme

open IsFiberedInGroupoids

variable {B : Scheme.{u}} {𝒳 : Type w} [Category.{u} 𝒳] {p : 𝒳 ⥤ Over B}
  [p.IsFiberedInGroupoids]

set_option backward.isDefEq.respectTransparency.types false in
/-- In a stack with schematic diagonal two objects have a product. -/
theorem HasSchematicDiagonal.exists_product {P : MorphismProperty Scheme.{u}}
    (hΔ : p.HasSchematicDiagonal P) (x t : 𝒳) :
    ∃ (c : 𝒳) (φ : c ⟶ x) (ψ : c ⟶ t), Nonempty (IsLimit (BinaryFan.mk φ ψ)) := by
  let Q : Over B := Over.mk (pullback.fst (p.obj x).hom (p.obj t).hom ≫ (p.obj x).hom)
  let q₁ : Q ⟶ p.obj x := Over.homMk (pullback.fst _ _) rfl
  let q₂ : Q ⟶ p.obj t := Over.homMk (pullback.snd _ _) pullback.condition.symm
  have ha : p.obj (restrict p x q₁) = Q := restrict_obj p x q₁
  have hb : p.obj (restrict p t q₂) = Q := restrict_obj p t q₂
  obtain ⟨c, α, β, hαβ, -, huniv⟩ := hΔ _ _ (ha.trans hb.symm)
  let φ' : c ⟶ x := α ≫ restrictMap p x q₁
  let ψ' : c ⟶ t := β ≫ restrictMap p t q₂
  have key (z : 𝒳) (f : z ⟶ x) (g : z ⟶ t) : ∃! χ : z ⟶ c, χ ≫ φ' = f ∧ χ ≫ ψ' = g := by
    let l : p.obj z ⟶ Q := Over.homMk
      (pullback.lift (p.map f).left (p.map g).left ((Over.w _).trans (Over.w _).symm))
      ((pullback.lift_fst_assoc _ _ _ _).trans (Over.w _))
    have hl₁ : l ≫ q₁ = p.map f := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
    have hl₂ : l ≫ q₂ = p.map g := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
    obtain ⟨χ, ⟨h₁, h₂⟩, hu⟩ := huniv z (toRestrict f l hl₁) (toRestrict g l hl₂) (by simp)
    refine ⟨χ, ⟨by rw [← Category.assoc, h₁, toRestrict_comp],
      by rw [← Category.assoc, h₂, toRestrict_comp]⟩, fun χ' ⟨h₁', h₂'⟩ => hu χ' ?_⟩
    have hbase : p.map (χ' ≫ α) ≫ eqToHom ha = l := by
      refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
      · refine Eq.trans ?_ (congrArg (fun v => v.left) hl₁).symm
        have := congrArg (fun v => (p.map v).left) h₁'
        simpa [φ', q₁, map_restrictMap] using this
      · refine Eq.trans ?_ (congrArg (fun v => v.left) hl₂).symm
        have := congrArg (fun v => (p.map v).left) h₂'
        simpa [ψ', q₂, map_restrictMap, ← hαβ] using this
    refine ⟨restrict_hom_ext ?_ ?_, restrict_hom_ext ?_ ?_⟩
    · simp [← hbase]
    · rw [toRestrict_comp, Category.assoc]
      exact h₁'
    · simp [← hbase, ← hαβ]
    · rw [toRestrict_comp, Category.assoc]
      exact h₂'
  exact ⟨c, φ', ψ', ⟨BinaryFan.IsLimit.mk _
    (fun f g => (key _ f g).choose)
    (fun f g => (key _ f g).choose_spec.1.1) (fun f g => (key _ f g).choose_spec.1.2)
    (fun f g χ h₁ h₂ => (key _ f g).choose_spec.2 χ ⟨h₁, h₂⟩)⟩⟩

/-- Products with the two ends of a map give a fibre square of schemes. -/
theorem isPullback_map_left {x t t' c c' : 𝒳} {φ : c ⟶ x} {ψ : c ⟶ t}
    (hc : IsLimit (BinaryFan.mk φ ψ)) {φ' : c' ⟶ x} {ψ' : c' ⟶ t'}
    (hc' : IsLimit (BinaryFan.mk φ' ψ')) (m : t' ⟶ t) {n : c' ⟶ c} (hφ : n ≫ φ = φ')
    (hψ : n ≫ ψ = ψ' ≫ m) :
    IsPullback (p.map n).left (p.map ψ').left (p.map ψ).left (p.map m).left :=
  (IsFiberedInGroupoids.map_isPullback (isPullback_of_isLimit hc hc' m hφ hψ)).map (Over.forget B)

/-- **A morphism to a stack has a property as soon as its base change to an atlas has it**, if the
property descends along fppf maps. -/
theorem isSchematicAt_of_atlas {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (hΔ : p.HasSchematicDiagonal ⊤) {x a c : 𝒳} (ha : p.IsSchematicAt (@Smooth ⊓ @Surjective) a)
    {φ : c ⟶ x} {ψ : c ⟶ a} (hc : IsLimit (BinaryFan.mk φ ψ)) (h : P (p.map ψ).left) :
    p.IsSchematicAt P x := fun t => by
  obtain ⟨c', φ', ψ', ⟨hc'⟩⟩ := hΔ.exists_product x t
  obtain ⟨d, δa, δt, ⟨hd⟩, hsm, hsurj⟩ := ha t
  obtain ⟨e, φe, ψe, ⟨he⟩⟩ := hΔ.exists_product x d
  refine ⟨c', φ', ψ', ⟨hc'⟩, ?_⟩
  obtain ⟨n, hn₁, hn₂⟩ := BinaryFan.IsLimit.lift' hc φe (ψe ≫ δa)
  obtain ⟨n', hn₁', hn₂'⟩ := BinaryFan.IsLimit.lift' hc' φe (ψe ≫ δt)
  have h₁ : P (p.map ψe).left :=
    P.of_isPullback (isPullback_map_left (p := p) hc he δa hn₁ hn₂) h
  have : Smooth (p.map δt).left := hsm
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    (isPullback_map_left (p := p) hc' he δt hn₁' hn₂').flip ⟨⟨hsurj, inferInstance⟩, inferInstance⟩
    h₁

end Scheme

end CategoryTheory.Functor
