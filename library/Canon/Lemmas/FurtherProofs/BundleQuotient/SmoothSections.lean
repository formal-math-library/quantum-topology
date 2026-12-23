/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.OpenCover
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Sections
import Canon.Lemmas.FurtherProofs.BundleProducts.Points
import Canon.Lemmas.StatementNotions.RankOne

/-!
# Sections of line bundles from smooth charts

Sections of a line bundle over the charts of a stack that agree on all objects over two charts come
from exactly one global section.

## Main results

* `AlgebraicGeometry.IsSmoothCover.eq_of_restrictSection_eq`: sections are determined on the objects
  over the charts.
* `AlgebraicGeometry.IsSmoothCover.existsUnique_mem_sections`: **sections from a smooth cover.**
-/

noncomputable section

universe u w

open CategoryTheory Limits StatementNotions
open AlgebraicGeometry.Scheme.Modules hiding pullback

namespace AlgebraicGeometry

open Functor.IsFiberedInGroupoids in
/-- Maps of a category fibred in groupoids have base changes. -/
theorem exists_isPullback_map {B : Scheme.{u}} {Y : Type w} [Category.{u} Y] {p : Y ⥤ Over B}
    [p.IsFiberedInGroupoids] {a b c : Y} (f : a ⟶ b) (g : c ⟶ b) :
    ∃ (d : Y) (f' : d ⟶ c) (g' : d ⟶ a), g' ≫ f = f' ≫ g ∧
      IsPullback (p.map g').left (p.map f').left (p.map f).left (p.map g).left := by
  let R : Over B := Over.mk (pullback.snd (p.map f).left (p.map g).left ≫ (p.obj c).hom)
  let k : R ⟶ p.obj c := Over.homMk (pullback.snd _ _)
  let k' : R ⟶ p.obj a := Over.homMk (pullback.fst _ _) (by
    change _ = pullback.snd _ _ ≫ _
    rw [← Over.w (p.map f), pullback.condition_assoc, Over.w])
  let ε : p.obj (restrict p c k) ⟶ R := eqToHom (restrict_obj p c k)
  obtain ⟨g', ⟨hg, hg'⟩, -⟩ := existsUnique_lift (p := p) f (restrictMap p c k ≫ g) (ε ≫ k') (by
    rw [p.map_comp, map_restrictMap, Category.assoc, Category.assoc]
    exact congrArg (ε ≫ ·) (Over.OverMorphism.ext pullback.condition))
  have : IsIso ε.left := inferInstanceAs (IsIso ((Over.forget B).map (eqToHom _)))
  refine ⟨_, restrictMap p c k, g', hg', ?_⟩
  rw [hg, map_restrictMap]
  exact .of_iso (IsPullback.of_hasPullback _ _) (asIso ε.left).symm (.refl _) (.refl _) (.refl _)
    (by simp [k', ε]) (by simp [k, ε]) (by simp) (by simp)

namespace IsSmoothCover

variable {k : Type u} [Field k] {Y : Type w} [Category.{u} Y]
  {p : Y ⥤ Over (Spec (CommRingCat.of k))} [p.IsFiberedInGroupoids] {I : Type u} {x : I → Y}
  (hx : IsSmoothCover p x) {L : StackModule p} (hL : L.IsLineBundle)

include hx

/-- Each point of the base of an object has a small neighbourhood onto which an object over a chart
maps smoothly. -/
theorem exists_smooth_surjective {y : Y} {s : (p.obj y).left} {U : (p.obj y).left.Opens}
    (hs : s ∈ U) : ∃ (v : Y) (m : v ⟶ y) (i : I) (w : Y) (_ : w ⟶ x i) (ψ : w ⟶ v),
      IsOpenImmersion (p.map m).left ∧ s ∈ Set.range (p.map m).left ∧
        Set.range (p.map m).left ⊆ U ∧ Smooth (p.map ψ).left ∧ Surjective (p.map ψ).left := by
  obtain ⟨i, c₀, φ₀, g, ⟨t, rfl⟩⟩ := hx.exists_hom y s
  obtain ⟨c, φ, ψ, ⟨hc⟩, hψ⟩ := hx.isSchematicAt i y
  have hψ : Smooth (p.map ψ).left := hψ
  let u := hc.lift (BinaryFan.mk φ₀ g)
  have hu : u ≫ ψ = g := hc.fac _ ⟨.right⟩
  let V : (p.obj y).left.Opens := ⟨Set.range (p.map ψ).left, (p.map ψ).left.isOpenMap.isOpen_range⟩
  obtain ⟨v, m, -, hm, hsm, hmU⟩ := exists_isAffine_mem (p := p) y (U := U ⊓ V)
    ⟨hs, (p.map u).left t, by rw [← hu]; simp⟩
  obtain ⟨w, ψ', f, hf, h⟩ := exists_isPullback_map (p := p) ψ m
  refine ⟨v, m, i, w, f ≫ φ, ψ', hm, hsm, fun r hr => (hmU hr).1, ?_, ⟨fun r => ?_⟩⟩
  · exact MorphismProperty.of_isPullback (P := @Smooth) h hψ
  · obtain ⟨q, hq⟩ := (hmU ⟨r, rfl⟩).2
    obtain ⟨q', -, hq'⟩ := Scheme.exists_preimage_of_isPullback h q r hq
    exact ⟨q', hq'⟩

include hL

/-- Sections that agree on the objects over the charts are equal. -/
theorem eq_of_restrictSection_eq {y : Y} {s s' : Γ(L.obj y, ⊤)}
    (h : ∀ {z : Y} {i : I} (_ : z ⟶ x i) (g : z ⟶ y),
      restrictSection L g s = restrictSection L g s') : s = s' := by
  refine StackModule.eq_of_openCover fun q => ?_
  obtain ⟨v, m, i, w, φ, ψ, hm, hq, -, hψ, hψ'⟩ := hx.exists_smooth_surjective
    (U := ⊤) (show q ∈ ⊤ from trivial)
  refine ⟨v, m, hm, hq, sub_eq_zero.1 (StackModule.eq_zero_of_restrictSection hL ψ ?_)⟩
  have h1 := h φ (ψ ≫ m)
  rw [restrictSection_comp ψ hL, restrictSection_comp ψ hL] at h1
  refine (map_sub (L.pullSection ψ (U := ⊤) (V := ⊤) le_rfl) _ _).trans (sub_eq_zero.2 h1)

/-- **Sections of a line bundle from a smooth cover.** -/
theorem existsUnique_mem_sections
    (e : ∀ i, Γ(L.obj (x i), ⊤)) (he : ∀ {z : Y} {i j : I} (f : z ⟶ x i) (g : z ⟶ x j),
      restrictSection L f (e i) = restrictSection L g (e j)) :
    ∃! τ, τ ∈ L.sections ∧ ∀ i, τ (x i) = e i := by
  have key (y : Y) : ∃ t : Γ(L.obj y, ⊤), ∀ {z : Y} {i : I} (f : z ⟶ x i) (g : z ⟶ y),
      restrictSection L g t = restrictSection L f (e i) := by
    have hloc (q : (p.obj y).left) : ∃ (v : Y) (m : v ⟶ y) (t : Γ(L.obj v, ⊤)),
        IsOpenImmersion (p.map m).left ∧ q ∈ Set.range (p.map m).left ∧
          ∀ {z : Y} {i : I} (f : z ⟶ x i) (g : z ⟶ v),
            restrictSection L g t = restrictSection L f (e i) := by
      obtain ⟨U, hq, b, hb⟩ :=
        (StatementNotions.isInvertible_of_rank_one (hL.isLocallyFree y)).exists_isGenerator q
      obtain ⟨v, m, i, w, φ, ψ, hm, hqm, hmU, hψ, hψ'⟩ := hx.exists_smooth_surjective hq
      have hb' : IsGenerator (L.obj v) (L.pullSection m (V := ⊤) (fun r _ => hmU ⟨r, rfl⟩) b) :=
        StackModule.isGenerator_pullSection _ hL hb
      obtain ⟨t, ht, -⟩ := StackModule.existsUnique_restrictSection_eq hL ψ
        (isGenerator_restrictSection hL ψ hb') (x := restrictSection L φ (e i)) fun f g _ => by
          rw [← restrictSection_comp f hL, ← restrictSection_comp g hL, he]
      refine ⟨v, m, t, hm, hqm, fun {z j} f g => ?_⟩
      obtain ⟨d, f', g', h, hd⟩ := exists_isPullback_map (p := p) ψ g
      have : Smooth (p.map f').left := MorphismProperty.of_isPullback (P := @Smooth) hd hψ
      have : Surjective (p.map f').left := MorphismProperty.of_isPullback (P := @Surjective) hd hψ'
      refine sub_eq_zero.1 (StackModule.eq_zero_of_restrictSection hL f' ?_)
      refine (map_sub (L.pullSection f' (U := ⊤) (V := ⊤) le_rfl) _ _).trans (sub_eq_zero.2 ?_)
      change restrictSection L f' (restrictSection L g t) =
        restrictSection L f' (restrictSection L f (e j))
      rw [← restrictSection_comp f' hL, ← h, restrictSection_comp g' hL, ht,
        ← restrictSection_comp g' hL, ← restrictSection_comp f' hL, he]
    choose v m t hm hq ht using hloc
    obtain ⟨t₀, ht₀, -⟩ := StackModule.existsUnique_of_openCover hL m (fun q => ⟨q, hq q⟩) t
      fun {q q' z} f g _ h => hx.eq_of_restrictSection_eq hL fun {z' i} f' g' => by
        rw [← restrictSection_comp g' hL, ← restrictSection_comp g' hL, ht q f', ht q' f']
    refine ⟨t₀, fun {z i} f g => StackModule.eq_of_openCover fun r => ?_⟩
    let q := (p.map g).left r
    obtain ⟨z', n, -, hn, hr, hn'⟩ := exists_isAffine_mem (p := p) z (s := r)
      (U := (p.map g).left ⁻¹ᵁ (p.map (m q)).left.opensRange) (hq q)
    obtain ⟨l, hl⟩ := Functor.exists_lift_of_range_subset (p := p) (m q) (n ≫ g) (by
      rintro _ ⟨r', rfl⟩
      rw [p.map_comp, Over.comp_left]
      exact hn' ⟨r', rfl⟩)
    exact ⟨z', n, hn, hr, by rw [← restrictSection_comp n hL, ← hl, restrictSection_comp l hL, ht₀,
      ht q (n ≫ f) l, restrictSection_comp n hL]⟩
  choose τ hτ using key
  refine ⟨τ, ⟨StackModule.mem_sections_iff.2 fun {y' y} f => hx.eq_of_restrictSection_eq hL
      fun {z i} f' g => ?_, fun i => hx.eq_of_restrictSection_eq hL fun {z j} f g => ?_⟩,
    fun τ' ⟨h, h'⟩ => funext fun y => hx.eq_of_restrictSection_eq hL fun {z i} f g => ?_⟩
  · rw [← restrictSection_comp g hL, hτ y f', hτ y' f']
  · rw [hτ (x i) f, he]
  · rw [hτ y f, StackModule.mem_sections_iff.1 h, ← h' i, StackModule.mem_sections_iff.1 h]

end IsSmoothCover

end AlgebraicGeometry
