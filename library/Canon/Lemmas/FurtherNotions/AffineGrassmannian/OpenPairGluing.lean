import Canon.Lemmas.FurtherNotions.AffineGrassmannian.TrivialisedGluing

/-!
# Gluing torsors is local

If two opens `W` and `O` cover `Y` and torsors on `W` are glued from `W ∩ O` and `D`, then torsors
on `Y` are glued from `O` and `D`.

## Main results

* `FurtherNotions.TorsorGluing.Glues.of_isOpenPair`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor (MapOver)
open BeilinsonDrinfeldGrassmannian (IsOpenPair IsBaseChange)
open scoped MonObj

namespace FurtherNotions.TorsorGluing

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y W O D D₀ D' : Over B} {jW : W ⟶ Y} {jO : O ⟶ Y}
  {iW : D₀ ⟶ W} {iO : D₀ ⟶ O} {v : D' ⟶ D₀} {l : D' ⟶ D} {i : D ⟶ W}

/-- **Gluing is local**: if `W` and `O` are an open cover of `Y`, and torsors glue on `W` from
`W ∩ O` and `D`, then they glue on `Y` from `O` and `D`. -/
theorem Glues.of_isOpenPair (h : Glues G v l iW i) (hvl : v ≫ iW = l ≫ i)
    (hD : IsPullback iW iO jW jO) (hV : IsOpenPair jW jO) :
    Glues G (v ≫ iO) l jO (i ≫ jW) where
  exists_torsor {P Q M} eP eQ := by
    let p : MapOver iO (P.pullback iO) P := .ofPullback P iO
    let e : MapOver v M (P.pullback iO) := p.lift eP v rfl
    obtain ⟨N₀, a₀, b₀, h₀⟩ := h.exists_torsor e eQ
    obtain ⟨N, q₁, q₂, h₁, h₂, w⟩ := IsBaseChange.exists_glue (a := a₀.hom) (b := p.hom)
      ⟨a₀.isPullback, a₀.act_hom⟩ ⟨p.isPullback, p.act_hom⟩ hD hV
    refine ⟨N, ⟨q₂, h₂.isPullback, h₂.act⟩, b₀.comp ⟨q₁, h₁.isPullback, h₁.act⟩, ?_⟩
    change eP.hom ≫ q₂ = eQ.hom ≫ b₀.hom ≫ q₁
    rw [← reassoc_of% h₀, w, ← MapOver.lift_hom_fst_assoc p eP v rfl]
  existsUnique_hom {P Q M} eP eQ N₁ N₂ a₁ b₁ h₁ a₂ b₂ h₂ := by
    let p : MapOver iO (P.pullback iO) P := .ofPullback P iO
    let e : MapOver v M (P.pullback iO) := p.lift eP v rfl
    have he : e.hom ≫ p.hom = eP.hom := p.lift_hom_fst eP v rfl
    let r (N : SchemeTorsor G Y) : MapOver jW (N.pullback jW) N := .ofPullback N jW
    let α {N : SchemeTorsor G Y} (a : MapOver jO P N) :
        MapOver iW (P.pullback iO) (N.pullback jW) := (r N).lift (p.comp a) iW hD.w
    have hα {N : SchemeTorsor G Y} (a : MapOver jO P N) : (α a).hom ≫ (r N).hom = p.hom ≫ a.hom :=
      (r N).lift_hom_fst _ _ _
    let β {N : SchemeTorsor G Y} (b : MapOver (i ≫ jW) Q N) : MapOver i Q (N.pullback jW) :=
      (r N).lift b i rfl
    have hβ {N : SchemeTorsor G Y} (b : MapOver (i ≫ jW) Q N) : (β b).hom ≫ (r N).hom = b.hom :=
      (r N).lift_hom_fst _ _ _
    have key {N : SchemeTorsor G Y} {a : MapOver jO P N} {b : MapOver (i ≫ jW) Q N}
        (hab : eP.hom ≫ a.hom = eQ.hom ≫ b.hom) : e.hom ≫ (α a).hom = eQ.hom ≫ (β b).hom := by
      refine (r N).isPullback.hom_ext ?_ ?_
      · rw [Category.assoc, hα, reassoc_of% he, Category.assoc, hβ, hab]
      · rw [Category.assoc, (α a).isPullback.w, reassoc_of% e.isPullback.w, hvl, Category.assoc,
          (β b).isPullback.w, reassoc_of% eQ.isPullback.w]
    obtain ⟨m, ⟨hm₁, hm₂⟩, hm⟩ := h.existsUnique_hom e eQ (α a₁) (β b₁) (key h₁) (α a₂) (β b₂)
      (key h₂)
    have hr {N : SchemeTorsor G Y} : IsBaseChange (N.pullback jW) N jW (r N).hom :=
      ⟨(r N).isPullback, (r N).act_hom⟩
    have ha₁ : IsBaseChange P N₁ jO a₁.hom := ⟨a₁.isPullback, a₁.act_hom⟩
    obtain ⟨φ, hφ₁, hφ₂⟩ := hr.exists_hom ha₁ ⟨(α a₁).isPullback, (α a₁).act_hom⟩
      ⟨p.isPullback, p.act_hom⟩ hD (hα a₁) hV (Q := N₂) (m.hom ≫ (r N₂).hom) a₂.hom
      (by rw [Category.assoc, (r N₂).isPullback.w, SchemeTorsor.Hom.hom_proj_assoc])
      a₂.isPullback.w
      (by rw [reassoc_of% m.act_hom, (r N₂).act_hom, comp_lift_assoc]; simp) a₂.act_hom
      (by rw [reassoc_of% hm₁, hα])
    refine ⟨φ, ⟨hφ₂, ?_⟩, fun ψ hψ => SchemeTorsor.hom_ext ((hr.isOpenPair ha₁ hV).hom_ext ?_
      (hψ.1.trans hφ₂.symm))⟩
    · rw [← hβ b₁, Category.assoc, hφ₁, reassoc_of% hm₂, hβ]
    · have hψ' : (SchemeTorsor.pullbackMap jW ψ).hom ≫ (r N₂).hom = (r N₁).hom ≫ ψ.hom :=
        SchemeTorsor.pullbackMap_fst ψ
      have hw : SchemeTorsor.pullbackMap jW ψ = m := hm _
        ⟨(r N₂).isPullback.hom_ext ?_ ?_, (r N₂).isPullback.hom_ext ?_ ?_⟩
      · rw [hφ₁, ← hw, hψ']
      · rw [Category.assoc, hψ', reassoc_of% hα a₁, hψ.1, hα]
      · rw [Category.assoc, SchemeTorsor.Hom.hom_proj, (α a₁).isPullback.w, (α a₂).isPullback.w]
      · rw [Category.assoc, hψ', reassoc_of% hβ b₁, hψ.2, hβ]
      · rw [Category.assoc, SchemeTorsor.Hom.hom_proj, (β b₁).isPullback.w, (β b₂).isPullback.w]

end FurtherNotions.TorsorGluing
