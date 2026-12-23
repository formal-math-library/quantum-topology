/-
Open weights and lower factors of renamed slab foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.LevelFitting
import Canon.Lemmas.LinkPoly.FoamEvaluation.RenameMap

/-!
# Open weights under renaming

Data at a level are moved with a bijection of the plane.  A foam renamed by the bijection has,
with the moved data, the open weight of the foam.  The lower factor of a slab foam into a web is
the factor of the web times the open weight.

* `GlFoam.LevelData.moved`: the moved data.
* `GlFoam.Foam.Relabelling.openWeight_colouringEquiv`: the invariance.
* `GlFoam.SlabFoam.lowerWeight_eq_levelGauge_mul`: the lower factor.
-/

namespace GlFoam

open Triangulation

variable {N : ℕ}

/-- The data moved by a bijection of the plane. -/
noncomputable def LevelData.moved (π : ℝ × ℝ ≃ ℝ × ℝ) (L : LevelData N) : LevelData N :=
  ⟨fun i j => (L.refs i j).map (π.prodCongr π).toEmbedding, L.mono, L.bi⟩

/-- The data at an empty level stay. -/
theorem LevelData.moved_empty (π : ℝ × ℝ ≃ ℝ × ℝ) :
    (LevelData.empty N).moved π = LevelData.empty N := by
  simp [moved, empty]

namespace Foam.Relabelling

variable {π : ℝ × ℝ ≃ ℝ × ℝ} {F G : Foam ((ℝ × ℝ) × ℝ)} (e : F.Relabelling G)
  (he : e.point = planeMap π) (c : Colouring N F)

include he

/-- The circles with moved references are as many. -/
theorem openCircleCount_colouringEquiv (i j : Fin N) (R₀ R₁ : Finset ((ℝ × ℝ) × (ℝ × ℝ))) :
    (e.colouringEquiv N c).openCircleCount i j (R₀.map (π.prodCongr π).toEmbedding)
      (R₁.map (π.prodCongr π).toEmbedding) = c.openCircleCount i j R₀ R₁ := by
  let ref : ∀ R : Finset ((ℝ × ℝ) × (ℝ × ℝ)), ↥R ≃ ↥(R.map (π.prodCongr π).toEmbedding) :=
    fun R => (π.prodCongr π).subtypeEquiv fun _ => (Finset.mem_map' _).symm
  let pos : c.PositiveSides i j ≃ (e.colouringEquiv N c).PositiveSides i j :=
    e.side.subtypeEquiv fun s =>
      ((e.isCircleSide_side c i j s).and (e.isPositiveSide_side c i j s)).symm
  refine arcCircleCount_congr (Equiv.sumCongr pos (Equiv.sumCongr (ref R₀) (ref R₁)))
    (planeMap π).injective ?_ ?_ <;> rintro (x | r | r)
  · show head G.vertex (e.side x.1) = _
    rw [e.head_side, he]
    rfl
  · rfl
  · rfl
  · show tail G.vertex (e.side x.1) = _
    rw [e.tail_side, he]
    rfl
  · rfl
  · rfl

/-- **Invariance.**  The open weight with moved data is the open weight. -/
theorem openWeight_colouringEquiv (L₀ L₁ : LevelData N) :
    (e.colouringEquiv N c).openWeight (L₀.moved π) (L₁.moved π) = c.openWeight L₀ L₁ := by
  simp only [Colouring.openWeight, Colouring.openSign, Colouring.openDenominator, LevelData.moved,
    Finset.card_map, openCircleCount_colouringEquiv e he, monochrome_colouringEquiv,
    bichrome_colouringEquiv, eulerChar_map]

end Foam.Relabelling

namespace SlabFoam

variable {Γ : PlaneWeb} {L : LevelData N}

/-- The factor below the fixed filling is one. -/
theorem colourWeight_filling {γ : Fin Γ.numEdges → Finset (Fin N)}
    (hγ : FoamBetween.IsFillable γ) :
    (FoamBetween.filling γ hγ).2.2.1.colourWeight =
      FoamBetween.upperWeight (FoamBetween.filling γ hγ).2.1
        ((FoamBetween.filling γ hγ).1.upperColouring _ (FoamBetween.filling γ hγ).2.2.1) := by
  have key : ∀ (F : FoamBetween PlaneWeb.empty Γ) (x : Colouring N F.toFoam)
      (e : F.topPigments x = γ), FoamBetween.lowerWeight F x =
        (F.glueColouring (FoamBetween.filling γ hγ).2.1 x
          ((FoamBetween.filling γ hγ).1.upperColouring _ (FoamBetween.filling γ hγ).2.2.1)
          (e.trans ((FoamBetween.filling γ hγ).2.2.2.symm.trans
            (FoamBetween.topPigments_lowerColouring _ _ _)))).colourWeight /
          (FoamBetween.filling γ hγ).2.2.1.colourWeight := by
    rintro F x rfl
    rw [FoamBetween.lowerWeight, dif_pos hγ]
  generalize FoamBetween.filling γ hγ = f at key ⊢
  have hglue : f.1.glueColouring f.2.1 (f.1.lowerColouring _ f.2.2.1)
      (f.1.upperColouring _ f.2.2.1) (f.1.topPigments_lowerColouring _ _) = f.2.2.1 :=
    (f.1.stackColouringEquiv f.2.1).symm_apply_apply f.2.2.1
  have k := key f.1 (f.1.lowerColouring _ f.2.2.1) f.2.2.2
  rw [hglue, div_self (Colouring.colourWeight_ne_zero _)] at k
  rw [FoamBetween.colourWeight_stack f.1 f.2.1 f.2.2.1, k, one_mul]

/-- **Lower factors.**  The lower factor of a coloured slab foam into a web is the factor of the
coloured web times the open weight. -/
theorem lowerWeight_eq_levelGauge_mul_openWeight (X : SlabFoam PlaneWeb.empty Γ)
    (x : Colouring N X.toFoam) (hγ : FoamBetween.IsFillable (X.topPigments x))
    (hL : L.Fits (X.topPigments x)) :
    lowerWeight X x =
      levelGauge L (X.topPigments x) * x.openWeight (LevelData.empty N) L := by
  obtain ⟨F₀, G₀, c₀, e₀, hc₀, hw, hg⟩ : ∃ (F₀ : FoamBetween PlaneWeb.empty Γ)
      (G₀ : FoamBetween Γ PlaneWeb.empty) (c₀ : Colouring N (F₀.stack G₀).toFoam)
      (e₀ : F₀.topPigments (F₀.lowerColouring G₀ c₀) = X.topPigments x),
      c₀.colourWeight = FoamBetween.upperWeight G₀ (F₀.upperColouring G₀ c₀) ∧
      lowerWeight X x = (X.glueColouring G₀.toSlab x (F₀.upperColouring G₀ c₀)
          (e₀.symm.trans (F₀.topPigments_lowerColouring G₀ c₀))).colourWeight /
        c₀.colourWeight ∧
      levelGauge L (X.topPigments x) =
        (F₀.upperColouring G₀ c₀).openWeight L (LevelData.empty N) /
          FoamBetween.upperWeight G₀ (F₀.upperColouring G₀ c₀) :=
    ⟨_, _, (FoamBetween.filling _ hγ).2.2.1, (FoamBetween.filling _ hγ).2.2.2,
      colourWeight_filling hγ, by rw [lowerWeight, dif_pos hγ], by rw [levelGauge, dif_pos hγ]⟩
  have hc := FoamBetween.isClosed_stack F₀ G₀
  obtain ⟨hl, hu⟩ := restrict_glueColouring X G₀.toSlab x (F₀.upperColouring G₀ c₀)
    (e₀.symm.trans (F₀.topPigments_lowerColouring G₀ c₀))
  set z := F₀.upperColouring G₀ c₀
  set c := X.glueColouring G₀.toSlab x z (e₀.symm.trans (F₀.topPigments_lowerColouring G₀ c₀))
  have hclosed : (X.stack G₀.toSlab).toFoam.IsClosed := isClosed_of_empty _
  have hx₀ := hasEvenSurfaces_lower (L := L) F₀ _ e₀ hγ hL.parity
  have hev : x.HasEvenSurfaces (LevelData.empty N) L := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · obtain ⟨a, ha⟩ := c.even_eulerChar_monochrome hclosed i
      obtain ⟨b, hb⟩ := c₀.even_eulerChar_monochrome hc i
      obtain ⟨d, hd⟩ := hx₀.mono i
      rw [eulerChar_monochrome_stack, hl, hu,
        PlaneWeb.IsColouring.eulerOf_monochrome (isColouring_topPigments _ _)] at ha
      rw [F₀.eulerChar_monochrome_stack G₀,
        PlaneWeb.IsColouring.eulerOf_monochrome (F₀.isColouring_topPigments _)] at hb
      refine ⟨a - b + d, ?_⟩
      simp only [LevelData.empty, Pi.zero_apply] at hd ⊢
      change _ + eulerChar G₀.toSlab.vertex (z.monochrome i) - _ = _ at hb
      erw [sub_zero] at ha hb
      simp only [z] at ha hb
      omega
    · obtain ⟨a, ha⟩ := c.even_eulerChar_bichrome hclosed i j
      obtain ⟨b, hb⟩ := c₀.even_eulerChar_bichrome hc i j
      obtain ⟨d, hd⟩ := hx₀.bi i j hij
      rw [eulerChar_bichrome_stack, hl, hu] at ha
      rw [F₀.eulerChar_bichrome_stack G₀] at hb
      have h0 := PlaneWeb.eulerOf_bichrome (X.isColouring_topPigments x) i j
      have h0' := PlaneWeb.eulerOf_bichrome
        (F₀.isColouring_topPigments (F₀.lowerColouring G₀ c₀)) i j
      change _ + eulerChar G₀.toSlab.vertex (z.bichrome i j) - _ = _ at hb
      simp only [z] at ha hb
      refine ⟨a - b + d, ?_⟩
      simp only [LevelData.empty, Pi.zero_apply] at hd ⊢
      omega
  have hA : c.openWeight (LevelData.empty N) (LevelData.empty N) =
      x.openWeight (LevelData.empty N) L * z.openWeight L (LevelData.empty N) := by
    rw [openWeight_stack (L₁ := L) (c := c)
      (fun i j _ => Colouring.isOpenArcs_of_isClosed _ i j hclosed)
      (by
        rw [hl]
        refine ⟨fun i j _ => ?_, fun i j hij => ?_⟩
        · obtain ⟨e₀, e₁⟩ := startsAt_endsAt_of_empty_bottom X x i j
          rw [e₀, e₁]
          exact isLevelReference_empty
        · obtain ⟨e₀, e₁⟩ := X.endsAt_startsAt_top x (i := i) (j := j)
          rw [e₀, e₁]
          exact hL.refs i j hij)
      (fun i j _ => by
        obtain ⟨e₀, e₁⟩ := startsAt_endsAt_of_empty_top G₀.toSlab z i j
        rw [hu, e₀, e₁]
        exact isLevelReference_empty)
      (by rw [hl]; exact hev), hl, hu]
  rw [hw, ← Colouring.openWeight_empty _ hclosed, hA, hg]
  rw [hc₀]
  ring

end SlabFoam

end GlFoam
