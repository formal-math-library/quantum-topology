import Canon.Lemmas.InfinityCat.CoCartesianSectionsUniversal
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PairsMap

/-!
# Initial commas inside a part closed under leaving arrows

Let `z : Z ⟶ K` be a monomorphism and a left fibration.  The arrows of `K` out of a vertex of `Z`
are those of `Z`, so the comma of `z₀ : T ⟶ Z` under a vertex is the comma of `z₀ ≫ z` under its
image, and an initial arrow of the latter is one of the former.

## Main results

* `InfinityCat.exists_arrow_leftAnodyne_of_mono`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

variable {M K Z T : SSet.{u}}

/-- The homotopy of a family of arrows followed by a map. -/
theorem toHomotopy_comp_ihom_map (g : M ⟶ (ihom Δ[1]).obj Z) (z : Z ⟶ K) :
    toHomotopy (g ≫ (ihom Δ[1]).map z) = toHomotopy g ≫ z := by
  rw [toHomotopy, toHomotopy, MonoidalClosed.uncurry_natural_right, Category.assoc]

/-- The sources of arrows followed by a map. -/
theorem ihom_map_comp_source (z : Z ⟶ K) : (ihom Δ[1]).map z ≫ source K = source Z ≫ z := by
  rw [← Category.id_comp ((ihom Δ[1]).map z), comp_source, toHomotopy_comp_ihom_map,
    ← Category.assoc, ← comp_source, Category.id_comp]

/-- The ends of arrows followed by a map. -/
theorem ihom_map_comp_target (z : Z ⟶ K) : (ihom Δ[1]).map z ≫ target K = target Z ≫ z := by
  rw [← Category.id_comp ((ihom Δ[1]).map z), comp_target, toHomotopy_comp_ihom_map,
    ← Category.assoc, ← comp_target, Category.id_comp]

/-- **Initial arrows of a part closed under leaving arrows.** -/
theorem exists_arrow_leftAnodyne_of_mono {z : Z ⟶ K} [Mono z] (hz : SSet.leftFibrations z)
    (z₀ : T ⟶ Z) (y : Z _⦋0⦌) (g : Δ[0] ⟶ (ihom Δ[1]).obj K) (w : Δ[0] ⟶ T)
    (hg : SSet.const (z.app _ y) = g ≫ source K) (hw : g ≫ target K = w ≫ z₀ ≫ z)
    (hv : SSet.leftAnodyne (pullback.lift (pullback.lift (𝟙 _) g ((Category.id_comp _).trans hg)) w
      ((pullback.lift_snd_assoc _ _ _ _).trans hw) :
        Δ[0] ⟶ pullback (outArrows (SSet.const (z.app _ y) : Δ[0] ⟶ K)).hom (z₀ ≫ z))) :
    ∃ (g' : Δ[0] ⟶ (ihom Δ[1]).obj Z) (hg' : SSet.const y = g' ≫ source Z)
      (hw' : g' ≫ target Z = w ≫ z₀), g' ≫ (ihom Δ[1]).map z = g ∧
      SSet.leftAnodyne (pullback.lift (pullback.lift (𝟙 _) g' ((Category.id_comp _).trans hg')) w
        ((pullback.lift_snd_assoc _ _ _ _).trans hw') :
          Δ[0] ⟶ pullback (outArrows (SSet.const y : Δ[0] ⟶ Z)).hom z₀) := by
  let PK := pullback (outArrows (SSet.const (z.app _ y) : Δ[0] ⟶ K)).hom (z₀ ≫ z)
  let PZ := pullback (outArrows (SSet.const y : Δ[0] ⟶ Z)).hom z₀
  -- the arrows of the comma lift
  let a : PK ⟶ (ihom Δ[1]).obj K := pullback.fst _ _ ≫ pullback.snd _ _
  have ha : ι₀ ≫ toHomotopy a = (SSet.const y : PK ⟶ Z) ≫ z := by
    rw [← comp_source, Category.assoc, ← pullback.condition, const_comp, comp_const, comp_const]
  obtain ⟨H, hH₀, hH⟩ : ∃ H : PK ⊗ Δ[1] ⟶ Z, ι₀ ≫ H = SSet.const y ∧ H ≫ z = toHomotopy a := by
    have := leftAnodyne_ι₀ PK z hz
    have sq : CommSq (SSet.const y : PK ⟶ Z) ι₀ z (toHomotopy a) := ⟨ha.symm⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  let a' : PK ⟶ (ihom Δ[1]).obj Z := toArrows H
  have ha' : a' ≫ (ihom Δ[1]).map z = a := toHomotopy_injective (by
    rw [toHomotopy_comp_ihom_map, toHomotopy_toArrows, hH])
  have hcond : a' ≫ target Z = pullback.snd _ _ ≫ z₀ := by
    rw [← cancel_mono z, Category.assoc, ← ihom_map_comp_target, reassoc_of% ha', Category.assoc]
    simp only [Category.assoc]
    exact pullback.condition
  let Φ : PZ ⟶ PK := pullback.lift
    (pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _)
      ((pullback.fst _ _ ≫ pullback.snd _ _) ≫ (ihom Δ[1]).map z) (by
        refine Eq.trans ?_ ((congrArg (_ ≫ ·) (ihom_map_comp_source z).symm).trans
          (Category.assoc _ _ _).symm)
        exact (congrArg (_ ≫ ·) (const_comp y z).symm).trans ((Category.assoc _ _ _).trans
          ((congrArg (pullback.fst _ _ ≫ ·) (pullback.condition_assoc z)).trans
            (Category.assoc _ _ _).symm))))
    (pullback.snd _ _) (by
      refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
      rw [Category.assoc _ ((ihom Δ[1]).map z), ihom_map_comp_target, ← Category.assoc]
      exact ((congrArg (· ≫ z) ((Category.assoc _ _ _).trans pullback.condition)).trans
        (Category.assoc _ _ _)))
  let Ψ : PK ⟶ PZ := pullback.lift
    (pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) a' (by
      rw [comp_source, toHomotopy_toArrows, hH₀, comp_const]))
    (pullback.snd _ _) ((pullback.lift_snd_assoc _ _ _ _).trans hcond)
  have hΨΦ : Ψ ≫ Φ = 𝟙 PK := by
    refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
    · simp only [Φ, Ψ, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        Category.id_comp]
    · simp only [Φ, Ψ, Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
        pullback.lift_snd_assoc, Category.id_comp, ha']
      rfl
    · simp only [Φ, Ψ, Category.assoc, pullback.lift_snd, Category.id_comp]
  have hmono : ∀ {N : SSet.{u}} (p p' : N ⟶ PZ), p ≫ Φ = p' ≫ Φ → p = p' := fun p p' h => by
    refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · refine toHomotopy_injective ((cancel_mono z).1 ?_)
      rw [← toHomotopy_comp_ihom_map, ← toHomotopy_comp_ihom_map]
      refine congrArg toHomotopy ?_
      have := h =≫ (pullback.fst _ _ ≫ pullback.snd _ _)
      simpa only [Φ, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd] using this
    · have := h =≫ pullback.snd _ _
      simpa only [Φ, Category.assoc, pullback.lift_snd] using this
  let v : (Δ[0] : SSet.{u}) ⟶ PK := pullback.lift
    (pullback.lift (𝟙 _) g ((Category.id_comp _).trans hg)) w
    ((pullback.lift_snd_assoc _ _ _ _).trans hw)
  have hva : v ≫ a = g := by
    simp only [v, a]
    rw [pullback.lift_fst_assoc, pullback.lift_snd]
  refine ⟨v ≫ a', ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, comp_source, toHomotopy_toArrows, hH₀, comp_const]
  · rw [Category.assoc, hcond]
    exact pullback.lift_snd_assoc _ _ _ _
  · rw [Category.assoc, ha', hva]
  · refine (MorphismProperty.arrow_mk_iso_iff _ (Arrow.isoMk (f := Arrow.mk v)
      (g := Arrow.mk (pullback.lift (pullback.lift (𝟙 _) (v ≫ a') _) w _ : Δ[0] ⟶ PZ)) (Iso.refl _)
      ({ hom := Ψ, inv := Φ, hom_inv_id := hΨΦ,
         inv_hom_id := hmono _ _ (by rw [Category.assoc, hΨΦ, Category.comp_id, Category.id_comp]) } :
        PK ≅ PZ) ?_)).1 hv
    change 𝟙 _ ≫ _ = v ≫ Ψ
    rw [Category.id_comp]
    refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp only [Ψ, Arrow.mk_hom, Category.assoc, pullback.lift_fst,
        pullback.lift_snd]
    · simp only [Ψ, v, Arrow.mk_hom, Category.assoc, pullback.lift_snd]

end InfinityCat
