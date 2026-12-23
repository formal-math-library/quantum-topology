import Canon.Lemmas.InfinityCat.CommaFinal
import Canon.Lemmas.InfinityCat.Descent.RightPairing
import Canon.Lemmas.InfinityCat.Descent.SectionFamilies

/-!
# Terminal pairings as objects over a section

A terminal pairing between the family of the images of objects under a map to the coCartesian
sections and one of these sections is a strongly final object of the comma category over that
section, and its arrow has the cylinder of the pairing as its family.

## Main results

* `InfinityCat.exists_isStronglyFinal_of_isTerminalPairing`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {A I S X : SSet.{u}} {p : X ⟶ S} {g : I ⊗ Δ[0] ⟶ S} {ι : I ⟶ S}

/-- The shuffle of the factors of the cylinders on boundaries. -/
def pairingShuffle (B : SSet.{u}) : Δ[1] ⊗ (I ⊗ B) ⟶ (B ⊗ Δ[1]) ⊗ I :=
  lift (lift (snd _ _ ≫ snd _ _) (fst _ _)) (snd _ _ ≫ fst _ _)

/-- The inverse of the shuffle. -/
def pairingShuffleInv (B : SSet.{u}) : (B ⊗ Δ[1]) ⊗ I ⟶ Δ[1] ⊗ (I ⊗ B) :=
  lift (fst _ _ ≫ snd _ _) (lift (snd _ _) (fst _ _ ≫ fst _ _))

theorem endIncl_pairingShuffle (ε : Fin 2) (B : SSet.{u}) :
    endIncl ε (I ⊗ B) ≫ pairingShuffle B =
      lift (snd _ _ ≫ lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm ε))) (fst _ _) := by
  refine CartesianMonoidalCategory.hom_ext _ _
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_ <;> simp [pairingShuffle]

theorem whiskerRight_pairingShuffleInv (B : SSet.{u}) (ε : Fin 2) :
    lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm ε)) ▷ I ≫ pairingShuffleInv B =
      lift (snd _ _) (fst _ _) ≫ endIncl ε (I ⊗ B) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp [pairingShuffleInv]

theorem pairingShuffleInv_pairingShuffle (B : SSet.{u}) :
    pairingShuffleInv (I := I) B ≫ pairingShuffle B = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_ <;> simp [pairingShuffle, pairingShuffleInv]

theorem pairingShuffleInv_naturality {B B' : SSet.{u}} (j : B ⟶ B') :
    (j ▷ Δ[1]) ▷ I ≫ pairingShuffleInv B' =
      pairingShuffleInv B ≫ (Δ[1] : SSet.{u}) ◁ (I ◁ j) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp [pairingShuffleInv]

/-- A family of values of sections, on a pair of an edge and a degenerate edge. -/
theorem lift_snd_fst_app_one {B T : SSet.{u}} (z : B ⟶ T) (h : T ⊗ I ⟶ X) (f : I _⦋1⦌)
    (v : B _⦋0⦌) :
    (lift (snd I B ≫ z) (fst I B) ≫ h).app _ ((f, B.σ 0 v) : (I ⊗ B : SSet.{u}) _⦋1⦌) =
      h.app _ ((T.σ 0 (z.app _ v), f) : (T ⊗ I : SSet.{u}) _⦋1⦌) :=
  congrArg (h.app _) (Prod.ext (σ_naturality_apply z 0 v) rfl)

/-- **A terminal pairing is a strongly final object over the section.** -/
theorem exists_isStronglyFinal_of_isTerminalPairing (hg : g = fst _ _ ≫ ι)
    (G : A ⟶ (coCartesianSections p g : SSet.{u})) {ev : A ⊗ I ⟶ X}
    (hG : G ▷ I ≫ sectionsEval p g = ev) (dv : (coCartesianSections p g : SSet.{u}) _⦋0⦌)
    {d : I ⟶ X} (hdv : lift (SSet.const dv) (𝟙 I) ≫ sectionsEval p g = d)
    {e : A _⦋0⦌} {F : Δ[1] ⊗ I ⟶ X} (hF : IsTerminalPairing p ι ev d e F) :
    ∃ (u : (Δ[0] : SSet.{u}) ⟶ overObjects G dv)
      (φ : Δ[1] ⟶ (coCartesianSections p g : SSet.{u})),
      IsStronglyFinal (SSet.yonedaEquiv u) ∧ u ≫ overObjects.base G dv = SSet.const e ∧
        overObjects.homotopy u = snd _ _ ≫ φ ∧ φ ▷ I ≫ sectionsEval p g = F := by
  obtain ⟨⟨hF₀, hF₁, hFp⟩, hterm⟩ := hF
  have hsT := sectionsEval_comp (p := p) hg
  obtain ⟨φ, hφ₀, hφ₁, hφ⟩ := exists_edge_sectionsEval hg (G.app _ e) dv F
    (by rw [hF₀, ← hG, ← Category.assoc, lift_whiskerRight, const_comp])
    (by rw [hF₁, hdv]) hFp
  have hR₀ : ι₀ ≫ (snd (Δ[0] : SSet.{u}) _ ≫ φ) = (SSet.const e : Δ[0] ⟶ A) ≫ G := by
    rw [← Category.assoc, ι₀_snd, const_comp, hφ₀, const_comp]
  have hR₁ : ι₁ ≫ (snd (Δ[0] : SSet.{u}) _ ≫ φ) = SSet.const dv := by
    rw [← Category.assoc, ι₁_snd, const_comp, hφ₁]
  refine ⟨overObjects.mk (SSet.const e) (snd _ _ ≫ φ) hR₀ hR₁, φ, fun n σ hσ => ?_,
    overObjects.mk_base _ _ _ _, overObjects.homotopy_mk _ _ _ _, hφ⟩
  let L : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := boundaryVertex n (Fin.last (n + 1))
  have hlast : (SSet.const L : (Δ[0] : SSet.{u}) ⟶ _) ≫ σ =
      overObjects.mk (SSet.const e) (snd _ _ ≫ φ) hR₀ hR₁ := by
    rw [const_comp, hσ]
    exact SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)
  have haL : (σ ≫ overObjects.base G dv).app _ L = e := by
    have h := congrArg (fun z : (Δ[0] : SSet.{u}) ⟶ A => z.app _ (stdSimplex.obj₀Equiv.symm 0))
      (show SSet.const L ≫ σ ≫ overObjects.base G dv = SSet.const e by
        rw [← Category.assoc, hlast, overObjects.mk_base])
    rw [const_comp] at h
    simpa only [const_app_vertex] using h
  have hHlast : lift (SSet.const L) (𝟙 Δ[1]) ≫ overObjects.homotopy σ = φ := by
    have h := congrArg (fun z => lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
      overObjects.homotopy z) hlast
    rw [overObjects.homotopy_comp, overObjects.homotopy_mk, lift_whiskerRight_assoc, const_comp,
      const_app_vertex, lift_snd_assoc, Category.id_comp] at h
    exact h
  obtain ⟨b, W, hb, hW, hW₀, hW₁, hWp⟩ := hterm n (σ ≫ overObjects.base G dv)
    (pairingShuffle _ ≫ overObjects.homotopy σ ▷ I ≫ sectionsEval p g)
    (by
      rw [reassoc_of% endIncl_pairingShuffle, lift_whiskerRight_assoc, ← hG,
        lift_whiskerRight_assoc]
      refine congrArg (fun z => lift z _ ≫ _) ?_
      rw [Category.assoc]
      exact congrArg (snd _ _ ≫ ·) (overObjects.ι₀_homotopy σ))
    (by
      rw [reassoc_of% endIncl_pairingShuffle, lift_whiskerRight_assoc, ← hdv, comp_lift_assoc,
        comp_const, Category.comp_id]
      refine congrArg (fun z => lift z _ ≫ _) ?_
      rw [Category.assoc]
      exact (congrArg (snd _ _ ≫ ·) (overObjects.ι₁_homotopy σ)).trans (comp_const _ _))
    (by
      simp only [Category.assoc, hsT, whiskerRight_snd_assoc, pairingShuffle, lift_snd_assoc])
    haL
    (by
      have h : ((Δ[1] : SSet.{u}) ◁ lift (𝟙 I) (SSet.const L) ≫ pairingShuffle _) ≫
          overObjects.homotopy σ ▷ I = φ ▷ I := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp [pairingShuffle])
        rw [whiskerRight_fst, Category.assoc, whiskerRight_fst, ← hHlast, ← Category.assoc,
          ← Category.assoc (fst _ _)]
        refine congrArg (· ≫ overObjects.homotopy σ) ?_
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [pairingShuffle]
      rw [← hφ, ← h]
      simp only [Category.assoc]
      rfl)
  -- the filler
  have hvert : ∀ v : (Δ[n + 1] : SSet.{u}) _⦋0⦌, ∀ (ε : Fin 2) (f : I _⦋1⦌),
      (pairingShuffleInv Δ[n + 1] ≫ W).app _
        ((Δ[n + 1] ⊗ Δ[1] : SSet.{u}).σ 0 (v, stdSimplex.obj₀Equiv.symm ε), f) =
      (endIncl ε _ ≫ W).app _ (f, (Δ[n + 1] : SSet.{u}).σ 0 v) := fun v ε f => by
    refine congrArg (W.app _) (Prod.ext ?_ rfl)
    exact (const_app_one (A := I ⊗ Δ[n + 1]) (stdSimplex.obj₀Equiv.symm ε) _).symm
  obtain ⟨R, hR⟩ := exists_lift_sectionsEval hg (pairingShuffleInv Δ[n + 1] ≫ W)
    (by rw [Category.assoc, hWp]; simp only [pairingShuffleInv, lift_snd_assoc, lift_fst_assoc])
    (fun ⟨v, t⟩ f => by
      obtain ⟨ε, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      rw [hvert]
      match ε with
      | 0 =>
        rw [hW₀, ← hG, lift_whiskerRight_assoc, Category.assoc, lift_snd_fst_app_one]
        exact isCoCartesianEdge_sectionsEval ((b ≫ G).app _ v) f
      | 1 =>
        rw [hW₁, ← hdv, ← Category.assoc, show fst I Δ[n + 1] ≫ lift (SSet.const dv) (𝟙 I) =
          lift (snd _ _ ≫ SSet.const dv) (fst _ _) by
            rw [comp_lift, comp_const, comp_const, Category.comp_id],
          lift_snd_fst_app_one, const_app_vertex]
        exact isCoCartesianEdge_sectionsEval dv f)
  have hsw : ∀ (ε : Fin 2) (z : Δ[n + 1] ⟶ (coCartesianSections p g : SSet.{u})),
      endIncl ε _ ≫ W = lift (snd _ _ ≫ z) (fst _ _) ≫ sectionsEval p g →
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm ε)) ≫ R = z := fun ε z hz => by
    refine sectionsEval_hom_ext ?_
    rw [comp_whiskerRight_assoc, hR, reassoc_of% whiskerRight_pairingShuffleInv, hz,
      ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  have h₀ : ι₀ ≫ R = b ≫ G := hsw 0 (b ≫ G) (by
    rw [hW₀, ← hG, lift_whiskerRight_assoc, Category.assoc])
  have h₁ : ι₁ ≫ R = SSet.const dv := hsw 1 (SSet.const dv) (by
    rw [hW₁, ← hdv, comp_lift_assoc, comp_const, Category.comp_id, comp_const])
  refine ⟨overObjects.mk b R h₀ h₁, overObjects.hom_ext ?_ ?_⟩
  · rw [Category.assoc, overObjects.mk_base, hb]
  · rw [overObjects.homotopy_comp, overObjects.homotopy_mk]
    refine sectionsEval_hom_ext ?_
    rw [comp_whiskerRight_assoc, hR, reassoc_of% pairingShuffleInv_naturality, hW,
      reassoc_of% pairingShuffleInv_pairingShuffle]

end InfinityCat
