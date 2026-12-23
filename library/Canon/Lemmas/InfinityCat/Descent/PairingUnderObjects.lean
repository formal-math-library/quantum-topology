import Canon.Lemmas.InfinityCat.Descent.LeftPush
import Canon.Lemmas.InfinityCat.Descent.PairingColimit
import Canon.Lemmas.InfinityCat.Descent.RightOverObjects
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Initial pairings as objects under a section

An initial pairing between a coCartesian section and the family of the images of objects under a
map `G` to the coCartesian sections is a strongly initial object of the comma category under
that section, and its arrow has the cylinder of the pairing as its family.

## Main results

* `InfinityCat.exists_isStronglyInitial_of_isInitialPairing`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {A I S X : SSet.{u}} {p : X ⟶ S} {g : I ⊗ Δ[0] ⟶ S} {ι : I ⟶ S} [Mono ι]

/-- **An initial pairing is a strongly initial object under the section.** -/
theorem exists_isStronglyInitial_of_isInitialPairing (hg : g = fst _ _ ≫ ι)
    (G : A ⟶ (coCartesianSections p g : SSet.{u})) {ev : A ⊗ I ⟶ X}
    (hG : G ▷ I ≫ sectionsEval p g = ev) (dv : (coCartesianSections p g : SSet.{u}) _⦋0⦌)
    {d : I ⟶ X} (hdv : lift (SSet.const dv) (𝟙 I) ≫ sectionsEval p g = d)
    {e : A _⦋0⦌} {s : I ⟶ vertArrows p d ev}
    (hs : IsInitialPairing (vertArrows.π₁ p d ev) e s) :
    ∃ φ : Edge dv (G.app _ e), IsStronglyInitial (underObjects.ofEdge φ) ∧
      SSet.yonedaEquiv.symm φ.edge ▷ I ≫ sectionsEval p g = vertArrows.arrow s := by
  obtain ⟨hsq, hfill⟩ := hs
  have hsT := sectionsEval_comp (p := p) hg
  have hev : ev ≫ p = snd A I ≫ ι := by rw [← hG, Category.assoc, hsT, whiskerRight_snd_assoc]
  have hd : d ≫ p = ι := by
    rw [← hdv, Category.assoc, hsT, lift_snd_assoc, Category.id_comp]
  have hπ₀ : ∀ {T : SSet.{u}} (m : T ⟶ vertArrows p d ev) (a : T ⟶ A) (t : T ⟶ I),
      m ≫ vertArrows.π₁ p d ev = lift a t → m ≫ vertArrows.π₀ p d ev = t := fun m a t hm => by
    rw [vertArrows.π₀_eq_comp_snd hev hd, reassoc_of% hm, lift_snd]
  have hs₀ : s ≫ vertArrows.π₀ p d ev = 𝟙 I := hπ₀ s _ _ hsq
  obtain ⟨φ', hφ₀, hφ₁, hφ⟩ := exists_edge_sectionsEval hg dv (G.app _ e) (vertArrows.arrow s)
    (by rw [vertArrows.endIncl_zero_arrow, reassoc_of% hs₀, hdv])
    (by
      rw [vertArrows.endIncl_one_arrow, reassoc_of% hsq, ← hG, ← Category.assoc,
        lift_whiskerRight, const_comp])
    (by rw [vertArrows.arrow_comp_proj, reassoc_of% hs₀, hd])
  let φ : Edge dv (G.app _ e) := Edge.mk (SSet.yonedaEquiv φ')
    (by rw [← hφ₀]; exact δ_one_yonedaEquiv φ') (by rw [← hφ₁]; exact δ_zero_yonedaEquiv φ')
  have hφe : SSet.yonedaEquiv.symm φ.edge = φ' := SSet.yonedaEquiv.symm_apply_apply φ'
  refine ⟨φ, fun n σ hσ => ?_, by rw [hφe, hφ]⟩
  let L : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := boundaryVertex n 0
  let a : (∂Δ[n + 1] : SSet.{u}) ⟶ A := σ ≫ underObjects.base G dv
  have haL : a.app _ L = e :=
    (congrArg ((underObjects.base G dv).app _) hσ).trans (underObjects.base_ofEdge φ)
  have hHfirst : lift (SSet.const L) (𝟙 Δ[1]) ≫ underObjects.homotopy σ = φ' := by
    rw [show lift (SSet.const L) (𝟙 (Δ[1] : SSet.{u})) =
        lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
          (SSet.const L : (Δ[0] : SSet.{u}) ⟶ _) ▷ Δ[1] by rw [lift_whiskerRight, comp_const],
      Category.assoc, ← underObjects.homotopy_comp, const_comp, hσ,
      underObjects.homotopy_const_ofEdge, lift_snd_assoc, Category.id_comp, hφe]
  obtain ⟨hσ₀, hσ₁⟩ := underObjects.homotopy_ends σ
  -- the boundary of pairs
  let W : Δ[1] ⊗ (I ⊗ (∂Δ[n + 1] : SSet.{u})) ⟶ X :=
    pairingShuffle _ ≫ underObjects.homotopy σ ▷ I ≫ sectionsEval p g
  obtain ⟨Sb, hSb₀, hSb₁, hSba⟩ := vertArrows.exists_lift (q := p) (f₀ := d) (f₁ := ev)
    (fst I _) (lift (snd _ _ ≫ a) (fst _ _)) W
    (by
      rw [reassoc_of% endIncl_pairingShuffle, lift_whiskerRight_assoc, ← hdv, comp_lift_assoc,
        comp_const, Category.comp_id]
      refine congrArg (fun z => lift z _ ≫ _) ?_
      rw [Category.assoc]
      exact (congrArg (snd _ _ ≫ ·) hσ₀).trans (comp_const _ _))
    (by
      rw [reassoc_of% endIncl_pairingShuffle, lift_whiskerRight_assoc, ← hG,
        lift_whiskerRight_assoc]
      refine congrArg (fun z => lift z _ ≫ _) ?_
      rw [Category.assoc, Category.assoc]
      exact congrArg (snd _ _ ≫ ·) hσ₁)
    (by simp only [W, Category.assoc, hsT, whiskerRight_snd_assoc, pairingShuffle, lift_snd_assoc,
      hd])
  obtain ⟨b, Sf, hb, hSf, hSfq⟩ := hfill n a Sb hSb₁ haL (by
    refine vertArrows.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hSb₀, lift_fst, hs₀]
    · rw [Category.assoc, hSb₁, hsq, comp_lift, lift_fst, lift_snd_assoc, const_comp, haL]
    · have h : ((Δ[1] : SSet.{u}) ◁ lift (𝟙 I) (SSet.const L) ≫ pairingShuffle _) ≫
          underObjects.homotopy σ ▷ I = lift (snd _ _) (fst _ _) ≫ lift (snd _ _) (fst _ _) ≫
            φ' ▷ I := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp [pairingShuffle])
        simp only [Category.assoc, whiskerRight_fst]
        rw [← hHfirst]
        simp only [← Category.assoc]
        refine congrArg (· ≫ underObjects.homotopy σ) ?_
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [pairingShuffle]
      rw [vertArrows.arrow_comp, hSba, ← hφ]
      simp only [W, ← Category.assoc]
      refine congrArg (· ≫ sectionsEval p g) ?_
      rw [h, ← Category.assoc, comp_lift, lift_fst, lift_snd, lift_fst_snd, Category.id_comp])
  have hSf₀ : Sf ≫ vertArrows.π₀ p d ev = fst I Δ[n + 1] := hπ₀ Sf _ _ hSfq
  -- the filler
  let W' : Δ[1] ⊗ (I ⊗ Δ[n + 1]) ⟶ X := vertArrows.arrow Sf
  have hW'₀ : endIncl 0 _ ≫ W' = fst _ _ ≫ d := by
    rw [vertArrows.endIncl_zero_arrow, reassoc_of% hSf₀]
  have hW'₁ : endIncl 1 _ ≫ W' = lift (snd _ _ ≫ b) (fst _ _) ≫ ev := by
    rw [vertArrows.endIncl_one_arrow, reassoc_of% hSfq]
  have hW'p : W' ≫ p = snd _ _ ≫ fst _ _ ≫ ι := by
    rw [vertArrows.arrow_comp_proj, reassoc_of% hSf₀, hd]
  have hvert : ∀ v : (Δ[n + 1] : SSet.{u}) _⦋0⦌, ∀ (ε : Fin 2) (f : I _⦋1⦌),
      (pairingShuffleInv Δ[n + 1] ≫ W').app _
        ((Δ[n + 1] ⊗ Δ[1] : SSet.{u}).σ 0 (v, stdSimplex.obj₀Equiv.symm ε), f) =
      (endIncl ε _ ≫ W').app _ (f, (Δ[n + 1] : SSet.{u}).σ 0 v) := fun v ε f => by
    refine congrArg (W'.app _) (Prod.ext ?_ rfl)
    exact (const_app_one (A := I ⊗ Δ[n + 1]) (stdSimplex.obj₀Equiv.symm ε) _).symm
  obtain ⟨R, hR⟩ := exists_lift_sectionsEval hg (pairingShuffleInv Δ[n + 1] ≫ W')
    (by rw [Category.assoc, hW'p]; simp only [pairingShuffleInv, lift_snd_assoc, lift_fst_assoc])
    (fun ⟨v, t⟩ f => by
      obtain ⟨ε, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      rw [hvert]
      match ε with
      | 0 =>
        rw [hW'₀, ← hdv, ← Category.assoc, show fst I Δ[n + 1] ≫ lift (SSet.const dv) (𝟙 I) =
          lift (snd _ _ ≫ SSet.const dv) (fst _ _) by
            rw [comp_lift, comp_const, comp_const, Category.comp_id],
          lift_snd_fst_app_one, const_app_vertex]
        exact isCoCartesianEdge_sectionsEval dv f
      | 1 =>
        rw [hW'₁, ← hG, lift_whiskerRight_assoc, Category.assoc, lift_snd_fst_app_one]
        exact isCoCartesianEdge_sectionsEval ((b ≫ G).app _ v) f)
  have hsw : ∀ (ε : Fin 2) (z : Δ[n + 1] ⟶ (coCartesianSections p g : SSet.{u})),
      endIncl ε _ ≫ W' = lift (snd _ _ ≫ z) (fst _ _) ≫ sectionsEval p g →
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm ε)) ≫ R = z := fun ε z hz => by
    refine sectionsEval_hom_ext ?_
    rw [comp_whiskerRight_assoc, hR, reassoc_of% whiskerRight_pairingShuffleInv, hz,
      ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  have h₀ : ι₀ ≫ R = SSet.const dv := hsw 0 (SSet.const dv) (by
    rw [hW'₀, ← hdv, comp_lift_assoc, comp_const, Category.comp_id, comp_const])
  have h₁ : ι₁ ≫ R = b ≫ G := hsw 1 (b ≫ G) (by
    rw [hW'₁, ← hG, lift_whiskerRight_assoc, Category.assoc])
  refine ⟨underObjects.mk b R h₀ h₁, underObjects.hom_ext ?_ ?_⟩
  · rw [Category.assoc, underObjects.mk_base, hb]
  · rw [underObjects.homotopy_comp, underObjects.homotopy_mk]
    refine sectionsEval_hom_ext ?_
    rw [comp_whiskerRight_assoc, hR, reassoc_of% pairingShuffleInv_naturality,
      ← vertArrows.arrow_comp, hSf, hSba, reassoc_of% pairingShuffleInv_pairingShuffle]

end InfinityCat
