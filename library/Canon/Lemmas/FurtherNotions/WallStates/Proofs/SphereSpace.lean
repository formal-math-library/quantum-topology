/-
The space of a sphere with two punctures in a Reshetikhin–Turaev theory.
-/
import Canon.DefectTQFT.Proofs.RT.AnyUniverse.Fillings
import Canon.DefectTQFT.Proofs.RT.Handlebody.MarkedSphere
import Canon.DefectTQFT.Proofs.RT.Recolour.Closed
import Canon.Lemmas.DefectTQFT.RT.SpareModel

/-!
# The space of a sphere with two punctures

The space of a surface in a Reshetikhin–Turaev theory is that of the surface in the theory of a
small model of the category.  So a sphere with two punctures has a space no bigger than the space of
morphisms between their colours, in whatever universe the category lives.

## Main results

* `Supplements.nonempty_iso_liftSurface`: the space in a model.
* `Supplements.finrank_obj_twoPoints_le`: **the sphere with two punctures.**
-/

open CategoryTheory MonoidalCategory DGGPR DefectTQFT RibbonGraphB Set
open DefectTQFT.RT DefectTQFT.RT.Recolour DGGPR.Spanning

noncomputable section

universe v u

namespace Supplements

section Model

variable {k : Type v} [Field k] [IsAlgClosed k] {K : Type (v + 1)} [Category.{v} K]
  [Preadditive K] [Linear k K] [MonoidalCategory K] [MonoidalPreadditive K] [MonoidalLinear k K]
  [BraidedCategory K] [RigidCategory K] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 K ≅ 𝟭 K} {θ' : 𝟭 C ≅ 𝟭 C}
  {r : k} {F : K ⥤ C} [F.Braided] [F.Additive] [F.Linear k] [F.IsEquivalence]

/-- **The space of a surface in a model.**  The theories of two categories identified by an
equivalence have the same space on a surface and on the surface with colours over the colours of its
marks, distinct for distinct colours. -/
theorem nonempty_iso_liftSurface (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (h : TensorCat.PreservesTwist F θ θ')
    (Z : RTTheory k θ r) (Z' : RTTheory k θ' r) (S : DecoratedSurface C) {s : C → K}
    (hs : ∀ c, Nonempty (F.obj (s c) ≅ c)) (hinj : (MarkedPoint.colour '' S.marks).InjOn s) :
    Nonempty (Z.obj (liftSurface s S) ≅ Z'.obj S) := by
  classical
  let R₁ := (IsoGraph.isRecolouring_fst (F := F) θ).toIsStrictOnObjects
  let R₂ := (IsoGraph.isRecolouring_snd (F := F) h).toIsStrictOnObjects
  have hfull : (IsoGraph.snd (F := F)).Full :=
    ⟨fun {X Y} f => ⟨F.preimage (X.iso.hom ≫ f ≫ Y.iso.inv), by
      show X.iso.inv ≫ F.map (F.preimage _) ≫ Y.iso.hom = f
      rw [F.map_preimage]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      exact (Category.assoc _ _ _).trans
        ((congrArg (f ≫ ·) Y.iso.inv_hom_id).trans (Category.comp_id f))⟩⟩
  let σ : C → IsoGraph F := fun c => ⟨s c, c, (hs c).some⟩
  let τ : K → IsoGraph F := fun X =>
    if hX : ∃ c ∈ MarkedPoint.colour '' S.marks, s c = X then σ hX.choose else IsoGraph.of F X
  have hτ : ∀ X, IsoGraph.fst.obj (τ X) = X := fun X => by
    by_cases hX : ∃ c ∈ MarkedPoint.colour '' S.marks, s c = X
    · exact (congrArg (fun Y : IsoGraph F => Y.left) (dif_pos hX)).trans hX.choose_spec.2
    · exact congrArg (fun Y : IsoGraph F => Y.left) (dif_neg hX)
  have h₁ : ∀ p ∈ (liftSurface σ S).marks, p.colour = τ (IsoGraph.fst.obj p.colour) := by
    rintro _ ⟨p, hp, rfl⟩
    have hX : ∃ c ∈ MarkedPoint.colour '' S.marks, s c = s p.colour :=
      ⟨_, mem_image_of_mem _ hp, rfl⟩
    exact ((dif_pos hX).trans (congrArg σ
      (hinj hX.choose_spec.1 (mem_image_of_mem _ hp) hX.choose_spec.2))).symm
  have h₂ : ∀ p ∈ (liftSurface σ S).marks, p.colour = σ (IsoGraph.snd.obj p.colour) := by
    rintro _ ⟨p, hp, rfl⟩
    rfl
  have hZ := Z.isGraphTQFT
  have hZ' := Z'.isGraphTQFT
  obtain ⟨Φ, -⟩ := exists_spaceEquiv (Recolour.isGraphFunctor R₁ hZ.1)
    (Recolour.isGraphFunctor R₂ hZ'.1) (closedValue_fst_snd hθ hr h Z Z')
    (span_pullMap_eq_top R₁ hZ.1 hZ.2.1 hτ h₁)
    (span_pullMap_eq_top R₂ hZ'.1 hZ'.2.1 (fun _ => rfl) h₂)
    (eq_zero_of_forall_pullMap R₁ hZ.1 hZ.2.1 hτ h₁)
    (eq_zero_of_forall_pullMap R₂ hZ'.1 hZ'.2.1 (fun _ => rfl) h₂)
  have e₁ : liftSurface s S = surface IsoGraph.fst (liftSurface σ S) :=
    surfaceWith_eq _ (liftSurface σ S) (A := liftMark s '' S.marks)
      (image_image (mark (IsoGraph.fst (F := F))) (liftMark σ) S.marks).symm
  have e₂ : S = surface IsoGraph.snd (liftSurface σ S) :=
    surfaceWith_eq _ (liftSurface σ S) (Eq.symm ((image_image _ _ _).trans (image_id _)))
  exact ⟨eqToIso (congrArg Z.obj e₁) ≪≫ Φ ≪≫ eqToIso (congrArg Z'.obj e₂).symm⟩

end Model

/-- **The space of a sphere with two punctures** of opposite signs has at most the dimension of the
space of morphisms between their colours. -/
theorem finrank_obj_twoPoints_le {k : Type v} [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r) (S : DecoratedSurface C)
    [ConnectedSpace S.surface.carrier] (hb : Spanning.betti S = 0) {p q : MarkedPoint C S.surface}
    (hS : S.marks = {p, q}) (hp : p.positive = false) (hq : q.positive = true) :
    Module.finrank k (Z.obj S) ≤ Module.finrank k (p.colour ⟶ q.colour) := by
  obtain ⟨K, _, _, _, _, _, _, _, _, θK, F, _, _, _, _, h, hK, hsec⟩ :=
    TensorCat.exists_spare_modular_model hθ
  have hrK := hr.trans (TensorCat.premodularDim_map k F h)
  obtain ⟨ZK, -⟩ := RT.exists_rtTheory hK hrK
  obtain ⟨s, hs, hinj⟩ := hsec _ (S.finite_marks.image MarkedPoint.colour)
  obtain ⟨e⟩ := nonempty_iso_liftSurface hK hrK h ZK Z S hs hinj
  have : TensorCat.IsFusion k K := hK.1.1
  have : Finite (TensorCat.SimpleClass K) := hK.2.1
  let _ : Fintype (TensorCat.SimpleClass K) := Fintype.ofFinite _
  have : ConnectedSpace (liftSurface s S).surface.carrier :=
    inferInstanceAs (ConnectedSpace S.surface.carrier)
  have hl : HasMarksList (liftSurface s S) [(s q.colour, true), (s p.colour, false)] := by
    have hmem : ∀ x : MarkedPoint K S.surface,
        x ∈ [liftMark s q, liftMark s p] ↔ x ∈ liftMark s '' S.marks := fun x => by
      simp [hS, image_pair, or_comm]
    refine ⟨[liftMark s q, liftMark s p], List.nodup_cons.2 ⟨fun h => ?_, List.nodup_singleton _⟩,
      hmem, by simp [liftMark, hp, hq]⟩
    have := congrArg MarkedPoint.positive (List.mem_singleton.1 h)
    simp [liftMark, hp, hq] at this
  have hb' : Spanning.betti (liftSurface s S) = 0 := hb
  have h₁ := finrank_obj_sphere_le hK hrK ZK (liftSurface s S) hb' _ hl (List.cons_ne_nil _ _)
  have h₂ : Module.finrank k (𝟙_ K ⟶ rowObj [(s q.colour, true), (s p.colour, false)]) =
      Module.finrank k (s p.colour ⟶ s q.colour) := by
    have h₃ : rowObj [(s q.colour, true), (s p.colour, false)] = s q.colour ⊗ (s p.colour)ᘁ := by
      simp [rowObj, endColour, RibbonGraphB.tensorList]
    rw [h₃, ← (Semisimple.tensorRightHomLinearEquiv (k := k) (𝟙_ K) (s p.colour)
      (s p.colour)ᘁ (s q.colour)).finrank_eq]
    exact (Linear.homCongr k (λ_ _) (Iso.refl _)).finrank_eq
  have h₄ : Module.finrank k (s p.colour ⟶ s q.colour) =
      Module.finrank k (p.colour ⟶ q.colour) :=
    (LinearEquiv.ofBijective (F.mapLinearMap k)
      ⟨F.map_injective, F.map_surjective⟩).finrank_eq.trans
        (Linear.homCongr k (hs _).some (hs _).some).finrank_eq
  exact e.toLinearEquiv.finrank_eq.symm.trans_le (h₁.trans_eq (h₂.trans h₄))

end Supplements

end
