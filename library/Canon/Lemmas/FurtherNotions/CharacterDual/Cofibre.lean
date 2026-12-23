import Canon.Lemmas.FurtherNotions.CharacterDual.ExactSequence
import Canon.Lemmas.StableHomotopy.FiberLongExact
import Canon.Lemmas.StableHomotopy.FiberOfFiberProj

/-!
# Cofibres in the homotopy category of spectra

Every map `f : X ⟶ Y` of the homotopy category of spectra can be continued to an exact sequence
`X ⟶ Y ⟶ Z ⟶ ΣX ⟶ ΣY`: the cofibre `Z` is the suspension of the homotopy fibre of `f`.

For the maps into a spectrum this is the long exact sequence of a homotopy fibre. For the maps out
of a spectrum the main point is that a map `u : X ⟶ K` that vanishes on the homotopy fibre `F` of
`f` factors through `f`. As `u` vanishes on `F`, the loop spectrum `ΩK` is a retract of the
homotopy fibre of `F ⟶ K`, which also receives `ΩY`. A loop of `X` has images in `ΩY` and `ΩK`,
and these are opposite to each other in that fibre, so the retraction gives a map `ΩY ⟶ ΩK` as
required.

## Main results

* `FurtherNotions.CharacterDual.exists_isExact`: every map is part of an exact sequence.
-/

universe u

noncomputable section

open CategoryTheory Category Limits SequentialSpectrum

namespace FurtherNotions.CharacterDual

section Factorisation

variable {X Y K : SequentialSpectrum.{u}} (f : X ⟶ Y) (u : X ⟶ K)

/-- The map from the homotopy fibre of `(f, u) : X ⟶ Y × K` to the homotopy fibre of the restriction
of `u` to the homotopy fibre of `f`. -/
def fiberPair : fiber (prodLift f u) ⟶ fiber (fiberProj f ≫ u) :=
  fiberLift _ (fiberMap (𝟙 X) (prodFst Y K) rfl)
    ((fiberProjHomotopy (prodLift f u)).whiskerRight (prodSnd Y K))

/-- The loops of `K` in the homotopy fibre of `(f, u)` go to the loops of `K` in the homotopy fibre
of the restriction of `u`. -/
theorem loop_fiberPair :
    loopMap (prodLift 0 (𝟙 K)) ≫ fiberIncl (prodLift f u) ≫ fiberPair f u =
      fiberIncl (fiberProj f ≫ u) :=
  hom_ext fun _ _ => rfl

/-- The class of a map into a product is the sum of the classes of its two components. -/
theorem map_prodLift :
    toHomotopyCategory.map (prodLift f u) =
      toHomotopyCategory.map f ≫ toHomotopyCategory.map (prodLift (𝟙 Y) 0) +
        toHomotopyCategory.map u ≫ toHomotopyCategory.map (prodLift 0 (𝟙 K)) := by
  rw [← Functor.map_comp, ← Functor.map_comp, comp_prodLift, comp_prodLift]
  refine BinaryFan.IsLimit.hom_ext (prodIsLimitHo Y K) ?_ ?_
  · refine Eq.trans ?_ (Preadditive.add_comp _ _ _ _ _ (toHomotopyCategory.map (prodFst Y K))).symm
    refine (Functor.map_comp _ _ _).symm.trans ?_
    rw [← Functor.map_comp, ← Functor.map_comp, prodLift_fst, prodLift_fst, prodLift_fst, comp_id,
      comp_zero, Functor.map_zero, add_zero]
  · refine Eq.trans ?_ (Preadditive.add_comp _ _ _ _ _ (toHomotopyCategory.map (prodSnd Y K))).symm
    refine (Functor.map_comp _ _ _).symm.trans ?_
    rw [← Functor.map_comp, ← Functor.map_comp, prodLift_snd, prodLift_snd, prodLift_snd, comp_id,
      comp_zero, Functor.map_zero, zero_add]

/-- The images of the loops of `X` in the homotopy fibre of the restriction of `u` to the homotopy
fibre of `f`, through the loops of `Y` and through the loops of `K`, are opposite. -/
theorem map_loopMap_add_map_loopMap :
    toHomotopyCategory.map (loopMap f) ≫ toHomotopyCategory.map
        (loopMap (prodLift (𝟙 Y) 0) ≫ fiberIncl (prodLift f u) ≫ fiberPair f u) +
      toHomotopyCategory.map (loopMap u) ≫ toHomotopyCategory.map (fiberIncl (fiberProj f ≫ u)) =
      0 := by
  have : hoLoop.{u}.Additive := Functor.additive_of_preserves_binary_products _
  have h : toHomotopyCategory.map (loopMap (prodLift f u)) =
      toHomotopyCategory.map (loopMap f) ≫ toHomotopyCategory.map (loopMap (prodLift (𝟙 Y) 0)) +
        toHomotopyCategory.map (loopMap u) ≫
          toHomotopyCategory.map (loopMap (prodLift 0 (𝟙 K))) :=
    (congrArg hoLoop.map (map_prodLift f u)).trans (hoLoop.map_add.trans
      (congrArg₂ (· + ·) (hoLoop.map_comp _ _) (hoLoop.map_comp _ _)))
  rw [← loop_fiberPair f u, Functor.map_comp _ (loopMap _), Functor.map_comp _ (loopMap _),
    ← assoc, ← assoc, ← Preadditive.add_comp, ← h, Functor.map_comp, ← assoc,
    map_loopMap_comp_map_fiberIncl, zero_comp]

/-- A map out of the source of `f` that vanishes on the homotopy fibre factors through `f`. -/
theorem exists_map_comp_eq_map
    (hu : toHomotopyCategory.map (fiberProj f) ≫ toHomotopyCategory.map u = 0) :
    ∃ v : HomotopyClasses Y K, toHomotopyCategory.map f ≫ v = toHomotopyCategory.map u := by
  have : hoLoop.{u}.Additive := Functor.additive_of_preserves_binary_products _
  rw [← Functor.map_comp] at hu
  obtain ⟨s, hs⟩ := exists_comp_map_fiberProj_eq (fiberProj f ≫ u) (𝟙 _) ((id_comp _).trans hu)
  obtain ⟨r, hr⟩ := exists_comp_map_fiberIncl_eq (fiberProj f ≫ u)
    (𝟙 _ - toHomotopyCategory.map (fiberProj (fiberProj f ≫ u)) ≫ s)
    (by rw [Preadditive.sub_comp, id_comp, assoc, hs, comp_id, sub_self])
  have h0 : toHomotopyCategory.map (fiberIncl (fiberProj f ≫ u)) ≫ r = 𝟙 _ := by
    obtain ⟨v, hv⟩ := exists_comp_map_loopMap_eq (fiberProj f ≫ u)
      (toHomotopyCategory.map (fiberIncl (fiberProj f ≫ u)) ≫ r - 𝟙 _) (by
        rw [Preadditive.sub_comp, assoc, hr, Preadditive.comp_sub, comp_id, id_comp, ← assoc,
          map_fiberIncl_comp_map, zero_comp, sub_zero, sub_self])
    have h : toHomotopyCategory.map (loopMap (fiberProj f ≫ u)) = 0 :=
      (congrArg hoLoop.map hu).trans (hoLoop.map_zero _ _)
    rw [h, comp_zero] at hv
    exact sub_eq_zero.1 hv.symm
  have h1 := congrArg (· ≫ r) (map_loopMap_add_map_loopMap f u)
  simp only [Preadditive.add_comp, assoc, h0, comp_id, zero_comp] at h1
  obtain ⟨v, hv⟩ : ∃ v : HomotopyClasses Y K, hoLoop.map v = toHomotopyCategory.map
      (loopMap (prodLift (𝟙 Y) 0) ≫ fiberIncl (prodLift f u) ≫ fiberPair f u) ≫ r :=
    hoLoop.map_surjective _
  refine ⟨-v, hoLoop.map_injective ((hoLoop.map_comp _ _).trans ?_)⟩
  rw [Functor.map_neg, hv]
  exact (Preadditive.comp_neg _ _).trans (eq_neg_of_add_eq_zero_right h1).symm

end Factorisation

section FibreSequence

variable {X Y K : SequentialSpectrum.{u}} (f : X ⟶ Y)

/-- A class of maps out of the source of `f` that vanishes on the homotopy fibre factors through
`f`. -/
theorem exists_map_comp_eq (u : HomotopyClasses X K)
    (hu : toHomotopyCategory.map (fiberProj f) ≫ u = 0) :
    ∃ v : HomotopyClasses Y K, toHomotopyCategory.map f ≫ v = u := by
  obtain ⟨ρ, rfl⟩ := Roof.exists_toHom_eq u
  have : IsIso (toHomotopyCategory.map ρ.back) := weakEquivalences.Q_inverts _ ρ.back_mem
  obtain ⟨v, hv⟩ := exists_map_comp_eq_map (ρ.back ≫ f) ρ.fwd (by
    rw [← Roof.map_back_comp_toHom, ← assoc, ← Functor.map_comp,
      ← fiberMap_fiberProj ρ.back (𝟙 Y) (comp_id _), Functor.map_comp, assoc, hu, comp_zero])
  refine ⟨v, (cancel_epi (toHomotopyCategory.map ρ.back)).1 ?_⟩
  rw [← assoc, ← Functor.map_comp, hv, Roof.map_back_comp_toHom]

/-- The loops of `Y` with the constant path are the homotopy fibre of the projection of the homotopy
fibre of `f`, with the opposite identification. -/
theorem map_loopToFiberFiberProj_comp :
    toHomotopyCategory.map (loopToFiberFiberProj f) ≫
      toHomotopyCategory.map (fiberFiberProjToLoop f) = -𝟙 _ := by
  rw [← Functor.map_comp, loopToFiberFiberProj_toLoop, Functor.map_comp,
    ← (loopMulReflHomotopy Y).eq_in_ho, CategoryTheory.Functor.map_id, comp_id,
    ← CategoryTheory.Functor.map_id, neg_map_loop, id_comp]

/-- A class of maps out of the homotopy fibre of `f` that vanishes on the loops of `Y` factors
through the projection to `X`. -/
theorem exists_map_fiberProj_comp_eq (u : HomotopyClasses (fiber f) K)
    (hu : toHomotopyCategory.map (fiberIncl f) ≫ u = 0) :
    ∃ v : HomotopyClasses X K, toHomotopyCategory.map (fiberProj f) ≫ v = u := by
  have : IsIso (toHomotopyCategory.map (fiberFiberProjToLoop f)) :=
    weakEquivalences.Q_inverts _ (weakEquivalences_fiberFiberProjToLoop f)
  have h : toHomotopyCategory.map (fiberFiberProjToLoop f) ≫
      toHomotopyCategory.map (loopToFiberFiberProj f) = -𝟙 _ := by
    rw [← cancel_mono (toHomotopyCategory.map (fiberFiberProjToLoop f)), assoc,
      map_loopToFiberFiberProj_comp, Preadditive.comp_neg, comp_id, Preadditive.neg_comp, id_comp]
  refine exists_map_comp_eq (fiberProj f) u (neg_eq_zero.1 ?_)
  rw [← id_comp (toHomotopyCategory.map (fiberProj (fiberProj f)) ≫ u), ← Preadditive.neg_comp, ← h,
    assoc, ← assoc (toHomotopyCategory.map (loopToFiberFiberProj f)), ← Functor.map_comp,
    loopToFiberFiberProj_fiberProj, hu, comp_zero]

/-- A class of maps out of the loops of `Y` that vanishes on the loops of `X` factors through the
homotopy fibre of `f`. -/
theorem exists_map_fiberIncl_comp_eq (u : HomotopyClasses Y.loop K)
    (hu : toHomotopyCategory.map (loopMap f) ≫ u = 0) :
    ∃ v : HomotopyClasses (fiber f) K, toHomotopyCategory.map (fiberIncl f) ≫ v = u := by
  obtain ⟨v, hv⟩ := exists_map_fiberProj_comp_eq (fiberProj f)
    (toHomotopyCategory.map (fiberFiberProjToLoop f) ≫ u) (by
      rw [← assoc, ← Functor.map_comp, fiberIncl_toLoop, Functor.map_comp,
        ← (loopReflMulHomotopy Y).eq_in_ho, CategoryTheory.Functor.map_id, comp_id, hu])
  refine ⟨-v, ?_⟩
  rw [← loopToFiberFiberProj_fiberProj, Functor.map_comp, assoc, Preadditive.comp_neg, hv,
    Preadditive.comp_neg, ← assoc, map_loopToFiberFiberProj_comp, Preadditive.neg_comp, id_comp,
    neg_neg]

end FibreSequence

/-- An exact sequence for a map gives one for every isomorphic map. -/
theorem IsExact.of_iso {C : Type*} [Category* C] [Preadditive C] {S : C ⥤ C} {X Y X' Y' Z : C}
    {f : X ⟶ Y} {g : Y ⟶ Z} {δ : Z ⟶ S.obj X} (h : IsExact S f g δ) {f' : X' ⟶ Y'} (a : X' ≅ X)
    (b : Y' ≅ Y) (w : a.hom ≫ f = f' ≫ b.hom) :
    IsExact S f' (b.hom ≫ g) (δ ≫ S.map a.inv) where
  comp₁ := by rw [← assoc, ← w, assoc, h.comp₁, comp_zero]
  comp₂ := by rw [assoc, ← assoc g, h.comp₂, zero_comp, comp_zero]
  comp₃ := by
    rw [assoc, ← S.map_comp, ← cancel_mono (S.map b.hom), assoc, ← S.map_comp, assoc, ← w,
      a.inv_hom_id_assoc, h.comp₃, zero_comp]
  out₁ u hu := by
    obtain ⟨v, hv⟩ := h.out₁ (b.inv ≫ u) (by
      rw [← cancel_epi a.hom, ← assoc, w, assoc, b.hom_inv_id_assoc, hu, comp_zero])
    exact ⟨v, by rw [assoc, hv, b.hom_inv_id_assoc]⟩
  out₂ u hu := by
    obtain ⟨v, hv⟩ := h.out₂ u (by rw [← cancel_epi b.hom, ← assoc, hu, comp_zero])
    exact ⟨S.map a.hom ≫ v, by rw [assoc, ← assoc (S.map _), ← S.map_comp, a.inv_hom_id,
      S.map_id, id_comp, hv]⟩
  out₃ u hu := by
    obtain ⟨v, hv⟩ := h.out₃ (S.map a.inv ≫ u) (by rw [← assoc, hu])
    refine ⟨S.map b.hom ≫ v, ?_⟩
    rw [← assoc, ← S.map_comp, ← w, S.map_comp, assoc, hv, ← assoc, ← S.map_comp, a.hom_inv_id,
      S.map_id, id_comp]
  in₁ u hu := by
    obtain ⟨v, hv⟩ := h.in₁ (u ≫ b.hom) (by rw [assoc, hu])
    exact ⟨v ≫ a.inv, by rw [← cancel_mono b.hom, assoc, assoc, ← w, a.inv_hom_id_assoc, hv]⟩
  in₂ u hu := by
    obtain ⟨v, hv⟩ := h.in₂ u (by rw [← cancel_mono (S.map a.inv), assoc, hu, zero_comp])
    exact ⟨v ≫ b.inv, by rw [assoc, b.inv_hom_id_assoc, hv]⟩
  in₃ u hu := by
    obtain ⟨v, hv⟩ := h.in₃ (u ≫ S.map a.hom) (by
      rw [assoc, ← S.map_comp, w, S.map_comp, ← assoc, hu, zero_comp])
    exact ⟨v, by rw [← assoc, hv, assoc, ← S.map_comp, a.hom_inv_id, S.map_id, comp_id]⟩

/-- A sequence `L X ⟶ L Y ⟶ F ⟶ X ⟶ Y` that is exact for the maps into and out of every object,
where `L` is inverse to the suspension `S`, is an exact sequence. -/
theorem IsExact.of_fibre {C : Type*} [Category* C] [Preadditive C] {S L : C ⥤ C} (ε : L ⋙ S ≅ 𝟭 C)
    {X Y F : C} {f : X ⟶ Y} {i : L.obj Y ⟶ F} {p : F ⟶ X} (comp₁ : L.map f ≫ i = 0)
    (comp₂ : i ≫ p = 0) (comp₃ : p ≫ f = 0)
    (out₁ : ∀ {K : C} (u : L.obj Y ⟶ K), L.map f ≫ u = 0 → ∃ v, i ≫ v = u)
    (out₂ : ∀ {K : C} (u : F ⟶ K), i ≫ u = 0 → ∃ v, p ≫ v = u)
    (out₃ : ∀ {K : C} (u : X ⟶ K), p ≫ u = 0 → ∃ v, f ≫ v = u)
    (in₁ : ∀ {K : C} (u : K ⟶ L.obj Y), u ≫ i = 0 → ∃ v, v ≫ L.map f = u)
    (in₂ : ∀ {K : C} (u : K ⟶ F), u ≫ p = 0 → ∃ v, v ≫ i = u)
    (in₃ : ∀ {K : C} (u : K ⟶ X), u ≫ f = 0 → ∃ v, v ≫ p = u) :
    IsExact S (L.map f) i (p ≫ ε.inv.app X) where
  comp₁ := comp₁
  comp₂ := by rw [← assoc, comp₂, zero_comp]
  comp₃ := by
    have h : f ≫ ε.inv.app Y = ε.inv.app X ≫ S.map (L.map f) := ε.inv.naturality f
    rw [assoc, ← h, ← assoc, comp₃, zero_comp]
  out₁ := out₁
  out₂ u hu := by
    obtain ⟨v, hv⟩ := out₂ u hu
    exact ⟨ε.hom.app X ≫ v, by rw [assoc, ε.inv_hom_id_app_assoc, hv]⟩
  out₃ u hu := by
    have h : S.map (L.map f) ≫ ε.hom.app Y = ε.hom.app X ≫ f := ε.hom.naturality f
    obtain ⟨v, hv⟩ := out₃ (ε.inv.app X ≫ u) (by rw [← assoc, hu])
    exact ⟨ε.hom.app Y ≫ v, by rw [← assoc, h, assoc, hv, ε.hom_inv_id_app_assoc]⟩
  in₁ := in₁
  in₂ u hu := in₂ u (by rw [← cancel_mono (ε.inv.app X), assoc, hu, zero_comp])
  in₃ u hu := by
    have h : S.map (L.map f) ≫ ε.hom.app Y = ε.hom.app X ≫ f := ε.hom.naturality f
    obtain ⟨v, hv⟩ := in₃ (u ≫ ε.hom.app X) (by rw [assoc, ← h, ← assoc, hu, zero_comp])
    exact ⟨v, by rw [← assoc, hv, assoc, ε.hom_inv_id_app]; exact comp_id u⟩

/-- Every map of the homotopy category of spectra is part of an exact sequence. -/
theorem exists_isExact {X Y : HomotopyCategory.{u}} (f : X ⟶ Y) :
    ∃ (Z : HomotopyCategory.{u}) (g : Y ⟶ Z) (δ : Z ⟶ hoSuspension.obj X),
      IsExact hoSuspension f g δ := by
  obtain ⟨ρ, hρ⟩ := Roof.exists_toHom_eq (R := ofHo (hoSuspension.obj X))
    (Y := ofHo (hoSuspension.obj Y)) (hoSuspension.map f)
  let e := hoSuspensionLoopEquivalence.{u}
  have h : IsExact hoSuspension (hoLoop.map (toHomotopyCategory.map ρ.fwd))
      (toHomotopyCategory.map (fiberIncl ρ.fwd)) (toHomotopyCategory.map (fiberProj ρ.fwd) ≫
        e.counitIso.inv.app (toHomotopyCategory.obj ρ.apex)) :=
    .of_fibre e.counitIso (map_loopMap_comp_map_fiberIncl ρ.fwd) (map_fiberIncl_comp_map ρ.fwd)
      (map_fiberProj_comp_map ρ.fwd) (exists_map_fiberIncl_comp_eq ρ.fwd)
      (exists_map_fiberProj_comp_eq ρ.fwd) (exists_map_comp_eq ρ.fwd)
      (exists_comp_map_loopMap_eq ρ.fwd) (exists_comp_map_fiberIncl_eq ρ.fwd)
      (exists_comp_map_fiberProj_eq ρ.fwd)
  let w : toHomotopyCategory.obj ρ.apex ≅ hoSuspension.obj X :=
    Localization.Construction.wIso ρ.back ρ.back_mem
  have hw : w.inv ≫ toHomotopyCategory.map ρ.fwd = hoSuspension.map f := hρ
  exact ⟨_, _, _, h.of_iso (e.unitIso.app X ≪≫ hoLoop.mapIso w.symm) (e.unitIso.app Y)
    ((assoc _ _ _).trans ((congrArg (e.unitIso.hom.app X ≫ ·) ((hoLoop.map_comp _ _).symm.trans
      (congrArg hoLoop.map hw))).trans (e.unitIso.hom.naturality f).symm))⟩

end FurtherNotions.CharacterDual
