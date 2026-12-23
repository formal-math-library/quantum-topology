/-
The end of a visit joined to the bundle of the leg by which it leaves.
-/
import Canon.Lemmas.LatticeConjectures.Modular.FusionVisitPoints
import Canon.Lemmas.LatticeConjectures.Modular.VisitBundles
import Canon.Lemmas.LatticeConjectures.Modular.VisitExit
import Canon.Lemmas.LatticeConjectures.Modular.VisitMap

/-!
# The end of a visit joined to the leg by which it leaves

The end of a visit that is put in the gap at the leg by which it leaves and joined to the bundle
of that leg is the open vertex of the words with that end among the points of the leg; on the
other two legs nothing is joined.  This holds for an end of either direction, so at a splitting
vertex, where the end is the string, and at a fusion vertex, where it is the point.

## Main results

* `endVertex_joined_fst`, `endVertex_joined_snd`, `endVertex_joined_root`: the end of any label
  and direction.
* `endVertex_leave_fst`, `endVertex_leave_snd`, `endVertex_leave_root`: at a splitting vertex.
* `endVertex_pointLeave_fst`, `endVertex_pointLeave_snd`, `endVertex_pointLeave_root`: at a fusion
  vertex.
-/

open CategoryTheory MonoidalCategory FusionTheory FusionTheory.SplittingVertex BraidSlide

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type*}
  {pt : α → M × Bool} {σ τ : α → α}

/-- The cap of a point with given label and direction is that of its cup. -/
theorem capAt_eq_adjointHom_cup (hσ : ∀ a, pt (σ a) = opposite (pt a)) {z z' : α} {p : M × Bool}
    (hzz : σ z' = z) (hz' : pt z' = p) (hz : pt z = opposite p) :
    ((pointEq (T := T) hz').inv ⊗ₘ ((pointEq hz).inv ≫
        eqToHom (congrArg (fun a => pointObj T (pt a)) hzz.symm))) ≫ capAt hσ z' =
      adjointHom (cup p) := by
  subst hzz
  have key : ∀ (q q' : M × Bool) (h : opposite q = q') (hq : q = p) (hq' : q' = opposite p),
      ((pointEq (T := T) hq).inv ⊗ₘ ((pointEq hq').inv ≫ eqToHom rfl)) ≫
        adjointHom (cup q ≫ pointObj T q ◁ eqToHom (congrArg (pointObj T) h)) =
      adjointHom (cup p) := by
    rintro q q' rfl rfl hq'
    simp [pointEq]
  exact key _ _ (hσ z').symm hz' hz

/-- Words without a point twice round a vertex have none twice on any bundle. -/
theorem VertexWords.HasCups.nodup_bundles {hτ : ∀ a, pt (τ a) = opposite (pt a)}
    {W : VertexWords α} (hW : W.HasCups T σ hτ) :
    (∀ top, (W.root top).Nodup) ∧ (∀ top, (W.fst top).Nodup) ∧ ∀ top, (W.snd top).Nodup := by
  refine ⟨fun top => ?_, fun top => ?_, fun top => ?_⟩ <;> have h := (hW top).1 <;>
    simp only [VertexWords.word, List.nodup_append] at h
  · exact List.Nodup.of_map σ (List.nodup_reverse.1 h.1)
  · exact h.2.1.2.1.1
  · exact h.2.1.2.1.2.1.2.1.1

/-- No point interleaved with a bundle leaves it as it is. -/
theorem exists_emptyBundle_cancel (B : T.Braiding) {w w' : Bool → List α}
    (hs : ∀ top, Splits [] (w top) (w' top)) (hn : ∀ top, (w' top).Nodup) :
    ∃ h : w' = w, emptyBundle (T := T) pt (w := fun _ => []) rfl ▷ wordBundle T pt w ≫
        bundleShuffle B pt (fun _ => []) w w' =
      (λ_ (wordBundle T pt w)).hom ≫ eqToHom (congrArg (wordBundle T pt) h.symm) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  obtain rfl : w' = w := funext fun top => (Splits.nil_left (T := T) (pt := pt) (hs top)).1
  exact ⟨rfl, (emptyBundle_comp_bundleShuffle B hn).trans (Category.comp_id _).symm⟩

variable (hσ : ∀ a, pt (σ a) = opposite (pt a)) (hτ : ∀ a, pt (τ a) = opposite (pt a))
  (B : T.Braiding) [DecidableEq α] (hτi : Function.Involutive τ) {z z' : α} {p : M × Bool}

section Joined

variable (hz : pt z = p) (t : Bool) {R R' F F' S S' Lr Lf Ls : Bool → List α}
  {C : Fin 3 → List α} {c : ℂ}

/-- An end joined to the first leg. -/
theorem endVertex_joined_fst (hLr : Lr = fun _ => []) (hLf : Lf = singleWords t z)
    (hLs : Ls = fun _ => []) (sR : ∀ top, Splits (Lr top) (R top) (R' top))
    (sF : ∀ top, Splits (Lf top) (F top) (F' top)) (sS : ∀ top, Splits (Ls top) (S top) (S' top))
    {xr : 𝟙_ T.Obj ⟶ wordBundle T pt Lr} {xf : pointObj T p ⟶ wordBundle T pt Lf}
    {xs : 𝟙_ T.Obj ⟶ wordBundle T pt Ls}
    (hxr : xr ≫ eqToHom (congrArg (wordBundle T pt) hLr) = emptyBundle pt rfl)
    (hxf : xf ≫ eqToHom (congrArg (wordBundle T pt) hLf) =
      (pointEq hz).inv ≫ (singleBundle T pt z t).hom)
    (hxs : xs ≫ eqToHom (congrArg (wordBundle T pt) hLs) = emptyBundle pt rfl)
    (hc : letI := B.braidedCategory
      cupAt hτ z ≫ (BraidSlide.crossing t (pointObj T (pt z)) (pointObj T (pt (τ z)))).hom =
      c • (cupAt hτ (τ z) ≫
        pointObj T (pt (τ z)) ◁ eqToHom (congrArg (fun a => pointObj T (pt a)) (hτi z))))
    (hy : τ z ∈ (VertexWords.mk R F S C).word σ t)
    (hf : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ)
      (((VertexWords.mk R F S C).word σ t).filter fun x => decide (x ≠ τ z)) f)
    (hW : (VertexWords.mk R' F' S' C).HasCups T σ hτ) (A X : T.Obj) :
    letI := B.braidedCategory
    (α_ _ _ _).hom ≫ 𝟙_ T.Obj ◁
        (capRoot hσ B R (endVertex hσ hτ B ⟨R, F, S, C⟩ hz t A X) ≫
          (place t (pointObj T p) [wordBundle T pt F ⊗ A, wordBundle T pt S ⊗ X] 0).hom) ≫
        ((λ_ _).hom ≫ (α_ (pointObj T p) _ _).inv ≫
          _ ◁ ((ρ_ (wordBundle T pt S ⊗ X)).hom ≫ (λ_ _).inv)) ≫
        (((α_ _ _ _).inv ≫ (xf ▷ wordBundle T pt F ≫ bundleShuffle B pt Lf F F') ▷ A) ⊗ₘ
          ((α_ _ _ _).inv ≫ (xs ▷ wordBundle T pt S ≫ bundleShuffle B pt Ls S S') ▷ X)) =
      (if ((VertexWords.mk R' F' S' C).word σ t).idxOf (τ z) <
          ((VertexWords.mk R' F' S' C).word σ t).idxOf z then c else 1) •
        ((xr ▷ wordBundle T pt R ≫ bundleShuffle B pt Lr R R') ▷ (A ⊗ X) ≫
          (wordFamily hσ hτ B ⟨R', F', S', C⟩).app A X) := by
  subst hLr hLf hLs
  rw [eqToHom_refl, Category.comp_id] at hxr hxf hxs
  subst hxr hxf hxs
  obtain ⟨rfl, eS⟩ := exists_emptyBundle_cancel (T := T) (pt := pt) B sS hW.nodup_bundles.2.2
  obtain ⟨rfl, eR⟩ := exists_emptyBundle_cancel (T := T) (pt := pt) B sR hW.nodup_bundles.1
  have h := endVertex_exit_fst hσ B hτ hτi hz t sF hc hy hf hW A X
  simp only [eqToHom_refl, Category.comp_id] at eS eR
  rw [eS, eR, ← Linear.comp_smul, ← h]
  simp only [tensorHom_def]
  change (α_ _ _ _).hom ≫ _ ◁ (capRoot hσ B R' _ ≫ 𝟙 _) ≫ _ ≫ _ = _
  rw [Category.comp_id]
  monoidal

/-- An end joined to the second leg. -/
theorem endVertex_joined_snd (hLr : Lr = fun _ => []) (hLf : Lf = fun _ => [])
    (hLs : Ls = singleWords t z) (sR : ∀ top, Splits (Lr top) (R top) (R' top))
    (sF : ∀ top, Splits (Lf top) (F top) (F' top)) (sS : ∀ top, Splits (Ls top) (S top) (S' top))
    {xr : 𝟙_ T.Obj ⟶ wordBundle T pt Lr} {xf : 𝟙_ T.Obj ⟶ wordBundle T pt Lf}
    {xs : pointObj T p ⟶ wordBundle T pt Ls}
    (hxr : xr ≫ eqToHom (congrArg (wordBundle T pt) hLr) = emptyBundle pt rfl)
    (hxf : xf ≫ eqToHom (congrArg (wordBundle T pt) hLf) = emptyBundle pt rfl)
    (hxs : xs ≫ eqToHom (congrArg (wordBundle T pt) hLs) =
      (pointEq hz).inv ≫ (singleBundle T pt z t).hom)
    (hc : letI := B.braidedCategory
      cupAt hτ z ≫ (BraidSlide.crossing t (pointObj T (pt z)) (pointObj T (pt (τ z)))).hom =
      c • (cupAt hτ (τ z) ≫
        pointObj T (pt (τ z)) ◁ eqToHom (congrArg (fun a => pointObj T (pt a)) (hτi z))))
    (hy : τ z ∈ (VertexWords.mk R F S C).word σ t)
    (hf : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ)
      (((VertexWords.mk R F S C).word σ t).filter fun x => decide (x ≠ τ z)) f)
    (hW : (VertexWords.mk R' F' S' C).HasCups T σ hτ) (A X : T.Obj) :
    letI := B.braidedCategory
    (α_ _ _ _).hom ≫ 𝟙_ T.Obj ◁
        (capRoot hσ B R (endVertex hσ hτ B ⟨R, F, S, C⟩ hz t A X) ≫
          (place t (pointObj T p) [wordBundle T pt F ⊗ A, wordBundle T pt S ⊗ X] 1).hom) ≫
        ((λ_ _).hom ≫ ((λ_ (wordBundle T pt F ⊗ A)).inv ⊗ₘ
          pointObj T p ◁ (ρ_ (wordBundle T pt S ⊗ X)).hom)) ≫
        (((α_ _ _ _).inv ≫ (xf ▷ wordBundle T pt F ≫ bundleShuffle B pt Lf F F') ▷ A) ⊗ₘ
          ((α_ _ _ _).inv ≫ (xs ▷ wordBundle T pt S ≫ bundleShuffle B pt Ls S S') ▷ X)) =
      (if ((VertexWords.mk R' F' S' C).word σ t).idxOf (τ z) <
          ((VertexWords.mk R' F' S' C).word σ t).idxOf z then c else 1) •
        ((xr ▷ wordBundle T pt R ≫ bundleShuffle B pt Lr R R') ▷ (A ⊗ X) ≫
          (wordFamily hσ hτ B ⟨R', F', S', C⟩).app A X) := by
  subst hLr hLf hLs
  rw [eqToHom_refl, Category.comp_id] at hxr hxf hxs
  subst hxr hxf hxs
  obtain ⟨rfl, eF⟩ := exists_emptyBundle_cancel (T := T) (pt := pt) B sF hW.nodup_bundles.2.1
  obtain ⟨rfl, eR⟩ := exists_emptyBundle_cancel (T := T) (pt := pt) B sR hW.nodup_bundles.1
  have h := endVertex_exit_snd hσ B hτ hτi hz t sS hc hy hf hW A X
  simp only [eqToHom_refl, Category.comp_id] at eF eR
  rw [eF, eR, ← Linear.comp_smul, ← h]
  simp only [tensorHom_def]
  monoidal

/-- An end joined to the root. -/
theorem endVertex_joined_root (hzz : σ z' = z) {q : M × Bool} (hz' : pt z' = q)
    (hqp : opposite q = p) (hLr : Lr = singleWords t z') (hLf : Lf = fun _ => [])
    (hLs : Ls = fun _ => []) (sR : ∀ top, Splits (Lr top) (R top) (R' top))
    (sF : ∀ top, Splits (Lf top) (F top) (F' top)) (sS : ∀ top, Splits (Ls top) (S top) (S' top))
    {xr : pointObj T q ⟶ wordBundle T pt Lr} {xf : 𝟙_ T.Obj ⟶ wordBundle T pt Lf}
    {xs : 𝟙_ T.Obj ⟶ wordBundle T pt Ls}
    (hxr : xr ≫ eqToHom (congrArg (wordBundle T pt) hLr) =
      (pointEq hz').inv ≫ (singleBundle T pt z' t).hom)
    (hxf : xf ≫ eqToHom (congrArg (wordBundle T pt) hLf) = emptyBundle pt rfl)
    (hxs : xs ≫ eqToHom (congrArg (wordBundle T pt) hLs) = emptyBundle pt rfl)
    (hc : letI := B.braidedCategory
      cupAt hτ z ≫ (BraidSlide.crossing t (pointObj T (pt z)) (pointObj T (pt (τ z)))).hom =
      c • (cupAt hτ (τ z) ≫
        pointObj T (pt (τ z)) ◁ eqToHom (congrArg (fun a => pointObj T (pt a)) (hτi z))))
    (hy : τ z ∈ (VertexWords.mk R F S C).word σ t)
    (hf : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ)
      (((VertexWords.mk R F S C).word σ t).filter fun x => decide (x ≠ τ z)) f)
    (hW : (VertexWords.mk R' F' S' C).HasCups T σ hτ)
    {cap : pointObj T q ⊗ pointObj T p ⟶ 𝟙_ T.Obj}
    (hcap : pointObj T q ◁ eqToHom (congrArg (pointObj T) hqp) ≫ cap = adjointHom (cup q))
    (A X : T.Obj) :
    letI := B.braidedCategory
    (α_ _ _ _).hom ≫ pointObj T q ◁
        (capRoot hσ B R (endVertex hσ hτ B ⟨R, F, S, C⟩ hz t A X) ≫
          (place t (pointObj T p) [wordBundle T pt F ⊗ A, wordBundle T pt S ⊗ X] 0).hom) ≫
        ((α_ _ _ _).inv ≫ cap ▷ _ ≫ (λ_ _).hom ≫
          ((λ_ (wordBundle T pt F ⊗ A)).inv ⊗ₘ
            ((ρ_ (wordBundle T pt S ⊗ X)).hom ≫ (λ_ _).inv))) ≫
        (((α_ _ _ _).inv ≫ (xf ▷ wordBundle T pt F ≫ bundleShuffle B pt Lf F F') ▷ A) ⊗ₘ
          ((α_ _ _ _).inv ≫ (xs ▷ wordBundle T pt S ≫ bundleShuffle B pt Ls S S') ▷ X)) =
      (if ((VertexWords.mk R' F' S' C).word σ t).idxOf (τ z) <
          ((VertexWords.mk R' F' S' C).word σ t).idxOf z then c else 1) •
        ((xr ▷ wordBundle T pt R ≫ bundleShuffle B pt Lr R R') ▷ (A ⊗ X) ≫
          (wordFamily hσ hτ B ⟨R', F', S', C⟩).app A X) := by
  subst hLr hLf hLs hzz hz' hqp
  rw [eqToHom_refl, Category.comp_id] at hxr hxf hxs
  rw [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.id_comp] at hcap
  subst hxr hxf hxs hcap
  obtain ⟨rfl, eF⟩ := exists_emptyBundle_cancel (T := T) (pt := pt) B sF hW.nodup_bundles.2.1
  obtain ⟨rfl, eS⟩ := exists_emptyBundle_cancel (T := T) (pt := pt) B sS hW.nodup_bundles.2.2
  have h := endVertex_exit_root hσ B hτ hτi hz t rfl sR hc hy hf hW A X
  simp only [eqToHom_refl, Category.comp_id] at eF eS
  rw [eF, eS, ← capAt_eq_adjointHom_cup hσ rfl rfl hz]
  have hid : (pointEq (T := T) (rfl : pt z' = pt z')).inv = 𝟙 (pointObj T (pt z')) := rfl
  rw [hid, Category.id_comp, id_tensorHom, ← h]
  simp only [tensorHom_def]
  change (α_ _ _ _).hom ≫ _ ◁ (capRoot hσ B R _ ≫ 𝟙 _) ≫ _ ≫ _ = _
  rw [Category.comp_id]
  monoidal

end Joined

variable {s : M} {R R' F F' S S' Lr Lf Ls : Bool → List α} {C : Fin 3 → List α}
  {c : ℂ}

/-- The string leaves a splitting vertex across the first leg. -/
theorem endVertex_leave_fst (hz : pt z = (s, true)) (t : Bool) (hLr : Lr = fun _ => [])
    (hLf : Lf = singleWords t z) (hLs : Ls = fun _ => [])
    (sR : ∀ top, Splits (Lr top) (R top) (R' top))
    (sF : ∀ top, Splits (Lf top) (F top) (F' top)) (sS : ∀ top, Splits (Ls top) (S top) (S' top))
    {xr : 𝟙_ T.Obj ⟶ wordBundle T pt Lr} {xf : simpleObj T s ⟶ wordBundle T pt Lf}
    {xs : 𝟙_ T.Obj ⟶ wordBundle T pt Ls}
    (hxr : xr ≫ eqToHom (congrArg (wordBundle T pt) hLr) = emptyBundle pt rfl)
    (hxf : xf ≫ eqToHom (congrArg (wordBundle T pt) hLf) =
      (pointEq hz).inv ≫ (singleBundle T pt z t).hom)
    (hxs : xs ≫ eqToHom (congrArg (wordBundle T pt) hLs) = emptyBundle pt rfl)
    (hc : letI := B.braidedCategory
      cupAt hτ z ≫ (BraidSlide.crossing t (pointObj T (pt z)) (pointObj T (pt (τ z)))).hom =
      c • (cupAt hτ (τ z) ≫
        pointObj T (pt (τ z)) ◁ eqToHom (congrArg (fun a => pointObj T (pt a)) (hτi z))))
    (hy : τ z ∈ (VertexWords.mk R F S C).word σ t)
    (hf : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ)
      (((VertexWords.mk R F S C).word σ t).filter fun x => decide (x ≠ τ z)) f)
    (hW : (VertexWords.mk R' F' S' C).HasCups T σ hτ) (A X : T.Obj) :
    letI := B.braidedCategory
    (α_ _ _ _).hom ≫ exitObj T s .fst .root ◁
        (capRoot hσ B R (endVertex hσ hτ B ⟨R, F, S, C⟩ hz t A X) ≫
          (place t (simpleObj T s) [wordBundle T pt F ⊗ A, wordBundle T pt S ⊗ X] 0).hom) ≫
        leave s .fst (wordBundle T pt F ⊗ A) (wordBundle T pt S ⊗ X) ≫
        (((α_ _ _ _).inv ≫ (xf ▷ wordBundle T pt F ≫ bundleShuffle B pt Lf F F') ▷ A) ⊗ₘ
          ((α_ _ _ _).inv ≫ (xs ▷ wordBundle T pt S ≫ bundleShuffle B pt Ls S S') ▷ X)) =
      (if ((VertexWords.mk R' F' S' C).word σ t).idxOf (τ z) <
          ((VertexWords.mk R' F' S' C).word σ t).idxOf z then c else 1) •
        ((xr ▷ wordBundle T pt R ≫ bundleShuffle B pt Lr R R') ▷ (A ⊗ X) ≫
          (wordFamily hσ hτ B ⟨R', F', S', C⟩).app A X) :=
  endVertex_joined_fst hσ hτ B hτi hz t hLr hLf hLs sR sF sS hxr hxf hxs hc hy hf hW A X

/-- The string leaves a splitting vertex across the second leg. -/
theorem endVertex_leave_snd (hz : pt z = (s, true)) (t : Bool) (hLr : Lr = fun _ => [])
    (hLf : Lf = fun _ => []) (hLs : Ls = singleWords t z)
    (sR : ∀ top, Splits (Lr top) (R top) (R' top))
    (sF : ∀ top, Splits (Lf top) (F top) (F' top)) (sS : ∀ top, Splits (Ls top) (S top) (S' top))
    {xr : 𝟙_ T.Obj ⟶ wordBundle T pt Lr} {xf : 𝟙_ T.Obj ⟶ wordBundle T pt Lf}
    {xs : simpleObj T s ⟶ wordBundle T pt Ls}
    (hxr : xr ≫ eqToHom (congrArg (wordBundle T pt) hLr) = emptyBundle pt rfl)
    (hxf : xf ≫ eqToHom (congrArg (wordBundle T pt) hLf) = emptyBundle pt rfl)
    (hxs : xs ≫ eqToHom (congrArg (wordBundle T pt) hLs) =
      (pointEq hz).inv ≫ (singleBundle T pt z t).hom)
    (hc : letI := B.braidedCategory
      cupAt hτ z ≫ (BraidSlide.crossing t (pointObj T (pt z)) (pointObj T (pt (τ z)))).hom =
      c • (cupAt hτ (τ z) ≫
        pointObj T (pt (τ z)) ◁ eqToHom (congrArg (fun a => pointObj T (pt a)) (hτi z))))
    (hy : τ z ∈ (VertexWords.mk R F S C).word σ t)
    (hf : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ)
      (((VertexWords.mk R F S C).word σ t).filter fun x => decide (x ≠ τ z)) f)
    (hW : (VertexWords.mk R' F' S' C).HasCups T σ hτ) (A X : T.Obj) :
    letI := B.braidedCategory
    (α_ _ _ _).hom ≫ exitObj T s .snd .root ◁
        (capRoot hσ B R (endVertex hσ hτ B ⟨R, F, S, C⟩ hz t A X) ≫
          (place t (simpleObj T s) [wordBundle T pt F ⊗ A, wordBundle T pt S ⊗ X] 1).hom) ≫
        leave s .snd (wordBundle T pt F ⊗ A) (wordBundle T pt S ⊗ X) ≫
        (((α_ _ _ _).inv ≫ (xf ▷ wordBundle T pt F ≫ bundleShuffle B pt Lf F F') ▷ A) ⊗ₘ
          ((α_ _ _ _).inv ≫ (xs ▷ wordBundle T pt S ≫ bundleShuffle B pt Ls S S') ▷ X)) =
      (if ((VertexWords.mk R' F' S' C).word σ t).idxOf (τ z) <
          ((VertexWords.mk R' F' S' C).word σ t).idxOf z then c else 1) •
        ((xr ▷ wordBundle T pt R ≫ bundleShuffle B pt Lr R R') ▷ (A ⊗ X) ≫
          (wordFamily hσ hτ B ⟨R', F', S', C⟩).app A X) :=
  endVertex_joined_snd hσ hτ B hτi hz t hLr hLf hLs sR sF sS hxr hxf hxs hc hy hf hW A X

/-- The string leaves a splitting vertex across the root. -/
theorem endVertex_leave_root (hz : pt z = (s, true)) (t : Bool) (hzz : σ z' = z)
    (hz' : pt z' = (s, false))
    (hLr : Lr = singleWords t z') (hLf : Lf = fun _ => []) (hLs : Ls = fun _ => [])
    (sR : ∀ top, Splits (Lr top) (R top) (R' top))
    (sF : ∀ top, Splits (Lf top) (F top) (F' top)) (sS : ∀ top, Splits (Ls top) (S top) (S' top))
    {xr : simpleObj T (T.dual s) ⟶ wordBundle T pt Lr} {xf : 𝟙_ T.Obj ⟶ wordBundle T pt Lf}
    {xs : 𝟙_ T.Obj ⟶ wordBundle T pt Ls}
    (hxr : xr ≫ eqToHom (congrArg (wordBundle T pt) hLr) =
      (pointEq hz').inv ≫ (singleBundle T pt z' t).hom)
    (hxf : xf ≫ eqToHom (congrArg (wordBundle T pt) hLf) = emptyBundle pt rfl)
    (hxs : xs ≫ eqToHom (congrArg (wordBundle T pt) hLs) = emptyBundle pt rfl)
    (hc : letI := B.braidedCategory
      cupAt hτ z ≫ (BraidSlide.crossing t (pointObj T (pt z)) (pointObj T (pt (τ z)))).hom =
      c • (cupAt hτ (τ z) ≫
        pointObj T (pt (τ z)) ◁ eqToHom (congrArg (fun a => pointObj T (pt a)) (hτi z))))
    (hy : τ z ∈ (VertexWords.mk R F S C).word σ t)
    (hf : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ)
      (((VertexWords.mk R F S C).word σ t).filter fun x => decide (x ≠ τ z)) f)
    (hW : (VertexWords.mk R' F' S' C).HasCups T σ hτ) (A X : T.Obj) :
    letI := B.braidedCategory
    (α_ _ _ _).hom ≫ exitObj T s .root .root ◁
        (capRoot hσ B R (endVertex hσ hτ B ⟨R, F, S, C⟩ hz t A X) ≫
          (place t (simpleObj T s) [wordBundle T pt F ⊗ A, wordBundle T pt S ⊗ X] 0).hom) ≫
        leave s .root (wordBundle T pt F ⊗ A) (wordBundle T pt S ⊗ X) ≫
        (((α_ _ _ _).inv ≫ (xf ▷ wordBundle T pt F ≫ bundleShuffle B pt Lf F F') ▷ A) ⊗ₘ
          ((α_ _ _ _).inv ≫ (xs ▷ wordBundle T pt S ≫ bundleShuffle B pt Ls S S') ▷ X)) =
      (if ((VertexWords.mk R' F' S' C).word σ t).idxOf (τ z) <
          ((VertexWords.mk R' F' S' C).word σ t).idxOf z then c else 1) •
        ((xr ▷ wordBundle T pt R ≫ bundleShuffle B pt Lr R R') ▷ (A ⊗ X) ≫
          (wordFamily hσ hτ B ⟨R', F', S', C⟩).app A X) :=
  endVertex_joined_root hσ hτ B hτi hz t hzz hz' (q := (s, false)) rfl hLr hLf hLs sR sF sS
    hxr hxf hxs hc hy hf hW (cap := labelEvaluation s)
    ((congrArg (· ≫ labelEvaluation s) (MonoidalCategory.whiskerLeft_id _ _)).trans
      ((Category.id_comp _).trans (adjointHom_adjointHom _).symm)) A X

/-- The point leaves a fusion vertex across the first leg. -/
theorem endVertex_pointLeave_fst (hz : pt z = (s, false)) (t : Bool) (hLr : Lr = fun _ => [])
    (hLf : Lf = singleWords t z) (hLs : Ls = fun _ => [])
    (sR : ∀ top, Splits (Lr top) (R top) (R' top))
    (sF : ∀ top, Splits (Lf top) (F top) (F' top)) (sS : ∀ top, Splits (Ls top) (S top) (S' top))
    {xr : 𝟙_ T.Obj ⟶ wordBundle T pt Lr} {xf : simpleObj T (T.dual s) ⟶ wordBundle T pt Lf}
    {xs : 𝟙_ T.Obj ⟶ wordBundle T pt Ls}
    (hxr : xr ≫ eqToHom (congrArg (wordBundle T pt) hLr) = emptyBundle pt rfl)
    (hxf : xf ≫ eqToHom (congrArg (wordBundle T pt) hLf) =
      (pointEq hz).inv ≫ (singleBundle T pt z t).hom)
    (hxs : xs ≫ eqToHom (congrArg (wordBundle T pt) hLs) = emptyBundle pt rfl)
    (hc : letI := B.braidedCategory
      cupAt hτ z ≫ (BraidSlide.crossing t (pointObj T (pt z)) (pointObj T (pt (τ z)))).hom =
      c • (cupAt hτ (τ z) ≫
        pointObj T (pt (τ z)) ◁ eqToHom (congrArg (fun a => pointObj T (pt a)) (hτi z))))
    (hy : τ z ∈ (VertexWords.mk R F S C).word σ t)
    (hf : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ)
      (((VertexWords.mk R F S C).word σ t).filter fun x => decide (x ≠ τ z)) f)
    (hW : (VertexWords.mk R' F' S' C).HasCups T σ hτ) (A X : T.Obj) :
    letI := B.braidedCategory
    (α_ _ _ _).hom ≫ entryObj T s .fst .root ◁
        (capRoot hσ B R (endVertex hσ hτ B ⟨R, F, S, C⟩ hz t A X) ≫
          (place t (simpleObj T (T.dual s))
            [wordBundle T pt F ⊗ A, wordBundle T pt S ⊗ X] 0).hom) ≫
        pointLeave s .fst (wordBundle T pt F ⊗ A) (wordBundle T pt S ⊗ X) ≫
        (((α_ _ _ _).inv ≫ (xf ▷ wordBundle T pt F ≫ bundleShuffle B pt Lf F F') ▷ A) ⊗ₘ
          ((α_ _ _ _).inv ≫ (xs ▷ wordBundle T pt S ≫ bundleShuffle B pt Ls S S') ▷ X)) =
      (if ((VertexWords.mk R' F' S' C).word σ t).idxOf (τ z) <
          ((VertexWords.mk R' F' S' C).word σ t).idxOf z then c else 1) •
        ((xr ▷ wordBundle T pt R ≫ bundleShuffle B pt Lr R R') ▷ (A ⊗ X) ≫
          (wordFamily hσ hτ B ⟨R', F', S', C⟩).app A X) :=
  endVertex_joined_fst hσ hτ B hτi hz t hLr hLf hLs sR sF sS hxr hxf hxs hc hy hf hW A X

/-- The point leaves a fusion vertex across the second leg. -/
theorem endVertex_pointLeave_snd (hz : pt z = (s, false)) (t : Bool) (hLr : Lr = fun _ => [])
    (hLf : Lf = fun _ => []) (hLs : Ls = singleWords t z)
    (sR : ∀ top, Splits (Lr top) (R top) (R' top))
    (sF : ∀ top, Splits (Lf top) (F top) (F' top)) (sS : ∀ top, Splits (Ls top) (S top) (S' top))
    {xr : 𝟙_ T.Obj ⟶ wordBundle T pt Lr} {xf : 𝟙_ T.Obj ⟶ wordBundle T pt Lf}
    {xs : simpleObj T (T.dual s) ⟶ wordBundle T pt Ls}
    (hxr : xr ≫ eqToHom (congrArg (wordBundle T pt) hLr) = emptyBundle pt rfl)
    (hxf : xf ≫ eqToHom (congrArg (wordBundle T pt) hLf) = emptyBundle pt rfl)
    (hxs : xs ≫ eqToHom (congrArg (wordBundle T pt) hLs) =
      (pointEq hz).inv ≫ (singleBundle T pt z t).hom)
    (hc : letI := B.braidedCategory
      cupAt hτ z ≫ (BraidSlide.crossing t (pointObj T (pt z)) (pointObj T (pt (τ z)))).hom =
      c • (cupAt hτ (τ z) ≫
        pointObj T (pt (τ z)) ◁ eqToHom (congrArg (fun a => pointObj T (pt a)) (hτi z))))
    (hy : τ z ∈ (VertexWords.mk R F S C).word σ t)
    (hf : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ)
      (((VertexWords.mk R F S C).word σ t).filter fun x => decide (x ≠ τ z)) f)
    (hW : (VertexWords.mk R' F' S' C).HasCups T σ hτ) (A X : T.Obj) :
    letI := B.braidedCategory
    (α_ _ _ _).hom ≫ entryObj T s .snd .root ◁
        (capRoot hσ B R (endVertex hσ hτ B ⟨R, F, S, C⟩ hz t A X) ≫
          (place t (simpleObj T (T.dual s))
            [wordBundle T pt F ⊗ A, wordBundle T pt S ⊗ X] 1).hom) ≫
        pointLeave s .snd (wordBundle T pt F ⊗ A) (wordBundle T pt S ⊗ X) ≫
        (((α_ _ _ _).inv ≫ (xf ▷ wordBundle T pt F ≫ bundleShuffle B pt Lf F F') ▷ A) ⊗ₘ
          ((α_ _ _ _).inv ≫ (xs ▷ wordBundle T pt S ≫ bundleShuffle B pt Ls S S') ▷ X)) =
      (if ((VertexWords.mk R' F' S' C).word σ t).idxOf (τ z) <
          ((VertexWords.mk R' F' S' C).word σ t).idxOf z then c else 1) •
        ((xr ▷ wordBundle T pt R ≫ bundleShuffle B pt Lr R R') ▷ (A ⊗ X) ≫
          (wordFamily hσ hτ B ⟨R', F', S', C⟩).app A X) :=
  endVertex_joined_snd hσ hτ B hτi hz t hLr hLf hLs sR sF sS hxr hxf hxs hc hy hf hW A X

/-- The point leaves a fusion vertex across the root. -/
theorem endVertex_pointLeave_root (hz : pt z = (s, false)) (t : Bool) (hzz : σ z' = z)
    (hz' : pt z' = (s, true)) (hLr : Lr = singleWords t z') (hLf : Lf = fun _ => [])
    (hLs : Ls = fun _ => []) (sR : ∀ top, Splits (Lr top) (R top) (R' top))
    (sF : ∀ top, Splits (Lf top) (F top) (F' top)) (sS : ∀ top, Splits (Ls top) (S top) (S' top))
    {xr : simpleObj T s ⟶ wordBundle T pt Lr} {xf : 𝟙_ T.Obj ⟶ wordBundle T pt Lf}
    {xs : 𝟙_ T.Obj ⟶ wordBundle T pt Ls}
    (hxr : xr ≫ eqToHom (congrArg (wordBundle T pt) hLr) =
      (pointEq hz').inv ≫ (singleBundle T pt z' t).hom)
    (hxf : xf ≫ eqToHom (congrArg (wordBundle T pt) hLf) = emptyBundle pt rfl)
    (hxs : xs ≫ eqToHom (congrArg (wordBundle T pt) hLs) = emptyBundle pt rfl)
    (hc : letI := B.braidedCategory
      cupAt hτ z ≫ (BraidSlide.crossing t (pointObj T (pt z)) (pointObj T (pt (τ z)))).hom =
      c • (cupAt hτ (τ z) ≫
        pointObj T (pt (τ z)) ◁ eqToHom (congrArg (fun a => pointObj T (pt a)) (hτi z))))
    (hy : τ z ∈ (VertexWords.mk R F S C).word σ t)
    (hf : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ)
      (((VertexWords.mk R F S C).word σ t).filter fun x => decide (x ≠ τ z)) f)
    (hW : (VertexWords.mk R' F' S' C).HasCups T σ hτ) (A X : T.Obj) :
    letI := B.braidedCategory
    (α_ _ _ _).hom ≫ entryObj T s .root .root ◁
        (capRoot hσ B R (endVertex hσ hτ B ⟨R, F, S, C⟩ hz t A X) ≫
          (place t (simpleObj T (T.dual s))
            [wordBundle T pt F ⊗ A, wordBundle T pt S ⊗ X] 0).hom) ≫
        pointLeave s .root (wordBundle T pt F ⊗ A) (wordBundle T pt S ⊗ X) ≫
        (((α_ _ _ _).inv ≫ (xf ▷ wordBundle T pt F ≫ bundleShuffle B pt Lf F F') ▷ A) ⊗ₘ
          ((α_ _ _ _).inv ≫ (xs ▷ wordBundle T pt S ≫ bundleShuffle B pt Ls S S') ▷ X)) =
      (if ((VertexWords.mk R' F' S' C).word σ t).idxOf (τ z) <
          ((VertexWords.mk R' F' S' C).word σ t).idxOf z then c else 1) •
        ((xr ▷ wordBundle T pt R ≫ bundleShuffle B pt Lr R R') ▷ (A ⊗ X) ≫
          (wordFamily hσ hτ B ⟨R', F', S', C⟩).app A X) :=
  endVertex_joined_root hσ hτ B hτi hz t hzz hz' (q := (s, true)) rfl hLr hLf hLs sR sF sS
    hxr hxf hxs hc hy hf hW (cap := adjointHom (cup (s, true)))
    ((congrArg (· ≫ adjointHom (cup (T := T) (s, true)))
      (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.id_comp _)) A X

end LatticeConjectures.Modular
