import Canon.Lemmas.InfinityCat.InitialExtension
import Canon.Lemmas.InfinityCat.ModuleCategory.MapOfEnds
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Uniqueness of the map between the ends

The map between the ends of a coCartesian fibration over `K × Δ¹` is unique up to an equivalence of
its targets.  Over a square, with constant families over the two sides that start at the first
corner, the two other sides have the same map between their ends.

## Main results

* `FurtherTheory.IsMapOfEnds.exists_isEquivalenceOver`
* `FurtherTheory.isMapOfEnds_of_family`: a family of coCartesian edges leads between the ends.
* `FurtherTheory.exists_isMapOfEnds_of_diagram`: the two sides of a square of infinity-categories.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open InfinityCat InfinityCat.transportArrows

namespace FurtherTheory

section Fibrations

variable {K E F Y Y' : SSet.{u}} [Quasicategory K] {P : E ⟶ K ⊗ Δ[1]} {a : F ⟶ E} {p : F ⟶ K}
  {q : Y ⟶ K} {q' : Y' ⟶ K}

/-- **The map between the ends is unique** up to an equivalence of its targets. -/
theorem IsMapOfEnds.exists_isEquivalenceOver (hP : IsCoCartesianFibration P)
    (sq : IsPullback a p P ι₀) {f : F ⟶ Y} {f' : F ⟶ Y'} (h : IsMapOfEnds P a q f)
    (h' : IsMapOfEnds P a q' f') :
    ∃ y : Y ⟶ Y', IsEquivalenceOver q q' y ∧ AreNaturallyEquivalentOver q' f' (f ≫ y) := by
  have hq := (h.isAssociatedMap hP sq).2.isCoCartesianFibration hP
  have hq' := (h'.isAssociatedMap hP sq).2.isCoCartesianFibration hP
  have := hq'.1
  obtain ⟨s, t, hs, ht, hst⟩ := h
  obtain ⟨s', t', hs', ht', hst'⟩ := h'
  obtain rfl := eq_lift_of_start sq hs
  obtain rfl := eq_lift_of_start sq hs'
  obtain ⟨σ, -, hσ, -⟩ := exists_start_section hP sq
  obtain ⟨r, hr, hr', -⟩ := ht.exists_inverse (isCoCartesianFibration_lastPart hP)
  have e {Z : SSet.{u}} (g : F ⟶ Z) : σ ≫ sq.lift _ _ start_comp ≫ g = g :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) hσ).trans (Category.id_comp g))
  refine ⟨r ≫ t', hr.comp ht' hq, ?_⟩
  have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_left σ hst'
  have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_right (r := q') (r ≫ t')
    (by rw [Category.assoc, ht'.1, hr.1]) (CatTransfer.areNaturallyEquivalentOver_comp_left σ hst)
  have h₃ := CatTransfer.areNaturallyEquivalentOver_comp_left (σ ≫ target P)
    (CatTransfer.areNaturallyEquivalentOver_comp_right t' ht'.1 hr')
  rw [e] at h₁ h₂
  simp only [Category.assoc, Category.id_comp] at h₂ h₃
  exact CatTransfer.areNaturallyEquivalentOver_trans hq' h₁
    (CatTransfer.areNaturallyEquivalentOver_trans hq' h₃
      (CatTransfer.areNaturallyEquivalentOver_symm hq' h₂))

/-- **A family of coCartesian edges** over `{k} × Δ¹` leads between the ends. -/
theorem isMapOfEnds_of_family (hP : IsCoCartesianFibration P) (sq : IsPullback a p P ι₀)
    {b : Y ⟶ E} (sq' : IsPullback b q P ι₁) {v : F ⊗ Δ[1] ⟶ E} (hv : v ≫ P = p ▷ Δ[1])
    (hv₀ : ι₀ ≫ v = a)
    (hc : ∀ x, IsCoCartesianEdge P (yonedaEquiv (lift (SSet.const x) (𝟙 _) ≫ v))) {f : F ⟶ Y}
    (hf : f ≫ b = ι₁ ≫ v) (hfq : f ≫ q = p) : IsMapOfEnds P a q f := by
  obtain ⟨w, hw, hw₀, hw₁⟩ := exists_lift hv hc
  have hq := hP.of_isPullback sq'
  have := hq.1
  have hsa : sq.lift _ _ start_comp ≫ a = coCartesianArrowsOver.start _ _ := sq.lift_fst _ _ _
  have hsp : sq.lift _ _ start_comp ≫ p = transportArrows.proj P := sq.lift_snd _ _ _
  obtain ⟨e, he, heb⟩ : ∃ e, IsEquivalenceOver (lastPart.proj P) q e ∧ e ≫ b = Subcomplex.ι _ := by
    have hl := isCoCartesianFibration_lastPart hP
    have := hl.1
    have := quasicategory_of_innerFibration (lastPart.proj P)
    let e := (FurtherNotions.AssociatedMap.isPullback_lastPart P).isoIsPullback _ _ sq'
    exact ⟨e.hom, (isEquivalence_of_isIso e.hom).isEquivalenceOver hl hq
      (IsPullback.isoIsPullback_hom_snd _ _ _ _), IsPullback.isoIsPullback_hom_fst _ _ _ _⟩
  refine ⟨sq.lift _ _ start_comp, e, hsa, he, ?_⟩
  have key : AreNaturallyEquivalentOver (transportArrows.proj P) (sq.lift _ _ start_comp ≫ w)
      (𝟙 _) := by
    have := hP.1
    refine areNaturallyEquivalentOver_of_start hP ?_ ?_
    · rw [Category.assoc, hw, hsp, Category.id_comp]
    · rw [Category.assoc, hw₀, hv₀, hsa, Category.id_comp]
      exact CatTransfer.areNaturallyEquivalentOver_rfl _
  have h := CatTransfer.areNaturallyEquivalentOver_comp_right (r := q) (target P ≫ e)
    (by rw [Category.assoc, he.1, target_proj]) key
  have hwf : w ≫ target P ≫ e = f := by
    refine sq'.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, heb, target_ι, hw₁, hf]
    · rw [Category.assoc, Category.assoc, he.1, target_proj, hw, hfq]
  rwa [Category.assoc, hwf, Category.id_comp] at h

end Fibrations

section Square

variable {K E F : SSet.{u}} {P : E ⟶ (K ⊗ Δ[1]) ⊗ Δ[1]}
  (hP : IsCoCartesianFibration P) {p : F ⟶ K} {c d : F ⊗ Δ[1] ⟶ E}
  (hc : c ≫ P = p ▷ Δ[1] ≫ ι₀) (hd : d ≫ P = (p ≫ ι₀) ▷ Δ[1]) (hcd : ι₀ ≫ c = ι₀ ≫ d)
  (hdc : ∀ x, IsCoCartesianEdge P (yonedaEquiv (lift (SSet.const x) (𝟙 _) ≫ d)))

include hP hc hd hcd hdc

/-- Over a square there is a family of coCartesian edges that is given on the side `d` and starts at
the side `c`. -/
theorem exists_square : ∃ V : (F ⊗ Δ[1]) ⊗ Δ[1] ⟶ E,
    V ≫ P = p ▷ Δ[1] ▷ Δ[1] ∧ ι₀ ≫ V = c ∧ ι₀ ▷ Δ[1] ≫ V = d ∧
      ∀ x, IsCoCartesianEdge P (yonedaEquiv (lift (SSet.const x) (𝟙 _) ≫ V)) := by
  have := hP.1
  let A : (F ⊗ Δ[1]).Subcomplex := Subcomplex.range ι₀
  let j : F ⟶ (A : SSet.{u}) := Subcomplex.toRange ι₀
  have hj : j ≫ A.ι = ι₀ := Subcomplex.toRange_ι _
  have hA : A.ι ≫ fst _ _ ≫ ι₀ = A.ι := by
    have : Epi j := inferInstance
    rw [← cancel_epi j, reassoc_of% hj, ι₀_fst_assoc, hj]
  have hjA : j ≫ A.ι ≫ fst _ _ = 𝟙 F := by rw [reassoc_of% hj, ι₀_fst]
  have hj₀ {Z : SSet.{u}} (g : F ⊗ Δ[1] ⟶ Z) : j ▷ Δ[1] ≫ (A.ι ≫ fst _ _) ▷ Δ[1] ≫ g = g := by
    rw [← MonoidalCategory.comp_whiskerRight_assoc, hjA, MonoidalCategory.id_whiskerRight,
      Category.id_comp]
  have hcv : c ≫ P = ι₀ ≫ p ▷ Δ[1] ▷ Δ[1] := hc.trans (SSet.ι₀_comp (p ▷ Δ[1])).symm
  have h₁ : ι₀ ≫ (A.ι ≫ fst _ _) ▷ Δ[1] ≫ d = A.ι ≫ c := by
    rw [reassoc_of% SSet.ι₀_comp (A.ι ≫ fst F Δ[1]), ← hcd, reassoc_of% hA]
  have h₂ : ((A.ι ≫ fst _ _) ▷ Δ[1] ≫ d) ≫ P = A.ι ▷ Δ[1] ≫ p ▷ Δ[1] ▷ Δ[1] := by
    rw [Category.assoc, hd, ← MonoidalCategory.comp_whiskerRight,
      ← MonoidalCategory.comp_whiskerRight, ← SSet.ι₀_comp p, Category.assoc, reassoc_of% hA]
  obtain ⟨V, hVA, hV₀, hV, hVc⟩ := exists_coCartesian_homotopy_extension (p := P) A
    ((A.ι ≫ fst _ _) ▷ Δ[1] ≫ d) c (p ▷ Δ[1] ▷ Δ[1]) h₁ h₂ hcv (fun k => by
      have h := hdc ((A.ι ≫ fst _ _).app _ k)
      rwa [← SSet.const_comp, ← Category.id_comp (𝟙 Δ[1]), ← lift_whiskerRight, Category.assoc]
        at h) fun b _ => hP.2 _ _ ((δ_one_component _ b).trans
          (congrArg (fun φ : F ⊗ Δ[1] ⟶ _ => φ.app _ b) hcv.symm))
  refine ⟨V, hV, hV₀, ?_, hVc⟩
  rw [← hj, MonoidalCategory.comp_whiskerRight, Category.assoc, hVA, hj₀]

/-- **The two other sides of a square** have the same map between their ends, if there are families
of coCartesian edges over the two sides that start at the first corner. -/
theorem exists_isMapOfEnds_of_square [Quasicategory K] {E₁ E₂ : SSet.{u}}
    {b₁ : E₁ ⟶ E} {P₁ : E₁ ⟶ K ⊗ Δ[1]} (sq₁ : IsPullback b₁ P₁ P (ι₁ ▷ Δ[1]))
    {b₂ : E₂ ⟶ E} {P₂ : E₂ ⟶ K ⊗ Δ[1]} (sq₂ : IsPullback b₂ P₂ P ι₁)
    {a₁ : F ⟶ E₁} (s₁ : IsPullback a₁ p P₁ ι₀) {a₂ : F ⟶ E₂} (s₂ : IsPullback a₂ p P₂ ι₀)
    (hca : ι₁ ≫ c = a₁ ≫ b₁) (hda : ι₁ ≫ d = a₂ ≫ b₂)
    (hcc : ∀ x, IsCoCartesianEdge P (yonedaEquiv (lift (SSet.const x) (𝟙 _) ≫ c))) :
    ∃ (Y : SSet.{u}) (q : Y ⟶ K) (f : F ⟶ Y), IsMapOfEnds P₁ a₁ q f ∧ IsMapOfEnds P₂ a₂ q f := by
  obtain ⟨V, hV, hV₀, hV₀', hVc⟩ := exists_square hP hc hd hcd hdc
  have hP₁ := hP.of_isPullback sq₁
  have hP₂ := hP.of_isPullback sq₂
  have e₁ : (ι₁ ▷ Δ[1] ≫ V) ≫ P = p ▷ Δ[1] ≫ ι₁ ▷ Δ[1] := by
    rw [Category.assoc, hV, ← MonoidalCategory.comp_whiskerRight,
      ← MonoidalCategory.comp_whiskerRight, SSet.ι₁_comp]
  have e₂ : (ι₁ ≫ V) ≫ P = p ▷ Δ[1] ≫ ι₁ := by rw [Category.assoc, hV, SSet.ι₁_comp]
  let v₁ : F ⊗ Δ[1] ⟶ E₁ := sq₁.lift _ _ e₁
  let v₂ : F ⊗ Δ[1] ⟶ E₂ := sq₂.lift _ _ e₂
  have hv₁ : v₁ ≫ b₁ = ι₁ ▷ Δ[1] ≫ V := sq₁.lift_fst _ _ _
  have hv₂ : v₂ ≫ b₂ = ι₁ ≫ V := sq₂.lift_fst _ _ _
  have hv₁' : v₁ ≫ P₁ = p ▷ Δ[1] := sq₁.lift_snd _ _ _
  have hv₂' : v₂ ≫ P₂ = p ▷ Δ[1] := sq₂.lift_snd _ _ _
  have sq := IsPullback.of_hasPullback P ((ι₁ : K ⟶ _) ≫ ι₁)
  have e₃ : (ι₁ ≫ ι₁ ≫ V) ≫ P = p ≫ ι₁ ≫ ι₁ := by
    rw [Category.assoc, e₂, ← Category.assoc, SSet.ι₁_comp, Category.assoc]
  let f : F ⟶ pullback P ((ι₁ : K ⟶ _) ≫ ι₁) := sq.lift _ _ e₃
  have hf : f ≫ pullback.fst _ _ = ι₁ ≫ ι₁ ≫ V := sq.lift_fst _ _ _
  have hf' : f ≫ pullback.snd _ _ = p := sq.lift_snd _ _ _
  have h₁ : pullback.fst P ((ι₁ : K ⟶ _) ≫ ι₁) ≫ P = (pullback.snd _ _ ≫ ι₁) ≫ ι₁ ▷ Δ[1] := by
    rw [Category.assoc, SSet.ι₁_comp, pullback.condition]
  have h₂ : pullback.fst P ((ι₁ : K ⟶ _) ≫ ι₁) ≫ P = (pullback.snd _ _ ≫ ι₁) ≫ ι₁ := by
    rw [Category.assoc, pullback.condition]
  refine ⟨_, pullback.snd P ((ι₁ : K ⟶ _) ≫ ι₁), f, ?_, ?_⟩
  · refine isMapOfEnds_of_family hP₁ s₁ (b := sq₁.lift _ _ h₁) ?_ hv₁' ?_ (fun x => ?_) ?_ hf'
    · refine IsPullback.of_right ?_ (sq₁.lift_snd _ _ _) sq₁
      rwa [sq₁.lift_fst, SSet.ι₁_comp]
    · refine sq₁.hom_ext ?_ ?_
      · rw [Category.assoc, hv₁, reassoc_of% SSet.ι₀_comp (ι₁ : F ⟶ _), hV₀, hca]
      · rw [Category.assoc, hv₁', SSet.ι₀_comp, s₁.w]
    · refine IsCoCartesianEdge.of_isPullback sq₁ ?_
      have h := hVc (ι₁.app _ x)
      rwa [← SSet.const_comp, ← Category.id_comp (𝟙 Δ[1]), ← lift_whiskerRight, Category.assoc,
        ← hv₁, ← Category.assoc, SSet.yonedaEquiv_comp] at h
    · refine sq₁.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, sq₁.lift_fst, hv₁, hf,
          reassoc_of% SSet.ι₁_comp (ι₁ : F ⟶ _)]
      · rw [Category.assoc, Category.assoc, sq₁.lift_snd, hv₁', SSet.ι₁_comp, reassoc_of% hf']
  · refine isMapOfEnds_of_family hP₂ s₂ (b := sq₂.lift _ _ h₂) ?_ hv₂' ?_ (fun x => ?_) ?_ hf'
    · refine IsPullback.of_right ?_ (sq₂.lift_snd _ _ _) sq₂
      rwa [sq₂.lift_fst]
    · refine sq₂.hom_ext ?_ ?_
      · rw [Category.assoc, hv₂, ← reassoc_of% SSet.ι₁_comp (ι₀ : F ⟶ _), hV₀', hda]
      · rw [Category.assoc, hv₂', SSet.ι₀_comp, s₂.w]
    · refine IsCoCartesianEdge.of_isPullback sq₂ ?_
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hv₂, SSet.yonedaEquiv_comp]
      have := quasicategory_cylinder K
      have := quasicategory_cylinder (K ⊗ Δ[1])
      refine isCoCartesianEdge_app_end hP.1 V _ ?_ hVc
      rw [hV₀, ← SSet.yonedaEquiv_comp]
      exact hcc x
    · refine sq₂.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, sq₂.lift_fst, hv₂, hf]
      · rw [Category.assoc, Category.assoc, sq₂.lift_snd, hv₂', SSet.ι₁_comp, reassoc_of% hf']

end Square

section Parts

variable {K K' K'' : SSet.{u}} {χ : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}
  {ψ : SSet.uliftFunctor.{u + 1, u}.obj K' ⟶ CatInfty.{u}}
  {ω : SSet.uliftFunctor.{u + 1, u}.obj K'' ⟶ CatInfty.{u}} {r s : K' ⟶ K} {r' : K'' ⟶ K'}

/-- The fibration of a restricted diagram maps to that of the diagram. -/
noncomputable def partOf (h : ψ = SSet.uliftFunctor.{u + 1, u}.map r ≫ χ) :
    catElements ψ ⟶ catElements χ :=
  eqToHom (congrArg catElements h) ≫ elementsPull CatObj.forget r χ

/-- It is the part over the shape of the restricted diagram. -/
theorem isPullback_partOf (h : ψ = SSet.uliftFunctor.{u + 1, u}.map r ≫ χ) :
    IsPullback (partOf h) (catElements.proj ψ) (catElements.proj χ) r := by
  subst h
  exact isPullback_elementsPull CatObj.forget r χ

/-- Restrictions can be made one after the other. -/
theorem partOf_comp (h : ψ = SSet.uliftFunctor.{u + 1, u}.map r ≫ χ)
    (h' : ω = SSet.uliftFunctor.{u + 1, u}.map r' ≫ ψ) : partOf h' ≫ partOf h =
      partOf (r := r' ≫ r) (h'.trans (congrArg (_ ≫ ·) h)) := by
  subst h
  subst h'
  rfl

/-- Restrictions along equal maps are equal. -/
theorem partOf_congr (hrs : r = s) (h : ψ = SSet.uliftFunctor.{u + 1, u}.map r ≫ χ)
    (h' : ψ = SSet.uliftFunctor.{u + 1, u}.map s ≫ χ) : partOf h = partOf h' := by
  subst hrs
  rfl

end Parts

section Constant

variable {K K' : SSet.{u}} {φ : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}
  {χ : SSet.uliftFunctor.{u + 1, u}.obj K' ⟶ CatInfty.{u}} {r : K ⊗ Δ[1] ⟶ K'}
  (h : SSet.uliftFunctor.{u + 1, u}.map (fst K Δ[1]) ≫ φ = SSet.uliftFunctor.{u + 1, u}.map r ≫ χ)

variable (φ) in
/-- The constant families in the fibration of a constant diagram. -/
noncomputable def constantFamily :
    catElements φ ⊗ Δ[1] ⟶ catElements (SSet.uliftFunctor.{u + 1, u}.map (fst K Δ[1]) ≫ φ) :=
  (isPullback_partOf (r := fst K Δ[1]) rfl).lift (fst _ _) (catElements.proj φ ▷ Δ[1])
    (whiskerRight_fst _ _).symm

/-- They are constant. -/
theorem constantFamily_fst : constantFamily φ ≫ partOf (r := fst K Δ[1]) rfl = fst _ _ :=
  IsPullback.lift_fst _ _ _ _

/-- They lie over the edges `{k} × Δ¹`. -/
theorem constantFamily_proj :
    constantFamily φ ≫ catElements.proj _ = catElements.proj φ ▷ Δ[1] :=
  IsPullback.lift_snd _ _ _ _

/-- Their ends are the elements of the diagram. -/
theorem comp_constantFamily {i : K ⟶ K ⊗ Δ[1]} {i' : catElements φ ⟶ catElements φ ⊗ Δ[1]}
    (hi : i ≫ fst _ _ = 𝟙 K) (hi' : i' ≫ fst _ _ = 𝟙 _)
    (hi'' : i' ≫ catElements.proj φ ▷ Δ[1] = catElements.proj φ ≫ i)
    (h' : φ = SSet.uliftFunctor.{u + 1, u}.map (i ≫ r) ≫ χ) :
    i' ≫ constantFamily φ ≫ partOf h = partOf h' := by
  have e : φ = SSet.uliftFunctor.{u + 1, u}.map i ≫ SSet.uliftFunctor.{u + 1, u}.map (fst K Δ[1]) ≫
      φ := (congrArg (SSet.uliftFunctor.{u + 1, u}.map · ≫ φ) hi).symm
  have key : i' ≫ constantFamily φ = partOf e := by
    refine (isPullback_partOf (r := fst K Δ[1]) (χ := φ) rfl).hom_ext ?_ ?_
    · rw [Category.assoc, constantFamily_fst, hi', partOf_comp]
      exact (partOf_congr hi _ rfl).symm
    · rw [Category.assoc, constantFamily_proj, hi'']
      exact (isPullback_partOf e).w.symm
  rw [← Category.assoc, key, partOf_comp]

/-- They consist of coCartesian edges. -/
theorem isCoCartesianEdge_constantFamily [Quasicategory K] (x) :
    IsCoCartesianEdge (catElements.proj χ)
      (yonedaEquiv (lift (SSet.const x) (𝟙 _) ≫ constantFamily φ ≫ partOf h)) := by
  rw [← Category.assoc, SSet.yonedaEquiv_comp, Straightening.isCoCartesianEdge_app_iff_of_isPullback
    (isCoCartesianFibration_catElementsProj χ) (isPullback_partOf h)]
  refine IsCoCartesianEdge.of_isPullback (isPullback_partOf (r := fst K Δ[1]) (χ := φ) rfl) ?_
  rw [← SSet.yonedaEquiv_comp, Category.assoc, constantFamily_fst, lift_fst]
  exact (InfinityCat.const_app_edge x (yonedaEquiv (𝟙 Δ[1]))).symm ▸
    isCoCartesianEdge_σ (isCoCartesianFibration_catElementsProj φ).1 x

/-- **Two sides of a square of diagrams.**  If a diagram over a square is constant on the two sides
that start at the first corner, then the two other sides have the same map between the ends. -/
theorem exists_isMapOfEnds_of_diagram [Quasicategory K]
    {χ : SSet.uliftFunctor.{u + 1, u}.obj ((K ⊗ Δ[1]) ⊗ Δ[1]) ⟶ CatInfty.{u}}
    (h₀ : SSet.uliftFunctor.{u + 1, u}.map (fst K Δ[1]) ≫ φ =
      SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ χ)
    (h₀' : SSet.uliftFunctor.{u + 1, u}.map (fst K Δ[1]) ≫ φ =
      SSet.uliftFunctor.{u + 1, u}.map (ι₀ ▷ Δ[1]) ≫ χ)
    {χ₁ χ₂ : SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ Δ[1]) ⟶ CatInfty.{u}}
    (hχ₁ : χ₁ = SSet.uliftFunctor.{u + 1, u}.map (ι₁ ▷ Δ[1]) ≫ χ)
    (hχ₂ : χ₂ = SSet.uliftFunctor.{u + 1, u}.map ι₁ ≫ χ)
    (h₁ : φ = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ χ₁)
    (h₂ : φ = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ χ₂) :
    ∃ (Y : SSet.{u}) (q : Y ⟶ K) (f : catElements φ ⟶ Y),
      IsMapOfEnds (catElements.proj χ₁) (firstPart h₁) q f ∧
        IsMapOfEnds (catElements.proj χ₂) (firstPart h₂) q f := by
  have hc : (constantFamily φ ≫ partOf h₀) ≫ catElements.proj χ =
      catElements.proj φ ▷ Δ[1] ≫ ι₀ := by
    rw [Category.assoc, (isPullback_partOf h₀).w, ← Category.assoc, constantFamily_proj]
  have hd : (constantFamily φ ≫ partOf h₀') ≫ catElements.proj χ =
      (catElements.proj φ ≫ ι₀) ▷ Δ[1] := by
    rw [Category.assoc, (isPullback_partOf h₀').w, ← Category.assoc, constantFamily_proj,
      MonoidalCategory.comp_whiskerRight]
  have e (i : K ⟶ K ⊗ Δ[1]) := congrArg (SSet.uliftFunctor.{u + 1, u}.map i ≫ ·) h₀
  have e' (i : K ⟶ K ⊗ Δ[1]) := congrArg (SSet.uliftFunctor.{u + 1, u}.map i ≫ ·) h₀'
  refine exists_isMapOfEnds_of_square (isCoCartesianFibration_catElementsProj χ) hc hd ?_
    (isCoCartesianEdge_constantFamily h₀') (isPullback_partOf hχ₁) (isPullback_partOf hχ₂)
      (isPullback_firstPart h₁) (isPullback_firstPart h₂) ?_ ?_
        (isCoCartesianEdge_constantFamily h₀)
  · exact (comp_constantFamily h₀ (ι₀_fst _) (ι₀_fst _) (SSet.ι₀_comp _) (e ι₀)).trans
      ((partOf_congr (SSet.ι₀_comp ι₀).symm _ _).trans
        (comp_constantFamily h₀' (ι₀_fst _) (ι₀_fst _) (SSet.ι₀_comp _) (e' ι₀)).symm)
  · exact (comp_constantFamily h₀ (ι₁_fst _) (ι₁_fst _) (SSet.ι₁_comp _) (e ι₁)).trans
      ((partOf_congr (SSet.ι₀_comp ι₁).symm _ _).trans (partOf_comp hχ₁ h₁).symm)
  · exact (comp_constantFamily h₀' (ι₁_fst _) (ι₁_fst _) (SSet.ι₁_comp _) (e' ι₁)).trans
      ((partOf_congr (SSet.ι₁_comp ι₀) _ _).trans (partOf_comp hχ₂ h₂).symm)

end Constant

end FurtherTheory
