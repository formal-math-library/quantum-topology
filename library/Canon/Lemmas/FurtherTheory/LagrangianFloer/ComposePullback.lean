/-
Pull back of vanishing cycles along a composite.
-/
import Canon.FurtherTheory.LagrangianFloer.VanishingPullback
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LocalSystemComp
import Canon.Lemmas.FurtherTheory.LagrangianFloer.PullbackCoherence
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ResolvedCone

/-!
# Pull back of vanishing cycles along a composite

In the derived category the maps of vanishing cycles given by two maps of spaces compose.

## Main results

* `FurtherTheory.LagrangianFloer.Q_map_vanishingCyclesMap_comp`
* `FurtherTheory.LagrangianFloer.Q_map_vanishingCyclesPullback_comp`
-/

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

section Cone

variable {C D E : Type*} [Category C] [Abelian C] [Category D] [Abelian D] [Category E] [Abelian E]
  {K L : CochainComplex C ℤ} {φ : K ⟶ L} (H : C ⥤ D) [H.Additive] (H' : D ⥤ E) [H'.Additive]
  {H'' : C ⥤ E} [H''.Additive] (α : H ⋙ H' ⟶ H'')

open CochainComplex.mappingCone in
/-- The components of a map of cones. -/
theorem mappingCone_map_f {K' L' : CochainComplex C ℤ} {φ' : K' ⟶ L'} (a : K ⟶ K') (b : L ⟶ L')
    (w : φ ≫ b = a ≫ φ') (n : ℤ) :
    (map φ φ' a b w).f n ≫ (fst φ').1.v n (n + 1) rfl =
        (fst φ).1.v n (n + 1) rfl ≫ a.f (n + 1) ∧
      (map φ φ' a b w).f n ≫ (snd φ').v n n (add_zero n) =
        (snd φ).v n n (add_zero n) ≫ b.f n := by
  constructor <;>
  simp [map, CochainComplex.mappingCone.ext_from_iff _ _ _ rfl]

open CochainComplex.mappingCone in
/-- The components of the map from the image of a cone. -/
theorem coneImageMap_f {Y Z : CochainComplex D ℤ} {ψ : Y ⟶ Z}
    {p : (H.mapHomologicalComplex _).obj K ⟶ Y} {q : (H.mapHomologicalComplex _).obj L ⟶ Z}
    (w : (H.mapHomologicalComplex _).map φ ≫ q = p ≫ ψ) (n : ℤ) :
    (coneImageMap φ H p q w).f n ≫ (fst ψ).1.v n (n + 1) rfl =
        H.map ((fst φ).1.v n (n + 1) rfl) ≫ p.f (n + 1) ∧
      (coneImageMap φ H p q w).f n ≫ (snd ψ).v n n (add_zero n) =
        H.map ((snd φ).v n n (add_zero n)) ≫ q.f n := by
  obtain ⟨h₁, h₂⟩ := mappingCone_map_f p q w n
  have e : (coneImageMap φ H p q w).f n =
      (mapHomologicalComplexXIso' φ H n (n + 1) rfl).hom ≫ (map _ _ p q w).f n := by
    rw [← mapHomologicalComplexXIso_eq]
    rfl
  rw [e, mapHomologicalComplexXIso'_hom]
  have k₁ {A B B' X : D} (u : A ⟶ B) (i : B ⟶ X) (v : A ⟶ B') (r : B' ⟶ X) (g : X ⟶ B)
      (hi : i ≫ g = 𝟙 B) (hr : r ≫ g = 0) : (u ≫ i + v ≫ r) ≫ g = u := by simp [hi, hr]
  have k₂ {A B B' X : D} (u : A ⟶ B) (i : B ⟶ X) (v : A ⟶ B') (r : B' ⟶ X) (g : X ⟶ B')
      (hi : i ≫ g = 0) (hr : r ≫ g = 𝟙 B') : (u ≫ i + v ≫ r) ≫ g = v := by simp [hi, hr]
  constructor
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (k₁ _ _ _ _ _ (inl_v_fst_v _ _ _ _) (inr_f_fst_v _ _ _ _)))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (k₂ _ _ _ _ _ (inl_v_snd_v _ _ _ _) (inr_f_snd_v _ _)))

/-- Maps from images of cones compose. -/
theorem map_coneImageMap_comp {Y Z : CochainComplex D ℤ} {ψ : Y ⟶ Z}
    {p : (H.mapHomologicalComplex _).obj K ⟶ Y} {q : (H.mapHomologicalComplex _).obj L ⟶ Z}
    (w : (H.mapHomologicalComplex _).map φ ≫ q = p ≫ ψ) {Y' Z' : CochainComplex E ℤ}
    {ψ' : Y' ⟶ Z'} {p' : (H'.mapHomologicalComplex _).obj Y ⟶ Y'}
    {q' : (H'.mapHomologicalComplex _).obj Z ⟶ Z'}
    (w' : (H'.mapHomologicalComplex _).map ψ ≫ q' = p' ≫ ψ')
    {p'' : (H''.mapHomologicalComplex _).obj K ⟶ Y'}
    {q'' : (H''.mapHomologicalComplex _).obj L ⟶ Z'}
    (w'' : (H''.mapHomologicalComplex _).map φ ≫ q'' = p'' ≫ ψ')
    (hp : (H'.mapHomologicalComplex _).map p ≫ p' =
      (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app K ≫ p'')
    (hq : (H'.mapHomologicalComplex _).map q ≫ q' =
      (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app L ≫ q'') :
    (H'.mapHomologicalComplex _).map (coneImageMap φ H p q w) ≫ coneImageMap ψ H' p' q' w' =
      (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app (CochainComplex.mappingCone φ) ≫
        coneImageMap φ H'' p'' q'' w'' := by
  ext n
  have hp' : H'.map (p.f (n + 1)) ≫ p'.f (n + 1) = α.app (K.X (n + 1)) ≫ p''.f (n + 1) :=
    congrArg (HomologicalComplex.Hom.f · (n + 1)) hp
  have hq' : H'.map (q.f n) ≫ q'.f n = α.app (L.X n) ≫ q''.f n :=
    congrArg (HomologicalComplex.Hom.f · n) hq
  have h₁ (X : C) (a : (CochainComplex.mappingCone φ).X n ⟶ X) :
      H'.map (H.map a) ≫ α.app X = α.app _ ≫ H''.map a := α.naturality a
  refine CochainComplex.mappingCone.ext_to _ n (n + 1) rfl ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (coneImageMap_f H' w' n).1).trans ?_)
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (coneImageMap_f H'' w'' n).1).symm.trans
      (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((H'.map_comp _ _).symm.trans
      ((congrArg H'.map (coneImageMap_f H w n).1).trans (H'.map_comp _ _)))).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hp').trans ?_)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (h₁ _ _)).trans (Category.assoc _ _ _))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (coneImageMap_f H' w' n).2).trans ?_)
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (coneImageMap_f H'' w'' n).2).symm.trans
      (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((H'.map_comp _ _).symm.trans
      ((congrArg H'.map (coneImageMap_f H w n).2).trans (H'.map_comp _ _)))).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hq').trans ?_)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (h₁ _ _)).trans (Category.assoc _ _ _))

end Cone

section Restrict

variable {k : Type} [CommRing k] {P P' P'' U U' U'' : TopCat.{0}} {i : P ⟶ U} {G : U' ⟶ U}
  {j : P' ⟶ P} {i' : P' ⟶ U'} (h : j ≫ i = i' ≫ G) {G' : U'' ⟶ U'} {j' : P'' ⟶ P'}
  {i'' : P'' ⟶ U''} (h' : j' ≫ i' = i'' ≫ G') (h'' : (j' ≫ j) ≫ i = i'' ≫ G' ≫ G)

/-- The maps of cones of inverse images along two squares. -/
theorem map_restrictCone_comp {A B : SheafComplex k U} {a : A ⟶ B} {A' B' : SheafComplex k U'}
    {a' : A' ⟶ B'} {A'' B'' : SheafComplex k U''} {a'' : A'' ⟶ B''}
    {s : A ⟶ (directImageFunctor k G).obj A'} {t : B ⟶ (directImageFunctor k G).obj B'}
    (w : a ≫ t = s ≫ (directImageFunctor k G).map a')
    {s' : A' ⟶ (directImageFunctor k G').obj A''} {t' : B' ⟶ (directImageFunctor k G').obj B''}
    (w' : a' ≫ t' = s' ≫ (directImageFunctor k G').map a'')
    {t'' : B ⟶ (directImageFunctor k (G' ≫ G)).obj B''}
    (w'' : a ≫ t'' = (s ≫ (directImageFunctor k G).map s') ≫
      (directImageFunctor k (G' ≫ G)).map a'') (ht : t ≫ (directImageFunctor k G).map t' = t'') :
    (inverseImageFunctor k j').map (restrictCone h s t w) ≫ restrictCone h' s' t' w' =
      (inverseImageComp j' j).hom.app _ ≫
        restrictCone (G := G' ≫ G) h'' (s ≫ (directImageFunctor k G).map s') t'' w'' := by
  subst ht
  exact map_coneImageMap_comp (TopCat.Sheaf.pullback (ModuleCat.{0} k) j)
    (TopCat.Sheaf.pullback (ModuleCat.{0} k) j') (sheafPullbackComp k j' j).hom _ _ _
    (map_restrictHom_comp h h' h'' s s') (map_restrictHom_comp h h' h'' t t')

variable {f : U → ℂ} {f' : U' → ℂ} {f'' : U'' → ℂ} {l : C(expCover f', ℂ)}
  (hl : ∀ y, Complex.exp (l y) = f (G y.1.1)) {l' : C(expCover f'', ℂ)}
  (hl' : ∀ y, Complex.exp (l' y) = f' (G' y.1.1)) {l'' : C(expCover f'', ℂ)}
  (hl'' : ∀ y, Complex.exp (l'' y) = f (G (G' y.1.1))) (el : ∀ y, l'' y = l (expCoverMap hl' y))
  {C : SheafComplex k U} {C' : SheafComplex k U'} {C'' : SheafComplex k U''}

include el

/-- **Pull back of vanishing cycles along a composite.** -/
theorem Q_map_vanishingCyclesMap_comp (c : C ⟶ (directImageFunctor k G).obj C')
    (c' : C' ⟶ (directImageFunctor k G').obj C'') :
    DerivedCategory.Q.map ((inverseImageFunctor k j').map (vanishingCyclesMap k h hl c)) ≫
        DerivedCategory.Q.map (vanishingCyclesMap k h' hl' c') =
      DerivedCategory.Q.map ((inverseImageComp j' j).hom.app _) ≫
        DerivedCategory.Q.map (vanishingCyclesMap k (G := G' ≫ G) h'' hl''
          (c ≫ (directImageFunctor k G).map c')) := by
  obtain rfl : l'' = l.comp (expCoverMap hl').hom := ContinuousMap.ext el
  obtain ⟨-, -, _, -⟩ := resolution_spec k ((inverseImageFunctor k (expProjection f'')).obj C'')
  let e := (exists_resolution_map k hl c).choose
  have he : (toCoverDirectImage k f).app C ≫ coverHom hl e =
      c ≫ (directImageFunctor k G).map ((toCoverDirectImage k f').app C') :=
    (exists_resolution_map k hl c).choose_spec
  let e' := (exists_resolution_map k hl' c').choose
  have he' : (toCoverDirectImage k f').app C' ≫ coverHom hl' e' =
      c' ≫ (directImageFunctor k G').map ((toCoverDirectImage k f'').app C'') :=
    (exists_resolution_map k hl' c').choose_spec
  let e'' := e ≫ (directImageFunctor k (expCoverMap hl)).map e'
  have h₁ : coverHom hl e ≫ (directImageFunctor k G).map (coverHom hl' e') =
      coverHom (G := G' ≫ G) hl'' e'' :=
    ((directImageFunctor k (expProjection f)).map_comp e
      ((directImageFunctor k (expCoverMap hl)).map e')).symm
  have w : (toCoverDirectImage k f).app C ≫ coverHom (G := G' ≫ G) hl'' e'' =
      (c ≫ (directImageFunctor k G).map c') ≫
        (directImageFunctor k (G' ≫ G)).map ((toCoverDirectImage k f'').app C'') := by
    let L := directImageFunctor k G
    refine (congrArg (_ ≫ ·) h₁.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ L.map (coverHom hl' e')) he).trans ((Category.assoc _ _ _).trans ?_)))
    refine (congrArg (c ≫ ·) ((L.map_comp _ _).symm.trans ((congrArg L.map he').trans
      (L.map_comp _ _)))).trans (Category.assoc _ _ _).symm
  refine (DerivedCategory.Q.map_comp _ _).symm.trans ((congrArg DerivedCategory.Q.map
    (map_restrictCone_comp h h' h'' he he' w h₁)).trans ((DerivedCategory.Q.map_comp _ _).trans
      (congrArg (_ ≫ ·) ?_)))
  exact Q_map_restrictCone_eq_of_extension (G := G' ≫ G) h'' hl'' w
    (exists_resolution_map k (G := G' ≫ G) hl'' (c ≫ (directImageFunctor k G).map c')).choose_spec

end Restrict

section Manifold

open Set
open scoped Manifold ContDiff

variable {k : Type} [CommRing k] {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedAddCommGroup E''] [NormedSpace ℂ E'']
  {U U' U'' : Type} [TopologicalSpace U] [ChartedSpace E U] [IsManifold 𝓘(ℂ, E) ω U]
  [TopologicalSpace U'] [ChartedSpace E' U'] [IsManifold 𝓘(ℂ, E') ω U'] [TopologicalSpace U'']
  [ChartedSpace E'' U''] [IsManifold 𝓘(ℂ, E'') ω U''] {f : C^ω⟮𝓘(ℂ, E), U; 𝓘(ℂ), ℂ⟯}
  {f' : C^ω⟮𝓘(ℂ, E'), U'; 𝓘(ℂ), ℂ⟯} {f'' : C^ω⟮𝓘(ℂ, E''), U''; 𝓘(ℂ), ℂ⟯} {Q Q' Q'' : Type}
  [TopologicalSpace Q] [TopologicalSpace Q'] [TopologicalSpace Q''] {p : Q → U} {p' : Q' → U'}
  {p'' : Q'' → U''} {hp : IsDoubleCovering p} {hp' : IsDoubleCovering p'}
  {hp'' : IsDoubleCovering p''} {X : Set U} {X' : Set U'} {X'' : Set U''} {hX : ∀ x ∈ X, f x = 0}
  {hX' : ∀ x ∈ X', f' x = 0} {hX'' : ∀ x ∈ X'', f'' x = 0}

/-- **Pull back of vanishing cycles along a composite.** -/
theorem Q_map_vanishingCyclesPullback_comp {G : C(U', U)} {m : C(Q', Q)} {hf : ∀ u, f' u = f (G u)}
    {hG : MapsTo G X' X} {hm : ∀ y, p (m y) = G (p' y)}
    {hm' : ∀ y z, p' y = p' z → m y = m z → y = z} {G' : C(U'', U')} {m' : C(Q'', Q')}
    {hf' : ∀ u, f'' u = f' (G' u)} {hG' : MapsTo G' X'' X'} {hn : ∀ y, p' (m' y) = G' (p'' y)}
    {hn' : ∀ y z, p'' y = p'' z → m' y = m' z → y = z} (hf'' : ∀ u, f'' u = f (G (G' u)))
    (hG'' : MapsTo (G.comp G') X'' X) (hr : ∀ y, p (m (m' y)) = G (G' (p'' y)))
    (hr' : ∀ y z, p'' y = p'' z → m (m' y) = m (m' z) → y = z) :
    DerivedCategory.Q.map ((inverseImageFunctor k (restrictMap G' hG')).map
        (vanishingCyclesPullback k (hp := hp) (hp' := hp') (hX := hX) (hX' := hX') G m hf hG hm
          hm')) ≫
        DerivedCategory.Q.map
          (vanishingCyclesPullback k (hp' := hp'') (hX' := hX'') G' m' hf' hG' hn hn') =
      DerivedCategory.Q.map
          ((inverseImageComp (restrictMap G' hG') (restrictMap G hG)).hom.app _) ≫
        DerivedCategory.Q.map (vanishingCyclesPullback k (hp := hp) (hp' := hp'') (hX := hX)
          (hX' := hX'') (G.comp G') (m.comp m') hf'' hG'' hr hr') := by
  have h := Q_map_vanishingCyclesMap_comp (k := k) (G := TopCat.ofHom G) (G' := TopCat.ofHom G')
    (i := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    (i' := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    (i'' := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    (j := restrictMap G hG) (j' := restrictMap G' hG') rfl rfl rfl (exp_coverLog hf)
    (exp_coverLog hf') (exp_coverLog (G := TopCat.ofHom (G.comp G')) hf'') (fun _ => rfl)
    (localSystemMap k hp hp' G m hm hm') (localSystemMap k hp' hp'' G' m' hn hn')
  exact h.trans (congrArg (fun c => _ ≫ DerivedCategory.Q.map (vanishingCyclesMap k
    (G := TopCat.ofHom (G.comp G')) (j := restrictMap (G.comp G') hG'') rfl (exp_coverLog hf'') c))
      (localSystemMap_comp k hp hp' hp'' G m hm hm' G' m' hn hn' hr hr'))

end Manifold

end FurtherTheory.LagrangianFloer

end
