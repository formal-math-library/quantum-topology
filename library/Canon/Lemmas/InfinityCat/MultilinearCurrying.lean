import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.FunctorSmallColimits
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Currying maps that preserve small colimits in each variable

A map `C ⊗ D ⟶ E` into a cocomplete quasicategory preserves small colimits in each variable
exactly when its curried form lands in the maps `D ⟶ E` preserving small colimits and preserves
small colimits as a map to them.  So the quasicategory of such maps of two variables is
isomorphic to that of colimit preserving maps from `C` to colimit preserving maps from `D` to `E`
(Lurie, *Higher algebra*, Remark 4.8.1.6).

## Main results

* `InfinityCat.preservesSmallColimits_fullSubcomplex_lift_iff`: preservation into a full part
  closed under small colimits.
* `InfinityCat.preservesSeparately_iff_curry`: the criterion for maps of two variables.
* `InfinityCat.nonempty_curryIso`: currying between classes of maps that correspond on vertices.
* `InfinityCat.nonempty_separatelyCocontinuousIso`: the isomorphism of the two quasicategories.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {A C D E X : SSet.{u}}

/-- The two full simplicial subsets on a property are the same. -/
theorem sset_fullSubcomplex_eq (X : SSet.{u}) (P : X _⦋0⦌ → Prop) :
    SSet.fullSubcomplex X P = InfinityCat.fullSubcomplex X {v | P v} :=
  rfl

/-- The image of a colimit cocone under a map followed by an inclusion of a full part closed
under the colimits of its shape. -/
theorem preservesSmallColimits_fullSubcomplex_lift_iff [Quasicategory A] [Quasicategory X]
    (hX : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K X)
    (P : Set (X _⦋0⦌))
    (hP : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (h : K ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌),
      IsColimitCocone h x → (∀ k : K _⦋0⦌, (ι₀ ≫ h).app _ k ∈ P) → x ∈ P)
    (f : A ⟶ (fullSubcomplex X P : SSet.{u})) :
    PreservesSmallColimits.{w} f ↔ PreservesSmallColimits.{w} (f ≫ (fullSubcomplex X P).ι) := by
  rw [preservesSmallColimits_iff, preservesSmallColimits_iff]
  constructor
  · intro hf K hK h a ha
    have hfa := hf K hK h a ha
    obtain ⟨c, y, hc₀, hc⟩ := hX K hK (ι₀ ≫ h ≫ f ≫ (fullSubcomplex X P).ι)
    have hyP : y ∈ P := hP K hK c y hc fun k => by
      rw [hc₀]
      exact (vertex_mem_fullSubcomplex_iff _).1 ((ι₀ ≫ h ≫ f).app _ k).2
    have hcP : ∀ q : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌, c.app _ q ∈ P := by
      rintro ⟨k, t⟩
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      fin_cases i
      · exact (congrArg (fun φ : K ⟶ X => φ.app (op ⦋0⦌) k) hc₀).symm ▸
          (vertex_mem_fullSubcomplex_iff _).1 ((ι₀ ≫ h ≫ f).app _ k).2
      · have e : c.app _ ((k, stdSimplex.obj₀Equiv.symm 1) : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌) = y :=
          (congrArg (fun φ : K ⟶ X => φ.app (op ⦋0⦌) k) hc.1).trans (SSet.const_app_vertex _ _)
        exact e.symm ▸ hyP
    let c' := Subcomplex.lift c (range_le_fullSubcomplex c hcP)
    let y' : (fullSubcomplex X P : SSet.{u}) _⦋0⦌ := ⟨y, (vertex_mem_fullSubcomplex_iff _).2 hyP⟩
    have hc' : IsColimitCocone c' y' := isColimitCocone_of_comp_fullSubcomplex_ι c' y' hc
    have hd₀ : ι₀ ≫ h ≫ f = ι₀ ≫ c' := by
      rw [← cancel_mono (fullSubcomplex X P).ι, Category.assoc, Category.assoc, Category.assoc,
        Subcomplex.lift_ι, hc₀]
    obtain ⟨hb', -⟩ := id hfa
    obtain ⟨hc₁', ⟨e⟩⟩ := hc'.exists_edge_coconeVertexOf hd₀ hb'
    have hi := (hc'.iff_isInvertibleEdge hc₁' hd₀ hb' e).1 hfa
    let ι := (fullSubcomplex X P).ι
    have hq : (ι₀ ≫ c') ≫ ι = ι₀ ≫ c := by rw [Category.assoc, Subcomplex.lift_ι]
    have hsq : altSlice.postcomp ι hq ≫ altSlice.forget _ = altSlice.forget (ι₀ ≫ c') ≫ ι := by
      ext d s
      exact SSet.yonedaEquiv_comp _ _
    let e' := e.map (altSlice.postcomp ι hq)
    have hi' : IsInvertibleEdge (e'.map (altSlice.forget (ι₀ ≫ c))) := by
      refine isInvertibleEdge_of_edge_eq ?_ (hi.map ι)
      exact congrArg (fun φ : altSlice (ι₀ ≫ c') ⟶ X => φ.app _ e.edge) hsq.symm
    have hs₁ : (altSlice.postcomp ι hq).app _ (altSlice.coconeVertex c' y' hc₁') =
        altSlice.coconeVertex c y hc.1 := by
      refine Subtype.ext (Prod.ext ?_ ?_)
      · change ((fst K Δ[0] ▷ Δ[1]) ≫ c') ≫ ι = (fst K Δ[0] ▷ Δ[1]) ≫ c
        rw [Category.assoc, Subcomplex.lift_ι]
      · exact const_comp y' _
    have hs₂ := altSlice.postcomp_app_coconeVertexOf_of_eq ι hq (h ≫ f) (f.app _ a) hd₀ hb'
    rw [← Category.assoc]
    revert hi'
    generalize e' = g
    revert g
    rw [hs₁, hs₂]
    exact fun g hi' => (hc.iff_isInvertibleEdge _ _ _ g).2 hi'
  · intro hf K hK h a ha
    exact isColimitCocone_of_comp_fullSubcomplex_ι _ _
      (by rw [Category.assoc]; exact hf K hK h a ha)

/-- The maps preserving small colimits, as a set of vertices. -/
def cocontinuousMaps (D E : SSet.{u}) : Set (((ihom D).obj E) _⦋0⦌) :=
  {v | PreservesSmallColimits.{w} (homOfVertex v)}

/-- The maps preserving small colimits are closed under small colimits of functors. -/
theorem cocontinuousMaps_closed [Quasicategory D] [Quasicategory E]
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E)
    (K : SSet.{u}) (hK : ∀ n, Small.{w} (K.obj n)) (h : K ⊗ Δ[1] ⟶ (ihom D).obj E)
    (x : ((ihom D).obj E) _⦋0⦌) (hh : IsColimitCocone h x)
    (hk : ∀ k : K _⦋0⦌, (ι₀ ≫ h).app _ k ∈ cocontinuousMaps.{w} D E) :
    x ∈ cocontinuousMaps.{w} D E :=
  preservesSmallColimits_of_isColimitCocone hE hK hh hk

/-- Quasicategories of functors into a cocomplete quasicategory are cocomplete. -/
theorem hasColimitsOfShape_functors [Quasicategory E] {K : SSet.{u}}
    (hE : HasColimitsOfShape K E) : HasColimitsOfShape K ((ihom D).obj E) := fun q => by
  obtain ⟨h, x, h₀, hh, -⟩ := exists_isColimitCocone_evalAt q fun k => hE (q ≫ SSet.evalAt E k)
  exact ⟨h, x, h₀, hh⟩

/-- The currying isomorphism, as a map from maps of two variables. -/
noncomputable def curryFunctors (C D E : SSet.{u}) :
    (ihom (C ⊗ D)).obj E ⟶ (ihom C).obj ((ihom D).obj E) :=
  MonoidalClosed.curry (MonoidalClosed.curry
    (lift (lift (snd _ _ ≫ fst _ _) (fst D (C ⊗ (ihom (C ⊗ D)).obj E))) (snd _ _ ≫ snd _ _) ≫
      (ihom.ev (C ⊗ D)).app E))

/-- The uncurrying isomorphism, as a map to maps of two variables. -/
noncomputable def uncurryFunctors (C D E : SSet.{u}) :
    (ihom C).obj ((ihom D).obj E) ⟶ (ihom (C ⊗ D)).obj E :=
  MonoidalClosed.curry (lift (fst (C ⊗ D) _ ≫ snd C D) (lift (fst _ _ ≫ fst C D) (snd _ _)) ≫
    MonoidalClosed.uncurry ((ihom.ev C).app ((ihom D).obj E)))

/-- The two variables of a family of maps after currying. -/
theorem uncurry_uncurry_comp_curryFunctors {T : SSet.{u}} (g : T ⟶ (ihom (C ⊗ D)).obj E) :
    MonoidalClosed.uncurry (MonoidalClosed.uncurry (g ≫ curryFunctors C D E)) =
      lift (lift (snd _ _ ≫ fst _ _) (fst D (C ⊗ T))) (snd _ _ ≫ snd _ _) ≫
        MonoidalClosed.uncurry g := by
  rw [MonoidalClosed.uncurry_natural_left, curryFunctors, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq g]
  ext m ⟨y, ⟨c, t⟩⟩
  rfl

/-- The two variables of a family of maps after uncurrying. -/
theorem uncurry_comp_uncurryFunctors {T : SSet.{u}} (g : T ⟶ (ihom C).obj ((ihom D).obj E)) :
    MonoidalClosed.uncurry (g ≫ uncurryFunctors C D E) =
      lift (fst (C ⊗ D) T ≫ snd C D) (lift (fst _ _ ≫ fst C D) (snd _ _)) ≫
        MonoidalClosed.uncurry (MonoidalClosed.uncurry g) := by
  rw [MonoidalClosed.uncurry_natural_left, uncurryFunctors, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_eq g, MonoidalClosed.uncurry_natural_left]
  ext m ⟨⟨c, y⟩, t⟩
  rfl

/-- Currying and uncurrying are inverse to each other. -/
noncomputable def curryFunctorsIso (C D E : SSet.{u}) :
    (ihom (C ⊗ D)).obj E ≅ (ihom C).obj ((ihom D).obj E) where
  hom := curryFunctors C D E
  inv := uncurryFunctors C D E
  hom_inv_id := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [uncurry_comp_uncurryFunctors, ← Category.id_comp (curryFunctors C D E),
      uncurry_uncurry_comp_curryFunctors]
    ext m ⟨⟨c, y⟩, t⟩
    rfl
  inv_hom_id := by
    refine MonoidalClosed.uncurry_injective (MonoidalClosed.uncurry_injective ?_)
    rw [uncurry_uncurry_comp_curryFunctors, ← Category.id_comp (uncurryFunctors C D E),
      uncurry_comp_uncurryFunctors]
    ext m ⟨y, ⟨c, t⟩⟩
    rfl

/-- A curried map at a vertex of the first variable. -/
theorem evalAt_curry_eq (G : ((ihom (C ⊗ D)).obj E) _⦋0⦌) (c : C _⦋0⦌) :
    homOfVertex ((homOfVertex ((curryFunctors C D E).app _ G)).app _ c) =
      lift (SSet.const c) (𝟙 D) ≫ homOfVertex G := by
  have e : ∀ {Z : SSet.{u}} (v : Z _⦋0⦌), (𝟙 Z : Z ⟶ Z).app _ v = v := fun v => rfl
  rw [← e G, ← NatTrans.comp_app_apply, Category.id_comp,
    ← Category.id_comp (curryFunctors C D E), homOfVertex_app_eq, homOfVertex_app_eq,
    MonoidalClosed.uncurry_natural_left, uncurry_uncurry_comp_curryFunctors]
  rw [e, ← e G, homOfVertex_app_eq]
  ext m y
  rfl

/-- A curried map followed by evaluation at a vertex of the second variable. -/
theorem curry_comp_evalAt_eq (G : ((ihom (C ⊗ D)).obj E) _⦋0⦌) (d : D _⦋0⦌) :
    homOfVertex ((curryFunctors C D E).app _ G) ≫ SSet.evalAt E d =
      lift (𝟙 C) (SSet.const d) ≫ homOfVertex G := by
  have e : ∀ {Z : SSet.{u}} (v : Z _⦋0⦌), (𝟙 Z : Z ⟶ Z).app _ v = v := fun v => rfl
  rw [← e G, ← NatTrans.comp_app_apply, Category.id_comp,
    ← Category.id_comp (curryFunctors C D E), homOfVertex_app_eq, comp_evalAt,
    MonoidalClosed.uncurry_natural_left, uncurry_uncurry_comp_curryFunctors]
  rw [e, ← e G, homOfVertex_app_eq]
  ext m y
  rfl

variable [Quasicategory C] [Quasicategory D] [Quasicategory E]

/-- **A map of two variables preserves small colimits in each of them exactly when its curried
form takes values in colimit preserving maps and preserves small colimits into them.** -/
theorem preservesSeparately_iff_curry
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E)
    (G : ((ihom (C ⊗ D)).obj E) _⦋0⦌) :
    ((∀ d : D _⦋0⦌, PreservesSmallColimits.{w} (lift (𝟙 C) (SSet.const d) ≫ homOfVertex G)) ∧
        ∀ c : C _⦋0⦌, PreservesSmallColimits.{w} (lift (SSet.const c) (𝟙 D) ≫ homOfVertex G)) ↔
      ∃ g : C ⟶ (fullSubcomplex ((ihom D).obj E) (cocontinuousMaps.{w} D E) : SSet.{u}),
        g ≫ (fullSubcomplex _ _).ι = homOfVertex ((curryFunctors C D E).app _ G) ∧
          PreservesSmallColimits.{w} g := by
  have hF : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)),
      HasColimitsOfShape K ((ihom D).obj E) := fun K hK => hasColimitsOfShape_functors (hE K hK)
  simp only [← curry_comp_evalAt_eq, ← evalAt_curry_eq]
  rw [← preservesSmallColimits_into_functors_iff hE]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨Subcomplex.lift _ (range_le_fullSubcomplex _ h₂), Subcomplex.lift_ι _ _, ?_⟩
    rw [preservesSmallColimits_fullSubcomplex_lift_iff hF _ (cocontinuousMaps_closed hE),
      Subcomplex.lift_ι]
    exact h₁
  · rintro ⟨g, hg, hg'⟩
    rw [preservesSmallColimits_fullSubcomplex_lift_iff hF _ (cocontinuousMaps_closed hE), hg]
      at hg'
    refine ⟨hg', fun c => ?_⟩
    rw [← hg]
    exact (vertex_mem_fullSubcomplex_iff _).1 (g.app _ c).2


variable (C D E) in
/-- The maps of two variables preserving small colimits in each of them, as a set of vertices. -/
def separatelyCocontinuousMaps : Set (((ihom (C ⊗ D)).obj E) _⦋0⦌) :=
  {G | (∀ d : D _⦋0⦌, PreservesSmallColimits.{w} (lift (𝟙 C) (SSet.const d) ≫ homOfVertex G)) ∧
    ∀ c : C _⦋0⦌, PreservesSmallColimits.{w} (lift (SSet.const c) (𝟙 D) ≫ homOfVertex G)}

omit [Quasicategory C] [Quasicategory D] [Quasicategory E] in
/-- A vertex of maps followed by a map is the vertex of the composite. -/
theorem homOfVertex_map {Y Z : SSet.{u}} (φ : Y ⟶ Z) (v : ((ihom C).obj Y) _⦋0⦌) :
    homOfVertex (((ihom C).map φ).app _ v) = homOfVertex v ≫ φ := by
  have e : ∀ {W : SSet.{u}} (x : W _⦋0⦌), (𝟙 W : W ⟶ W).app _ x = x := fun x => rfl
  rw [← e v, ← NatTrans.comp_app_apply, Category.id_comp, ← Category.id_comp ((ihom C).map φ),
    homOfVertex_app_eq, MonoidalClosed.uncurry_natural_right, e, ← e v, homOfVertex_app_eq,
    Category.assoc]
  rfl

omit [Quasicategory C] [Quasicategory D] [Quasicategory E] in
/-- A map of two variables at a pair of vertices. -/
theorem uncurry_app_vertex {Y T : SSet.{u}} (g : T ⟶ (ihom C).obj Y) (c : C _⦋0⦌)
    (t : T _⦋0⦌) :
    (MonoidalClosed.uncurry g).app _ ((c, t) : (C ⊗ T : SSet.{u}) _⦋0⦌) =
      (homOfVertex (g.app _ t)).app _ c := by
  rw [homOfVertex_app_eq]
  exact congrArg ((MonoidalClosed.uncurry g).app _)
    (Prod.ext rfl (SSet.const_app_vertex _ _).symm)

omit [Quasicategory C] [Quasicategory D] [Quasicategory E] in
/-- Currying identifies a class of maps of two variables with a class of maps to a class of maps
as soon as their vertices correspond. -/
theorem nonempty_curryIso {P : Set (((ihom (C ⊗ D)).obj E) _⦋0⦌)}
    {Q : Set (((ihom D).obj E) _⦋0⦌)}
    {R : Set (((ihom C).obj (fullSubcomplex _ Q : SSet.{u})) _⦋0⦌)}
    (h : ∀ G, G ∈ P ↔ ∃ g : C ⟶ (fullSubcomplex _ Q : SSet.{u}),
      g ≫ (fullSubcomplex _ _).ι = homOfVertex ((curryFunctors C D E).app _ G) ∧
        SSet.diagramVertex g ∈ R) :
    Nonempty {e : (fullSubcomplex _ P : SSet.{u}) ≅ (fullSubcomplex _ R : SSet.{u}) //
      e.hom ≫ (fullSubcomplex _ _).ι ≫ (ihom C).map (fullSubcomplex _ _).ι =
        (fullSubcomplex _ _).ι ≫ curryFunctors C D E} := by
  let F : C ⊗ (fullSubcomplex _ P : SSet.{u}) ⟶ (ihom D).obj E :=
    MonoidalClosed.uncurry ((fullSubcomplex _ P).ι ≫ curryFunctors C D E)
  have hF : ∀ v, F.app _ v ∈ Q := by
    rintro ⟨c, G⟩
    obtain ⟨g, hg, -⟩ := (h G.1).1
      ((vertex_mem_fullSubcomplex_iff _).1 G.2)
    refine (uncurry_app_vertex _ c G).symm ▸ ?_
    rw [NatTrans.comp_app_apply]
    change (homOfVertex ((curryFunctors C D E).app _ G.1)).app _ c ∈ Q
    rw [← hg]
    exact (vertex_mem_fullSubcomplex_iff _).1 (g.app _ c).2
  let φ : (fullSubcomplex _ P : SSet.{u}) ⟶ (ihom C).obj (fullSubcomplex _ Q : SSet.{u}) :=
    MonoidalClosed.curry (Subcomplex.lift F (range_le_fullSubcomplex F hF))
  have hφ : φ ≫ (ihom C).map (fullSubcomplex _ Q).ι =
      (fullSubcomplex _ P).ι ≫ curryFunctors C D E := by
    rw [← MonoidalClosed.curry_natural_right, Subcomplex.lift_ι, MonoidalClosed.curry_uncurry]
  have hφR : ∀ G, φ.app _ G ∈ R := fun G => by
    obtain ⟨g, hg, hg'⟩ := (h G.1).1
      ((vertex_mem_fullSubcomplex_iff _).1 G.2)
    have e : homOfVertex (φ.app _ G) = g := by
      rw [← cancel_mono (fullSubcomplex _ Q).ι, hg, ← homOfVertex_map, ← NatTrans.comp_app_apply, hφ]
      rfl
    rwa [← SSet.diagramVertex_homOfVertex_eq (φ.app _ G), e]
  let ψ : (fullSubcomplex _ R : SSet.{u}) ⟶ (ihom (C ⊗ D)).obj E :=
    (fullSubcomplex _ R).ι ≫ (ihom C).map (fullSubcomplex _ Q).ι ≫ uncurryFunctors C D E
  have hψc : ψ ≫ curryFunctors C D E =
      (fullSubcomplex _ R).ι ≫ (ihom C).map (fullSubcomplex _ Q).ι := by
    simp only [ψ, Category.assoc]
    exact congrArg ((fullSubcomplex _ R).ι ≫ ·)
      ((congrArg ((ihom C).map (fullSubcomplex _ Q).ι ≫ ·) (curryFunctorsIso C D E).inv_hom_id).trans
        (Category.comp_id _))
  have hψ : ∀ v, ψ.app _ v ∈ P := fun v => by
    refine (h _).2 ⟨homOfVertex v.1, ?_,
      (SSet.diagramVertex_homOfVertex_eq v.1).symm ▸ (vertex_mem_fullSubcomplex_iff _).1 v.2⟩
    rw [← homOfVertex_map, ← NatTrans.comp_app_apply, hψc]
    rfl
  let fwd := Subcomplex.lift φ (range_le_fullSubcomplex φ hφR)
  let bwd := Subcomplex.lift ψ (range_le_fullSubcomplex ψ hψ)
  have hmono : ∀ {Y : SSet.{u}} (a b : Y ⟶ (ihom C).obj (fullSubcomplex _ Q : SSet.{u})),
      a ≫ (ihom C).map (fullSubcomplex _ Q).ι = b ≫ (ihom C).map (fullSubcomplex _ Q).ι →
        a = b := fun a b hab => by
    refine MonoidalClosed.uncurry_injective ((cancel_mono (fullSubcomplex _ Q).ι).1 ?_)
    rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_right, hab]
  refine ⟨⟨⟨fwd, bwd, ?_, ?_⟩, ?_⟩⟩
  · rw [← cancel_mono (fullSubcomplex _ P).ι, Category.assoc, Subcomplex.lift_ι,
      Category.id_comp]
    simp only [ψ, fwd, ← Category.assoc, Subcomplex.lift_ι]
    rw [hφ, Category.assoc]
    exact (congrArg ((fullSubcomplex _ P).ι ≫ ·) (curryFunctorsIso C D E).hom_inv_id).trans
      (Category.comp_id _)
  · rw [← cancel_mono (fullSubcomplex _ R).ι, Category.assoc, Subcomplex.lift_ι,
      Category.id_comp]
    refine hmono _ _ ?_
    rw [Category.assoc, hφ, ← Category.assoc, Subcomplex.lift_ι, hψc]
  · rw [← Category.assoc, Subcomplex.lift_ι, hφ]

variable (C D E) in
/-- **Currying identifies the maps preserving small colimits in each variable with the colimit
preserving maps to colimit preserving maps.** -/
theorem nonempty_separatelyCocontinuousIso
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) :
    Nonempty {e : (fullSubcomplex _ (separatelyCocontinuousMaps.{w} C D E) : SSet.{u}) ≅
        (fullSubcomplex _ (cocontinuousMaps.{w} C
          (fullSubcomplex _ (cocontinuousMaps.{w} D E) : SSet.{u})) : SSet.{u}) //
      e.hom ≫ (fullSubcomplex _ _).ι ≫ (ihom C).map (fullSubcomplex _ _).ι =
        (fullSubcomplex _ _).ι ≫ curryFunctors C D E} :=
  nonempty_curryIso fun G => (preservesSeparately_iff_curry hE G).trans
    (exists_congr fun g => and_congr_right fun _ => by
      change _ ↔ PreservesSmallColimits.{w} (homOfVertex (SSet.diagramVertex g))
      rw [SSet.homOfVertex_diagramVertex_eq])

end InfinityCat
