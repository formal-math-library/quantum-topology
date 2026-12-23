import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum.SpectrificationBelow
import Canon.Lemmas.FoundationalLemmas.SpectrificationBelow.ReflectiveOfBijective
import Canon.Lemmas.FoundationalLemmas.SpectrificationBelow.TerminalCommaVertex
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# The localization below a level is a reflection, in any quasi-category

Let `L` be a localization `L_n` on the prespectrum objects of a quasi-category `C`. Every value of
`L` is the right Kan extension of its own restriction to `Q_n`, so restriction to `Q_n` is
bijective on the morphisms into it in the homotopy category. Hence `L` is left adjoint to the
inclusion of its essential image, and this consists of the prespectrum objects with that Kan
property, up to isomorphism.

## Main results

* `bijective_restrict_of_isRightKanExtension`: homs into a Kan extension.
* `exists_reflection_of_isLocalizationBelow`: the unit, the adjunction and the essential image.
-/

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial Opposite

noncomputable section

namespace FoundationalLemmas.SpectrificationBelow

open SSet

/-- Restriction in the enriched sense is precomposition of functor complexes. -/
theorem eHomWhiskerRight_eq_pre {A A' Y : SSet.{u}} (f : A' ⟶ A) :
    eHomWhiskerRight SSet f Y = (pre f).app Y := by
  have h₁ := curry_comp_eHomWhiskerRight f ((ihom.ev A).app Y)
  have h₂ := curry_pre_app f ((ihom.ev A).app Y)
  rw [← uncurry_id_eq_ev, curry_uncurry] at h₁ h₂
  exact (Category.id_comp _).symm.trans (h₁.trans (h₂.symm.trans (Category.id_comp _)))

/-- Restriction along `F` is bijective on the morphisms of the homotopy category of
`Fun(K, E)` into a right Kan extension of its own restriction. -/
theorem bijective_restrict_of_isRightKanExtension {K D E : SSet.{u}} (F : D ⟶ K) (Ψ : K ⟶ E)
    (h : IsRightKanExtension F (F ≫ Ψ) Ψ (snd _ _ ≫ F ≫ Ψ)) (y : ((ihom K).obj E) _⦋0⦌) :
    Function.Bijective fun f : hoVertex y ⟶ hoVertex (diagramVertex Ψ) ↦
      (hoMap ((pre F).app E)).map f := by
  obtain ⟨-, -, hE, hu⟩ := h
  rw [IsUniversalCounit, eHomWhiskerRight_eq_pre] at hu
  obtain ⟨v, hA, hP, hv⟩ := hu
  have : Quasicategory ((ihom K).obj E) := inferInstance
  have : Quasicategory ((ihom D).obj E) := inferInstance
  have hq : curry (fst D Δ[0] ≫ F ≫ Ψ) =
      SSet.yonedaEquiv.symm (((pre F).app E).app _ (diagramVertex Ψ)) := by
    rw [pre_app_diagramVertex]
    exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
  have gen : ∀ (q : (Δ[0] : SSet.{u}) ⟶ (ihom D).obj E),
      q = SSet.yonedaEquiv.symm (((pre F).app E).app _ (diagramVertex Ψ)) →
      ∀ v : (comma ((pre F).app E) q) _⦋0⦌,
        uncurry (SSet.yonedaEquiv.symm v ≫ comma.toArrow _ _) = snd Δ[1] Δ[0] ≫ q →
        SSet.yonedaEquiv.symm v ≫ comma.toProd _ _ ≫ fst _ _ =
          SSet.yonedaEquiv.symm (diagramVertex Ψ) →
        (∀ w, trivialFibrations (toUnit (homSpace _ w v))) →
        Function.Bijective fun f : hoVertex y ⟶ hoVertex (diagramVertex Ψ) ↦
          (hoMap ((pre F).app E)).map f := by
    rintro q rfl v hA hP hv
    exact bijective_mapHomotopyCategory_of_terminal _ v hA hP hv y
  refine gen _ hq v ?_ ?_ hv
  · refine ((congrArg uncurry hA).trans (uncurry_curry _)).trans ?_
    rw [← curry_natural_left, whiskerLeft_fst_assoc]
    refine congrArg curry ?_
    rw [lift_snd_assoc]
  · exact hP.trans (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm

/-- The inclusion of a full simplicial subset of a quasi-category is bijective on the morphisms
of homotopy categories. -/
theorem bijective_hoMap_fullSubcomplex_ι {X : SSet.{u}} [Quasicategory X] (S : X _⦋0⦌ → Prop)
    [Quasicategory (fullSubcomplex X S : SSet.{u})]
    (a b : (fullSubcomplex X S : SSet.{u}) _⦋0⦌) :
    Function.Bijective fun f : hoVertex a ⟶ hoVertex b ↦
      (hoMap (fullSubcomplex X S).ι).map f := by
  refine ⟨fun m m' h ↦ ?_, fun m ↦ ?_⟩
  · obtain ⟨e, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq m
    obtain ⟨e', rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq m'
    have h' : hoEdge (e.map (fullSubcomplex X S).ι) ≫
        hoEdge ((Edge.id b).map (fullSubcomplex X S).ι) =
          hoEdge (e'.map (fullSubcomplex X S).ι) := by
      rw [Edge.map_id, hoEdge_id, Category.comp_id, ← hoMap_hoEdge, ← hoMap_hoEdge]
      exact h
    obtain ⟨s⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff _ _ _).2 h'
    have mem : s.simplex ∈ (fullSubcomplex X S).obj (op ⦋2⦌) := by
      intro f
      obtain ⟨i, rfl⟩ : ∃ i, SimplexCategory.const ⦋0⦌ ⦋2⦌ i = f :=
        ⟨f.toOrderHom 0, (SimplexCategory.eq_const_of_zero f).symm⟩
      have hb : ∀ g : ⦋0⦌ ⟶ ⦋1⦌, S (X.map g.op e.edge.1) ∧ S (X.map g.op e'.edge.1) :=
        fun g ↦ ⟨e.edge.2 g, e'.edge.2 g⟩
      have key : ∀ (k : Fin 3) (t : X _⦋1⦌) (g : ⦋0⦌ ⟶ ⦋1⦌),
          g ≫ SimplexCategory.δ k = SimplexCategory.const ⦋0⦌ ⦋2⦌ i → X.δ k s.simplex = t →
          X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op s.simplex = X.map g.op t := by
        intro k t g hg ht
        rw [← ht, ← hg, op_comp, Functor.map_comp_apply]
        rfl
      fin_cases i
      · rw [key 2 _ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
          (SimplexCategory.Hom.ext_zero_left _ _ rfl) s.d₂]
        exact (hb _).1
      · rw [key 2 _ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
          (SimplexCategory.Hom.ext_zero_left _ _ rfl) s.d₂]
        exact (hb _).1
      · rw [key 1 _ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
          (SimplexCategory.Hom.ext_zero_left _ _ rfl) s.d₁]
        exact (hb _).2
    have s' : Edge.CompStruct e (Edge.id b) e' :=
      Edge.CompStruct.mk ⟨s.simplex, mem⟩ (Subtype.ext s.d₂) (Subtype.ext s.d₀)
        (Subtype.ext s.d₁)
    have := Truncated.HomotopyCategory.homMk_comp_homMk s'.toTruncated
    change hoEdge e ≫ hoEdge (Edge.id b) = hoEdge e' at this
    rwa [hoEdge_id, Category.comp_id] at this
  · obtain ⟨e, he⟩ := InfinityCat.TwoCells.exists_homMk_eq (x := (fullSubcomplex X S).ι.app _ a)
      (y := (fullSubcomplex X S).ι.app _ b) m
    have mem : e.edge ∈ (fullSubcomplex X S).obj (op ⦋1⦌) := by
      intro f
      obtain ⟨i, rfl⟩ : ∃ i, SimplexCategory.const ⦋0⦌ ⦋1⦌ i = f :=
        ⟨f.toOrderHom 0, (SimplexCategory.eq_const_of_zero f).symm⟩
      have ha := (vertex_mem_fullSubcomplex_iff_pred S _).1 a.2
      have hb := (vertex_mem_fullSubcomplex_iff_pred S _).1 b.2
      have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 :=
        SimplexCategory.Hom.ext_zero_left _ _ rfl
      have e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 :=
        SimplexCategory.Hom.ext_zero_left _ _ rfl
      fin_cases i
      · change S (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e.edge)
        rw [e₁]
        exact e.src_eq.symm ▸ ha
      · change S (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e.edge)
        rw [e₀]
        exact e.tgt_eq.symm ▸ hb
    have h₀ : (fullSubcomplex X S : SSet.{u}).δ 1 ⟨e.edge, mem⟩ = a := Subtype.ext e.src_eq
    have h₁ : (fullSubcomplex X S : SSet.{u}).δ 0 ⟨e.edge, mem⟩ = b := Subtype.ext e.tgt_eq
    refine ⟨hoEdge (Edge.mk ⟨e.edge, mem⟩ h₀ h₁), (hoMap_hoEdge _ _).trans ?_⟩
    rw [← he]
    exact congrArg hoEdge (Edge.ext rfl)

/-- The functor of homotopy categories of a composite, on a morphism. -/
theorem hoMap_comp_map {X Y Z : SSet.{u}} [Quasicategory X] (f : X ⟶ Y) (g : Y ⟶ Z)
    {a b : X _⦋0⦌} (m : hoVertex a ⟶ hoVertex b) :
    (hoMap (f ≫ g)).map m = (hoMap g).map ((hoMap f).map m) := by
  obtain ⟨e, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq m
  exact (hoMap_hoEdge _ _).trans
    ((hoMap_hoEdge g (e.map f)).symm.trans (congrArg _ (hoMap_hoEdge f e).symm))

variable (C : SSet.{u}) (n : ℤ)

/-- The functor on homotopy categories that restricts a prespectrum object to `Q_n`. -/
abbrev restrictBelow :=
  hoMap ((prespectrumObjects C).ι ≫ (pre (belowInclusion n)).app C)

variable {C} {n}

/-- Restriction to `Q_n` is bijective on the morphisms of prespectrum objects into one that is
the right Kan extension of its own restriction. -/
theorem bijective_restrictBelow [Quasicategory C]
    [Quasicategory (prespectrumObjects C : SSet.{u})]
    (Z : (prespectrumObjects C : SSet.{u}) _⦋0⦌)
    (hZ : IsRightKanExtension (belowInclusion n) (belowInclusion n ≫ homOfVertex Z.1)
      (homOfVertex Z.1) (snd _ _ ≫ belowInclusion n ≫ homOfVertex Z.1))
    (Y : (prespectrumObjects C : SSet.{u}) _⦋0⦌) :
    Function.Bijective fun f : hoVertex Y ⟶ hoVertex Z ↦ (restrictBelow C n).map f := by
  have h := bijective_restrict_of_isRightKanExtension _ _ hZ Y.1
  rw [diagramVertex_homOfVertex_eq] at h
  have : Quasicategory ((ihom (nerve (ULift.{u} (ℤ × ℤ)))).obj C) := inferInstance
  have : Quasicategory (fullSubcomplex ((ihom (nerve (ULift.{u} (ℤ × ℤ)))).obj C)
      fun X ↦ ∀ i j : ℤ, i ≠ j → IsZeroVertex C (gridValue C X (i, j)) : SSet.{u}) := ‹_›
  have hc := h.comp (bijective_hoMap_fullSubcomplex_ι _ Y Z)
  exact (funext fun m ↦ hoMap_comp_map (prespectrumObjects C).ι _ m :
    (fun f : hoVertex Y ⟶ hoVertex Z ↦ (restrictBelow C n).map f) = _) ▸ hc

variable {L : (prespectrumObjects C : SSet.{u}) ⟶ (prespectrumObjects C : SSet.{u})}

/-- Every value of a localization is the right Kan extension of its own restriction. -/
theorem isRightKanExtension_value (h : IsLocalizationBelow C n L)
    (X : (prespectrumObjects C : SSet.{u}) _⦋0⦌) :
    IsRightKanExtension (belowInclusion n) (belowInclusion n ≫ homOfVertex (L.app _ X).1)
      (homOfVertex (L.app _ X).1) (snd _ _ ≫ belowInclusion n ≫ homOfVertex (L.app _ X).1) := by
  have e : belowInclusion n ≫ homOfVertex (L.app _ X).1 =
      belowInclusion n ≫ homOfVertex X.1 := by
    rw [← homOfVertex_pre_app_vertex, ← homOfVertex_pre_app_vertex]
    exact congrArg homOfVertex
      (congrArg (fun f : (prespectrumObjects C : SSet.{u}) ⟶ _ ↦ f.app _ X) h.2.1)
  rw [e]
  exact h.2.2 X

/-- **`L_n` is a reflection.**  In the homotopy category of the prespectrum objects of any
quasi-category, a localization `L` has a unit `η : 1 ⟶ L` over the identity on `Q_n`; composition
with `η X` is bijective onto the morphisms from `X` to each prespectrum object that is the right
Kan extension of its own restriction; these objects, up to isomorphism, are the essential image
of `L`, where `η` is invertible; and `L` is left adjoint to the inclusion of this image. -/
theorem exists_reflection_of_isLocalizationBelow (h : IsLocalizationBelow C n L) :
    ∃ η : 𝟭 _ ⟶ hoMap L,
      (∀ X, ∃ e, (restrictBelow C n).map (η.app X) = eqToHom e) ∧
      (∀ X Z : (prespectrumObjects C : SSet.{u}) _⦋0⦌,
        IsRightKanExtension (belowInclusion n) (belowInclusion n ≫ homOfVertex Z.1)
            (homOfVertex Z.1) (snd _ _ ≫ belowInclusion n ≫ homOfVertex Z.1) →
          Function.Bijective fun f : (hoMap L).obj (hoVertex X) ⟶ hoVertex Z ↦
            η.app (hoVertex X) ≫ f) ∧
      (∀ Z : (prespectrumObjects C : SSet.{u}) _⦋0⦌, (hoMap L).essImage (hoVertex Z) ↔
        ∃ Z' : (prespectrumObjects C : SSet.{u}) _⦋0⦌,
          IsRightKanExtension (belowInclusion n) (belowInclusion n ≫ homOfVertex Z'.1)
              (homOfVertex Z'.1) (snd _ _ ≫ belowInclusion n ≫ homOfVertex Z'.1) ∧
            Nonempty (hoVertex Z' ≅ hoVertex Z)) ∧
      (∀ Z, (hoMap L).essImage Z ↔ IsIso (η.app Z)) ∧
      ∃ adj : (hoMap L).essImage.lift (hoMap L) (hoMap L).obj_mem_essImage ⊣
          (hoMap L).essImage.ι, ∀ X, adj.unit.app X = η.app X := by
  have := h.1
  have : Quasicategory (prespectrumObjects C : SSet.{u}) :=
    InfinityCat.quasicategory_fullSubcomplex (X := (ihom (nerve (ULift.{u} (ℤ × ℤ)))).obj C)
      {X | ∀ i j : ℤ, i ≠ j → IsZeroVertex C (gridValue C X (i, j))}
  have e : hoMap L ⋙ restrictBelow C n = restrictBelow C n := by
    refine Truncated.HomotopyCategory.functor_ext (fun x ↦ ?_) (fun x y f ↦ ?_)
    · exact congrArg (fun g : (prespectrumObjects C : SSet.{u}) ⟶ _ ↦ hoVertex (g.app (op ⦋0⦌) x))
        h.2.1
    · refine ((InfinityCat.TwoCells.eqToHom_homMk_eqToHom _ _ ?_ _ _).symm)
      exact (congrArg (fun g : (prespectrumObjects C : SSet.{u}) ⟶ _ ↦ g.app (op ⦋1⦌) f.edge)
        h.2.1).symm
  have hb : ∀ Z Y, IsRightKanExtension (belowInclusion n) (belowInclusion n ≫ homOfVertex Z.1)
      (homOfVertex Z.1) (snd _ _ ≫ belowInclusion n ≫ homOfVertex Z.1) →
      Function.Bijective fun f : Y ⟶ hoVertex Z ↦ (restrictBelow C n).map f := by
    intro Z Y hZ
    obtain ⟨Y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
    exact bijective_restrictBelow Z hZ Y
  obtain ⟨η, h₁, h₂, h₃, h₄, adj, hadj⟩ := exists_reflection_of_bijective (restrictBelow C n)
    (hoMap L) e fun X Y ↦ by
      obtain ⟨X, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
      exact hb _ Y (isRightKanExtension_value h X)
  refine ⟨η, fun X ↦ ⟨_, h₁ X⟩, fun X Z hZ ↦ h₂ _ _ fun Y ↦ hb Z Y hZ, fun Z ↦ ⟨?_, ?_⟩, h₄,
    adj, hadj⟩
  · rintro ⟨X, ⟨i⟩⟩
    obtain ⟨X, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    exact ⟨L.app _ X, isRightKanExtension_value h X, ⟨i⟩⟩
  · rintro ⟨Z', hZ', ⟨i⟩⟩
    obtain ⟨X, ⟨j⟩⟩ := (h₃ (hoVertex Z')).2 fun Y ↦ hb Z' Y hZ'
    exact ⟨X, ⟨j ≪≫ i⟩⟩

end FoundationalLemmas.SpectrificationBelow

end
