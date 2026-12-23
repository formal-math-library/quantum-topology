import Canon.Lemmas.FusionFieldTheory.LaxCoslice.GammaDiagramMap
import Canon.Lemmas.HigherCat.GammaCompleteSegal
import Canon.Lemmas.HigherCat.HoMonoidalBraided
import Canon.Lemmas.HigherCat.HoMonoidalSegal

/-!
# The symmetric monoidal homotopy category when the Segal maps are Dwyer–Kan equivalences

The comparisons `HigherCat.InducedComparisons A`, which exhibit a symmetric monoidal structure on
the homotopy category of `A⟨1⟩` as the one that the `Γ`-object `A` induces, ask the Segal maps of
`A` to be levelwise weak equivalences. If the values of `A` are not complete, the Segal maps of a
symmetric monoidal Segal space may be Dwyer–Kan equivalences only. The homotopy category does not
see the difference: it has a symmetric monoidal structure with the same comparisons, and every map
from `A` to a `Γ`-object with an induced structure, such as the completion of `A`, gives a braided
monoidal functor.

## Main results

* `HigherCat.IsSymmetricMonoidalSegal.exists_comparisons`
* `HigherCat.IsSymmetricMonoidalSegal.nonempty_braided_map`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace HigherCat

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}

/-- If the Segal maps of a `Γ`-object are Dwyer–Kan equivalences, then the homotopy categories of
its values form a diagram over `Γ` whose Segal functors are equivalences. -/
theorem IsSymmetricMonoidalSegal.segalDiagram_hoDiagram (hA : IsSymmetricMonoidalSegal A) :
    SegalDiagram (hoDiagram A) :=
  fun m => hA.isEquivalence_pi'_hoCat_map m

/-- **The symmetric monoidal structure of Example 3.8 for every symmetric monoidal Segal space.**
Let the Segal maps of `A` be Dwyer–Kan equivalences. Then the homotopy category of `A⟨1⟩` has a
symmetric monoidal structure with all the comparisons of `InducedComparisons A`: a natural
isomorphism `τ` from the tensor product of the images under the two Segal morphisms of `⟨2⟩` to the
image under the fold, and an isomorphism `ε` from the unit to the image of `A⟨0⟩`, such that the
associator, the braiding and the left unitor are the composites of these along the maps of `Γ`. -/
theorem IsSymmetricMonoidalSegal.exists_comparisons (hA : IsSymmetricMonoidalSegal A) :
    letI : MonoidalCategory (hoCat (A.obj (1 : ℕ))) := hA.segalDiagram_hoDiagram.monoidalCategory
    letI : SymmetricCategory (hoCat (A.obj (1 : ℕ))) := hA.segalDiagram_hoDiagram.symmetricCategory
    ∃ (τ : (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
            (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))) ⋙ tensor (hoCat (A.obj (1 : ℕ))) ≅
          hoCat.map (A.map (SegalGamma.ofFun ![1, 1])))
      (ε : (Functor.const (hoCat (A.obj (0 : ℕ)))).obj (𝟙_ (hoCat (A.obj (1 : ℕ)))) ≅
          hoCat.map (A.map (SegalGamma.unitHom (1 : ℕ)))),
      (∀ T : hoCat (A.obj (3 : ℕ)),
        (α_ ((hoCat.map (A.map (SegalGamma.segalMorphism 3 0))).obj T)
              ((hoCat.map (A.map (SegalGamma.segalMorphism 3 1))).obj T)
              ((hoCat.map (A.map (SegalGamma.segalMorphism 3 2))).obj T)).hom ≫
            ((hoCat.map (A.map (SegalGamma.segalMorphism 3 0))).obj T ◁
              (tensorIsoAt A τ (SegalGamma.ofFun ![0, 1, 2])
                (a := SegalGamma.segalMorphism 3 1) (b := SegalGamma.segalMorphism 3 2)
                (c := SegalGamma.ofFun ![0, 1, 1]) (SegalGamma.hom_ext (by decide))
                (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) T).hom) ≫
            (tensorIsoAt A τ (SegalGamma.ofFun ![1, 2, 2])
              (a := SegalGamma.segalMorphism 3 0) (b := SegalGamma.ofFun ![0, 1, 1])
              (c := SegalGamma.ofFun ![1, 1, 1]) (SegalGamma.hom_ext (by decide))
              (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) T).hom =
          ((tensorIsoAt A τ (SegalGamma.ofFun ![1, 2, 0])
              (a := SegalGamma.segalMorphism 3 0) (b := SegalGamma.segalMorphism 3 1)
              (c := SegalGamma.ofFun ![1, 1, 0]) (SegalGamma.hom_ext (by decide))
              (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) T).hom ▷
              (hoCat.map (A.map (SegalGamma.segalMorphism 3 2))).obj T) ≫
            (tensorIsoAt A τ (SegalGamma.ofFun ![1, 1, 2])
              (a := SegalGamma.ofFun ![1, 1, 0]) (b := SegalGamma.segalMorphism 3 2)
              (c := SegalGamma.ofFun ![1, 1, 1]) (SegalGamma.hom_ext (by decide))
              (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) T).hom) ∧
      (∀ T : hoCat (A.obj (2 : ℕ)),
        (β_ ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj T)
              ((hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj T)).hom ≫
            (tensorIsoAt A τ (SegalGamma.ofFun ![2, 1])
              (a := SegalGamma.segalMorphism 2 1) (b := SegalGamma.segalMorphism 2 0)
              (c := SegalGamma.ofFun ![1, 1]) (SegalGamma.hom_ext (by decide))
              (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) T).hom =
          τ.hom.app T) ∧
      ∀ X : hoCat (A.obj (1 : ℕ)),
        (λ_ X).hom =
          ((ε.hom.app ((hoCat.map (A.map (SegalGamma.ofFun (m' := 0) ![0]))).obj X) ≫
                (hoGammaCompIso A (SegalGamma.ofFun (m' := 0) ![0]) (SegalGamma.unitHom (1 : ℕ))
                  rfl X).inv) ⊗ₘ (hoGammaIdIso A X).inv) ≫
            (tensorIsoAt A τ (SegalGamma.ofFun ![2])
              (a := SegalGamma.ofFun (m' := 0) ![0] ≫ SegalGamma.unitHom (1 : ℕ)) (b := 𝟙 _)
              (c := 𝟙 _) (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide))
              (SegalGamma.hom_ext (by decide)) X).hom ≫
            (hoGammaIdIso A X).hom := by
  have hP := hA.segalDiagram_hoDiagram
  let M : MonoidalCategory (hoCat (A.obj (1 : ℕ))) := hP.monoidalCategory
  let S : @SymmetricCategory (hoCat (A.obj (1 : ℕ))) _ M := hP.symmetricCategory
  let τ : (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))) ⋙
    tensor (hoCat (A.obj (1 : ℕ))) ≅ hoCat.map (A.map (SegalGamma.ofFun ![1, 1])) :=
    NatIso.ofComponents (fun T => hP.pairIso.app T) fun φ => hP.pairIso.hom.naturality φ
  have hu : SegalGamma.unitHom (1 : ℕ) = gammaFromZero := SegalGamma.hom_ext (by decide)
  let ε : (Functor.const (hoCat (A.obj (0 : ℕ)))).obj (𝟙_ (hoCat (A.obj (1 : ℕ)))) ≅
      hoCat.map (A.map (SegalGamma.unitHom (1 : ℕ))) :=
    NatIso.ofComponents
      (fun T => (gammaPr (hoDiagram A) gammaFromZero).mapIso (hP.zeroIso _ T) ≪≫
        eqToIso (congrArg (fun f => (hoCat.map (A.map f)).obj T) hu.symm))
      (fun {T T'} φ => by
        have e := Functor.congr_hom (congrArg (fun f => hoCat.map (A.map f)) hu) φ
        let G := hoCat.map (A.map gammaFromZero)
        let ζ := fun W : hoCat (A.obj (0 : ℕ)) => hP.zeroIso (hP.lift Fin.elim0) W
        have h₁ := congrArg (fun f => (hoCat.map (A.map f)).obj T) hu.symm
        have h₂ := congrArg (fun f => (hoCat.map (A.map f)).obj T') hu.symm
        change 𝟙 _ ≫ G.map (ζ T').hom ≫ eqToHom h₂ = (G.map (ζ T).hom ≫ eqToHom h₁) ≫
          (hoCat.map (A.map (SegalGamma.unitHom (1 : ℕ)))).map φ
        rw [e, Category.id_comp, show (ζ T').hom = (ζ T).hom ≫ φ from hP.zero_hom_ext _ _]
        simp [G]
        exact (congrArg (· ≫ eqToHom h₂) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _))
  have fold : ∀ {k : ℕ} (f : @Quiver.Hom SegalGamma _ k (2 : ℕ))
      {a b c : @Quiver.Hom SegalGamma _ k (1 : ℕ)} (ha : f ≫ SegalGamma.segalMorphism 2 0 = a)
      (hb : f ≫ SegalGamma.segalMorphism 2 1 = b) (hc : f ≫ SegalGamma.ofFun ![1, 1] = c)
      (T : hoCat (A.obj k)) {X Y : hoCat (A.obj (1 : ℕ))}
      (jx : X ⟶ (hoCat.map (A.map a)).obj T) (jy : Y ⟶ (hoCat.map (A.map b)).obj T),
      (jx ⊗ₘ jy) ≫ (tensorIsoAt A τ f ha hb hc T).hom = hP.fold (W := T) ⟨f, ha, hb, hc⟩ jx jy :=
    fun f _ _ _ ha hb hc T _ _ jx jy => (hP.fold_eq (W := T) ⟨f, ha, hb, hc⟩ jx jy).symm
  have fold₀ : ∀ {k : ℕ} (f : @Quiver.Hom SegalGamma _ k (2 : ℕ))
      {a b c : @Quiver.Hom SegalGamma _ k (1 : ℕ)} (ha : f ≫ SegalGamma.segalMorphism 2 0 = a)
      (hb : f ≫ SegalGamma.segalMorphism 2 1 = b) (hc : f ≫ SegalGamma.ofFun ![1, 1] = c)
      (T : hoCat (A.obj k)), (tensorIsoAt A τ f ha hb hc T).hom = hP.fold (W := T) ⟨f, ha, hb, hc⟩
        (𝟙 ((hoCat.map (A.map a)).obj T)) (𝟙 ((hoCat.map (A.map b)).obj T)) :=
    fun f _ _ _ ha hb hc T => by rw [← fold, id_tensorHom_id, Category.id_comp]
  refine ⟨τ, ε, fun T => ?_, fun T => ?_, fun X => ?_⟩
  · rw [← id_tensorHom, ← tensorHom_id, fold, fold, fold₀, fold₀]
    exact hP.assocIso_fold (W := T) _ _ _ _ (𝟙 _) (𝟙 _) (𝟙 _)
  · have hT : (hoCat.map (A.map (𝟙 _))).obj T = T := by
      rw [A.map_id, hoCat.map_id]
      rfl
    have e : τ.hom.app T = (tensorIsoAt A τ (𝟙 _) (Category.id_comp _) (Category.id_comp _)
        (Category.id_comp _) T).hom := by
      rw [NatTrans.congr τ.hom hT.symm]
      simp [tensorIsoAt, hoGammaCompIso, eqToHom_map]
    rw [e, fold₀, fold₀]
    exact hP.braidIso_fold (W := T) _ _ _ _
  · let f₀ : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) := SegalGamma.ofFun (m' := 0) ![0]
    have hz : f₀ ≫ SegalGamma.unitHom (1 : ℕ) = gammaToZero 1 ≫ gammaFromZero :=
      SegalGamma.hom_ext (by decide)
    have left : ∀ {z : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)}
        (hz : z = gammaToZero 1 ≫ gammaFromZero)
        (s : GammaSplit z (@CategoryStruct.id SegalGamma _ (1 : ℕ))
          (@CategoryStruct.id SegalGamma _ (1 : ℕ))),
        hP.fold (W := X) s ((hP.baseIso (m := 1) X).hom ≫ eqToHom
            (congrArg (fun g => (hoCat.map (A.map g)).obj X) hz.symm)) (hoGammaIdIso A X).inv =
          (hP.leftIso X).hom ≫ (hoGammaIdIso A X).inv := by
      intro z hz s
      subst hz
      exact (congrArg (fun t => hP.fold (W := X) s t _) (Category.comp_id _)).trans
        (hP.leftIso_fold (m := 1) s (W := X) _).symm
    have base : ε.hom.app ((hoCat.map (A.map f₀)).obj X) ≫
        (hoGammaCompIso A f₀ (SegalGamma.unitHom (1 : ℕ)) rfl X).inv =
        (hP.baseIso (m := 1) X).hom ≫
          eqToHom (congrArg (fun g => (hoCat.map (A.map g)).obj X) hz.symm) := by
      rw [hP.baseIso_hom_of_eq (m := 1) X
        (congrArg (fun g => (hoCat.map (A.map g)).obj X)
          (SegalGamma.hom_ext (by decide) : f₀ = gammaToZero 1))]
      simp only [ε, NatIso.ofComponents_hom_app, hoGammaCompIso, eqToIso.inv]
      have two : ∀ {a b c c' d : hoCat (A.obj (1 : ℕ))} (g : a ⟶ b) (p : b = c) (q : c = d)
          (p' : b = c') (q' : c' = d),
          (g ≫ eqToHom p) ≫ eqToHom q = (g ≫ eqToHom p') ≫ eqToHom q' := by
        intros
        simp
      apply two
      exact congrArg (fun f => (hoCat.map (A.map f)).obj _) hu.symm
    rw [← Category.assoc, fold, base]
    exact (((((hP.leftIso X).hom ≫= (hoGammaIdIso A X).inv_hom_id).trans
      (Category.comp_id _)).symm.trans (Category.assoc _ _ _).symm).trans
      ((left hz _).symm =≫ (hoGammaIdIso A X).hom))

/-- A map from `A` to a `Γ`-object `K` with an induced structure is braided monoidal on homotopy
categories at `⟨1⟩`. So the structure of `A` is that of the completion of `A`, and if the Segal maps
of `A` are levelwise weak equivalences, then it is an induced one. -/
theorem IsSymmetricMonoidalSegal.nonempty_braided_map (hA : IsSymmetricMonoidalSegal A)
    {K : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    [m : MonoidalCategory (hoCat (K.obj (1 : ℕ)))] [s : SymmetricCategory (hoCat (K.obj (1 : ℕ)))]
    (c : InducedComparisons K) (Z : A ⟶ K) :
    letI : MonoidalCategory (hoCat (A.obj (1 : ℕ))) := hA.segalDiagram_hoDiagram.monoidalCategory
    letI : SymmetricCategory (hoCat (A.obj (1 : ℕ))) := hA.segalDiagram_hoDiagram.symmetricCategory
    Nonempty (hoCat.map (Z.app (1 : ℕ))).Braided := by
  have hK := c.isSymmetricMonoidal
  have hP := hA.segalDiagram_hoDiagram
  have hQ := hK.isSymmetricMonoidalSegal.segalDiagram_hoDiagram
  let mA : MonoidalCategory (hoCat (A.obj (1 : ℕ))) := hP.monoidalCategory
  let sA : @SymmetricCategory (hoCat (A.obj (1 : ℕ))) _ mA := hP.symmetricCategory
  let mK : MonoidalCategory (hoCat (K.obj (1 : ℕ))) := hQ.monoidalCategory
  let sK : @SymmetricCategory (hoCat (K.obj (1 : ℕ))) _ mK := hQ.symmetricCategory
  let η : hoDiagram A ⟶ hoDiagram K :=
    { app := fun l => (hoCat.map (Z.app l)).toCatHom
      naturality := fun _ _ f => congrArg Functor.toCatHom (Bridge.hoCat_map_comp_app Z f) }
  obtain ⟨b⟩ := SegalDiagram.nonempty_braided_map η hP hQ
  obtain ⟨τ, ε, hα, hβ, hu⟩ := hK.isSymmetricMonoidalSegal.exists_comparisons
  obtain ⟨b'⟩ := @InducedComparisons.nonempty_braided_map_of_segalDiagram n K K mK sK
    ⟨⟨hK, τ, ε, hα, hβ, hu⟩⟩ hQ m s ⟨c⟩ (𝟙 K)
  have e : hoCat.map (Z.app (1 : ℕ)) ⋙ hoCat.map ((𝟙 K : K ⟶ K).app (1 : ℕ)) =
      hoCat.map (Z.app (1 : ℕ)) := by
    rw [← hoCat.map_comp, NatTrans.id_app, Category.comp_id]
  rw [← e]
  exact ⟨@Functor.Braided.instComp _ _ mA sA.toBraidedCategory _ _ mK sK.toBraidedCategory _ _ m
    s.toBraidedCategory _ _ b b'⟩

end HigherCat
