import Canon.Lemmas.FurtherTheory.FusionLoops.Chains.ArrowImages
import Canon.Lemmas.FurtherTheory.FusionLoops.Labels.TwoReading
import Canon.Lemmas.HigherFusion.GappedBoundary.PairTransport
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndCentralFactors

/-!
# Loops of central objects

* `labelledLoop`: the endomorphism of the identity of `C` of a central object, for an
  identification of that identity with the regular bimodule category.
* `exists_inducedLoop_of_natural`: Natural composition gives loops over a family of witnesses.
* `exists_liftedLoop`: Central objects give lifted loops with the expected composites.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherFusion

open CategoryTheory _root_.HigherCat HigherCat HigherCat.NUpleSimplicialSpace _root_.TensorCat
  TensorCat _root_.TensorCat.FinBimodCat TensorCat.FinBimodCat

open _root_.FusionFieldTheory FusionFieldTheory _root_.FusionFieldTheory.Dualizable
  FusionFieldTheory.Dualizable _root_.CobordismLow.DimensionTwo.DualPart
  CobordismLow.DimensionTwo.DualPart

open scoped Bicategory

noncomputable section

namespace HigherFusion

universe w

/-- The lift of a commuting square keeps the first side. -/
theorem lift_comp_fst {m : ℕ} {T F G H : NUpleSimplicialSpace.{w} m} {a : T ⟶ F} {b : T ⟶ G}
    {f : F ⟶ H} {g : G ⟶ H} (h : a ≫ f = b ≫ g) :
    hoPullbackFunctor.lift h ≫ hoPullbackFunctor.fst f g = a := by
  ext j : 2
  exact hoPullback.lift_fst (by rw [← NatTrans.comp_app, h, NatTrans.comp_app])

/-- The lift of a commuting square keeps the second side. -/
theorem lift_comp_snd {m : ℕ} {T F G H : NUpleSimplicialSpace.{w} m} {a : T ⟶ F} {b : T ⟶ G}
    {f : F ⟶ H} {g : G ⟶ H} (h : a ≫ f = b ≫ g) :
    hoPullbackFunctor.lift h ≫ hoPullbackSnd f g = b := by
  ext j : 2
  exact hoPullback.lift_snd (by rw [← NatTrans.comp_app, h, NatTrans.comp_app])

/-- A witness with its second side as chosen arrow. -/
def diagonalWitness {n : ℕ} {X : NUpleSimplicialSpace.{w} (n + 3)} (u x : X.Obj) :
    X.compSpace u x x ⟶ WitnessSpace u x :=
  hoPullbackFunctor.lift (a := 𝟙 _) (b := X.compSecond u x x)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- It keeps the first side. -/
theorem diagonalWitness_first {n : ℕ} {X : NUpleSimplicialSpace.{w} (n + 3)} (u x : X.Obj) :
    diagonalWitness u x ≫ witnessFirst u x = X.compFirst u x x :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (lift_comp_fst _)).trans (Category.id_comp _))

/-- It keeps the second side. -/
theorem diagonalWitness_second {n : ℕ} {X : NUpleSimplicialSpace.{w} (n + 3)} (u x : X.Obj) :
    diagonalWitness u x ≫ witnessSecond u x = X.compSecond u x x :=
  lift_comp_snd _

/-- It keeps the composite. -/
theorem diagonalWitness_composite {n : ℕ} {X : NUpleSimplicialSpace.{w} (n + 3)} (u x : X.Obj) :
    diagonalWitness u x ≫ witnessComposite u x = X.compComposite u x x :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (lift_comp_fst _)).trans (Category.id_comp _))

/-- Squares along a composite of maps are squares along the second. -/
theorem exists_arrow_of_comp {n : ℕ} {T W V : NUpleSimplicialSpace.{w} (n + 2)} {d : T ⟶ W}
    {φ : W ⟶ V} {χ : T ⟶ V} (e : d ≫ φ = χ) (t : T.Obj) {p : V.Obj}
    (a : (V.homSpace (objMap χ t) p).Obj) [IsIso (hoCat.homMk a)] :
    ∃ (a' : (V.homSpace (objMap φ (objMap d t)) p).Obj) (_ : IsIso (hoCat.homMk a')),
      ∀ (v : (T.homSpace t t).Obj) (r : (V.homSpace p p).Obj),
        hoCat.homMk (objMap (homSpaceMap χ t t) v) ≫ hoCat.homMk a =
            hoCat.homMk a ≫ hoCat.homMk r →
          hoCat.homMk (objMap (homSpaceMap φ _ _) (objMap (homSpaceMap d t t) v)) ≫
              hoCat.homMk a' = hoCat.homMk a' ≫ hoCat.homMk r := by
  subst e
  refine ⟨a, ‹_›, fun v r h => ?_⟩
  rw [homSpaceMap_comp] at h
  exact h

/-- Conjugating by a composite equivalence. -/
theorem nonempty_comp_conj {B : Type*} [Bicategory B] {x y : B} {f : x ⟶ x} {r : y ⟶ y}
    (e : x ≌ y) (i : e.inv ≫ f ≫ e.hom ≅ r) : Nonempty (f ≫ e.hom ≅ e.hom ≫ r) :=
  ⟨(λ_ _).symm ≪≫ Bicategory.whiskerRightIso e.unit _ ≪≫ α_ _ _ _ ≪≫
    Bicategory.whiskerLeftIso _ i⟩

/-- A loop with conjugates of an identity and of `ℓ` as images. -/
theorem nonempty_loop {K K₁ K₂ : Type*} [Bicategory K] [Bicategory K₁] [Bicategory K₂]
    {F : Pseudofunctor K K₁} {G : Pseudofunctor K K₂} {r : K₂} (b : ∀ x, G.obj x ⟶ r)
    {x : K} (l : x ⟶ x) (e : G.obj x = r) (he : b x = eqToHom e) (ℓ : r ⟶ r)
    (i : F.map l ≅ 𝟙 (F.obj x)) (j : G.map l ≅ eqToHom e ≫ ℓ ≫ eqToHom e.symm) :
    ∃ L : Lift.Loop F G b ℓ x, L.hom = l := by
  refine ⟨⟨l, i, ?_⟩, rfl⟩
  rw [he]
  exact Bicategory.whiskerRightIso j _ ≪≫ α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso _
    (α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso _ (Bicategory.eqToHomTransIso e.symm e).symm ≪≫ ρ_ _)

/-- A conjugate of an endomorphism that commutes with all others is that endomorphism. -/
theorem nonempty_unconj {B : Type*} [Bicategory B] {x y p : B} (e : y = p) (κ E : x ≌ y)
    {f : x ⟶ x} {l : y ⟶ y} {g : p ⟶ p} (j : l ≅ κ.inv ≫ f ≫ κ.hom)
    (i : E.inv ≫ f ≫ E.hom ≅ eqToHom e ≫ g ≫ eqToHom e.symm)
    (hg : ∀ h : p ⟶ p, Nonempty (g ≫ h ≅ h ≫ g)) :
    Nonempty (l ≅ eqToHom e ≫ g ≫ eqToHom e.symm) := by
  subst e
  obtain ⟨m⟩ := hg (E.inv ≫ κ.hom)
  obtain ⟨q⟩ := nonempty_comp_conj E (i ≪≫ λ_ _ ≪≫ ρ_ _)
  exact ⟨j ≪≫ Bicategory.whiskerLeftIso _ (Bicategory.whiskerLeftIso _ ((λ_ _).symm ≪≫
      Bicategory.whiskerRightIso E.unit _ ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
    Bicategory.whiskerRightIso q _ ≪≫ α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso _ m ≪≫
      (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso ((α_ _ _ _).symm ≪≫
        Bicategory.whiskerRightIso E.unit.symm _ ≪≫ λ_ _) _) ≪≫
    (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso κ.counit _ ≪≫
    (Bicategory.whiskerLeftIso _ (ρ_ _).symm)⟩

section Generic

variable {m : ℕ} {W V V' : NUpleSimplicialSpace.{w} (m + 2)} {α γ : W ⟶ V} {β : W ⟶ V'}

/-- **Squares on the three legs give an endomorphism of the witness with the given images.** -/
theorem exists_endo_of_squares (hs : BraidedDualizability.Reading.IsPairSpan α β)
    (hW : IsCompleteNFoldSegal W) (hV : IsCompleteNFoldSegal V) (hV' : IsCompleteNFoldSegal V')
    (o : MarkedBicat (isMarked_cells hW)) (t : W.Obj) {p₁ p₃ : V.Obj} {p₂ : V'.Obj}
    (e₁ : (markedMap α hW hV).obj o = pt hV p₁) {r : MarkedBicat (isMarked_cells hV')}
    (e₂ : (markedMap β hW hV').obj o = r) (b₀ : pt hV' p₂ ≌ r)
    (e₃ : (markedMap γ hW hV).obj o = pt hV p₃)
    (a : (V.homSpace (objMap α t) p₁).Obj) [IsIso (hoCat.homMk a)]
    (b : (V'.homSpace (objMap β t) p₂).Obj) [IsIso (hoCat.homMk b)]
    (c : (V.homSpace (objMap γ t) p₃).Obj) [IsIso (hoCat.homMk c)]
    (v : (W.homSpace t t).Obj) (r₁ : (V.homSpace p₁ p₁).Obj) (r₂ : (V'.homSpace p₂ p₂).Obj)
    (r₃ : (V.homSpace p₃ p₃).Obj)
    (s₁ : hoCat.homMk (objMap (homSpaceMap α t t) v) ≫ hoCat.homMk a =
      hoCat.homMk a ≫ hoCat.homMk r₁)
    (s₂ : hoCat.homMk (objMap (homSpaceMap β t t) v) ≫ hoCat.homMk b =
      hoCat.homMk b ≫ hoCat.homMk r₂)
    (s₃ : hoCat.homMk (objMap (homSpaceMap γ t t) v) ≫ hoCat.homMk c =
      hoCat.homMk c ≫ hoCat.homMk r₃)
    (h₁ : Nonempty (arr hV r₁ ≅ 𝟙 (pt hV p₁)))
    (h₃ : ∀ g : pt hV p₃ ⟶ pt hV p₃, Nonempty (arr hV r₃ ≫ g ≅ g ≫ arr hV r₃)) :
    ∃ l : o ⟶ o, Nonempty ((markedMap α hW hV).mapHom l ≅ 𝟙 _) ∧
      Nonempty ((markedMap β hW hV').mapHom l ≅
        eqToHom e₂ ≫ (b₀.inv ≫ arr hV' r₂ ≫ b₀.hom) ≫ eqToHom e₂.symm) ∧
      Nonempty ((markedMap γ hW hV).mapHom l ≅
        eqToHom e₃ ≫ arr hV r₃ ≫ eqToHom e₃.symm) := by
  obtain ⟨E₁, hE₁⟩ := exists_equivalence_of_arrow α hW hV t a (eqEquivalence e₁.symm)
  obtain ⟨E₂, hE₂⟩ := exists_equivalence_of_arrow β hW hV' t b b₀
  obtain ⟨E₃, hE₃⟩ := exists_equivalence_of_arrow γ hW hV t c (eqEquivalence e₃.symm)
  subst e₂
  obtain ⟨κ, hκ⟩ := exists_pair_transport (markedMap α hW hV).pseudofunctor
    (markedMap β hW hV').pseudofunctor (markedMap γ hW hV).pseudofunctor
    (fun a a' => isEquivalence_mapFunctor_pair hW hV hs hV' a a') (t := pt hW t) (w := o) E₁ E₂
  obtain ⟨i₁⟩ := hE₁ v r₁ s₁
  obtain ⟨i₂⟩ := hE₂ v r₂ s₂
  obtain ⟨i₃⟩ := hE₃ v r₃ s₃
  obtain ⟨l, ⟨j₁⟩, ⟨j₂⟩, ⟨j₃⟩⟩ := hκ (arr hW v)
  obtain ⟨h₁⟩ := h₁
  exact ⟨l, ⟨j₁ ≪≫ i₁ ≪≫ Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso h₁ _ ≪≫ λ_ _) ≪≫
    (Bicategory.eqToHomTransIso e₁ e₁.symm).symm⟩,
    ⟨j₂ ≪≫ i₂ ≪≫ (ρ_ _).symm ≪≫ (λ_ _).symm⟩, nonempty_unconj e₃ κ E₃ j₃ i₃ h₃⟩

/-- **Squares on the three legs give loops over any family of witnesses.** -/
theorem exists_inducedLoop_of_squares (hs : BraidedDualizability.Reading.IsPairSpan α β)
    (hW : IsCompleteNFoldSegal W) (hV : IsCompleteNFoldSegal V) (hV' : IsCompleteNFoldSegal V')
    {S : Type w} (o : S → MarkedBicat (isMarked_cells hW))
    {r : MarkedBicat (isMarked_cells hV')} (e : ∀ i, (markedMap β hW hV').obj (o i) = r)
    (i : Bicategory.InducedBicategory (MarkedBicat (isMarked_cells hW)) o) (t : W.Obj)
    {p₁ p₃ : V.Obj} {p₂ : V'.Obj} (e₁ : (markedMap α hW hV).obj (o i) = pt hV p₁)
    (b₀ : pt hV' p₂ ≌ r) (e₃ : (markedMap γ hW hV).obj (o i) = pt hV p₃)
    (a : (V.homSpace (objMap α t) p₁).Obj) [IsIso (hoCat.homMk a)]
    (b : (V'.homSpace (objMap β t) p₂).Obj) [IsIso (hoCat.homMk b)]
    (c : (V.homSpace (objMap γ t) p₃).Obj) [IsIso (hoCat.homMk c)]
    (v : (W.homSpace t t).Obj) (r₁ : (V.homSpace p₁ p₁).Obj) (r₂ : (V'.homSpace p₂ p₂).Obj)
    (r₃ : (V.homSpace p₃ p₃).Obj)
    (s₁ : hoCat.homMk (objMap (homSpaceMap α t t) v) ≫ hoCat.homMk a =
      hoCat.homMk a ≫ hoCat.homMk r₁)
    (s₂ : hoCat.homMk (objMap (homSpaceMap β t t) v) ≫ hoCat.homMk b =
      hoCat.homMk b ≫ hoCat.homMk r₂)
    (s₃ : hoCat.homMk (objMap (homSpaceMap γ t t) v) ≫ hoCat.homMk c =
      hoCat.homMk c ≫ hoCat.homMk r₃)
    (h₁ : Nonempty (arr hV r₁ ≅ 𝟙 (pt hV p₁)))
    (h₃ : ∀ g : pt hV p₃ ⟶ pt hV p₃, Nonempty (arr hV r₃ ≫ g ≅ g ≫ arr hV r₃)) :
    ∃ l : Lift.Loop
        ((Bicategory.InducedBicategory.forget (F := o)).toPseudofunctor.comp
          (markedMap α hW hV).pseudofunctor)
        ((Bicategory.InducedBicategory.forget (F := o)).toPseudofunctor.comp
          (markedMap β hW hV').pseudofunctor)
        (fun j => eqToHom (e j)) (b₀.inv ≫ arr hV' r₂ ≫ b₀.hom) i,
      Nonempty (((Bicategory.InducedBicategory.forget (F := o)).toPseudofunctor.comp
          (markedMap γ hW hV).pseudofunctor).map l.hom ≅
        eqToHom e₃ ≫ arr hV r₃ ≫ eqToHom e₃.symm) := by
  obtain ⟨l, ⟨j₁⟩, ⟨j₂⟩, hl⟩ := exists_endo_of_squares hs hW hV hV' (o i) t e₁ (e i) b₀ e₃
    a b c v r₁ r₂ r₃ s₁ s₂ s₃ h₁ h₃
  obtain ⟨L, hL⟩ := nonempty_loop
    (F := (Bicategory.InducedBicategory.forget (F := o)).toPseudofunctor.comp
      (markedMap α hW hV).pseudofunctor)
    (G := (Bicategory.InducedBicategory.forget (F := o)).toPseudofunctor.comp
      (markedMap β hW hV').pseudofunctor) (fun j => eqToHom (e j))
    (Bicategory.InducedBicategory.mkHom l) (e i) rfl (b₀.inv ≫ arr hV' r₂ ≫ b₀.hom) j₁ j₂
  exact ⟨L, hL ▸ hl⟩

/-- **Natural composition gives loops over a family of witnesses.** -/
theorem exists_inducedLoop_of_natural {W₀ : NUpleSimplicialSpace.{w} (m + 2)} {φ₁ : W₀ ⟶ V}
    {φ₂ : W₀ ⟶ V'} {φ₃ : W₀ ⟶ V} {I : Type*} {J : I → I → Type*} {F : I → V.Obj}
    {G : I → V'.Obj} {K : I → V.Obj}
    {Fm : ∀ {i j : I}, J i j → (V.homSpace (F i) (F j)).Obj}
    {Gm : ∀ {i j : I}, J i j → (V'.homSpace (G i) (G j)).Obj}
    {Km : ∀ {i j : I}, J i j → (V.homSpace (K i) (K j)).Obj} {T : I → W₀.Obj}
    (hT : TCPresentation.IsNaturalCompositeAt φ₁ φ₂ φ₃ F G K Fm Gm Km T)
    (d : W₀ ⟶ W) (hd₁ : d ≫ α = φ₁) (hd₂ : d ≫ β = φ₂) (hd₃ : d ≫ γ = φ₃)
    (hs : BraidedDualizability.Reading.IsPairSpan α β) (hW : IsCompleteNFoldSegal W)
    (hV : IsCompleteNFoldSegal V) (hV' : IsCompleteNFoldSegal V')
    {S : Type w} (o : S → MarkedBicat (isMarked_cells hW))
    {r : MarkedBicat (isMarked_cells hV')} (e : ∀ s, (markedMap β hW hV').obj (o s) = r)
    (s : Bicategory.InducedBicategory (MarkedBicat (isMarked_cells hW)) o) (i : I) (σ : J i i)
    (e₁ : (markedMap α hW hV).obj (o s) = pt hV (F i)) (b₀ : pt hV' (G i) ≌ r)
    (e₃ : (markedMap γ hW hV).obj (o s) = pt hV (K i))
    (h₁ : Nonempty (arr hV (Fm σ) ≅ 𝟙 (pt hV (F i))))
    (h₃ : ∀ g : pt hV (K i) ⟶ pt hV (K i),
      Nonempty (arr hV (Km σ) ≫ g ≅ g ≫ arr hV (Km σ))) :
    ∃ l : Lift.Loop
        ((Bicategory.InducedBicategory.forget (F := o)).toPseudofunctor.comp
          (markedMap α hW hV).pseudofunctor)
        ((Bicategory.InducedBicategory.forget (F := o)).toPseudofunctor.comp
          (markedMap β hW hV').pseudofunctor)
        (fun j => eqToHom (e j)) (b₀.inv ≫ arr hV' (Gm σ) ≫ b₀.hom) s,
      Nonempty (((Bicategory.InducedBicategory.forget (F := o)).toPseudofunctor.comp
          (markedMap γ hW hV).pseudofunctor).map l.hom ≅
        eqToHom e₃ ≫ arr hV (Km σ) ≫ eqToHom e₃.symm) := by
  obtain ⟨a, b, c, hinv, hnat⟩ := hT
  obtain ⟨ha, hb, hc⟩ := hinv i
  have := HigherCat.isIso_hoCat_homMk_of_isInvertibleArrow ha
  have := HigherCat.isIso_hoCat_homMk_of_isInvertibleArrow hb
  have := HigherCat.isIso_hoCat_homMk_of_isInvertibleArrow hc
  obtain ⟨v, s₁, s₂, s₃⟩ := hnat σ
  obtain ⟨a', ia, ha'⟩ := exists_arrow_of_comp hd₁ (T i) (a i)
  obtain ⟨b', ib, hb'⟩ := exists_arrow_of_comp hd₂ (T i) (b i)
  obtain ⟨c', ic, hc'⟩ := exists_arrow_of_comp hd₃ (T i) (c i)
  exact exists_inducedLoop_of_squares hs hW hV hV' o e s (objMap d (T i)) e₁ b₀ e₃ a' b' c' _ _ _ _
    (ha' v _ (HigherCat.hoCat_homMk_comp_eq_of_isCommutingSquare s₁))
    (hb' v _ (HigherCat.hoCat_homMk_comp_eq_of_isCommutingSquare s₂))
    (hc' v _ (HigherCat.hoCat_homMk_comp_eq_of_isCommutingSquare s₃)) h₁ h₃

end Generic

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) (C : FinTensorCat.{w, w, w + 1} k)

/-- The endofunctors `- ⊙ᵣ z` of a bimodule category, as 1-morphisms. -/
abbrev centralArr {B : FinTensorCat.{w, w, w + 1} k} (N : FinBimodCat k B C)
    (z : DrinfeldCenter C.carrier) : twoPt P N ⟶ twoPt P N :=
  (twoLabelFunctor P N N).obj (N.actCenterRightObj z)

variable {C}

/-- The endofunctors `- ⊙ᵣ z` commute with all 1-morphisms. -/
theorem nonempty_centralArr_comm {B : FinTensorCat.{w, w, w + 1} k} (N : FinBimodCat k B C)
    (z : DrinfeldCenter C.carrier) (g : twoPt P N ⟶ twoPt P N) :
    Nonempty (centralArr P C N z ≫ g ≅ g ≫ centralArr P C N z) := by
  let L := twoLabelFunctor P N N
  let f := L.objPreimage g
  exact ⟨Bicategory.whiskerLeftIso _ (L.objObjPreimageIso g).symm ≪≫
    (exists_twoCompIso P N N N).choose _ f ≪≫ L.mapIso (N.actCenterRightBraidIso z f) ≪≫
      ((exists_twoCompIso P N N N).choose f _).symm ≪≫
        Bicategory.whiskerRightIso (L.objObjPreimageIso g) _⟩

/-- The endomorphism of the identity of `C` of a central object, for an identification of that
identity with the regular bimodule category. -/
abbrev labelledLoop
    (b₀ : twoPt P (regular C) ≌ idPt (P.obj C) P.complete) (z : DrinfeldCenter C.carrier) :
    idPt (P.obj C) P.complete ⟶ idPt (P.obj C) P.complete :=
  b₀.inv ≫ centralArr P C (regular C) z ≫ b₀.hom

set_option maxHeartbeats 4000000 in
-- unifying the spaces of a presentation with the generic ones takes many heartbeats
/-- **Central objects give lifted loops with the expected composites.** -/
theorem exists_liftedLoop (b₀ : twoPt P (regular C) ≌ idPt (P.obj C) P.complete)
    (N : FinBimodCat k (FinTensorCat.vect k) C)
    (t : OverWitnesses (P.obj (FinTensorCat.vect k)) (P.obj C) P.complete)
    (e₁ : (overFirst (P.obj (FinTensorCat.vect k)) (P.obj C) P.complete).obj t = twoPt P N)
    (e₃ : (overComposite (P.obj (FinTensorCat.vect k)) (P.obj C) P.complete).obj t = twoPt P N)
    (z : DrinfeldCenter C.carrier) :
    ∃ l : Lift.Loop (overFirst (P.obj (FinTensorCat.vect k)) (P.obj C) P.complete)
        (overSecond (P.obj (FinTensorCat.vect k)) (P.obj C) P.complete)
        (overBase (P.obj (FinTensorCat.vect k)) (P.obj C) P.complete) (labelledLoop P b₀ z) t,
      Nonempty ((overComposite (P.obj (FinTensorCat.vect k)) (P.obj C) P.complete).map l.hom ≅
        eqToHom e₃ ≫ centralArr P C N z ≫ eqToHom e₃.symm) := by
  obtain ⟨T, hT, -⟩ := P.composition (FinTensorCat.vect k) C C
  have key := @exists_inducedLoop_of_natural.{w} 0
  dsimp only [Nat.reduceAdd] at key
  exact (key hT (diagonalWitness _ _) (diagonalWitness_first _ _)
    (diagonalWitness_second _ _) (diagonalWitness_composite _ _)
    (isPairSpan_witness _ _ P.complete) (isCompleteNFoldSegal_witness _ _ P.complete)
    (isCompleteNFoldSegal_oneHom P _ C) (isCompleteNFoldSegal_oneHom P C C)
    (overMap _ _ P.complete).obj (overSecond_obj _ _ P.complete) t
    ⟨N, regular C, N, Composite.rightUnit N⟩
    ⟨(𝟙 N, (regular C).actCenterRightObj z, N.actCenterRightObj z),
      _, (Composite.rightUnit N).isInducedIso_actCenterRight z⟩
    e₁ b₀ e₃ ⟨((twoTransfer P fun _ : Unit => N).idIso ()).symm⟩
    (nonempty_centralArr_comm P N z) :)

end HigherFusion

end

end FurtherTheory.FusionLoops
