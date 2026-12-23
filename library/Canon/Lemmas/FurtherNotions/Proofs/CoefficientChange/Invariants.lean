/-
Changes of coefficients and invariants of the algebra of a gluing pattern.
-/
import Canon.Lemmas.FurtherNotions.Proofs.CoefficientChange.Frobenius
import Canon.Lemmas.FurtherNotions.Proofs.CoefficientChange.Inclusion

/-!
# Changes of coefficients and invariants

The factorisation homology of the surface of a gluing pattern is the category of modules over the
algebra of the pattern.  An invariant of this algebra, a map from the unit to it, gives an
endomorphism of the distinguished object.  If the surface is an open part of another surface, it
gives one of the distinguished object of that surface too.  A change of coefficients takes these
endomorphisms to those that the images of the invariants give.

Take for instance the surface of genus `g` with one disk removed, as an open part of the closed
surface.  The functor that `Fr^*` induces on the closed surface takes the endomorphism that an
invariant function `f` on `G ^ (2 g)` gives to the one that `Fr f` gives.  This is the rule of
`ChainFactorization.IsReducedFrobeniusMap`.

## Main definitions

* `FurtherNotions.CoefficientChange.invariantEnd`: the endomorphism that an invariant gives.

## Main results

* `FurtherNotions.CoefficientChange.changeEnd_invariantEnd`: the image of such an endomorphism.
* `FurtherNotions.CoefficientChange.changeEnd_frobenius`: the quantum Frobenius on a surface that
  contains the surface with one disk removed.
* `FurtherNotions.CoefficientChange.exists_changeEnd_reducedFrobenius`: the same for the map of the
  closed surface.
-/

open CategoryTheory Limits MonoidalCategory Canon GluingPattern Topology
open FactorizationHomology.Bridge (DiscSystem)
open FactorizationHomology.Bridge.DiscSystem (piMap disc)
open ModuleCocone (entry entry_obj_zero)
open scoped MonObj

noncomputable section

namespace FurtherNotions.CoefficientChange

universe w v u u' uD uE uM

section Unit

variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v} B]
  {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M}
  [MonoidalCategory A] [MonoidalCategory B] {k : Type w} [CommRing k] [BraidedCategory A]
  [BraidedCategory B] [BalancedBraided A] [BalancedBraided B] [Preadditive A] [Preadditive B]
  [Linear k A] [Linear k B] {e₁ : DiscEmbeddings o 1} {D E : PresentableLinearCategory.{w, v, uD} k}

/-- The distinguished object is the value of a disc with the unit as its label. -/
def distinguishedIso {σ : DiscCocone k A D o} {S : A ⥤ D}
    (φ : (σ.value 1).obj ⟨e₁⟩ ≅ Pi.eval (fun _ : Fin 1 => A) 0 ⋙ S) :
    σ.distinguished ≅ S.obj (𝟙_ A) :=
  (atNoDiscs σ _ Fin.elim0).symm ≪≫ DiscValue.unitAt σ.unit e₁ Fin.elim0 ≪≫ φ.app _

/-- The value at no discs, as the value of a disc with the unit as its label. -/
theorem atNoDiscs_distinguishedIso {σ : DiscCocone k A D o} {S : A ⥤ D}
    (φ : (σ.value 1).obj ⟨e₁⟩ ≅ Pi.eval (fun _ : Fin 1 => A) 0 ⋙ S) (X : Fin 0 → A) :
    (atNoDiscs σ _ X).hom ≫ (distinguishedIso φ).hom =
      (DiscValue.unitAt σ.unit e₁ X).hom ≫ φ.hom.app ((DiscTuple.addUnit A 0).obj X) := by
  obtain rfl : X = Fin.elim0 := Subsingleton.elim _ _
  exact Iso.hom_inv_id_assoc _ _

/-- The value at a family of one disc, as the value of the disc as a functor of its label. -/
theorem map_comp_oneDiscIso_hom {σ : DiscCocone k A D o} {S : A ⥤ D}
    (φ : (σ.value 1).obj ⟨e₁⟩ ≅ Pi.eval (fun _ : Fin 1 => A) 0 ⋙ S) (Y : Fin 1 → A) :
    ((σ.value 1).obj ⟨e₁⟩).map (show Y ⟶ (entry A).obj (Y 0) from fun i => eqToHom (by
      obtain rfl := Subsingleton.elim i 0; exact (entry_obj_zero A _).symm)) ≫
        (DiscCocone.oneDiscIso φ).hom.app (Y 0) = φ.hom.app Y := by
  have key : ∀ {P Q R R' : D} {a : P ⟶ Q} {b : Q ⟶ R} {c : R ⟶ R'} {d : P ⟶ R'} {e : R' ⟶ R},
      a ≫ b = d ≫ e → e ≫ c = 𝟙 _ → a ≫ b ≫ c = d := by
    intro P Q R R' a b c d e h h'
    rw [reassoc_of% h, h', Category.comp_id]
  exact key (φ.hom.naturality _) ((S.map_comp _ _).symm.trans
    ((congrArg S.map ((eqToHom_trans (entry_obj_zero A (Y 0)).symm (entry_obj_zero A (Y 0))).trans
      (eqToHom_refl _ rfl))).trans (S.map_id _)))

variable {H : A ⥤ B} [H.Braided] [H.Additive] [H.Linear k] [PreservesColimitsOfSize.{v, v} H]
  (hH : ∀ a : A, H.map (BalancedBraided.twist a).hom = (BalancedBraided.twist (H.obj a)).hom)
  {σ : DiscCocone k A D o} {τ : DiscCocone k B E o} {Φ : D ⟶ E}
  (ω : (σ.postcompFunctor E).obj Φ ⟶ restrict hH τ) {S : A ⥤ D} {T : B ⥤ E}
  (φ : (σ.value 1).obj ⟨e₁⟩ ≅ Pi.eval (fun _ : Fin 1 => A) 0 ⋙ S)
  (ψ : (τ.value 1).obj ⟨e₁⟩ ≅ Pi.eval (fun _ : Fin 1 => B) 0 ⋙ T)

/-- The induced functor on the value at a family of one disc. -/
theorem map_comp_discIso (Y : Fin 1 → A) : Φ.functor.map (φ.hom.app Y) ≫
    (discIso hH ω (DiscCocone.oneDiscIso φ) (restrictOneDisc hH ψ)).hom.app (Y 0) =
      ((ω.iso 1).hom.app ⟨e₁⟩).app Y ≫ ψ.hom.app ((piMap H 1).obj Y) := by
  have key : ∀ {P Q R : D} {X X' Z : E} {p : P ⟶ R} {m : P ⟶ Q} {i : Q ≅ R}
      {a : Φ.functor.obj P ⟶ X} {b : Φ.functor.obj Q ⟶ X'} {n : X ⟶ X'} {r : X' ⟶ Z} {s : X ⟶ Z},
      m ≫ i.hom = p → Φ.functor.map m ≫ b = a ≫ n → n ≫ r = s →
        Φ.functor.map p ≫ Φ.functor.map i.inv ≫ b ≫ r = a ≫ s := by
    intro P Q R X X' Z p m i a b n r s h h' h''
    rw [← h, ← h'', ← reassoc_of% h', ← Functor.map_comp_assoc]
    simp
  exact key (i := (DiscCocone.oneDiscIso φ).app (Y 0)) (map_comp_oneDiscIso_hom φ Y)
    (((ω.iso 1).hom.app ⟨e₁⟩).naturality _)
      (map_comp_oneDiscIso_hom (σ := restrict hH τ) (S := H ⋙ T)
        (Functor.isoWhiskerLeft (piMap H 1) ψ) Y)

/-- The comparison of the distinguished objects is that of the values of a disc with the unit as its
label. -/
theorem distinguishedIso_comp_map : (((ω.iso 0).app ⟨DiscEmbeddings.empty _⟩).app Fin.elim0 ≪≫
    atNoDiscs τ _ _).hom ≫ (distinguishedIso ψ).hom ≫ T.map (Functor.LaxMonoidal.ε H) =
      Φ.functor.map (distinguishedIso φ).hom ≫
        (discIso hH ω (DiscCocone.oneDiscIso φ) (restrictOneDisc hH ψ)).hom.app (𝟙_ A) := by
  have key : ∀ {P Q R R' Z V U U' W T₁ T₂ : E} {a : P ≅ Q} {w₀ : Q ⟶ R} {c : R ⟶ Z}
      {w₁ : P ⟶ R'} {c' : R' ⟶ Z} {d : Z ⟶ T₁} {ε' : T₁ ⟶ T₂} {u' : R' ⟶ U'} {p' : U' ⟶ T₁}
      {f : Q ⟶ V} {u'' : P ⟶ U} {p'' : U ⟶ V} {D₁ : V ⟶ T₂} {ω₁ : U ⟶ W} {ψ'' : W ⟶ T₂}
      {t : U' ⟶ W}, a.hom ≫ w₀ ≫ c = w₁ ≫ c' → c' ≫ d = u' ≫ p' → a.hom ≫ f = u'' ≫ p'' →
        p'' ≫ D₁ = ω₁ ≫ ψ'' → u'' ≫ ω₁ = w₁ ≫ u' ≫ t → t ≫ ψ'' = p' ≫ ε' →
          (w₀ ≫ c) ≫ d ≫ ε' = f ≫ D₁ := by
    intro P Q R R' Z V U U' W T₁ T₂ a w₀ c w₁ c' d ε' u' p' f u'' p'' D₁ ω₁ ψ'' t h₀ h₂ h₁ h₃ h h'
    rw [← cancel_epi a.hom, reassoc_of% h₁, h₃, reassoc_of% h, h', ← reassoc_of% h₂, Category.assoc,
      reassoc_of% h₀]
  exact key
    (a := Φ.functor.mapIso (atNoDiscs σ ((DiscConfiguration.drop 0).precomp e₁) Fin.elim0))
    (map_atNoDiscs (τ := τ) (a := id) (b := (piMap H 0).obj) Φ (fun e X =>
      ((ω.iso 0).hom.app ⟨e⟩).app X) ((DiscConfiguration.drop 0).precomp e₁) Fin.elim0)
    (atNoDiscs_distinguishedIso ψ ((piMap H 0).obj Fin.elim0))
    ((Φ.functor.map_comp _ _).symm.trans ((congrArg Φ.functor.map
      (atNoDiscs_distinguishedIso φ Fin.elim0)).trans (Φ.functor.map_comp _ _)))
    (map_comp_discIso hH ω φ ψ ((DiscTuple.addUnit A 0).obj Fin.elim0))
    (congr_app (congr_app (ω.unit_comm 0) ⟨e₁⟩) Fin.elim0) (ψ.hom.naturality _)

end Unit

section Pattern

open CoendAlgebra DiscTuple

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {k : Type w} [CommRing k] [Preadditive A] [Linear k A] [MonoidalPreadditive A]
  [MonoidalLinear k A] [IsLocallyFinitelyPresentable.{v} A] [IsLocallyPresentable.{v} A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
  {n : ℕ} {P : Canon.GluingPattern n} {a : Mon A}
  {F : Canon.CoendAlgebra A} {e : Fin n → (F.toMon ⟶ a)}
  {hd : ∀ x : A, IsFinitelyPresentable.{v} x → Nonempty (HasLeftDual x)}
  {ha : IsPatternAlgebra P F a e}

/-- On the surface of a pattern, all discs identify the distinguished object with the free module on
the unit in the same way. -/
theorem distinguishedIso_oneDiscValueIso (e₁ : DiscEmbeddings P.orientation 1) :
    distinguishedIso (D := modPresentable a k) (σ := jumpCocone k hd ha)
      (oneDiscValueIso (jumpsExchange_jumpIso hd ha.exchange) e₁) =
        jumpCoconeDistinguishedIso k hd ha := by
  have nil (K : List (Fin 0)) : K = [] := List.eq_nil_iff_forall_not_mem.2 fun i _ => i.elim0
  have key : ∀ {L : List (Fin 1)} (_ : L = [0]) (X : Fin 0 → A) {Q : (actionMonad a A).Algebra}
      {K : List (Fin 0)} (p : Q = (freeModule a).obj (tensorList X K))
      (p' : tensorList X K = tensorList X (L.flatMap (addUnitBlocks 0)))
      (p'' : (freeModule a).obj (tensorList ((addUnit A 0).obj X) L) =
        (freeModule a).obj (tensorList ((addUnit A 0).obj X) [0]))
      (q : Q = (freeModule a).obj (𝟙_ A)),
      eqToHom p ≫ (freeModule a).map (eqToHom p' ≫ (addUnitListIso A L).hom.app X) ≫
        eqToHom p'' ≫ (freeModule a).map (ρ_ (𝟙_ A)).hom = eqToHom q := by
    rintro _ rfl X Q K p p' p'' q
    obtain rfl := nil K
    subst p
    have h : (addUnitListIso A [0]).hom.app X ≫ (ρ_ (𝟙_ A)).hom = 𝟙 (𝟙_ A) := by
      have key : ((λ_ (𝟙_ A)).inv ≫ 𝟙_ A ◁ (𝟙 (𝟙_ A) ≫ 𝟙 (𝟙_ A))) ≫ (ρ_ (𝟙_ A)).hom = 𝟙 _ := by
        simp [← unitors_equal]
      exact (congrArg (· ≫ _) (addUnitListIso_zero_cons _ X)).trans key
    exact (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.id_comp _))).trans
      ((Category.id_comp _).trans (((freeModule a).map_comp _ _).symm.trans
        ((congrArg (freeModule a).map ((congrArg (· ≫ _) (Category.id_comp _)).trans h)).trans
          ((freeModule a).map_id _))))
  have q : (jumpCocone k hd ha).distinguished = (freeModule a).obj (𝟙_ A) :=
    congrArg (fun K => (freeModule a).obj (tensorList Fin.elim0 K))
      (nil (keyList (P.key (P.shadow 0 (DiscEmbeddings.empty _)))))
  have hφ : (oneDiscValueIso (jumpsExchange_jumpIso hd ha.exchange) e₁).hom.app
      ((addUnit A 0).obj Fin.elim0) = _ :=
    congrArg (· ≫ (freeModule a).map (ρ_ (𝟙_ A)).hom) (eqToHom_app
      (congrArg (ListedMove.value a) (keyList_fin_one _)) ((addUnit A 0).obj Fin.elim0))
  refine Iso.ext ((congrArg₂ (fun s t => _ ≫ s ≫ t) (unitAt_patternUnit_hom
    (jumpsExchange_jumpIso hd ha.exchange) (fun p => jumpIso_unit (e p) hd) e₁ Fin.elim0)
      hφ).trans ?_)
  exact key (L := keyList (P.key (P.shadow 1 e₁))) (keyList_fin_one _) Fin.elim0
    (q.trans (congrArg (fun K => (freeModule a).obj (tensorList Fin.elim0 K)) (nil _).symm)) _ _ q

variable (k hd ha) in
/-- An invariant of the algebra of a pattern as an endomorphism of the distinguished object. -/
def invariantEnd (q : 𝟙_ A ⟶ a.X) : End (jumpCocone k hd ha).distinguished :=
  (jumpCoconeDistinguishedIso k hd ha).symm.conj (evalMap a q)

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B] [BalancedBraided B]
  [Preadditive B] [Linear k B] [MonoidalPreadditive B] [MonoidalLinear k B]
  [IsLocallyFinitelyPresentable.{v} B] [IsLocallyPresentable.{v} B]
  [∀ X : B, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
  {H : A ⥤ B} [H.Braided] [H.Additive] [H.Linear k] [PreservesColimitsOfSize.{v, v} H]
  (hH : ∀ a : A, H.map (BalancedBraided.twist a).hom = (BalancedBraided.twist (H.obj a)).hom)
  {b : Mon B} {F' : Canon.CoendAlgebra B} {e' : Fin n → (F'.toMon ⟶ b)}
  {hd' : ∀ x : B, IsFinitelyPresentable.{v} x → Nonempty (HasLeftDual x)}
  {hb : IsPatternAlgebra P F' b e'} {Φ : modPresentable a k ⟶ modPresentable b k}
  (ω : ((jumpCocone k hd ha).postcompFunctor (modPresentable b k)).obj Φ ⟶
    restrict hH (jumpCocone k hd' hb))

/-- **A change of coefficients takes the endomorphism of an invariant to that of its image.** -/
theorem changeEnd_invariantEnd (e₁ : DiscEmbeddings P.orientation 1) (q : 𝟙_ A ⟶ a.X) :
    changeEnd hH ω (invariantEnd k hd ha q) =
      invariantEnd k hd' hb (Functor.LaxMonoidal.ε H ≫ H.map q ≫ patternMap hH ω e₁) := by
  have key : ∀ {S T S' V W : modPresentable b k} {w : S ≅ T} {d : T ≅ V} {t : V ≅ W} {c : S ≅ S'}
      {κ : S' ⟶ W} {f : S' ⟶ S'} {g : W ⟶ V}, w.hom ≫ d.hom ≫ t.hom = c.hom ≫ κ →
        f ≫ κ ≫ t.inv = κ ≫ g →
          w.inv ≫ (c.hom ≫ f ≫ c.inv) ≫ w.hom = d.hom ≫ (t.hom ≫ g) ≫ d.inv := by
    intro S T S' V W w d t c κ f g h h'
    have h₁ : κ = c.inv ≫ w.hom ≫ d.hom ≫ t.hom := by rw [h, Iso.inv_hom_id_assoc]
    subst h₁
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h'
    rw [Iso.inv_comp_eq, ← cancel_mono d.hom]
    simp [h']
  have h := distinguishedIso_comp_map hH ω
    (oneDiscValueIso (jumpsExchange_jumpIso hd ha.exchange) e₁)
    (oneDiscValueIso (jumpsExchange_jumpIso hd' hb.exchange) e₁)
  rw [distinguishedIso_oneDiscValueIso, distinguishedIso_oneDiscValueIso] at h
  exact (congrArg (fun f => _ ≫ f ≫ _) ((Φ.functor.map_comp _ _).trans
    (congrArg (_ ≫ ·) (Φ.functor.map_comp _ _)))).trans
      ((key (c := Φ.functor.mapIso (jumpCoconeDistinguishedIso k hd ha))
        (t := (freeModule b).mapIso (Functor.Monoidal.εIso H)) h
          (map_evalMap (freeIso hH ω e₁) q)).trans
        (congrArg (fun f => _ ≫ f ≫ _) (map_comp_evalMap b _ _)))

end Pattern

section Frobenius

open QuantumGroup ChainFactorization ChainFactorization.ClassicalCharacterVariety
open FactorizationHomology.Bridge
open FurtherNotions.ModuliAlgebra FurtherNotions.ClassicalPattern QuantumGroup.ReductiveDatum

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {R : RibbonDatum G ℂ q} {g : ℕ}
  {F₀ : Canon.CoendAlgebra (ClassicalRep G ℂ)} {hq : G.IsFrobeniusOrder q}
  {hR : R.qRoot ^ orderOf q = 1}
  {F : letI := braided R; BraidedCategory.CoendAlgebra (LocallyFiniteLusztigRep G ℂ q)}
  {M : Type} [TopologicalSpace M] {o : SurfaceOrientation M}
  {φ : DiscSystem.Map (disc (ofPattern (AGS.graphPattern g 0)).orientation) (disc o)}
  {D E : PresentableLinearCategory.{0} ℂ} {σ : DiscCocone ℂ (ClassicalRep G ℂ) D o}

/-- **The quantum Frobenius on invariant functions.**  Let `M` be a surface which contains the
surface of genus `g` with one disk removed, such as the closed surface, and let `Φ` be the functor
that `Fr^*` induces on the factorisation homology of `M`.  It takes the endomorphism of the
distinguished object that an invariant function `f` on `G ^ (2 g)` gives to the one that `Fr f`
gives, for the map `Fr` of `IsFrobeniusMap`. -/
theorem changeEnd_frobenius
    {τ : letI := braided R; letI := lusztigBalanced R
      DiscCocone ℂ (LocallyFiniteLusztigRep G ℂ q) E o}
    {j : modPresentable (Mon.mk (framedObject G g)) ℂ ⟶ D}
    (α : ((classicalCocone g F₀).postcompFunctor D).obj j ⟶ (pullback φ).obj σ)
    {i : modPresentable (Mon.mk (moduliObject R g)) ℂ ⟶ E}
    (β : letI := braided R; letI := lusztigBalanced R
      ((surfaceCocone (isRBraiding_braided R) g F).postcompFunctor E).obj i ⟶ (pullback φ).obj τ)
    {Φ : D ⟶ E}
    (ω : letI := braided R; letI := lusztigBalanced R; letI := frobeniusPullbackBraided hq hR
      (σ.postcompFunctor E).obj Φ ⟶ restrict (map_twist_frobeniusPullback hq hR) τ)
    {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra R g}
    (hFr : IsFrobeniusMap R g Fr) (f : 𝟙_ (ClassicalRep G ℂ) ⟶ framedObject G g)
    (f' : 𝟙_ (LocallyFiniteLusztigRep G ℂ q) ⟶ moduliObject R g)
    (hf : f'.hom.1 (1 : ℂ) = toRep R g (Fr (f.1 (1 : ℂ)))) :
    letI := braided R
    letI := lusztigBalanced R
    letI := frobeniusPullbackBraided hq hR
    changeEnd (map_twist_frobeniusPullback hq hR) ω (inclusionEnd α (invariantEnd ℂ _ _ f)) =
      inclusionEnd β (invariantEnd ℂ _ _ f') := by
  let _ := braided R
  let _ := lusztigBalanced R
  let _ := frobeniusPullbackBraided hq hR
  obtain ⟨Φ', ⟨ω'⟩, -⟩ := exists_frobeniusFunctor g F₀ hq hR F
  let e := (ofPattern (AGS.graphPattern g 0)).frontDisc
  have h : Functor.LaxMonoidal.ε (frobeniusPullback hq) ≫ (frobeniusPullback hq).map f ≫
      frobeniusHom ω'.hom e = f' :=
    ObjectProperty.hom_ext _ (LusztigRep.hom_ext (LinearMap.ext_ring
      (((isFrobeniusMap_iff_frobeniusHom ω'.hom e Fr).1 hFr _).symm.trans hf.symm)))
  have h₁ := changeEnd_inclusionEnd (map_twist_frobeniusPullback hq hR)
    (isFactorizationHomology_classicalCocone g F₀) α β ω'.hom ω (invariantEnd ℂ _ _ f)
  have h₂ := changeEnd_invariantEnd (map_twist_frobeniusPullback hq hR) ω'.hom e f
  exact h₁.trans (congrArg (inclusionEnd β) (h₂.trans (congrArg (invariantEnd ℂ _ _) h)))

/-- **The map of the closed surface on invariant functions.**  Let `FrS` be the map of
`ChainFactorization.IsReducedFrobeniusMap`, from the functions on the character variety of the
closed surface to its quantised character variety.  An invariant function `f` on `G ^ (2 g)` has an
image in the moduli algebra whose class is `FrS f`, and the functor that `Fr^*` induces on the
factorisation homology of `M` takes the endomorphism that `f` gives to the one that this image
gives.  Here the quantum representations have the braiding and the twist of `R`, for which
`IsRBraiding R` holds and `Fr^*` is braided and keeps the twists. -/
theorem exists_changeEnd_reducedFrobenius
    [b : BraidedCategory (LocallyFiniteLusztigRep G ℂ q)] (hb : b = braided R)
    [θ : BalancedBraided (LocallyFiniteLusztigRep G ℂ q)] (hθ : θ ≍ lusztigBalanced R)
    [m : (frobeniusPullback hq).Braided] (hm : m ≍ frobeniusPullbackBraided hq hR)
    (hβ : IsRBraiding R) (ht : ∀ V : ClassicalRep G ℂ, (frobeniusPullback hq).map
      (BalancedBraided.twist V).hom = (BalancedBraided.twist ((frobeniusPullback hq).obj V)).hom)
    {F : BraidedCategory.CoendAlgebra (LocallyFiniteLusztigRep G ℂ q)}
    {τ : DiscCocone ℂ (LocallyFiniteLusztigRep G ℂ q) E o}
    {j : modPresentable (Mon.mk (framedObject G g)) ℂ ⟶ D}
    (α : ((classicalCocone g F₀).postcompFunctor D).obj j ⟶ (pullback φ).obj σ)
    {i : modPresentable (Mon.mk (moduliObject R g)) ℂ ⟶ E}
    (β : ((surfaceCocone hβ g F).postcompFunctor E).obj i ⟶ (pullback φ).obj τ) {Φ : D ⟶ E}
    (ω : (σ.postcompFunctor E).obj Φ ⟶ restrict ht τ)
    {FrS : CoordinateRing (ClassicalFunctions G) g →ₐ[ℂ] quantumCharacterVariety R g}
    (hFrS : IsReducedFrobeniusMap R g FrS) (f : 𝟙_ (ClassicalRep G ℂ) ⟶ framedObject G g)
    (hf : RepRing.mk (ClassicalFunctions G) g (f.1 (1 : ℂ)) ∈
      CoordinateRing (ClassicalFunctions G) g) :
    ∃ f' : 𝟙_ (LocallyFiniteLusztigRep G ℂ q) ⟶ moduliObject R g,
      (FrS ⟨_, hf⟩).1 = Submodule.Quotient.mk ((toRep R g).symm (f'.hom.1 (1 : ℂ))) ∧
        changeEnd ht ω (inclusionEnd α (invariantEnd ℂ _ _ f)) =
          inclusionEnd β (invariantEnd ℂ _ _ f') := by
  subst hb
  obtain rfl := eq_of_heq hθ
  obtain rfl := eq_of_heq hm
  obtain ⟨Fr, hFr, h⟩ := hFrS
  obtain ⟨_, ⟨ω'⟩, -⟩ := exists_frobeniusFunctor g F₀ hq hR F
  let e := (ofPattern (AGS.graphPattern g 0)).frontDisc
  let f' := Functor.LaxMonoidal.ε (frobeniusPullback hq) ≫ (frobeniusPullback hq).map f ≫
    frobeniusHom ω'.hom e
  have hf' : f'.hom.1 (1 : ℂ) = toRep R g (Fr (f.1 (1 : ℂ))) :=
    ((isFrobeniusMap_iff_frobeniusHom ω'.hom e Fr).1 hFr _).symm
  exact ⟨f', (h _ hf).trans (congrArg Submodule.Quotient.mk ((toRep R g).symm_apply_eq.2 hf').symm),
    changeEnd_frobenius α β ω hFr f f' hf'⟩

end Frobenius

end FurtherNotions.CoefficientChange

end
