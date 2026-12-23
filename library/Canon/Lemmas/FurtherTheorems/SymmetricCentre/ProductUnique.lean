/-
Products of monoidal bimodules between semisimple braided categories are unique.
-/
import Canon.Lemmas.BraidedDualizability.ProductSections
import Canon.Lemmas.FurtherTheory.RTDefect.WallEquivalence
import Canon.Lemmas.FurtherTheorems.SymmetricCentre.ProductBimodule
import Canon.Lemmas.TensorCat.CentralBimoduleEquivalent
import Canon.Lemmas.TensorCat.KongZheng.RelativeUnique.HalfBraiding

/-!
# Products of monoidal bimodules are unique

Let `A` and `B` be Deligne products of braided categories `A₁`, `A₂` and `B₁`, `B₂`, let `P` be a
monoidal `A₁`–`B₁`-bimodule and `P'` a monoidal `A₂`–`B₂`-bimodule. Two monoidal `A`–`B`-bimodules
`Q` and `Q'` whose carriers are Deligne products of those of `P` and `P'`, and whose functors to the
centres send `(a ⊠ a', b ⊠ b')` to `φ_P (a, b) ⊠ φ_P' (a', b')`, are equivalent.

* `FurtherTheorems.SymmetricCentre.centralIsoCentre`: an isomorphism in the carrier that respects the
  half-braidings is one in the centre; it is monoidal (`isMonoidal_centralIsoCentre`).
* `FurtherTheorems.SymmetricCentre.pairFunctorTransport`: an equivalence of the carriers that keeps the
  pairs keeps the pairs of central objects.
* `FurtherTheorems.SymmetricCentre.exists_iso_of_prod_iso`: braided functors of two variables that
  agree on pairs of pairs agree.
* `FurtherTheorems.SymmetricCentre.isEquivalent_of_pairCentral_iso`: the conclusion.
-/

noncomputable section

namespace FurtherTheorems.SymmetricCentre

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Functor.LaxMonoidal
  Functor.OplaxMonoidal FurtherTheory.RTDefect BraidedDualizability
  BraidedDualizability.ProductExtension

open CentreMonoidality (halfBraiding_pairFunctor centreIso)
open FurtherNotions.MugerFibre (centreAlong)

universe w v u

attribute [local instance] exchangeMonoidal PrTensor.sectLMonoidal PrTensor.sectRMonoidal
  prodFstMonoidal prodSndMonoidal

section Pair

variable {A₁ A₂ A B₁ B₂ B P₁ P₂ P : Type*} [Category* A₁] [MonoidalCategory A₁] [Category* A₂]
  [MonoidalCategory A₂] [Category* A] [MonoidalCategory A] [Category* B₁] [MonoidalCategory B₁]
  [Category* B₂] [MonoidalCategory B₂] [Category* B] [MonoidalCategory B] [Category* P₁]
  [MonoidalCategory P₁] [Category* P₂] [MonoidalCategory P₂] [Category* P] [MonoidalCategory P]
  {S : A₁ × A₂ ⥤ A} [S.Monoidal] {T : B₁ × B₂ ⥤ B} [T.Monoidal] {W : P₁ × P₂ ⥤ P} [W.Monoidal]
  {F₁ : A₁ × B₁ ⥤ P₁} [F₁.Monoidal] {F₂ : A₂ × B₂ ⥤ P₂} [F₂.Monoidal] {F : A × B ⥤ P} [F.Monoidal]
  (θ : F₁.prod F₂ ⋙ W ⟶
    ((CategoryTheory.Prod.fst A₁ B₁).prod (CategoryTheory.Prod.fst A₂ B₂) ⋙ S).prod'
      ((CategoryTheory.Prod.snd A₁ B₁).prod (CategoryTheory.Prod.snd A₂ B₂) ⋙ T) ⋙ F)
  [NatTrans.IsMonoidal θ]

/-- A monoidal transformation of functors of two pairs of variables is compatible with the units. -/
theorem ε_comp_of_isMonoidal :
    ε W ≫ W.map (Prod.mkHom (ε F₁) (ε F₂)) ≫ θ.app (𝟙_ _) =
      ε F ≫ F.map (Prod.mkHom (ε S) (ε T)) := by
  let L := (CategoryTheory.Prod.fst A₁ B₁).prod (CategoryTheory.Prod.fst A₂ B₂) ⋙ S
  let R := (CategoryTheory.Prod.snd A₁ B₁).prod (CategoryTheory.Prod.snd A₂ B₂) ⋙ T
  refine (Category.assoc _ _ _).symm.trans ((NatTrans.IsMonoidal.unit (τ := θ)).trans
    (congrArg (fun t => ε F ≫ F.map t) (Prod.ext ?_ ?_)))
  · exact (Functor.prod'_ε_fst L R).trans
      ((congrArg (fun t => ε S ≫ t) (S.map_id _)).trans (Category.comp_id _))
  · exact (Functor.prod'_ε_snd L R).trans
      ((congrArg (fun t => ε T ≫ t) (T.map_id _)).trans (Category.comp_id _))

/-- A monoidal transformation of functors of two pairs of variables is compatible with the
tensorators. -/
theorem μ_comp_of_isMonoidal (p p' : A₁ × B₁) (q q' : A₂ × B₂) :
    μ W (F₁.obj p, F₂.obj q) (F₁.obj p', F₂.obj q') ≫
        W.map (Prod.mkHom (μ F₁ p p') (μ F₂ q q')) ≫ θ.app (p ⊗ p', q ⊗ q') =
      (θ.app (p, q) ⊗ₘ θ.app (p', q')) ≫
        μ F (S.obj (p.1, q.1), T.obj (p.2, q.2)) (S.obj (p'.1, q'.1), T.obj (p'.2, q'.2)) ≫
          F.map (Prod.mkHom (μ S (p.1, q.1) (p'.1, q'.1)) (μ T (p.2, q.2) (p'.2, q'.2))) := by
  let L := (CategoryTheory.Prod.fst A₁ B₁).prod (CategoryTheory.Prod.fst A₂ B₂) ⋙ S
  let R := (CategoryTheory.Prod.snd A₁ B₁).prod (CategoryTheory.Prod.snd A₂ B₂) ⋙ T
  refine (Category.assoc _ _ _).symm.trans
    ((NatTrans.IsMonoidal.tensor (τ := θ) (p, q) (p', q')).trans
      (congrArg (fun t => _ ≫ μ F _ _ ≫ F.map t) (Prod.ext ?_ ?_)))
  · exact (Functor.prod'_μ_fst L R (p, q) (p', q')).trans
      ((congrArg (fun t => μ S (p.1, q.1) (p'.1, q'.1) ≫ t) (S.map_id _)).trans
        (Category.comp_id _))
  · exact (Functor.prod'_μ_snd L R (p, q) (p', q')).trans
      ((congrArg (fun t => μ T (p.2, q.2) (p'.2, q'.2) ≫ t) (T.map_id _)).trans
        (Category.comp_id _))

end Pair

section Central

variable {k : Type w} [Field k]
  {A₁ : Type u} [Category.{v} A₁] [Preadditive A₁] [Linear k A₁] [MonoidalCategory A₁]
  [BraidedCategory A₁]
  {A₂ : Type u} [Category.{v} A₂] [Preadditive A₂] [Linear k A₂] [MonoidalCategory A₂]
  [BraidedCategory A₂]
  {B₁ : Type u} [Category.{v} B₁] [Preadditive B₁] [Linear k B₁] [MonoidalCategory B₁]
  [BraidedCategory B₁]
  {B₂ : Type u} [Category.{v} B₂] [Preadditive B₂] [Linear k B₂] [MonoidalCategory B₂]
  [BraidedCategory B₂]
  {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [BraidedCategory A]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B]
  {S : A₁ × A₂ ⥤ A} {T : B₁ × B₂ ⥤ B}
  {P : CentralBimodule.{w, v, u} k A₁ B₁} {P' : CentralBimodule.{w, v, u} k A₂ B₂}
  {Q : CentralBimodule.{w, v, u} k A B} {U : P.carrier × P'.carrier ⥤ Q.carrier} [U.Monoidal]
  (hU : IsDeligneProduct k U)
  (θ : (P.functor ⋙ DrinfeldCenter.forget P.carrier).prod
      (P'.functor ⋙ DrinfeldCenter.forget P'.carrier) ⋙ U ≅
    ((CategoryTheory.Prod.fst A₁ B₁).prod (CategoryTheory.Prod.fst A₂ B₂) ⋙ S).prod'
        ((CategoryTheory.Prod.snd A₁ B₁).prod (CategoryTheory.Prod.snd A₂ B₂) ⋙ T) ⋙
      Q.functor ⋙ DrinfeldCenter.forget Q.carrier)
  (h : ∀ (p : A₁ × B₁) (p' : A₂ × B₂) (x : P.carrier) (x' : P'.carrier),
    θ.hom.app (p, p') ▷ U.obj (x, x') ≫
        (DrinfeldCenter.halfBraiding
          (Q.functor.obj (S.obj (p.1, p'.1), T.obj (p.2, p'.2))) (U.obj (x, x'))).hom =
      μ U ((DrinfeldCenter.forget P.carrier).obj (P.functor.obj p),
          (DrinfeldCenter.forget P'.carrier).obj (P'.functor.obj p')) (x, x') ≫
        U.map (Prod.mkHom (DrinfeldCenter.halfBraiding (P.functor.obj p) x).hom
          (DrinfeldCenter.halfBraiding (P'.functor.obj p') x').hom) ≫
          δ U (x, x') ((DrinfeldCenter.forget P.carrier).obj (P.functor.obj p),
            (DrinfeldCenter.forget P'.carrier).obj (P'.functor.obj p')) ≫
            U.obj (x, x') ◁ θ.hom.app (p, p'))

/-- The isomorphism of a product of bimodules, in the centre. -/
def centralIsoCentre : pairCentral hU ≅ S.prod T ⋙ Q.functor :=
  NatIso.ofComponents
    (fun q => centreIso (θ.app ((q.1.1, q.2.1), (q.1.2, q.2.2)))
      (DrinfeldCenter.comm_of_forall_obj hU fun p => by
        refine (h (q.1.1, q.2.1) (q.1.2, q.2.2) p.1 p.2).trans ?_
        rw [← Category.assoc, ← Category.assoc, Category.assoc (μ U _ _)]
        exact congrArg (· ≫ _) (halfBraiding_pairFunctor hU (P.functor.obj (q.1.1, q.2.1))
          (P'.functor.obj (q.1.2, q.2.2)) rfl rfl).symm))
    fun {q q'} f => DrinfeldCenter.hom_ext
      (θ.hom.naturality (X := ((q.1.1, q.2.1), (q.1.2, q.2.2)))
        (Y := ((q'.1.1, q'.2.1), (q'.1.2, q'.2.2)))
        (Prod.mkHom (Prod.mkHom f.1.1 f.2.1) (Prod.mkHom f.1.2 f.2.2)))

/-- It is monoidal. -/
theorem isMonoidal_centralIsoCentre [S.Monoidal] [T.Monoidal] [NatTrans.IsMonoidal θ.hom] :
    NatTrans.IsMonoidal (centralIsoCentre hU θ h).hom where
  unit := DrinfeldCenter.hom_ext <| by
    have h₁ : (DrinfeldCenter.forget Q.carrier).map (ε (pairCentral hU)) =
        ε U ≫ U.map (Prod.mkHom (ε (P.functor ⋙ DrinfeldCenter.forget P.carrier))
          (ε (P'.functor ⋙ DrinfeldCenter.forget P'.carrier))) :=
      (congrArg (DrinfeldCenter.forget Q.carrier).map
        (ε_exchange_comp P.functor P'.functor (DrinfeldCenter.pairFunctor hU))).trans
          (congrArg (fun t => ε U ≫ U.map t)
            (Prod.ext (Category.id_comp _).symm (Category.id_comp _).symm))
    refine (congrArg (fun t => t ≫ θ.hom.app (𝟙_ _)) h₁).trans
      ((Category.assoc _ _ _).trans ((ε_comp_of_isMonoidal θ.hom).trans ?_))
    exact congrArg (fun t => t ≫ _) (Category.id_comp _)
  tensor q q' := DrinfeldCenter.hom_ext <| by
    have h₁ : (DrinfeldCenter.forget Q.carrier).map (μ (pairCentral hU) q q') =
        μ U _ _ ≫ U.map (Prod.mkHom
          (μ (P.functor ⋙ DrinfeldCenter.forget P.carrier) (q.1.1, q.2.1) (q'.1.1, q'.2.1))
          (μ (P'.functor ⋙ DrinfeldCenter.forget P'.carrier) (q.1.2, q.2.2) (q'.1.2, q'.2.2))) :=
      (congrArg (DrinfeldCenter.forget Q.carrier).map
        (μ_exchange_comp P.functor P'.functor (DrinfeldCenter.pairFunctor hU) q q')).trans
          (congrArg (fun t => μ U _ _ ≫ U.map t)
            (Prod.ext (Category.id_comp _).symm (Category.id_comp _).symm))
    refine (congrArg (fun t => t ≫ θ.hom.app _) h₁).trans
      ((Category.assoc _ _ _).trans ((μ_comp_of_isMonoidal θ.hom _ _ _ _).trans ?_))
    exact congrArg (fun t => _ ≫ t ≫ _) (Category.id_comp _)

end Central

section Transport

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {V : Type u} [Category.{v} V] [Preadditive V] [Linear k V] [MonoidalCategory V]
  [MonoidalPreadditive V]
  {V' : Type u} [Category.{v} V'] [Preadditive V'] [Linear k V'] [MonoidalCategory V']
  [MonoidalPreadditive V'] {U : C × D ⥤ V} [U.Monoidal] {U' : C × D ⥤ V'} [U'.Monoidal]
  (hU : IsDeligneProduct k U) (hU' : IsDeligneProduct k U') (e : V ≌ V') [e.functor.Monoidal]
  (E : U ⋙ e.functor ≅ U') [NatTrans.IsMonoidal E.hom]

/-- The half-braiding of a pair of central objects at a pair, with an identity on either side. -/
theorem id_whiskerRight_halfBraiding_pairFunctor (X : DrinfeldCenter C × DrinfeldCenter D)
    (p : C × D) :
    𝟙 _ ▷ U.obj p ≫
        (DrinfeldCenter.halfBraiding ((DrinfeldCenter.pairFunctor hU).obj X) (U.obj p)).hom =
      μ U ((DrinfeldCenter.forget C).obj X.1, (DrinfeldCenter.forget D).obj X.2) p ≫
        U.map (Prod.mkHom (DrinfeldCenter.halfBraiding X.1 p.1).hom
          (DrinfeldCenter.halfBraiding X.2 p.2).hom) ≫
          δ U p ((DrinfeldCenter.forget C).obj X.1, (DrinfeldCenter.forget D).obj X.2) ≫
            U.obj p ◁ 𝟙 _ := by
  rw [id_whiskerRight, whiskerLeft_id, Category.comp_id]
  exact (Category.id_comp _).trans (halfBraiding_pairFunctor hU X.1 X.2 rfl rfl)

/-- An equivalence of Deligne products keeps the pairs of central objects. -/
def pairFunctorTransport :
    DrinfeldCenter.pairFunctor hU ⋙ centreAlong e ≅ DrinfeldCenter.pairFunctor hU' :=
  NatIso.ofComponents
    (fun X => centreIso
      (E.app ((DrinfeldCenter.forget C).obj X.1, (DrinfeldCenter.forget D).obj X.2))
      (DrinfeldCenter.comm_of_forall_obj (hU'.of_natIso E.symm) fun p => by
        let q := ((DrinfeldCenter.forget C).obj X.1, (DrinfeldCenter.forget D).obj X.2)
        have h := MonoidalDescent.map_halfBraiding E (Iso.refl (U.obj q)) (𝟙 (U'.obj q)) _ _ _ _
          (id_whiskerRight_halfBraiding_pairFunctor hU X p)
          (id_whiskerRight_halfBraiding_pairFunctor hU' X p)
          (DrinfeldCenter.halfBraiding_naturality ((DrinfeldCenter.pairFunctor hU').obj X)
            (E.hom.app p))
        have hid : e.functor.map (Iso.refl (U.obj q)).inv ≫ E.hom.app q ≫ 𝟙 (U'.obj q) =
            E.hom.app q := by simp
        rw [hid] at h
        refine h.trans (Eq.trans ?_ (congrArg (· ≫ _) (CenterTransport.pushIso_functor_obj e
          ((DrinfeldCenter.pairFunctor hU).obj X).2 (U.obj p)).symm))
        exact ((Category.assoc _ _ _).trans
          (congrArg (fun t => _ ≫ t) (Category.assoc _ _ _))).symm))
    fun {X Y} f => DrinfeldCenter.hom_ext (E.hom.naturality
      (Prod.mkHom ((DrinfeldCenter.forget C).map f.1) ((DrinfeldCenter.forget D).map f.2)))

/-- This isomorphism is monoidal. -/
theorem isMonoidal_pairFunctorTransport :
    NatTrans.IsMonoidal (pairFunctorTransport hU hU' e E).hom where
  unit := DrinfeldCenter.hom_ext (NatTrans.IsMonoidal.unit (τ := E.hom))
  tensor X Y := DrinfeldCenter.hom_ext (NatTrans.IsMonoidal.tensor (τ := E.hom)
    ((DrinfeldCenter.forget C).obj X.1, (DrinfeldCenter.forget D).obj X.2)
    ((DrinfeldCenter.forget C).obj Y.1, (DrinfeldCenter.forget D).obj Y.2))

end Transport

section Sections

/-- Two braided functors of two variables with monoidally isomorphic sections are monoidally
isomorphic. -/
theorem exists_iso_of_sections {C D E : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [Category* D] [MonoidalCategory D] [BraidedCategory D] [Category* E]
    [MonoidalCategory E] [BraidedCategory E] {H H' : C × D ⥤ E} [H.Monoidal] [H'.Monoidal]
    (hH : IsProdBraided H) (hH' : IsProdBraided H')
    (a : Prod.sectL C (𝟙_ D) ⋙ H ≅ Prod.sectL C (𝟙_ D) ⋙ H') [NatTrans.IsMonoidal a.hom]
    (b : Prod.sectR (𝟙_ C) D ⋙ H ≅ Prod.sectR (𝟙_ C) D ⋙ H') [NatTrans.IsMonoidal b.hom] :
    ∃ ψ : H ≅ H', NatTrans.IsMonoidal ψ.hom := by
  have := PrTensorLemmas.isMonoidal_prodSectIso H rfl (fun _ _ => rfl) rfl (fun _ _ => rfl) hH
  have := PrTensorLemmas.isMonoidal_prodSectIso H' rfl (fun _ _ => rfl) rfl (fun _ _ => rfl) hH'
  have : NatTrans.IsMonoidal (NatTrans.prod a.hom b.hom) :=
    { unit := Prod.hom_ext (NatTrans.IsMonoidal.unit (τ := a.hom))
        (NatTrans.IsMonoidal.unit (τ := b.hom))
      tensor := fun x y => Prod.hom_ext (NatTrans.IsMonoidal.tensor (τ := a.hom) x.1 y.1)
        (NatTrans.IsMonoidal.tensor (τ := b.hom) x.2 y.2) }
  have : NatTrans.IsMonoidal (Functor.isoWhiskerRight (NatIso.prod a b) (tensor E)).hom :=
    inferInstanceAs (NatTrans.IsMonoidal
      (Functor.whiskerRight (NatTrans.prod a.hom b.hom) (tensor E)))
  refine ⟨(PrTensorLemmas.prodSectIso H).symm ≪≫
    Functor.isoWhiskerRight (NatIso.prod a b) (tensor E) ≪≫ PrTensorLemmas.prodSectIso H', ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom]
  infer_instance

/-- A braided functor after a braided functor of two variables is one. -/
theorem isProdBraided_comp_braided {C D E E' : Type*} [Category* C] [MonoidalCategory C]
    [bC : BraidedCategory C] [Category* D] [MonoidalCategory D] [BraidedCategory D] [Category* E]
    [MonoidalCategory E] [BraidedCategory E] [Category* E'] [MonoidalCategory E']
    [BraidedCategory E'] {T : C × D ⥤ E} [T.Monoidal] (hT : IsProdBraided T) (G : E ⥤ E')
    [G.Braided] : IsProdBraided (T ⋙ G) := by
  intro x x' y y'
  simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_map, Category.assoc, ← G.map_comp,
    hT x x' y y']
  rw [G.map_comp, Functor.LaxBraided.braided_assoc]
  rfl

/-- When `F' ⋙ G'` and `F ⋙ G` are isomorphic, functors that agree after `G'` agree after
`F ⋙ G`. -/
theorem exists_iso_of_iso_comp {X Y W Z : Type*} [Category* X] [MonoidalCategory X] [Category* Y]
    [MonoidalCategory Y] [Category* W] [MonoidalCategory W] [Category* Z] [MonoidalCategory Z]
    {V : Type*} [Category* V] [MonoidalCategory V]
    {F : X ⥤ Y} [F.Monoidal] {G : Y ⥤ W} [G.Monoidal] {F' : X ⥤ V} [F'.Monoidal] {G' : V ⥤ W}
    [G'.Monoidal] {H H' : W ⥤ Z} [H.Monoidal] [H'.Monoidal] (σ : F' ⋙ G' ≅ F ⋙ G)
    [NatTrans.IsMonoidal σ.hom] (ξ : G' ⋙ H ≅ G' ⋙ H') [NatTrans.IsMonoidal ξ.hom] :
    ∃ a : F ⋙ G ⋙ H ≅ F ⋙ G ⋙ H', NatTrans.IsMonoidal a.hom := by
  refine ⟨(Functor.associator F G H).symm ≪≫ (Functor.isoWhiskerRight σ H).symm ≪≫
    Functor.associator F' G' H ≪≫ Functor.isoWhiskerLeft F' ξ ≪≫
      (Functor.associator F' G' H').symm ≪≫ Functor.isoWhiskerRight σ H' ≪≫
        Functor.associator F G H', ?_⟩
  have h₁ : NatTrans.IsMonoidal (Functor.isoWhiskerRight σ H).hom :=
    inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerRight σ.hom H))
  have h₂ : NatTrans.IsMonoidal (Functor.isoWhiskerRight σ H').hom :=
    inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerRight σ.hom H'))
  have h₃ : NatTrans.IsMonoidal (Functor.isoWhiskerLeft F' ξ).hom :=
    inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerLeft F' ξ.hom))
  simp only [Iso.trans_hom, Iso.symm_hom]
  infer_instance

end Sections

section Extension

variable {k : Type w} [Field k]
  {A₁ : Type u} [Category.{v} A₁] [Preadditive A₁] [Linear k A₁] [MonoidalCategory A₁]
  {A₂ : Type u} [Category.{v} A₂] [Preadditive A₂] [Linear k A₂] [MonoidalCategory A₂]
  {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [bA : BraidedCategory A]
  {B₁ : Type u} [Category.{v} B₁] [Preadditive B₁] [Linear k B₁] [MonoidalCategory B₁]
  {B₂ : Type u} [Category.{v} B₂] [Preadditive B₂] [Linear k B₂] [MonoidalCategory B₂]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B]
  {Z : Type*} [Category.{v} Z] [Preadditive Z] [Linear k Z] [MonoidalCategory Z]
  [MonoidalPreadditive Z] [BraidedCategory Z]
  {S : A₁ × A₂ ⥤ A} [S.Monoidal] {T : B₁ × B₂ ⥤ B} [T.Monoidal]

/-- Braided functors of two variables that agree on two Deligne products are isomorphic. -/
theorem exists_iso_of_prod_iso (hS : IsDeligneProduct k S) (hT : IsDeligneProduct k T)
    {H H' : A × B ⥤ Z} [H.Monoidal] [H'.Monoidal] (bH : IsProdBraided H) (bH' : IsProdBraided H')
    [(Prod.sectL A (𝟙_ B) ⋙ H).Additive] [(Prod.sectL A (𝟙_ B) ⋙ H).Linear k]
    [(Prod.sectL A (𝟙_ B) ⋙ H').Additive] [(Prod.sectL A (𝟙_ B) ⋙ H').Linear k]
    [(Prod.sectR (𝟙_ A) B ⋙ H).Additive] [(Prod.sectR (𝟙_ A) B ⋙ H).Linear k]
    [(Prod.sectR (𝟙_ A) B ⋙ H').Additive] [(Prod.sectR (𝟙_ A) B ⋙ H').Linear k]
    (ξ : S.prod T ⋙ H ≅ S.prod T ⋙ H') [NatTrans.IsMonoidal ξ.hom] :
    ∃ ψ : H ≅ H', NatTrans.IsMonoidal ψ.hom := by
  obtain ⟨a, _⟩ := exists_iso_of_iso_comp (sectLProdIso S T) ξ
  obtain ⟨b, _⟩ := exists_iso_of_iso_comp (sectRProdIso S T) ξ
  have : NatTrans.IsMonoidal (Iso.refl (S ⋙ Prod.sectL A (𝟙_ B) ⋙ H')).hom :=
    inferInstanceAs (NatTrans.IsMonoidal (𝟙 _))
  have : NatTrans.IsMonoidal (Iso.refl (T ⋙ Prod.sectR (𝟙_ A) B ⋙ H')).hom :=
    inferInstanceAs (NatTrans.IsMonoidal (𝟙 _))
  obtain ⟨φ, hφ, -⟩ := exists_unique_extension_iso hS a (Iso.refl _)
  obtain ⟨φ', hφ', -⟩ := exists_unique_extension_iso hT b (Iso.refl _)
  exact exists_iso_of_sections bH bH' φ φ'

end Extension

section Unique

variable {k : Type w} [Field k]
  {A₁ : Type u} [Category.{v} A₁] [Preadditive A₁] [Linear k A₁] [MonoidalCategory A₁]
  [BraidedCategory A₁]
  {A₂ : Type u} [Category.{v} A₂] [Preadditive A₂] [Linear k A₂] [MonoidalCategory A₂]
  [BraidedCategory A₂]
  {B₁ : Type u} [Category.{v} B₁] [Preadditive B₁] [Linear k B₁] [MonoidalCategory B₁]
  [BraidedCategory B₁]
  {B₂ : Type u} [Category.{v} B₂] [Preadditive B₂] [Linear k B₂] [MonoidalCategory B₂]
  [BraidedCategory B₂]
  {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [BraidedCategory A]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B]
  {S : A₁ × A₂ ⥤ A} [S.Monoidal] {T : B₁ × B₂ ⥤ B} [T.Monoidal]
  {P : CentralBimodule.{w, v, u} k A₁ B₁} {P' : CentralBimodule.{w, v, u} k A₂ B₂}
  {Q Q' : CentralBimodule.{w, v, u} k A B} {U : P.carrier × P'.carrier ⥤ Q.carrier} [U.Monoidal]
  {U' : P.carrier × P'.carrier ⥤ Q'.carrier} [U'.Monoidal]

/-- The functors to the centres of two products agree up to the equivalence of the carriers. -/
theorem exists_iso_pairCentral (hU : IsDeligneProduct k U) (hU' : IsDeligneProduct k U')
    (e : Q.carrier ≌ Q'.carrier) [e.functor.Monoidal] (E : U ⋙ e.functor ≅ U')
    [NatTrans.IsMonoidal E.hom] (α : pairCentral hU ≅ S.prod T ⋙ Q.functor)
    [NatTrans.IsMonoidal α.hom] (α' : pairCentral hU' ≅ S.prod T ⋙ Q'.functor)
    [NatTrans.IsMonoidal α'.hom] :
    ∃ ξ : S.prod T ⋙ Q.functor ⋙ centreAlong e ≅ S.prod T ⋙ Q'.functor,
      NatTrans.IsMonoidal ξ.hom := by
  let X := exchange A₁ A₂ B₁ B₂ ⋙ P.functor.prod P'.functor
  have h₀ := isMonoidal_pairFunctorTransport hU hU' e E
  have h₁ : NatTrans.IsMonoidal (Functor.isoWhiskerRight α (centreAlong e)).hom :=
    inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerRight α.hom (centreAlong e)))
  have h₂ : NatTrans.IsMonoidal (Functor.isoWhiskerLeft X (pairFunctorTransport hU hU' e E)).hom :=
    inferInstanceAs (NatTrans.IsMonoidal
      (Functor.whiskerLeft X (pairFunctorTransport hU hU' e E).hom))
  let γ : X ⋙ DrinfeldCenter.pairFunctor hU ≅ pairCentral hU := Functor.associator _ _ _
  let γ' : X ⋙ DrinfeldCenter.pairFunctor hU' ≅ pairCentral hU' := Functor.associator _ _ _
  have h₃ : NatTrans.IsMonoidal γ.hom := inferInstanceAs (NatTrans.IsMonoidal
    (Functor.associator (exchange A₁ A₂ B₁ B₂) (P.functor.prod P'.functor)
      (DrinfeldCenter.pairFunctor hU)).hom)
  have h₄ : NatTrans.IsMonoidal γ'.hom := inferInstanceAs (NatTrans.IsMonoidal
    (Functor.associator (exchange A₁ A₂ B₁ B₂) (P.functor.prod P'.functor)
      (DrinfeldCenter.pairFunctor hU')).hom)
  have h₅ : NatTrans.IsMonoidal (Functor.isoWhiskerRight γ (centreAlong e)).hom :=
    inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerRight γ.hom (centreAlong e)))
  refine ⟨(Functor.associator (S.prod T) Q.functor (centreAlong e)).symm ≪≫
    (Functor.isoWhiskerRight α (centreAlong e)).symm ≪≫
      (Functor.isoWhiskerRight γ (centreAlong e)).symm ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft X (pairFunctorTransport hU hU' e E) ≪≫ γ' ≪≫ α', ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom]
  infer_instance

/-- The functor between the centres is additive. -/
theorem additive_centreAlong (e : Q.carrier ≌ Q'.carrier) [e.functor.Monoidal]
    [e.functor.Additive] : (centreAlong e).Additive where
  map_add := DrinfeldCenter.hom_ext (e.functor.map_add)

/-- The functor between the centres is linear. -/
theorem linear_centreAlong (e : Q.carrier ≌ Q'.carrier) [e.functor.Monoidal]
    [e.functor.Additive] [e.functor.Linear k] : (centreAlong e).Linear k where
  map_smul f r := DrinfeldCenter.hom_ext (e.functor.map_smul r
    ((DrinfeldCenter.forget Q.carrier).map f))

/-- Products of bimodules whose carriers correspond under an equivalence that keeps the pairs are
equivalent. -/
theorem isEquivalent_of_equivalence (hS : IsDeligneProduct k S) (hT : IsDeligneProduct k T)
    (hU : IsDeligneProduct k U) (hU' : IsDeligneProduct k U')
    (e : Q.carrier ≌ Q'.carrier) [hM : e.functor.Monoidal] [hA : e.functor.Additive]
    [hL : e.functor.Linear k] (E : U ⋙ e.functor ≅ U') [hE : NatTrans.IsMonoidal E.hom]
    (α : pairCentral hU ≅ S.prod T ⋙ Q.functor) [NatTrans.IsMonoidal α.hom]
    (α' : pairCentral hU' ≅ S.prod T ⋙ Q'.functor) [NatTrans.IsMonoidal α'.hom] :
    Q.IsEquivalent Q' := by
  obtain ⟨ξ, hξ⟩ := exists_iso_pairCentral hU hU' e E α α'
  have := additive_centreAlong e
  have := linear_centreAlong e
  have := Q.additive_left (𝟙_ B)
  have := Q.linear_left (𝟙_ B)
  have := Q.additive_right (𝟙_ A)
  have := Q.linear_right (𝟙_ A)
  have := Q'.additive_left (𝟙_ B)
  have := Q'.linear_left (𝟙_ B)
  have := Q'.additive_right (𝟙_ A)
  have := Q'.linear_right (𝟙_ A)
  have : (Prod.sectL A (𝟙_ B) ⋙ Q.functor ⋙ centreAlong e).Additive :=
    inferInstanceAs ((Prod.sectL A (𝟙_ B) ⋙ Q.functor) ⋙ centreAlong e).Additive
  have : (Prod.sectL A (𝟙_ B) ⋙ Q.functor ⋙ centreAlong e).Linear k :=
    inferInstanceAs (((Prod.sectL A (𝟙_ B) ⋙ Q.functor) ⋙ centreAlong e).Linear k)
  have : (Prod.sectR (𝟙_ A) B ⋙ Q.functor ⋙ centreAlong e).Additive :=
    inferInstanceAs ((Prod.sectR (𝟙_ A) B ⋙ Q.functor) ⋙ centreAlong e).Additive
  have : (Prod.sectR (𝟙_ A) B ⋙ Q.functor ⋙ centreAlong e).Linear k :=
    inferInstanceAs (((Prod.sectR (𝟙_ A) B ⋙ Q.functor) ⋙ centreAlong e).Linear k)
  obtain ⟨ψ, hψ⟩ := exists_iso_of_prod_iso (bA := reverseBraiding A) hS hT
    (H := Q.functor ⋙ centreAlong e) (H' := Q'.functor)
    (isProdBraided_comp_braided (bC := reverseBraiding A) Q.isProdBraided (centreAlong e))
    Q'.isProdBraided ξ
  exact CentralBimodule.isEquivalent_iff.2 ⟨e, inferInstance, ⟨inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance⟩, ψ, inferInstance⟩

/-- Products of bimodules are unique. -/
theorem isEquivalent_of_pairCentral_iso (hS : IsDeligneProduct k S) (hT : IsDeligneProduct k T)
    (hU : IsDeligneProduct k U) (hU' : IsDeligneProduct k U')
    (α : pairCentral hU ≅ S.prod T ⋙ Q.functor) [NatTrans.IsMonoidal α.hom]
    (α' : pairCentral hU' ≅ S.prod T ⋙ Q'.functor) [NatTrans.IsMonoidal α'.hom] :
    Q.IsEquivalent Q' := by
  have := hU'.hasFiniteBiproducts
  have bU' : IsBilinear k U' := fun X X' Y Y' =>
    (hU'.exists_homEquiv X X' Y Y').imp' LinearEquiv.toLinearMap fun _ he => he
  obtain ⟨G, hM, hA, hL, E, hE⟩ := exists_monoidal_extension hU bU'
  have := isEquivalence_of_pairing_iso hU hU' G E
  exact isEquivalent_of_equivalence hS hT hU hU' G.asEquivalence (hM := hM) (hA := hA) (hL := hL) E
    (hE := hE) α α'

end Unique

end FurtherTheorems.SymmetricCentre
