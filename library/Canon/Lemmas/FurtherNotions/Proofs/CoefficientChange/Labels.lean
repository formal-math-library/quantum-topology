/-
Values of discs at the images of their labels under a monoidal functor.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.LabelChange

/-!
# Labels carried along a monoidal functor

A functor `H : A ⥤ B` turns values of families of discs with labels in `B` into values of families
with labels in `A`: a family has the value at the images of its labels.  When `H` is monoidal the
splitting of a disc in two and the forgetting of a disc carry over, by the comparison maps of `H`.
An operation on the values at images and one on the given values are compatible when isomorphisms of
the labels carry one to the other; composites of compatible operations are compatible.

## Main definitions

* `FurtherNotions.CoefficientChange.value`: the values at the images of the labels.
* `FurtherNotions.CoefficientChange.fuse`, `FurtherNotions.CoefficientChange.unit`: their operations.
* `FurtherNotions.CoefficientChange.Compatible`: compatible operations.
-/

open CategoryTheory MonoidalCategory Canon
open Functor.LaxMonoidal
open FactorizationHomology.Bridge.DiscSystem (piMap)

noncomputable section

namespace FurtherNotions.CoefficientChange

universe v u u' vE uE uM

variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v} B]
  {E : Type uE} [Category.{vE} E] {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M}

/-- The values at the images of the labels. -/
abbrev value (H : A ⥤ B) (V : DiscValue B E o) : DiscValue A E o :=
  fun r => V r ⋙ (Functor.whiskeringLeft _ _ E).obj (piMap H r)

variable {H : A ⥤ B} {V : DiscValue B E o} {r s t : ℕ}

/-- An isomorphism of the image of the first entry of a tuple and one of the others. -/
def consIso {a : A} {b : B} (f : H.obj a ≅ b) {T : Fin r → A} {T' : Fin r → B}
    (t : (piMap H r).obj T ≅ T') : (piMap H (r + 1)).obj (Fin.cons a T) ≅ Fin.cons b T' :=
  Pi.isoMk fun i => Fin.cases f (fun j => Pi.isoApp t j) i

/-- An isomorphism of the images of the entries of a tuple, with the entries renumbered. -/
def compIso (τ : Equiv.Perm (Fin r)) {X : Fin r → A} {Y : Fin r → B} (f : (piMap H r).obj X ≅ Y) :
    (piMap H r).obj (X ∘ τ) ≅ Y ∘ τ :=
  Pi.isoMk fun i => Pi.isoApp f (τ i)

section Compatible

variable {e : DiscEmbeddings o r} {e' : DiscEmbeddings o s} {e'' : DiscEmbeddings o t}
  {X : Fin r → A} {X' : Fin s → A} {X'' : Fin t → A} {Y : Fin r → B} {Y' : Fin s → B}
  {Y'' : Fin t → B}

/-- An operation on the values at images and one on the given values which agree through
isomorphisms of the labels. -/
def Compatible (f : (piMap H r).obj X ≅ Y) (f' : (piMap H s).obj X' ≅ Y')
    (α : (value H V).obj e X ≅ (value H V).obj e' X') (β : V.obj e Y ≅ V.obj e' Y') : Prop :=
  α ≪≫ V.mapIso e' f' = V.mapIso e f ≪≫ β

variable {f : (piMap H r).obj X ≅ Y} {f' : (piMap H s).obj X' ≅ Y'}
  {α : (value H V).obj e X ≅ (value H V).obj e' X'} {β : V.obj e Y ≅ V.obj e' Y'}

/-- Composites of compatible operations are compatible. -/
theorem Compatible.trans {f'' : (piMap H t).obj X'' ≅ Y''}
    {α' : (value H V).obj e' X' ≅ (value H V).obj e'' X''} {β' : V.obj e' Y' ≅ V.obj e'' Y''}
    (h : Compatible f f' α β) (h' : Compatible f' f'' α' β') :
    Compatible f f'' (α ≪≫ α') (β ≪≫ β') := by
  unfold Compatible at *
  rw [Iso.trans_assoc, h', ← Iso.trans_assoc, h, Iso.trans_assoc]

/-- Operations compatible with equal ones are equal. -/
theorem Compatible.eq {f'' : (piMap H s).obj X' ≅ Y'}
    {α' : (value H V).obj e X ≅ (value H V).obj e' X'} {β' : V.obj e Y ≅ V.obj e' Y'}
    (h : Compatible f f' α β) (h' : Compatible f f'' α' β') (hf : f' = f'') (hβ : β = β') :
    α = α' := by
  unfold Compatible at *
  subst hf hβ
  exact Iso.ext ((cancel_mono (V.mapIso e' f').hom).1 (congrArg Iso.hom (h.trans h'.symm)))

end Compatible

section Operations

variable {X X' : Fin r → A} {Y Y' : Fin r → B}

/-- Casts along equalities are compatible. -/
theorem compatible_cast {e e' : DiscEmbeddings o r} (he : e = e') (hX : X = X') (hY : Y = Y')
    {f : (piMap H r).obj X ≅ Y} {f' : (piMap H r).obj X' ≅ Y'}
    (h : ∀ i, f.hom i ≫ eqToHom (congrFun hY i) = eqToHom (by subst hX; rfl) ≫ f'.hom i) :
    Compatible f f' ((value H V).cast he hX) (V.cast he hY) := by
  subst he hX hY
  obtain rfl : f = f' := Iso.ext (funext fun i => by simpa using h i)
  exact Iso.ext ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- Isomorphisms of labels with a commutative square are compatible. -/
theorem compatible_mapIso (e : DiscEmbeddings o r) {g : X ≅ X'} {g' : Y ≅ Y'}
    {f : (piMap H r).obj X ≅ Y} {f' : (piMap H r).obj X' ≅ Y'}
    (h : ∀ i, H.map (g.hom i) ≫ f'.hom i = f.hom i ≫ g'.hom i) :
    Compatible f f' ((value H V).mapIso e g) (V.mapIso e g') :=
  Iso.ext <| (((V r).obj ⟨e⟩).map_comp _ _).symm.trans <|
    (congrArg _ (funext h)).trans (((V r).obj ⟨e⟩).map_comp _ _)

/-- Motions of discs are compatible. -/
theorem compatible_transport {e e' : DiscEmbeddings o r} (p : Path e e')
    (f : (piMap H r).obj X ≅ Y) :
    Compatible f f ((value H V).transport p X) (V.transport p Y) :=
  Iso.ext (((V r).map (X := ⟨e⟩) (Y := ⟨e'⟩) (Path.Homotopic.Quotient.mk p)).naturality f.hom).symm

/-- The renumbering of the values at images. -/
def relabel (H : A ⥤ B) {τ : Equiv.Perm (Fin r)}
    (R : FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp ⋙ V r ⋙
      (Functor.whiskeringLeft _ _ E).obj (DiscTuple.relabel B τ) ≅ V r) :
    FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp ⋙ value H V r ⋙
      (Functor.whiskeringLeft _ _ E).obj (DiscTuple.relabel A τ) ≅ value H V r :=
  Functor.isoWhiskerRight R ((Functor.whiskeringLeft _ _ E).obj (piMap H r))

/-- The renumberings are compatible. -/
theorem compatible_relabel {τ : Equiv.Perm (Fin r)}
    (R : FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp ⋙ V r ⋙
      (Functor.whiskeringLeft _ _ E).obj (DiscTuple.relabel B τ) ≅ V r)
    (e : DiscEmbeddings o r) (f : (piMap H r).obj X ≅ Y) :
    Compatible (compIso τ f) f (DiscValue.relabelAt (relabel H R) e X)
      (DiscValue.relabelAt R e Y) :=
  Iso.ext ((R.hom.app ⟨e⟩).naturality f.hom).symm

end Operations

section Monoidal

variable [MonoidalCategory A] [MonoidalCategory B] (H) [H.Monoidal]

/-- The tensor product of the first two images is the image of their tensor product. -/
def mergeIso (r : ℕ) :
    piMap H (r + 2) ⋙ DiscTuple.merge B r ≅ DiscTuple.merge A r ⋙ piMap H (r + 1) :=
  NatIso.ofComponents
    (fun X => Pi.isoMk fun i => Fin.cases (Functor.Monoidal.μIso H (X 0) (X 1))
      (fun j => Iso.refl (H.obj (X j.succ.succ))) i) fun {X Y} f => by
    funext i
    induction i using Fin.cases with
    | zero => exact μ_natural H (f 0) (f 1)
    | succ i => exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The unit is the image of the unit. -/
def addUnitIso (r : ℕ) :
    piMap H r ⋙ DiscTuple.addUnit B r ≅ DiscTuple.addUnit A r ⋙ piMap H (r + 1) :=
  NatIso.ofComponents
    (fun X => Pi.isoMk fun i => Fin.cases (Functor.Monoidal.εIso H)
      (fun j => Iso.refl (H.obj (X j))) i) fun {X Y} f => by
    funext i
    induction i using Fin.cases with
    | zero => exact (Category.id_comp _).trans ((Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) (H.map_id _).symm))
    | succ i => exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The splitting of a disc in two, on the values at images. -/
def fuse (S : ∀ r, FundamentalGroupoid.map (DiscConfiguration.pair r).precomp ⋙ V (r + 2) ≅
      V (r + 1) ⋙ (Functor.whiskeringLeft _ _ E).obj (DiscTuple.merge B r)) (r : ℕ) :
    FundamentalGroupoid.map (DiscConfiguration.pair r).precomp ⋙ value H V (r + 2) ≅
      value H V (r + 1) ⋙ (Functor.whiskeringLeft _ _ E).obj (DiscTuple.merge A r) :=
  Functor.isoWhiskerRight (S r) ((Functor.whiskeringLeft _ _ E).obj (piMap H (r + 2))) ≪≫
    Functor.isoWhiskerLeft (V (r + 1)) ((Functor.whiskeringLeft _ _ E).mapIso (mergeIso H r))

/-- The forgetting of a disc, on the values at images. -/
def unit (U : ∀ r, FundamentalGroupoid.map (DiscConfiguration.drop r).precomp ⋙ V r ≅
      V (r + 1) ⋙ (Functor.whiskeringLeft _ _ E).obj (DiscTuple.addUnit B r)) (r : ℕ) :
    FundamentalGroupoid.map (DiscConfiguration.drop r).precomp ⋙ value H V r ≅
      value H V (r + 1) ⋙ (Functor.whiskeringLeft _ _ E).obj (DiscTuple.addUnit A r) :=
  Functor.isoWhiskerRight (U r) ((Functor.whiskeringLeft _ _ E).obj (piMap H r)) ≪≫
    Functor.isoWhiskerLeft (V (r + 1)) ((Functor.whiskeringLeft _ _ E).mapIso (addUnitIso H r))

variable {H}

/-- The splittings are compatible. -/
theorem compatible_fuse
    (S : ∀ r, FundamentalGroupoid.map (DiscConfiguration.pair r).precomp ⋙ V (r + 2) ≅
      V (r + 1) ⋙ (Functor.whiskeringLeft _ _ E).obj (DiscTuple.merge B r))
    (e : DiscEmbeddings o (r + 1)) {X : Fin (r + 2) → A} {Y : Fin (r + 2) → B}
    {f : (piMap H (r + 2)).obj X ≅ Y}
    {f' : (piMap H (r + 1)).obj ((DiscTuple.merge A r).obj X) ≅ (DiscTuple.merge B r).obj Y}
    (h₀ : μ H (X 0) (X 1) ≫ f'.hom 0 = f.hom 0 ⊗ₘ f.hom 1)
    (h : ∀ i : Fin r, f'.hom i.succ = f.hom i.succ.succ) :
    Compatible f f' (DiscValue.fuseAt (fuse H S) e X) (DiscValue.fuseAt S e Y) := by
  have hf : (mergeIso H r).hom.app X ≫ f'.hom = (DiscTuple.merge B r).map f.hom := by
    funext i
    induction i using Fin.cases with
    | zero => exact h₀
    | succ i => exact (Category.id_comp _).trans (h i)
  refine Iso.ext ((Category.assoc _ _ _).trans (Eq.trans ?_
    (((S r).hom.app ⟨e⟩).naturality f.hom).symm))
  refine congrArg (((S r).hom.app ⟨e⟩).app ((piMap H (r + 2)).obj X) ≫ ·) ?_
  exact (((V (r + 1)).obj ⟨e⟩).map_comp _ _).symm.trans (congrArg _ hf)

/-- The operations that forget a disc are compatible. -/
theorem compatible_unit
    (U : ∀ r, FundamentalGroupoid.map (DiscConfiguration.drop r).precomp ⋙ V r ≅
      V (r + 1) ⋙ (Functor.whiskeringLeft _ _ E).obj (DiscTuple.addUnit B r))
    (e : DiscEmbeddings o (r + 1)) {X : Fin r → A} {Y : Fin r → B} {f : (piMap H r).obj X ≅ Y}
    {f' : (piMap H (r + 1)).obj (Fin.cons (𝟙_ A) X) ≅ Fin.cons (𝟙_ B) Y}
    (h₀ : ε H ≫ f'.hom 0 = 𝟙 (𝟙_ B)) (h : ∀ i : Fin r, f'.hom i.succ = f.hom i) :
    Compatible f f' (DiscValue.unitAt (unit H U) e X) (DiscValue.unitAt U e Y) := by
  have hf : (addUnitIso H r).hom.app X ≫ f'.hom = (DiscTuple.addUnit B r).map f.hom := by
    funext i
    induction i using Fin.cases with
    | zero => exact h₀
    | succ i => exact (Category.id_comp _).trans (h i)
  refine Iso.ext ((Category.assoc _ _ _).trans (Eq.trans ?_
    (((U r).hom.app ⟨e⟩).naturality f.hom).symm))
  refine congrArg (((U r).hom.app ⟨e⟩).app ((piMap H r).obj X) ≫ ·) ?_
  exact (((V (r + 1)).obj ⟨e⟩).map_comp _ _).symm.trans (congrArg _ hf)

end Monoidal

section Cons

variable {a b c d : A} {a' b' c' d' : B} {T : Fin r → A} {T' : Fin r → B} (f : H.obj a ≅ a')
  (g : H.obj b ≅ b') (h : H.obj c ≅ c') (l : H.obj d ≅ d') (t : (piMap H r).obj T ≅ T')

/-- The exchange of the first two labels is compatible. -/
theorem compatible_swapFirst {e e' : DiscEmbeddings o (r + 2)} (he : e = e') :
    Compatible (consIso f (consIso g t)) (compIso (swapFirst r) (consIso g (consIso f t)))
      ((value H V).cast he (DiscTuple.cons_swapFirst a b T))
      (V.cast he (DiscTuple.cons_swapFirst a' b' T')) :=
  compatible_cast _ _ _ (Fin.cases ((Category.comp_id _).trans (Category.id_comp _).symm)
    (Fin.cases ((Category.comp_id _).trans (Category.id_comp _).symm)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))

/-- The exchange of the first and the third label is compatible. -/
theorem compatible_swapOuter {e e' : DiscEmbeddings o (r + 3)} (he : e = e') :
    Compatible (consIso f (consIso g (consIso h t)))
      (compIso (swapOuter r) (consIso h (consIso g (consIso f t))))
      ((value H V).cast he (DiscTuple.cons_swapOuter a b c T))
      (V.cast he (DiscTuple.cons_swapOuter a' b' c' T')) :=
  compatible_cast _ _ _ (Fin.cases ((Category.comp_id _).trans (Category.id_comp _).symm)
    (Fin.cases ((Category.comp_id _).trans (Category.id_comp _).symm)
      (Fin.cases ((Category.comp_id _).trans (Category.id_comp _).symm)
        fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)))

/-- The rotation of the first three labels is compatible. -/
theorem compatible_rotateThree {e e' : DiscEmbeddings o (r + 3)} (he : e = e') :
    Compatible (consIso f (consIso g (consIso h t)))
      (compIso (rotateThree r) (consIso g (consIso h (consIso f t))))
      ((value H V).cast he (DiscTuple.cons_rotateThree a b c T))
      (V.cast he (DiscTuple.cons_rotateThree a' b' c' T')) :=
  compatible_cast _ _ _ (Fin.cases ((Category.comp_id _).trans (Category.id_comp _).symm)
    (Fin.cases ((Category.comp_id _).trans (Category.id_comp _).symm)
      (Fin.cases ((Category.comp_id _).trans (Category.id_comp _).symm)
        fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)))

/-- The reversal of the first four labels is compatible. -/
theorem compatible_reverseFour {e e' : DiscEmbeddings o (r + 4)} (he : e = e') :
    Compatible (consIso f (consIso g (consIso h (consIso l t))))
      (compIso (reverseFour r) (consIso l (consIso h (consIso g (consIso f t)))))
      ((value H V).cast he (DiscTuple.cons_reverseFour a b c d T))
      (V.cast he (DiscTuple.cons_reverseFour a' b' c' d' T')) :=
  compatible_cast _ _ _ (Fin.cases ((Category.comp_id _).trans (Category.id_comp _).symm)
    (Fin.cases ((Category.comp_id _).trans (Category.id_comp _).symm)
      (Fin.cases ((Category.comp_id _).trans (Category.id_comp _).symm)
        (Fin.cases ((Category.comp_id _).trans (Category.id_comp _).symm)
          fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))))

/-- An isomorphism of the first label is compatible. -/
theorem compatible_mapIso_cons (e : DiscEmbeddings o (r + 1)) (u : a ≅ b) (u' : a' ≅ b') :
    Compatible (consIso f t) (consIso ((H.mapIso u).symm ≪≫ f ≪≫ u') t)
      ((value H V).mapIso e (DiscTuple.consIso u T)) (V.mapIso e (DiscTuple.consIso u' T')) :=
  compatible_mapIso e (Fin.cases ((H.mapIso u).hom_inv_id_assoc (f.hom ≫ u'.hom)) fun _ =>
    (congrArg (· ≫ _) (H.map_id _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))

variable [MonoidalCategory A] [MonoidalCategory B] [H.Monoidal]

/-- The splitting of the disc of the first two labels is compatible. -/
theorem compatible_fuse_cons
    (S : ∀ r, FundamentalGroupoid.map (DiscConfiguration.pair r).precomp ⋙ V (r + 2) ≅
      V (r + 1) ⋙ (Functor.whiskeringLeft _ _ E).obj (DiscTuple.merge B r))
    (e : DiscEmbeddings o (r + 1)) :
    Compatible (consIso f (consIso g t))
      (consIso ((Functor.Monoidal.μIso H a b).symm ≪≫ (f ⊗ᵢ g)) t)
      (DiscValue.fuseAt (fuse H S) e (Fin.cons a (Fin.cons b T)))
      (DiscValue.fuseAt S e (Fin.cons a' (Fin.cons b' T'))) :=
  compatible_fuse S e ((Functor.Monoidal.μIso H a b).hom_inv_id_assoc (f.hom ⊗ₘ g.hom))
    fun _ => rfl

/-- The forgetting of a disc with the unit as its label is compatible. -/
theorem compatible_unit_cons
    (U : ∀ r, FundamentalGroupoid.map (DiscConfiguration.drop r).precomp ⋙ V r ≅
      V (r + 1) ⋙ (Functor.whiskeringLeft _ _ E).obj (DiscTuple.addUnit B r))
    (e : DiscEmbeddings o (r + 1)) :
    Compatible t (consIso (Functor.Monoidal.εIso H).symm t)
      (DiscValue.unitAt (unit H U) e T) (DiscValue.unitAt U e T') :=
  compatible_unit U e (Functor.Monoidal.εIso H).hom_inv_id fun _ => rfl

end Cons

end FurtherNotions.CoefficientChange

end
