import Canon.FurtherTheory.OblomkovRozansky.KnorrerFunctor
import Canon.Lemmas.FurtherNotions.KnorrerPush.Projection

/-!
# The Knörrer functor by extensions and lifts

A factorization on `𝒳_2` with a universal projection to `π_y^* E` is the value of the Knörrer
functor at `E`, and the functor takes a map to any lift of its pullback.  So the functor is the one
whose values are the extensions and whose maps are the lifts.

## Main definitions

* `FurtherNotions.KnorrerPush.knorrerIso`: the isomorphism of the extension with the value.
* `FurtherNotions.KnorrerPush.IsLiftFunctor`: the values of a functor are extensions, its maps lifts.

## Main results

* `FurtherNotions.KnorrerPush.knorrerIso_naturality`: the maps are the lifts.
* `FurtherNotions.KnorrerPush.exists_isLiftFunctor`: the functor of the extensions and lifts.
* `FurtherNotions.KnorrerPush.IsLiftFunctor.nonempty_iso`: it is the Knörrer functor.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open FurtherTheory

namespace FurtherNotions.KnorrerPush

section

variable {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
  {P P' : C} {Y Y' : D} {c : L.obj P ⟶ Y} {c' : L.obj P' ⟶ Y'}
  (hc : ∀ X, Function.Bijective fun f : X ⟶ P => L.map f ≫ c)
  (hc' : ∀ X, Function.Bijective fun f : X ⟶ P' => L.map f ≫ c')

/-- An object with a universal map to `Y` is the value of the right adjoint at `Y`. -/
def universalIso : P ≅ R.obj Y :=
  have : IsIso (adj.homEquiv P Y c) := isIso_of_yoneda_map_bijective _ fun X =>
    (congrArg Function.Bijective (funext fun f => adj.homEquiv_naturality_left f c)).mp
      ((adj.homEquiv X Y).bijective.comp (hc X))
  asIso (adj.homEquiv P Y c)

/-- This isomorphism carries the counit to the universal map. -/
theorem map_universalIso_hom_comp : L.map (universalIso adj hc).hom ≫ adj.counit.app Y = c :=
  (adj.homEquiv_counit _ _ _).symm.trans ((adj.homEquiv P Y).symm_apply_apply c)

variable {hc hc'} in
/-- The right adjoint takes a map to any lift of it. -/
theorem universalIso_naturality {φ : Y ⟶ Y'} {f : P ⟶ P'} (hf : L.map f ≫ c' = c ≫ φ) :
    (universalIso adj hc).hom ≫ R.map φ = f ≫ (universalIso adj hc').hom :=
  (adj.homEquiv_naturality_right c φ).symm.trans
    ((congrArg (adj.homEquiv P Y') hf.symm).trans (adj.homEquiv_naturality_left f c'))

end

variable {n : ℕ}

/-- The class of the projection from the restriction of an extension. -/
def projection {ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {Z S : BorelSpace G R₀ n ℓ}
    {i : Morphism Z S} {F : S.Point → ℂ} {P : MixedFactorization S F}
    {M : MixedFactorization Z fun z => F (i.toFun z)} {q : P.carrier →ₗ[ℂ] M.carrier}
    (h : IsUniversalProjection i P M q) :
    i.pullbackHomotopy.obj ((CategoryTheory.Quotient.functor _).obj P) ⟶
      (CategoryTheory.Quotient.functor _).obj M :=
  (CategoryTheory.Quotient.functor _).map h.fst.hom

section

variable {E E' : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z}
  {P P' : MixedFactorization (configurationSpace n 2) (potential n)}
  {q : P.carrier →ₗ[ℂ] E.carrier} {q' : P'.carrier →ₗ[ℂ] E'.carrier}
  (h : IsUniversalProjection (upperInclusion n) P (upperPullbackObj E) q)
  (h' : IsUniversalProjection (upperInclusion n) P' (upperPullbackObj E') q')

/-- The extension is the value of the Knörrer functor. -/
def knorrerIso : (CategoryTheory.Quotient.functor _).obj P ≅
    (knorrerFunctor n).obj ((CategoryTheory.Quotient.functor _).obj E) :=
  universalIso (upperAdjunction n) (c := projection h) h.snd

/-- The isomorphism carries the counit of the restriction to the projection. -/
theorem map_knorrerIso_hom_comp : (upperInclusion n).pullbackHomotopy.map (knorrerIso h).hom ≫
    (upperAdjunction n).counit.app ((CategoryTheory.Quotient.functor _).obj (upperPullbackObj E)) =
      projection h :=
  map_universalIso_hom_comp (upperAdjunction n) h.snd

variable {h h'} in
/-- The Knörrer functor takes a map to any lift of its pullback. -/
theorem knorrerIso_naturality {φ : (CategoryTheory.Quotient.functor _).obj E ⟶
      (CategoryTheory.Quotient.functor _).obj E'}
    {f : (CategoryTheory.Quotient.functor _).obj P ⟶ (CategoryTheory.Quotient.functor _).obj P'}
    (hf : (upperInclusion n).pullbackHomotopy.map f ≫ projection h' =
      projection h ≫ (upperPullback n).map φ) :
    (knorrerIso h).hom ≫ (knorrerFunctor n).map φ = f ≫ (knorrerIso h').hom :=
  universalIso_naturality (upperAdjunction n) hf

end

/-- A functor takes each factorization on the reduced space to an extension of its pullback, with
the given projection, and each map to a lift. -/
def IsLiftFunctor (Ψ : LargeHomotopyCategory (split := false) (reducedSpace n)
      (fun z => -reducedPotential n z) ⥤
        LargeHomotopyCategory (split := false) (configurationSpace n 2) (potential n))
    (q : ∀ E, (Ψ.obj E).as.carrier →ₗ[ℂ] E.as.carrier) : Prop :=
  ∃ h : ∀ E, IsUniversalProjection (upperInclusion n) (Ψ.obj E).as (upperPullbackObj E.as) (q E),
    ∀ {E E'} (φ : E ⟶ E'), (upperInclusion n).pullbackHomotopy.map (Ψ.map φ) ≫ projection (h E') =
      projection (h E) ≫ (upperPullback n).map φ

/-- Such a functor is the Knörrer functor. -/
theorem IsLiftFunctor.nonempty_iso {Ψ : LargeHomotopyCategory (split := false) (reducedSpace n)
      (fun z => -reducedPotential n z) ⥤
        LargeHomotopyCategory (split := false) (configurationSpace n 2) (potential n)}
    {q : ∀ E, (Ψ.obj E).as.carrier →ₗ[ℂ] E.as.carrier} (h : IsLiftFunctor Ψ q) :
    Nonempty (Ψ ≅ knorrerFunctor n) :=
  ⟨NatIso.ofComponents (fun E => knorrerIso (h.fst E)) fun φ =>
    (knorrerIso_naturality (h.snd φ)).symm⟩

/-- If each pullback has an extension of some kind with a universal projection, then these are the
values of such a functor. -/
theorem exists_isLiftFunctor
    (p : ∀ (E : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z)
      (P : MixedFactorization (configurationSpace n 2) (potential n)),
        (P.carrier →ₗ[ℂ] E.carrier) → Prop)
    (hp : ∀ E, ∃ P q, p E P q ∧ IsUniversalProjection (upperInclusion n) P (upperPullbackObj E) q) :
    ∃ (Ψ : LargeHomotopyCategory (split := false) (reducedSpace n)
          (fun z => -reducedPotential n z) ⥤
        LargeHomotopyCategory (split := false) (configurationSpace n 2) (potential n))
      (q : ∀ E, (Ψ.obj E).as.carrier →ₗ[ℂ] E.as.carrier),
      IsLiftFunctor Ψ q ∧ ∀ E, p E.as (Ψ.obj E).as (q E) := by
  choose P q hp h using hp
  let L := (upperInclusion n).pullbackHomotopy (F := potential n)
  let U := upperPullback n
  let c (E : LargeHomotopyCategory (split := false) (reducedSpace n)
        fun z => -reducedPotential n z) :
      L.obj ((CategoryTheory.Quotient.functor _).obj (P E.as)) ⟶ U.obj E := projection (h E.as)
  have hc (E X) : Function.Bijective fun f : X ⟶ (CategoryTheory.Quotient.functor _).obj (P E.as) =>
    L.map f ≫ c E := (h E.as).snd X
  choose f hf using fun E E' (φ : E ⟶ E') => (hc E' _).2 (c E ≫ U.map φ)
  replace hf (E E') (φ : E ⟶ E') : L.map (f E E' φ) ≫ c E' = c E ≫ U.map φ := hf E E' φ
  refine ⟨{ obj := fun E => (CategoryTheory.Quotient.functor _).obj (P E.as)
            map := f _ _
            map_id := fun E => (hc E _).1 ?_
            map_comp := fun {E E' E''} φ ψ => (hc E'' _).1 ?_ }, fun E => q E.as,
    ⟨fun E => h E.as, hf _ _⟩, fun E => hp E.as⟩
  · show L.map (f E E (𝟙 E)) ≫ c E = L.map (𝟙 _) ≫ c E
    rw [hf, U.map_id, L.map_id, Category.id_comp, Category.comp_id]
  · show L.map (f E E'' (φ ≫ ψ)) ≫ c E'' = L.map (f E E' φ ≫ f E' E'' ψ) ≫ c E''
    rw [hf, L.map_comp, Category.assoc, hf, reassoc_of% hf E E' φ, U.map_comp]

end FurtherNotions.KnorrerPush
