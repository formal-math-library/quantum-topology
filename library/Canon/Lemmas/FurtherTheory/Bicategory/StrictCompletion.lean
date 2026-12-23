/-
Strict 2-functors between completions of bicategories.
-/
import Canon.Bicategory.Isomorphism
import Canon.Lemmas.FoamCategories.PresentedFunctor.Completion
import Canon.Lemmas.FoamCategories.PresentedFunctor.IdempotentLift

/-!
# Strict 2-functors on shifts, formal sums and idempotents

A strict 2-functor extends to the shifted 1-morphisms, to the formal direct sums of 1-morphisms
and to the idempotent completions of the categories of 1-morphisms, and the extensions are strict.
If the 2-functor is an isomorphism of 2-categories, so are the extensions.

* `FurtherTheory.strictShifted`, `FurtherTheory.strictFormalSums`,
  `FurtherTheory.strictKaroubi`: the extensions.
* `FurtherTheory.isIsomorphism_strictShifted`, `FurtherTheory.isIsomorphism_strictFormalSums`,
  `FurtherTheory.isIsomorphism_strictKaroubi`: isomorphisms extend to isomorphisms.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

noncomputable section

open CategoryTheory Bicategory Idempotents FoamCat

namespace FurtherTheory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F : StrictPseudofunctor B C}

section FormalSums

/-- A diagonal matrix of identities along equalities is an identity along an equality. -/
theorem matDiagIso_eqToIso {D : Type u₁} [Category.{w₁} D] [Preadditive D] {ι : Type} [Fintype ι]
    {X Y : ι → D} (h : ∀ i, X i = Y i) (h' : (⟨ι, X⟩ : Mat_ D) = ⟨ι, Y⟩) :
    matDiagIso (fun i => eqToIso (h i)) = eqToIso h' := by
  obtain rfl : X = Y := funext h
  exact Iso.ext matDiag_id

variable [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B]
  [∀ a b : C, Preadditive (a ⟶ b)] [LocallyPreadditive C]
  (hadd : ∀ {a b : B} {f g : a ⟶ b} (η θ : f ⟶ g), F.map₂ (η + θ) = F.map₂ η + F.map₂ θ)

attribute [local instance] FormalSums.bicategory

/-- The extension of an additive strict 2-functor to formal direct sums. -/
def strictFormalSums : StrictPseudofunctor (FormalSums B) (FormalSums C) where
  __ := formalSumsPseudofunctor F.toPseudofunctor hadd
  map_id a := congrArg (Mat_.mk PUnit) (funext fun _ => F.map_id a.as)
  mapId_eq_eqToIso a := by
    refine Eq.trans ?_ (matDiagIso_eqToIso (fun _ => F.map_id a.as) _)
    exact congrArg matDiagIso (funext fun _ => F.mapId_eq_eqToIso a.as)
  map_comp M N := congrArg (Mat_.mk (M.ι × N.ι)) (funext fun p => F.map_comp (M.X p.1) (N.X p.2))
  mapComp_eq_eqToIso M N := by
    refine Eq.trans ?_ (matDiagIso_eqToIso (fun p : M.ι × N.ι => F.map_comp (M.X p.1) (N.X p.2)) _)
    exact congrArg matDiagIso (funext fun p => F.mapComp_eq_eqToIso (M.X p.1) (N.X p.2))

/-- The extension of an isomorphism to formal direct sums is an isomorphism. -/
theorem isIsomorphism_strictFormalSums (hF : F.IsIsomorphism) :
    (strictFormalSums hadd).IsIsomorphism := by
  obtain ⟨h₀, h₁, h₂⟩ := hF
  refine ⟨h₀, fun a b => ⟨fun M N h => ?_, fun N => ?_⟩, fun a b M N => ⟨fun φ ψ h => ?_,
    fun ψ => ?_⟩⟩
  · obtain ⟨ι, X⟩ := M
    obtain ⟨κ, Y⟩ := N
    obtain ⟨rfl, h', h⟩ := Mat_.mk.inj h
    obtain rfl := eq_of_heq h'
    exact congrArg (Mat_.mk ι) (funext fun i => (h₁ a.as b.as).1 (congrFun (eq_of_heq h) i))
  · choose g hg using fun i => (h₁ a.as b.as).2 (N.X i)
    exact ⟨⟨N.ι, g⟩, congrArg (Mat_.mk N.ι) (funext hg)⟩
  · exact funext fun i => funext fun j => (h₂ _ _ _ _).1 (congrFun (congrFun h i) j)
  · choose g hg using fun i j => (h₂ a.as b.as (M.X i) (N.X j)).2 (ψ i j)
    exact ⟨g, funext fun i => funext (hg i)⟩

end FormalSums

section Shifted

/-- An identity along an equality has degree zero. -/
theorem eqToHom_mem_deg [∀ a b : B, Preadditive (a ⟶ b)] [Grading B] {a b : B} {f g : a ⟶ b}
    (h : f = g) : eqToHom h ∈ Grading.deg f g 0 := by
  subst h
  exact Grading.id_mem f

/-- The 2-morphism under an identity along an equality of shifted 1-morphisms. -/
theorem shifted_eqToHom_val [∀ a b : B, Preadditive (a ⟶ b)] [Grading B] {a b : Shifted B}
    {f g : a ⟶ b} (h : f = g) : (eqToHom h).1 = eqToHom (congrArg Prod.fst h) := by
  subst h
  rfl

variable [∀ a b : B, Preadditive (a ⟶ b)] [Grading B] [∀ a b : C, Preadditive (a ⟶ b)] [Grading C]
  (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} {η : f ⟶ g},
    η ∈ Grading.deg f g n → F.map₂ η ∈ Grading.deg (F.map f) (F.map g) n)

/-- The extension of a strict 2-functor that preserves degrees to the shifted 1-morphisms. -/
def strictShifted : StrictPseudofunctor (Shifted B) (Shifted C) where
  __ := shiftedPseudofunctor F.toPseudofunctor hdeg
    (fun a => by
      rw [F.mapId_eq_eqToIso]
      exact eqToHom_mem_deg (F.map_id a))
    (fun f g => by
      rw [F.mapComp_eq_eqToIso]
      exact eqToHom_mem_deg (F.map_comp f g))
  map_id a := congrArg (Shifted.Hom.mk · 0) (F.map_id a.as)
  mapId_eq_eqToIso a := Iso.ext <| Subtype.ext <|
    (congrArg Iso.hom (F.mapId_eq_eqToIso a.as)).trans
      (shifted_eqToHom_val (congrArg (Shifted.Hom.mk · 0) (F.map_id a.as))).symm
  map_comp f g := congrArg (Shifted.Hom.mk · (f.2 + g.2)) (F.map_comp f.1 g.1)
  mapComp_eq_eqToIso f g := Iso.ext <| Subtype.ext <|
    (congrArg Iso.hom (F.mapComp_eq_eqToIso f.1 g.1)).trans
      (shifted_eqToHom_val (congrArg (Shifted.Hom.mk · (f.2 + g.2)) (F.map_comp f.1 g.1))).symm

/-- A homomorphism between graded groups that is injective and preserves degrees reflects them. -/
theorem mem_of_map_mem {M N : Type*} [AddCommGroup M] [AddCommGroup N] {A : ℤ → AddSubgroup M}
    {A' : ℤ → AddSubgroup N} (hA : DirectSum.IsInternal A) (hA' : DirectSum.IsInternal A')
    {φ : M →+ N} (hφ : Function.Injective φ) (h : ∀ n, ∀ x ∈ A n, φ x ∈ A' n) {n : ℤ} {x : M}
    (hx : φ x ∈ A' n) : x ∈ A n := by
  classical
  obtain ⟨a, rfl⟩ := hA.2 x
  have h₁ : φ (DirectSum.coeAddMonoidHom A a - a n) ∈ A' n := by
    rw [map_sub]
    exact sub_mem hx (h n _ (a n).2)
  have h₂ : φ (DirectSum.coeAddMonoidHom A a - a n) ∈ ⨆ j, ⨆ _ : j ≠ n, A' j := by
    rw [← DirectSum.coeAddMonoidHom_of A n (a n), ← map_sub,
      DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum, map_sum]
    refine sum_mem fun j hj => ?_
    rcases eq_or_ne j n with rfl | hjn
    · refine absurd ?_ (DFinsupp.mem_support_iff.1 hj)
      rw [DirectSum.sub_apply, DirectSum.of_eq_same, sub_self]
    · exact AddSubgroup.mem_iSup_of_mem j (AddSubgroup.mem_iSup_of_mem hjn (h j _ (Subtype.prop _)))
  rw [sub_eq_zero.1 ((map_eq_zero_iff φ hφ).1 ((hA'.addSubgroup_iSupIndep n).le_bot ⟨h₁, h₂⟩))]
  exact (a n).2

/-- The extension to shifted 1-morphisms of an additive isomorphism that preserves degrees is an
isomorphism. -/
theorem isIsomorphism_strictShifted (hF : F.IsIsomorphism)
    (hadd : ∀ {a b : B} {f g : a ⟶ b} (η θ : f ⟶ g), F.map₂ (η + θ) = F.map₂ η + F.map₂ θ) :
    (strictShifted hdeg).IsIsomorphism := by
  obtain ⟨h₀, h₁, h₂⟩ := hF
  refine ⟨⟨fun a b h => ?_, fun b => ?_⟩, fun a b => ⟨fun f g h => ?_, fun g => ?_⟩,
    fun a b f g => ⟨fun η θ h => ?_, fun θ => ?_⟩⟩
  · exact congrArg Shifted.mk (h₀.1 (congrArg Shifted.as h))
  · obtain ⟨a, ha⟩ := h₀.2 b.as
    exact ⟨⟨a⟩, congrArg Shifted.mk ha⟩
  · exact Prod.ext ((h₁ _ _).1 (congrArg Prod.fst h)) (congrArg Prod.snd h :)
  · obtain ⟨f, hf⟩ := (h₁ _ _).2 g.1
    exact ⟨(f, g.2), Prod.ext hf rfl⟩
  · exact Subtype.ext ((h₂ _ _ _ _).1 (congrArg Subtype.val h))
  · obtain ⟨η, hη⟩ := (h₂ _ _ _ _).2 θ.1
    have h : F.map₂ η ∈ Grading.deg (F.map f.1) (F.map g.1) (f.2 - g.2) := hη ▸ θ.2
    exact ⟨⟨η, mem_of_map_mem (φ := AddMonoidHom.mk' F.map₂ hadd) (Grading.isInternal _ _)
      (Grading.isInternal _ _) (h₂ _ _ _ _).1 (fun _ _ => hdeg) h⟩, Subtype.ext hη⟩

end Shifted

section Karoubi

/-- A strict 2-functor on a horizontal composite. -/
theorem strict_map₂_hcomp₂ (F : StrictPseudofunctor B C) {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') :
    F.map₂ (hcomp₂ η θ) = eqToHom (F.map_comp f g) ≫ hcomp₂ (F.map₂ η) (F.map₂ θ) ≫
      eqToHom (F.map_comp f' g').symm := by
  rw [map₂_hcomp₂ F.toPseudofunctor, F.mapComp_eq_eqToIso, F.mapComp_eq_eqToIso]
  rfl

/-- Identities along equalities leave the first factor of a horizontal composite. -/
theorem hcomp₂_eqToHom_left {a b c : B} {f f₁ f' f₁' : a ⟶ b} {g g' : b ⟶ c} (h : f = f₁)
    (h' : f₁' = f') (η : f₁ ⟶ f₁') (θ : g ⟶ g') :
    hcomp₂ (eqToHom h ≫ η ≫ eqToHom h') θ =
      eqToHom (congrArg (· ≫ g) h) ≫ hcomp₂ η θ ≫ eqToHom (congrArg (· ≫ g') h') := by
  subst h h'
  simp

/-- An idempotent goes to an idempotent. -/
def karoubiObj (F : StrictPseudofunctor B C) {a b : B} (P : Karoubi (a ⟶ b)) :
    Karoubi (F.obj a ⟶ F.obj b) :=
  ⟨F.map P.X, F.map₂ P.p, by rw [← F.map₂_comp, P.idem]⟩

/-- The images of idempotents are compatible with composition. -/
theorem karoubiObj_comp (F : StrictPseudofunctor B C) {a b c : B} (P : Karoubi (a ⟶ b))
    (Q : Karoubi (b ⟶ c)) :
    karoubiObj F (karoubiHComp P Q) = karoubiHComp (karoubiObj F P) (karoubiObj F Q) := by
  refine Karoubi.ext (F.map_comp P.X Q.X) ?_
  simp [karoubiObj, karoubiHComp, strict_map₂_hcomp₂]

/-- Morphisms of a Karoubi envelope that agree along equalities of their ends. -/
theorem karoubi_eq_eqToHom_comp {D : Type u₁} [Category.{w₁} D] {P P' Q Q' : Karoubi D}
    {φ : P ⟶ Q} {ψ : P' ⟶ Q'} (h : P = P') (h' : Q' = Q)
    (e : φ.f = eqToHom (congrArg Karoubi.X h) ≫ ψ.f ≫ eqToHom (congrArg Karoubi.X h')) :
    φ = eqToHom h ≫ ψ ≫ eqToHom h' := by
  subst h h'
  exact Karoubi.Hom.ext (by simpa using e)

/-- The extension of a strict 2-functor to the idempotent completions of the categories of
1-morphisms. -/
def strictKaroubi (F : StrictPseudofunctor B C) :
    StrictPseudofunctor (LocalIdempotentCompletion B) (LocalIdempotentCompletion C) :=
  StrictPseudofunctor.mk'
    { obj := fun a => F.obj a.as
      map := fun P => karoubiObj F P
      map₂ := fun {a b P Q} φ => (⟨F.map₂ φ.f, by
        simp only [karoubiObj]
        rw [← F.map₂_comp, ← F.map₂_comp, φ.comm]⟩ : karoubiObj F P ⟶ karoubiObj F Q)
      map₂_id := fun P => rfl
      map₂_comp := fun φ ψ => Karoubi.Hom.ext (F.map₂_comp φ.f ψ.f)
      map_id := fun a => Karoubi.ext (F.map_id a.as) <|
        show F.map₂ (𝟙 (𝟙 a.as)) ≫ eqToHom (F.map_id a.as) =
          eqToHom (F.map_id a.as) ≫ 𝟙 (𝟙 (F.obj a.as)) by
        rw [F.map₂_id, Category.id_comp, Category.comp_id]
      map_comp := fun P Q => karoubiObj_comp F P Q
      map₂_whisker_left := fun P Q Q' φ =>
        karoubi_eq_eqToHom_comp _ _ (strict_map₂_hcomp₂ F P.p φ.f)
      map₂_whisker_right := fun φ Q =>
        karoubi_eq_eqToHom_comp _ _ (strict_map₂_hcomp₂ F φ.f Q.p)
      map₂_left_unitor := fun P => by
        refine (karoubi_eq_eqToHom_comp _ rfl ?_).trans (congrArg _ (Category.comp_id _))
        show F.map₂ ((λ_ P.X).hom ≫ P.p) = _ ≫ ((λ_ (F.map P.X)).hom ≫ F.map₂ P.p) ≫ 𝟙 _
        have h := F.map₂_left_unitor P.X
        rw [F.mapComp_eq_eqToIso, F.mapId_eq_eqToIso] at h
        rw [F.map₂_comp, h]
        simp
        rfl
      map₂_right_unitor := fun P => by
        refine (karoubi_eq_eqToHom_comp _ rfl ?_).trans (congrArg _ (Category.comp_id _))
        show F.map₂ ((ρ_ P.X).hom ≫ P.p) = _ ≫ ((ρ_ (F.map P.X)).hom ≫ F.map₂ P.p) ≫ 𝟙 _
        have h := F.map₂_right_unitor P.X
        rw [F.mapComp_eq_eqToIso, F.mapId_eq_eqToIso] at h
        rw [F.map₂_comp, h]
        simp
        rfl
      map₂_associator := fun P Q R => karoubi_eq_eqToHom_comp _ _ <| by
        show F.map₂ (hcomp₂ (hcomp₂ P.p Q.p) R.p ≫ (α_ P.X Q.X R.X).hom) =
          _ ≫ (hcomp₂ (hcomp₂ (F.map₂ P.p) (F.map₂ Q.p)) (F.map₂ R.p) ≫ (α_ _ _ _).hom) ≫ _
        have h := F.map₂_associator P.X Q.X R.X
        simp only [F.mapComp_eq_eqToIso] at h
        rw [F.map₂_comp, h, strict_map₂_hcomp₂, strict_map₂_hcomp₂]
        rw [hcomp₂_eqToHom_left]
        simp
        exact congrArg _ (Category.assoc _ _ _).symm }

/-- The extension of an isomorphism to the idempotent completions is an isomorphism. -/
theorem isIsomorphism_strictKaroubi (hF : F.IsIsomorphism) : (strictKaroubi F).IsIsomorphism := by
  obtain ⟨h₀, h₁, h₂⟩ := hF
  refine ⟨h₀, fun a b => ⟨fun P Q h => ?_, fun P => ?_⟩, fun a b P Q => ⟨fun φ ψ h => ?_,
    fun ψ => ?_⟩⟩
  · obtain ⟨X, p, hp⟩ := P
    obtain ⟨Y, q, hq⟩ := Q
    obtain ⟨hX, h⟩ := Karoubi.mk.inj h
    obtain rfl := (h₁ a.as b.as).1 hX
    obtain rfl := (h₂ _ _ _ _).1 (eq_of_heq h)
    rfl
  · obtain ⟨Y, q, hq⟩ := P
    obtain ⟨X, rfl⟩ := (h₁ a.as b.as).2 Y
    obtain ⟨p, rfl⟩ := (h₂ _ _ _ _).2 q
    exact ⟨⟨X, p, (h₂ _ _ _ _).1 ((F.map₂_comp p p).trans hq)⟩, rfl⟩
  · exact Karoubi.Hom.ext ((h₂ _ _ _ _).1 (congrArg Karoubi.Hom.f h))
  · obtain ⟨f, hf⟩ := (h₂ _ _ _ _).2 ψ.f
    refine ⟨⟨f, (h₂ _ _ _ _).1 ?_⟩, Karoubi.Hom.ext hf⟩
    rw [F.map₂_comp, F.map₂_comp, hf]
    exact ψ.comm

end Karoubi

end FurtherTheory
