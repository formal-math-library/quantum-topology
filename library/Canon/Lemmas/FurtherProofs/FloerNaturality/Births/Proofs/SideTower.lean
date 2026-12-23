/-
The tower of handles of several bends of a side, and diffeomorphisms of the last side.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SideReading
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.Tower

/-!
# Towers of bends of a side

Several bends of a side of a based three-manifold, one after another, add a tower of handles to its
boundary. In a theory of bends the composite of their isomorphisms is the composite of the bends of
the tower. So a based diffeomorphism between the last sides carries one such composite to another
when the image of the one tower and the other tower lie over one homomorphism and have the same
discs.

## Main definitions

* `FurtherProofs.FloerNaturality.IsBendComposite`: composites of bends off a set.
* `FurtherProofs.FloerNaturality.SideReading.IsTower`: the towers of such composites.

## Main results

* `FurtherProofs.FloerNaturality.SideReading.exists_isTower`: composites of bends as towers.
* `FurtherProofs.FloerNaturality.SideReading.hom_eq_of_carry`: isomorphisms that a diffeomorphism
  carries to a composite of bends.
* `FurtherProofs.FloerNaturality.SideReading.bends_carry`: composites carried to each other.
-/

noncomputable section

open CategoryTheory Function Set Metric Canon FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {T : BendTheory C} {N : Set X.carrier} {U V V' : BasedSide X}

variable (S) in
/-- Composites of the isomorphisms of bends off the set `N`, one after another. -/
inductive IsBendComposite (N : Set X.carrier) (U : BasedSide X) :
    ∀ {V : BasedSide X}, (S.obj U ≅ S.obj V) → Prop
  /-- No bend. -/
  | refl : IsBendComposite N U (Iso.refl (S.obj U))
  /-- One more bend. -/
  | bend {V W : BasedSide X} {φ : S.obj U ≅ S.obj V} {χ : S.obj V ≅ S.obj W}
      {ψ : OpenPartialHomeomorph X.carrier E3} (h : IsBendComposite N U φ)
      (hψ : IsBendIn ψ V.carrier W.carrier) (hw : X.basepoint ∉ ψ.source)
      (hN : Disjoint ψ.source N) (hχ : S.IsBend ψ χ) : IsBendComposite N U (φ ≪≫ χ)

namespace SideReading

variable (R : SideReading S T)

/-- The towers of handles of bends off the set `N`. -/
inductive IsTower (N : Set X.carrier) (U : BasedSide X) :
    ∀ {V : BasedSide X}, Tower (R.surface U) (R.surface V) → Prop
  /-- No bend. -/
  | refl : IsTower N U .refl
  /-- One more bend. -/
  | bend {V W : BasedSide X} {ψ : OpenPartialHomeomorph X.carrier E3}
      {t : Tower (R.surface U) (R.surface V)} (ht : IsTower N U t)
      (hψ : IsBendIn ψ V.carrier W.carrier) (hw : X.basepoint ∉ ψ.source)
      (hN : Disjoint ψ.source N) {K : Cut (R.surface W)} {e : K.Dual}
      {h : Diffeo (R.surface V) K.base}
      (hc : BoundsIn (R.incl W) K.curve (closure W.carrier ∩ ψ.symm '' closedBall 0 128))
      (he : BoundsIn (R.incl W) e.curve (W.carrierᶜ ∩ ψ.symm '' closedBall 0 128))
      (hh : ∀ x y, R.incl V x = R.incl W y → R.incl V x ∉ ψ.symm '' closedBall 0 128 →
        h x = K.cap.toFun y) : IsTower N U (.handle K e (.move h t))

/-- A diffeomorphism and a bend after the identification of equal pairs. -/
private theorem eqToIso_bend {F F' : BasedSurface} (K : Cut F') (e : K.Dual) (h : Diffeo F K.base)
    {P Q : T.Pair F} (hP : P = Q) :
    eqToIso (congrArg T.obj hP) ≪≫ T.map h rfl ≪≫ T.bendIso K e (T.move h Q) =
      T.map h rfl ≪≫ T.bendIso K e (T.move h P) ≪≫
        eqToIso (congrArg (fun P => T.obj (T.bend K e (T.move h P))) hP) := by
  subst hP
  simp

/-- A diffeomorphism that carries one pair to another after the identification with equal pairs. -/
private theorem eqToIso_map {F F' : BasedSurface} (g : Diffeo F F') {P Q : T.Pair F}
    {P' Q' : T.Pair F'} (hP : P = Q) (hP' : P' = Q') (h : T.move g P = P') (h' : T.move g Q = Q') :
    eqToIso (congrArg T.obj hP) ≪≫ T.map g h' = T.map g h ≪≫ eqToIso (congrArg T.obj hP') := by
  subst hP hP'
  simp

/-- Composites of bends are the composites of the bends of a tower. -/
theorem exists_isTower {φ : S.obj U ≅ S.obj V} (hφ : IsBendComposite S N U φ) :
    ∃ (t : Tower (R.surface U) (R.surface V)) (hP : T.towerPair t (R.pair U) = R.pair V),
      R.IsTower N U t ∧
        φ.hom ≫ R.hom V =
          R.hom U ≫ (T.towerBend t (R.pair U) ≪≫ eqToIso (congrArg T.obj hP)).hom := by
  induction hφ with
  | refl =>
    have h : (T.towerBend .refl (R.pair U) ≪≫ eqToIso rfl).hom = 𝟙 (T.obj (R.pair U)) :=
      Category.comp_id (𝟙 _)
    exact ⟨.refl, rfl, .refl, (Category.id_comp _).trans
      ((congrArg (CategoryStruct.comp (R.hom U)) h).trans (Category.comp_id _)).symm⟩
  | @bend V W φ χ ψ _ hψ hw hN hχ ih =>
    obtain ⟨t, hP, ht, h1⟩ := ih
    obtain ⟨K, e, h, hP', hc, he, hh, h2⟩ := R.exists_bend hψ hw hχ
    have hP'' := (congrArg (fun Q => T.bend K e (T.move h Q)) hP).trans hP'
    refine ⟨.handle K e (.move h t), hP'', ht.bend hψ hw hN hc he hh, ?_⟩
    have h3 : (T.towerBend t (R.pair U) ≪≫ eqToIso (congrArg T.obj hP)) ≪≫ T.map h rfl ≪≫
        T.bendIso K e (T.move h (R.pair V)) ≪≫ eqToIso (congrArg T.obj hP') =
        ((T.towerBend t (R.pair U) ≪≫ T.map h rfl) ≪≫
          T.bendIso K e (T.move h (T.towerPair t (R.pair U)))) ≪≫
            eqToIso (congrArg T.obj hP'') := by
      have h4 := eqToIso_bend K e h hP
      rw [← Iso.trans_assoc (T.map h rfl), Iso.trans_assoc (T.towerBend t _),
        ← Iso.trans_assoc (eqToIso _), h4]
      simp only [Iso.trans_assoc, eqToIso_trans]
    rw [Iso.trans_hom, Category.assoc, h2, ← Category.assoc, h1, Category.assoc, ← Iso.trans_hom,
      h3]
    rfl

variable {φ : S.obj U ≅ S.obj V} {φ' : S.obj U ≅ S.obj V'}
  {t : Tower (R.surface U) (R.surface V)} {t' : Tower (R.surface U) (R.surface V')}
  {hP : T.towerPair t (R.pair U) = R.pair V} {hP' : T.towerPair t' (R.pair U) = R.pair V'}
  {G H : Type} [Group G] [Group H]
  {ι : FundamentalGroup (R.surface U) (R.surface U).point →* G} {κ : G →* H}
  {ρ : FundamentalGroup (R.surface V') (R.surface V').point →* G} {d : BasedDiffeomorphism X X}
  {g : Diffeo (R.surface V) (R.surface V')}

variable {R} in
/-- **An isomorphism is that of the bends of a tower** when a diffeomorphism carries it to that of
the bends of another one, and the image of the first tower and the second one lie over one
homomorphism and have the same discs. -/
theorem hom_eq_of_carry (hT : T.TowersAgree)
    (hφ' : φ'.hom ≫ R.hom V' =
      R.hom U ≫ (T.towerBend t' (R.pair U) ≪≫ eqToIso (congrArg T.obj hP')).hom) (hι : Injective ι)
    (hU : T.upper (R.pair U) = (κ.comp ι).ker) (hd : d.IsIsotopicToId)
    (h : d.toDiffeomorph '' V.carrier = V'.carrier) (hφ : φ ≪≫ S.carry d hd h = φ')
    (hg : ∀ x, R.incl V' (g x) = d (R.incl V x)) (ht : t.IsOver ι κ (ρ.comp g.loops))
    (ht' : t'.IsOver ι κ ρ) (hs : Tower.SameDiscs (.move g t) t') :
    φ.hom ≫ R.hom V =
      R.hom U ≫ (T.towerBend t (R.pair U) ≪≫ eqToIso (congrArg T.obj hP)).hom := by
  have h1 := R.move_pair d hd h g hg
  have h2 : T.move g (T.towerPair t (R.pair U)) = T.towerPair t' (R.pair U) := by rw [hP, hP', h1]
  rw [← hT.towerBend_map hι hU ht ht' hs h2, Iso.trans_assoc, ← eqToIso_map g hP hP' h2 h1, ← hφ,
    Iso.trans_hom, Category.assoc, R.carry_hom d hd h g hg, ← Iso.trans_assoc,
    Iso.trans_hom _ (T.map g h1)] at hφ'
  simpa only [← Category.assoc, cancel_mono] using hφ'

variable {R} in
/-- **A diffeomorphism carries one composite of bends to another** when the image of the tower of
the first one and the tower of the second one lie over one homomorphism and have the same discs. -/
theorem bends_carry (hT : T.TowersAgree)
    (hφ : φ.hom ≫ R.hom V =
      R.hom U ≫ (T.towerBend t (R.pair U) ≪≫ eqToIso (congrArg T.obj hP)).hom)
    (hφ' : φ'.hom ≫ R.hom V' =
      R.hom U ≫ (T.towerBend t' (R.pair U) ≪≫ eqToIso (congrArg T.obj hP')).hom)
    (hι : Injective ι) (hU : T.upper (R.pair U) = (κ.comp ι).ker) (hd : d.IsIsotopicToId)
    (h : d.toDiffeomorph '' V.carrier = V'.carrier) (hg : ∀ x, R.incl V' (g x) = d (R.incl V x))
    (ht : t.IsOver ι κ (ρ.comp g.loops)) (ht' : t'.IsOver ι κ ρ)
    (hs : Tower.SameDiscs (.move g t) t') : φ ≪≫ S.carry d hd h = φ' := by
  have := R.mono_hom V
  have h1 : φ' ≪≫ (S.carry d hd h).symm = φ := Iso.ext ((cancel_mono (R.hom V)).1
    ((hom_eq_of_carry (hP := hP) (hP' := hP') hT hφ' hι hU hd h (by simp) hg ht ht' hs).trans
      hφ.symm))
  simp [← h1]

end SideReading

end FurtherProofs.FloerNaturality

end
