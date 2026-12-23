/-
Complexes of blocks of distant colours commute without the unbounded weights.
-/
import Canon.Lemmas.FoamCategories.Invariance.FarComplexes
import Canon.Lemmas.FoamCategories.Invariance.KilledGl

/-!
# Rickard complexes and products of one colour past distant colours

The Rickard complexes of `gl_m` and the complexes of one product of divided powers of one colour
are complexes of blocks (`FoamCat.glRickardModel`, `FoamCat.glSingleModel`), so modulo the
unbounded weights they commute with those of distant colours
(`FoamCat.nonempty_killed_exchange`).
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody Idempotents

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {m : ℕ}

/-- Nodes further apart than neighbours are distant. -/
theorem isDistant_gl {i j : Fin (m - 1)} (h : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) :
    IsDistant (glQ k m) (QuantumGroup.glCartan m) i j := by
  have hij : i ≠ j := fun e => by subst e; omega
  refine ⟨⟨hij, ?_, ?_⟩, ?_, ?_⟩
  · rw [glQ, if_neg hij, if_neg (by omega), glScalar, if_neg (by omega)]
    simp
  · rw [glQ, if_neg hij.symm, if_neg (by omega), glScalar, if_neg (by omega)]
    simp
  · show CartanMatrix.A (m - 1) i j = 0
    simp [CartanMatrix.A, Fin.ext_iff]
    omega
  · show CartanMatrix.A (m - 1) j i = 0
    simp [CartanMatrix.A, Fin.ext_iff]
    omega

variable (k) in
/-- The pattern of a Rickard complex of `gl_m`. -/
def glRickardShape (i : Fin (m - 1)) (lam : Fin m → ℤ) : Bool → GlBlockShape k i
  | false => rickardShape (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
      (glBubble k m) (QuantumGroup.glCartan m) i ((QuantumGroup.ReductiveDatum.gl m).coroot i lam)
      (cupScalars (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glBubble k m) i lam)
  | true => rickardInvShape (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
      (glBubble k m) (QuantumGroup.glCartan m) i ((QuantumGroup.ReductiveDatum.gl m).coroot i lam)
      (capScalars (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glBubble k m) i lam)

/-- A Rickard complex of `gl_m` has its pattern. -/
def glRickardModel (i : Fin (m - 1)) (lam : Fin m → ℤ) :
    ∀ inverse : Bool, GlBlockModel (glRickardShape k i lam inverse) lam (glReflect i lam)
      (glRickard i lam inverse)
  | false => rickardComplexModel (QuantumGroup.glCartan m)
      (fun a b => (QuantumGroup.ReductiveDatum.gl m).coroot_root a b) (glQ_self k)
      (glQ_isWeightedHomogeneous k) i lam
  | true => rickardComplexInvModel (QuantumGroup.glCartan m)
      (fun a b => (QuantumGroup.ReductiveDatum.gl m).coroot_root a b) (glQ_self k)
      (glQ_isWeightedHomogeneous k) i lam

/-- The pattern of a Rickard complex does not change along distant colours. -/
theorem glRickardShape_eq_of_isDistant {i : Fin (m - 1)} {lam mu : Fin m → ℤ}
    {V : List (ℤˣ × Fin (m - 1) × ℕ)}
    (hd : ∀ t ∈ V, IsDistant (glQ k m) (QuantumGroup.glCartan m) i t.2.1)
    (hV : lam + QuantumGroup.Udot.wtDiv (glRoot m) V = mu) :
    ∀ inverse : Bool, glRickardShape k i mu inverse = glRickardShape k i lam inverse
  | false => rickardShape_eq_of_isDistant (c := glBubble k m)
      (hα := fun a b => (QuantumGroup.ReductiveDatum.gl m).coroot_root a b) hd hV
  | true => rickardInvShape_eq_of_isDistant (c := glBubble k m)
      (hα := fun a b => (QuantumGroup.ReductiveDatum.gl m).coroot_root a b) hd hV

variable (k) in
/-- The pattern of one product of divided powers of one colour in degree `0`. -/
def glSingleShape (i : Fin (m - 1)) (w : List (ℤˣ × Fin (m - 1) × ℕ))
    (hw : ∀ t ∈ w, t.2.1 = i) : GlBlockShape k i where
  word _ := w
  qShift _ := 0
  live p := p = 0
  span _ _ := 0
  colour _ := hw
  mem p q hpq hp hq := absurd hpq (by omega)
  passes p q hpq hp hq := absurd hpq (by omega)

/-- The complex of one product of divided powers of one colour has its pattern. -/
def glSingleModel (i : Fin (m - 1)) (w : List (ℤˣ × Fin (m - 1) × ℕ)) (hw : ∀ t ∈ w, t.2.1 = i)
    (lam mu : Fin m → ℤ) (h : lam + QuantumGroup.Udot.wtDiv (glRoot m) w = mu) :
    GlBlockModel (glSingleShape k i w hw) lam mu
      ((HomologicalComplex.single (GlCompletedHom (k := k) lam mu) (ComplexShape.up ℤ) 0).obj
        (glDividedPower w lam mu h)) where
  weight _ _ := h
  iso p hp := HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 _ p hp ≪≫
    eqToIso (KacMoody.U.dividedPower_eq_divPowObj (c := glBubble k m) (QuantumGroup.glCartan m)
      (fun a b => (QuantumGroup.ReductiveDatum.gl m).coroot_root a b) (glQ_self k)
      (glQ_isWeightedHomogeneous k) w lam mu h)
  isZero p hp := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ p hp
  entry p q hpq hp hq := absurd hpq (by subst hp; subst hq; omega)

variable (n : ℕ)

/-- The image of a bounded complex without the unbounded weights. -/
abbrev killedComplex {x y : Fin m → ℤ} (J : CochainComplex (GlCompletedHom (k := k) x y) ℤ)
    (hJ : (((toKilled n x y).mapHomologicalComplex (ComplexShape.up ℤ)).obj J).IsBounded) :
    BoundedHomComplex (killedWeight (k := k) n x) (killedWeight n y) :=
  ⟨((toKilled n x y).mapHomologicalComplex (ComplexShape.up ℤ)).obj J, hJ⟩

variable {n} {i j : Fin (m - 1)} {S : GlBlockShape k i} {T : GlBlockShape k j}
  {x y y' z : Fin m → ℤ}
  {K : CochainComplex (GlCompletedHom (k := k) x y) ℤ}
  {L : CochainComplex (GlCompletedHom (k := k) y z) ℤ}
  {L' : CochainComplex (GlCompletedHom (k := k) x y') ℤ}
  {K' : CochainComplex (GlCompletedHom (k := k) y' z) ℤ}
  (M : GlBlockModel S x y K) (N : GlBlockModel T y z L) (N' : GlBlockModel T x y' L')
  (M' : GlBlockModel S y' z K') (hd : IsDistant (glQ k m) (QuantumGroup.glCartan m) i j)

include M N N' M' hd in
/-- **Complexes of blocks of distant colours commute** without the unbounded weights. -/
theorem nonempty_killed_exchange (hK hL hL' hK') :
    Nonempty ((hcompComplex (killedComplex n K hK) (killedComplex n L hL)).1 ≅
      (hcompComplex (killedComplex n L' hL') (killedComplex n K' hK')).1) := by
  refine ⟨hcompComplexExchangeIso _ _ _ _
    (fun p q => (toKilled n x z).mapIso (glExchangeIso M N N' M' hd p q)) (fun p p' q hp => ?_)
    fun p q q' hq => ?_⟩
  · refine ((toKilled n x z).map_comp _ _).symm.trans ((congrArg (toKilled n x z).map
      (Karoubi.hom_ext _ _ ?_)).trans ((toKilled n x z).map_comp _ _))
    change hcomp₂ (K.d p p').f (L.X q).p ≫ _ = _ ≫ hcomp₂ (L'.X q).p (K'.d p p').f
    rw [hcomp₂_eq_matCompMap, hcomp₂_eq_matCompMap]
    exact congrArg Karoubi.Hom.f (blockExchangeIso_natural_left M N N' M' hd hp q)
  · refine ((toKilled n x z).map_comp _ _).symm.trans ((congrArg (toKilled n x z).map
      (Karoubi.hom_ext _ _ ?_)).trans ((toKilled n x z).map_comp _ _))
    change hcomp₂ (K.X p).p (L.d q q').f ≫ _ = _ ≫ hcomp₂ (L'.d q q').f (K'.X p).p
    rw [hcomp₂_eq_matCompMap, hcomp₂_eq_matCompMap]
    exact congrArg Karoubi.Hom.f (blockExchangeIso_natural_right M N N' M' hd p hq)

/-- The image of a complex with one term is bounded. -/
theorem isBounded_toKilled_single (n : ℕ) {x y : Fin m → ℤ} (P : GlCompletedHom (k := k) x y) :
    (((toKilled n x y).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((HomologicalComplex.single (GlCompletedHom (k := k) x y) (ComplexShape.up ℤ) 0).obj
        P)).IsBounded :=
  (Set.finite_singleton (0 : ℤ)).subset fun p hp => by_contra fun h => hp
    ((toKilled n x y).map_isZero (HomologicalComplex.isZero_single_obj_X _ 0 P p h))

/-- **A Rickard complex passes a product of divided powers of a distant colour** without the
unbounded weights. -/
theorem nonempty_killedRickard_exchange (n : ℕ) {i j : Fin (m - 1)}
    (hd : IsDistant (glQ k m) (QuantumGroup.glCartan m) i j) (inverse : Bool)
    (w : List (ℤˣ × Fin (m - 1) × ℕ)) (hw : ∀ t ∈ w, t.2.1 = j) {lam lam' mu mu' : Fin m → ℤ}
    (h : glReflect i lam = lam') (h' : glReflect i mu = mu')
    (hl : lam + QuantumGroup.Udot.wtDiv (glRoot m) w = mu)
    (hl' : lam' + QuantumGroup.Udot.wtDiv (glRoot m) w = mu') :
    Nonempty ((hcompComplex (killedRickard (k := k) n i lam lam' h inverse)
        (killedComplex n _ (isBounded_toKilled_single n (glDividedPower w lam' mu' hl')))).1 ≅
      (hcompComplex (killedComplex n _ (isBounded_toKilled_single n (glDividedPower w lam mu hl)))
        (killedRickard (k := k) n i mu mu' h' inverse)).1) := by
  subst h h'
  have hs := glRickardShape_eq_of_isDistant (V := w) (fun t ht => by rw [hw t ht]; exact hd) hl
    inverse
  exact nonempty_killed_exchange (k := k) (x := lam) (y := glReflect i lam) (y' := mu)
    (z := glReflect i mu) (K := glRickard (k := k) i lam inverse)
    (L := (HomologicalComplex.single (GlCompletedHom (k := k) (glReflect i lam) (glReflect i mu))
      (ComplexShape.up ℤ) 0).obj (glDividedPower w _ _ hl'))
    (L' := (HomologicalComplex.single (GlCompletedHom (k := k) lam mu)
      (ComplexShape.up ℤ) 0).obj (glDividedPower w lam mu hl))
    (K' := glRickard (k := k) i mu inverse)
    (glRickardModel i lam inverse) (glSingleModel j w hw _ _ hl') (glSingleModel j w hw _ _ hl)
    (hs ▸ glRickardModel i mu inverse) hd _ _ _ _

end FoamCat

end
