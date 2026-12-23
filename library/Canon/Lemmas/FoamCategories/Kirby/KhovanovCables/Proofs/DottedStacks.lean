/-
Dots that are added to chain maps to shifted complexes of tangles.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.SpotShift

/-!
# Added dots

Two chain maps to one complex with two quantum shifts may differ by dots on the summands of this
complex.  Dots on the two factors of a stack are dots on the stack, and dots are carried along.

## Main definitions

* `FoamCat.AddsSpots`: a chain map is another one followed by dots.

## Main results

* `FoamCat.AddsSpots.stack`: dots in both factors of a stack.
* `FoamCat.AddsSpots.comp_shiftHom`: dots that a chain map carries.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n a b c : ℕ}

/-- The morphism `g` is the morphism `f` followed by the dotted cobordism `C`, up to the shifts of
the quantum degree. -/
def AddsDots {A B B' : ShiftedDotted k n} (C : DottedCobordism B.smoothing B'.smoothing)
    (f : A ⟶ B) (g : A ⟶ B') : Prop :=
  (ShiftedDotted.forget k n).map g = (ShiftedDotted.forget k n).map f ≫ dotClass C

/-- Renamings of the targets in the holes. -/
theorem dotlMap_comp_eqToHom {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
    (D : ArcDiagram ι ks n) (hD : D.IsDrawable) {M O O' : ∀ i, Cob3Dotl k (ks i)} (h : O = O')
    {v : ∀ i, M i ⟶ O i} {v' : ∀ i, M i ⟶ O' i} (hv : ∀ i, HEq (v i) (v' i))
    (e : Cob3Dotl.of k (D.smoothing fun i => Cob3Dotl.smoothing k (O i)) =
      Cob3Dotl.of k (D.smoothing fun i => Cob3Dotl.smoothing k (O' i))) :
    D.dotlMap k hD v ≫ eqToHom e = D.dotlMap k hD v' := by
  subst h
  obtain rfl : v = v' := funext fun i => eq_of_heq (hv i)
  exact Category.comp_id _

/-- Stacks of morphisms to moved smoothings, without the degrees. -/
theorem forget_stackMap_comp_splitObjIso {q q' Q : ℤ} (eq : q + q' = Q)
    {P₀ P : ShiftedDotted k (b + c)} {S₀ S : ShiftedDotted k (a + b)}
    (f : P₀ ⟶ (ShiftedDotted.shiftBy k (b + c) q).obj P)
    (g : S₀ ⟶ (ShiftedDotted.shiftBy k (a + b) q').obj S) :
    (ShiftedDotted.forget k (a + c)).map (stackMap f g ≫ (splitObjIso eq P S).hom) =
      (stackArcs a b c).dotlMap k (isDrawable_stackArcs a b c)
        (X := fun i => (stackSlots P₀ S₀ i).obj.obj) (Y := fun i => (stackSlots P S i).obj.obj)
        fun
          | ⟨0, _⟩ => f.hom
          | ⟨1, _⟩ => g.hom := by
  obtain ⟨e, he⟩ := forget_splitObjIso eq P S
  rw [Functor.map_comp, he]
  refine dotlMap_comp_eqToHom (stackArcs a b c) (isDrawable_stackArcs a b c) ?_ ?_ e
  · funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  · intro i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

/-- Stacks of morphisms add the stacks of the dots. -/
theorem AddsDots.stackMap {q q' Q r r' R : ℤ} (eq : q + q' = Q) (er : r + r' = R)
    {P₀ P : ShiftedDotted k (b + c)} {S₀ S : ShiftedDotted k (a + b)}
    {f : P₀ ⟶ (ShiftedDotted.shiftBy k (b + c) q).obj P}
    {f' : P₀ ⟶ (ShiftedDotted.shiftBy k (b + c) r).obj P}
    {g : S₀ ⟶ (ShiftedDotted.shiftBy k (a + b) q').obj S}
    {g' : S₀ ⟶ (ShiftedDotted.shiftBy k (a + b) r').obj S}
    {C : DottedCobordism P.smoothing P.smoothing} {D : DottedCobordism S.smoothing S.smoothing}
    (hf : AddsDots (B := (ShiftedDotted.shiftBy k (b + c) q).obj P)
      (B' := (ShiftedDotted.shiftBy k (b + c) r).obj P) C f f')
    (hg : AddsDots (B := (ShiftedDotted.shiftBy k (a + b) q').obj S)
      (B' := (ShiftedDotted.shiftBy k (a + b) r').obj S) D g g') :
    AddsDots (B := (ShiftedDotted.shiftBy k (a + c) Q).obj (stackObj P S))
      (B' := (ShiftedDotted.shiftBy k (a + c) R).obj (stackObj P S)) (stackDot C D)
      (BarNatan.stackMap f g ≫ (splitObjIso eq P S).hom)
      (BarNatan.stackMap f' g' ≫ (splitObjIso er P S).hom) := by
  refine (forget_stackMap_comp_splitObjIso er f' g').trans (Eq.trans ?_ (congrArg (· ≫ dotClass _)
    (forget_stackMap_comp_splitObjIso eq f g)).symm)
  have e := (stackArcs a b c).dotlMap_comp k (isDrawable_stackArcs a b c)
    (X := fun i => (stackSlots P₀ S₀ i).obj.obj) (Y := fun i => (stackSlots P S i).obj.obj)
    (Z := fun i => (stackSlots P S i).obj.obj)
    (fun
      | ⟨0, _⟩ => f.hom
      | ⟨1, _⟩ => g.hom) fun i => Cob3Dotl.homMk k (slotsCob C D i)
  have e' := (stackArcs a b c).dotlMap_homMk k (isDrawable_stackArcs a b c) (slotsCob C D)
  refine Eq.trans (congrArg _ (funext fun i => ?_)) (e.trans (congrArg (_ ≫ ·) e'))
  match i with
  | ⟨0, _⟩ => exact hf
  | ⟨1, _⟩ => exact hg

section Laws

variable {A' A B B' : ShiftedDotted k n} {C : DottedCobordism B.smoothing B'.smoothing}
  {f : A ⟶ B} {g : A ⟶ B'}

theorem AddsDots.zero : AddsDots C (0 : A ⟶ B) (0 : A ⟶ B') := by
  simp [AddsDots]

theorem AddsDots.sum {ι : Type*} (S : Finset ι) {f : ι → (A ⟶ B)} {g : ι → (A ⟶ B')}
    (h : ∀ i ∈ S, AddsDots C (f i) (g i)) : AddsDots C (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  simp only [AddsDots, Functor.map_sum, Preadditive.sum_comp]
  exact Finset.sum_congr rfl h

theorem AddsDots.zsmul (h : AddsDots C f g) (m : ℤ) : AddsDots C (m • f) (m • g) := by
  simp only [AddsDots, Functor.map_zsmul, Preadditive.zsmul_comp] at *
  rw [h]

theorem AddsDots.comp_left (e : A' ⟶ A) (h : AddsDots C f g) : AddsDots C (e ≫ f) (e ≫ g) := by
  simp only [AddsDots, Functor.map_comp, Category.assoc] at *
  rw [h]

/-- Dots that pass a morphism are added after it. -/
theorem AddsDots.comp_shiftBy {P P' : ShiftedDotted k n} {q r : ℤ}
    {f : A ⟶ (ShiftedDotted.shiftBy k n q).obj P} {g : A ⟶ (ShiftedDotted.shiftBy k n r).obj P}
    {C : DottedCobordism P.smoothing P.smoothing} {C' : DottedCobordism P'.smoothing P'.smoothing}
    (h : AddsDots (B := (ShiftedDotted.shiftBy k n q).obj P)
      (B' := (ShiftedDotted.shiftBy k n r).obj P) C f g) {u : P ⟶ P'} (hu : Passes C C' u) :
    AddsDots (B := (ShiftedDotted.shiftBy k n q).obj P')
      (B' := (ShiftedDotted.shiftBy k n r).obj P') C' (f ≫ (ShiftedDotted.shiftBy k n q).map u)
      (g ≫ (ShiftedDotted.shiftBy k n r).map u) := by
  simp only [AddsDots, Functor.map_comp, Category.assoc] at *
  rw [h, Category.assoc]
  exact congrArg (_ ≫ ·) hu

end Laws

/-- The chain map `g` is the chain map `f` followed by the dots `A`, up to the quantum shifts. -/
def AddsSpots {X Z : TangleKom k n} {h q r : ℤ} (A : SpotDot Z) (f : X.1 ⟶ (Z.shift h q).1)
    (g : X.1 ⟶ (Z.shift h r).1) : Prop :=
  ∀ i x (z : (Z.1.X (i - h)).ι), AddsDots
    (B := (ShiftedDotted.shiftBy k n q).obj ((Z.1.X (i - h)).X z))
    (B' := (ShiftedDotted.shiftBy k n r).obj ((Z.1.X (i - h)).X z)) (A (i - h) z) (f.f i x z)
    (g.f i x z)

theorem AddsSpots.refl {X Z : TangleKom k n} {h q : ℤ} (f : X.1 ⟶ (Z.shift h q).1) :
    AddsSpots (noDot Z) f f := fun _ _ _ =>
  ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (Cob3Dotl.homMk_id k _).symm))

/-- **Dots that a chain map carries** are added after it. -/
theorem AddsSpots.comp_shiftHom {X Z Z' : TangleKom k n} {h q r : ℤ} {A : SpotDot Z}
    {A' : SpotDot Z'} {f : X.1 ⟶ (Z.shift h q).1} {g : X.1 ⟶ (Z.shift h r).1}
    (hf : AddsSpots A f g) {w : Z.1 ⟶ Z'.1} (hw : CarriesDot w A A') :
    AddsSpots A' (f ≫ shiftHom w h q) (g ≫ shiftHom w h r) := fun i x z =>
  AddsDots.sum (B := (ShiftedDotted.shiftBy k n q).obj ((Z'.1.X (i - h)).X z))
    (B' := (ShiftedDotted.shiftBy k n r).obj ((Z'.1.X (i - h)).X z)) Finset.univ fun y _ =>
      (hf i x y).comp_shiftBy (hw (i - h) y z)

open Limits in
/-- A smoothing is zero if a shifted one is. -/
theorem isZero_of_shiftBy {P : ShiftedDotted k n} {q : ℤ}
    (H : IsZero ((ShiftedDotted.shiftBy k n q).obj P)) : IsZero P :=
  (IsZero.iff_id_eq_zero _).2 (WideSubcategory.hom_ext _ (congrArg (fun f => f.hom)
    (H.eq_of_src (𝟙 ((ShiftedDotted.shiftBy k n q).obj P)) 0)))

open Limits in
/-- A complex without shift is zero where the shifted one is. -/
theorem isZero_of_shift {Z : TangleKom k n} {h q p : ℤ} (H : IsZero ((Z.shift h q).1.X p)) :
    IsZero (Z.1.X (p - h)) := by
  refine (IsZero.iff_id_eq_zero _).2 (funext fun i => funext fun j => WideSubcategory.hom_ext _ ?_)
  have e : (ShiftedDotted.shiftBy k n q).mapMat_.map (𝟙 (Z.1.X (p - h))) = 0 := H.eq_of_src _ _
  exact congrArg (fun f => (f i j).hom) e

section Correspondence

open HomologicalComplex

variable {V : Type*} [Category V] [Preadditive V] {κ : Type*} {sh : ComplexShape κ}
  {K L : HomologicalComplex (Mat_ V) sh} {T : κ → Type*} {O : ∀ r, T r → V}

/-- An entry of a matrix followed by a correspondence of summands. -/
theorem comp_correspondenceMat_apply (ρ : ∀ r, (K.X r).ι → T r) (σ : ∀ r, (L.X r).ι → T r)
    (u : ∀ r a, (K.X r).X a ≅ O r (ρ r a)) (v : ∀ r b, (L.X r).X b ≅ O r (σ r b)) {r : κ}
    (hρ : Function.Injective (ρ r)) {M : Mat_ V} (φ : M ⟶ K.X r) (m : M.ι) {a : (K.X r).ι}
    {b : (L.X r).ι} (h : ρ r a = σ r b) : (φ ≫ correspondenceMat ρ σ u v r) m b =
      φ m a ≫ (u r a).hom ≫ eqToHom (congrArg (O r) h) ≫ (v r b).inv := by
  classical
  rw [Mat_.comp_apply, Finset.sum_eq_single a, correspondenceMat_apply ρ σ u v h]
  · intro a' _ ha
    rw [correspondenceMat_apply_of_ne ρ σ u v fun h' => ha (hρ (h'.trans h.symm)),
      Limits.comp_zero]
  · simp

end Correspondence

section Stack

variable {X Z : TangleKom k (b + c)} {Y W : TangleKom k (a + b)} {h h' H q q' Q r r' R : ℤ}
  {A : SpotDot Z} {B : SpotDot W} {f : X.1 ⟶ (Z.shift h q).1} {f' : X.1 ⟶ (Z.shift h r).1}
  {g : Y.1 ⟶ (W.shift h' q').1} {g' : Y.1 ⟶ (W.shift h' r').1}

/-- Entries between summands in any two degrees. -/
theorem AddsSpots.slotEntry (hf : AddsSpots A f f') (x : ComplexSummand X.1) {p : ℤ}
    (hp : ¬ Limits.IsZero ((Z.shift h q).1.X p)) (hp' : ¬ Limits.IsZero ((Z.shift h r).1.X p))
    (z : (Z.1.X (p - h)).ι) :
    AddsDots (B := (ShiftedDotted.shiftBy k _ q).obj ((Z.1.X (p - h)).X z))
      (B' := (ShiftedDotted.shiftBy k _ r).obj ((Z.1.X (p - h)).X z)) (A (p - h) z)
      (BarNatan.slotEntry (slotHom f) x ⟨⟨p, hp⟩, z⟩)
      (BarNatan.slotEntry (slotHom f') x ⟨⟨p, hp'⟩, z⟩) := by
  obtain ⟨⟨m, hm⟩, x⟩ := x
  by_cases e : m = p
  · subst e
    have h1 : BarNatan.slotEntry (slotHom f) ⟨⟨m, hm⟩, x⟩ ⟨⟨m, hp⟩, z⟩ = f.f m x z :=
      congrFun (congrFun (slotHom_self f m) x) z
    have h2 : BarNatan.slotEntry (slotHom f') ⟨⟨m, hm⟩, x⟩ ⟨⟨m, hp'⟩, z⟩ = f'.f m x z :=
      congrFun (congrFun (slotHom_self f' m) x) z
    rw [h1, h2]
    exact hf m x z
  · have h1 : BarNatan.slotEntry (slotHom f) ⟨⟨m, hm⟩, x⟩ ⟨⟨p, hp⟩, z⟩ = 0 :=
      congrFun (congrFun (slotHom_of_ne f e) x) z
    have h2 : BarNatan.slotEntry (slotHom f') ⟨⟨m, hm⟩, x⟩ ⟨⟨p, hp'⟩, z⟩ = 0 :=
      congrFun (congrFun (slotHom_of_ne f' e) x) z
    rw [h1, h2]
    exact AddsDots.zero

/-- An entry of a stack of chain maps to shifted factors. -/
theorem stackHom_comp_splitShiftIso (f : X.1 ⟶ (Z.shift h q).1) (g : Y.1 ⟶ (W.shift h' q').1)
    (eh : h + h' = H) (eq : q + q' = Q) (i : ℤ) (x : ((X.stack Y).1.X i).ι)
    (z : AboveIndex (stackFamily (Z.shift h q).1 (W.shift h' q').1) i) :
    (stackHom f g ≫ (splitShiftIso Z W eh eq).hom).f i x (splitLabel Z W eh i z) =
      (stackSummandIso x.1).hom ≫ (((h * (baseLower Z W z).1).negOnePow : ℤ) •
        (stackMap (BarNatan.slotEntry (slotHom f) (upperSummand x.1) (upperSummand z.1))
          (BarNatan.slotEntry (slotHom g) (lowerSummand x.1) (lowerSummand z.1)) ≫
            (splitObjIso eq _ _).hom)) ≫
        (ShiftedDotted.shiftBy k (a + c) Q).map
          (stackSummandIso (splitLabel Z W eh i z).1).inv := by
  refine (comp_correspondenceMat_apply (K := ((Z.shift h q).stack (W.shift h' q')).1)
    (L := ((Z.stack W).shift H Q).1) (T := SharedSummand Z W H) (O := sharedObj Z W H Q)
    (splitLabel Z W eh) (fun _ t => t) (splitSummandIso Z W eh eq) (fun _ _ => Iso.refl _)
    (splitLabel_injective Z W eh i) ((stackHom f g).f i) x (a := z) rfl).trans ?_
  have key : ∀ {P P₁ P₂ S S₁ V : ShiftedDotted k (a + c)} {α : P ⟶ P₁} {s : P₁ ⟶ P₂} {t : P ⟶ S}
      {β : S ⟶ P₂} (σ : P₂ ⟶ S₁) (τ : S₁ ⟶ V) (m : ℤ), α ≫ s = t ≫ β →
        α ≫ (s ≫ (m • σ) ≫ τ) ≫ 𝟙 V ≫ 𝟙 V = t ≫ (m • (β ≫ σ)) ≫ τ := by
    intro P P₁ P₂ S S₁ V α s t β σ τ m h
    rw [Category.comp_id, Category.comp_id, ← Category.assoc, h, Category.assoc,
      Preadditive.zsmul_comp, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc]
  exact key _ _ _ (stackHom_summand f g x z)

/-- **Stacks of chain maps to shifted factors** add the dots of both factors. -/
theorem AddsSpots.stack (hf : AddsSpots A f f') (hg : AddsSpots B g g') (eh : h + h' = H)
    (eq : q + q' = Q) (er : r + r' = R) :
    AddsSpots (A.stack B) (stackHom f g ≫ (splitShiftIso Z W eh eq).hom)
      (stackHom f' g' ≫ (splitShiftIso Z W eh er).hom) := by
  have := additive_mapMat (ShiftedDotted.shiftBy k (b + c) q)
  have := additive_mapMat (ShiftedDotted.shiftBy k (b + c) r)
  have := additive_mapMat (ShiftedDotted.shiftBy k (a + b) q')
  have := additive_mapMat (ShiftedDotted.shiftBy k (a + b) r')
  intro i x t
  by_cases ht : ∃ z, splitLabel Z W (q := q) (q' := q') eh i z = t
  · obtain ⟨z, rfl⟩ := ht
    let z' : AboveIndex (stackFamily (Z.shift h r).1 (W.shift h' r').1) i :=
      ⟨pairSummand ⟨⟨(upperSummand z.1).1, fun H => (upperSummand z.1).1.2
        ((ShiftedDotted.shiftBy k (b + c) q).mapMat_.map_isZero (isZero_of_shift H))⟩,
          (upperSummand z.1).2⟩ ⟨⟨(lowerSummand z.1).1, fun H => (lowerSummand z.1).1.2
            ((ShiftedDotted.shiftBy k (a + b) q').mapMat_.map_isZero (isZero_of_shift H))⟩,
              (lowerSummand z.1).2⟩,
        (Fin.sum_univ_two _).trans (upperSummand_add_lowerSummand z)⟩
    have e := stackHom_comp_splitShiftIso f g eh eq i x z
    have e' := stackHom_comp_splitShiftIso f' g' eh er i x z'
    refine (congrArg₂ (AddsDots (B := sharedObj Z W H Q i (splitLabel Z W eh i z))
      (B' := sharedObj Z W H R i (splitLabel Z W eh i z)) _) e e').mpr ?_
    have h₁ := (hf.slotEntry (upperSummand x.1) (upperSummand z.1).1.2 (upperSummand z'.1).1.2
      (upperSummand z.1).2).stackMap eq er (hg.slotEntry (lowerSummand x.1) (lowerSummand z.1).1.2
        (lowerSummand z'.1).1.2 (lowerSummand z.1).2)
    have h₂ := passes_stackSummandIso A B (i := i - H) (splitLabel Z W eh i z)
    have h₃ := (h₁.zsmul (h * (baseLower Z W z).1).negOnePow).comp_shiftBy
      (u := (stackSummandIso (splitLabel Z W eh i z).1).inv) h₂.inv
    exact h₃.comp_left (stackSummandIso x.1).hom
  · have h0 := isZero_sharedObj Z W eh eq i t fun z hz => ht ⟨z, hz⟩
    have h0' : Limits.IsZero (sharedObj Z W H R i t) :=
      (ShiftedDotted.shiftBy k (a + c) R).map_isZero (isZero_of_shiftBy h0)
    exact (congrArg₂ (AddsDots (B := sharedObj Z W H Q i t) (B' := sharedObj Z W H R i t) _)
      (h0.eq_of_tgt _ _) (h0'.eq_of_tgt _ _)).mpr AddsDots.zero

end Stack

end FoamCat

end
