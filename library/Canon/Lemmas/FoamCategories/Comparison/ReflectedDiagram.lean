/-
The complex of a diagram under the reflection of gl_m.
-/
import Canon.Lemmas.FoamCategories.Comparison.DiagramStates
import Canon.Lemmas.FoamCategories.Invariance.CrossingHoms
import Canon.Lemmas.FoamCategories.Invariance.InverseSlides
import Mathlib.Algebra.Homology.CochainComplexOpposite

/-!
# The reflected complex of a diagram

The reflection of `gl_m` without unbounded weights is an involution.  It sends the complex of a
crossing to that of the crossing with the other strand in front, and fixes those of cups and
caps.  So it sends the complex of a diagram to that of the mirror diagram, and a contravariant
functor made from it by an additive functor has on the complex of a diagram the values of that
functor on the complex of the mirror diagram.

* `FoamCat.killedReflectInvolution`: the reflection is an involution.
* `FoamCat.mirrorLayer`, `FoamCat.mirrorDiagram`: the other strand in front at every crossing.
* `FoamCat.nonempty_killedReflect_killedDiagram`: **the reflected complex of a diagram**.
* `FoamCat.nonempty_image_killedDiagram`: its image under a functor after the reflection.
* `FoamCat.nonempty_homology_image_killedDiagram`: the homology of the image.
* `FoamCat.exists_mappedEquiv`: the image of the complex of a diagram as products over states.
-/

universe w v u

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits KacMoody QuantumGroup
  PresentedBicategory Idempotents Opposite Diagram.Layered
open scoped ZeroObject

noncomputable section

namespace FoamCat

section Negated

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
  (G : Cᵒᵖ ⥤ D) [G.Additive]

/-- The negated complex of a shifted complex is shifted the other way. -/
theorem nonempty_negatedComplex_shift (K : CochainComplex C ℤ) (t : ℤ) :
    Nonempty (negatedComplex G (K⟦t⟧) ≅ (negatedComplex G K)⟦-t⟧) := by
  refine ⟨HomologicalComplex.Hom.isoOfComponents
    (fun p => G.mapIso (K.XIsoOfEq (show -(p + -t) = -p + t by ring)).op) fun p q _ => ?_⟩
  show G.map (K.XIsoOfEq _).hom.op ≫ ((-t).negOnePow • G.map (K.d (-(q + -t)) (-(p + -t))).op) =
    G.map (t.negOnePow • K.d (-q + t) (-p + t)).op ≫ G.map (K.XIsoOfEq _).hom.op
  simp only [Int.negOnePow_neg, Units.smul_def, op_zsmul, Functor.map_zsmul,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul, ← G.map_comp, ← op_comp,
    HomologicalComplex.XIsoOfEq_hom_comp_d, HomologicalComplex.d_comp_XIsoOfEq_hom]

/-- Isomorphic complexes give isomorphic negated complexes. -/
def negatedIso {K L : CochainComplex C ℤ} (e : K ≅ L) : negatedComplex G L ≅ negatedComplex G K :=
  ⟨negatedMap G e.hom, negatedMap G e.inv,
    by rw [← negatedMap_comp, e.inv_hom_id, negatedMap_id],
    by rw [← negatedMap_comp, e.hom_inv_id, negatedMap_id]⟩

/-- Negating twice by an involution gives the complex back. -/
theorem nonempty_negatedComplex_negatedComplex {R : Cᵒᵖ ⥤ C} [R.Additive]
    (α : R.rightOp ⋙ R ≅ 𝟭 C) (K : CochainComplex C ℤ) :
    Nonempty (negatedComplex R (negatedComplex R K) ≅ K) := by
  refine ⟨HomologicalComplex.Hom.isoOfComponents
    (fun p => α.app (K.X (- -p)) ≪≫ K.XIsoOfEq (neg_neg p)) fun p q _ => ?_⟩
  have h := α.hom.naturality (K.d (- -p) (- -q))
  show (α.hom.app (K.X (- -p)) ≫ (K.XIsoOfEq _).hom) ≫ K.d p q =
    R.map (R.map (K.d (- -p) (- -q)).op).op ≫ α.hom.app (K.X (- -q)) ≫ (K.XIsoOfEq _).hom
  dsimp at h
  rw [Category.assoc, HomologicalComplex.XIsoOfEq_hom_comp_d, reassoc_of% h,
    HomologicalComplex.d_comp_XIsoOfEq_hom]

/-- An involution swaps the two complexes of a comparison. -/
theorem nonempty_negatedComplex_swap {R : Cᵒᵖ ⥤ C} [R.Additive] (α : R.rightOp ⋙ R ≅ 𝟭 C)
    {K L : CochainComplex C ℤ} (e : negatedComplex R K ≅ L) :
    Nonempty (negatedComplex R L ≅ K) :=
  (nonempty_negatedComplex_negatedComplex α K).map fun f => negatedIso R e ≪≫ f

/-- The composite with an additive functor has on a complex the image of the negated complex. -/
theorem nonempty_mapHomologicalComplex_op {E : Type*} [Category E] [Preadditive E] (P : D ⥤ E)
    [P.Additive] (K : CochainComplex C ℤ) :
    Nonempty (((G ⋙ P).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.opEquivalence C).functor.obj (op K)) ≅
      (P.mapHomologicalComplex (ComplexShape.up ℤ)).obj (negatedComplex G K)) :=
  ⟨HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) fun _ _ _ => by
    exact (Category.id_comp _).trans (Category.comp_id _).symm⟩

end Negated

section Involution

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  (S : Grading.Symmetry B) {a b : Shifted B}

/-- The symmetry twice, on an object of the completed category. -/
abbrev completedTwice (P : Karoubi (Mat_ (a ⟶ b))) : Karoubi (Mat_ (a ⟶ b)) :=
  (S.completed a b).obj (op ((S.completed a b).obj (op P)))

/-- The idempotent as a map from the object reflected twice. -/
def twiceMat (P : Karoubi (Mat_ (a ⟶ b))) : (completedTwice S P).X ⟶ P.X :=
  fun p q => ⟨(P.p p q).1, Grading.mem_of_eq (by
    show (P.X.X p).2 - (P.X.X q).2 = - -(P.X.X p).2 - (P.X.X q).2
    ring) (P.p p q).2⟩

/-- The idempotent as a map to the object reflected twice. -/
def twiceInvMat (P : Karoubi (Mat_ (a ⟶ b))) : P.X ⟶ (completedTwice S P).X :=
  fun p q => ⟨(P.p p q).1, Grading.mem_of_eq (by
    show (P.X.X p).2 - (P.X.X q).2 = (P.X.X p).2 - - -(P.X.X q).2
    ring) (P.p p q).2⟩

/-- The idempotent of an object reflected twice. -/
theorem completedTwice_p_val (P : Karoubi (Mat_ (a ⟶ b))) (p q : P.X.ι) :
    ((completedTwice S P).p p q).1 = (P.p p q).1 :=
  S.dual_dual _

/-- The symmetry on the completed category is an involution. -/
def completedTwiceIso (P : Karoubi (Mat_ (a ⟶ b))) : completedTwice S P ≅ P where
  hom := ⟨twiceMat S P, shiftedMat_hom_ext fun p q => by
    have h := congrArg (fun f => (f p q).1)
      (show P.p ≫ P.p ≫ P.p = P.p by rw [P.idem, P.idem])
    refine (shiftedMat_comp₃_val _ _ _ p q).trans
      (Eq.trans ?_ ((shiftedMat_comp₃_val P.p P.p P.p p q).symm.trans h))
    exact Finset.sum_congr rfl fun r _ =>
      congrArg (· ≫ _) (completedTwice_p_val S P p r)⟩
  inv := ⟨twiceInvMat S P, shiftedMat_hom_ext fun p q => by
    have h := congrArg (fun f => (f p q).1)
      (show P.p ≫ P.p ≫ P.p = P.p by rw [P.idem, P.idem])
    refine (shiftedMat_comp₃_val _ _ _ p q).trans
      (Eq.trans ?_ ((shiftedMat_comp₃_val P.p P.p P.p p q).symm.trans h))
    exact Finset.sum_congr rfl fun r _ => congrArg ((P.p p r).1 ≫ ·)
      (Finset.sum_congr rfl fun s _ => congrArg (_ ≫ ·) (completedTwice_p_val S P s q))⟩
  hom_inv_id := Karoubi.hom_ext _ _ <| shiftedMat_hom_ext fun p q => by
    have h := congrArg (fun f => (f p q).1) P.idem
    refine (shiftedMat_comp_val _ _ p q).trans ?_
    exact ((shiftedMat_comp_val P.p P.p p q).symm.trans h).trans (completedTwice_p_val S P p q).symm
  inv_hom_id := Karoubi.hom_ext _ _ <| shiftedMat_hom_ext fun p q => by
    have h := congrArg (fun f => (f p q).1) P.idem
    exact (shiftedMat_comp_val _ _ p q).trans ((shiftedMat_comp_val P.p P.p p q).symm.trans h)

/-- The symmetry applied twice to a map gives the map back. -/
theorem completedTwiceIso_natural {P Q : Karoubi (Mat_ (a ⟶ b))} (f : P ⟶ Q) :
    (S.completed a b).map ((S.completed a b).map f.op).op ≫ (completedTwiceIso S Q).hom =
      (completedTwiceIso S P).hom ≫ f :=
  Karoubi.hom_ext _ _ <| shiftedMat_hom_ext fun p q => by
    have h := congrArg (fun g => (g p q).1) ((Karoubi.comp_p f).trans (Karoubi.p_comp f).symm)
    refine (shiftedMat_comp_val ((S.completed a b).map ((S.completed a b).map f.op).op).f
      (twiceMat S Q) p q).trans
      (Eq.trans ?_ ((shiftedMat_comp_val f.f Q.p p q).symm.trans
        (h.trans ((shiftedMat_comp_val P.p f.f p q).trans
          (shiftedMat_comp_val (twiceMat S P) f.f p q).symm))))
    exact Finset.sum_congr rfl fun r _ =>
      congrArg (fun z => z ≫ (Q.p r q).1) (S.dual_dual (f.f p r).1)

end Involution

variable {k : Type u} [Field k] {n m : ℕ}

variable (n) in
/-- **The reflection without the unbounded weights is an involution.** -/
def killedReflectInvolution (lam mu : Fin m → ℤ) :
    (killedReflect (k := k) n lam mu).rightOp ⋙ killedReflect n lam mu ≅
      𝟭 (killedWeight (k := k) n lam ⟶ killedWeight n mu) :=
  NatIso.ofComponents
    (fun P => (toKilled n lam mu).mapIso (completedTwiceIso (glSymmetry k m) P.as))
    fun {P Q} g => by
      obtain ⟨g, rfl⟩ : ∃ t, (objectQuotientFunctor _).map t = g :=
        (objectQuotientFunctor _).map_surjective g
      exact (((toKilled n lam mu).map_comp _ _).symm.trans (congrArg (toKilled n lam mu).map
        (completedTwiceIso_natural (glSymmetry k m) g))).trans ((toKilled n lam mu).map_comp _ _)

variable {lam mu : Fin m → ℤ}

/-- The reflection swaps the two complexes of a comparison. -/
theorem nonempty_killedReflect_swap
    {K L : BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n mu)}
    (e : (killedReflectComplex K).1 ≅ L.1) : Nonempty ((killedReflectComplex L).1 ≅ K.1) :=
  nonempty_negatedComplex_swap (killedReflectInvolution n lam mu) e

/-- Isomorphic complexes have isomorphic shifts. -/
theorem nonempty_killedShifted_mapIso
    {K L : BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n mu)}
    (e : K.1 ≅ L.1) (t : ℤ) : Nonempty ((killedShifted K t).1 ≅ (killedShifted L t).1) :=
  ⟨(shiftFunctor (CochainComplex _ ℤ) t).mapIso
    (((killedShiftFunctor (k := k) n lam mu t).mapHomologicalComplex
      (ComplexShape.up ℤ)).mapIso e)⟩

/-- **The reflection exchanges `T_i 1_λ` and `T_i^{-1} 1_λ`.** -/
theorem nonempty_killedReflect_killedRickard_not (i : Fin (m - 1)) (h : glReflect i lam = mu) :
    ∀ inverse : Bool,
      Nonempty ((killedReflectComplex (killedRickard (k := k) n i lam mu h inverse)).1 ≅
        (killedRickard n i lam mu h (!inverse)).1)
  | false => nonempty_killedReflect_killedRickard i h
  | true => by
    obtain ⟨e⟩ := nonempty_killedReflect_killedRickard (k := k) (n := n) i h
    exact nonempty_killedReflect_swap e

/-- The reflection of a shifted complex is the reflection shifted the other way. -/
theorem nonempty_killedReflect_killedShifted
    (K : BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n mu)) (t : ℤ) :
    Nonempty (HomotopyEquiv (killedReflectComplex (killedShifted K t)).1
      (killedShifted (killedReflectComplex K) (-t)).1) := by
  obtain ⟨a⟩ := nonempty_killedShifted_iso K t
  obtain ⟨b⟩ := nonempty_hcompComplex_shiftHomComplex_left K (killedUnitComplex mu t) t
  obtain ⟨c⟩ := nonempty_killedReflect_hcompComplex (shiftHomComplex K t) (killedUnitComplex mu t)
  obtain ⟨d⟩ := nonempty_negatedComplex_shift (killedReflect (k := k) n lam mu) K.1 t
  obtain ⟨f⟩ := nonempty_killedReflect_single (killedWord (k := k) n [] mu mu rfl t)
  obtain ⟨g⟩ := nonempty_killedReflect_killedWord (k := k) (n := n) [] mu mu rfl (add_neg_cancel t)
  obtain ⟨a'⟩ := nonempty_killedShifted_iso (killedReflectComplex K) (-t)
  obtain ⟨b'⟩ := nonempty_hcompComplex_shiftHomComplex_left (killedReflectComplex K)
    (killedUnitComplex mu (-t)) (-t)
  exact ⟨((killedReflectHomotopyEquiv (L := hcompComplex (shiftHomComplex K t)
    (killedUnitComplex mu t)) (HomotopyEquiv.ofIso (a ≪≫ b.symm))).trans (.ofIso c.symm)).trans
    ((hcompComplexHomotopyEquiv (K' := shiftHomComplex (killedReflectComplex K) (-t)) (.ofIso d)
      ((HomotopyEquiv.ofIso f).trans (singleComplexEquiv g))).trans (.ofIso (b' ≪≫ a'.symm)))⟩

/-- The other strand in front gives the opposite shift. -/
theorem crossingShift_not {N : ℕ} (x y : Strand N) (over : Bool) :
    crossingShift x y (!over) = -crossingShift x y over := by
  cases over <;> cases hx : x.forward <;> cases hy : y.forward <;>
    simp [crossingShift, strandCrossingSign, hx, hy]

/-- **The reflection of a crossing is the crossing with the other strand in front.** -/
theorem nonempty_killedReflect_killedCrossing {N : ℕ} (x y : Strand N) (over : Bool)
    (i : Fin (m - 1)) (h : glReflect i lam = mu) :
    Nonempty (HomotopyEquiv (killedReflectComplex (killedCrossing k n x y over i lam mu h)).1
      (killedCrossing k n x y (!over) i lam mu h).1) := by
  obtain ⟨a⟩ := nonempty_killedCrossing_shifted (k := k) (n := n) x y over h
  obtain ⟨b⟩ := nonempty_killedReflect_killedShifted
    (killedRickard (k := k) n i lam mu h over) (crossingShift x y over)
  obtain ⟨c⟩ := nonempty_killedReflect_killedRickard_not (k := k) (n := n) i h over
  obtain ⟨d⟩ := nonempty_killedCrossing_shifted (k := k) (n := n) x y (!over) h
  rw [crossingShift_not] at d
  obtain ⟨c⟩ := nonempty_killedShifted_mapIso c (-crossingShift x y over)
  exact ⟨((killedReflectHomotopyEquiv (L := killedShifted (killedRickard (k := k) n i lam mu h over)
    (crossingShift x y over)) (.ofIso a)).trans b).trans
      ((HomotopyEquiv.ofIso c).trans (.ofIso d.symm))⟩

/-- A 1-morphism fixed by the reflection, alone in degree `0`, has a fixed complex. -/
theorem nonempty_killedReflect_killedComplex_single (X : GlCompletedHom (k := k) lam mu)
    (e : (killedReflect n lam mu).obj (op ((toKilled (k := k) n lam mu).obj X)) ≅
      (toKilled n lam mu).obj X) :
    Nonempty (HomotopyEquiv
      (killedReflectComplex (killedComplex n _ (isBounded_toKilled_single n X))).1
      (killedComplex n _ (isBounded_toKilled_single n X)).1) := by
  have : HasZeroObject (killedWeight (k := k) n lam ⟶ killedWeight n mu) :=
    hasZeroObject_of_hasFiniteBiproducts _
  let s : HomotopyEquiv (killedComplex n _ (isBounded_toKilled_single n X)).1
      (singleComplex ((toKilled (k := k) n lam mu).obj X)).1 :=
    .ofIso ((HomologicalComplex.singleMapHomologicalComplex (toKilled n lam mu)
      (ComplexShape.up ℤ) 0).app X)
  obtain ⟨a⟩ := nonempty_killedReflect_single ((toKilled (k := k) n lam mu).obj X)
  exact ⟨((killedReflectHomotopyEquiv s).trans
    ((HomotopyEquiv.ofIso a).trans (singleComplexEquiv e))).trans s.symm⟩

/-- The zero 1-morphism is fixed by the reflection. -/
theorem nonempty_killedReflect_zero :
    Nonempty ((killedReflect n lam mu).obj (op ((toKilled (k := k) n lam mu).obj 0)) ≅
      (toKilled n lam mu).obj 0) :=
  ⟨((killedReflect n lam mu).map_isZero ((toKilled n lam mu).map_isZero
    (isZero_zero _)).op).iso ((toKilled n lam mu).map_isZero (isZero_zero _))⟩

/-- The unshifted product of divided powers of a word, or zero, is fixed by the reflection. -/
theorem nonempty_killedReflect_wordObj (w : List (ℤˣ × Fin (m - 1) × ℕ)) :
    Nonempty ((killedReflect n lam mu).obj (op ((toKilled (k := k) n lam mu).obj
        (if hw : lam + Udot.wtDiv (glRoot m) w = mu then glDividedPower w lam mu hw else 0))) ≅
      (toKilled n lam mu).obj
        (if hw : lam + Udot.wtDiv (glRoot m) w = mu then glDividedPower w lam mu hw else 0)) := by
  split
  · rename_i hw
    rw [glDividedPower_eq_glDivPowObj]
    exact ⟨(toKilled n lam mu).mapIso (reflectDivPowIso (glCartan m)
      (fun a b => (ReductiveDatum.gl m).coroot_root a b) (fun a => glQ_self k a)
      (glQ_isWeightedHomogeneous k) w hw (add_zero 0))⟩
  · exact nonempty_killedReflect_zero

/-- The identity complex is fixed by the reflection. -/
theorem nonempty_killedReflect_identityComplex (nu : Fin m → ℤ) :
    Nonempty (HomotopyEquiv (killedReflectComplex (identityComplex (killedWeight (k := k) n nu))).1
      (identityComplex (killedWeight (k := k) n nu)).1) := by
  have h := nonempty_killedReflect_letter (k := k) (n := n) [] nu nu rfl
  rw [killedWord_nil] at h
  exact h

variable {N : ℕ}

/-- The layer with the other strand in front. -/
def mirrorLayer : LinkLayer N → LinkLayer N
  | (p, .inr (.inr (.inr (x, y, over))), q) => (p, .inr (.inr (.inr (x, y, !over))), q)
  | l => l

/-- Mirrored layers lead between the same words. -/
theorem isTanglePath_map_mirrorLayer : ∀ (ls : List (LinkLayer N)) (u v : List (Strand N)),
    IsTanglePath u ls v → IsTanglePath u (ls.map mirrorLayer) v
  | [], _, _, h => h
  | (_, .inl f, _) :: _, _, _, _ => f.elim
  | (_, .inr (.inl _), _) :: ls, _, v, h => ⟨h.1, isTanglePath_map_mirrorLayer ls _ v h.2⟩
  | (_, .inr (.inr (.inl _)), _) :: ls, _, v, h => ⟨h.1, isTanglePath_map_mirrorLayer ls _ v h.2⟩
  | (_, .inr (.inr (.inr _)), _) :: ls, _, v, h => ⟨h.1, isTanglePath_map_mirrorLayer ls _ v h.2⟩

/-- The diagram with the other strand in front at every crossing. -/
def mirrorDiagram (D : LinkDiagram N) : LinkDiagram N :=
  ⟨D.1.map mirrorLayer, isTanglePath_map_mirrorLayer D.1 [] [] D.2⟩

variable (s : ℕ)

/-- A mirrored diagram has forward crossings if the diagram has. -/
theorem isForwardLayer_mirrorDiagram {D : LinkDiagram N} (hD : ∀ l ∈ D.1, IsForwardLayer l) :
    ∀ l ∈ (mirrorDiagram D).1, IsForwardLayer l := by
  intro l hl
  obtain ⟨l, hl', rfl⟩ := List.mem_map.1 hl
  obtain ⟨p, f | x | x | ⟨x, y, over⟩, q⟩ := l
  · exact f.elim
  all_goals exact (hD _ hl' :)

/-- A mirrored diagram fits the stages of the diagram. -/
theorem fitsStage_mirrorDiagram {D : LinkDiagram N} (hD : FitsStage s D.1) :
    FitsStage s (mirrorDiagram D).1 := by
  intro l hl
  obtain ⟨l, hl', rfl⟩ := List.mem_map.1 hl
  obtain ⟨p, f | x | x | ⟨x, y, over⟩, q⟩ := l
  · exact f.elim
  all_goals exact (hD _ hl' :)

/-- The reflection of a cap. -/
theorem nonempty_killedReflect_layer_cap (p q : List (Strand n)) (x : Strand n) :
    Nonempty (HomotopyEquiv
      (killedReflectComplex (killedLayer k s ((p, .inr (.inl x), q) : LinkLayer n))).1
      (killedLayer k s ((p, .inr (.inl x), q) : LinkLayer n)).1) :=
  (nonempty_killedReflect_wordObj _).elim fun e => nonempty_killedReflect_killedComplex_single _ e

/-- The reflection of a cup. -/
theorem nonempty_killedReflect_layer_cup (p q : List (Strand n)) (x : Strand n) :
    Nonempty (HomotopyEquiv
      (killedReflectComplex (killedLayer k s ((p, .inr (.inr (.inl x)), q) : LinkLayer n))).1
      (killedLayer k s ((p, .inr (.inr (.inl x)), q) : LinkLayer n)).1) :=
  (nonempty_killedReflect_wordObj _).elim fun e => nonempty_killedReflect_killedComplex_single _ e

/-- The reflection of a crossing of a diagram. -/
theorem nonempty_killedReflect_layer_cross (p q : List (Strand n)) (x y : Strand n)
    (over : Bool) :
    Nonempty (HomotopyEquiv (killedReflectComplex
        (killedLayer k s ((p, .inr (.inr (.inr (x, y, over))), q) : LinkLayer n))).1
      (killedLayer k s ((p, .inr (.inr (.inr (x, y, !over))), q) : LinkLayer n)).1) := by
  suffices ∀ {lam mu : Fin (2 * s) → ℤ} {K K' : CochainComplex (GlCompletedHom (k := k) lam mu) ℤ}
      (hK : (((toKilled (k := k) n lam mu).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        K).IsBounded)
      (hK' : (((toKilled (k := k) n lam mu).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        K').IsBounded),
      (K = if hp : p.length < 2 * s - 1 then glCrossingComplex x y over ⟨p.length, hp⟩ lam mu
        else (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj 0) →
      (K' = if hp : p.length < 2 * s - 1 then glCrossingComplex x y (!over) ⟨p.length, hp⟩ lam mu
        else (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj 0) →
      Nonempty (HomotopyEquiv (killedReflectComplex (killedComplex n K hK)).1
        (killedComplex n K' hK').1) from this _ _ rfl rfl
  intro lam mu K K' hK hK' e e'
  have zero : ∀ (hK : (((toKilled (k := k) n lam mu).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
        0)).IsBounded),
      Nonempty (HomotopyEquiv (killedReflectComplex (killedComplex n _ hK)).1
        (killedComplex n _ hK).1) := fun _ =>
    nonempty_killedReflect_zero.elim fun z => nonempty_killedReflect_killedComplex_single 0 z
  split at e
  · rename_i hp
    rw [dif_pos hp] at e'
    subst e e'
    by_cases h : glReflect ⟨p.length, hp⟩ lam = mu
    · exact nonempty_killedReflect_killedCrossing x y over ⟨p.length, hp⟩ h
    · revert hK hK'
      simp only [glCrossingComplex, dif_neg h]
      exact fun hK _ => zero hK
  · rename_i hp
    rw [dif_neg hp] at e'
    subst e e'
    exact zero hK

/-- **The reflected complex of a sequence of layers** is that of the mirrored layers. -/
theorem nonempty_killedReflect_pathComplex : ∀ (ls : List (LinkLayer n)) (u v : List (Strand n))
    (h : IsTanglePath u ls v) (h' : IsTanglePath u (ls.map mirrorLayer) v),
    Nonempty (HomotopyEquiv
      (killedReflectComplex (pathComplex (fun u => killedWeight (k := k) n (stageWeight s u))
        (killedLayer k s) ls u v h)).1
      (pathComplex (fun u => killedWeight (k := k) n (stageWeight s u)) (killedLayer k s)
        (ls.map mirrorLayer) u v h').1)
  | [], u, v, h, h' => by
    obtain rfl : u = v := h
    exact nonempty_killedReflect_identityComplex _
  | l :: ls, u, v, h, h' => by
    obtain ⟨p, f | x | x | ⟨x, y, over⟩, q⟩ := l
    · exact f.elim
    · obtain ⟨rfl, hp⟩ := h
      obtain ⟨a⟩ := nonempty_killedReflect_layer_cap (k := k) s p q x
      obtain ⟨b⟩ := nonempty_killedReflect_pathComplex ls _ v hp h'.2
      obtain ⟨c⟩ := nonempty_killedReflect_hcompComplex (killedLayer k s _)
        (pathComplex (fun u => killedWeight (k := k) n (stageWeight s u)) (killedLayer k s) ls _ v
          hp)
      exact ⟨(HomotopyEquiv.ofIso c.symm).trans (hcompComplexHomotopyEquiv a b)⟩
    · obtain ⟨rfl, hp⟩ := h
      obtain ⟨a⟩ := nonempty_killedReflect_layer_cup (k := k) s p q x
      obtain ⟨b⟩ := nonempty_killedReflect_pathComplex ls _ v hp h'.2
      obtain ⟨c⟩ := nonempty_killedReflect_hcompComplex (killedLayer k s _)
        (pathComplex (fun u => killedWeight (k := k) n (stageWeight s u)) (killedLayer k s) ls _ v
          hp)
      exact ⟨(HomotopyEquiv.ofIso c.symm).trans (hcompComplexHomotopyEquiv a b)⟩
    · obtain ⟨rfl, hp⟩ := h
      obtain ⟨a⟩ := nonempty_killedReflect_layer_cross (k := k) s p q x y over
      obtain ⟨b⟩ := nonempty_killedReflect_pathComplex ls _ v hp h'.2
      obtain ⟨c⟩ := nonempty_killedReflect_hcompComplex (killedLayer k s _)
        (pathComplex (fun u => killedWeight (k := k) n (stageWeight s u)) (killedLayer k s) ls _ v
          hp)
      exact ⟨(HomotopyEquiv.ofIso c.symm).trans (hcompComplexHomotopyEquiv a b)⟩

/-- **The reflected complex of a diagram** is that of the mirror diagram. -/
theorem nonempty_killedReflect_killedDiagram (D : LinkDiagram n) :
    Nonempty (HomotopyEquiv (killedReflectComplex (killedDiagram k s D)).1
      (killedDiagram k s (mirrorDiagram D)).1) :=
  nonempty_killedReflect_pathComplex s D.1 [] [] D.2 _

/-- **A functor after the reflection** has on the complex of a diagram its values on the complex
of the mirror diagram. -/
theorem nonempty_image_killedDiagram (D : LinkDiagram n) {E : Type v} [Category.{w} E]
    [Preadditive E]
    (P : (killedWeight (k := k) n (stageWeight s ([] : List (Strand n))) ⟶
      killedWeight n (stageWeight s ([] : List (Strand n)))) ⥤ E) [P.Additive] :
    Nonempty (HomotopyEquiv
      (((killedReflect n _ _ ⋙ P).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.opEquivalence _).functor.obj (op (killedDiagram k s D).1)))
      ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (killedDiagram k s (mirrorDiagram D)).1)) := by
  obtain ⟨e⟩ := nonempty_killedReflect_killedDiagram (k := k) s D
  obtain ⟨f⟩ := nonempty_mapHomologicalComplex_op (killedReflect (k := k) n _ _) P
    (killedDiagram k s D).1
  exact ⟨(HomotopyEquiv.ofIso f).trans (P.mapHomotopyEquiv e)⟩

/-- **The homology of a functor after the reflection** on the complex of a diagram is that of the
functor on the complex of the mirror diagram. -/
theorem nonempty_homology_image_killedDiagram (D : LinkDiagram n)
    (P : (killedWeight (k := k) n (stageWeight s ([] : List (Strand n))) ⟶
      killedWeight n (stageWeight s ([] : List (Strand n)))) ⥤ ModuleCat.{v} k) [P.Additive]
    (i : ℤ) :
    Nonempty ((((killedReflect n _ _ ⋙ P).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.opEquivalence _).functor.obj (op (killedDiagram k s D).1))).homology i
          ≃ₗ[k]
      (((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (killedDiagram k s (mirrorDiagram D)).1).homology i)) := by
  obtain ⟨e⟩ := nonempty_image_killedDiagram (k := k) s D P
  exact ⟨(e.toHomologyIso i).toLinearEquiv⟩

variable {s}

open MatrixFactorization in
/-- **The image of the complex of a diagram under a covariant functor** is a complex of the
products over the tuples of states of any spaces that are the values at the summands in their
degrees, with the images of the differentials between them. -/
theorem exists_mappedEquiv (D : LinkDiagram n) (hD : ∀ l ∈ D.1, IsForwardLayer l)
    (P : (killedWeight (k := k) n (stageWeight s ([] : List (Strand n))) ⟶
      killedWeight n (stageWeight s ([] : List (Strand n)))) ⥤ ModuleCat.{v} k) [P.Additive]
    {W : ℤ → PathState D.1 → Type w} [∀ i τ, AddCommGroup (W i τ)] [∀ i τ, Module k (W i τ)]
    (e : ∀ i τ, pathDegree τ = i → (P.obj (pathTerm k s D.1 [] [] D.2 τ) ≃ₗ[k] W i τ))
    (h₀ : ∀ i τ, pathDegree τ ≠ i → Subsingleton (W i τ))
    (S : ∀ i τ τ', W i τ →ₗ[k] W (i + 1) τ')
    (hS : ∀ i τ τ' (h : pathDegree τ = i) (h' : pathDegree τ' = i + 1)
      (x : P.obj (pathTerm k s D.1 [] [] D.2 τ)),
      S i τ τ' (e i τ h x) = e (i + 1) τ' h' (P.map (pathStep k s D.1 [] [] D.2 τ τ') x)) :
    ∃ Ψ : ∀ i, ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (killedDiagram k s D).1).X i ≃ₗ[k] ∀ τ, W i τ,
      ∀ i y τ', Ψ (i + 1) (((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (killedDiagram k s D).1).d i (i + 1) y) τ' = ∑ τ, S i τ τ' (Ψ i y τ) := by
  obtain ⟨A, eA, hdeg, -, hmat⟩ := exists_pathSplitting (k := k) (s := s) D.1 [] [] D.2 hD
  let B := (A.ofObjIso eA).map P
  have hBdeg : ∀ τ, B.deg τ = pathDegree τ := hdeg
  have hBmat : ∀ τ τ', B.mat τ τ' = P.map (pathStep k s D.1 [] [] D.2 τ τ') := fun τ τ' =>
    (Splitting.map_mat _ P τ τ').trans
      (congrArg P.map ((Splitting.mat_ofObjIso A eA τ τ').trans (hmat τ τ')))
  refine ⟨fun i => B.piEquiv (fun i τ h => e i τ ((hBdeg τ).symm.trans h))
    (fun i τ h => h₀ i τ fun h' => h ((hBdeg τ).trans h')) i, fun i y τ' => ?_⟩
  refine B.piEquiv_d _ _ S (fun i τ τ' h h' x => ?_) i y τ'
  rw [hBmat]
  exact hS i τ τ' _ _ x

end FoamCat

end
