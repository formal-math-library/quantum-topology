import Canon.Lemmas.TensorCat.VecG.Pivotal
import Canon.Lemmas.StringNet.LoopUnit
import Canon.StringNet.Loop
import Canon.Lemmas.StringNet.ListMap

/-!
# The value of a map of lines in graded vector spaces

For graded vector spaces with trivial cocycle a map between objects with one basis vector is a
scalar. This scalar is multiplicative for composition and tensor products and is `1` on all the
structure maps, so it evaluates every picture drawn with such objects.

## Main results

* `FurtherTheory.StringNet.entrySum_comp`, `entrySum_tensorHom`, `entrySum_rightAdjointMate`:
  the scalar is multiplicative and unchanged by duals.
* `FurtherTheory.StringNet.entrySum_cornerVertex`: adding loops to a vertex keeps the scalar.
-/

universe u v t

namespace FurtherTheory.StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat TensorCat.VecG _root_.StringNet

variable {k : Type u} [CommRing k] {G : Type v} [Group G]

/-- Graded vector spaces of the group `G` with the trivial cocycle. -/
abbrev TrivialVecG (k : Type u) [CommRing k] (G : Type v) [Group G] :=
  VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)

/-- The sum of all matrix entries of a morphism. -/
def entrySum {X Y : TrivialVecG k G} (f : X ⟶ Y) : k :=
  ∑ i, ∑ j, mat f i j

/-- An object with exactly one basis vector. -/
def IsLine (X : TrivialVecG k G) : Prop :=
  Fintype.card X.ι = 1

/-- A tensor product of lines is a line. -/
theorem IsLine.tensor {X Y : TrivialVecG k G} (hX : IsLine X) (hY : IsLine Y) : IsLine (X ⊗ Y) := by
  change Fintype.card (X.ι × Y.ι) = 1
  rw [Fintype.card_prod, hX, hY]

/-- The unit object is a line. -/
theorem isLine_unit : IsLine (𝟙_ (TrivialVecG k G)) := rfl

/-- The dual of a line is a line. -/
theorem IsLine.rightDual {X : TrivialVecG k G} (hX : IsLine X) : IsLine ((Xᘁ : TrivialVecG k G)) :=
    hX

/-- A signed line is a line. -/
theorem IsLine.signed {X : TrivialVecG k G} (hX : IsLine X) (b : Bool) : IsLine (signed b X) := by
  cases b <;> exact hX

/-- A product of lines is a line. -/
theorem isLine_listObj {L : Type t} (o : L → TrivialVecG k G) (h : ∀ x, IsLine (o x)) :
    ∀ l : List L, IsLine (listObj o l)
  | [] => isLine_unit
  | x :: l => (h x).tensor (isLine_listObj o h l)

/-- The value of a composite through a line is the product of the values. -/
theorem entrySum_comp {X Y Z : TrivialVecG k G} (f : X ⟶ Y) (g : Y ⟶ Z) (hY : IsLine Y) :
    entrySum (f ≫ g) = entrySum f * entrySum g := by
  obtain ⟨j, hj⟩ := Fintype.card_eq_one_iff.1 hY
  have hsum : ∀ F : Y.ι → k, ∑ x, F x = F j := fun F =>
    Fintype.sum_eq_single j fun x hx => absurd (hj x) hx
  have hc : ∀ i l, mat (f ≫ g) i l = mat f i j * mat g j l := fun i l =>
    (mat_comp_apply f g i l).trans (hsum _)
  simp only [entrySum, hc, hsum]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm

/-- The value of a tensor product is the product of the values. -/
theorem entrySum_tensorHom {X Y X' Y' : TrivialVecG k G} (f : X ⟶ Y) (g : X' ⟶ Y') :
    entrySum (f ⊗ₘ g) = entrySum f * entrySum g := by
  change ∑ p : X.ι × X'.ι, ∑ q : Y.ι × Y'.ι, mat f p.1 q.1 * mat g p.2 q.2 = _
  simp only [entrySum]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- The identity of a line has value `1`. -/
theorem entrySum_id {X : TrivialVecG k G} (hX : IsLine X) : entrySum (𝟙 X) = 1 := by
  change ∑ i : X.ι, ∑ j : X.ι, (1 : Matrix X.ι X.ι k) i j = 1
  simp [Matrix.one_apply, show Fintype.card X.ι = 1 from hX]

/-- An identification of lines has value `1`. -/
theorem entrySum_eqToHom {X Y : TrivialVecG k G} (h : X = Y) (hX : IsLine X) : entrySum (eqToHom h)
    = 1 := by
  subst h; exact entrySum_id hX

/-- Whiskering with a line keeps the value. -/
theorem entrySum_whiskerLeft {X Y Z : TrivialVecG k G} (f : Y ⟶ Z) (hX : IsLine X) :
    entrySum (X ◁ f) = entrySum f := by
  rw [← id_tensorHom, entrySum_tensorHom, entrySum_id hX, one_mul]

/-- Whiskering with a line keeps the value. -/
theorem entrySum_whiskerRight {X Y Z : TrivialVecG k G} (f : Y ⟶ Z) (hX : IsLine X) :
    entrySum (f ▷ X) = entrySum f := by
  rw [← tensorHom_id, entrySum_tensorHom, entrySum_id hX, mul_one]

/-- The inverse of an isomorphism of lines with value `1` has value `1`. -/
theorem entrySum_iso_inv {X Y : TrivialVecG k G} (e : X ≅ Y) (hX : IsLine X) (hY : IsLine Y)
    (h : entrySum e.hom = 1) : entrySum e.inv = 1 := by
  have := congrArg entrySum e.hom_inv_id
  rwa [entrySum_comp _ _ hY, h, one_mul, entrySum_id hX] at this

/-- The value of a monomial morphism is the sum of its scalars. -/
theorem entrySum_mono {X Y : TrivialVecG k G} (e : X.ι ≃ Y.ι) (he : Obj.DegPreserving X Y e) (s :
    X.ι → k) :
    entrySum (mono e he s) = ∑ i, s i := by
  simp [entrySum, mat_mono_apply]

/-- The associators of lines have value `1`. -/
theorem entrySum_associator {X Y Z : TrivialVecG k G} (hX : IsLine X) (hY : IsLine Y) (hZ : IsLine
    Z) :
    entrySum (α_ X Y Z).hom = 1 ∧ entrySum (α_ X Y Z).inv = 1 := by
  have h : entrySum (α_ X Y Z).hom = 1 := by
    refine (entrySum_mono _ (degPreserving_prodAssoc X Y Z) _).trans ?_
    simp [show Fintype.card ((X.ι × Y.ι) × Z.ι) = 1 from (hX.tensor hY).tensor hZ]
  exact ⟨h, entrySum_iso_inv _ ((hX.tensor hY).tensor hZ) (hX.tensor (hY.tensor hZ)) h⟩

/-- The left unitors of lines have value `1`. -/
theorem entrySum_leftUnitor {X : TrivialVecG k G} (hX : IsLine X) :
    entrySum (λ_ X).hom = 1 ∧ entrySum (λ_ X).inv = 1 := by
  have h : entrySum (λ_ X).hom = 1 := by
    refine (entrySum_mono _ (degPreserving_punitProd X) _).trans ?_
    simp [show Fintype.card (PUnit × X.ι) = 1 from isLine_unit.tensor hX]
  exact ⟨h, entrySum_iso_inv _ (isLine_unit.tensor hX) hX h⟩

/-- The right unitors of lines have value `1`. -/
theorem entrySum_rightUnitor {X : TrivialVecG k G} (hX : IsLine X) :
    entrySum (ρ_ X).hom = 1 ∧ entrySum (ρ_ X).inv = 1 := by
  have h : entrySum (ρ_ X).hom = 1 := by
    refine (entrySum_mono _ (degPreserving_prodPUnit X) _).trans ?_
    simp [show Fintype.card (X.ι × PUnit) = 1 from hX.tensor isLine_unit]
  exact ⟨h, entrySum_iso_inv _ (hX.tensor isLine_unit) hX h⟩

/-- The coevaluation of a line has value `1`. -/
theorem entrySum_coevaluation {X : TrivialVecG k G} (hX : IsLine X) :
    entrySum (η_ X (Xᘁ : TrivialVecG k G)) = 1 := by
  change ∑ u : PUnit, ∑ p : X.ι × X.ι, mat (η_ X (Xᘁ : TrivialVecG k G)) u p = 1
  obtain ⟨j, hj⟩ := Fintype.card_eq_one_iff.1 hX
  rw [Fintype.sum_unique, Fintype.sum_eq_single (j, j) fun p hp =>
    absurd (Prod.ext (hj p.1) (hj p.2)) hp, mat_rightCoev, if_pos rfl]

/-- The evaluation of a line has value `1`. -/
theorem entrySum_evaluation {X : TrivialVecG k G} (hX : IsLine X) :
    entrySum (ε_ X (Xᘁ : TrivialVecG k G)) = 1 := by
  change ∑ p : X.ι × X.ι, ∑ u : PUnit, mat (ε_ X (Xᘁ : TrivialVecG k G)) p u = 1
  obtain ⟨j, hj⟩ := Fintype.card_eq_one_iff.1 hX
  rw [Fintype.sum_eq_single (j, j) fun p hp => absurd (Prod.ext (hj p.1) (hj p.2)) hp,
    Fintype.sum_unique, mat_rightEv, if_pos rfl]
  simp [evScalar]

/-- The pivotal isomorphism of a line has value `1`. -/
theorem entrySum_pivotalIso {X : TrivialVecG k G} (hX : IsLine X) :
    entrySum (PivotalCategoryB.pivotalIso X).hom = 1 ∧
      entrySum (PivotalCategoryB.pivotalIso X).inv = 1 := by
  have h : entrySum (PivotalCategoryB.pivotalIso X).hom = 1 := by
    rw [pivotalIso_hom_eq, entrySum_mono]
    simp [evScalar, show Fintype.card X.ι = 1 from hX]
  exact ⟨h, entrySum_iso_inv _ hX hX.rightDual.rightDual h⟩

/-- A morphism and its dual have the same value. -/
theorem entrySum_rightAdjointMate {X Y : TrivialVecG k G} (f : X ⟶ Y) : entrySum (fᘁ) = entrySum f
    := by
  rw [rightAdjointMate_eq_transposeHom]
  exact Finset.sum_comm

/-- The value of a product of morphisms over a list. -/
theorem entrySum_listMap {L : Type t} {o o' : L → TrivialVecG k G} (g : ∀ x, o x ⟶ o' x) :
    ∀ l : List L, entrySum (listMap g l) = (l.map fun x => entrySum (g x)).prod
  | [] => entrySum_id isLine_unit
  | x :: l => by
    rw [listMap_cons, entrySum_tensorHom, entrySum_listMap g l, List.map_cons, List.prod_cons]

/-- A strand next to unit loops is identified with value `1`. -/
theorem entrySum_unitLegIso {X : TrivialVecG k G} (hX : IsLine X) :
    entrySum (unitLegIso (TrivialVecG k G) X).hom = 1 ∧ entrySum (unitLegIso (TrivialVecG k G)
        X).inv = 1 := by
  have hu : IsLine (unitDual (TrivialVecG k G)) := isLine_unit.rightDual
  have h : entrySum (unitLegIso (TrivialVecG k G) X).hom = 1 := by
    have hd : entrySum (unitDualIso (TrivialVecG k G)).hom = 1 := by
      have h := congrArg entrySum (unitDualIso_hom_whiskerRight_comp (C := (TrivialVecG k G)))
      rwa [entrySum_comp _ _ (isLine_unit.tensor isLine_unit), entrySum_whiskerRight _ isLine_unit,
        (entrySum_rightUnitor isLine_unit).1, mul_one, entrySum_evaluation isLine_unit] at h
    simp [unitLegIso, entrySum_comp, entrySum_whiskerRight, IsLine.tensor, isLine_unit, hu, hX,
      entrySum_leftUnitor, entrySum_rightUnitor, entrySum_iso_inv _ hu isLine_unit hd]
  exact ⟨h, entrySum_iso_inv _ hX ((hu.tensor hX).tensor isLine_unit) h⟩

section Dress

/-- Threading lines between legs has value `1`. -/
theorem entrySum_thread {ι : Type t} {A P S : ι → TrivialVecG k G} (hA : ∀ i, IsLine (A i))
    (hP : ∀ i, IsLine (P i)) (hS : ∀ i, IsLine (S i)) (s : ι → ι)
    (κ : ∀ i, 𝟙_ (TrivialVecG k G) ⟶ S i ⊗ P (s i)) (hκ : ∀ i, entrySum (κ i) = 1) :
    ∀ (n : ℕ) (i : ι), entrySum (thread (A := A) (P := P) (S := S) s κ n i) = 1
  | 0, i => by
    change entrySum ((ρ_ (P i)).hom ≫ (λ_ (P i)).inv) = 1
    rw [entrySum_comp _ _ (hP i), (entrySum_rightUnitor (hP i)).1,
      (entrySum_leftUnitor (hP i)).2, mul_one]
  | n + 1, i => by
    have hW : IsLine (listObj A (List.iterate s (s i) n)) := isLine_listObj A hA _
    have hW' : IsLine (listObj (fun j => (P j ⊗ A j) ⊗ S j) (List.iterate s (s i) n)) :=
      isLine_listObj _ (fun j => ((hP j).tensor (hA j)).tensor (hS j)) _
    have hPA := (hP i).tensor (hA i)
    have hSP := (hS i).tensor ((hP (s i)).tensor hW)
    change entrySum (threadStep (κ i) (thread (A := A) (P := P) (S := S) s κ n (s i))) = 1
    simp (maxDischargeDepth := 12) only [mul_one, threadStep, insertCorner, entrySum_comp,
        entrySum_whiskerLeft, entrySum_whiskerRight,
      entrySum_thread hA hP hS s κ hκ n (s i), hκ, entrySum_associator, entrySum_leftUnitor,
          IsLine.tensor,
      isLine_unit, hA, hP, hS, hW, hW', hPA, hSP]

end Dress

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}

/-- A strand between loops of lines is a line. -/
theorem IsLine.loopColour {a : V → TrivialVecG k G} {X : E → TrivialVecG k G} (ha : ∀ w, IsLine (a
    w))
    (hX : ∀ e, IsLine (X e)) (e : E) : IsLine (loopColour o a X e) :=
  ((ha _).rightDual.tensor (hX e)).tensor (ha _)

/-- The turned strand between lines has value `1`. -/
theorem entrySum_negConv {T Z H : TrivialVecG k G} (hT : IsLine T) (hZ : IsLine Z) (hH : IsLine H) :
    entrySum (negConv T Z H) = 1 := by
  have h1 := hT.rightDual
  have h2 := hZ.rightDual
  have h3 := hH.rightDual
  simp (maxDischargeDepth := 12) only [mul_one, negConv, negPairing, pivotalEvaluation,
      entrySum_comp, entrySum_whiskerLeft,
    entrySum_whiskerRight, entrySum_associator, entrySum_leftUnitor, entrySum_rightUnitor,
    entrySum_coevaluation, entrySum_evaluation, entrySum_pivotalIso, IsLine.tensor,
    IsLine.rightDual, isLine_unit, hT, hZ, hH, h1, h2, h3]

/-- The identification of a dressed leg has value `1`. -/
theorem entrySum_loopConv {a : V → TrivialVecG k G} {X : E → TrivialVecG k G} (ha : ∀ w, IsLine (a
    w))
    (hX : ∀ e, IsLine (X e)) (d : D) : entrySum (loopConv o a X d) = 1 := by
  have key : ∀ (b : Bool) (h : o.1 d = b), entrySum (loopConvAux o a X d b h) = 1 := by
    intro b h
    cases b
    · change entrySum (negConv _ _ _ ≫ eqToHom _) = 1
      rw [entrySum_comp _ _ ((((ha _).rightDual.tensor (hX _)).tensor (ha _)).rightDual),
        entrySum_negConv (ha _) (hX _) (ha _), one_mul, entrySum_eqToHom]
      exact (((ha _).rightDual.tensor (hX _)).tensor (ha _)).rightDual
    · unfold loopConvAux
      apply entrySum_eqToHom
      exact ((ha _).rightDual.tensor (hX _)).tensor (ha _)
  exact key _ rfl

/-- Adding loops to a vertex keeps the scalar. -/
theorem entrySum_cornerVertex (base : F → D) {a : V → TrivialVecG k G} {X : E → TrivialVecG k G}
    (ha : ∀ w, IsLine (a w)) (hX : ∀ e, IsLine (X e)) (f : F)
    (ψ : 𝟙_ (TrivialVecG k G) ⟶ boundaryWord M o base X f) :
    entrySum (cornerVertex o base a (fun _ => η_ _ _) X f ψ) = entrySum ψ := by
  let A : D → (TrivialVecG k G) := leg M o X
  let P : D → (TrivialVecG k G) := fun d => (a (M.vert d))ᘁ
  let S : D → (TrivialVecG k G) := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d))
  have hA : ∀ d, IsLine (A d) := fun d => (hX _).signed _
  have hP : ∀ d, IsLine (P d) := fun d => (ha _).rightDual
  have hS : ∀ d, IsLine (S d) := fun d => ha _
  have hl : IsLine (listObj (fun d => (P d ⊗ A d) ⊗ S d) (walk M (base f))) :=
    isLine_listObj _ (fun d => ((hP d).tensor (hA d)).tensor (hS d)) _
  have hw : IsLine (listObj A (walk M (base f))) := isLine_listObj _ hA _
  have hth := entrySum_thread hA hP hS (⇑(M.rot⁻¹ * M.flip))
    (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _)
    (fun d => entrySum_coevaluation (ha _)) (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f))
    (base f)
  rw [cornerVertex, entrySum_comp _ _ hl, entrySum_listMap,
    List.prod_eq_one (fun x hx => by
      obtain ⟨d, -, rfl⟩ := List.mem_map.1 hx
      exact entrySum_loopConv ha hX d), mul_one]
  unfold walk at hl hw
  simp (maxDischargeDepth := 12) only [mul_one, one_mul, cornerDress, dressWord,
      pivotalCoevaluation, entrySum_comp, entrySum_whiskerLeft,
    entrySum_whiskerRight, entrySum_associator, entrySum_rightUnitor, entrySum_coevaluation,
    entrySum_evaluation, entrySum_pivotalIso, entrySum_eqToHom, IsLine.tensor, IsLine.rightDual,
    isLine_unit, A, P, S, hP, hl, hw, ha, hth]

end FurtherTheory.StringNet
