/-
The functor from the dotted Temperley–Lieb category to the annulus is monoidal.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.GenFunctor
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Monoidal
import Canon.Lemmas.FurtherNotions.AnnularCobordism.RoundNest
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Strands
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# Rotating diagrams around the hole is monoidal

The dotted Temperley–Lieb category maps to the Bar-Natan category of the annulus: diagrams go to
their surfaces of revolution.  Diagrams side by side go to surfaces inside each other, so the
functor is monoidal.  In `DottedTL k` the strands of the second factor of a tensor product stand on
the left, that is, inside, and in the annulus the first factor is the one inside; so the functor
starts from the monoidal opposite.

## Main definitions

* `FurtherNotions.AnnularCobordism.coreMonoidal`: the monoidal structure of the functor.

## Main results

* `FurtherNotions.AnnularCobordism.nestMor_comp_rightOf`,
  `FurtherNotions.AnnularCobordism.nestMor_comp_leftOf`: strands beside a diagram are circles outside
  and inside its surface.
* `FurtherNotions.AnnularCobordism.exists_monoidalFunctor`: the fully faithful monoidal functor.
-/

open Set TopologicalSpace CategoryTheory MonoidalCategory FoamCat FoamCat.DottedTL

noncomputable section

namespace FurtherNotions.AnnularCobordism

open DottedSurface Block

/-! ### Circles inside each other -/

/-- `n` circles inside `l` circles are `N = n + l` circles. -/
theorem isStretch_round_of_eq {n l N : ℕ} (h : N = n + l) :
    ((roundCurve n).nest (roundCurve l)).IsStretch (copair (fun r => r) fun r => n + r)
      (roundCurve N) := h ▸ isStretch_round n l

/-- No circles are the empty curve. -/
theorem isStretch_empty : (∅ : Curve annulus).IsStretch (fun r => r) (roundCurve 0) := by
  have : (∅ : Curve annulus) = roundCurve 0 := Curve.ext (by
    show ∅ = circles 0
    simp [circles])
  rw [this]
  exact Curve.isStretch_id _

/-- Equal numbers of circles. -/
theorem isStretch_of_eq {n m : ℕ} (h : n = m) :
    (roundCurve n).IsStretch (fun r => r) (roundCurve m) := h ▸ Curve.isStretch_id _

variable {k : Type} [CommRing k]

/-- The two ways to put `n`, `m` and `l` circles inside each other. -/
theorem nestMor_round_assoc {n m l N M P Q : ℕ} (hN : N = n + m) (hM : M = m + l) (hP : P = N + l)
    (hQ : Q = n + M) :
    comp _ _ _ (nestMor _ _ _ _ (stretchMor k (isStretch_round_of_eq hN))
        (cls k (cylinder (roundCurve l)))) (comp _ _ _ (stretchMor k (isStretch_round_of_eq hP))
          (stretchMor k (isStretch_of_eq (by omega : P = Q)))) =
      comp _ _ _ (stretchMor k ((roundCurve n).isStretch_assoc (roundCurve m) (roundCurve l)))
        (comp _ _ _ (nestMor _ _ _ _ (cls k (cylinder (roundCurve n)))
          (stretchMor k (isStretch_round_of_eq hM)))
          (stretchMor k (isStretch_round_of_eq hQ))) := by
  rw [← stretchMor_id, ← stretchMor_id, nestMor_stretchMor, nestMor_stretchMor, stretchMor_comp,
    stretchMor_comp, stretchMor_comp, stretchMor_comp]
  refine stretchMor_congr _ _ fun z hz => ?_
  have hpos : ∀ (j : ℕ) {r : ℝ}, 0 < r → 0 < (j : ℝ) + r := fun j r hr =>
    add_pos_of_nonneg_of_pos j.cast_nonneg hr
  rcases Curve.norm_of_mem_nest hz with ⟨w, hw, -, h⟩ | ⟨w, hw, hw0, h⟩
  · rcases Curve.norm_of_mem_nest hw with ⟨v, hv, hv0, h'⟩ | ⟨v, hv, hv0, h'⟩
    · simp (maxDischargeDepth := 4) [h, h', assocRadii, copair_inward, inward_pos, hv0]
    · simp (maxDischargeDepth := 4) [h, h', assocRadii, copair_inward, copair_outward, inward_pos,
        outward_pos, hv0, hpos]
  · simp [h, assocRadii, copair_outward, outward_pos, hw0, hpos, hN, add_assoc]

/-- No circles inside `n` circles. -/
theorem nestMor_round_leftUnitor {n N : ℕ} (hN : N = 0 + n) :
    stretchMor k (roundCurve n).isStretch_leftUnitor =
      comp _ _ _ (nestMor _ _ _ _ (stretchMor k isStretch_empty) (cls k (cylinder (roundCurve n))))
        (comp _ _ _ (stretchMor k (isStretch_round_of_eq hN))
          (stretchMor k (isStretch_of_eq (hN.trans n.zero_add)))) := by
  rw [← stretchMor_id, nestMor_stretchMor, stretchMor_comp, stretchMor_comp]
  refine stretchMor_congr _ _ fun z hz => ?_
  rcases Curve.norm_of_mem_nest hz with ⟨w, hw, -, h⟩ | ⟨w, hw, hw0, h⟩
  · exact hw.elim
  · simp [h, copair_outward, hw0]

/-- No circles outside of `n` circles. -/
theorem nestMor_round_rightUnitor {n N : ℕ} (hN : N = n + 0) :
    stretchMor k (roundCurve n).isStretch_rightUnitor =
      comp _ _ _ (nestMor _ _ _ _ (cls k (cylinder (roundCurve n))) (stretchMor k isStretch_empty))
        (comp _ _ _ (stretchMor k (isStretch_round_of_eq hN))
          (stretchMor k (isStretch_of_eq (hN.trans n.add_zero)))) := by
  rw [← stretchMor_id, nestMor_stretchMor, stretchMor_comp, stretchMor_comp]
  refine stretchMor_congr _ _ fun z hz => ?_
  rcases Curve.norm_of_mem_nest hz with ⟨w, hw, hw0, h⟩ | ⟨w, hw, -⟩
  · simp [h, copair_inward, hw0]
  · exact hw.elim

/-! ### Diagrams inside each other -/

/-- A generator inside `l` circles. -/
theorem nestMor_genSurface_comp {n m l : ℕ} (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m) (hn' : a + g.dom + (b + l) = n + l)
    (hm' : a + g.cod + (b + l) = m + l) :
    comp _ _ _ (nestMor _ _ _ _ (cls k (genSurface g a b hn hm)) (cls k (cylinder (roundCurve l))))
        (stretchMor k (isStretch_round m l)) =
      comp _ _ _ (stretchMor k (isStretch_round n l)) (cls k (genSurface g a (b + l) hn' hm')) := by
  obtain ⟨ε, hε, h⟩ := exists_collar_list (layer a (genBlock g) b)
  rw [nestMor_cls]
  refine (stretchMor_comp_cls (isStretch_genSurface_nest g a b hn hm hn' hm') (isStretch_round n l)
    (isStretch_round m l) hε (fun q _ hq => ?_) fun q _ hq => ?_).symm
  · rw [((h 0 q.2).1 hq).1, dom_layer, dom_genBlock, hn]
  · rw [((h 0 q.2).2 hq).1, cod_layer, cod_genBlock, hm]

/-- A generator outside of `l` circles. -/
theorem nestMor_cylinder_comp {n m l : ℕ} (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m) (hn' : l + a + g.dom + b = l + n) (hm' : l + a + g.cod + b = l + m) :
    comp _ _ _ (nestMor _ _ _ _ (cls k (cylinder (roundCurve l))) (cls k (genSurface g a b hn hm)))
        (stretchMor k (isStretch_round l m)) =
      comp _ _ _ (stretchMor k (isStretch_round l n)) (cls k (genSurface g (l + a) b hn' hm')) := by
  rw [nestMor_cls]
  exact (stretchMor_comp_cls (isStretch_nest_genSurface g a b hn hm hn' hm') (isStretch_round l n)
    (isStretch_round l m) one_pos (fun _ _ _ => rfl) fun _ _ _ => rfl).symm

variable {F : ∀ n m : ℕ, (obj k n ⟶ obj k m) →ₗ[k] Mor k (roundCurve n) (roundCurve m)}
  (hid : ∀ n, F n n (𝟙 _) = cls k (cylinder (roundCurve n)))
  (hcomp : ∀ {n m l : ℕ} (f : obj k n ⟶ obj k m) (g : obj k m ⟶ obj k l),
    F n l (f ≫ g) = comp _ _ _ (F n m f) (F m l g))
  (hgen : ∀ {n m : ℕ} (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n) (hm : a + g.cod + b = m),
    F n m (gen g a b hn hm) = cls k (genSurface g a b hn hm))

section

include hid hcomp hgen

/-- **Strands on the right are circles outside**, for a functor that takes the generators to their
surfaces of revolution. -/
theorem nestMor_comp_rightOf {n m : ℕ} (l : ℕ) (f : obj k n ⟶ obj k m) :
    comp _ _ _ (nestMor _ _ _ _ (F n m f) (cls k (cylinder (roundCurve l))))
        (stretchMor k (isStretch_round m l)) =
      comp _ _ _ (stretchMor k (isStretch_round n l)) (F _ _ (AnnularCob.rightOf l f)) := by
  induction f using AnnularCob.hom_induction with
  | id n =>
    rw [AnnularCob.rightOf_id, hid, hid, nestMor_cls, cylinder_nest]
    exact (Category.id_comp (X := (⟨_⟩ : BarNatan k annulus)) (Y := ⟨_⟩) _).trans
      (Category.comp_id (X := (⟨_⟩ : BarNatan k annulus)) (Y := ⟨_⟩) _).symm
  | zero n m => simp only [AnnularCob.rightOf_zero, map_zero, LinearMap.zero_apply]
  | add n m f g hf hg =>
    rw [AnnularCob.rightOf_add]
    simp only [map_add, LinearMap.add_apply, hf, hg]
  | smul n m c f hf =>
    rw [AnnularCob.rightOf_smul]
    simp only [map_smul, LinearMap.smul_apply, hf]
  | gen n n' m g a b hn hn' f hf =>
    have e : cls k (cylinder (roundCurve l)) =
        comp _ _ _ (cls k (cylinder (roundCurve l))) (cls k (cylinder (roundCurve l))) :=
      (Category.id_comp (X := (⟨_⟩ : BarNatan k annulus)) (Y := ⟨_⟩) _).symm
    rw [AnnularCob.rightOf_comp, hcomp, hcomp, e, nestMor_comp, comp_assoc, hf, ← comp_assoc,
      AnnularCob.rightOf_gen l g a b hn hn' (by omega) (by omega), hgen, hgen,
      nestMor_genSurface_comp g a b hn hn' (by omega) (by omega), comp_assoc]

/-- **Strands on the left are circles inside**, for a functor that takes the generators to their
surfaces of revolution. -/
theorem nestMor_comp_leftOf {n m : ℕ} (l : ℕ) (f : obj k n ⟶ obj k m) :
    comp _ _ _ (nestMor _ _ _ _ (cls k (cylinder (roundCurve l))) (F n m f))
        (stretchMor k (isStretch_round l m)) =
      comp _ _ _ (stretchMor k (isStretch_round l n)) (F _ _ (AnnularCob.leftOf l f)) := by
  induction f using AnnularCob.hom_induction with
  | id n =>
    rw [AnnularCob.leftOf_id, hid, hid, nestMor_cls, cylinder_nest]
    exact (Category.id_comp (X := (⟨_⟩ : BarNatan k annulus)) (Y := ⟨_⟩) _).trans
      (Category.comp_id (X := (⟨_⟩ : BarNatan k annulus)) (Y := ⟨_⟩) _).symm
  | zero n m => simp only [AnnularCob.leftOf_zero, map_zero, LinearMap.zero_apply]
  | add n m f g hf hg =>
    rw [AnnularCob.leftOf_add]
    simp only [map_add, LinearMap.add_apply, hf, hg]
  | smul n m c f hf =>
    rw [AnnularCob.leftOf_smul]
    simp only [map_smul, LinearMap.smul_apply, hf]
  | gen n n' m g a b hn hn' f hf =>
    have e : cls k (cylinder (roundCurve l)) =
        comp _ _ _ (cls k (cylinder (roundCurve l))) (cls k (cylinder (roundCurve l))) :=
      (Category.id_comp (X := (⟨_⟩ : BarNatan k annulus)) (Y := ⟨_⟩) _).symm
    rw [AnnularCob.leftOf_comp, hcomp, hcomp, e, nestMor_comp, comp_assoc, hf, ← comp_assoc,
      AnnularCob.leftOf_gen l g a b hn hn' (by omega) (by omega), hgen, hgen,
      nestMor_cylinder_comp g a b hn hn' (by omega) (by omega), comp_assoc]

/-- The tensor product with strands as first factor. -/
theorem nestMor_comp_whiskerLeft {X Y Z : DottedTL k} {n m l N M : ℕ} (hX : obj k n = X)
    (hY : obj k m = Y) (hZ : obj k l = Z) (hN : obj k N = Z ⊗ X) (hM : obj k M = Z ⊗ Y)
    (eN : N = n + l) (eM : M = m + l) (f : X ⟶ Y) :
    comp _ _ _ (nestMor _ _ _ _ (F n m (eqToHom hX ≫ f ≫ eqToHom hY.symm))
        (cls k (cylinder (roundCurve l)))) (stretchMor k (isStretch_round_of_eq eM)) =
      comp _ _ _ (stretchMor k (isStretch_round_of_eq eN))
        (F N M (eqToHom hN ≫ Z ◁ f ≫ eqToHom hM.symm)) := by
  subst hX hY hZ eN eM
  have h := nestMor_comp_rightOf hid hcomp hgen l f
  rw [← AnnularCob.whiskerLeft_eq_rightOf] at h
  simpa using h

/-- The tensor product with strands as second factor. -/
theorem nestMor_comp_whiskerRight {X Y Z : DottedTL k} {n m l N M : ℕ} (hX : obj k n = X)
    (hY : obj k m = Y) (hZ : obj k l = Z) (hN : obj k N = X ⊗ Z) (hM : obj k M = Y ⊗ Z)
    (eN : N = l + n) (eM : M = l + m) (f : X ⟶ Y) :
    comp _ _ _ (nestMor _ _ _ _ (cls k (cylinder (roundCurve l)))
        (F n m (eqToHom hX ≫ f ≫ eqToHom hY.symm))) (stretchMor k (isStretch_round_of_eq eM)) =
      comp _ _ _ (stretchMor k (isStretch_round_of_eq eN))
        (F N M (eqToHom hN ≫ f ▷ Z ≫ eqToHom hM.symm)) := by
  subst hX hY hZ eN eM
  have h := nestMor_comp_leftOf hid hcomp hgen l f
  rw [← AnnularCob.whiskerRight_eq_leftOf] at h
  simpa using h

end

/-! ### The monoidal functor -/

/-- The number of strands of a tensor product. -/
theorem length_tensor (X Y : DottedTL k) : (X ⊗ Y).1.length = Y.1.length + X.1.length :=
  List.length_append

/-- The functor takes equal numbers of strands to equal numbers of circles. -/
theorem map_functorOfHoms_eqToHom {X Y : DottedTL k} (h : X = Y) :
    (functorOfHoms F hid hcomp).map (eqToHom h) =
      stretchMor k (isStretch_of_eq (congrArg (fun X => X.1.length) h)) := by
  subst h
  exact ((functorOfHoms F hid hcomp).map_id X).trans (stretchMor_id _).symm

/-- **The functor is monoidal.** -/
def coreMonoidal : (unmopFunctor (DottedTL k) ⋙ functorOfHoms F hid hcomp).CoreMonoidal where
  εIso := stretchIso k isStretch_empty
  μIso X Y := stretchIso k (isStretch_round_of_eq (length_tensor Y.unmop X.unmop))
  μIso_hom_natural_left f _ := nestMor_comp_whiskerLeft hid hcomp hgen (obj_length _)
    (obj_length _) (obj_length _) (obj_length _) (obj_length _) (length_tensor _ _)
    (length_tensor _ _) f.unmop
  μIso_hom_natural_right _ f := nestMor_comp_whiskerRight hid hcomp hgen (obj_length _)
    (obj_length _) (obj_length _) (obj_length _) (obj_length _) (length_tensor _ _)
    (length_tensor _ _) f.unmop
  associativity _ _ _ := (congrArg (fun f => comp _ _ _ (nestMor _ _ _ _ (stretchMor k _) _)
    (comp _ _ _ (stretchMor k _) f)) (map_functorOfHoms_eqToHom hid hcomp
      (PresentedBicategory.comp_assoc' _ _ _).symm)).trans
    (nestMor_round_assoc (length_tensor _ _) (length_tensor _ _) (length_tensor _ _)
      (length_tensor _ _))
  left_unitality X := (nestMor_round_leftUnitor (length_tensor X.unmop (𝟙_ (DottedTL k)))).trans
    (congrArg (fun f => comp _ _ _ (nestMor _ _ _ _ (stretchMor k _) _)
      (comp _ _ _ (stretchMor k _) f)) (map_functorOfHoms_eqToHom hid hcomp
        (PresentedBicategory.comp_id' X.unmop))).symm
  right_unitality X := (nestMor_round_rightUnitor (length_tensor (𝟙_ (DottedTL k)) X.unmop)).trans
    (congrArg (fun f => comp _ _ _ (nestMor _ _ _ _ _ (stretchMor k _))
      (comp _ _ _ (stretchMor k _) f)) (map_functorOfHoms_eqToHom hid hcomp
        (PresentedBicategory.id_comp' X.unmop))).symm

/-- Equal numbers of strands. -/
theorem comp_stretchMor_of_eq {n n' m m' : ℕ} (h : n' = n) (h' : m' = m) (e : obj k n' = obj k n)
    (e' : obj k m = obj k m') (f : obj k n ⟶ obj k m) :
    comp _ _ _ (F n' m' (eqToHom e ≫ f ≫ eqToHom e')) (stretchMor k (isStretch_of_eq h')) =
      comp _ _ _ (stretchMor k (isStretch_of_eq h)) (F n m f) := by
  subst h h'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, stretchMor_id, stretchMor_id]
  exact (Category.comp_id (X := (⟨_⟩ : BarNatan k annulus)) (Y := ⟨_⟩) _).trans
    (Category.id_comp (X := (⟨_⟩ : BarNatan k annulus)) (Y := ⟨_⟩) _).symm

/-- **Rotating diagrams around the hole.**  Over a field of characteristic zero there is a fully
faithful linear functor from the dotted Temperley–Lieb category to the Bar-Natan category of the
annulus that takes `n` strands to `n` concentric circles and the dot, the cup and the cap to their
surfaces of revolution.  It is monoidal for the tensor product in the opposite order. -/
theorem exists_monoidalFunctor (k : Type) [Field k] [CharZero k] :
    ∃ (Φ : DottedTL k ⥤ BarNatan k annulus) (i : ∀ n : ℕ, Φ.obj (obj k n) ≅ ⟨roundCurve n⟩),
      Φ.Full ∧ Φ.Faithful ∧ Φ.Additive ∧ Φ.Linear k ∧
        Nonempty (unmopFunctor (DottedTL k) ⋙ Φ).Monoidal ∧
        ∀ {n m : ℕ} (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n) (hm : a + g.cod + b = m),
          Φ.map (gen g a b hn hm) ≫ (i m).hom =
            (i n).hom ≫ (cls k (genSurface g a b hn hm) : Mor k _ _) := by
  obtain ⟨F, hid, hcomp, hgen, hbij, -⟩ := exists_homs k
  refine ⟨functorOfHoms F hid hcomp, fun n => stretchIso k (isStretch_of_eq List.length_replicate),
    full_functorOfHoms fun n m => (hbij n m).2, faithful_functorOfHoms fun n m => (hbij n m).1,
    inferInstance, inferInstance, ⟨(coreMonoidal hid hcomp hgen).toMonoidal⟩,
    fun g a b hn hm => ?_⟩
  rw [← hgen]
  exact comp_stretchMor_of_eq List.length_replicate List.length_replicate _ _ _

end FurtherNotions.AnnularCobordism
