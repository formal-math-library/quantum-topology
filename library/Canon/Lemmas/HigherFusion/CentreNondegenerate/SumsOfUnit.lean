/-
Objects of a semisimple bicategory that are sums of copies of one object.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Legs
import Canon.Lemmas.Links3.Category.SemisimpleRegular
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Representing

/-!
# Sums of copies of one object

Let `x` be an object of a linear bicategory whose endomorphisms are sums of identities. An object
`a` is a finite sum of copies of `x` as soon as every nonzero summand of its identity is met by some
1-morphism out of `x`: the summands are the simple 1-morphisms out of `x`, with their adjoints.

## Main results

* `HigherFusion.CentreNondegenerate.isIso_unit`: the unit of the adjunction of a simple 1-morphism.
* `HigherFusion.CentreNondegenerate.exists_legs`: the sum.
-/

universe z w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple Bicategory
open FurtherProofs.MultifusionClassification (exists_skeleton_simple)

noncomputable section

namespace HigherFusion.CentreNondegenerate

variable {D : Type u} [Bicategory.{w, v} D] {x a : D}

/-- Every 2-morphism from the identity to `w' ≫ m` comes from one from `w` to `w'`, where `m` is
the right adjoint of `w`. -/
theorem exists_unit_comp {w w' : x ⟶ a} {m : a ⟶ x} (adj : w ⊣ m) (β : 𝟙 x ⟶ w' ≫ m) :
    ∃ f : w ⟶ w', β = adj.unit ≫ f ▷ m := by
  refine ⟨(λ_ w).inv ≫ adj.homEquiv₂.symm β, ?_⟩
  conv_lhs => rw [← adj.homEquiv₂.apply_symm_apply β]
  rw [Adjunction.homEquiv₂_apply]
  generalize adj.homEquiv₂.symm β = γ
  calc _ = 𝟙 _ ⊗≫ adj.unit ⊗≫ γ ▷ m := by bicategory
    _ = _ := by bicategory

variable {k : Type z} [Field k]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]

/-- Let the endomorphisms of `x` be sums of identities. For a simple 1-morphism out of `x` with a
right adjoint the unit of the adjunction is an isomorphism. -/
theorem isIso_unit (hX : IsSimpleFamily k fun _ : PUnit.{1} => x) {w : x ⟶ a} {m : a ⟶ x}
    (adj : w ⊣ m) (hw : ∀ f : w ⟶ w, ∃ c : k, f = c • 𝟙 w) (hw₀ : adj.unit ≠ 0) :
    IsIso adj.unit := by
  obtain ⟨d⟩ := hX.decomposition ⟨⟩ (w ≫ m)
  have hd (j : Fin d.n) : ∃ c : k, d.ι j = c • adj.unit := by
    obtain ⟨f, hf⟩ := exists_unit_comp adj (d.ι j)
    obtain ⟨c, rfl⟩ := hw f
    exact ⟨c, by rw [hf, LocallyLinear.smul_whiskerRight, id_whiskerRight, Linear.comp_smul,
      Category.comp_id]⟩
  choose c hc using hd
  let r : w ≫ m ⟶ 𝟙 x := ∑ j, c j • d.π j
  have hr : r ≫ adj.unit = 𝟙 _ := by
    rw [← d.total, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun j _ => by rw [hc, Linear.smul_comp, Linear.comp_smul]
  obtain ⟨e, he⟩ := hX.exists_smul ⟨⟩ (adj.unit ≫ r)
  have he' : e • adj.unit = adj.unit := by
    rw [← Category.id_comp adj.unit, ← Linear.smul_comp, ← he, Category.assoc, hr, Category.comp_id,
      Category.id_comp]
  have h1 : e = 1 := by
    by_contra h
    refine hw₀ ((smul_eq_zero.1 (?_ : (e - 1) • adj.unit = 0)).resolve_left (sub_ne_zero.2 h))
    rw [sub_smul, he', one_smul, sub_self]
  exact ⟨r, by rw [he, h1, one_smul], hr⟩

/-- Let the endomorphisms of `x` be sums of identities. A 1-morphism out of `x` without 2-morphisms
from `w` is orthogonal to the right adjoint of `w`. -/
theorem isZero_comp_rightAdjoint (hX : IsSimpleFamily k fun _ : PUnit.{1} => x) {w w' : x ⟶ a}
    {m : a ⟶ x} (adj : w ⊣ m) (hw : ∀ f : w ⟶ w', f = 0) : IsZero (w' ≫ m) := by
  obtain ⟨d⟩ := hX.decomposition ⟨⟩ (w' ≫ m)
  rw [IsZero.iff_id_eq_zero, ← d.total]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨f, hf⟩ := exists_unit_comp adj (d.ι j)
  have : (0 : w ⟶ w') ▷ m = 0 := by
    have := postcomp_additive k x m
    exact (postcomp x m).map_zero _ _
  have h0 : d.ι j = 0 := by rw [hf, hw f, this, comp_zero]
  rw [h0, comp_zero]

variable (k) in
include k in
/-- A 2-morphism out of the identity of `a` that vanishes after the counit of an adjunction `w ⊣ m`
vanishes after `w`. -/
theorem whiskerLeft_eq_zero_of_counit {w : x ⟶ a} {m : a ⟶ x} (adj : w ⊣ m) {e : a ⟶ a}
    {p : 𝟙 a ⟶ e} (hp : adj.counit ≫ p = 0) : w ◁ p = 0 := by
  have h : w ◁ p = (ρ_ w).hom ≫ (λ_ w).inv ≫ adj.unit ▷ w ≫ (α_ _ _ _).hom ≫
      w ◁ (adj.counit ≫ p) := by
    calc w ◁ p = (ρ_ w).hom ≫ (λ_ w).inv ≫ leftZigzag adj.unit adj.counit ≫ w ◁ p := by
          rw [adj.left_triangle]; simp
      _ = _ := by unfold leftZigzag; bicategory
  have := precomp_additive k a w
  rw [h, hp, show w ◁ (0 : m ≫ w ⟶ e) = 0 from (precomp a w).map_zero _ _]
  simp

/-- **Objects that the unit reaches are sums of copies of it.** Let the endomorphisms of `x` be sums
of identities, and let every nonzero summand `e` of the identity of `a` have a 1-morphism `w` from
`x` with `w ≫ e` nonzero. Then `a` is a finite sum of copies of `x`. -/
theorem exists_legs [IsAlgClosed k] (hX : IsSimpleFamily k fun _ : PUnit.{1} => x)
    (hP : Linear.IsFiniteSemisimple k (x ⟶ a)) (hE : Linear.IsFiniteSemisimple k (a ⟶ a))
    (hadj : ∀ w : x ⟶ a, ∃ m : a ⟶ x, Nonempty (w ⊣ m))
    (hreach : ∀ e : a ⟶ a, ¬ IsZero e → Nonempty (Retract e (𝟙 a)) →
      ∃ w : x ⟶ a, ¬ IsZero (w ≫ e)) :
    ∃ A : GradedTwoVect k PUnit.{1}, Nonempty (Legs (fun _ => x) A a) := by
  classical
  obtain ⟨s, hs, hiso, hall⟩ := exists_skeleton_simple hP
  let w (i : Fin s.card) : x ⟶ a := (s.equivFin.symm i).1
  have hw (i) : Simple (w i) := hs _ (s.equivFin.symm i).2
  choose m adj using fun i => hadj (w i)
  let adj i := (adj i).some
  have hscal (i) (f : w i ⟶ w i) : ∃ c : k, f = c • 𝟙 _ := by
    have := hw i
    exact SemisimpleAbelian.exists_smul_id_of_division k
      (fun f => (eq_or_ne f 0).imp_right hP.isIso_of_ne_zero) (hP.2.1 _ _) f
  have hzero {i j} (hij : i ≠ j) (f : w i ⟶ w j) : f = 0 := by
    by_contra hf
    have := hw i
    have := hw j
    have := hP.isIso_of_ne_zero hf
    exact hij (s.equivFin.symm.injective (Subtype.ext
      (hiso _ (s.equivFin.symm i).2 _ (s.equivFin.symm j).2 ⟨asIso f⟩)))
  have hunit (i) : IsIso (adj i).unit := isIso_unit hX (adj i) (hscal i)
    (unit_ne_zero (k := k) (adj i) (have := hw i; Simple.not_isZero _))
  refine ⟨⟨Fin s.card, fun _ => ⟨⟩⟩, ⟨w, m, fun i => ⟨(asIso (adj i).unit).symm⟩,
    fun i j hij => isZero_comp_rightAdjoint hX (adj j) fun f => hzero hij.symm f, ?_⟩⟩
  have := hP.1
  have := hE.1
  let F := fun i => m i ≫ w i
  let f : ⨁ F ⟶ 𝟙 a := biproduct.desc fun i => (adj i).counit
  obtain ⟨g, hg⟩ := Published3.exists_regular f
  suffices h : g ≫ f = 𝟙 _ by
    refine ⟨fun i => g ≫ biproduct.π F i, fun i => (adj i).counit, ?_⟩
    calc _ = g ≫ (∑ i, biproduct.π F i ≫ biproduct.ι F i) ≫ f := by
          simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc, f,
            biproduct.ι_desc]
      _ = _ := by rw [biproduct.total, Category.id_comp, h]
  -- otherwise the complement of the image is a summand that no 1-morphism out of `x` meets
  by_contra hne
  obtain ⟨e, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split (𝟙 a) (𝟙 _ - g ≫ f) (by
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      Category.assoc, hg, sub_self, sub_zero])
  have hfp : f ≫ p = 0 := by
    rw [← Category.comp_id p, ← hip, reassoc_of% hpi]
    simp [reassoc_of% hg]
  have hwp (j) : w j ◁ p = 0 := whiskerLeft_eq_zero_of_counit k (adj j) (by
    rw [← biproduct.ι_desc (fun i => (adj i).counit) j, Category.assoc]
    exact (congrArg (_ ≫ ·) hfp).trans comp_zero)
  obtain ⟨u, hu⟩ := hreach e (fun h => hne (sub_eq_zero.1 (by
    rw [← hpi, h.eq_of_tgt p 0, zero_comp])).symm) ⟨⟨i, p, hip⟩⟩
  refine hu ((IsZero.iff_id_eq_zero _).2 ?_)
  have hup : u ◁ p = 0 := by
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨t⟩⟩ := IsPresemisimple.isSemisimpleObject u
    have ht : ∑ j, (t.inv ≫ b.π j) ≫ b.ι j ≫ t.hom = 𝟙 u := by
      calc _ = t.inv ≫ (∑ j, b.π j ≫ b.ι j) ≫ t.hom := by
            simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
        _ = _ := by rw [IsBilimit.total hb]; simp
    have hSp (j) : S j ◁ p = 0 := by
      obtain ⟨T, hT, ⟨r⟩⟩ := hall (S j) (hS j)
      obtain ⟨l, rfl⟩ : ∃ l, w l = T := ⟨s.equivFin ⟨T, hT⟩, by simp [w]⟩
      rw [← cancel_mono (r.hom ▷ e), whisker_exchange, hwp, comp_zero, zero_comp]
    rw [← Category.id_comp (u ◁ p), ← id_whiskerRight, ← ht, finsetSum_whiskerRight k,
      Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [comp_whiskerRight, Category.assoc, ← whisker_exchange, hSp, zero_comp, comp_zero]
  rw [← whiskerLeft_id, ← hip, Bicategory.whiskerLeft_comp, hup, comp_zero]

end HigherFusion.CentreNondegenerate
