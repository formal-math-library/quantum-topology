/-
A Drinfeld centre that is not equivalent to itself with the reversed braiding.
-/
import Canon.Lemmas.TensorCat.MignardSchauenburg.InflatedCenter
import Canon.Lemmas.TensorCat.MignardSchauenburg.MonomialBraiding
import Canon.TensorCat.Functor

/-!
# The orientation of the braiding of a Drinfeld centre

Let `ζ` be a ninth root of unity and `ω` the 3-cocycle `(x, y, z) ↦ ζ ^ (3 [x] ⌊([y] + [z]) / 3⌋)`
of the group with three elements.  If the self-braiding of a nonzero object of the centre of
`Vec_G^ω` is a scalar `s`, then `s ^ 3` is `1` or `ζ ^ 3`, and some object has the self-braiding
`ζ`.  With the reversed braiding there is an object with the self-braiding `ζ⁻¹`, whose cube is
neither of the two when `ζ` is primitive.  So the centre is not braided equivalent to itself with
the reversed braiding.

## Main results

* `FurtherNotions.CentreOrientation.centerLineMat_mul`: the half-braiding of a line is multiplicative
  up to the cocycle.
* `FurtherNotions.CentreOrientation.pow_three_of_braiding_self`: the cube of a scalar self-braiding.
* `FurtherNotions.CentreOrientation.not_isBraidedEquivalent_reverse`: the centre and its reverse.
-/

universe u v

open CategoryTheory MonoidalCategory groupCohomology TensorCat TensorCat.VecG
open TensorCat.DrinfeldCenter

namespace FurtherNotions.CentreOrientation

section Line

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- The hexagon at two lines, for a central object with one basis vector: its half-braiding is
multiplicative up to the three values of the cocycle. -/
theorem centerLineMat_mul {X : DrinfeldCenter (VecG k ω)} (i : centerι X) (hi : ∀ j, j = i)
    (g h : G) :
    centerLineMat X (g * h) i i =
      (((ω.1 (centerDeg X i) g h)⁻¹ * ω.1 g (centerDeg X i) h *
        (ω.1 g h (centerDeg X i))⁻¹ : kˣ) : k) *
          (centerLineMat X g i i * centerLineMat X h i i) := by
  classical
  have e := congrArg (fun f => mat f (i, (PUnit.unit, PUnit.unit))
    ((PUnit.unit, PUnit.unit), i)) (halfBraiding_tensor X (single k ω g) (single k ω h))
  have hl := mat_halfBraiding X (single k ω g ⊗ single k ω h) i (PUnit.unit, PUnit.unit)
    (PUnit.unit, PUnit.unit) i
  simp only [if_true] at hl
  refine (hl.symm.trans e).trans ?_
  refine (mat_associator_inv_comp _ _ _ _ _ _).trans ?_
  refine (congrArg (_ * ·) (mat_comp_tensor₃_apply (single k ω g)
    ((forget (VecG k ω)).obj X) (single k ω h) _ _ _ _)).trans ?_
  simp only [Fintype.sum_unique]
  rw [Fintype.sum_eq_single i fun a ha => absurd (hi a) ha]
  refine (congrArg (_ * ·) (congrArg (_ * ·) (mat_associator_hom_comp _ _ _ _ _ _))).trans ?_
  refine (congrArg (_ * ·) (congrArg (_ * ·) (congrArg (_ * ·)
    (mat_comp_associator_inv _ _ _ _ _ _)))).trans ?_
  refine (congrArg (_ * ·) (congrArg₂ (· * ·)
    (mat_whiskerRight_single (halfBraiding X (single k ω g)).hom h (i, PUnit.unit)
      (PUnit.unit, i) _ _)
    (congrArg (_ * ·) (congrArg (· * _)
      (mat_single_whiskerLeft g (halfBraiding X (single k ω h)).hom _ _ (i, PUnit.unit)
        (PUnit.unit, i)))))).trans ?_
  change ((((ω.1 (centerDeg X i) g h)⁻¹ : kˣ) : k)) * (centerLineMat X g i i *
    ((ω.1 g (centerDeg X i) h : k) * (centerLineMat X h i i *
      (((ω.1 g h (centerDeg X i))⁻¹ : kˣ) : k)))) = _
  push_cast
  ring

end Line

section Scalar

variable {k : Type u} [Field k] {C D : Type*} [Category C] [Category D] [Preadditive C]
  [Preadditive D] [Linear k C] [Linear k D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D]

/-- A linear braided functor preserves scalar self-braidings. -/
theorem braiding_self_map (F : C ⥤ D) [F.Braided] [F.Linear k] {X : C} {s : k}
    (h : (β_ X X).hom = s • 𝟙 (X ⊗ X)) :
    (β_ (F.obj X) (F.obj X)).hom = s • 𝟙 (F.obj X ⊗ F.obj X) := by
  have e := F.map_braiding X X
  rw [h, F.map_smul, F.map_id] at e
  have e' := congrArg (fun f => Functor.LaxMonoidal.μ F X X ≫ f ≫ Functor.OplaxMonoidal.δ F X X) e
  simp only [Category.assoc, Functor.Monoidal.μ_δ, Functor.Monoidal.μ_δ_assoc, Category.comp_id,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp] at e'
  exact e'.symm

end Scalar

section Cyclic

variable {k : Type u} [Field k] {ζ : kˣ} (hζ : ζ ^ (3 * 3) = 1)

/-- Graded vector spaces of the group with three elements, with the 3-cocycle of `ζ`. -/
abbrev twisted : Type _ :=
  VecG k (inflatedCocycle (MonoidHom.id (Multiplicative (ZMod 3))) ζ hζ)

/-- If the self-braiding of a nonzero object of the centre is a scalar, then the cube of the scalar
is `1` or `ζ ^ 3`. -/
theorem pow_three_of_braiding_self {X : DrinfeldCenter (twisted hζ)} {s : k} (hs : s ≠ 0)
    (h : (β_ X X).hom = s • 𝟙 (X ⊗ X)) (i : centerι X) : s ^ 3 = 1 ∨ s ^ 3 = (ζ : k) ^ 3 := by
  classical
  have hi : ∀ j, j = i := fun j => eq_of_braiding_eq_smul hs h j i
  -- the self-braiding is the half-braiding at the line of the same degree
  have hsd : centerLineMat X (centerDeg X i) i i = s := by
    have e := congrArg (fun f : X ⊗ X ⟶ X ⊗ X => centerMat f (i, i) (i, i)) h
    refine ((centerMat_braiding X X i i i i).trans (if_pos rfl)).symm.trans (e.trans ?_)
    have hsm : centerMat (s • 𝟙 (X ⊗ X)) = s • centerMat (𝟙 (X ⊗ X)) :=
      (congrArg mat (forget_map_smul k s (𝟙 (X ⊗ X)))).trans (mat_smul _ _)
    refine (congrFun (congrFun hsm (i, i)) (i, i)).trans ((congrArg (s * ·) ?_).trans (mul_one s))
    exact (congrArg (fun f => mat f (i, i) (i, i)) ((DrinfeldCenter.forget _).map_id (X ⊗ X))).trans
      ((mat_id_apply ((DrinfeldCenter.forget _).obj (X ⊗ X)) (i, i) (i, i)).trans (if_pos rfl))
  have h1 := centerLineMat_one_apply X i i
  rw [if_pos rfl, lineNorm_inflatedCocycle, Units.val_one] at h1
  have h2 := centerLineMat_mul i hi (centerDeg X i) (centerDeg X i)
  have h3 := centerLineMat_mul i hi (centerDeg X i) (centerDeg X i * centerDeg X i)
  generalize centerDeg X i = d at hsd h2 h3
  have hd : ∀ d : Multiplicative (ZMod 3), d * (d * d) = 1 := by decide
  have hcases : ∀ d : Multiplicative (ZMod 3),
      d = 1 ∨ d = Multiplicative.ofAdd 1 ∨ d = Multiplicative.ofAdd 2 := by decide
  rw [hd, h1, h2, hsd] at h3
  simp only [inv_mul_cancel, one_mul] at h3
  have h4 : s ^ 3 =
      (((inflatedCocycle (MonoidHom.id (Multiplicative (ZMod 3))) ζ hζ).1 d (d * d) d *
        (inflatedCocycle (MonoidHom.id (Multiplicative (ZMod 3))) ζ hζ).1 d d d : kˣ) : k) := by
    rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val] at h3
    have hu :=
      ((inflatedCocycle (MonoidHom.id (Multiplicative (ZMod 3))) ζ hζ).1 d (d * d) d).ne_zero
    have hv := ((inflatedCocycle (MonoidHom.id (Multiplicative (ZMod 3))) ζ hζ).1 d d d).ne_zero
    field_simp at h3
    push_cast
    linear_combination -h3
  rcases hcases d with rfl | rfl | rfl
  · left
    rw [h4]
    simp [inflatedCocycle_apply, cyclicAssoc]
  · right
    rw [h4, ← Units.val_pow_eq_pow_val]
    congr 1
    rw [inflatedCocycle_apply, inflatedCocycle_apply, cyclicAssoc, cyclicAssoc, ← pow_add]
    rfl
  · right
    rw [h4, ← Units.val_pow_eq_pow_val]
    congr 1
    rw [inflatedCocycle_apply, inflatedCocycle_apply, cyclicAssoc, cyclicAssoc, ← pow_add]
    have e : ζ ^ 12 = ζ ^ 3 := by
      calc ζ ^ 12 = ζ ^ (3 * 3) * ζ ^ 3 := by rw [← pow_add]
        _ = ζ ^ 3 := by rw [hζ, one_mul]
    exact e

/-- The central object over the line of degree `1` whose half-braiding at the line of degree `g` is
`ζ ^ [g]`. -/
noncomputable def line : DrinfeldCenter (twisted hζ) :=
  inflatedObj (MonoidHom.id (Multiplicative (ZMod 3))) ζ hζ
    (fun _ : Unit => Multiplicative.ofAdd 1) 1 fun g _ _ h => absurd (mul_comm _ g) h

/-- The self-braiding of the central line is `ζ`. -/
theorem braiding_self_line :
    (β_ (line hζ) (line hζ)).hom = (ζ : k) • 𝟙 (line hζ ⊗ line hζ) := by
  classical
  refine DrinfeldCenter.hom_ext (VecG.hom_ext fun p q => ?_)
  obtain ⟨⟨⟩, ⟨⟩⟩ := p
  obtain ⟨⟨⟩, ⟨⟩⟩ := q
  refine (centerMat_braiding (line hζ) (line hζ) () () () ()).trans ((if_pos rfl).trans ?_)
  refine (centerLineMat_inflatedObj _ ζ hζ _ _ _ _ _ _).trans ?_
  have hsm : centerMat ((ζ : k) • 𝟙 (line hζ ⊗ line hζ)) =
      (ζ : k) • centerMat (𝟙 (line hζ ⊗ line hζ)) :=
    (congrArg mat (forget_map_smul k (ζ : k) (𝟙 (line hζ ⊗ line hζ)))).trans (mat_smul _ _)
  refine Eq.trans ?_ (congrFun (congrFun hsm ((), ())) ((), ())).symm
  refine congrArg₂ (· * ·) (congrArg Units.val (pow_one ζ))
    (Eq.trans (b := (1 : k)) ?_ (Eq.symm ?_))
  · exact Matrix.one_apply_eq ()
  · exact (congrArg (fun f => mat f ((), ()) ((), ()))
      ((DrinfeldCenter.forget _).map_id (line hζ ⊗ line hζ))).trans
        ((mat_id_apply ((DrinfeldCenter.forget _).obj (line hζ ⊗ line hζ)) ((), ()) ((), ())).trans
          (if_pos rfl))

/-- **The centre is not its own reverse.** For a primitive ninth root of unity `ζ` the centre of
`Vec_G^ω` is not braided equivalent to itself with the reversed braiding. -/
theorem not_isBraidedEquivalent_reverse (h3 : ζ ^ 3 ≠ 1) (h6 : ζ ^ 6 ≠ 1) :
    ¬ @IsBraidedEquivalent k _ (DrinfeldCenter (twisted hζ)) _ _ _ _ (DrinfeldCenter (twisted hζ))
      _ _ _ _ (reverseBraiding _) _ := by
  rintro ⟨F, hFb, hF, hFe⟩
  have hFlin : F.Linear k := hF.linear
  -- the self-braiding of the central line in the reversed braiding
  have hrev : (@BraidedCategory.braiding _ _ _ (reverseBraiding (DrinfeldCenter (twisted hζ)))
      (line hζ) (line hζ)).hom = ((ζ⁻¹ : kˣ) : k) • 𝟙 (line hζ ⊗ line hζ) := by
    change (β_ (line hζ) (line hζ)).inv = _
    rw [← cancel_epi (β_ (line hζ) (line hζ)).hom, Iso.hom_inv_id, braiding_self_line]
    simp [smul_smul]
  have hself := @braiding_self_map k _ _ _ _ _ _ _ _ _ _ _ (reverseBraiding _) _ F hFb hFlin _ _
    hrev
  -- the image of the central line has a basis vector
  have hne : Nonempty (centerι (F.obj (line hζ))) := by
    by_contra he
    have : IsEmpty (centerι (F.obj (line hζ))) := not_nonempty_iff.1 he
    have h0 : 𝟙 (F.obj (line hζ)) = 0 :=
      DrinfeldCenter.hom_ext (VecG.hom_ext fun i => isEmptyElim i)
    have h1 : 𝟙 (line hζ) = 0 := F.map_injective (by rw [F.map_id, F.map_zero, h0])
    have h2 : 𝟙 ((DrinfeldCenter.forget (twisted hζ)).obj (line hζ)) = 0 := by
      rw [← (DrinfeldCenter.forget (twisted hζ)).map_id, h1, Functor.map_zero]
    let j : centerι (line hζ) := ()
    have h3 : mat (𝟙 ((DrinfeldCenter.forget (twisted hζ)).obj (line hζ))) j j = 0 := by
      rw [h2, mat_zero_apply]
    rw [mat_id_apply, if_pos rfl] at h3
    exact one_ne_zero h3
  obtain ⟨i⟩ := hne
  have hz : ζ ^ 9 = 1 := hζ
  rcases pow_three_of_braiding_self hζ (Units.ne_zero _) hself i with h | h
  · refine h3 (inv_eq_one.1 ?_)
    rw [← inv_pow]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, h, Units.val_one])
  · refine h6 ?_
    have h' : (ζ⁻¹) ^ 3 = ζ ^ 3 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, h, Units.val_pow_eq_pow_val])
    calc ζ ^ 6 = ζ ^ 3 * ζ ^ 3 := by rw [← pow_add]
      _ = ζ ^ 3 * ζ⁻¹ ^ 3 := by rw [h']
      _ = 1 := by rw [inv_pow, mul_inv_cancel]

end Cyclic

end FurtherNotions.CentreOrientation
