import Canon.Lemmas.InfinityCat.HeartSimple

/-!
# Maps to simple objects of a heart, and extensions of simple objects

Let `E` and `U` be as in `InfinityCat.isSimpleIn_coconnectiveHeart`.  If the maps from an object of
the heart to coconnective objects are zero or injective on the homology in degree `-1`, its maps to
simple objects are zero or isomorphisms.  So are the endomorphisms of an extension that does not
split, if those of the two objects are and there are no maps between them.

## Main results

* `CategoryTheory.Pretriangulated.eq_zero_or_isIso_of_extension`: endomorphisms of an extension.
* `InfinityCat.eq_zero_or_isIso_of_isSimpleIn`: maps to simple objects.
-/

universe w u

open CategoryTheory Limits Pretriangulated SSet Simplicial

noncomputable section

namespace CategoryTheory.Pretriangulated

variable {D : Type*} [Category* D] [HasShift D ℤ] [Preadditive D] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {A M B : D} {u : A ⟶ M} {p : M ⟶ B}
  {δ : B ⟶ A⟦(1 : ℤ)⟧} (hT : Triangle.mk u p δ ∈ distTriang D)

include hT

/-- If there are no morphisms from `W` to the desuspension of the third vertex of a triangle, the
first morphism of the triangle is injective on the morphisms from `W`. -/
theorem injective_comp_of_distTriang {W : D} (h : ∀ g : W ⟶ B⟦(-1 : ℤ)⟧, g = 0) :
    Function.Injective fun g : W ⟶ A => g ≫ u := fun f g hfg => by
  have h₃ (v : W⟦(1 : ℤ)⟧ ⟶ B) : v = 0 := (shiftFunctor D (-1 : ℤ)).map_injective
    ((cancel_epi ((shiftFunctorCompIsoId D (1 : ℤ) (-1) (by omega)).app W).inv).1
      ((h _).trans (by simp)))
  exact sub_eq_zero.1 (eq_zero_of_comp_eq_zero hT h₃
    ((Preadditive.sub_comp _ _ _).trans (sub_eq_zero.2 hfg)))

/-- **Endomorphisms of an extension** that does not split, of two objects without maps between them,
are zero or isomorphisms if those of the two objects are. -/
theorem eq_zero_or_isIso_of_extension (hδ : δ ≠ 0) (hA : ∀ g : A ⟶ A, g = 0 ∨ IsIso g)
    (hB : ∀ g : B ⟶ B, g = 0 ∨ IsIso g) (hAB : ∀ g : A ⟶ B, g = 0) (hBA : ∀ g : B ⟶ A, g = 0)
    (e : M ⟶ M) : e = 0 ∨ IsIso e := by
  obtain ⟨a, ha⟩ : ∃ a : A ⟶ A, u ≫ e = a ≫ u := Triangle.coyoneda_exact₂ _ hT _ (hAB _)
  obtain ⟨b, hb, hab⟩ : ∃ b : B ⟶ B, p ≫ b = e ≫ p ∧
      δ ≫ (shiftFunctor D (1 : ℤ)).map a = b ≫ δ :=
    complete_distinguished_triangle_morphism _ _ hT hT a e ha
  obtain rfl | hb' := hB b
  · have ha₀ : a = 0 := (hA a).resolve_right fun _ => hδ
      ((cancel_mono ((shiftFunctor D (1 : ℤ)).map a)).1
        (hab.trans (zero_comp.trans zero_comp.symm)))
    obtain ⟨c, rfl⟩ : ∃ c : M ⟶ A, e = c ≫ u := Triangle.coyoneda_exact₂ _ hT _
      (hb.symm.trans comp_zero)
    have hc : (u ≫ c) ≫ u = 0 := by rw [Category.assoc, ha, ha₀, zero_comp]
    refine .inl ?_
    obtain h | _ := hA (u ≫ c)
    · obtain ⟨d, rfl⟩ : ∃ d : B ⟶ A, c = p ≫ d := Triangle.yoneda_exact₂ _ hT _ h
      rw [hBA d, comp_zero, zero_comp]
    · rw [(cancel_epi (u ≫ c)).1 (hc.trans comp_zero.symm), comp_zero]
  · obtain rfl | _ := hA a
    · exact absurd ((cancel_epi b).1 (hab.symm.trans (by simp))) hδ
    · let φ : Triangle.mk u p δ ⟶ Triangle.mk u p δ :=
        { hom₁ := a, hom₂ := e, hom₃ := b, comm₁ := ha, comm₂ := hb, comm₃ := hab }
      exact .inr (isIso₂_of_isIso₁₃ φ hT hT ‹IsIso a› ‹IsIso b›)

end CategoryTheory.Pretriangulated

namespace InfinityCat

open SatakeTheory

variable {C T : SSet.{u}} (hC : IsStableCategory C) (hT : IsStableCategory T)

/-- **Maps to simple objects** from an object of the heart whose maps to coconnective objects are
injective on the homology in degree `-1` or zero are isomorphisms or zero. -/
theorem eq_zero_or_isIso_of_isSimpleIn [UnivLE.{w, u}] {Q : Set (C _⦋0⦌)} {e : C ⟶ T}
    (he : SSet.PreservesSmallColimits.{w} e) (U : StableHomotopy hT)
    (hQ : ∀ x, coconnectiveAt (StableHomotopy.map hC hT e) U (stableObj hC x) ↔ x ∈ Q)
    {x y : C _⦋0⦌} (hx : x ∈ coconnectiveHeart C Q)
    (hinj : ∀ m ∈ Q, ∀ q : stableObj hC x ⟶ stableObj hC m, q ≠ 0 →
      ∀ g : U⟦(-1 : ℤ)⟧ ⟶ _, g ≫ (StableHomotopy.map hC hT e).map q = 0 → g = 0)
    (hy : IsSimpleIn C (coconnectiveHeart C Q) y) (q : stableObj hC x ⟶ stableObj hC y) :
    q = 0 ∨ IsIso q := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hC) (hD := hT) he
  refine or_iff_not_imp_left.2 fun hq => ?_
  obtain ⟨c, v, w, hX⟩ := distinguished_cocone_triangle q
  have hc := coconnectiveAt_of_ne_zero _ U ((hQ x).2 hx.2) (fun M hM q hq => by
    obtain ⟨b, rfl⟩ := exists_stableObj_eq M
    exact hinj b ((hQ b).1 hM) q hq) hX ((hQ y).2 hy.1.2) hq
  refine (hy.2 x hx q fun w hw => ?_).2 fun hz => hq ?_
  · exact injective_comp_of_distTriang hX ((mem_leftOrthogonal_iff_forall_eq_zero U hQ).1 hw.1 _
      (ObjectProperty.prop_of_iso _
        ((shiftFunctorCompIsoId (StableHomotopy hC) (-1 : ℤ) 1 (by omega)).app c).symm hc))
  · exact ((FurtherTheory.isZeroVertex_iff_isZero hC).1 hz).eq_of_src _ _

end InfinityCat
