import Canon.Lemmas.GeometricCanonicalBasis.Duality.Adjunction
import Canon.Lemmas.GeometricCanonicalBasis.Mates
import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Duality from direct sum decompositions

Let `f : P ⟶ S` be a bundle of projective lines and `p₁, p₂ : Q ⟶ P` its product with itself. For
suitable complexes `M` on `S` the unit `M ⟶ f_* f^* M` is a direct summand, and the other summand is
a shift of `M`; the same is true for `p₁`. If `δ` is the diagonal, then `δ^! p₁^* K` is a complement
of the unit `K ⟶ p₁_* p₁^* K` as well. It follows formally that `f_*` is left adjoint to a shift of
`f^*`. We prove this in the language of adjoint functors between additive categories.

## Main definitions

* `IsDirectSum u v`: the morphisms `u : A ⟶ X` and `v : B ⟶ X` make `X` the direct sum of `A` and
  `B`.
* `directSumSnd u v`: the projection to the second summand.

## Main results

* `isDirectSum_of_distinguished`: direct sums from distinguished triangles.
* `bijective_map_comp_directSumSnd`: duality.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis

open CategoryTheory Category Limits Pretriangulated

section Splitting

variable {D : Type*} [Category* D] [Preadditive D] [HasBinaryBiproducts D] {A B B' X : D}

/-- Two morphisms `A ⟶ X` and `B ⟶ X` make `X` the direct sum of `A` and `B`. -/
abbrev IsDirectSum (u : A ⟶ X) (v : B ⟶ X) : Prop := IsIso (biprod.desc u v)

/-- The projection of a direct sum to the second summand. -/
noncomputable def directSumSnd (u : A ⟶ X) (v : B ⟶ X) [IsDirectSum u v] : X ⟶ B :=
  inv (biprod.desc u v) ≫ biprod.snd

section

variable (u : A ⟶ X) (v : B ⟶ X) (w : B' ⟶ X) [IsDirectSum u v]

/-- The projection to the second summand, composed with the isomorphism from the biproduct. -/
theorem desc_comp_directSumSnd : biprod.desc u v ≫ directSumSnd u v = biprod.snd :=
  IsIso.hom_inv_id_assoc _ _

/-- The projection to the second summand vanishes on the first one. -/
@[reassoc (attr := simp)]
theorem comp_directSumSnd : u ≫ directSumSnd u v = 0 := by
  simpa using biprod.inl ≫= desc_comp_directSumSnd u v

/-- The projection to the second summand is the identity on it. -/
@[reassoc (attr := simp)]
theorem comp_directSumSnd' : v ≫ directSumSnd u v = 𝟙 B := by
  simpa using biprod.inr ≫= desc_comp_directSumSnd u v

/-- The identity of a direct sum is the sum of the projections to its two summands. -/
theorem exists_eq_add : ∃ p : X ⟶ A, 𝟙 X = p ≫ u + directSumSnd u v ≫ v := by
  refine ⟨inv (biprod.desc u v) ≫ biprod.fst, ?_⟩
  rw [← cancel_epi (biprod.desc u v)]
  apply biprod.hom_ext' <;> simp [directSumSnd]

/-- The projections between two complements of the same summand are inverse to each other. -/
theorem comp_comp_directSumSnd [IsDirectSum u w] :
    (v ≫ directSumSnd u w) ≫ w ≫ directSumSnd u v = 𝟙 B := by
  obtain ⟨p, hp⟩ := exists_eq_add u w
  have h : directSumSnd u w ≫ w = 𝟙 X - p ≫ u := by rw [hp, add_sub_cancel_left]
  rw [assoc, reassoc_of% h, Preadditive.sub_comp, Preadditive.comp_sub, id_comp, assoc]
  simp

/-- Two complements of the same summand are isomorphic. -/
theorem isIso_comp_directSumSnd [hw : IsDirectSum u w] : IsIso (w ≫ directSumSnd u v) :=
  ⟨v ≫ directSumSnd u w, comp_comp_directSumSnd u w v, comp_comp_directSumSnd u v w⟩

/-- The projections to the second summands are natural. -/
theorem comp_directSumSnd_eq {A' B'' X' : D} (u' : A' ⟶ X') (v' : B'' ⟶ X') [IsDirectSum u' v']
    {a : A ⟶ A'} {b : B ⟶ B''} {g : X ⟶ X'} (ha : u ≫ g = a ≫ u') (hb : v ≫ g = b ≫ v') :
    g ≫ directSumSnd u' v' = directSumSnd u v ≫ b := by
  rw [← cancel_epi (biprod.desc u v)]
  apply biprod.hom_ext' <;> simp [reassoc_of% ha, reassoc_of% hb]

variable {E : Type*} [Category* E] [Preadditive E] [HasBinaryBiproducts E] (F : D ⥤ E) [F.Additive]

/-- Additive functors preserve direct sums. -/
theorem isDirectSum_map : IsDirectSum (F.map u) (F.map v) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  rw [IsDirectSum, ← biprod.mapBiprod_inv_map_desc]
  infer_instance

/-- Additive functors preserve the projection to the second summand. -/
theorem map_directSumSnd [IsDirectSum (F.map u) (F.map v)] :
    F.map (directSumSnd u v) = directSumSnd (F.map u) (F.map v) := by
  rw [← cancel_epi (biprod.desc (F.map u) (F.map v))]
  apply biprod.hom_ext' <;> simp [← F.map_comp]

end

/-- Direct sums do not change under isomorphisms of the sum. -/
theorem isDirectSum_iff_comp {X' : D} (u : A ⟶ X) (v : B ⟶ X) (e : X ⟶ X') [IsIso e] :
    IsDirectSum (u ≫ e) (v ≫ e) ↔ IsDirectSum u v := by
  have h : biprod.desc (u ≫ e) (v ≫ e) = biprod.desc u v ≫ e := by
    apply biprod.hom_ext' <;> simp
  rw [IsDirectSum, h, isIso_comp_right_iff]

/-- If `B ⟶ X ⟶ E` belongs to a distinguished triangle and the composite `A ⟶ X ⟶ E` is an
isomorphism, then `X` is the direct sum of `A` and `B`. -/
theorem isDirectSum_of_distinguished [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {E : D} {u : A ⟶ X} {v : B ⟶ X}
    {r : X ⟶ E} {w : E ⟶ B⟦(1 : ℤ)⟧} (h : Triangle.mk v r w ∈ distTriang D) [IsIso (u ≫ r)] :
    IsDirectSum u v := by
  have hvr : v ≫ r = 0 := comp_distTriang_mor_zero₁₂ _ h
  have hw : w = 0 := by
    have h0 : r ≫ w = 0 := comp_distTriang_mor_zero₂₃ _ h
    rw [← cancel_epi (u ≫ r), assoc, h0, comp_zero, comp_zero]
  have hv : Mono v := (Triangle.mor₃_eq_zero_iff_mono₁ _ h).1 hw
  have hr : (𝟙 X - r ≫ inv (u ≫ r) ≫ u) ≫ r = 0 := by simp [Preadditive.sub_comp]
  obtain ⟨b, hb⟩ : ∃ b : X ⟶ B, 𝟙 X - r ≫ inv (u ≫ r) ≫ u = b ≫ v :=
    Triangle.coyoneda_exact₂ _ h _ hr
  have hvb : v ≫ b = 𝟙 B := by
    rw [← cancel_mono v, assoc, ← hb, Preadditive.comp_sub, reassoc_of% hvr]
    simp
  have hub : u ≫ b = 0 := by
    rw [← cancel_mono v, assoc, ← hb, Preadditive.comp_sub, ← assoc u r, IsIso.hom_inv_id_assoc]
    simp
  refine ⟨biprod.lift (r ≫ inv (u ≫ r)) b, ?_, ?_⟩
  · apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [hvb, hub, reassoc_of% hvr, ← assoc u r]
  · rw [biprod.lift_desc, assoc, ← hb, add_sub_cancel]

end Splitting

section Duality

variable {S P Q : Type*} [Category* S] [Category* P] [Category* Q] {L : S ⥤ P} {R : P ⥤ S}
  (adj : L ⊣ R) {L₁ L₂ : P ⥤ Q} {R₁ R₂ : Q ⥤ P} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
  (σ : R₁ ⋙ R ⟶ R₂ ⋙ R)

/-- The morphism between the two compositions of left adjoints that belongs to one between the
compositions of right adjoints. -/
def squareMate : L ⋙ L₂ ⟶ L ⋙ L₁ :=
  (conjugateEquiv (adj.comp adj₁) (adj.comp adj₂)).symm σ

/-- The mate of `σ` for the second and third adjunctions agrees with the one for the composed
adjunctions along the unit of the first one. -/
theorem map_unit_comp_mate (N : S) :
    L.map (adj.unit.app N) ≫ (mate adj₁ adj σ).app (L.obj N) =
      adj₂.unit.app (L.obj N) ≫ R₂.map ((squareMate adj adj₁ adj₂ σ).app N) := by
  apply (adj.homEquiv _ _).injective
  have h₁ := unit_app_comp_map_mate_app adj₁ adj σ (L.obj N)
  have h₂ := adj.unit.naturality (adj.unit.app N)
  have h₃ := unit_conjugateEquiv_symm (adj.comp adj₁) (adj.comp adj₂) σ N
  simp only [Adjunction.homEquiv_unit, Functor.map_comp, Functor.comp_obj, Functor.comp_map,
    Functor.id_obj, Functor.id_map, Adjunction.comp_unit_app, assoc] at *
  rw [← reassoc_of% h₂, h₁]
  exact h₃

variable [Preadditive S] [Preadditive P] [HasBinaryBiproducts S] [HasBinaryBiproducts P]
  [L.Additive] [R.Additive] {D : Q ⥤ P} (τ₁ : D ⟶ R₁) (τ₂ : D ⟶ R₂) {T : S ⥤ S} (ξ : T ⟶ L ⋙ R)
  {T' : P ⥤ P} (ξ' : T' ⟶ L₁ ⋙ R₁)

/-- **Duality**. Let `ξ` be a natural transformation such that the units of the adjunction `L ⊣ R`
at `N`, `T N` and `R K` are direct summands with complement `ξ`. Then composition with the
projection `R (L N) ⟶ T N` is a bijection from the morphisms `K ⟶ L N` to the morphisms
`R K ⟶ T N`. The other hypotheses are about a square of adjunctions: the base change morphisms at
`K` and `L N` are isomorphisms, and there are two complements of the unit of `L₁ ⊣ R₁`, one of which
is a complement of the unit of `L₂ ⊣ R₂` as well. -/
theorem bijective_map_comp_directSumSnd [IsIso σ]
    (hτ : ∀ M, R.map (τ₁.app M) ≫ σ.app M = R.map (τ₂.app M)) [T.Faithful] [T'.Full] [T'.Faithful]
    (K : P) (N : S) [IsIso ((mate adj₁ adj σ).app K)] [IsIso ((mate adj₁ adj σ).app (L.obj N))]
    [IsDirectSum (adj.unit.app N) (ξ.app N)]
    [IsDirectSum (adj.unit.app (T.obj N)) (ξ.app (T.obj N))]
    [IsDirectSum (adj.unit.app (R.obj K)) (ξ.app (R.obj K))]
    [IsDirectSum (adj₁.unit.app K) (ξ'.app K)]
    [IsDirectSum (adj₁.unit.app (L.obj N)) (ξ'.app (L.obj N))]
    [IsDirectSum (adj₁.unit.app K) (τ₁.app (L₁.obj K))]
    [IsDirectSum (adj₁.unit.app (L.obj N)) (τ₁.app (L₁.obj (L.obj N)))]
    [IsDirectSum (adj₂.unit.app (L.obj N) ≫ R₂.map ((squareMate adj adj₁ adj₂ σ).app N))
      (τ₂.app (L₁.obj (L.obj N)))] : Function.Bijective fun h : K ⟶ L.obj N ↦
    R.map h ≫ directSumSnd (adj.unit.app N) (ξ.app N) := by
  let β := mate adj₁ adj σ
  have hβK : IsIso (β.app K) := ‹_›
  have hβN : IsIso (β.app (L.obj N)) := ‹_›
  refine bijective_map_comp (T := L₁ ⋙ D) (S := T)
    (e' := directSumSnd (adj.unit.app (T.obj N)) (ξ.app (T.obj N)))
    (e'' := directSumSnd (adj.unit.app (R.obj K)) (ξ.app (R.obj K)))
    (η := τ₂.app (L₁.obj K) ≫ inv (β.app K))
    (η' := τ₂.app (L₁.obj (L.obj N)) ≫ inv (β.app (L.obj N))) ?_ ?_ ?_ ?_ ?_ T.map_injective
  · intro g
    exact comp_directSumSnd_eq _ _ _ _ (adj.unit.naturality g).symm (ξ.naturality g).symm
  · intro h
    have h₁ := τ₂.naturality (L₁.map h)
    have h₂ := β.naturality h
    have h₃ : R₂.map (L₁.map h) ≫ inv (β.app (L.obj N)) = inv (β.app K) ≫ L.map (R.map h) := by
      rw [IsIso.comp_inv_eq, assoc, IsIso.eq_inv_comp]
      exact h₂.symm
    simp only [Functor.comp_map] at h₁ ⊢
    rw [← assoc, h₁, assoc, assoc, h₃]
  · have := isDirectSum_map (adj.unit.app N) (ξ.app N) L
    have : IsDirectSum (L.map (adj.unit.app N))
        (τ₂.app (L₁.obj (L.obj N)) ≫ inv (β.app (L.obj N))) := by
      rw [← isDirectSum_iff_comp _ _ (β.app (L.obj N)), assoc, IsIso.inv_hom_id, comp_id,
        map_unit_comp_mate adj adj₁ adj₂ σ N]
      assumption
    rw [map_directSumSnd]
    exact isIso_comp_directSumSnd (hw := this) (L.map (adj.unit.app N)) (L.map (ξ.app N)) _
  · have : IsDirectSum (adj.unit.app (R.obj K)) (R.map (τ₂.app (L₁.obj K) ≫ inv (β.app K))) := by
      rw [← isDirectSum_iff_comp _ _ (R.map (β.app K)), ← R.map_comp, assoc, IsIso.inv_hom_id,
        comp_id, ← hτ, unit_app_comp_map_mate_app adj₁ adj σ K, isDirectSum_iff_comp]
      exact isDirectSum_map _ _ _
    have := isIso_comp_directSumSnd (adj.unit.app (R.obj K)) (ξ.app (R.obj K))
      (R.map (τ₂.app (L₁.obj K) ≫ inv (β.app K)))
    infer_instance
  · have h (h : K ⟶ L.obj N) : D.map (L₁.map h) ≫ τ₁.app (L₁.obj (L.obj N)) ≫
        directSumSnd (adj₁.unit.app (L.obj N)) (ξ'.app (L.obj N)) =
          (τ₁.app (L₁.obj K) ≫ directSumSnd (adj₁.unit.app K) (ξ'.app K)) ≫ T'.map h := by
      have h₁ := τ₁.naturality (L₁.map h)
      have h₂ := comp_directSumSnd_eq _ _ (adj₁.unit.app (L.obj N)) (ξ'.app (L.obj N))
        (adj₁.unit.naturality h).symm (ξ'.naturality h).symm
      rw [reassoc_of% h₁, assoc]
      exact congrArg _ h₂
    have h₁ := isIso_comp_directSumSnd (adj₁.unit.app K) (ξ'.app K) (τ₁.app (L₁.obj K))
    have h₂ := isIso_comp_directSumSnd (adj₁.unit.app (L.obj N)) (ξ'.app (L.obj N))
      (τ₁.app (L₁.obj (L.obj N)))
    refine ⟨fun a b hab ↦ T'.map_injective ?_, fun g ↦ ⟨T'.preimage (inv (τ₁.app (L₁.obj K) ≫
      directSumSnd (adj₁.unit.app K) (ξ'.app K)) ≫ g ≫ τ₁.app (L₁.obj (L.obj N)) ≫
        directSumSnd (adj₁.unit.app (L.obj N)) (ξ'.app (L.obj N))), ?_⟩⟩
    · rw [← cancel_epi (τ₁.app (L₁.obj K) ≫ directSumSnd (adj₁.unit.app K) (ξ'.app K)), ← h, ← h]
      exact congrArg (· ≫ _) hab
    · rw [← cancel_mono (τ₁.app (L₁.obj (L.obj N)) ≫
        directSumSnd (adj₁.unit.app (L.obj N)) (ξ'.app (L.obj N)))]
      refine (h _).trans ?_
      rw [T'.map_preimage, IsIso.hom_inv_id_assoc]

end Duality

end ComparisonTheorems.GeometricCanonicalBasis
