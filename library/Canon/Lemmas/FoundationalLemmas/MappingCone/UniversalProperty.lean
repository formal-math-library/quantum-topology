import Canon.AlgebraicTopology.Spectrum.MappingCone
import Canon.Lemmas.AlgebraicTopology.Spectrum.ConstantMatrixGroupSpectrum
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The universal property of the mapping cone of a morphism of spectra

For a morphism `f : X ⟶ Y` of spectra with symmetries, a morphism `g : Y ⟶ Z` extends along
`i : Y ⟶ C(f)` exactly when `f ≫ g` is null-homotopic through morphisms of spectra, and an
extension is determined by `g` and its homotopy. In particular `f ≫ i` is null-homotopic, and the
mapping cone of an identity is contractible through morphisms. The level
`pₙ : C(f)ₙ → S¹ ∧ Xₙ` of the projection is a quotient map of topological spaces.
-/

open CategoryTheory OnePoint Topology MatrixGroupSpectrum
open scoped unitInterval

universe u

namespace FoundationalLemmas.MappingCone

variable {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)} [∀ n, LocallyCompactSpace (G n)]
  {X Y Z : MatrixGroupSpectrum.{u} ℝ G}

/-- The morphism `X ⟶ C(f)`, `x ↦ t ∧ x`, at a fixed cone coordinate `t`. -/
noncomputable def coneHom (f : X ⟶ Y) (t : I) : X ⟶ (mappingCone f).1 :=
  ⟨fun _ x => Quot.mk _ (Sum.inl (t, x)),
    fun _ => continuous_quot_mk.comp (continuous_inl.comp (Continuous.prodMk_right t)),
    fun n => Quot.sound (coneRel.inl_base f n t), fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

/-- The morphisms `coneHom f t` depend continuously on `t`. -/
theorem continuous_coneHom (f : X ⟶ Y) (n : ℕ) :
    Continuous fun q : I × X.X n => (coneHom f q.1).f n q.2 :=
  continuous_quot_mk.comp continuous_inl

/-- At the end `0` of the interval, `coneHom f` is trivial. -/
theorem coneHom_zero (f : X ⟶ Y) (n : ℕ) (x : X.X n) :
    (coneHom f 0).f n x = (mappingCone f).1.base n :=
  Quot.sound ⟨0, x, rfl, Or.inr ⟨Or.inl rfl, rfl⟩⟩

/-- At the end `1` of the interval, `coneHom f` is `f ≫ i`: the family is a null-homotopy of
`f ≫ i`. -/
theorem coneHom_one (f : X ⟶ Y) : coneHom f 1 = f ≫ (mappingCone f).2.1 :=
  hom_ext (funext fun _ => funext fun x => Quot.sound ⟨1, x, rfl, Or.inl ⟨rfl, rfl⟩⟩)

/-- A morphism out of the mapping cone is determined by its composites with `i` and with the
morphisms `coneHom f t`. -/
theorem hom_ext_cone {f : X ⟶ Y} {φ ψ : (mappingCone f).1 ⟶ Z}
    (hi : (mappingCone f).2.1 ≫ φ = (mappingCone f).2.1 ≫ ψ)
    (hc : ∀ t, coneHom f t ≫ φ = coneHom f t ≫ ψ) : φ = ψ := by
  refine hom_ext (funext fun n => funext <| Quot.ind fun a => ?_)
  rcases a with ⟨t, x⟩ | y
  · exact congrArg (fun χ : X ⟶ Z => χ.f n x) (hc t)
  · exact congrArg (fun χ : Y ⟶ Z => χ.f n y) hi

/-- A morphism `g : Y ⟶ Z` and a null-homotopy `h` of `f ≫ g` through morphisms of spectra are
the restrictions of exactly one morphism `C(f) ⟶ Z`. -/
theorem existsUnique_desc (f : X ⟶ Y) (g : Y ⟶ Z) (h : I → (X ⟶ Z))
    (hc : ∀ n, Continuous fun q : I × X.X n => (h q.1).f n q.2)
    (h0 : ∀ n x, (h 0).f n x = Z.base n) (h1 : h 1 = f ≫ g) :
    ∃! φ : (mappingCone f).1 ⟶ Z,
      (mappingCone f).2.1 ≫ φ = g ∧ ∀ t, coneHom f t ≫ φ = h t := by
  let F (n : ℕ) : Quot (coneRel f n) → Z.X n :=
    Quot.lift (Sum.elim (fun q => (h q.1).f n q.2) (g.f n)) (by
      rintro _ _ ⟨t, x, rfl, ⟨rfl, rfl⟩ | ⟨h', rfl⟩⟩
      · exact congrArg (fun χ : X ⟶ Z => χ.f n x) h1
      · refine Eq.trans ?_ (g.f_base n).symm
        rcases h' with rfl | rfl
        · exact h0 n x
        · exact (h t).f_base n)
  let φ : (mappingCone f).1 ⟶ Z :=
    ⟨F, fun n => continuous_quot_lift _ (continuous_sum_dom.2 ⟨hc n, g.continuous_f n⟩),
      g.f_base, fun n A => Quot.ind fun a => by
        rcases a with q | y
        · exact (h q.1).f_act n A q.2
        · exact g.f_act n A y,
      fun n m k hk => Quot.ind fun a v => by
        rcases a with q | y
        · exact (h q.1).f_σ n m k hk q.2 v
        · exact g.f_σ n m k hk y v⟩
  have hi : (mappingCone f).2.1 ≫ φ = g := hom_ext rfl
  have hh : ∀ t, coneHom f t ≫ φ = h t := fun t => hom_ext rfl
  exact ⟨φ, ⟨hi, hh⟩, fun ψ hψ =>
    hom_ext_cone (hψ.1.trans hi.symm) fun t => (hψ.2 t).trans (hh t).symm⟩

/-- The universal property of `i : Y ⟶ C(f)`: a morphism `g : Y ⟶ Z` extends along `i` exactly
when `f ≫ g` is null-homotopic through morphisms of spectra. -/
theorem exists_incl_comp_eq_iff (f : X ⟶ Y) (g : Y ⟶ Z) :
    (∃ φ : (mappingCone f).1 ⟶ Z, (mappingCone f).2.1 ≫ φ = g) ↔
      ∃ h : I → (X ⟶ Z), (∀ n, Continuous fun q : I × X.X n => (h q.1).f n q.2) ∧
        (∀ n x, (h 0).f n x = Z.base n) ∧ h 1 = f ≫ g := by
  refine ⟨?_, fun ⟨h, hc, h0, h1⟩ => ?_⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨fun t => coneHom f t ≫ φ, fun n => (φ.continuous_f n).comp (continuous_coneHom f n),
      fun n x => (congrArg (φ.f n) (coneHom_zero f n x)).trans (φ.f_base n),
      by rw [← Category.assoc, ← coneHom_one]⟩
  · obtain ⟨φ, ⟨hi, -⟩, -⟩ := existsUnique_desc f g h hc h0 h1
    exact ⟨φ, hi⟩

/-- The mapping cone of an identity morphism is contractible through morphisms of spectra, by
`(s, t ∧ x) ↦ (s t) ∧ x`. -/
theorem exists_contraction_id (X : MatrixGroupSpectrum.{u} ℝ G) :
    ∃ H : I → ((mappingCone (𝟙 X)).1 ⟶ (mappingCone (𝟙 X)).1),
      (∀ n, Continuous fun q : I × (mappingCone (𝟙 X)).1.X n => (H q.1).f n q.2) ∧
        (∀ n c, (H 0).f n c = (mappingCone (𝟙 X)).1.base n) ∧ H 1 = 𝟙 _ := by
  choose H hi hc using fun s : I => (existsUnique_desc (𝟙 X) (coneHom (𝟙 X) s)
    (fun t => coneHom (𝟙 X) (s * t))
    (fun n => (continuous_coneHom (𝟙 X) n).comp
      ((continuous_const.mul continuous_fst).prodMk continuous_snd))
    (fun n x => by rw [mul_zero]; exact coneHom_zero _ n x)
    (by rw [mul_one, Category.id_comp])).exists
  refine ⟨H, fun n => ?_, fun n => Quot.ind fun a => ?_, hom_ext_cone ?_ fun t => ?_⟩
  · refine isQuotientMap_quot_mk.continuous_lift_prod_right
      (continuous_prod_sum_dom ?_ ?_)
    · exact ((continuous_coneHom (𝟙 X) n).comp
        ((continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd))).congr
        fun q => (congrArg (fun χ : X ⟶ _ => χ.f n q.2.2) (hc q.1 q.2.1)).symm
    · exact (continuous_coneHom (𝟙 X) n).congr
        fun q => (congrArg (fun χ : X ⟶ _ => χ.f n q.2) (hi q.1)).symm
  · rcases a with ⟨t, x⟩ | x
    · exact (congrArg (fun χ : X ⟶ _ => χ.f n x) (hc 0 t)).trans
        (by rw [zero_mul]; exact coneHom_zero _ n x)
    · exact (congrArg (fun χ : X ⟶ _ => χ.f n x) (hi 0)).trans (coneHom_zero _ n x)
  · rw [hi, coneHom_one, Category.id_comp, Category.comp_id]
  · rw [hc, one_mul, Category.comp_id]

/-- The map `t : [0, 1] → S¹` is onto. -/
theorem circleParam_surjective : Function.Surjective circleParam := by
  intro s
  induction s using OnePoint.rec with
  | infty => exact ⟨0, circleParam_zero⟩
  | coe r =>
    obtain ⟨t, ht, h⟩ := intermediate_value_Icc zero_le_one
      (f := fun t : ℝ => 2 * t - 1 - r * (t * (1 - t))) (by fun_prop)
      (show (0 : ℝ) ∈ Set.Icc _ _ by norm_num)
    simp only at h
    have hne : t * (1 - t) ≠ 0 := fun e => by
      rw [e, mul_zero, sub_zero] at h
      rw [show t = 1 / 2 by linarith] at e
      norm_num at e
    refine ⟨⟨t, ht⟩, (if_neg hne).trans (congrArg _ ?_)⟩
    rw [div_eq_iff hne]
    linarith

/-- The projection `pₙ : C(f)ₙ → S¹ ∧ Xₙ` is a quotient map: the suspension carries the quotient
topology of the cone. -/
theorem isQuotientMap_proj (f : X ⟶ Y) (n : ℕ) : IsQuotientMap ((mappingCone f).2.2.f n) := by
  have hq : IsQuotientMap fun q : I × X.X n =>
      SmashProduct.mk (∞ : OnePoint ℝ) (X.base n) (circleParam q.1) q.2 :=
    (isQuotientMap_quot_mk (r := fun p q : OnePoint ℝ × X.X n =>
        (p.1 = ∞ ∨ p.2 = X.base n) ∧ (q.1 = ∞ ∨ q.2 = X.base n))).comp
      ((continuous_circleParam.isProperMap.prodMap isProperMap_id).isClosedMap.isQuotientMap
        (continuous_circleParam.prodMap continuous_id)
        (circleParam_surjective.prodMap Function.surjective_id))
  exact IsQuotientMap.of_comp (f := fun q => Quot.mk (coneRel f n) (Sum.inl q))
    (continuous_quot_mk.comp continuous_inl) ((mappingCone f).2.2.continuous_f n) hq

end FoundationalLemmas.MappingCone
