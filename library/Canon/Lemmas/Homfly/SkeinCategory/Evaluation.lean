/-
The Hecke algebra injects into a skein category when enough specialisations are faithful.
-/
import Canon.Lemmas.Homfly.SkeinCategory.Coefficients
import Canon.Lemmas.Homfly.SkeinCategory.HeckeSurjective
import Canon.Lemmas.Homfly.SkeinCategory.UniformSpan
import Canon.Lemmas.Homfly.SkeinCategory.VectorFunctor

/-!
# Faithfulness from specialisations

Let the parameters of a skein category be the values under a surjection `ev : R → k` of parameters
in `R`, and let specialisations `φ i : R → K` separate what `ev` does not kill.  If for every `i`
a linear braided category has a braided functor on framed tangles with the three relations at
`φ i`, on whose `n` upward points the Hecke algebra acts faithfully, then the Hecke algebra acts
faithfully on `n` upward points of the skein category: an element that dies in the skein category
lifts to a combination of tangles with value zero in all the specialisations.

## Main results

* `Homfly.heckeEnd_injective_of_evaluations`: the criterion.
-/

open CategoryTheory MonoidalCategory BraidRep TangleB

universe w₁ w w' v u t

noncomputable section

namespace Homfly

section Transport

variable {R : Type w₁} [CommRing R] {K : Type w'} [CommRing K] (φ : R →+* K) {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear K C] [MonoidalCategory C] [BraidedCategory C]
  [MonoidalPreadditive C] [MonoidalLinear K C] (F : FT ⥤ C) [F.Braided] {x : Rˣ} {z : R}

/-- A combination of braids acts as the conjugate of its image. -/
theorem heckeEnd_heckeMap_sum
    (hY : (↑(Units.map φ.toMonoidHom x)⁻¹ : K) •
        (β_ (F.obj (FT.of [false])) (F.obj (FT.of [false]))).hom -
      ((Units.map φ.toMonoidHom x : Kˣ) : K) •
        (β_ (F.obj (FT.of [false])) (F.obj (FT.of [false]))).inv =
        φ z • 𝟙 (F.obj (FT.of [false]) ⊗ F.obj (FT.of [false])))
    (n : ℕ) (c : Braid.BraidGroup n →₀ R) :
    heckeEnd (Units.map φ.toMonoidHom x) (φ z) (F.obj (FT.of [false])) hY n
        (heckeMap φ z n (c.sum fun b r => r • crossingHom x z n b)) =
      (tensorPowIso F (FT.of [false]) n).hom ≫
        (c.sum fun b r => φ r • F.map (rep (FT.of [false]) n b).hom) ≫
          (tensorPowIso F (FT.of [false]) n).inv := by
  induction c using Finsupp.induction_linear with
  | zero =>
    rw [Finsupp.sum_zero_index, Finsupp.sum_zero_index, map_zero, map_zero, Limits.zero_comp,
      Limits.comp_zero]
  | add c d hc hd =>
    rw [Finsupp.sum_add_index' (by simp) (fun b r r' => add_smul r r' _),
      Finsupp.sum_add_index' (by simp) (fun b r r' => by rw [map_add, add_smul]), map_add,
      map_add, hc, hd, Preadditive.add_comp, Preadditive.comp_add]
  | single b r =>
    erw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      heckeMap_smul, heckeMap_crossingHom, map_smul, heckeEnd_crossingHom,
      ← mapAutTensorPow_rep F, mapAutTensorPow_hom, Linear.smul_comp, Linear.comp_smul]

omit [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear K C] in
/-- The value of a combination of braids. -/
theorem value_sum_braids (G : FT ⥤ C) (n : ℕ) (c : Braid.BraidGroup n →₀ R) :
    value φ G (c.sum fun b r => r •
        (FreeLinear.single (rep (FT.of [false]) n b).hom :
          (⟨tensorPow (FT.of [false]) n⟩ : FreeLinear R FT) ⟶ ⟨tensorPow (FT.of [false]) n⟩)) =
      c.sum fun b r => φ r • G.map (rep (FT.of [false]) n b).hom := by
  rw [map_finsuppSum]
  exact Finsupp.sum_congr fun b _ =>
    (value_smul φ G _ _).trans (congrArg (_ • ·) (value_single φ G _))

end Transport

section Kernel

variable {R : Type w₁} [CommRing R] {k : Type w} [Field k] {ev : R →+* k}
  (hev : Function.Surjective ev) {K : Type w'} [CommRing K] {ι : Type t} (φ : ι → R →+* K)
  {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear K (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] [∀ i, MonoidalPreadditive (C i)]
  [∀ i, MonoidalLinear K (C i)] (F : ∀ i, FT ⥤ C i) [∀ i, (F i).Braided]

/-- The combinations of tangles that lift to combinations with value zero in all the
specialisations, as a tensor ideal. -/
def evaluationKernel : TensorIdeal k (FreeLinear k FT) where
  hom X Y :=
    { carrier := {f | ∃ g : (⟨X.obj⟩ : FreeLinear R FT) ⟶ ⟨Y.obj⟩,
        coef ev g = f ∧ ∀ i, value (φ i) (F i) g = 0}
      zero_mem' := ⟨0, map_zero _, fun i => map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨g, rfl, hg⟩ ⟨g', rfl, hg'⟩
        exact ⟨g + g', map_add _ _ _, fun i => by rw [map_add, hg, hg', add_zero]⟩
      smul_mem' := by
        rintro r _ ⟨g, rfl, hg⟩
        obtain ⟨r', rfl⟩ := hev r
        exact ⟨r' • g, coef_smul _ _ _, fun i => by rw [value_smul, hg, smul_zero]⟩ }
  comp_mem := by
    intro X Y Z α hα β γ
    obtain ⟨g, rfl, hg⟩ := hα
    obtain ⟨b, hb⟩ := coef_surjective ev hev (X := (⟨Y.obj⟩ : FreeLinear R FT)) (Y := ⟨Z.obj⟩) β
    obtain ⟨c, hc⟩ := coef_surjective ev hev (X := (⟨Z.obj⟩ : FreeLinear R FT)) (Y := ⟨X.obj⟩) γ
    exact ⟨⟨c ≫ g, by rw [coef_comp, hc], fun i => by rw [value_comp, hg, Limits.comp_zero]⟩,
      ⟨g ≫ b, by rw [coef_comp, hb], fun i => by rw [value_comp, hg, Limits.zero_comp]⟩⟩
  tensor_mem := by
    intro X Y Z T α hα β
    obtain ⟨g, rfl, hg⟩ := hα
    obtain ⟨b, hb⟩ := coef_surjective ev hev (X := (⟨Z.obj⟩ : FreeLinear R FT)) (Y := ⟨T.obj⟩) β
    refine ⟨⟨g ▷ (⟨Z.obj⟩ : FreeLinear R FT) ≫ (⟨Y.obj⟩ : FreeLinear R FT) ◁ b, ?_,
        fun i => ?_⟩,
      ⟨b ▷ (⟨X.obj⟩ : FreeLinear R FT) ≫ (⟨T.obj⟩ : FreeLinear R FT) ◁ g, ?_, fun i => ?_⟩⟩
    · refine (coef_comp ev _ _).trans ((congrArg₂ (· ≫ ·) (coef_whiskerRight ev g _)
        (coef_whiskerLeft ev _ b)).trans ?_)
      rw [hb]
      exact (MonoidalCategory.tensorHom_def _ _).symm
    · refine (value_comp _ _ _ _).trans ?_
      have h0 := value_whiskerRight (φ i) (F i) g (⟨Z.obj⟩ : FreeLinear R FT)
      rw [hg, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero] at h0
      exact (congrArg (· ≫ _) h0).trans Limits.zero_comp
    · refine (coef_comp ev _ _).trans ((congrArg₂ (· ≫ ·) (coef_whiskerRight ev b _)
        (coef_whiskerLeft ev _ g)).trans ?_)
      rw [hb]
      exact (MonoidalCategory.tensorHom_def _ _).symm
    · refine (value_comp _ _ _ _).trans ?_
      have h0 := value_whiskerLeft (φ i) (F i) (⟨T.obj⟩ : FreeLinear R FT) g
      rw [hg, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero] at h0
      exact (congrArg (_ ≫ ·) h0).trans Limits.comp_zero

/-- The relations lift to combinations with value zero. -/
theorem skeinTensorIdeal_le_evaluationKernel {x V : Rˣ} {z δ : R}
    (hcross : ∀ i, φ i (↑x⁻¹ : R) • (F i).map (β_ (FT.of [false]) (FT.of [false])).hom -
      φ i (x : R) • (F i).map (β_ (FT.of [false]) (FT.of [false])).inv =
        φ i z • 𝟙 ((F i).obj (FT.of [false] ⊗ FT.of [false])))
    (hkink : ∀ i, (F i).map (FT.twist.hom.app (FT.of [false])) =
      φ i ((x : R) * (↑V⁻¹ : R)) • 𝟙 ((F i).obj (FT.of [false])))
    (hcirc : ∀ i, (F i).map Homfly.circle = φ i δ • 𝟙 ((F i).obj (FT.of [])))
    (X Y : FreeLinear k FT) :
    (skeinTensorIdeal k (Units.map ev.toMonoidHom x) (Units.map ev.toMonoidHom V) (ev z)
      (ev δ)).hom X Y ≤ (evaluationKernel hev φ F).hom X Y := by
  refine TensorIdeal.generate_le (fun A B f hf => ?_) X Y
  have hc : ∀ (P : FreeLinear R FT) (r : R) (T : P.obj ⟶ P.obj),
      coef ev (r • (FreeLinear.single T : P ⟶ P)) =
        ev r • (FreeLinear.single T : (⟨P.obj⟩ : FreeLinear k FT) ⟶ ⟨P.obj⟩) := fun P r T =>
    (coef_smul ev r _).trans (congrArg (_ • ·) (coef_single ev T))
  have hv : ∀ i (P : FreeLinear R FT) (r : R) (T : P.obj ⟶ P.obj),
      value (φ i) (F i) (r • (FreeLinear.single T : P ⟶ P)) = φ i r • (F i).map T :=
    fun i P r T => (value_smul _ _ r _).trans (congrArg (_ • ·) (value_single _ _ T))
  cases hf with
  | crossing =>
    let P : FreeLinear R FT := ⟨FT.of [false, false]⟩
    refine ⟨(↑x⁻¹ : R) • (FreeLinear.single (β_ (FT.of [false]) (FT.of [false])).hom : P ⟶ P) -
      (x : R) • (FreeLinear.single (β_ (FT.of [false]) (FT.of [false])).inv : P ⟶ P) -
        z • (FreeLinear.single (𝟙 (FT.of [false, false])) : P ⟶ P), ?_, fun i => ?_⟩
    · refine ((map_sub _ _ _).trans (congrArg₂ (· - ·) ((map_sub _ _ _).trans (congrArg₂ (· - ·)
        (hc _ _ _) (hc _ _ _))) (hc _ _ _))).trans ?_
      rfl
    · refine ((map_sub _ _ _).trans (congrArg₂ (· - ·) ((map_sub _ _ _).trans (congrArg₂ (· - ·)
        (hv i _ _ _) (hv i _ _ _))) (hv i _ _ _))).trans ?_
      rw [CategoryTheory.Functor.map_id]
      exact sub_eq_zero.2 (hcross i)
  | kink =>
    let P : FreeLinear R FT := ⟨FT.of [false]⟩
    refine ⟨(FreeLinear.single (FT.twist.hom.app (FT.of [false])) : P ⟶ P) -
      ((x : R) * (↑V⁻¹ : R)) • (FreeLinear.single (𝟙 (FT.of [false])) : P ⟶ P), ?_,
      fun i => ?_⟩
    · refine ((map_sub _ _ _).trans (congrArg₂ (· - ·) (coef_single ev _) (hc _ _ _))).trans ?_
      rw [map_mul]
      rfl
    · refine ((map_sub _ _ _).trans (congrArg₂ (· - ·) (value_single _ _ _) (hv i _ _ _))).trans ?_
      rw [CategoryTheory.Functor.map_id]
      exact sub_eq_zero.2 (hkink i)
  | circle =>
    let P : FreeLinear R FT := ⟨FT.of []⟩
    refine ⟨(FreeLinear.single Homfly.circle : P ⟶ P) -
      δ • (FreeLinear.single (𝟙 (FT.of [])) : P ⟶ P), ?_, fun i => ?_⟩
    · refine ((map_sub _ _ _).trans (congrArg₂ (· - ·) (coef_single ev _) (hc _ _ _))).trans ?_
      rfl
    · refine ((map_sub _ _ _).trans (congrArg₂ (· - ·) (value_single _ _ _) (hv i _ _ _))).trans ?_
      rw [CategoryTheory.Functor.map_id]
      exact sub_eq_zero.2 (hcirc i)

end Kernel

/-- **The criterion.**  If specialisations with faithful actions of the Hecke algebra separate
what evaluation does not kill, the Hecke algebra acts faithfully in the skein category. -/
theorem heckeEnd_injective_of_evaluations {R : Type w₁} [CommRing R] {k : Type w} [Field k]
    (ev : R →+* k) (hev : Function.Surjective ev) {K : Type w'} [Field K] {ι : Type t}
    (φ : ι → R →+* K) (sep : ∀ r, (∀ i, φ i r = 0) → ev r = 0)
    {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear K (C i)]
    [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] [∀ i, MonoidalPreadditive (C i)]
    [∀ i, MonoidalLinear K (C i)] (F : ∀ i, FT ⥤ C i) [∀ i, (F i).Braided]
    {x V : Rˣ} {z δ : R}
    (hkink : ∀ i, (F i).map (FT.twist.hom.app (FT.of [false])) =
      φ i ((x : R) * (↑V⁻¹ : R)) • 𝟙 ((F i).obj (FT.of [false])))
    (hcirc : ∀ i, (F i).map Homfly.circle = φ i δ • 𝟙 ((F i).obj (FT.of [])))
    (hY : ∀ i, (↑(Units.map (φ i).toMonoidHom x)⁻¹ : K) •
        (β_ ((F i).obj (FT.of [false])) ((F i).obj (FT.of [false]))).hom -
      ((Units.map (φ i).toMonoidHom x : Kˣ) : K) •
        (β_ ((F i).obj (FT.of [false])) ((F i).obj (FT.of [false]))).inv =
        φ i z • 𝟙 ((F i).obj (FT.of [false]) ⊗ (F i).obj (FT.of [false])))
    {n : ℕ} (hinj : ∀ i, Function.Injective (heckeEnd (Units.map (φ i).toMonoidHom x) (φ i z)
      ((F i).obj (FT.of [false])) (hY i) n))
    {x' V' : kˣ} {z' δ' : k} (hx : Units.map ev.toMonoidHom x = x')
    (hV : Units.map ev.toMonoidHom V = V') (hz : ev z = z') (hδ : ev δ = δ') :
    Function.Injective (heckeEnd x' z' (SkeinCategory.obj x' V' z' δ' [false])
      (SkeinCategory.crossing_point x' V' z' δ') n) := by
  subst hx hV hz hδ
  set x' := Units.map ev.toMonoidHom x with hx'
  set V' := Units.map ev.toMonoidHom V
  have hcross : ∀ i, φ i (↑x⁻¹ : R) • (F i).map (β_ (FT.of [false]) (FT.of [false])).hom -
      φ i (x : R) • (F i).map (β_ (FT.of [false]) (FT.of [false])).inv =
        φ i z • 𝟙 ((F i).obj (FT.of [false] ⊗ FT.of [false])) := fun i =>
    Homfly.map_crossing (F i) (FT.of [false]) (x := Units.map (φ i).toMonoidHom x) (hY i)
  choose H hH using exists_uniform_combination φ F hcross hkink hcirc n
  rw [injective_iff_map_eq_zero]
  intro h hh
  -- a combination of braids over `R` with value `h`
  obtain ⟨c, rfl⟩ : ∃ c : Braid.BraidGroup n →₀ R,
      heckeMap ev z n (c.sum fun b r => r • crossingHom x z n b) = h := by
    obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
      ((span_range_crossingHom (ev z) n x').ge (Submodule.mem_top (x := h)))
    obtain ⟨c, rfl⟩ := Finsupp.mapRange_surjective ev (map_zero ev) hev d
    refine ⟨c, Eq.trans ?_ hd⟩
    rw [Finsupp.sum_mapRange_index (by simp), map_finsuppSum]
    exact Finsupp.sum_congr fun b _ => by rw [heckeMap_smul, heckeMap_crossingHom]
  -- the combination of tangles dies in the skein category
  let P := FT.of [false]
  let g' : (⟨tensorPow P n⟩ : FreeLinear R FT) ⟶ ⟨tensorPow P n⟩ :=
    c.sum fun b r => r • FreeLinear.single (rep P n b).hom
  set G := SkeinCategory.tangleFunctor x' V' (ev z) (ev δ)
  have h1 : (c.sum fun b r => ev r • G.map (rep P n b).hom) = 0 := by
    have h2 := (heckeEnd_heckeMap_sum ev G (x := x) (z := z)
      (SkeinCategory.crossing_point x' V' (ev z) (ev δ)) n c).symm.trans hh
    rw [← cancel_epi (tensorPowIso G P n).hom, ← cancel_mono (tensorPowIso G P n).inv,
      Limits.comp_zero, Limits.zero_comp, Category.assoc]
    exact h2
  have hq : (skeinTensorIdeal k x' V' (ev z) (ev δ)).quotientFunctor.map (coef ev g') = 0 := by
    have h2 : ∀ f : (⟨tensorPow P n⟩ : FreeLinear R FT) ⟶ ⟨tensorPow P n⟩,
        (skeinTensorIdeal k x' V' (ev z) (ev δ)).quotientFunctor.map (coef ev f) =
          value ev G f := by
      intro f
      induction f using FreeLinear.hom_induction with
      | zero => rw [map_zero, map_zero, Functor.map_zero]; rfl
      | add f f' hf hf' => rw [map_add, map_add, Functor.map_add, hf, hf']; rfl
      | smul r f hf => rw [coef_smul, value_smul, Functor.map_smul, hf]; rfl
      | hsingle T => rw [coef_single, value_single]; rfl
    exact (h2 g').trans ((value_sum_braids ev G n c).trans h1)
  -- so it lifts to a combination with value zero everywhere
  obtain ⟨g, hg, hval⟩ := skeinTensorIdeal_le_evaluationKernel hev φ F hcross hkink hcirc _ _
    (((skeinTensorIdeal k x' V' (ev z) (ev δ)).quotientFunctor_map_eq_zero_iff _).1 hq)
  -- tangles as combinations of braids, for all the specialisations at once
  let Ψ : ((tensorPow P n ⟶ tensorPow P n) →₀ R) →ₗ[R] HeckeAlgebraB R z 1 n :=
    Finsupp.linearCombination R fun T => (H T).sum fun b r => r • crossingHom x z n b
  have hΨ : ∀ i (f : (⟨tensorPow P n⟩ : FreeLinear R FT) ⟶ ⟨tensorPow P n⟩),
      heckeEnd (Units.map (φ i).toMonoidHom x) (φ i z) ((F i).obj P) (hY i) n
          (heckeMap (φ i) z n (Ψ f)) =
        (tensorPowIso (F i) P n).hom ≫ value (φ i) (F i) f ≫ (tensorPowIso (F i) P n).inv := by
    intro i f
    induction f using FreeLinear.hom_induction with
    | zero =>
      rw [map_zero, map_zero, map_zero, map_zero, Limits.zero_comp, Limits.comp_zero]
    | add f f' hf hf' =>
      erw [map_add, map_add, map_add, map_add, hf, hf', Preadditive.add_comp,
        Preadditive.comp_add]
    | smul r f hf =>
      erw [map_smul, heckeMap_smul, map_smul, hf, value_smul, Linear.smul_comp, Linear.comp_smul]
    | hsingle T =>
      rw [value_single, show Ψ (FreeLinear.single T) = (H T).sum fun b r =>
        r • crossingHom x z n b from (Finsupp.linearCombination_single R 1 T).trans (one_smul R _),
        heckeEnd_heckeMap_sum, hH T i]
  have hzero : heckeMap ev z n (Ψ g) = 0 :=
    heckeMap_eq_zero φ ev sep fun i => hinj i (by
      rw [hΨ, hval, Limits.zero_comp, Limits.comp_zero, map_zero])
  have hcomb : ∀ f : (tensorPow P n ⟶ tensorPow P n) →₀ R, heckeMap ev z n (Ψ f) =
      Finsupp.linearCombination k
        (fun T => heckeMap ev z n ((H T).sum fun b r => r • crossingHom x z n b))
        (Finsupp.mapRange ev (map_zero ev) f) := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f f' hf hf' => rw [map_add, map_add, hf, hf', Finsupp.mapRange_add (map_add ev), map_add]
    | single T r =>
      rw [Finsupp.mapRange_single, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, heckeMap_smul]
  have hzero' : heckeMap ev z n (Ψ g') = 0 := by
    rw [hcomb] at hzero ⊢
    exact (congrArg _ hg.symm).trans hzero
  have hdiff : heckeMap ev z n (Ψ g' - c.sum fun b r => r • crossingHom x z n b) = 0 :=
    heckeMap_eq_zero φ ev sep fun i => hinj i (by
      rw [map_sub, map_sub, hΨ, heckeEnd_heckeMap_sum, map_zero, sub_eq_zero]
      congr 2
      exact value_sum_braids (φ i) (F i) n c)
  rwa [map_sub, hzero', zero_sub, neg_eq_zero] at hdiff

end Homfly

end
