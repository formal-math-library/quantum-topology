/-
Lie bialgebras in the category of series and Lie bialgebras over the power series ring.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Structures
import Canon.Lemmas.Quantization.BimonQUE
import Canon.Lemmas.Quantization.SeriesModuleLinear
import Canon.FurtherTheorems.LieQuantization

/-!
# Lie bialgebras in the category of series

A Lie bialgebra in the symmetric monoidal category of modules and series of linear maps is a Lie
bialgebra over `k⟦h⟧` in the sense of `FurtherTheorems.LieQuantization.FormalLieBialgCat`.
-/

universe u v w

open CategoryTheory MonoidalCategory
open Finset (antidiagonal)
open FormalHom (SeriesModule const)
open FormalLinearMap (seriesComp seriesConst seriesTensor)
open FurtherTheorems.LieQuantization
open scoped TensorProduct

namespace FurtherTheorems.EtingofKazhdan

section Series

variable {k : Type u} [CommRing k] {X Y Z : SeriesModule.{u, v} k}

/-- The values of the coefficients of a composite. -/
theorem series_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (x : X.carrier) :
    (f ≫ g).series n x = ∑ p ∈ antidiagonal n, g.series p.1 (f.series p.2 x) := by
  rw [SeriesModule.series_comp, FormalHom.comp_apply, LinearMap.sum_apply]
  rfl

/-- The values of the coefficients of a composite with a constant first morphism. -/
theorem series_const_comp_apply {f : X ⟶ Y} {f₀ : X.carrier →ₗ[k] Y.carrier}
    (hf : f.series = const f₀) (g : Y ⟶ Z) (n : ℕ) (x : X.carrier) :
    (f ≫ g).series n x = g.series n (f₀ x) := by
  rw [SeriesModule.series_comp, hf, FormalHom.comp_const]
  rfl

/-- The values of the coefficients of a composite with a constant second morphism. -/
theorem series_comp_const_apply (f : X ⟶ Y) {g : Y ⟶ Z} {g₀ : Y.carrier →ₗ[k] Z.carrier}
    (hg : g.series = const g₀) (n : ℕ) (x : X.carrier) :
    (f ≫ g).series n x = g₀ (f.series n x) := by
  rw [SeriesModule.series_comp, hg, FormalHom.const_comp]
  rfl

/-- The exchange of the first two of three factors is constant. -/
theorem series_swapLeft : (swapLeft X Y Z).series =
    const (TensorProduct.leftComm k X.carrier Y.carrier Z.carrier).toLinearMap := by
  change FormalHom.comp (FormalHom.comp
      (const (TensorProduct.assoc k Y.carrier X.carrier Z.carrier).toLinearMap)
      (FormalHom.rTensor Z.carrier (const (TensorProduct.comm k X.carrier Y.carrier).toLinearMap)))
      (const (TensorProduct.assoc k X.carrier Y.carrier Z.carrier).symm.toLinearMap) = _
  rw [FormalHom.rTensor_const, FormalHom.const_comp_const, FormalHom.const_comp_const]
  rfl

end Series

section Coefficients

variable {k : Type u} [CommRing k] {V : SeriesModule.{u, v} k} (b : V ⊗ V ⟶ V) (d : V ⟶ V ⊗ V)

/-- The laws of a bracket, in terms of the coefficients: it is antisymmetric. -/
theorem bracket_symm_iff : (β_ V V).hom ≫ b = -b ↔ ∀ (n : ℕ) (x y : V.carrier),
    b.series n (y ⊗ₜ[k] x) = -b.series n (x ⊗ₜ[k] y) := by
  have h : ∀ n (x y : V.carrier),
      ((β_ V V).hom ≫ b).series n (x ⊗ₜ[k] y) = b.series n (y ⊗ₜ[k] x) :=
    fun n x y => series_const_comp_apply (f := (β_ V V).hom) rfl _ _ _
  refine ⟨fun h' n x y => ?_, fun h' => SeriesModule.hom_ext (funext fun n =>
    TensorProduct.ext' fun x y => (h n x y).trans (h' n x y))⟩
  rw [← h, h']
  rfl

/-- The laws of a cobracket, in terms of the coefficients: it is antisymmetric. -/
theorem cobracket_symm_iff : d ≫ (β_ V V).hom = -d ↔ ∀ (n : ℕ) (x : V.carrier),
    TensorProduct.comm k V.carrier V.carrier (d.series n x) = -d.series n x := by
  have h : ∀ n (x : V.carrier),
      (d ≫ (β_ V V).hom).series n x = TensorProduct.comm k V.carrier V.carrier (d.series n x) :=
    fun n x => series_comp_const_apply _ (g := (β_ V V).hom) rfl _ _
  refine ⟨fun h' n x => ?_, fun h' => SeriesModule.hom_ext (funext fun n =>
    LinearMap.ext fun x => (h n x).trans (h' n x))⟩
  rw [← h, h']
  rfl

/-- The laws of a bracket, in terms of the coefficients: the Jacobi identity. -/
theorem leibniz_iff : V ◁ b ≫ b = (α_ V V V).inv ≫ b ▷ V ≫ b + swapLeft V V V ≫ V ◁ b ≫ b ↔
    ∀ (n : ℕ) (x y z : V.carrier),
      ∑ p ∈ antidiagonal n, b.series p.1 (x ⊗ₜ[k] b.series p.2 (y ⊗ₜ[k] z)) =
        ∑ p ∈ antidiagonal n, (b.series p.1 (b.series p.2 (x ⊗ₜ[k] y) ⊗ₜ[k] z) +
          b.series p.1 (y ⊗ₜ[k] b.series p.2 (x ⊗ₜ[k] z))) := by
  have h : ∀ n (x y z : V.carrier), (V ◁ b ≫ b).series n (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
      ∑ p ∈ antidiagonal n, b.series p.1 (x ⊗ₜ[k] b.series p.2 (y ⊗ₜ[k] z)) :=
    fun n x y z => series_comp_apply _ _ _ _
  have h' : ∀ n (x y z : V.carrier), ((α_ V V V).inv ≫ b ▷ V ≫ b +
      swapLeft V V V ≫ V ◁ b ≫ b).series n (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
      ∑ p ∈ antidiagonal n, (b.series p.1 (b.series p.2 (x ⊗ₜ[k] y) ⊗ₜ[k] z) +
          b.series p.1 (y ⊗ₜ[k] b.series p.2 (x ⊗ₜ[k] z))) := fun n x y z => by
    rw [Finset.sum_add_distrib, SeriesModule.series_add, Pi.add_apply, LinearMap.add_apply,
      series_const_comp_apply series_swapLeft, series_const_comp_apply (f := (α_ V V V).inv) rfl,
      series_comp_apply, series_comp_apply]
    rfl
  refine ⟨fun e n x y z => ?_, fun e => SeriesModule.hom_ext (funext fun n =>
    TensorProduct.ext_threefold' fun x y z => ?_)⟩
  · exact (h n x y z).symm.trans ((congrArg (fun f : V ⊗ V ⊗ V ⟶ V =>
      f.series n (x ⊗ₜ[k] (y ⊗ₜ[k] z))) e).trans (h' n x y z))
  · exact (h n x y z).trans ((e n x y z).trans (h' n x y z).symm)

/-- The laws of a cobracket, in terms of the coefficients: the co-Jacobi identity. -/
theorem coleibniz_iff : d ≫ V ◁ d = d ≫ d ▷ V ≫ (α_ V V V).hom + d ≫ V ◁ d ≫ swapLeft V V V ↔
    ∀ (n : ℕ) (x : V.carrier),
      ∑ p ∈ antidiagonal n, (d.series p.1).lTensor V.carrier (d.series p.2 x) =
        ∑ p ∈ antidiagonal n,
          (TensorProduct.assoc k V.carrier V.carrier V.carrier
              ((d.series p.1).rTensor V.carrier (d.series p.2 x)) +
            TensorProduct.leftComm k V.carrier V.carrier V.carrier
              ((d.series p.1).lTensor V.carrier (d.series p.2 x))) := by
  have h : ∀ n (x : V.carrier), (d ≫ V ◁ d).series n x =
      ∑ p ∈ antidiagonal n, (d.series p.1).lTensor V.carrier (d.series p.2 x) :=
    fun n x => series_comp_apply _ _ _ _
  have h' : ∀ n (x : V.carrier),
      (d ≫ d ▷ V ≫ (α_ V V V).hom + d ≫ V ◁ d ≫ swapLeft V V V).series n x =
      ∑ p ∈ antidiagonal n,
          (TensorProduct.assoc k V.carrier V.carrier V.carrier
              ((d.series p.1).rTensor V.carrier (d.series p.2 x)) +
            TensorProduct.leftComm k V.carrier V.carrier V.carrier
              ((d.series p.1).lTensor V.carrier (d.series p.2 x))) := fun n x => by
    rw [Finset.sum_add_distrib, SeriesModule.series_add, Pi.add_apply, LinearMap.add_apply,
      ← Category.assoc, ← Category.assoc, series_comp_const_apply _ series_swapLeft,
      series_comp_const_apply _ (g := (α_ V V V).hom) rfl, series_comp_apply, series_comp_apply,
      map_sum, map_sum]
    rfl
  refine ⟨fun e n x => ?_, fun e => SeriesModule.hom_ext (funext fun n =>
    LinearMap.ext fun x => ?_)⟩
  · rw [← h, ← h', e]
  · exact (h n x).trans ((e n x).trans (h' n x).symm)

/-- The compatibility of a bracket and a cobracket, in terms of the coefficients. -/
theorem cocycle_iff : b ≫ d = (𝟙 (V ⊗ V) - (β_ V V).hom) ≫ V ◁ d ≫
      ((α_ V V V).inv ≫ b ▷ V + swapLeft V V V ≫ V ◁ b) ↔
    ∀ (n : ℕ) (x y : V.carrier),
      ∑ p ∈ antidiagonal n, d.series p.1 (b.series p.2 (x ⊗ₜ[k] y)) =
        ∑ p ∈ antidiagonal n,
          ((TensorProduct.curry (b.series p.1) x).rTensor V.carrier (d.series p.2 y) +
              (TensorProduct.curry (b.series p.1) x).lTensor V.carrier (d.series p.2 y) -
            ((TensorProduct.curry (b.series p.1) y).rTensor V.carrier (d.series p.2 x) +
              (TensorProduct.curry (b.series p.1) y).lTensor V.carrier (d.series p.2 x))) := by
  have hr : ∀ (m : ℕ) (x : V.carrier) (t : V.carrier ⊗[k] V.carrier), (b ▷ V).series m
      ((TensorProduct.assoc k V.carrier V.carrier V.carrier).symm (x ⊗ₜ[k] t)) =
        (TensorProduct.curry (b.series m) x).rTensor V.carrier t := fun m x t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a c => rfl
    | add s t hs ht => rw [TensorProduct.tmul_add, map_add, map_add, map_add, hs, ht]
  have hl : ∀ (m : ℕ) (x : V.carrier) (t : V.carrier ⊗[k] V.carrier), (V ◁ b).series m
      (TensorProduct.leftComm k V.carrier V.carrier V.carrier (x ⊗ₜ[k] t)) =
        (TensorProduct.curry (b.series m) x).lTensor V.carrier t := fun m x t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a c => rfl
    | add s t hs ht => rw [TensorProduct.tmul_add, map_add, map_add, map_add, hs, ht]
  have h : ∀ n (x y : V.carrier), (b ≫ d).series n (x ⊗ₜ[k] y) =
      ∑ p ∈ antidiagonal n, d.series p.1 (b.series p.2 (x ⊗ₜ[k] y)) :=
    fun n x y => series_comp_apply _ _ _ _
  have h' : ∀ n (x y : V.carrier), ((𝟙 (V ⊗ V) - (β_ V V).hom) ≫ V ◁ d ≫
      ((α_ V V V).inv ≫ b ▷ V + swapLeft V V V ≫ V ◁ b)).series n (x ⊗ₜ[k] y) =
      ∑ p ∈ antidiagonal n,
          ((TensorProduct.curry (b.series p.1) x).rTensor V.carrier (d.series p.2 y) +
              (TensorProduct.curry (b.series p.1) x).lTensor V.carrier (d.series p.2 y) -
            ((TensorProduct.curry (b.series p.1) y).rTensor V.carrier (d.series p.2 x) +
              (TensorProduct.curry (b.series p.1) y).lTensor V.carrier (d.series p.2 x))) :=
    fun n x y => by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Preadditive.sub_comp, Category.id_comp, Preadditive.comp_add,
        SeriesModule.series_add, SeriesModule.series_sub, Pi.add_apply, Pi.sub_apply,
        LinearMap.add_apply, LinearMap.sub_apply, series_const_comp_apply (f := (β_ V V).hom) rfl,
        series_const_comp_apply series_swapLeft,
        series_const_comp_apply (f := (α_ V V V).inv) rfl, series_comp_apply, ← hr, ← hl]
      exact sub_add_sub_comm _ _ _ _
  refine ⟨fun e n x y => ?_, fun e => SeriesModule.hom_ext (funext fun n =>
    TensorProduct.ext' fun x y => ?_)⟩
  · rw [← h, ← h', e]
  · exact (h n x y).trans ((e n x y).trans (h' n x y).symm)

end Coefficients

variable {k : Type u} [Field k]

/-- A Lie bialgebra in the category of series, as a Lie bialgebra over `k⟦h⟧`. -/
def formalLieBialg (V : SeriesModule.{u, v} k) [LieBialgObj V] (h2 : (2 : k) ≠ 0) :
    FormalLieBialgCat.{u, max u v} k where
  carrier := V.carrier
  bracket n := TensorProduct.curry ((LieBialgObj.bracket (L := V)).series n)
  cobracket := (LieBialgObj.cobracket (L := V)).series
  bracket_self n x := by
    have h := (bracket_symm_iff _).mp (LieBialgObj.bracket_symm (L := V)) n x x
    rw [eq_neg_iff_add_eq_zero, ← two_smul k] at h
    exact (smul_eq_zero.mp h).resolve_left h2
  jacobi := (leibniz_iff _).mp LieBialgObj.leibniz
  cobracket_mem_span n x := by
    have h : ∀ t : V.carrier ⊗[k] V.carrier, t - TensorProduct.comm k V.carrier V.carrier t ∈
        Submodule.span k {t | ∃ a b : V.carrier, t = a ⊗ₜ b - b ⊗ₜ a} := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => exact Submodule.subset_span ⟨a, b, rfl⟩
      | add s t hs ht =>
        rw [map_add, add_sub_add_comm]
        exact add_mem hs ht
    have h' := Submodule.smul_mem _ (2 : k)⁻¹ (h ((LieBialgObj.cobracket (L := V)).series n x))
    rw [(cobracket_symm_iff _).mp LieBialgObj.cobracket_symm, sub_neg_eq_add, ← two_smul k,
      smul_smul, inv_mul_cancel₀ h2, one_smul] at h'
    exact h'
  coJacobi := (coleibniz_iff _).mp LieBialgObj.coleibniz
  cocycle := (cocycle_iff _ _).mp LieBialgObj.cocycle

/-- A Lie bialgebra over `k⟦h⟧`, as a Lie bialgebra in the category of series. -/
@[instance_reducible]
noncomputable def lieBialgObjOfFormal (X : FormalLieBialgCat.{u, max u v} k) :
    LieBialgObj (⟨X.carrier⟩ : SeriesModule.{u, v} k) where
  bracket := ⟨fun n => TensorProduct.lift (X.bracket n)⟩
  cobracket := ⟨X.cobracket⟩
  bracket_symm := (bracket_symm_iff _).mpr fun n x y => by
    have h := X.bracket_self n (x + y)
    simp only [map_add, LinearMap.add_apply, X.bracket_self, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  cobracket_symm := (cobracket_symm_iff _).mpr fun n x => by
    have h := X.cobracket_mem_span n x
    change TensorProduct.comm k X.carrier X.carrier (X.cobracket n x) = -X.cobracket n x
    generalize X.cobracket n x = t at h
    induction h using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨a, b, rfl⟩ := ht
      simp
    | zero => simp
    | add s t _ _ hs ht => rw [map_add, hs, ht, neg_add]
    | smul c t _ ht => rw [map_smul, ht, smul_neg]
  leibniz := (leibniz_iff _).mpr X.jacobi
  coleibniz := (coleibniz_iff _).mpr X.coJacobi
  cocycle := (cocycle_iff _ _).mpr X.cocycle

section Transport

variable {V : Type w} [AddCommGroup V] [Module k V] {W : Type v} [AddCommGroup W] [Module k W]
  (e : V ≃ₗ[k] W)

/-- Carrying a map to the tensor square along an isomorphism, in the second factor. -/
theorem lTensor_map_equiv (c : V →ₗ[k] V ⊗[k] V) (t : V ⊗[k] V) :
    (TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ c ∘ₗ e.symm.toLinearMap).lTensor W
        (TensorProduct.map e.toLinearMap e.toLinearMap t) =
      TensorProduct.map e.toLinearMap (TensorProduct.map e.toLinearMap e.toLinearMap)
        (c.lTensor V t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add s t hs ht => simp only [map_add, hs, ht]

/-- Carrying a map to the tensor square along an isomorphism, in the first factor. -/
theorem rTensor_map_equiv (c : V →ₗ[k] V ⊗[k] V) (t : V ⊗[k] V) :
    (TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ c ∘ₗ e.symm.toLinearMap).rTensor W
        (TensorProduct.map e.toLinearMap e.toLinearMap t) =
      TensorProduct.map (TensorProduct.map e.toLinearMap e.toLinearMap) e.toLinearMap
        (c.rTensor V t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add s t hs ht => simp only [map_add, hs, ht]

/-- Carrying an endomorphism along an isomorphism, in the second factor. -/
theorem lTensor_equiv (c : V →ₗ[k] V) (t : V ⊗[k] V) :
    (e.toLinearMap ∘ₗ c ∘ₗ e.symm.toLinearMap).lTensor W
        (TensorProduct.map e.toLinearMap e.toLinearMap t) =
      TensorProduct.map e.toLinearMap e.toLinearMap (c.lTensor V t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add s t hs ht => simp only [map_add, hs, ht]

/-- Carrying an endomorphism along an isomorphism, in the first factor. -/
theorem rTensor_equiv (c : V →ₗ[k] V) (t : V ⊗[k] V) :
    (e.toLinearMap ∘ₗ c ∘ₗ e.symm.toLinearMap).rTensor W
        (TensorProduct.map e.toLinearMap e.toLinearMap t) =
      TensorProduct.map e.toLinearMap e.toLinearMap (c.rTensor V t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add s t hs ht => simp only [map_add, hs, ht]

end Transport

/-- A Lie bialgebra over `k⟦h⟧` carried along an isomorphism of the spaces of constant terms. -/
def transport (X : FormalLieBialgCat.{u, w} k) {W : Type v} [AddCommGroup W] [Module k W]
    (e : X.carrier ≃ₗ[k] W) : FormalLieBialgCat.{u, v} k where
  carrier := W
  bracket n := ((X.bracket n).compr₂ e.toLinearMap).compl₁₂ e.symm.toLinearMap e.symm.toLinearMap
  cobracket n :=
    TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ X.cobracket n ∘ₗ e.symm.toLinearMap
  bracket_self n x := by simp [X.bracket_self]
  jacobi n x y z := by
    have h := congrArg e (X.jacobi n (e.symm x) (e.symm y) (e.symm z))
    simp only [map_sum, map_add] at h
    simpa using h
  cobracket_mem_span n x := by
    have h := Submodule.mem_map_of_mem (f := TensorProduct.map e.toLinearMap e.toLinearMap)
      (X.cobracket_mem_span n (e.symm x))
    rw [Submodule.map_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨a, b, rfl⟩, rfl⟩
    exact ⟨e a, e b, by simp⟩
  coJacobi n x := by
    have h1 : ∀ t : (X.carrier ⊗[k] X.carrier) ⊗[k] X.carrier, TensorProduct.map e.toLinearMap
        (TensorProduct.map e.toLinearMap e.toLinearMap)
          (TensorProduct.assoc k X.carrier X.carrier X.carrier t) = TensorProduct.assoc k W W W
        (TensorProduct.map (TensorProduct.map e.toLinearMap e.toLinearMap) e.toLinearMap t) :=
      LinearMap.congr_fun (TensorProduct.map_map_comp_assoc_eq _ _ _)
    have h2 : ∀ t : X.carrier ⊗[k] (X.carrier ⊗[k] X.carrier), TensorProduct.map e.toLinearMap
        (TensorProduct.map e.toLinearMap e.toLinearMap)
          (TensorProduct.leftComm k X.carrier X.carrier X.carrier t) =
        TensorProduct.leftComm k W W W (TensorProduct.map e.toLinearMap
          (TensorProduct.map e.toLinearMap e.toLinearMap) t) :=
      LinearMap.congr_fun (f := TensorProduct.map e.toLinearMap
        (TensorProduct.map e.toLinearMap e.toLinearMap) ∘ₗ
          (TensorProduct.leftComm k X.carrier X.carrier X.carrier).toLinearMap)
        (g := (TensorProduct.leftComm k W W W).toLinearMap ∘ₗ TensorProduct.map e.toLinearMap
          (TensorProduct.map e.toLinearMap e.toLinearMap))
        (TensorProduct.ext_threefold' fun _ _ _ => rfl)
    have h := congrArg (TensorProduct.map e.toLinearMap
      (TensorProduct.map e.toLinearMap e.toLinearMap)) (X.coJacobi n (e.symm x))
    simp only [map_sum, map_add, h1, h2, ← lTensor_map_equiv, ← rTensor_map_equiv] at h
    exact h
  cocycle n x y := by
    have h := congrArg (TensorProduct.map e.toLinearMap e.toLinearMap)
      (X.cocycle n (e.symm x) (e.symm y))
    simp only [map_sum, map_add, map_sub, ← lTensor_equiv, ← rTensor_equiv] at h
    refine Eq.trans ?_ h
    simp

/-- The laws of a morphism between Lie bialgebras in the category of series are those of a morphism
of Lie bialgebras over `k⟦h⟧`. -/
theorem isHom_formalLieBialg_iff {V W : SeriesModule.{u, v} k} [LieBialgObj V] [LieBialgObj W]
    (h2 : (2 : k) ≠ 0) (f : V ⟶ W) :
    (formalLieBialg V h2).IsHom (formalLieBialg W h2) f.series ↔
      LieBialgObj.bracket ≫ f = (f ⊗ₘ f) ≫ LieBialgObj.bracket ∧
        LieBialgObj.cobracket ≫ (f ⊗ₘ f) = f ≫ LieBialgObj.cobracket := by
  have h : ∀ (U : SeriesModule.{u, v} k) [LieBialgObj U],
      (fun n => TensorProduct.lift ((formalLieBialg U h2).bracket n)) =
        (LieBialgObj.bracket (L := U)).series := fun U _ => funext fun n =>
    TensorProduct.ext' fun _ _ => rfl
  have h1 : LieBialgObj.bracket ≫ f = (f ⊗ₘ f) ≫ LieBialgObj.bracket ↔
      seriesComp f.series (LieBialgObj.bracket (L := V)).series =
        seriesComp (LieBialgObj.bracket (L := W)).series (seriesTensor f.series f.series) := by
    rw [← SeriesModule.series_tensorHom]
    exact ⟨congrArg SeriesModule.Hom.series, fun H => SeriesModule.hom_ext H⟩
  have h2 : LieBialgObj.cobracket ≫ (f ⊗ₘ f) = f ≫ LieBialgObj.cobracket ↔
      seriesComp (seriesTensor f.series f.series) (LieBialgObj.cobracket (L := V)).series =
        seriesComp (LieBialgObj.cobracket (L := W)).series f.series := by
    rw [← SeriesModule.series_tensorHom]
    exact ⟨congrArg SeriesModule.Hom.series, fun H => SeriesModule.hom_ext H⟩
  rw [h1, h2, ← h V, ← h W]
  rfl

section Conj

variable {V W X : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] {V' W' X' : Type*} [AddCommGroup V'] [Module k V']
  [AddCommGroup W'] [Module k W'] [AddCommGroup X'] [Module k X']

/-- A series of linear maps carried along isomorphisms of its source and target. -/
def conj (e : V ≃ₗ[k] V') (e' : W ≃ₗ[k] W') (f : ℕ → V →ₗ[k] W) : ℕ → V' →ₗ[k] W' :=
  fun n => e'.toLinearMap ∘ₗ f n ∘ₗ e.symm.toLinearMap

/-- Carrying series along isomorphisms is injective. -/
theorem conj_injective (e : V ≃ₗ[k] V') (e' : W ≃ₗ[k] W') :
    Function.Injective (conj (k := k) e e') := fun f g h =>
  funext fun n => LinearMap.ext fun x => by
    simpa [conj] using LinearMap.congr_fun (congrFun h n) (e x)

/-- Carrying series along isomorphisms is surjective. -/
theorem conj_conj_symm (e : V ≃ₗ[k] V') (e' : W ≃ₗ[k] W') (f : ℕ → V' →ₗ[k] W') :
    conj e e' (conj e.symm e'.symm f) = f :=
  funext fun n => LinearMap.ext fun x => by simp [conj]

/-- The identity carried along an isomorphism. -/
theorem conj_seriesConst_id (e : V ≃ₗ[k] V') :
    conj e e (seriesConst LinearMap.id) = seriesConst LinearMap.id := by
  funext n
  rcases n with _ | n <;> ext x <;> simp [conj, seriesConst]

/-- Carrying series along isomorphisms is compatible with composition. -/
theorem conj_seriesComp (e : V ≃ₗ[k] V') (e' : W ≃ₗ[k] W') (e'' : X ≃ₗ[k] X')
    (g : ℕ → W →ₗ[k] X) (f : ℕ → V →ₗ[k] W) :
    conj e e'' (seriesComp g f) = seriesComp (conj e' e'' g) (conj e e' f) := by
  funext n
  ext x
  simp [conj, seriesComp]

/-- Carrying series along isomorphisms is compatible with tensor products. -/
theorem conj_seriesTensor (e : V ≃ₗ[k] V') (e' : W ≃ₗ[k] W') (f : ℕ → V →ₗ[k] W) :
    conj (TensorProduct.congr e e) (TensorProduct.congr e' e') (seriesTensor f f) =
      seriesTensor (conj e e' f) (conj e e' f) := by
  funext n
  ext x y
  simp [conj, seriesTensor]

end Conj

/-- The morphisms of Lie bialgebras over `k⟦h⟧` carried along isomorphisms of the spaces of constant
terms. -/
theorem isHom_transport_iff {X Y : FormalLieBialgCat.{u, w} k} {V W : Type v} [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] (e : X.carrier ≃ₗ[k] V) (e' : Y.carrier ≃ₗ[k] W)
    (f : ℕ → X.carrier →ₗ[k] Y.carrier) :
    (transport X e).IsHom (transport Y e') (conj e e' f) ↔ X.IsHom Y f := by
  have h1 : ∀ (Z : FormalLieBialgCat.{u, w} k) {U : Type v} [AddCommGroup U] [Module k U]
      (a : Z.carrier ≃ₗ[k] U), (fun n => TensorProduct.lift ((transport Z a).bracket n)) =
        conj (TensorProduct.congr a a) a fun n => TensorProduct.lift (Z.bracket n) :=
    fun Z _ _ _ a => funext fun n => TensorProduct.ext' fun x y => rfl
  refine and_congr ?_ ?_
  · rw [h1, h1, ← (conj_injective (TensorProduct.congr e e) e').eq_iff,
      conj_seriesComp (e' := e), conj_seriesComp (e' := TensorProduct.congr e' e'),
      conj_seriesTensor]
    rfl
  · rw [← (conj_injective e (TensorProduct.congr e' e')).eq_iff,
      conj_seriesComp (e' := TensorProduct.congr e e), conj_seriesComp (e' := e'),
      conj_seriesTensor]
    rfl

end FurtherTheorems.EtingofKazhdan
