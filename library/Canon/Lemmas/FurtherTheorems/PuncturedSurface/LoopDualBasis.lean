/-
The entries of one loop are a projective module over the entries on transparent objects.
-/
import Canon.Lemmas.FurtherTheory.CharacterVariety.LoopSubalgebra
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.NaturalCover

/-!
# A dual basis of the entries of one loop

Let `X` be the matrices of a loop `a i` or `b i` in the moduli algebra at a root of unity.  By the
natural cover of the objects by transparent ones times a fixed object `P`, every entry of the loop
is a sum of entries on transparent objects times finitely many entries on `P`, with coefficients
that are linear in the entry and compatible with products with entries on transparent objects.

* `FurtherTheorems.PuncturedSurface.exists_loop_dualBasis`: the dual basis.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ModuliGenerators (positiveLoops)
open ShortProofs.CharacterVariety.Vacuum (loopEntries entrySpan_le_loopEntries)

noncomputable section

namespace FurtherTheorems.PuncturedSurface

section Compress

variable {k : Type*} [CommRing k] {V V' W W' : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup V'] [Module k V'] [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']
  {B : Type*} [Ring B] [Algebra k B]

/-- The matrix `c X s`. -/
def compress (s : V →ₗ[k] V') (c : V' →ₗ[k] V) :
    Module.End k V' ⊗[k] B →ₗ[k] Module.End k V ⊗[k] B :=
  (LinearMap.compRight k c (M := V) ∘ₗ LinearMap.lcomp k V' s).rTensor B

/-- The coefficients of a compressed matrix. -/
theorem coef_compress (s : V →ₗ[k] V') (c : V' →ₗ[k] V) (X : Module.End k V' ⊗[k] B) (v : V)
    (φ : Module.Dual k V) : coef (compress s c X) v φ = coef X (s v) (φ ∘ₗ c) := by
  induction X using TensorProduct.induction_on with
  | zero => simp [coef]
  | tmul e b => simp [compress, entriesOf_tmul]
  | add s t hs ht => simp only [coef, map_add, LinearMap.add_apply] at *; rw [hs, ht]

/-- Compressions by natural maps of intertwined matrices are intertwined. -/
theorem endIntertwines_compress {F : V →ₗ[k] W} {F' : V' →ₗ[k] W'} {s : V →ₗ[k] V'}
    {c : V' →ₗ[k] V} {s' : W →ₗ[k] W'} {c' : W' →ₗ[k] W} (hs : s' ∘ₗ F = F' ∘ₗ s)
    (hc : c' ∘ₗ F' = F ∘ₗ c) {X : Module.End k V' ⊗[k] B} {Y : Module.End k W' ⊗[k] B}
    (h : EndIntertwines F' X Y) : EndIntertwines F (compress s c X) (compress s' c' Y) := by
  have h1 : ∀ X : Module.End k V' ⊗[k] B, afterMap B F (compress s c X) =
      (LinearMap.compRight k c' (M := V) ∘ₗ LinearMap.lcomp k W' s).rTensor B
        (afterMap B F' X) := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul e b =>
      have e1 : F ∘ₗ c ∘ₗ e ∘ₗ s = c' ∘ₗ (F' ∘ₗ e) ∘ₗ s :=
        LinearMap.ext fun v => (LinearMap.congr_fun hc (e (s v))).symm
      exact congrArg (· ⊗ₜ[k] b) e1
    | add s t hs ht => simp only [map_add, hs, ht]
  have h2 : ∀ Y : Module.End k W' ⊗[k] B, beforeMap B F (compress s' c' Y) =
      (LinearMap.compRight k c' (M := V) ∘ₗ LinearMap.lcomp k W' s).rTensor B
        (beforeMap B F' Y) := fun Y => by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul e b =>
      have e1 : (c' ∘ₗ e ∘ₗ s') ∘ₗ F = c' ∘ₗ (e ∘ₗ F') ∘ₗ s :=
        LinearMap.ext fun v => congrArg (fun x => c' (e x)) (LinearMap.congr_fun hs v)
      exact congrArg (· ⊗ₜ[k] b) e1
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [EndIntertwines, h1, h2, h]

/-- A coefficient of a product of matrices on the two factors of a tensor product. -/
theorem coef_factors_eq_sum {κ : Type*} [Fintype κ] (m : Module.Basis κ k W)
    (X : Module.End k V ⊗[k] B) (Y : Module.End k W ⊗[k] B) (v : V) (w : W)
    (ψ : Module.Dual k (V ⊗[k] W)) :
    coef (leftFactor W X * rightFactor V Y) (v ⊗ₜ[k] w) ψ =
      ∑ j, coef X v (ψ ∘ₗ (TensorProduct.mk k V W).flip (m j)) * coef Y w (m.coord j) := by
  have e : ψ = ∑ j, TensorProduct.dualDistrib k V W
      ((ψ ∘ₗ (TensorProduct.mk k V W).flip (m j)) ⊗ₜ[k] m.coord j) :=
    TensorProduct.ext' fun v w => by
      conv_lhs => rw [← m.sum_repr w, TensorProduct.tmul_sum, map_sum]
      rw [LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]
  conv_lhs => rw [e]
  simp only [← coef_leftFactor_mul_rightFactor]
  exact map_sum (coefLin (leftFactor W X * rightFactor V Y) (v ⊗ₜ[k] w)) _ _

end Compress

/-- The contraction of `V ⊗ P*` with a vector, as the composite of the evaluation. -/
theorem contract_eq {V P : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
    (s : V ⊗[ℂ] Module.Dual ℂ P) (p : P) :
    TensorProduct.rid ℂ V (TensorProduct.map LinearMap.id (contractLeft ℂ P)
      (TensorProduct.assoc ℂ V (Module.Dual ℂ P) P (s ⊗ₜ[ℂ] p))) = contract V p s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul v φ => simp
  | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]

/-- The contraction of a product of two spaces and `P*` is that of the second one and `P*`. -/
theorem dualDistrib_comp_contract {T V P : Type*} [AddCommGroup T] [Module ℂ T] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup P] [Module ℂ P] (χ : Module.Dual ℂ T) (φ : Module.Dual ℂ V) (x : P) :
    (TensorProduct.dualDistrib ℂ T V (χ ⊗ₜ[ℂ] φ) ∘ₗ contract (T ⊗[ℂ] V) x) ∘ₗ
        (TensorProduct.assoc ℂ T V (Module.Dual ℂ P)).symm.toLinearMap =
      TensorProduct.dualDistrib ℂ T (V ⊗[ℂ] Module.Dual ℂ P) (χ ⊗ₜ[ℂ] (φ ∘ₗ contract V x)) :=
  TensorProduct.ext (LinearMap.ext fun t => TensorProduct.ext' fun v θ => by
    simp [mul_comm (θ x), mul_assoc])

section Invariants

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

/-- The invariants of the small quantum group in an object are a transparent object. -/
theorem exists_invariants_object (hq : G.IsFrobeniusOrder q) (U : FreeLusztigRep G ℂ q) :
    ∃ (W : FreeLusztigRep G ℂ q) (ι : W ⟶ U), W.obj.smallInvariants = ⊤ ∧
      ∀ u ∈ U.obj.smallInvariants, ∃ w, ι.hom.1 w = u := by
  let U' : LocallyFiniteLusztigRep G ℂ q := ⟨U.obj, SmallImage.isLocallyFiniteDim_free U⟩
  let F : ClassicalRep G ℂ := ReductiveDatum.frobeniusPushforwardRep hq U'
  have : Module.Finite ℂ U.obj.V := U.property.1
  let W : FreeLusztigRep G ℂ q :=
    ⟨ReductiveDatum.frobeniusPullbackRep hq F,
      (Module.Finite.of_injective U.obj.smallInvariants.subtype Subtype.val_injective),
      inferInstanceAs (Module.Free ℂ U.obj.smallInvariants)⟩
  exact ⟨W, ObjectProperty.homMk ⟨_, ReductiveDatum.subtype_mem_hom hq U'⟩,
    eq_top_iff.2 fun v _ => ReductiveDatum.mem_smallInvariants_pullback hq F v,
    fun u hu => ⟨⟨u, hu⟩, rfl⟩⟩

/-- The coefficients of the loops at invariants of the small quantum group are transparent. -/
theorem coef_mem_transparentSubalgebra (hq : G.IsFrobeniusOrder q) (l : SurfaceLoop g)
    (U : FreeLusztigRep G ℂ q) {u : U.obj.V} (hu : u ∈ U.obj.smallInvariants)
    (θ : Module.Dual ℂ U.obj.V) :
    coef (loopMatrix D g l U) u θ ∈ transparentSubalgebra D g := by
  obtain ⟨W, ι, hW, h⟩ := exists_invariants_object hq U
  obtain ⟨w, rfl⟩ := h u hu
  rw [(intertwines_loopMatrix (D := D) l ι).coef_eq]
  exact entrySpan_le_transparentSubalgebra l W hW ⟨_, rfl⟩

/-- **The coefficients at a contraction** of an invariant of `V ⊗ P*` with a vector of `P`. -/
theorem coef_contract (hq : G.IsFrobeniusOrder q) (hD : D.qRoot ^ orderOf q = 1)
    (l : SurfaceLoop g) (V P : FreeLusztigRep G ℂ q) {u : V.obj.V ⊗[ℂ] Module.Dual ℂ P.obj.V}
    (hu : u ∈ (LusztigRep.tensorObj V.obj P.obj.dual).smallInvariants) (p : P.obj.V)
    (φ : Module.Dual ℂ V.obj.V) {κ : Type*} [Fintype κ] (m : Module.Basis κ ℂ P.obj.V) :
    coef (loopMatrix D g l V) (contract V.obj.V p u) φ =
      ∑ j, coef (loopMatrix D g l (ModuliGenerators.tensorObj V (dualFree P))) u
        (φ ∘ₗ contract V.obj.V (m j)) * coef (loopMatrix D g l P) p (m.coord j) := by
  obtain ⟨W, ι, hW, h⟩ := exists_invariants_object hq (ModuliGenerators.tensorObj V (dualFree P))
  obtain ⟨w, rfl⟩ := h u hu
  let m₀ : ModuliGenerators.tensorObj W P ⟶ V := ObjectProperty.homMk
    ((ι.hom ▷ P.obj) ≫ (α_ V.obj P.obj.dual P.obj).hom ≫ (V.obj ◁ LusztigRep.evaluation P.obj) ≫
      (ρ_ V.obj).hom)
  have hm : ∀ w p, m₀.hom.1 (w ⊗ₜ[ℂ] p) = contract V.obj.V p (ι.hom.1 w) := fun w p =>
    contract_eq (ι.hom.1 w) p
  refine (congrArg (fun x => coef (loopMatrix D g l V) x φ) (hm w p).symm).trans
    (((intertwines_loopMatrix (D := D) l m₀).coef_eq (w ⊗ₜ[ℂ] p) φ).trans ?_)
  refine (congrArg (fun X => coef X _ _) (loopMatrix_tensor hq
    (RibbonDatum.bicharacter_nsmul_left hD) l W P hW)).trans
      ((coef_factors_eq_sum m _ _ _ _ _).trans ?_)
  refine Finset.sum_congr rfl fun j _ => congrArg (· * _) ?_
  rw [(intertwines_loopMatrix (D := D) l ι).coef_eq]
  exact congrArg (coef _ _) (LinearMap.ext fun w => congrArg φ (hm w (m j)))

/-- The coefficients of the matrices of a loop span its entries. -/
theorem loopEntries_le_of_coef {l : SurfaceLoop g} {S : Submodule ℂ (moduliAlgebra D g)}
    (h : ∀ (V : FreeLusztigRep G ℂ q) (v : V.obj.V) (φ : Module.Dual ℂ V.obj.V),
      coef (loopMatrix D g l V) v φ ∈ S) : loopEntries D g l ≤ S :=
  iSup_le fun V => by
    have : Module.Finite ℂ V.obj.V := V.property.1
    exact entrySpan_le_of_coef (h V)

end Invariants

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

/-- **A dual basis of the entries of a loop** over the entries on transparent objects. -/
theorem exists_loop_dualBasis (hq : G.IsFrobeniusOrder q) (hD : D.qRoot ^ orderOf q = 1)
    {l : SurfaceLoop g} (hl : l ∈ positiveLoops g) :
    ∃ (κ : Type) (_ : Fintype κ) (ψ : κ → moduliAlgebra D g →ₗ[ℂ] moduliAlgebra D g)
      (c : κ → moduliAlgebra D g),
      (∀ i, ∀ x ∈ loopEntries D g l, ψ i x ∈ transparentSubalgebra D g) ∧
      (∀ x ∈ loopEntries D g l, ∑ i, ψ i x * c i = x) ∧
      ∀ i (T : FreeLusztigRep G ℂ q), T.obj.smallInvariants = ⊤ →
        ∀ b ∈ entrySpan (loopMatrix D g l T), ∀ x ∈ loopEntries D g l,
          b * x ∈ loopEntries D g l ∧ ψ i (b * x) = b * ψ i x := by
  obtain ⟨P, n, p, t, hnat, hinv, hsum, htensor⟩ := exists_natural_cover hq
  have : Module.Finite ℂ P.obj.V := P.property.1
  let m := Module.finBasis ℂ P.obj.V
  have key : ∀ (i : Fin n) (j : Fin (Module.finrank ℂ P.obj.V)),
      ∃ ψ : moduliAlgebra D g →ₗ[ℂ] moduliAlgebra D g, ∀ (V : FreeLusztigRep G ℂ q) (v : V.obj.V)
        (φ : Module.Dual ℂ V.obj.V), ψ (coef (loopMatrix D g l V) v φ) =
          coef (loopMatrix D g l (ModuliGenerators.tensorObj V (dualFree P))) (t V i v)
            (φ ∘ₗ contract V.obj.V (m j)) := fun i j => by
    obtain ⟨ψ, hψ⟩ := FurtherTheory.CharacterVariety.exists_linearMap_of_natural (D := D) hl
      (X := fun V => compress (t V i) (contract V.obj.V (m j))
        (loopMatrix D g l (ModuliGenerators.tensorObj V (dualFree P)))) fun {V W} f =>
      endIntertwines_compress (F' := (f.hom ▷ P.obj.dual).1)
        (LinearMap.ext fun v => hnat V W f i v)
        (TensorProduct.ext' fun v φ => (contract_tmul _ _ _).trans
          ((map_smul f.hom.1 _ v).symm.trans (congrArg f.hom.1 (contract_tmul _ _ _).symm)))
        (intertwines_loopMatrix (D := D) l (V := ModuliGenerators.tensorObj V (dualFree P))
          (W := ModuliGenerators.tensorObj W (dualFree P))
          (ObjectProperty.homMk (f.hom ▷ P.obj.dual)))
    exact ⟨ψ, fun V v φ => (hψ V _).trans (coef_compress _ _ _ _ _)⟩
  choose ψ hψ using key
  refine ⟨Fin n × Fin (Module.finrank ℂ P.obj.V), inferInstance, fun i => ψ i.1 i.2,
    fun i => coef (loopMatrix D g l P) (p i.1) (m.coord i.2), fun i => ?_, ?_, fun i T hT => ?_⟩
  · refine loopEntries_le_of_coef (S := (Subalgebra.toSubmodule
      (transparentSubalgebra D g)).comap (ψ i.1 i.2)) fun V v φ => ?_
    rw [Submodule.mem_comap, hψ]
    exact coef_mem_transparentSubalgebra hq l _ (hinv V i.1 v) _
  · suffices h : loopEntries D g l ≤ LinearMap.eqLocus (∑ i : Fin n × Fin _,
        LinearMap.mulRight ℂ (coef (loopMatrix D g l P) (p i.1) (m.coord i.2)) ∘ₗ ψ i.1 i.2)
          LinearMap.id from fun x hx => by simpa [LinearMap.sum_apply] using h hx
    refine loopEntries_le_of_coef fun V v φ => ?_
    rw [LinearMap.mem_eqLocus, LinearMap.sum_apply, Fintype.sum_prod_type]
    conv_rhs => rw [← hsum V v]
    refine Eq.trans ?_ (LinearMap.congr_fun
      (map_sum (coefLin (loopMatrix D g l V)) _ _) φ).symm
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Eq.trans ?_ (coef_contract hq hD l V P (hinv V i v) (p i) φ m).symm
    exact Finset.sum_congr rfl fun j _ => congrArg (· * _) (hψ i j V v φ)
  · have : Module.Finite ℂ T.obj.V := T.property.1
    have key : ∀ (x₀ : T.obj.V) (χ : Module.Dual ℂ T.obj.V) (V : FreeLusztigRep G ℂ q) (v : V.obj.V)
        (φ : Module.Dual ℂ V.obj.V),
        coef (loopMatrix D g l T) x₀ χ * coef (loopMatrix D g l V) v φ ∈ loopEntries D g l ∧
          ψ i.1 i.2 (coef (loopMatrix D g l T) x₀ χ * coef (loopMatrix D g l V) v φ) =
            coef (loopMatrix D g l T) x₀ χ * ψ i.1 i.2 (coef (loopMatrix D g l V) v φ) := by
      intro x₀ χ V v φ
      have e : coef (loopMatrix D g l T) x₀ χ * coef (loopMatrix D g l V) v φ =
          coef (loopMatrix D g l (ModuliGenerators.tensorObj T V)) (x₀ ⊗ₜ[ℂ] v)
            (TensorProduct.dualDistrib ℂ T.obj.V V.obj.V (χ ⊗ₜ[ℂ] φ)) :=
        (coef_leftFactor_mul_rightFactor _ _ _ _ _ _).symm.trans
          (congrArg (fun X => coef X _ _) (loopMatrix_tensor hq
            (RibbonDatum.bicharacter_nsmul_left hD) l T V hT).symm)
      refine ⟨e ▸ entrySpan_le_loopEntries l _ ⟨_, rfl⟩, ?_⟩
      let Vd := ModuliGenerators.tensorObj V (dualFree P)
      let a : ModuliGenerators.tensorObj T Vd ⟶
          ModuliGenerators.tensorObj (ModuliGenerators.tensorObj T V) (dualFree P) :=
        ObjectProperty.homMk (α_ T.obj V.obj P.obj.dual).inv
      have h1 := (congrArg (ψ i.1 i.2) e).trans
        (hψ i.1 i.2 (ModuliGenerators.tensorObj T V) (x₀ ⊗ₜ[ℂ] v) _)
      have h2 := congrArg (fun u => coef (loopMatrix D g l (ModuliGenerators.tensorObj
          (ModuliGenerators.tensorObj T V) (dualFree P))) u
        (TensorProduct.dualDistrib ℂ T.obj.V V.obj.V (χ ⊗ₜ[ℂ] φ) ∘ₗ
          contract (T.obj.V ⊗[ℂ] V.obj.V) (m i.2))) (htensor T V hT i.1 x₀ v)
      have h3 := (intertwines_loopMatrix (D := D) l a).coef_eq (x₀ ⊗ₜ[ℂ] t V i.1 v)
        (TensorProduct.dualDistrib ℂ T.obj.V V.obj.V (χ ⊗ₜ[ℂ] φ) ∘ₗ
          contract (T.obj.V ⊗[ℂ] V.obj.V) (m i.2))
      refine h1.trans (h2.trans (h3.trans ?_))
      rw [hψ]
      exact (congrArg₂ (fun X θ => coef X (x₀ ⊗ₜ[ℂ] t V i.1 v) θ)
        (loopMatrix_tensor hq (RibbonDatum.bicharacter_nsmul_left hD) l T Vd hT)
        (dualDistrib_comp_contract χ φ (m i.2))).trans
          (coef_leftFactor_mul_rightFactor _ _ _ _ _ _)
    intro b hb x hx
    have h1 : ∀ x₀ χ, loopEntries D g l ≤
        (loopEntries D g l).comap (LinearMap.mulLeft ℂ (coef (loopMatrix D g l T) x₀ χ)) ⊓
          LinearMap.eqLocus (ψ i.1 i.2 ∘ₗ LinearMap.mulLeft ℂ (coef (loopMatrix D g l T) x₀ χ))
            (LinearMap.mulLeft ℂ (coef (loopMatrix D g l T) x₀ χ) ∘ₗ ψ i.1 i.2) := fun x₀ χ =>
      loopEntries_le_of_coef fun V v φ => key x₀ χ V v φ
    exact entrySpan_le_of_coef (S := (loopEntries D g l).comap (LinearMap.mulRight ℂ x) ⊓
      LinearMap.eqLocus (ψ i.1 i.2 ∘ₗ LinearMap.mulRight ℂ x)
        (LinearMap.mulRight ℂ (ψ i.1 i.2 x))) (fun x₀ χ => h1 x₀ χ hx) hb

end FurtherTheorems.PuncturedSurface

end
