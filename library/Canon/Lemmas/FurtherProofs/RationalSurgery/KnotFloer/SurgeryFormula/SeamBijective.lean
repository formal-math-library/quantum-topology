/-
One step of the seam: bijectivity onto the hook passes along a move of the middle family.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.LevelBridge
import Canon.Lemmas.KnotFloer.SurgeryFormula.LevelTriangles
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.ClassModel
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.HookCoefficients
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.TwistedEntries
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.WeightedNaturalityMiddle

/-!
# One step of the seam

When the middle family `δ` of a triple read at `w` and `z` moves to `δ'`, associativity with
integral labels, read on the hook of `s`, says that the map of a class of `(α, δ')` onto the hook
after the map of the move is the map of the class of `(α, δ)` up to a homotopy.  So if the latter
is bijective on the homology of the hook and the new class has no more homology, the former is
bijective too.  By induction over the moves this reaches the seam from a profile whose hook is
triangular.

## Main results

* `KnotFloer.SurgeryFormula.hookCoeff_triangleSum`: the counts of a level on the hook.
* `KnotFloer.SurgeryFormula.MiddleMoveInputs.hook_assoc`: associativity on the hook.
* `KnotFloer.SurgeryFormula.MiddleMoveInputs.bijective_homologyMap_hookPart`: the step.
-/

noncomputable section

open scoped Manifold ContDiff
open Function Set HeegaardFloer HeegaardFloer.CurveFamily KnotFloer FloerAnalysis
  FloerAnalysis.Weighted FurtherProofs.RationalSurgery.FloerAnalysis.Weighted
  FloerAnalysis.Surgery
open Finsupp hiding weight
open FloerAnalysis.Degeneration (Gen Disc exponent exponentOf existsUnique_mult)

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

variable {N : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {d : ℕ} {α δ δ' β : Fin d → Circle → S} {w z : S}
  {Jαδ Jδδ' Jδ'β Jαδ' Jδβ Jαβ : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K₁ K₂ K₃ K₄ : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

section Triple

variable {a b c : Fin d → Circle → S} {K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {x : Gen a b} {y : Gen b c} {v : Gen a c}
  (hoff : ∀ i k, ![w, w, z] i ∉ range (a k) ∧ ![w, w, z] i ∉ range (b k) ∧
    ![w, w, z] i ∉ range (c k))
  (hnn : ∀ (t : Triangle a b c K x y v) i k,
    IsTriangleMultiplicity (![w, w, z] i) t.1.1 k → 0 ≤ k)
  (hfin : (support (triangleWeight (twistedValue N 0) a b c ![w, w, z] K
    (x := x) (y := y) (v := v))).Finite)

include hfin

/-- The triangles read at `(w, w, z)` are effective. -/
theorem isEffective_triangleSum :
    IsEffective (triangleSum (twistedValue N 0) a b c ![w, w, z] K x y v) :=
  isEffective_finsum (P := fun t : Triangle a b c K x y v =>
    fun i => IsTriangleMultiplicity (![w, w, z] i) t.1.1) (fun _ => rfl) hfin

include hoff hnn in
/-- **On the hook a triangle sum is the count of the triangles of the level.** -/
theorem hookCoeff_triangleSum (A : SymmetricProductSpace S d → ℤ) (s : ℤ)
    (hA : ((A v.1 - s).toNat : ℤ) < N) :
    hookCoeff s (A v.1) (triangleSum (twistedValue N 0) a b c ![w, w, z] K x y v) =
      (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ a) (range ∘ b) (range ∘ c) K
          (LevelTriangles.selection (range ∘ a) (range ∘ b) (range ∘ c) w z A s) x.1 y.1 v.1 //
        IsTriangleMultiplicity w u.1.1.1 ((A v.1 - s).toNat : ℤ)} : ZMod 2) := by
  refine (twistedCoeff_finsum_exponentOf (T := Triangle a b c K x y v)
    (P := fun t i => IsTriangleMultiplicity (![w, w, z] i) t.1.1)
    (fun t i => existsUnique_isTriangleMultiplicity (fun k => (hoff i k).1)
      (fun k => (hoff i k).2.1) (fun k => (hoff i k).2.2) t.1.1) hnn hfin hA _).trans
    (congrArg Nat.cast (Nat.card_congr ?_))
  have hsel : ∀ t : Triangle a b c K x y v,
      (∃ r u : ℤ, IsTriangleMultiplicity w t.1.1 r ∧ IsTriangleMultiplicity z t.1.1 u ∧
        (Int.cast u : ZMod 0) - Int.cast r = Int.cast (s - A v.1)) ↔
      LevelTriangles.selection (range ∘ a) (range ∘ b) (range ∘ c) w z A s x.1 y.1 v.1 t.1.1 :=
    fun t => exists₂_congr fun r u => and_congr_right fun _ => and_congr_right fun _ => by
      rw [← Int.cast_sub]
      exact Int.cast_inj
  exact
    { toFun := fun t => ⟨⟨t.1, (hsel t.1).1 t.2.2⟩, t.2.1⟩
      invFun := fun u => ⟨u.1.1, u.2, (hsel u.1.1).2 u.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end Triple

/-- A nonzero constant entry of the map of a move comes from a triangle avoiding `w`. -/
theorem exists_of_middleMoveMap {κ : Type*} [Fintype κ]
    {a b : Fin d → Circle → S} {Jαa Jab Jαb : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {K : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (ht : TriangleEnds (baseValue N) α a b ![w, w, z] Jαa Jab Jαb K) (hN0 : 0 < N)
    {θ : κ → Gen a b} {x : Gen α a} {p : Gen α b}
    (hne : twistedCoeff N 0 0 (middleMoveMap N 0 α a b ![w, w, z] K θ x p) ≠ 0) :
    ∃ i, ∃ t : Triangle α a b K x (θ i) p, IsTriangleMultiplicity w t.1.1 0 := by
  rw [middleMoveMap, Matrix.of_apply, map_sum] at hne
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨i, ?_⟩
  have he := twistedCoeff_finsum_exponentOf (N := N) (m := 0) (T := Triangle α a b K x (θ i) p)
    (P := fun t j => IsTriangleMultiplicity (![w, w, z] j) t.1.1)
    (fun t j => existsUnique_isTriangleMultiplicity (fun k => (ht.off j k).1)
      (fun k => (ht.off j k).2.1) (fun k => (ht.off j k).2.2) t.1.1)
    (fun t j k => ht.nonneg x (θ i) p t j k)
    (finite_support_of_values (fun _ => weight_labelledValue_eq_zero _ _)
      (ht.finite x (θ i) p)) (n := 0) (by omega) 0
  obtain ⟨t, ht', -⟩ := exists_of_natCard_ne_zero fun e0 => hi (he.trans e0)
  exact ⟨t, ht'⟩

variable {κ ι : Type*} [Fintype κ] [DecidableEq ι] [Fintype ι]
  [Fintype (Gen α δ)] [Fintype (Gen δ δ')] [Fintype (Gen δ' β)] [Fintype (Gen α δ')]
  [Fintype (Gen δ β)] [Fintype (Gen α β)] [DecidableEq (Gen δ β)] [DecidableEq (Gen α β)]
  {θ : κ → Gen δ δ'} {θ' : ι → Gen δ β} {θ'' : ι → Gen δ' β} {ℓ : ι → ZMod 0}
  {e : ι → Gen δ β → TwistedRing N 0}

namespace MiddleMoveInputs

variable (h : MiddleMoveInputs N 0 α δ δ' β ![w, w, z] Jαδ Jδδ' Jδ'β Jαδ' Jδβ Jαβ K₁ K₂ K₃ K₄ Jr
    θ θ' θ'' ℓ e)
  {k : ι} (hℓ : ℓ k = 0) (he : ∀ y, IsEffective (e k y))
  {A : SymmetricProductSpace S d → ℤ} {s : ℤ} (hN : ∀ v : Gen α β, ((A v.1 - s).toNat : ℤ) < N)
  (hlevel : ∀ (v' v : Gen α β) (t : Disc α β Jαβ v' v) (r u : ℤ),
    IsClassMultiplicity (range ∘ α) (range ∘ β) w t.1.1 r →
      IsClassMultiplicity (range ∘ α) (range ∘ β) z t.1.1 u → u - r = A v'.1 - A v.1)

include h

omit [DecidableEq ι] [Fintype ι] [Fintype (Gen α δ)] [Fintype (Gen δ' β)] [Fintype (Gen α δ')]
  [Fintype (Gen α β)] [DecidableEq (Gen α β)] in
include he in
/-- The homotopy is effective. -/
theorem isEffective_homotopy (x : Gen α δ) (v : Gen α β) :
    IsEffective (middleHomotopy N 0 α δ δ' β ![w, w, z] K₄ Jr θ θ'' e x (v, k)) := by
  have hu : ∀ i, weight (baseValue N) i = 0 → weight (twistedValue N 0) i = 0 := fun _ =>
    weight_labelledValue_eq_zero _ _
  exact (isEffective_sum fun i _ => isEffective_finsum
    (P := fun t : Weighted.Rectangle α δ δ' β Jr x (θ i) (θ'' k) v =>
      fun j => HasRectangleWinding (![w, w, z] j) t.1.1) (fun _ => rfl)
    (finite_support_of_values hu (h.rectangles.rectangles x (θ i) (θ'' k) v).1)).add
    (isEffective_sum fun y _ => (he y).mul (isEffective_triangleSum
      (finite_support_of_values hu (h.triangles₄.finite x y v))))

omit [DecidableEq ι] [Fintype ι] [Fintype (Gen α δ)] [Fintype (Gen δ' β)] [Fintype (Gen α δ')]
  [Fintype (Gen α β)] [DecidableEq (Gen α β)] in
include hlevel in
/-- The label of a disc of the knot's pair. -/
theorem label_disc {v' v : Gen α β} (t : Disc α β Jαβ v' v) :
    (exponent α β ![w, w, z] t.1.1 2 : ZMod 0) - (exponent α β ![w, w, z] t.1.1 1 : ZMod 0) =
      Int.cast (A v'.1 - A v.1) := by
  have hoff : ∀ i, ![w, w, z] i ∈ offCurves (range ∘ α) (range ∘ β) := fun i =>
    mem_offCurves_of_notMem (fun j => (h.rectangles.off i j).1)
      fun j => (h.rectangles.off i j).2.2.2
  obtain ⟨r, hr, -⟩ := existsUnique_mult t.1.1 (hoff 1)
  obtain ⟨u, hu, -⟩ := existsUnique_mult t.1.1 (hoff 2)
  have hr0 := (h.rectangles.discs_ad v' v).2 t 1 r hr
  have hu0 := (h.rectangles.discs_ad v' v).2 t 2 u hu
  rw [Degeneration.exponent_apply hoff hr, Degeneration.exponent_apply hoff hu,
    ← hlevel v' v t r u hr hu, Int.cast_sub, ← Int.cast_natCast u.toNat, ← Int.cast_natCast r.toNat,
    Int.toNat_of_nonneg hr0, Int.toNat_of_nonneg hu0]

omit [DecidableEq ι] [Fintype ι] [DecidableEq (Gen α β)] in
include hℓ he hN hlevel in
/-- **Associativity on the hook.** -/
theorem hook_assoc (x : Gen α δ) (v : Gen α β) :
    ∑ p, twistedCoeff N 0 0 (middleMoveMap N 0 α δ δ' ![w, w, z] K₁ θ x p) *
          hookCoeff s (A v.1) (triangleSum (twistedValue N 0) α δ' β ![w, w, z] K₂ p (θ'' k) v) +
        hookCoeff s (A v.1) (triangleSum (twistedValue N 0) α δ β ![w, w, z] K₄ x (θ' k) v) =
      ∑ x', twistedCoeff N 0 0 (middleDifferential N 0 α δ ![w, w, z] Jαδ x x') *
          hookCoeff s (A v.1)
            (middleHomotopy N 0 α δ δ' β ![w, w, z] K₄ Jr θ θ'' e x' (v, k)) +
        ∑ v', hookCoeff s (A v'.1)
            (middleHomotopy N 0 α δ δ' β ![w, w, z] K₄ Jr θ θ'' e x (v', k)) *
          if (A v'.1 - s).toNat ≤ (A v.1 - s).toNat then
            DiscLevels.count α β w Jαβ v' v
              ((A v.1 - s).toNat - (A v'.1 - s).toNat : ℤ) else 0 := by
  have hu : ∀ i, weight (baseValue N) i = 0 → weight (twistedValue N 0) i = 0 := fun _ =>
    weight_labelledValue_eq_zero _ _
  have := congrArg (hookCoeff s (A v.1)) (h.assoc x v k)
  rw [hℓ, ← AddMonoidAlgebra.one_def, one_mul] at this
  simp only [hookCoeff, map_add, map_sum] at this
  simp only [← hookCoeff.eq_def] at this
  refine Eq.trans ?_ (this.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun x' _ => ?_) ?_))
  · refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => ?_) rfl
    exact (hookCoeff_untwisted_mul (hN v) (h.isUntwisted_move x p)
      (isEffective_triangleSum (finite_support_of_values hu (h.triangles₂.finite p _ v)))).symm
  · exact hookCoeff_untwisted_mul (hN v)
      (isUntwisted_middleDifferential h.triangles₁.finite_ab h.label_old x x')
      (h.isEffective_homotopy he x' v)
  · refine Finset.sum_congr rfl fun v' _ => ?_
    have hfin := finite_support_of_values hu (h.rectangles.discs_ad v' v).1
    refine (hookCoeff_mul_homogeneous (hN v) (a' := A v'.1) (h.isEffective_homotopy he x v')
      (fun l hl => ?_) (isEffective_finsum (P := fun t : Disc α β Jαβ v' v =>
        fun i => IsClassMultiplicity (range ∘ α) (range ∘ β) (![w, w, z] i) t.1.1)
        (fun _ => rfl) hfin)).trans ?_
    swap
    · refine congrArg (_ * ·) (ite_congr rfl (fun hle => ?_) fun _ => rfl)
      exact (TwistedInputs.twistedCoeff_discSum h.family₀ h.family₃ h.crosses₀₃
        (fun i => mem_offCurves_of_notMem (fun j => (h.rectangles.off i j).1)
          fun j => (h.rectangles.off i j).2.2.2) (h.rectangles.discs_ad v' v).1
        (h.rectangles.discs_ad v' v).2 (h.label_disc hlevel) (by linarith [hN v]))
    · change (∑ᶠ t : Disc α β Jαβ v' v,
        discWeight (twistedValue N 0) α β ![w, w, z] Jαβ t).coeff l = 0
      simp only [discWeight]
      rw [coeff_finsum hfin]
      refine finsum_eq_zero_of_forall_eq_zero fun t => ?_
      rw [weight_twistedValue, h.label_disc hlevel, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne hl]

omit [DecidableEq ι] [Fintype ι] [Fintype (Gen α δ)] [Fintype (Gen δ' β)] [Fintype (Gen α δ')]
  [Fintype (Gen α β)] [DecidableEq (Gen α β)] in
/-- A nonzero constant entry of the map of the move comes from a triangle avoiding `w`. -/
theorem exists_of_move {x : Gen α δ} {p : Gen α δ'} (hN0 : 0 < N)
    (hne : twistedCoeff N 0 0 (middleMoveMap N 0 α δ δ' ![w, w, z] K₁ θ x p) ≠ 0) :
    ∃ i, ∃ t : Triangle α δ δ' K₁ x (θ i) p, IsTriangleMultiplicity w t.1.1 0 :=
  exists_of_middleMoveMap h.triangles₁ hN0 hne

omit [DecidableEq ι] [Fintype ι] [DecidableEq (Gen α β)] in
include hℓ he hN hlevel in
/-- **One step of the seam.**  On a class, let the counts of the triangles of the level `s` at
the old and at the new corner give maps `f`, `f'` into the knot complex `C`, and let the move
carry the class into the class.  If `f` is bijective on the homology of the hook and the new
class has no more homology, then `f'` is bijective on it. -/
theorem bijective_homologyMap_hookPart (hN0 : 0 < N) {C : KnotComplex (Gen α β)}
    (hA : ∀ v : Gen α β, C.alexander v = A v.1)
    (hC : ∀ v' v (j : ℕ), (C.differential (single v' 1) v).coeff (single 0 j) =
      DiscLevels.count α β w Jαβ v' v j)
    {L : Type*} {l : L} {lab : Gen α δ → L} {lab' : Gen α δ' → L}
    (hlab : ∀ x y (t : Disc α δ Jαδ x y),
      IsClassMultiplicity (range ∘ α) (range ∘ δ) w t.1.1 0 → lab y = lab x)
    (hmove : ∀ i x p (t : Triangle α δ δ' K₁ x (θ i) p),
      IsTriangleMultiplicity w t.1.1 0 → lab' p = lab x)
    {δU : ({x // lab x ∈ ({l} : Set L)} →₀ FU) →ₗ[FU] ({x // lab x ∈ ({l} : Set L)} →₀ FU)}
    {δV : ({x // lab' x ∈ ({l} : Set L)} →₀ FU) →ₗ[FU] ({x // lab' x ∈ ({l} : Set L)} →₀ FU)}
    (hδU : ∀ x y, (δU (single x 1) y).coeff (single 0 0) =
      DiscLevels.count α δ w Jαδ x.1 y.1 0)
    (hδV : ∀ x y, (δV (single x 1) y).coeff (single 0 0) =
      DiscLevels.count α δ' w Jαδ' x.1 y.1 0)
    {f : ({x // lab x ∈ ({l} : Set L)} →₀ FU) →ₗ[FU] (Gen α β →₀ FU)}
    {f' : ({x // lab' x ∈ ({l} : Set L)} →₀ FU) →ₗ[FU] (Gen α β →₀ FU)}
    (hlev : HasLevelLE f C.alexander s) (hlev' : HasLevelLE f' C.alexander s)
    (hf : ∀ x v (j : ℕ), (f (single x 1) v).coeff (single 0 j) =
      (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ α) (range ∘ δ) (range ∘ β) K₄
          (LevelTriangles.selection (range ∘ α) (range ∘ δ) (range ∘ β) w z A s)
          x.1.1 (θ' k).1 v.1 //
        IsTriangleMultiplicity w u.1.1.1 (j : ℤ)} : ZMod 2))
    (hf' : ∀ x v (j : ℕ), (f' (single x 1) v).coeff (single 0 j) =
      (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ α) (range ∘ δ') (range ∘ β) K₂
          (LevelTriangles.selection (range ∘ α) (range ∘ δ') (range ∘ β) w z A s)
          x.1.1 (θ'' k).1 v.1 //
        IsTriangleMultiplicity w u.1.1.1 (j : ℤ)} : ZMod 2))
    (hfd : f ∘ₗ δU = C.differential ∘ₗ f) (hfd' : f' ∘ₗ δV = C.differential ∘ₗ f')
    (hb : Bijective (homologyMap (hookPart f C.alexander s) (hookPart_comm hlev hfd)))
    (hle : Module.finrank (ZMod 2) (differentialHomology (constantPart δV)) ≤
      Module.finrank (ZMod 2) (differentialHomology (constantPart δU))) :
    Bijective (homologyMap (hookPart f' C.alexander s) (hookPart_comm hlev' hfd')) := by
  classical
  have := Fintype.ofFinite {x // lab x ∈ ({l} : Set L)}
  have := Fintype.ofFinite {x // lab' x ∈ ({l} : Set L)}
  have hu : ∀ i, weight (baseValue N) i = 0 → weight (twistedValue N 0) i = 0 := fun _ =>
    weight_labelledValue_eq_zero _ _
  have hN0' : (0 : ℤ) < N := by exact_mod_cast hN0
  set M := middleMoveMap N 0 α δ δ' ![w, w, z] K₁ θ with hM
  set H := middleHomotopy N 0 α δ δ' β ![w, w, z] K₄ Jr θ θ'' e with hH
  let E : ({x // lab x ∈ ({l} : Set L)} →₀ ZMod 2) →ₗ[ZMod 2]
      ({x // lab' x ∈ ({l} : Set L)} →₀ ZMod 2) :=
    linearCombination (ZMod 2) fun x =>
      equivFunOnFinite.symm fun p => twistedCoeff N 0 0 (M x.1 p.1)
  let η : ({x // lab x ∈ ({l} : Set L)} →₀ ZMod 2) →ₗ[ZMod 2] (Gen α β →₀ ZMod 2) :=
    linearCombination (ZMod 2) fun x => equivFunOnFinite.symm fun v =>
      hookCoeff s (A v.1) (H x.1 (v, k))
  -- the counts behind the entries
  have hdiscs : ∀ {δ₁ : Fin d → Circle → S} {J} (hc : IsCurveFamily δ₁) (hx : Crosses α δ₁)
      (hoff : ∀ i, ![w, w, z] i ∈ offCurves (range ∘ α) (range ∘ δ₁))
      (hfin : ∀ x y,
        (support (discWeight (baseValue N) α δ₁ ![w, w, z] J (x := x) (y := y))).Finite)
      (hnn : ∀ x y (t : Disc α δ₁ J x y) i n,
        IsClassMultiplicity (range ∘ α) (range ∘ δ₁) (![w, w, z] i) t.1.1 n → 0 ≤ n)
      (hl : ∀ x y (t : Disc α δ₁ J x y),
        exponent α δ₁ ![w, w, z] t.1.1 1 = exponent α δ₁ ![w, w, z] t.1.1 2) (x y : Gen α δ₁),
      twistedCoeff N 0 0 (middleDifferential N 0 α δ₁ ![w, w, z] J x y) =
        DiscLevels.count α δ₁ w J x y 0 := fun hc hx hoff hfin hnn hl x y =>
    TwistedInputs.twistedCoeff_discSum h.family₀ hc hx hoff (hfin x y) (hnn x y)
      (fun t => by rw [hl x y t, sub_self]) hN0'
  have hold := hdiscs h.family₁ h.crosses₀₁
    (fun i => mem_offCurves_of_notMem (fun j => (h.triangles₁.off i j).1)
      fun j => (h.triangles₁.off i j).2.1) h.triangles₁.finite_ab h.triangles₁.nonneg_ab h.label_old
  have hnew := hdiscs h.family₂ h.crosses₀₂
    (fun i => mem_offCurves_of_notMem (fun j => (h.triangles₂.off i j).1)
      fun j => (h.triangles₂.off i j).2.1) h.triangles₂.finite_ab h.triangles₂.nonneg_ab h.label_new
  have hU : ∀ x y, constantPart δU (single x 1) y = DiscLevels.count α δ w Jαδ x.1 y.1 0 :=
    fun x y => by
      rw [constantPart_single, constantTerms, Finsupp.mapRange.addMonoidHom_apply, mapRange_apply,
        ← hδU, single_zero]
      rfl
  have hV : ∀ x y, constantPart δV (single x 1) y = DiscLevels.count α δ' w Jαδ' x.1 y.1 0 :=
    fun x y => by
      rw [constantPart_single, constantTerms, Finsupp.mapRange.addMonoidHom_apply, mapRange_apply,
        ← hδV, single_zero]
      rfl
  -- the counts that leave the class vanish
  have hout : ∀ x : {x // lab x ∈ ({l} : Set L)}, ∀ q, lab q ∉ ({l} : Set L) →
      DiscLevels.count α δ w Jαδ x.1 q 0 = 0 := fun x q hq => by
    have hoff : w ∈ offCurves (range ∘ α) (range ∘ δ) :=
      mem_offCurves_of_notMem (fun j => (h.triangles₁.off 0 j).1)
        fun j => (h.triangles₁.off 0 j).2.1
    have : IsEmpty (DiscLevels.LevelDisc α δ w Jαδ x.1 q 0) :=
      ⟨fun t => hq ((hlab x.1 q t.1 t.2).trans x.2)⟩
    rw [DiscLevels.levelCount_eq_natCard h.family₀ h.family₁ h.crosses₀₁ hoff le_rfl inferInstance,
      Nat.card_of_isEmpty, Nat.cast_zero]
  -- the map of the move commutes with the constant parts
  have hE : E ∘ₗ constantPart δU = constantPart δV ∘ₗ E := by
    refine Counts.ext_entries fun x p => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, apply_eq_sum_entries E,
      apply_eq_sum_entries (constantPart δV)]
    simp only [E, linearCombination_single, one_smul, equivFunOnFinite_symm_apply_apply, hU, hV]
    have hc := congrArg (twistedCoeff N 0 0) (congrFun (congrFun h.comm_move x.1) p.1)
    simp only [Matrix.mul_apply, map_sum] at hc
    have hmul : ∀ {u r : TwistedRing N 0}, (∀ ℓ, ℓ ≠ 0 → r.coeff ℓ = 0) →
        twistedCoeff N 0 0 (u * r) = twistedCoeff N 0 0 u * twistedCoeff N 0 0 r :=
      fun hr => by simp [twistedCoeff_mul_homogeneous _ hr hN0']
    simp only [← hM] at hc
    simp only [hmul ((hM ▸ h.isUntwisted_move : IsUntwisted M) _ _),
      hmul (isUntwisted_middleDifferential h.triangles₂.finite_ab h.label_new _ _),
      hold, hnew] at hc
    rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.map (Embedding.subtype fun q => lab q ∈ ({l} : Set L)))) ?_,
      ← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.map (Embedding.subtype fun q => lab' q ∈ ({l} : Set L)))) ?_,
      Finset.sum_map, Finset.sum_map] at hc
    · exact hc
    · intro q _ hq
      have hq' : lab' q ≠ l := fun e => hq (Finset.mem_map.2 ⟨⟨q, e⟩, Finset.mem_univ _, rfl⟩)
      by_contra hne
      obtain ⟨i, t, ht⟩ := h.exists_of_move hN0 (left_ne_zero_of_mul hne)
      exact hq' ((hmove i _ _ t ht).trans x.2)
    · intro q _ hq
      rw [hout x q fun e => hq (Finset.mem_map.2 ⟨⟨q, e⟩, Finset.mem_univ _, rfl⟩), zero_mul]
  -- the homotopy
  refine bijective_homologyMap_of_step (hookPart_comm hlev hfd) hE (hookPart_comm hlev' hfd')
    (H := η) ?_ hb hle
  refine Counts.ext_entries fun x v => ?_
  rw [LinearMap.sub_apply, LinearMap.add_apply, Finsupp.sub_apply, Finsupp.add_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    apply_eq_sum_entries (constantPart (hookDifferential s C)), apply_eq_sum_entries η,
    apply_eq_sum_entries (hookPart f' C.alexander s), sub_eq_add_neg, ZModModule.neg_eq_self]
  simp only [E, η, linearCombination_single, one_smul, equivFunOnFinite_symm_apply_apply, hU]
  have key := h.hook_assoc hℓ he hN hlevel x.1 v
  have hD : ∀ v', constantPart (hookDifferential s C) (single v' 1) v =
      if (A v'.1 - s).toNat ≤ (A v.1 - s).toNat then
        DiscLevels.count α β w Jαβ v' v ((A v.1 - s).toNat - (A v'.1 - s).toNat : ℤ)
      else 0 := fun v' => by
    rw [constantPart_single, constantTerms, Finsupp.mapRange.addMonoidHom_apply, mapRange_apply,
      hookDifferential_single_apply]
    simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, MvPolynomial.constantCoeff_eq,
      MvPolynomial.coeff_divMonomial, add_zero, MvPolynomial.coeff_monomial_mul', one_mul,
      hookExponent, single_le_iff, single_eq_same, ← single_tsub, hA, hC]
    split_ifs with hle
    · rw [Nat.cast_sub hle]
    · rfl
  have hfe : ∀ x v, hookPart f C.alexander s (single x 1) v = hookCoeff s (A v.1)
      (triangleSum (twistedValue N 0) α δ β ![w, w, z] K₄ x.1 (θ' k) v) := fun x v => by
    rw [hookPart_single, hf, hA, hookCoeff_triangleSum h.triangles₄.off
      (h.triangles₄.nonneg _ _ _) (finite_support_of_values hu (h.triangles₄.finite _ _ _)) A s
      (hN v)]
  have hfe' : ∀ x v, hookPart f' C.alexander s (single x 1) v = hookCoeff s (A v.1)
      (triangleSum (twistedValue N 0) α δ' β ![w, w, z] K₂ x.1 (θ'' k) v) := fun x v => by
    rw [hookPart_single, hf', hA, hookCoeff_triangleSum h.triangles₂.off
      (h.triangles₂.nonneg _ _ _) (finite_support_of_values hu (h.triangles₂.finite _ _ _)) A s
      (hN v)]
  simp only [hD, hfe, hfe']
  simp only [hold, ← hM, ← hH] at key
  rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.map (Embedding.subtype fun q => lab q ∈ ({l} : Set L)))) ?_,
    ← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.map (Embedding.subtype fun q => lab' q ∈ ({l} : Set L)))) ?_,
    Finset.sum_map, Finset.sum_map] at key
  · rw [add_comm]
    exact key.symm
  · intro q _ hq
    by_contra hne
    obtain ⟨i, t, ht⟩ := h.exists_of_move hN0 (left_ne_zero_of_mul hne)
    exact hq (Finset.mem_map.2 ⟨⟨q, (hmove i _ _ t ht).trans x.2⟩, Finset.mem_univ _, rfl⟩)
  · intro q _ hq
    rw [hout x q fun e => hq (Finset.mem_map.2 ⟨⟨q, e⟩, Finset.mem_univ _, rfl⟩), zero_mul]

end MiddleMoveInputs

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
