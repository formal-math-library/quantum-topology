/-
Functions on the colourings with two pigments whose closed values are integral.
-/
import Canon.Lemmas.FloerLinks.ClassCyclic.Resolution
import Canon.Lemmas.LinkPoly.FoamEvaluation.SpecialVectors

/-!
# Integral functions on the colourings with two pigments

With two pigments all colourings of a web are of one class. If its lattice is cyclic over the
polynomials and has an integral splitting, a function on the colourings whose products with all
vectors and covectors are integral is a polynomial in the coordinates of the segments. The pigments
may have any two values.
-/

open GlFoam GlFoam.FoamBetween
open MvPolynomial (X)

noncomputable section

namespace FloerLinks.ClassCyclic

set_option maxSynthPendingDepth 3

variable {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {R : Subring K} {Γ : PlaneWeb}

/-- The span over a ring of the values of the colour vectors. -/
def valueSpan (φ : MvPolynomial (Fin 2) ℤ →+* K) (R : Subring K) (Γ : PlaneWeb) :
    Submodule R ((Fin Γ.numEdges → Finset (Fin 2)) → K) :=
  Submodule.span R (Set.range fun A γ => specialValue φ (colourVector 2 (Γ := Γ) A γ))

/-- The value of a rational function that is a polynomial. -/
theorem specialValue_mem (hR : ∀ p, φ p ∈ R) {x : RatFunInt 2} (hx : x ∈ (⊥ : FunctionRing 2)) :
    x ∈ specialisable φ ∧ specialValue φ x ∈ R := by
  obtain ⟨p, rfl⟩ := Algebra.mem_bot.1 hx
  exact ⟨algebraMap_mem_specialisable φ p, specialValue_algebraMap φ p ▸ hR p⟩

/-- The value of zero. -/
theorem specialValue_zero (φ : MvPolynomial (Fin 2) ℤ →+* K) :
    specialValue φ (0 : RatFunInt 2) = 0 := by
  simpa using specialValue_algebraMap φ 0

/-- The values of a vector of the lattice. -/
theorem values_mem_valueSpan (hφ : Function.Injective fun i : Fin 2 => φ (X i))
    (hR : ∀ p, φ p ∈ R) {w : ColourFunction 2 Γ} (hw : w ∈ colourSpan (⊥ : FunctionRing 2) Γ) :
    (∀ γ, w γ ∈ specialisable φ) ∧ (fun γ => specialValue φ (w γ)) ∈ valueSpan φ R Γ := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨A, rfl⟩ := hw
    exact ⟨colourVector_mem_specialisable hφ A, Submodule.subset_span ⟨A, rfl⟩⟩
  | zero =>
    refine ⟨fun _ => zero_mem _, ?_⟩
    simp only [Pi.zero_apply, specialValue_zero]
    exact zero_mem _
  | add v w _ _ hv hw =>
    refine ⟨fun γ => add_mem (hv.1 γ) (hw.1 γ), ?_⟩
    simp only [Pi.add_apply, specialValue_add (hv.1 _) (hw.1 _)]
    exact add_mem hv.2 hw.2
  | smul c w _ hw =>
    obtain ⟨h₁, h₂⟩ := specialValue_mem hR c.2
    refine ⟨fun γ => mul_mem h₁ (hw.1 γ), ?_⟩
    convert Submodule.smul_mem _ (⟨_, h₂⟩ : R) hw.2 using 1
    funext γ
    exact specialValue_mul h₁ (hw.1 γ)

/-- **The lattice of values is its own dual**: a function on the colourings whose products with all
covectors are in the ring is a combination of vectors. -/
theorem mem_valueSpan (hs : HasIntegralSplitting 2 Γ)
    (hφ : Function.Injective fun i : Fin 2 => φ (X i)) (hR : ∀ p, φ p ∈ R)
    {f : (Fin Γ.numEdges → Finset (Fin 2)) → K} (hoff : ∀ γ, ¬ Γ.IsColouring γ → f γ = 0)
    (hf : ∀ B : FoamBetween Γ PlaneWeb.empty,
      ∑ γ, f γ * specialValue φ (colourCovector 2 B γ) ∈ R) : f ∈ valueSpan φ R Γ := by
  classical
  obtain ⟨n, d, C, Y, hC, hY, hCY⟩ := hs
  choose z hz hzY using fun a => exists_mem_colourLattice_of_mem_rowPart (hY a)
  have hz' := fun a => values_mem_valueSpan hφ hR (mem_colourSpan_of_mem_colourLattice (hz a))
  have hcol : ∀ {d : ℤ} {y : {γ // γ ∈ Γ.colourings 2} → RatFunInt 2}, y ∈ columnPart 2 Γ d →
      (∀ γ, y γ ∈ specialisable φ) ∧ ∑ γ, f γ.1 * specialValue φ (y γ) ∈ R := fun hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p, k, G, -, -, -, rfl⟩ := hy
      have hp : algebraMap (SymPoly 2 ℤ) (RatFunInt 2) p ∈ specialisable φ :=
        algebraMap_mem_specialisable φ p.1
      have hG := fun γ => colourCovector_mem_specialisable hφ G γ
      refine ⟨fun γ => mul_mem hp (hG γ.1), ?_⟩
      have e : ∑ γ : {γ // γ ∈ Γ.colourings 2}, f γ.1 * specialValue φ
          (algebraMap (SymPoly 2 ℤ) (RatFunInt 2) p * colourCovector 2 G γ.1) =
          φ p.1 * ∑ γ, f γ * specialValue φ (colourCovector 2 G γ) := by
        rw [sum_labelling_eq_sum_colourings (N := 2) _ fun γ hγ => by rw [hoff γ hγ, zero_mul],
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [specialValue_mul hp (hG γ.1)]
        have : specialValue φ (algebraMap (SymPoly 2 ℤ) (RatFunInt 2) p) = φ p.1 :=
          specialValue_algebraMap φ p.1
        rw [this]
        ring
      rw [e]
      exact mul_mem (hR _) (hf G)
    | zero => simp [specialValue_zero, zero_mem]
    | add x y _ _ hx hy =>
      refine ⟨fun γ => add_mem (hx.1 γ) (hy.1 γ), ?_⟩
      simp only [Pi.add_apply, specialValue_add (hx.1 _) (hy.1 _), mul_add, Finset.sum_add_distrib]
      exact add_mem hx.2 hy.2
    | smul a x _ hx =>
      have ha : (a : RatFunInt 2) ∈ specialisable φ := intCast_mem _ a
      have ha' : specialValue φ (a : RatFunInt 2) ∈ R := by
        rw [← map_intCast (algebraMap (MvPolynomial (Fin 2) ℤ) (RatFunInt 2)),
          specialValue_algebraMap]
        exact hR _
      refine ⟨fun γ => zsmul_mem (hx.1 γ) a, ?_⟩
      convert mul_mem ha' hx.2 using 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Pi.smul_apply, zsmul_eq_mul, specialValue_mul ha (hx.1 γ), mul_left_comm]
  have hC' := fun a => hcol (hC a)
  suffices e : f = ∑ a, (⟨_, (hC' a).2⟩ : R) • fun γ => specialValue φ (z a γ) from
    e ▸ Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hz' a).2
  funext γ
  rw [Finset.sum_apply]
  by_cases hγ : Γ.IsColouring γ
  · let g : {γ // γ ∈ Γ.colourings 2} := ⟨γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩
    have hone : ∀ γ' : {γ // γ ∈ Γ.colourings 2}, ∑ a, specialValue φ (C γ' a) *
        specialValue φ (z a γ) = if γ' = g then 1 else 0 := fun γ' => by
      have h := congrFun (congrFun hCY γ') g
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      have e : ∀ a, specialValue φ (C γ' a) * specialValue φ (z a γ) =
          specialValue φ (C γ' a * Y a g) := fun a => by
        rw [← congrFun (hzY a) g, specialValue_mul ((hC' a).1 γ') ((hz' a).1 γ)]
      rw [Finset.sum_congr rfl fun a _ => e a, ← specialValue_sum fun a _ => ?_, h]
      · split_ifs
        · simpa using specialValue_algebraMap φ 1
        · exact specialValue_zero φ
      · rw [← congrFun (hzY a) g]
        exact mul_mem ((hC' a).1 γ') ((hz' a).1 γ)
    calc f γ = ∑ γ', f γ'.1 * if γ' = g then 1 else 0 := by simp [g]
      _ = ∑ γ', ∑ a, f γ'.1 * specialValue φ (C γ' a) * specialValue φ (z a γ) :=
        Finset.sum_congr rfl fun γ' _ => by rw [← hone γ', Finset.mul_sum]; simp only [mul_assoc]
      _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
  · rw [hoff γ hγ]
    refine (Finset.sum_eq_zero fun a _ => ?_).symm
    rw [Pi.smul_apply, eq_zero_of_mem_colourLattice (hz a) hγ, specialValue_zero, smul_zero]

/-- The values of the coordinate of a segment. -/
def segmentValue (φ : MvPolynomial (Fin 2) ℤ →+* K) (e : Fin Γ.numEdges)
    (γ : Fin Γ.numEdges → Finset (Fin 2)) : K :=
  if 0 ∈ γ e then φ (X 0) - φ (X 1) else 0

/-- The functions of the algebra of the coordinates have values, which are polynomials in those of
the coordinates. -/
theorem exists_values_of_mem_classAlgebra (hR : ∀ p, φ p ∈ R)
    {S : Set (Fin Γ.numEdges → Finset (Fin 2))} {g : S → RatFunInt 2}
    (hg : g ∈ classAlgebra (⊥ : FunctionRing 2) 0 1 S) :
    ∃ P ∈ Algebra.adjoin R (Set.range (segmentValue (Γ := Γ) φ)), ∀ γ : S,
      g γ ∈ specialisable φ ∧ specialValue φ (g γ) = P γ.1 := by
  induction hg using Algebra.adjoin_induction with
  | mem g hg =>
    obtain ⟨e, rfl⟩ := hg
    refine ⟨segmentValue φ e, Algebra.subset_adjoin ⟨e, rfl⟩, fun γ => ?_⟩
    unfold swapCoordinate segmentValue
    split_ifs
    · exact ⟨algebraMap_mem_specialisable φ _, by
        rw [← map_sub]
        exact specialValue_algebraMap φ _⟩
    · exact ⟨zero_mem _, specialValue_zero φ⟩
  | algebraMap c =>
    obtain ⟨h₁, h₂⟩ := specialValue_mem hR c.2
    exact ⟨_, Subalgebra.algebraMap_mem _ (⟨_, h₂⟩ : R), fun γ => ⟨h₁, rfl⟩⟩
  | add g g' _ _ hg hg' =>
    obtain ⟨P, hP, h⟩ := hg
    obtain ⟨P', hP', h'⟩ := hg'
    exact ⟨_, add_mem hP hP', fun γ => ⟨add_mem (h γ).1 (h' γ).1,
      (specialValue_add (h γ).1 (h' γ).1).trans (congrArg₂ (· + ·) (h γ).2 (h' γ).2)⟩⟩
  | mul g g' _ _ hg hg' =>
    obtain ⟨P, hP, h⟩ := hg
    obtain ⟨P', hP', h'⟩ := hg'
    exact ⟨_, mul_mem hP hP', fun γ => ⟨mul_mem (h γ).1 (h' γ).1,
      (specialValue_mul (h γ).1 (h' γ).1).trans (congrArg₂ (· * ·) (h γ).2 (h' γ).2)⟩⟩

/-- **Integral functions are polynomials in the coordinates.** -/
theorem exists_mem_adjoin_segmentValue (hs : HasIntegralSplitting 2 Γ)
    (hc : IsClassCyclicOver (N := 2) (fun _ _ => ⊥) Γ)
    (hφ : Function.Injective fun i : Fin 2 => φ (X i)) (hR : ∀ p, φ p ∈ R)
    {f : (Fin Γ.numEdges → Finset (Fin 2)) → K}
    (hf : ∀ (A : FoamBetween PlaneWeb.empty Γ) (B : FoamBetween Γ PlaneWeb.empty),
      ∑ γ, specialValue φ (colourVector 2 A γ) * f γ * specialValue φ (colourCovector 2 B γ) ∈ R) :
    ∃ P ∈ Algebra.adjoin R (Set.range (segmentValue (Γ := Γ) φ)),
      ∀ γ, Γ.IsColouring γ → f γ = P γ := by
  by_cases h₀ : ∃ γ₀, Γ.IsColouring (N := 2) γ₀
  swap
  · exact ⟨0, zero_mem _, fun γ hγ => (h₀ ⟨γ, hγ⟩).elim⟩
  obtain ⟨γ₀, hγ₀⟩ := h₀
  obtain ⟨ω, hω, hω₀, hωv⟩ := hc 0 1 (by decide) γ₀ hγ₀
  have hmem : ∀ γ, Γ.IsColouring γ → γ ∈ classOf (Γ := Γ) 0 1 γ₀ := fun γ hγ =>
    ⟨hγ, fun e x h0 h1 => by fin_cases x <;> contradiction⟩
  have hsp := (values_mem_valueSpan hφ hR hω).1
  -- every vector of values is that of the generator times a polynomial
  have key : ∀ v ∈ valueSpan φ R Γ, ∃ P ∈ Algebra.adjoin R (Set.range (segmentValue (Γ := Γ) φ)),
      ∀ γ, Γ.IsColouring γ → v γ = specialValue φ (ω γ) * P γ := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨A, rfl⟩ := hv
      obtain ⟨P, hP, h⟩ := exists_values_of_mem_classAlgebra hR (hωv _ (colourVector_mem A))
      refine ⟨P, hP, fun γ hγ => ?_⟩
      obtain ⟨h₁, h₂⟩ := h ⟨γ, hmem γ hγ⟩
      rw [← h₂, ← specialValue_mul (hsp γ) h₁, mul_div_cancel₀ _ (hω₀ γ (hmem γ hγ))]
    | zero => exact ⟨0, zero_mem _, fun γ _ => (mul_zero _).symm⟩
    | add v w _ _ hv hw =>
      obtain ⟨P, hP, h⟩ := hv
      obtain ⟨Q, hQ, h'⟩ := hw
      exact ⟨P + Q, add_mem hP hQ, fun γ hγ => by
        rw [Pi.add_apply, Pi.add_apply, h γ hγ, h' γ hγ, mul_add]⟩
    | smul r v _ hv =>
      obtain ⟨P, hP, h⟩ := hv
      exact ⟨r • P, Subalgebra.smul_mem _ hP r, fun γ hγ => by
        rw [Pi.smul_apply, Pi.smul_apply, h γ hγ, mul_smul_comm]⟩
  -- the generator has no zero
  have hne : ∀ γ, Γ.IsColouring γ → specialValue φ (ω γ) ≠ 0 := fun γ hγ h0 => by
    let g : {γ // γ ∈ Γ.colourings 2} :=
      ⟨γ, (@Finset.mem_filter _ _ (_) _ _).2 ⟨Finset.mem_univ _, hγ⟩⟩
    have h : (LinearMap.proj g : ({γ // γ ∈ Γ.colourings 2} → K) →ₗ[K] K) = 0 :=
      LinearMap.ext_on_range (hs.span_eq_top hφ).1 fun A => by
        obtain ⟨P, -, h⟩ := key _ (Submodule.subset_span ⟨A, rfl⟩)
        exact (h γ hγ).trans (by rw [h0, zero_mul]; rfl)
    exact one_ne_zero (DFunLike.congr_fun h (fun _ => (1 : K)))
  -- the generator times the function is a vector of values
  have hω' : ∀ w ∈ colourSpan (⊥ : FunctionRing 2) Γ,
      (fun γ => specialValue φ (w γ) * f γ) ∈ valueSpan φ R Γ := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨A, rfl⟩ := hw
      refine mem_valueSpan hs hφ hR (fun γ hγ => ?_) (hf A)
      beta_reduce
      rw [colourVector_eq_zero A fun h => hγ h.isColouring, specialValue_zero, zero_mul]
    | zero =>
      simp only [Pi.zero_apply, specialValue_zero, zero_mul]
      exact zero_mem _
    | add v w hv' hw' hv hw =>
      simp only [Pi.add_apply, specialValue_add ((values_mem_valueSpan hφ hR hv').1 _)
        ((values_mem_valueSpan hφ hR hw').1 _), add_mul]
      exact add_mem hv hw
    | smul c w hw' hw =>
      obtain ⟨h₁, h₂⟩ := specialValue_mem hR c.2
      convert Submodule.smul_mem _ (⟨_, h₂⟩ : R) hw using 1
      funext γ
      exact (congrArg (· * f γ) (specialValue_mul h₁ ((values_mem_valueSpan hφ hR hw').1 γ))).trans
        (mul_assoc _ _ _)
  obtain ⟨P, hP, h⟩ := key _ (hω' ω hω)
  exact ⟨P, hP, fun γ hγ => mul_left_cancel₀ (hne γ hγ) (h γ hγ)⟩

open Brick in
/-- **Brick webs with two pigments** have cyclic lattices over the polynomials. -/
theorem isClassCyclicOver_web_bot (H : ℤ × ℤ →₀ ℤ) :
    IsClassCyclicOver (N := 2) (fun _ _ => ⊥) (web H) := by
  have hR : ∀ a b : Fin 2, a ≠ b → IsClassRing a b (⊥ : FunctionRing 2) := fun a b hab =>
    ⟨fun {x} ha hb => by
      exfalso
      revert a b x
      decide⟩
  by_cases hgl : (web H).IsGl 2
  · exact ((brickMoves_isRegularWeb hR).of_isGl (isTraceInvariant_isRegularWeb hR) hgl).2.1
  · exact fun a b _ γ hγ => (hgl (isGl_of_isColouring hγ)).elim

end FloerLinks.ClassCyclic
