/-
Converging differentials on assembled maps.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.AssembledMap
import Canon.Lemmas.GromovWitten.FixedMaps.FormCoordinates
import Canon.Lemmas.GromovWitten.FixedMaps.MarkResidueLimit
import Mathlib.LinearAlgebra.Lagrange

/-!
# Converging differentials on assembled maps

Let stable maps be put together along one numbered graph from converging curves.  Regular
differentials on their domains with values in a pulled back line bundle converge when they do so on
the curves at the vertices and on the covers.  We show that they converge exactly when their
coordinates do.

## Main definitions

* `GromovWitten.FixedMaps.TendsToLineForm`: converging differentials.
* `GromovWitten.FixedMaps.TendsToObstruction`: converging elements of `H¹(C, f^*O(l))`.

## Main result

* `GromovWitten.FixedMaps.tendsToLineForm_iff`
-/

open Filter Function Set Topology Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane
open StableMappingClass.Moduli RiemannSurface
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

/-- Polynomials of bounded degree whose values off a finite set converge have converging
coefficients. -/
theorem Polynomial.tendsto_coeff_of_tendsto_eval {α : Type*} {l : Filter α} {N : ℕ}
    {p : α → Polynomial ℂ} {p₀ : Polynomial ℂ} (hp : ∀ k, (p k).natDegree ≤ N)
    (hp₀ : p₀.natDegree ≤ N) {S : Set ℂ} (hS : S.Finite)
    (h : ∀ z ∉ S, Tendsto (fun k => (p k).eval z) l (𝓝 (p₀.eval z))) (r : ℕ) :
    Tendsto (fun k => (p k).coeff r) l (𝓝 (p₀.coeff r)) := by
  set w := hS.infinite_compl.natEmbedding
  set v : ℕ → ℂ := fun i => w i
  set I := Finset.range (N + 1)
  have hv : InjOn v (I : Set ℕ) := (Subtype.val_injective.comp w.injective).injOn
  have hc (q : Polynomial ℂ) (hq : q.natDegree ≤ N) :
      q.coeff r = ∑ i ∈ I, q.eval (v i) * (Lagrange.basis I v i).coeff r :=
    (congrArg (coeff · r) (Lagrange.eq_interpolate (f := q) hv
      ((degree_le_of_natDegree_le hq).trans_lt
        (by rw [Finset.card_range]; exact_mod_cast N.lt_succ_self)))).trans
          (by simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul])
  rw [hc p₀ hp₀]
  exact (tendsto_finsetSum _ fun i _ => (h _ (w i).2).mul_const _).congr
    fun k => (hc _ (hp k)).symm

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {A : AssembledMap Γ m} {D : ℕ → AssembledMap Γ m} {l : ℤ}

/-- Regular differentials with values in `f^*O(l)` on assembled maps whose parts tend to those of
the map `A` by the maps `φ` **tend to** the differential `θ₀`: they do so on the curves at the
vertices, and their coefficients at all points of the covers but the ends converge. -/
structure TendsToLineForm (φ : ∀ v k, (A.part v).carrier → ((D k).part v).carrier)
    (θ : ∀ k, lineForms (D k).map.curve.node (D k).map.toFun l)
    (θ₀ : lineForms A.map.curve.node A.map.toFun l) : Prop where
  curve : ∀ v, ¬ IsPoint Γ m v → TendsToForm atTop (φ v) (range (specialPoint (A.part v)))
    (fun k => pullForm ((D k).curve v) ((θ k : Bool → _) v.isRight))
    (pullForm (A.curve v) ((θ₀ : Bool → _) v.isRight))
  cover : ∀ i, ∀ z ≠ 0, Tendsto (fun k => pullForm ((D k).cover i) ((θ k : Bool → _) false)
    ⟨chartZero, chartZero_mem_atlas⟩ z) atTop
      (𝓝 (pullForm (A.cover i) ((θ₀ : Bool → _) false) ⟨chartZero, chartZero_mem_atlas⟩ z))

/-- Elements of the spaces `H¹(C, f^*O(l))` of assembled maps whose parts tend to those of the map
`A` by the maps `φ` **tend to** the element `x₀`: their values at converging differentials
converge. -/
def TendsToObstruction (φ : ∀ v k, (A.part v).carrier → ((D k).part v).carrier)
    (x : ∀ k, Module.Dual ℂ (lineForms (D k).map.curve.node (D k).map.toFun (-l)))
    (x₀ : Module.Dual ℂ (lineForms A.map.curve.node A.map.toFun (-l))) : Prop :=
  ∀ ψ : ℕ → ℕ, StrictMono ψ →
    ∀ (θ : ∀ k, lineForms (D (ψ k)).map.curve.node (D (ψ k)).map.toFun (-l)) θ₀,
      TendsToLineForm (fun v k => φ v (ψ k)) θ θ₀ →
        Tendsto (fun k => x (ψ k) (θ k)) atTop (𝓝 (x₀ θ₀))

variable {φ : ∀ v k, (A.part v).carrier → ((D k).part v).carrier}
  {θ : ∀ k, lineForms (D k).map.curve.node (D k).map.toFun l}
  {θ₀ : lineForms A.map.curve.node A.map.toFun l}

/-- The restrictions to the covers are polynomials of bounded degree. -/
theorem AssembledMap.natDegree_formPolynomial_le (A : AssembledMap Γ m)
    (θ : lineForms A.map.curve.node A.map.toFun l) (i : Fin e) :
    (A.isAssembly.formPolynomial l i θ).natDegree ≤ (l * (Γ.degree i : ℕ)).toNat :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun r hr =>
    A.isAssembly.coeff_formPolynomial_eq_zero θ i (by omega)

/-- The coefficients on a cover converge when the differentials do so off finitely many points. -/
theorem tendsto_coeff_formPolynomial {i : Fin e} {S : Set ℂ} (hS : S.Finite)
    (H : ∀ z ≠ 0, z ∉ S → Tendsto (fun k => pullForm ((D k).cover i) ((θ k : Bool → _) false)
      ⟨chartZero, chartZero_mem_atlas⟩ z) atTop
        (𝓝 (pullForm (A.cover i) ((θ₀ : Bool → _) false) ⟨chartZero, chartZero_mem_atlas⟩ z)))
    (r : ℕ) : Tendsto (fun k => ((D k).isAssembly.formPolynomial l i (θ k)).coeff r) atTop
      (𝓝 ((A.isAssembly.formPolynomial l i θ₀).coeff r)) := by
  refine Polynomial.tendsto_coeff_of_tendsto_eval (fun k => (D k).natDegree_formPolynomial_le _ i)
    (A.natDegree_formPolynomial_le _ i) (hS.insert 0) (fun z hzS => ?_) r
  obtain ⟨hz, hzS⟩ := not_or.1 hzS
  have h (A : AssembledMap Γ m) (θ : lineForms A.map.curve.node A.map.toFun l) :
      (A.isAssembly.formPolynomial l i θ).eval z =
        pullForm (A.cover i) ((θ : Bool → _) false) ⟨chartZero, chartZero_mem_atlas⟩ z * z := by
    rw [(A.isAssembly.formPolynomial_eq_iff θ i).1 rfl z hz, div_mul_cancel₀ _ hz]
  simp only [h]
  exact (H z hz hzS).mul_const z

/-- The coefficients on the covers converge. -/
theorem TendsToLineForm.tendsto_coeff (H : TendsToLineForm φ θ θ₀) (i : Fin e) (r : ℕ) :
    Tendsto (fun k => ((D k).isAssembly.formPolynomial l i (θ k)).coeff r) atTop
      (𝓝 ((A.isAssembly.formPolynomial l i θ₀).coeff r)) :=
  tendsto_coeff_formPolynomial finite_empty (fun z hz _ => H.cover i z hz) r

/-- The differentials on a cover converge when the coefficients do. -/
theorem tendsto_pullForm_cover {i : Fin e}
    (H : ∀ r, Tendsto (fun k => ((D k).isAssembly.formPolynomial l i (θ k)).coeff r) atTop
      (𝓝 ((A.isAssembly.formPolynomial l i θ₀).coeff r))) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun k => pullForm ((D k).cover i) ((θ k : Bool → _) false)
      ⟨chartZero, chartZero_mem_atlas⟩ z) atTop
        (𝓝 (pullForm (A.cover i) ((θ₀ : Bool → _) false) ⟨chartZero, chartZero_mem_atlas⟩ z)) := by
  have h (A : AssembledMap Γ m) (θ : lineForms A.map.curve.node A.map.toFun l) :
      pullForm (A.cover i) ((θ : Bool → _) false) ⟨chartZero, chartZero_mem_atlas⟩ z =
        (∑ r ∈ Finset.range ((l * (Γ.degree i : ℕ)).toNat + 1),
          (A.isAssembly.formPolynomial l i θ).coeff r * z ^ r) / z := by
    rw [(A.isAssembly.formPolynomial_eq_iff θ i).1 rfl z hz, Polynomial.eval_eq_sum_range'
      (Nat.lt_succ_of_le (A.natDegree_formPolynomial_le θ i))]
  simp only [h]
  exact (tendsto_finsetSum _ fun r _ => (H r).mul_const _).div_const z

/-- The residues at the ends of the covers converge. -/
theorem TendsToLineForm.tendsto_endResidue (H : TendsToLineForm φ θ θ₀) (s : Fin e × Bool) :
    Tendsto (fun k => (D k).isAssembly.endResidue l s (θ k)) atTop
      (𝓝 (A.isAssembly.endResidue l s θ₀)) := by
  obtain ⟨i, s⟩ := s
  cases s
  · simpa only [IsAssembly.coeff_zero_formPolynomial] using H.tendsto_coeff i 0
  · obtain hl | hl := lt_or_ge l 0
    · simp only [IsAssembly.endResidue_eq_zero_of_neg _ _ hl, tendsto_const_nhds]
    · have hr : ((l * (Γ.degree i : ℕ)).toNat : ℤ) = l * (Γ.degree i : ℕ) :=
        Int.toNat_of_nonneg (by positivity)
      have h1 := (H.tendsto_coeff i (l * (Γ.degree i : ℕ)).toNat).neg
      simpa only [IsAssembly.coeff_last_formPolynomial _ _ i hr, neg_neg] using h1

/-- **Differentials converge exactly when their coordinates do.** -/
theorem tendsToLineForm_iff
    (hφ : ∀ v, ¬ IsPoint Γ m v → IsNearLimit (A.part v) (fun k => (D k).part v) (φ v)) :
    TendsToLineForm φ θ θ₀ ↔ (∀ v : {v // ¬ IsPoint Γ m v},
      TendsToForm atTop (φ v) (range (specialPoint (A.part v)))
        (fun k => (((D k).isAssembly.formCoordinates l (θ k)).1 v : atlas ℂ _ → ℂ → ℂ))
        ((A.isAssembly.formCoordinates l θ₀).1 v)) ∧
      Tendsto (fun k => ((D k).isAssembly.formCoordinates l (θ k)).2) atTop
        (𝓝 (A.isAssembly.formCoordinates l θ₀).2) := by
  refine ⟨fun H => ⟨fun v => H.curve v v.2, Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun c =>
    H.tendsto_endResidue c.1.1) (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun r =>
      H.tendsto_coeff i (r : ℤ).toNat)⟩,
    fun ⟨hv, hc⟩ => ⟨fun v hv' => hv ⟨v, hv'⟩, fun i z hz => ?_⟩⟩
  have hcross (s t) (hst : IsCrossing Γ m s t) : Tendsto
      (fun k => (D k).isAssembly.endResidue l s (θ k)) atTop (𝓝 (A.isAssembly.endResidue l s θ₀)) :=
    tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hc) ⟨(s, t), hst⟩
  have hend (s : Fin e × Bool) : Tendsto (fun k => (D k).isAssembly.endResidue l s (θ k)) atTop
      (𝓝 (A.isAssembly.endResidue l s θ₀)) := by
    by_cases hs : IsPoint Γ m (slotVertex Γ m (.inl s))
    · by_cases ht : ∃ t, s ≠ t ∧ slotVertex Γ m (.inl s) = slotVertex Γ m (.inl t)
      · obtain ⟨t, hst, hvt⟩ := ht
        obtain h | h := isCrossing_or hst hvt hs
        · exact hcross s t h
        · simpa only [IsAssembly.endResidue_crossing _ _ h] using (hcross t s h).neg
      · have h0 (A : AssembledMap Γ m) (θ : lineForms A.map.curve.node A.map.toFun l) :
            A.isAssembly.endResidue l s θ = 0 := A.isAssembly.endResidue_eq_zero θ fun h =>
          (A.isAssembly.mem_branches_cover.1 h).elim (· hs) ht
        simp only [h0, tendsto_const_nhds]
    · obtain ⟨x, hx, hsx⟩ := exists_getElem?_slots (Γ := Γ) (m := m) (.inl s)
      rw [A.isAssembly.length_slots _ hs] at hx
      have h1 := tendsto_markResidue (hφ _ hs) (tendsToVector_of_tendsToForm (hφ _ hs)
        (finite_range _) (hv ⟨_, hs⟩)) ⟨⟨x, hx⟩, mem_endMarks.2 ⟨s, hsx⟩⟩
      have h2 (A : AssembledMap Γ m) (θ : lineForms A.map.curve.node A.map.toFun l) :
          markResidue _ _ ⟨⟨x, hx⟩, mem_endMarks.2 ⟨s, hsx⟩⟩ (A.isAssembly.vertexForm l hs θ) =
            -A.isAssembly.endResidue l s θ := (hasSimpleResidue_markResidue _ _).unique
        (A.isAssembly.hasSimpleResidue_vertexForm θ hs hsx)
      rw [← neg_neg (A.isAssembly.endResidue l s θ₀), ← h2 A θ₀]
      exact h1.neg.congr fun k => (congrArg Neg.neg (h2 (D k) (θ k))).trans (neg_neg _)
  refine tendsto_pullForm_cover (fun r => ?_) hz
  obtain rfl | h0 := r.eq_zero_or_pos
  · simpa only [IsAssembly.coeff_zero_formPolynomial] using hend (i, false)
  · obtain h1 | h1 | h1 := lt_trichotomy (r : ℤ) (l * (Γ.degree i : ℕ))
    · exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hc) i)
        ⟨(r : ℤ), Finset.mem_Ioo.2 ⟨by exact_mod_cast h0, h1⟩⟩
    · simpa only [IsAssembly.coeff_last_formPolynomial _ _ i h1] using (hend (i, true)).neg
    · simp only [IsAssembly.coeff_formPolynomial_eq_zero _ _ i h1, tendsto_const_nhds]

end GromovWitten.FixedMaps
