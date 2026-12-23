/-
One degree for each label along a move of the middle family.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.CornerDegrees

/-!
# Degrees along a move

Let two families of a move have periodic classes of degree zero at a corner: loops with any turn at
one index and classes with any turns off it.  With gradings of their pairs with a third family,
classes of triangles at the corner from two sources joined by a class of discs then differ in
degree as the gradings.  So where one label means one class of sources, the triangles change the
grading by one number for each label, less the index and twice the multiplicity at the basepoint.

## Main results

* `KnotFloer.SurgeryFormula.exists_hasDiscArcs_loop`: a loop with its turn at one index.
* `KnotFloer.SurgeryFormula.HasArcs.degree_eq_of_loops`: the degrees of two classes.
* `KnotFloer.SurgeryFormula.exists_degree_of_label`: one number for each label.
-/

noncomputable section

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery Manifold3
open scoped Manifold Real

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {p : S} {x x' v v' θ : SymmetricProductSpace S d}

/-- **A loop with its turn at one index**: a periodic class whose index is twice its multiplicity
at `p` and whose domain jumps by `n` across the curve `k₀` of the first family is such a loop. -/
theorem exists_hasDiscArcs_loop (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hbc : Crosses b c)
    (hpb : p ∉ circleSet b) (hpc : p ∉ circleSet c)
    {φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ θ} {f : S → ℤ}
    (hμ : IsMaslovIndex (range ∘ b) (range ∘ c) φ (2 * f p))
    (hf : IsDomain (range ∘ b) (range ∘ c) φ f) {k₀ : Fin d} {n : ℤ}
    (hj : ∀ t, (∀ j, b k₀ (Circle.exp t) ∉ range (c j)) → HasJump f (b k₀) t n) :
    ∃ P Q, HasDiscArcs b c p θ θ P Q 0 ∧ P k₀ = (n : ℝ) * (2 * π) := by
  obtain ⟨g, sb, eb, sc, ec, -, hmult, hB, hC, hsum⟩ := exists_disc_edges hb hc φ
  have heq : ∀ w ∈ offCurves (range ∘ b) (range ∘ c), g w = f w := fun w hw => by
    obtain ⟨h₁, h₂⟩ := notMem_of_mem_offCurves hw
    refine ((hmult w (fun h => (mem_iUnion.1 h).elim h₁) (fun h => (mem_iUnion.1 h).elim h₂)
      _).1 ?_).symm
    exact (hf w hw _).2 rfl
  refine ⟨_, _, ⟨φ, 2 * f p, g, sb, eb, sc, ec, hμ, fun w h₁ h₂ => (hmult w
      (fun h => (mem_iUnion.1 h).elim h₁) (fun h => (mem_iUnion.1 h).elim h₂) _).2 rfl,
    hB, hC, hsum, rfl, rfl, ?_⟩, ?_⟩
  · rw [heq p (by simpa [offCurves, curveUnion, circleSet] using And.intro hpb hpc), sub_self]
  obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 (exp_eq_of_mk_eq hb hB.finish hB.start k₀)
  obtain ⟨t, ht⟩ := exists_free_point hb (n := 1) (b := fun _ => c) (fun _ => hc)
    (fun _ => Duality.crosses_symm hbc) k₀
  have h₃ : HasJump f (b k₀) t (crossCount t (sb k₀) (eb k₀)) := by
    filter_upwards [hB.jump k₀ t (by simpa [circleSet] using ht 0),
      Stab.eventually_sidePoint_mem_offCurves hb hc (ht 0)] with ε hε he
    rw [← heq _ he.1, ← heq _ he.2]
    exact hε
  have hn := h₃.unique (hj t (ht 0))
  rw [hi, DomainDetermines.crossCount_add_int_mul] at hn
  simp only [Pi.sub_apply, hi, ← hn]
  ring

variable {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hd : 2 ≤ d ∨ (d = 1 ∧ g ≤ 1))
  (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
  (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
  (hpa : p ∉ circleSet a) (hpb : p ∉ circleSet b) (hpc : p ∉ circleSet c)
  {M : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → ℤ}
  {M' : ↥(torus (range ∘ a) ∩ torus (range ∘ c)) → ℤ}
  (hM : ∀ x x' (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 x'.1) (μ n : ℤ),
    IsMaslovIndex (range ∘ a) (range ∘ b) φ μ →
      IsClassMultiplicity (range ∘ a) (range ∘ b) p φ n → M x - M x' = μ - 2 * n)
  (hM' : ∀ v v' (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v.1 v'.1) (μ n : ℤ),
    IsMaslovIndex (range ∘ a) (range ∘ c) φ μ →
      IsClassMultiplicity (range ∘ a) (range ∘ c) p φ n → M' v - M' v' = μ - 2 * n)
  {k₀ : Fin d}
  (hloop : ∀ n : ℤ, ∃ P Q, HasDiscArcs b c p θ θ P Q 0 ∧ P k₀ = (n : ℝ) * (2 * π))
  (hper : ∀ N : Fin d → ℤ, N k₀ = 0 → ∃ Q, HasDiscArcs b c p θ θ (turnLengths N) Q 0)

include hS hd ha hb hc hab hbc hac hpa hpb hpc hM hM' hloop hper

/-- **The degrees of two classes at the corner** from joined sources differ as the gradings. -/
theorem HasArcs.degree_eq_of_loops {x x' : ↥(torus (range ∘ a) ∩ torus (range ∘ b))}
    {v v' : ↥(torus (range ∘ a) ∩ torus (range ∘ c))} {Δa Δb Δc Δa' Δb' Δc' : Fin d → ℝ}
    {m m' : ℤ} (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 x'.1)
    (h₁ : HasArcs a b c p x.1 θ v.1 Δa Δb Δc m) (h₂ : HasArcs a b c p x'.1 θ v'.1 Δa' Δb' Δc' m') :
    M' v + m - M x = M' v' + m' - M x' := by
  obtain ⟨μ, n, A, B, hμ, hn, hφ⟩ := exists_hasDiscArcs ha hb hab hpa hpb φ
  -- the middle arcs differ by whole turns
  obtain ⟨_, _, _, _, _, sb, eb, _, _, -, -, -, -, B₁, -, -, -, rfl, -, -⟩ := id h₁
  obtain ⟨_, _, _, _, _, sb', eb', _, _, -, -, -, -, B₂, -, -, -, rfl, -, -⟩ := id h₂
  obtain ⟨_, _, _, _, _, su, eu, -, -, -, B₃, -, -, rfl, -⟩ := id hφ
  choose N hN using fun k => show ∃ N : ℤ,
      (eb k - sb k) - (eb' k - sb' k) - (eu k - su k) = N * (2 * π) from by
    obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 (exp_eq_of_mk_eq hb B₁.finish B₃.finish k)
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (exp_eq_of_mk_eq hb B₂.finish B₃.start k)
    obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (exp_eq_of_mk_eq hb B₁.start B₂.start k)
    exact ⟨i - j - l, by rw [hi, hj, hl]; push_cast; ring⟩
  -- the loop clears the turn at `k₀`
  obtain ⟨P, Q, hπ, hP⟩ := hloop (N k₀)
  have hloop' : ∀ (χ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v'.1 v'.1) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ c) χ μ →
        IsClassMultiplicity (range ∘ a) (range ∘ c) p χ n → μ = 2 * n := fun χ μ n i j => by
    linarith [hM' v' v' χ μ n i j]
  have h₂' := h₂.exists_spliced hS hd ha hb hc hab hbc hac hpa hpb hpc hloop' hφ hπ
  -- classes in the other indices clear the rest
  obtain ⟨_, _, _, st, et, _, _, -, -, B₄, -, -, eP, -, -⟩ := id hπ
  choose N' hN' using fun k => show ∃ N : ℤ, P k = N * (2 * π) from by
    obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 (exp_eq_of_mk_eq hb B₄.finish B₄.start k)
    exact ⟨i, by rw [eP, Pi.sub_apply, hi]; ring⟩
  have hN0 : N k₀ - N' k₀ = 0 := by
    have h := (hN' k₀).symm.trans hP
    simp only [mul_eq_mul_right_iff, Int.cast_inj] at h
    rcases h with h | h
    · omega
    · exact absurd h (by simp [Real.pi_ne_zero])
  obtain ⟨Q', hQ'⟩ := hper (fun k => N k - N' k) hN0
  have key := h₁.spliced ha hb hc hab hbc hac (g := M' v) (g' := M' v') hpa hpb hpc
    (fun χ μ n i j => hM' v v' χ μ n i j) h₂'
    (exists_hasDiscArcs_zero ha hb hab hpa hpb x.2.1 x.2.2) hQ' fun k => by
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, turnLengths, Int.cast_sub]
      linarith [hN k, hN' k]
  have := hM x x' φ μ n hμ hn
  linarith

/-- **One number for each label.**  Where sources of one label are joined by classes of discs,
every class of triangles at the corner changes the grading by the number of the label of its
source, less its index and twice its multiplicity at `p`. -/
theorem exists_degree_of_label {L : Type*}
    {lab : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → L}
    (hjoin : ∀ x x', lab x = lab x' →
      Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 x'.1)) :
    ∃ e : L → ℤ, ∀ x (v : ↥(torus (range ∘ a) ∩ torus (range ∘ c)))
      (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x.1 θ v.1)
      (μ l : ℤ), IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ →
        IsTriangleMultiplicity p ψ l → M' v = M x + e (lab x) + 2 * l - μ := by
  classical
  let Good : L → ℤ → Prop := fun y e =>
    ∃ x, lab x = y ∧ ∃ (v : ↥(torus (range ∘ a) ∩ torus (range ∘ c))) (Δa Δb Δc : Fin d → ℝ)
      (m : ℤ), HasArcs a b c p x.1 θ v.1 Δa Δb Δc m ∧ e = M' v + m - M x
  refine ⟨fun y => if h : ∃ e, Good y e then h.choose else 0, fun x v ψ μ l hμ hl => ?_⟩
  obtain ⟨f, hf⟩ := HS.exists_isTriangleMultiplicities ψ
  obtain ⟨Δa, Δb, Δc, h₁⟩ := exists_arcs_of_class ha hb hc ψ hμ hf hpa hpb hpc
  have off : ∀ {q : Fin d → Circle → S}, p ∉ circleSet q → ∀ k, p ∉ range (q k) :=
    fun h k hk => h (mem_iUnion.2 ⟨k, hk⟩)
  obtain rfl : f p = l := (existsUnique_isTriangleMultiplicity (off hpa) (off hpb) (off hpc)
    ψ).unique (hf p (off hpa) (off hpb) (off hpc)) hl
  have hex : ∃ e, Good (lab x) e := ⟨_, x, rfl, v, Δa, Δb, Δc, _, h₁, rfl⟩
  obtain ⟨x', hx', v', Δa', Δb', Δc', m', h₂, he⟩ := hex.choose_spec
  obtain ⟨φ⟩ := hjoin x x' hx'.symm
  have := h₁.degree_eq_of_loops hS hd ha hb hc hab hbc hac hpa hpb hpc hM hM' hloop hper φ h₂
  simp only [dif_pos hex, he]
  linarith

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
