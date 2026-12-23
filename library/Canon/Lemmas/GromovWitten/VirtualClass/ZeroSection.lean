/-
The zero vectors of the chart of a numbered graph belong to the fixed maps.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.GluingMap
import Canon.Lemmas.GromovWitten.VirtualClass.ChartGroup
import Canon.Lemmas.GromovWitten.VirtualClass.PolarJoinExists
import Canon.Lemmas.GromovWitten.VirtualClass.SphereVertexIso
import Canon.Lemmas.GromovWitten.VirtualClass.VertexModelReindex
import Canon.Lemmas.GromovWitten.VirtualClass.VertexPart

/-!
# The zero section of the chart of a graph

The polar map of the zero vector at a vertex is the part of a fixed map.  So the stable maps of the
zero vectors of the chart are the fixed maps of the graph.

## Main results

* `GromovWitten.FixedMaps.IsAssembly.isChartMap`: fixed maps are the stable maps of zero vectors.
* `GromovWitten.FixedMaps.IsChartMap.toModuli_eq_glueMap`: the zero section of the chart.
-/

open Function Set Topology OnePoint StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane Polynomial
open scoped Manifold Nat

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

/-- The function of the zero vector is zero. -/
theorem isVertexFunction_zero {g n m : ℕ} {μ k : Fin n → ℕ} (hm : 0 < m) (hk : ∀ i, k i * μ i = m)
    (C : StableNodalCurve g n) (z : Fin n → C.carrier → ℂ) :
    IsVertexFunction (μ := μ) C z 0 0 fun _ => 0 := by
  have hd (t : ℂ) : dilatePolar k t (0 : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)) = 0 :=
    funext fun i => Prod.ext (mul_zero _) (funext fun _ => mul_zero _)
  have h0 (i y) : polarParts (μ := μ) 0 z i y = 0 := by
    rw [← hd 0, polarParts_dilatePolar hk, zero_pow hm.ne', zero_mul]
  refine ⟨⟨fun y _ => mdifferentiableAt_const, fun _ => rfl, fun i => ?_⟩, ?_⟩
  · simp only [h0, sub_zero]
    exact mdifferentiableAt_const
  · have h1 := congrArg Multiset.sum (polarBranch_dilatePolar (C := C) hk
      (x := (0 : ∀ i, ℂ × (Fin (μ i - 1) → ℂ))) two_ne_zero fun _ => 0)
    rw [hd, mul_zero, Multiset.sum_map_mul_left (f := fun x => x), Multiset.map_id', eq_comm,
      mul_left_eq_self₀] at h1
    rw [mul_zero]
    exact h1.resolve_left (by exact_mod_cast (Nat.one_lt_two_pow hm.ne').ne')

namespace FixedMaps

variable {g d a b e m : ℕ} {Γ : FixedGraph g d 0 a b e} {v : Fin a ⊕ Fin b}
  {C : StableNodalCurve (Γ.genus v) (numPoints Γ ![] v)}

/-- The part at the end of one cover. -/
theorem exists_isVertexPart_of_length_eq_one (h : IsPoint Γ ![] v)
    (h1 : (slots Γ ![] v).length = 1) {hg hn k hr} (hm : 0 < m)
    (hk : k * (fun i : Fin 1 => placeDegree Γ v i) 0 = m) : ∃ P t i s,
      ((VertexModel.cover (g := Γ.genus v) (n := numPoints Γ ![] v) (r := branchNumber Γ v)
        (μ := fun i => placeDegree Γ v i) hg hn hm hk hr).reindex (finCongr h1) fun _ => rfl).IsMap
          (.mk (C := C) 0) P t ∧ IsVertexPart v C P t i s := by
  obtain ⟨P, t, j, hP⟩ := exists_isPointMap (μ := fun i : Fin 1 => placeDegree Γ v i)
    (natDegree_centredPolynomial 0) (placeDegree_pos 0)
  obtain ⟨P, rfl⟩ := PolarMap.exists_relabel_eq (σ := finCongr h1)
    (μ' := fun i : Fin (slots Γ ![] v).length => placeDegree Γ v i) (fun _ => rfl) P
  refine ⟨P, t ∘ finCongr h1, fun _ => j ∞, fun _ => j, ⟨j, hP⟩, absurd h,
    fun k => ⟨hP.mdifferentiable, hP.isOpenEmbedding, fun z => ?_⟩, ⟨?_, fun y => ?_⟩, fun z => ?_,
    fun k => ?_, fun k => ?_⟩
  · obtain rfl : k = ⟨0, by omega⟩ := Fin.ext (by omega)
    induction z using OnePoint.rec with
    | infty => exact (P.toFun_eq_infty_iff _).2 ⟨_, hP.mark⟩
    | coe z =>
      refine (hP.toFun_apply z).trans ?_
      rw [centredPolynomial_zero, eval_pow, eval_X]
      rfl
  · rintro (⟨x, hx⟩ | ⟨k, z⟩) (⟨y, hy⟩ | ⟨l, w⟩) hxy
    exacts [absurd h hx, absurd h hx, absurd h hy, congrArg Sum.inr
      (Prod.ext (Fin.ext (by omega)) (hP.bijective.1 hxy))]
  · obtain ⟨z, hz⟩ := hP.bijective.2 y
    exact ⟨.inr (⟨0, by omega⟩, z), hz⟩
  · refine iff_of_false ?_ ?_
    · rintro ⟨q, -⟩
      exact (hP.nodes ▸ q : Fin 0).elim0
    · rintro (⟨hv, -⟩ | ⟨-, -, hv, -⟩ | ⟨k, l, hkl, -⟩)
      exacts [hv h, hv h, hkl (Fin.ext (by omega))]
  · obtain rfl : k = ⟨0, by omega⟩ := Fin.ext (by omega)
    exact hP.mark
  · obtain rfl : k = ⟨0, by omega⟩ := Fin.ext (by omega)
    exact hP.vector

/-- The part at a node between two covers. -/
theorem exists_isVertexPart_of_length_eq_two (h : IsPoint Γ ![] v)
    (h2 : (slots Γ ![] v).length = 2) {hg hn k l hr} (hm : 0 < m)
    (hk : k * (fun i : Fin 2 => placeDegree Γ v i) 0 = m)
    (hl : l * (fun i : Fin 2 => placeDegree Γ v i) 1 = m) : ∃ P t i s,
      ((VertexModel.node (g := Γ.genus v) (n := numPoints Γ ![] v) (r := branchNumber Γ v)
        (μ := fun i => placeDegree Γ v i) hg hn hm hk hl hr).reindex (finCongr h2)
          fun _ => rfl).IsMap (.mk (C := C) 0) P t ∧ IsVertexPart v C P t i s := by
  obtain ⟨P, t, j, hP⟩ := exists_isNodeMap (μ := fun i : Fin 2 => placeDegree Γ v i)
    (p := polarPolynomial (placeDegree Γ v 0) 0) (q := polarPolynomial (placeDegree Γ v 1) 0)
    (natDegree_polarPolynomial 0) (natDegree_polarPolynomial 0) (fun _ => placeDegree_pos _)
    (eval_zero_polarPolynomial (placeDegree_pos _) _)
    (eval_zero_polarPolynomial (placeDegree_pos _) _) 0 0
  obtain ⟨P, rfl⟩ := PolarMap.exists_relabel_eq (σ := finCongr h2)
    (μ' := fun i : Fin (slots Γ ![] v).length => placeDegree Γ v i) (fun _ => rfl) P
  refine ⟨P, t ∘ finCongr h2, fun _ => j 0 ∞, fun k => j (finCongr h2 k), ⟨j, hP⟩, absurd h,
    fun k => ⟨hP.mdifferentiable _, hP.isOpenEmbedding _, fun z => ?_⟩, ⟨?_, fun y => ?_⟩,
    fun z => ?_, fun k => hP.mark (finCongr h2 k), fun k => hP.vector (finCongr h2 k)⟩
  · change _ = OnePoint.map (· ^ placeDegree Γ v (finCongr h2 k)) z
    generalize finCongr h2 k = k
    induction z using OnePoint.rec with
    | infty => exact (P.toFun_eq_infty_iff _).2 ⟨_, hP.mark k⟩
    | coe z =>
      obtain rfl | rfl := Fin.exists_fin_two.1 ⟨k, rfl⟩
      · refine (hP.toFun_left z fun h => absurd rfl h).trans ?_
        rw [zero_div, eval_zero_polarPolynomial (placeDegree_pos _), polarPolynomial_zero]
        simp
      · refine (hP.toFun_right z fun h => absurd rfl h).trans ?_
        rw [zero_div, eval_zero_polarPolynomial (placeDegree_pos _), polarPolynomial_zero]
        simp
  · rintro (⟨x, hx⟩ | ⟨k, z⟩) (⟨y, hy⟩ | ⟨l, w⟩) hxy
    · exact absurd h hx
    · exact absurd h hx
    · exact absurd h hy
    · change j (finCongr h2 k) z = j (finCongr h2 l) w at hxy
      obtain rfl : k = l := (finCongr h2).injective <| by
        by_contra hkl
        have h3 (x y) : j 0 x ≠ j 1 y := fun h => ((hP.apply_eq_iff x y).1 h).1 rfl
        generalize finCongr h2 k = k at *
        generalize finCongr h2 l = l at *
        obtain rfl | rfl := Fin.exists_fin_two.1 ⟨k, rfl⟩ <;>
          obtain rfl | rfl := Fin.exists_fin_two.1 ⟨l, rfl⟩
        exacts [hkl rfl, h3 _ _ hxy, h3 _ _ hxy.symm, hkl rfl]
      exact congrArg (fun z => Sum.inr (k, z)) (hP.injective _ hxy)
  · obtain ⟨k, z, hz⟩ := hP.exists_apply_eq y
    exact ⟨.inr ((finCongr h2).symm k, z), hz⟩
  · refine (hP.mem_nodePairs z).trans ⟨fun ⟨_, hz⟩ => .inr (.inr ⟨(finCongr h2).symm 0,
      (finCongr h2).symm 1, (finCongr h2).symm.injective.ne zero_ne_one, h, hz⟩), ?_⟩
    rintro (⟨hv, -⟩ | ⟨-, -, hv, -⟩ | ⟨k, l, hkl, -, rfl⟩)
    · exact absurd h hv
    · exact absurd h hv
    · refine ⟨rfl, ?_⟩
      have h3 := (finCongr h2).injective.ne hkl
      generalize finCongr h2 k = k at *
      generalize finCongr h2 l = l at *
      obtain rfl | rfl := Fin.exists_fin_two.1 ⟨k, rfl⟩ <;>
        obtain rfl | rfl := Fin.exists_fin_two.1 ⟨l, rfl⟩
      exacts [absurd rfl h3, rfl, Sym2.eq_swap, absurd rfl h3]

/-- The part at a vertex with a stable curve. -/
theorem exists_isVertexPart_of_not_isPoint (h : ¬ IsPoint Γ ![] v) {N : ℕ}
    (hn : (slots Γ ![] v).length = numPoints Γ ![] v) {k : Fin (numPoints Γ ![] v) → ℕ}
    {z : ∀ C : StableNodalCurve (Γ.genus v) (numPoints Γ ![] v), Fin _ → C.carrier → ℂ} {hg}
    (hz : IsMarkCoordinates (N + 1) z) {hN}
    (hμ : ∀ i : Fin (numPoints Γ ![] v), 0 < placeDegree Γ v i) (hm : 0 < m)
    (hk : ∀ i, k i * placeDegree Γ v i = m) {hr} : ∃ P t i s,
      ((VertexModel.stable (r := branchNumber Γ v) (μ := fun i => placeDegree Γ v i) hg hz hN hμ hm
        hk hr).reindex (finCongr hn) fun _ => rfl).IsMap (.mk (C := C) 0) P t ∧
          IsVertexPart v C P t i s := by
  have hf := isVertexFunction_zero hm hk C (z C)
  obtain ⟨P, t, i, j, -, -, hP⟩ := exists_isPolarJoin hz hμ hf.isPolarFunction
  obtain ⟨P, rfl⟩ := PolarMap.exists_relabel_eq (σ := finCongr hn)
    (μ' := fun i : Fin (slots Γ ![] v).length => placeDegree Γ v i) (fun _ => rfl) P
  refine ⟨P, t ∘ finCongr hn, i, fun k => j (finCongr hn k), ⟨C, 0, _, i, j, rfl, hf, hP⟩,
    fun _ => ⟨hP.curve.1, hP.curve.2, fun y => hP.apply_curve y fun k hk => absurd rfl hk⟩,
    fun k => ⟨(hP.sphere _ rfl).1, (hP.sphere _ rfl).2, fun z => ?_⟩, ?_, fun z => ?_,
    fun k => hP.mark_sphere (finCongr hn k) rfl, fun k => hP.vector_sphere (finCongr hn k) rfl⟩
  · induction z using OnePoint.rec with
    | infty => exact (P.toFun_eq_infty_iff _).2 ⟨k, hP.mark_sphere (finCongr hn k) rfl⟩
    | coe z =>
      refine (hP.apply_sphere (finCongr hn k) rfl z).trans ?_
      rw [Pi.zero_apply, Prod.snd_zero, polarPolynomial_zero, eval_pow, eval_X, add_zero]
      rfl
  · refine (congrArg Bijective (funext ?_)).mp (hP.bijective.comp
      (Equiv.sumCongr (Equiv.subtypeUnivEquiv fun _ => h) (Equiv.prodCongr ((finCongr hn).trans
        (Equiv.subtypeUnivEquiv fun _ => rfl).symm) (Equiv.refl _))).bijective)
    rintro (p | p) <;> rfl
  · refine (hP.mem_nodePairs z).trans ⟨?_, ?_⟩
    · rintro (hz | ⟨k, -, rfl⟩)
      exacts [.inl ⟨h, hz⟩, .inr (.inl ⟨k, (finCongr hn).symm k, h, rfl, rfl⟩)]
    · rintro (⟨-, hz⟩ | ⟨x, k, -, hx, rfl⟩ | ⟨-, -, -, hv, -⟩)
      · exact .inl hz
      · obtain rfl : x = finCongr hn k := Fin.ext hx
        exact .inr ⟨_, rfl, rfl⟩
      · exact absurd hv h

/-- **The zero vectors belong to the parts of fixed maps.** -/
theorem exists_isVertexPart (hd : 0 < d) (v : Fin a ⊕ Fin b)
    (C : StableNodalCurve (Γ.genus v) (numPoints Γ ![] v)) : ∃ P t i s,
      (graphModel Γ hd v).IsMap ((graphModel Γ hd v).bundle.zeroSection (.mk C)) P t ∧
        IsVertexPart v C P t i s := by
  have hz := isMarkCoordinates_markCoordinates (Γ.genus v) (numPoints Γ ![] v) d !
  rw [graphModel]
  by_cases h : IsPoint Γ ![] v
  · by_cases h1 : (slots Γ ![] v).length = 1
    · obtain ⟨hg, hn, hr, e⟩ := vertexModel_of_length_eq_one hd d.factorial_pos
        (degree_dvd_factorial Γ) hz h h1
      rw [e]
      exact exists_isVertexPart_of_length_eq_one h h1 _ _
    · have h2 : (slots Γ ![] v).length = 2 := by
        have := length_slots_pos (Γ := Γ) (v := v) hd
        rw [IsPoint] at h
        omega
      obtain ⟨hg, hn, hr, e⟩ := vertexModel_of_length_eq_two hd d.factorial_pos
        (degree_dvd_factorial Γ) hz h h2
      rw [e]
      exact exists_isVertexPart_of_length_eq_two h h2 _ _ _
  · obtain ⟨hg, hN, hr, hn, e⟩ := vertexModel_of_not_isPoint hd d.factorial_pos
      (degree_dvd_factorial Γ) hz h
    rw [e]
    exact exists_isVertexPart_of_not_isPoint h hn hz _ _ _

/-- **The zero section.**  The fixed maps are the stable maps of the zero vectors. -/
theorem IsAssembly.isChartMap {hd : 0 < d}
    {C : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ ![] v)} {f : StableMap g 0 d}
    {i : ∀ v, (C v).carrier → f.curve.carrier}
    {j : Fin e → OnePoint ℂ → f.curve.carrier} (hA : IsAssembly (n := 0) Γ ![] C f i j)
    {y : GraphChart Γ hd} (hy : ∀ v, y.1 v = (graphModel Γ hd v).bundle.zeroSection (.mk (C v))) :
    IsChartMap y f := by
  choose P t i' s hP h using fun v => exists_isVertexPart hd v (C v)
  obtain ⟨J, hJ⟩ := hA.exists_isGraphGlued h 2
  exact ⟨P, t, 2, _, J, one_lt_two, fun v => by rw [hy]; exact hP v, fun v => (h v).isRoots 2,
    fun v k => ((h v).vector k).symm, hJ⟩

/-- **The zero section of the chart** is the map of the fixed maps to the space of stable maps. -/
theorem IsChartMap.toModuli_eq_glueMap {hd : 0 < d} {y : GraphChart Γ hd} {f : StableMap g 0 d}
    (h : IsChartMap y f) {x : ∀ v, StableNodalCurve.Moduli (Γ.genus v) (numPoints Γ ![] v)}
    (hy : ∀ v, y.1 v = (graphModel Γ hd v).bundle.zeroSection (x v))
    (hpt : ∀ v, IsPoint Γ (![] : Fin 0 → _) v → ∃ s, slotVertex Γ (![] : Fin 0 → _) (.inl s) = v) :
    f.toModuli = (glueMap hpt x : StableMap.Moduli g 0 d) := by
  obtain ⟨C, rfl⟩ : ∃ C : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ ![] v),
      (fun v => .mk (C v)) = x := ⟨fun v => (x v).out, _root_.funext fun v => Quot.out_eq (x v)⟩
  obtain ⟨f', i, j, hA⟩ := exists_isAssembly (N := numPoints Γ (![] : Fin 0 → _))
    (fun _ hv => (if_neg hv).symm) hpt C
  exact (Quotient.sound ((h.equiv_iff_exists_smul_eq (hA.isChartMap hy)).2 ⟨1, one_smul _ _⟩)).trans
    (glueMap_mk hpt hA).symm

end FixedMaps

end GromovWitten
