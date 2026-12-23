/-
The limit of the terms of the series from the limits of the integrals.
-/
import Canon.Lemmas.Jacobi.NamingOrbits
import Canon.Lemmas.Jacobi.Ring.SumWeight

/-!
# The term of the series in the limit

Suppose that along a family of curves the integral of each named diagram on the circle tends to the
sum, over the turns of its legs and over the ways to see the turned diagram as placed pieces next
to a diagram of one line, of the weights, each divided by the number of the numberings of the
vertices of the parts.  Then the term of the series tends to the closure of the product of the
term of the pieces times the parallels of the term of the diagrams of one line.

## Main definitions

* `Jacobi.ThinRing.pieceTerm`, `Jacobi.ThinRing.macroTerm`: the two factors.
* `Jacobi.ThinRing.placedSum`, `Jacobi.ThinRing.circleSum`: the limit of an integral.

## Main result

* `Jacobi.ThinRing.tendsto_knotConfigurationTerm`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace Jacobi.ThinRing

open TangleDiagram (halfEdgeEquiv)
open TangleSpace Strands StrandResolution Invariance NamingOrbits

variable {n : ℕ}

/-- The class on one interval of a named diagram with the legs in their order, and zero for a
diagram with a component without legs. -/
def lineClass {t s : ℕ} (M : Diagram (Fin t) (Fin s)) :
    TangleSpace ℝ (fun _ : Unit => SiteKind.interval) :=
  open Classical in if h : M.IsLegLinked then of ℝ _ (M.toTangleDiagram h) else 0

theorem card_pieceLine : ∀ Q : List (Piece n),
    Fintype.card (pieceLine Q).V = (Q.map Piece.t).sum ∧
      Fintype.card (pieceLine Q).V + Fintype.card (pieceLine Q).L =
        2 * (Q.map Piece.degree).sum
  | [] => ⟨rfl, rfl⟩
  | P :: Q => by
    obtain ⟨h1, h2⟩ := card_pieceLine Q
    have hV : Fintype.card (pieceLine (P :: Q)).V = P.t + Fintype.card (pieceLine Q).V :=
      Fintype.card_sum.trans (congrArg (· + _) (Fintype.card_fin P.t))
    have hL : Fintype.card (pieceLine (P :: Q)).L = P.s + 1 + Fintype.card (pieceLine Q).L :=
      Fintype.card_sum.trans (congrArg (· + _) (Fintype.card_fin (P.s + 1)))
    have := P.two_mul_degree
    rw [hV, hL, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    omega

theorem isLoopFree_pieceLine : ∀ Q : List (Piece n), (pieceLine Q).graph.IsLoopFree
  | [] => fun h => by rcases h with ⟨v, _⟩ | l <;> exact Empty.elim ‹_›
  | P :: Q => isLoopFree_sum_iff.mpr ⟨P.loopFree, isLoopFree_pieceLine Q⟩

/-- The product of the values of pieces. -/
theorem prod_map_value : ∀ Q : List (Piece n),
    (Q.map Piece.value).prod = ((Q.map fun P => (P.namingCount : ℝ)).prod)⁻¹ •
      (Q.map fun P => of ℝ (fun _ : Fin n => SiteKind.interval) P.diagram).prod
  | [] => by simp
  | P :: Q => by
    rw [List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, List.prod_cons,
      prod_map_value Q, Piece.value, smul_mul_smul_comm, mul_inv]

/-- The product of the numbers of namings of pieces. -/
theorem prod_map_namingCount : ∀ Q : List (Piece n),
    (Q.map fun P => (P.namingCount : ℝ)).prod =
      (Q.map fun P => (P.t.factorial : ℝ)).prod * 6 ^ (Q.map Piece.t).sum
  | [] => by simp
  | P :: Q => by
    rw [List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, List.sum_cons,
      prod_map_namingCount Q, Piece.namingCount, pow_add]
    push_cast
    ring

variable {X : Piece n → Type*} [∀ P, MeasureSpace (X P)]
  {Y : ℕ → ℕ → Type*} [∀ t s, MeasureSpace (Y t s)]
  (g π : ∀ P, X P → ℝ) (a b : ℝ) (key : ∀ t s, Y t s → Fin s → ℝ)
  (F : ∀ t s, Diagram (Fin t) (Fin s) → Y t s → ℝ) (R : ∀ t s, Set (Y t s))
  (o : List (Fin n))

/-- The term of degree `i` of the pieces: lists with their iterated integrals. -/
def pieceTerm (i : ℕ) : TangleSpace ℝ (fun _ : Fin n => SiteKind.interval) :=
  ∑ Q ∈ (finite_pieceLists (n := n) i).toFinset, iterated g π Q a b • (Q.map Piece.value).prod

/-- The term of degree `j` of the diagrams of one line with their integrals. -/
def macroTerm (j : ℕ) : TangleSpace ℝ (fun _ : Unit => SiteKind.interval) :=
  ∑ s ∈ Finset.range (2 * j + 1), (((2 * j - s).factorial * 6 ^ (2 * j - s) : ℕ) : ℝ)⁻¹ •
    ∑ M ∈ loopFree (2 * j - s) s, (∫ y in R (2 * j - s) s, F _ _ M y) • lineClass M

open Classical in
/-- The sum, over the ways to see a named diagram of degree `m` as placed pieces next to a diagram
of one line, of the weights divided by the numbers of the numberings of the vertices. -/
def placedSum (m : ℕ) {t s : ℕ} (D : Diagram (Fin t) (Fin s)) : ℝ :=
  ∑ p ∈ Finset.antidiagonal m, ∑ Q ∈ (finite_pieceLists (n := n) p.1).toFinset,
    ∑ sM ∈ Finset.range (2 * p.2 + 1), ∑ M ∈ loopFree (2 * p.2 - sM) sM,
      if hM : M.IsLegLinked then
        ∑ eV : ((pieceLine Q).stack (M.toTangleDiagram hM)).V ≃ Fin t,
          ∑ f : (M.toTangleDiagram hM).L → Fin n,
            ∑ eL : ((pieceLine Q).stack (M.toTangleDiagram hM)).L ≃ Fin s,
              if assemble Q (M.toTangleDiagram hM) eV eL = D then
                ((Q.map fun P => (P.t.factorial : ℝ)).prod * (2 * p.2 - sM).factorial)⁻¹ *
                  placedWeight g π Q (M.toTangleDiagram hM) (key _ _) (F _ _ M) (R _ _) a b o f eL
              else 0
      else 0

open Classical in
/-- The sum over the turns of the legs. -/
def circleSum (m : ℕ) {t s : ℕ} (D : Diagram (Fin t) (Fin s)) : ℝ :=
  ∑ r : rotations s, placedSum g π a b key F R o m (D.map (halfEdgeEquiv (Equiv.refl _) r.1))

variable {g π key F R o} [∀ P, SigmaFinite (volume : Measure (X P))]
  [∀ t s, SigmaFinite (volume : Measure (Y t s))]

omit [∀ P, SigmaFinite (volume : Measure (X P))]
  [∀ t s, SigmaFinite (volume : Measure (Y t s))] in
/-- An assembled diagram has no small loop. -/
theorem isLoopFree_assemble {t s t' s' : ℕ} (Q : List (Piece n)) {M : Diagram (Fin t') (Fin s')}
    (hM : M.IsLegLinked) (hlf : M.IsLoopFree)
    (eV : ((pieceLine Q).stack (M.toTangleDiagram hM)).V ≃ Fin t)
    (eL : ((pieceLine Q).stack (M.toTangleDiagram hM)).L ≃ Fin s) :
    (assemble Q (M.toTangleDiagram hM) eV eL).IsLoopFree :=
  (isLoopFree_rename_iff eV eL _).mpr (isLoopFree_sum_iff.mpr ⟨isLoopFree_pieceLine Q, hlf⟩)

/-- One way of seeing diagrams as placed pieces next to a diagram of one line, over all numbers of
legs. -/
theorem sum_range_placedWeight [NeZero n] (h : IsDensityFamily g π)
    (hkey : ∀ t s l, Measurable fun y => key t s y l) (hR : ∀ t s, MeasurableSet (R t s))
    (hF : ∀ t s M, Integrable (F t s M)) (hnd : o.Nodup) (hmem : ∀ i, i ∈ o) {m i j sM : ℕ}
    (hij : i + j = m) {Q : List (Piece n)} (hQ : (Q.map Piece.degree).sum = i) (hsM : sM ≤ 2 * j)
    (M : Diagram (Fin (2 * j - sM)) (Fin sM)) (hM : M.IsLegLinked)
    (ℓ : Module.Dual ℝ (ClosedSpace ℝ)) :
    ∑ s ∈ Finset.range (2 * m + 1), (((2 * m - s).factorial * 6 ^ (2 * m - s) : ℕ) : ℝ)⁻¹ *
        ∑ eV : ((pieceLine Q).stack (M.toTangleDiagram hM)).V ≃ Fin (2 * m - s),
          ∑ f : (M.toTangleDiagram hM).L → Fin n,
            ∑ eL : ((pieceLine Q).stack (M.toTangleDiagram hM)).L ≃ Fin s,
              ((Q.map fun P => (P.t.factorial : ℝ)).prod * (2 * j - sM).factorial)⁻¹ *
                placedWeight g π Q (M.toTangleDiagram hM) (key _ _) (F _ _ M) (R _ _) a b o f eL *
                ℓ ((assemble Q (M.toTangleDiagram hM) eV eL).closedClass ℝ) =
      iterated g π Q a b * (((2 * j - sM).factorial * 6 ^ (2 * j - sM) : ℕ) : ℝ)⁻¹ *
        (∫ y in R _ _, F _ _ M y) *
          ℓ (circleJoin ℝ hnd hmem ((Q.map Piece.value).prod *
            parallelStrands ℝ n (lineClass M))) := by
  classical
  set G := (pieceLine Q).stack (M.toTangleDiagram hM)
  obtain ⟨hV, hVL⟩ := card_pieceLine Q
  have hGV : Fintype.card G.V = (Q.map Piece.t).sum + (2 * j - sM) :=
    Fintype.card_sum.trans (congrArg₂ (· + ·) hV (Fintype.card_fin _))
  have hGL : Fintype.card G.L = Fintype.card (pieceLine Q).L + sM :=
    Fintype.card_sum.trans (congrArg (_ + ·) (Fintype.card_fin _))
  rw [hQ, hV] at hVL
  have hs₀ : Fintype.card G.L ∈ Finset.range (2 * m + 1) := Finset.mem_range.mpr (by omega)
  have ht₀ : 2 * m - Fintype.card G.L = Fintype.card G.V := by omega
  rw [Finset.sum_eq_single_of_mem _ hs₀ fun s hs hne => ?_]
  swap
  · have : IsEmpty (G.V ≃ Fin (2 * m - s)) := ⟨fun e => hne (by
      have := Fintype.card_congr e
      rw [Fintype.card_fin] at this
      rw [Finset.mem_range] at hs
      omega)⟩
    simp
  have hinner : ∀ eV : G.V ≃ Fin (2 * m - Fintype.card G.L),
      ∑ f : (M.toTangleDiagram hM).L → Fin n, ∑ eL : G.L ≃ Fin (Fintype.card G.L),
        ((Q.map fun P => (P.t.factorial : ℝ)).prod * (2 * j - sM).factorial)⁻¹ *
          placedWeight g π Q (M.toTangleDiagram hM) (key _ _) (F _ _ M) (R _ _) a b o f eL *
          ℓ ((assemble Q (M.toTangleDiagram hM) eV eL).closedClass ℝ) =
      ((Q.map fun P => (P.t.factorial : ℝ)).prod * (2 * j - sM).factorial)⁻¹ *
        ((iterated g π Q a b * ∫ y in R _ _, F _ _ M y) *
          ℓ (circleJoin ℝ hnd hmem ((Q.map fun P => of ℝ _ P.diagram).prod *
            parallelStrands ℝ n (lineClass M)))) := fun eV => by
    have e := congrArg ℓ (sum_placedWeight_smul (g := g) (π := π) (key := key _ _) (F := F _ _ M)
      (R := R _ _) Q (M.toTangleDiagram hM) a b o h (hkey _ _) (hR _ _) (hF _ _ M) hnd hmem eV rfl)
    simp only [map_sum, map_smul, smul_eq_mul] at e
    rw [lineClass, dif_pos hM, ← e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun eL _ => mul_assoc _ _ _
  rw [Finset.sum_congr rfl fun eV _ => hinner eV, Finset.sum_const, Finset.card_univ,
    Fintype.card_equiv (Fintype.equivFinOfCardEq ht₀.symm), nsmul_eq_mul, prod_map_value,
    smul_mul_assoc, map_smul, map_smul, smul_eq_mul, prod_map_namingCount, ht₀]
  have hprod : (Q.map fun P => (P.t.factorial : ℝ)).prod ≠ 0 := List.prod_ne_zero (by
    simp only [List.mem_map, not_exists, not_and]
    exact fun P _ => by exact_mod_cast P.t.factorial_ne_zero)
  rw [hGV]
  push_cast
  have h1 := Nat.cast_ne_zero (R := ℝ).mpr (Nat.factorial_ne_zero ((Q.map Piece.t).sum + (2 * j - sM)))
  have h2 := Nat.cast_ne_zero (R := ℝ).mpr (Nat.factorial_ne_zero (2 * j - sM))
  rw [pow_add]
  field_simp

variable (g π key F R) in
omit [∀ P, SigmaFinite (volume : Measure (X P))]
  [∀ t s, SigmaFinite (volume : Measure (Y t s))] in
/-- The closure of the product of the two factors in degree `m`. -/
theorem apply_sum_circleJoin (hnd : o.Nodup) (hmem : ∀ i, i ∈ o) (m : ℕ)
    (ℓ : Module.Dual ℝ (ClosedSpace ℝ)) :
    ℓ (∑ p ∈ Finset.antidiagonal m, circleJoin ℝ hnd hmem
        (pieceTerm g π a b p.1 * parallelStrands ℝ n (macroTerm F R p.2))) =
      ∑ p ∈ Finset.antidiagonal m, ∑ Q ∈ (finite_pieceLists (n := n) p.1).toFinset,
        ∑ sM ∈ Finset.range (2 * p.2 + 1), ∑ M ∈ loopFree (2 * p.2 - sM) sM,
          iterated g π Q a b * (((2 * p.2 - sM).factorial * 6 ^ (2 * p.2 - sM) : ℕ) : ℝ)⁻¹ *
            (∫ y in R _ _, F _ _ M y) *
              ℓ (circleJoin ℝ hnd hmem ((Q.map Piece.value).prod *
                parallelStrands ℝ n (lineClass M))) := by
  simp only [pieceTerm, macroTerm, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc,
    mul_smul_comm, Finset.smul_sum, smul_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun sM _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q _ => Finset.sum_congr rfl fun M _ => ?_
  ring

/-- **The limit of the term of the series.**  If the integrals of the named diagrams with a leg in
every component tend to the sums over placed pieces next to diagrams of one line, the term of the
series tends to the closure of the pieces times the parallels of the diagrams of one line. -/
theorem tendsto_knotConfigurationTerm [NeZero n] {ι : Type*} (l : Filter ι)
    (γ : ι → ℝ → EuclideanSpace ℝ (Fin 3)) (h : IsDensityFamily g π)
    (hkey : ∀ t s l, Measurable fun y => key t s y l) (hR : ∀ t s, MeasurableSet (R t s))
    (hF : ∀ t s M, Integrable (F t s M)) (hnd : o.Nodup) (hmem : ∀ i, i ∈ o) (m : ℕ)
    (hlim : ∀ s ∈ Finset.range (2 * m + 1), ∀ D : Diagram (Fin (2 * m - s)) (Fin s),
      D.IsLoopFree → D.IsLegLinked →
        Tendsto (fun x => D.knotConfigurationIntegral (γ x)) l
          (𝓝 (circleSum g π a b key F R o m D)))
    (ℓ : Module.Dual ℝ (ClosedSpace ℝ)) :
    Tendsto (fun x => ℓ (knotConfigurationTerm ℝ (γ x) m)) l
      (𝓝 (ℓ (∑ p ∈ Finset.antidiagonal m, circleJoin ℝ hnd hmem
        (pieceTerm g π a b p.1 * parallelStrands ℝ n (macroTerm F R p.2))))) := by
  classical
  simp only [knotConfigurationTerm, finsum_mem_isLoopFree, map_sum, map_smul, Algebra.algebraMap_self,
    RingHom.id_apply, smul_eq_mul]
  suffices hval : ℓ (∑ p ∈ Finset.antidiagonal m, circleJoin ℝ hnd hmem
      (pieceTerm g π a b p.1 * parallelStrands ℝ n (macroTerm F R p.2))) =
      ∑ s ∈ Finset.range (2 * m + 1), (Diagram.circleNamingCount (2 * m - s) s : ℝ)⁻¹ *
        ∑ D ∈ loopFree (2 * m - s) s, circleSum g π a b key F R o m D * ℓ (D.closedClass ℝ) by
    rw [← map_sum, hval]
    refine tendsto_finsetSum _ fun s hs => Tendsto.const_mul _ (tendsto_finsetSum _ fun D hD => ?_)
    by_cases hl : D.IsLegLinked
    · exact (hlim s hs D (mem_loopFree.mp hD) hl).mul_const _
    · simpa [Diagram.closedClass, hl] using (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℝ)) l _)
  -- the turns of the legs
  have hturn : ∀ s, ∑ D ∈ loopFree (2 * m - s) s,
      circleSum g π a b key F R o m D * ℓ (D.closedClass ℝ) =
      (max 1 s : ℕ) * ∑ D ∈ loopFree (2 * m - s) s,
        placedSum g π a b key F R o m D * ℓ (D.closedClass ℝ) := by
    intro s
    simp only [circleSum, Finset.sum_mul]
    rw [Finset.sum_comm, ← card_rotations s, Nat.card_eq_fintype_card, ← nsmul_eq_mul,
      ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hcls : ∀ D : Diagram (Fin (2 * m - s)) (Fin s),
        (D.map (halfEdgeEquiv (Equiv.refl _) r.1)).closedClass ℝ = D.closedClass ℝ :=
      closedClass_rename ℝ r.2
    refine Finset.sum_bij' (fun D _ => D.map (halfEdgeEquiv (Equiv.refl _) r.1))
      (fun D _ => D.map (halfEdgeEquiv (Equiv.refl _) r.1.symm))
      (fun D hD => ?_) (fun D hD => ?_) (fun D _ => ?_) (fun D _ => ?_) fun D _ => ?_
    · exact mem_loopFree.mpr ((isLoopFree_rename_iff _ _ _).mpr (mem_loopFree.mp hD))
    · exact mem_loopFree.mpr ((isLoopFree_rename_iff _ _ _).mpr (mem_loopFree.mp hD))
    · rw [Diagram.map_map, ← Diagram.map_refl D]
      congr 1
      ext x; rcases x with ⟨v, i⟩ | l <;> simp
    · rw [Diagram.map_map, ← Diagram.map_refl D]
      congr 1
      ext x; rcases x with ⟨v, i⟩ | l <;> simp
    · rw [hcls]
  rw [apply_sum_circleJoin]
  have hcount : ∀ s, ((max 1 s : ℕ) : ℝ) *
      (Diagram.circleNamingCount (2 * m - s) s : ℝ)⁻¹ =
        (((2 * m - s).factorial * 6 ^ (2 * m - s) : ℕ) : ℝ)⁻¹ := fun s => by
    have : ((max 1 s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Diagram.circleNamingCount]
    push_cast
    field_simp
  -- one diagram for each way of assembling it
  have hplaced : ∀ s, (Diagram.circleNamingCount (2 * m - s) s : ℝ)⁻¹ *
      ∑ D ∈ loopFree (2 * m - s) s, circleSum g π a b key F R o m D * ℓ (D.closedClass ℝ) =
      ∑ p ∈ Finset.antidiagonal m, ∑ Q ∈ (finite_pieceLists (n := n) p.1).toFinset,
        ∑ sM ∈ Finset.range (2 * p.2 + 1), ∑ M ∈ loopFree (2 * p.2 - sM) sM,
          if hM : M.IsLegLinked then
            (((2 * m - s).factorial * 6 ^ (2 * m - s) : ℕ) : ℝ)⁻¹ *
              ∑ eV : ((pieceLine Q).stack (M.toTangleDiagram hM)).V ≃ Fin (2 * m - s),
                ∑ f : (M.toTangleDiagram hM).L → Fin n,
                  ∑ eL : ((pieceLine Q).stack (M.toTangleDiagram hM)).L ≃ Fin s,
                    ((Q.map fun P => (P.t.factorial : ℝ)).prod * (2 * p.2 - sM).factorial)⁻¹ *
                      placedWeight g π Q (M.toTangleDiagram hM) (key _ _) (F _ _ M) (R _ _) a b o
                        f eL *
                      ℓ ((assemble Q (M.toTangleDiagram hM) eV eL).closedClass ℝ)
          else 0 := by
    intro s
    rw [hturn, ← mul_assoc, mul_comm ((Diagram.circleNamingCount _ _ : ℝ)⁻¹), hcount]
    simp only [placedSum, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun sM _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun M hMlf => ?_
    by_cases hM : M.IsLegLinked
    · simp only [dif_pos hM, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun eV _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun eL _ => ?_
      simp only [ite_mul, zero_mul]
      rw [Finset.sum_ite_eq, if_pos (mem_loopFree.mpr
        (isLoopFree_assemble Q hM (mem_loopFree.mp hMlf) eV eL))]
    · simp only [dif_neg hM, zero_mul, Finset.sum_const_zero, mul_zero]
  rw [Finset.sum_congr rfl fun s _ => hplaced s]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun sM hsM => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ => ?_
  by_cases hM : M.IsLegLinked
  · simp only [dif_pos hM]
    exact (sum_range_placedWeight a b h hkey hR hF hnd hmem (Finset.mem_antidiagonal.mp hp)
      (by simpa using hQ) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hsM)) M hM ℓ).symm
  · simp only [dif_neg hM, Finset.sum_const_zero, lineClass, map_zero, mul_zero]

end Jacobi.ThinRing

end
