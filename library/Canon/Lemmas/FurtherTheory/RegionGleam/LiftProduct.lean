/-
The product of the side values of lifted pairs.
-/
import Canon.Lemmas.FurtherTheory.RegionGleam.EdgeTransition
import Canon.Lemmas.FurtherTheory.RegionGleam.PairProduct
import Canon.Lemmas.HandleCalculus.LineField.TriangleTurning

/-!
# Products of side values

For lifts of the pairs in a sheet chart the product of the two side values is continuous without
zeros, real on the boundary and the product of the normal coordinates over the core.  Short pairs
consist of two different points.

## Main definitions and results

* `FurtherTheory.RegionGleam.liftProduct`: the product.
* `FurtherTheory.RegionGleam.eventually_not_isDiag`: the two points differ.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex

namespace FurtherTheory.RegionGleam

open HandleCalculus HandleCalculus.LineField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- The product of the side coordinates of two lifts at a time. -/
def liftProduct (κ : Fin 3) (a b : (Fin k → ℝ) × ℝ → Fin 4 → ℝ) (s : ℝ) (z : Fin k → ℝ) : ℂ :=
  sideCoord κ 1 (a (z, s)) * sideCoord κ (-1) (b (z, s))

/-- Near a point where pairs are pushes off the sheet their points differ. -/
theorem exists_not_isDiag_near {W X : Set E} {C B : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → E}
    {P : (Fin k → ℝ) → ℝ → Sym2 E} {y : Fin k → ℝ} (h : IsPushOffAt W X C B f P y) :
    ∃ ε > (0 : ℝ), ∀ᶠ z in 𝓝[C] y, ∀ s ∈ Ioc (0 : ℝ) ε, ¬(P z s).IsDiag := by
  obtain ⟨g, N, ε, a, b, ⟨hg, -, -, -, -, hN, -⟩, -, hε, -, -, hs⟩ := h
  refine ⟨ε, hε, mem_of_superset hN fun z hz s hs' => ?_⟩
  obtain ⟨ha, hb, hP, -, -, hbd, hint⟩ := hs z hz s hs'
  rw [hP, Sym2.mk_isDiag_iff]
  intro e
  have hab : a z s = b z s := hg.1 ha hb e
  by_cases hzB : z ∈ B
  · have := (hbd hzB).2.2
    rw [hab] at this
    exact (mul_self_nonneg _).not_gt this
  · exact (hint hzB).2.2 hab

/-- Short pairs over a compact part consist of two different points. -/
theorem eventually_not_isDiag {W X : Set E} {C B : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → E}
    {P : (Fin k → ℝ) → ℝ → Sym2 E} {A : Set (Fin k → ℝ)} (hA : IsCompact A) (hAC : A ⊆ C)
    (hP : ∀ z ∈ A, IsPushOffAt W X C B f P z) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ A, ¬(P z s).IsDiag := by
  refine hA.induction_on (p := fun A' => ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ A', ¬(P z s).IsDiag)
    (Eventually.of_forall fun s z hz => absurd hz (notMem_empty z))
    (fun A' A'' hsub h => h.mono fun s hs z hz => hs z (hsub hz))
    (fun A' A'' h h' => (h.and h').mono fun s hs z hz => hz.elim (hs.1 z) (hs.2 z)) fun z hz => ?_
  obtain ⟨ε, hε, hev⟩ := exists_not_isDiag_near (hP z hz)
  refine ⟨_, mem_of_superset (nhdsWithin_mono z hAC hev) subset_rfl, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hε] with s hs w hw using hw s hs

variable [DecidableEq E] {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E}
  {C : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E} {g : (Fin 4 → ℝ) → E} {κ : Fin 3}
  {O : Set E} {P : (Fin k → ℝ) → ℝ → Sym2 E} {M : Set (Fin k → ℝ)} {ε s : ℝ}
  {a b : (Fin k → ℝ) × ℝ → Fin 4 → ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] in
/-- The product has no zeros. -/
theorem IsSideLift.liftProduct_ne_zero (hl : IsSideLift C f P g κ M ε a b) {z : Fin k → ℝ}
    (hz : z ∈ M) (hs : s ∈ Ioc (0 : ℝ) ε) : liftProduct κ a b s z ≠ 0 :=
  mul_ne_zero (hl.ne z hz s hs).1 (hl.ne z hz s hs).2

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] in
/-- The product is continuous. -/
theorem IsSideLift.continuousOn_liftProduct (hl : IsSideLift C f P g κ M ε a b)
    (hs : s ∈ Ioc (0 : ℝ) ε) : ContinuousOn (liftProduct κ a b s) M := by
  have hm : MapsTo (fun z : Fin k → ℝ => (z, s)) M (M ×ˢ Icc 0 ε) := fun z hz =>
    ⟨hz, hs.1.le, hs.2⟩
  have hc : ContinuousOn (fun z : Fin k → ℝ => (z, s)) M :=
    (continuous_id.prodMk continuous_const).continuousOn
  exact ((continuous_sideCoord κ 1).comp_continuousOn (hl.continuousOn_fst.comp hc hm)).mul
    ((continuous_sideCoord κ (-1)).comp_continuousOn (hl.continuousOn_snd.comp hc hm))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] in
/-- On the boundary the product is real. -/
theorem IsSideLift.liftProduct_im (hl : IsSideLift C f P g κ M ε a b) {z : Fin k → ℝ}
    (hz : z ∈ M) (hzB : z ∈ (C.boundary 2).space) (hs : s ∈ Ioc (0 : ℝ) ε) :
    (liftProduct κ a b s z).im = 0 := by
  obtain ⟨ha, hb⟩ := hl.boundary z hz hzB s hs
  simp [liftProduct, (sideCoord_pos_of_inModel ha (hl.ne z hz s hs).1).2,
    (sideCoord_neg_of_inModel hb (hl.ne z hz s hs).2).2]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] in
/-- The lifts have small coordinates. -/
theorem IsSideLift.mem_cube (hl : IsSideLift C f P g κ M ε a b) {z : Fin k → ℝ} (hz : z ∈ M)
    (hs : s ∈ Icc (0 : ℝ) ε) :
    a (z, s) ∈ Icc (-1 : Fin 4 → ℝ) 1 ∧ b (z, s) ∈ Icc (-1 : Fin 4 → ℝ) 1 := by
  obtain ⟨h1, h2⟩ := hl.norm_le z hz s hs
  constructor <;> rw [← closedBall_zero_one_eq, mem_closedBall_zero_iff] <;> linarith

/-- The side coordinates of the lifts are the side values of the pushed points. -/
theorem IsSideLift.sideValue_lift (hl : IsSideLift C f P g κ M ε a b)
    (hp : IsSidePatch ω X g κ O) {z : Fin k → ℝ} (hz : z ∈ M) (hs : s ∈ Icc (0 : ℝ) ε) (σ : ℝ) :
    sideValue g κ σ (g (a (z, s))) = sideCoord κ σ (a (z, s)) ∧
      sideValue g κ σ (g (b (z, s))) = sideCoord κ σ (b (z, s)) :=
  ⟨by rw [sideValue, hp.coord_apply (hl.mem_cube hz hs).1],
    by rw [sideValue, hp.coord_apply (hl.mem_cube hz hs).2]⟩

/-- Over the core the product is that of the normal coordinates. -/
theorem IsSideLift.liftProduct_eq (hl : IsSideLift C f P g κ M ε a b)
    (hp : IsSidePatch ω X g κ O) {z : Fin k → ℝ} (hz : z ∈ M) (hs : s ∈ Ioc (0 : ℝ) ε)
    (hcore : ∀ e ∈ P z s, e ∈ coreRegion g κ) :
    liftProduct κ a b s z = pairProduct g (P z s) := by
  have he := hl.eq z hz s hs
  rw [he, pairProduct_mk, normalPair, liftProduct, ← (hl.sideValue_lift hp hz ⟨hs.1.le, hs.2⟩ 1).1,
    ← (hl.sideValue_lift hp hz ⟨hs.1.le, hs.2⟩ (-1)).2,
    sideValue_eq_normalCoord (hcore _ (he ▸ Sym2.mem_mk_left _ _)),
    sideValue_eq_normalCoord (hcore _ (he ▸ Sym2.mem_mk_right _ _))]

/-- The turning of the lifts along a segment is the turning of their product. -/
theorem IsSideLift.pairTurn_segment (hl : IsSideLift C f P g κ M ε a b)
    (hp : IsSidePatch ω X g κ O) {v w : Fin k → ℝ} (hseg : segment ℝ v w ⊆ M)
    (hs : s ∈ Ioc (0 : ℝ) ε) {α β : unitInterval → E} (hα : Continuous α) (hβ : Continuous β)
    (hαO : ∀ t, α t ∈ O ∩ W.space) (hβO : ∀ t, β t ∈ O ∩ W.space)
    (hαe : ∀ t : unitInterval, α t = g (a (AffineMap.lineMap v w (t : ℝ), s)))
    (hβe : ∀ t : unitInterval, β t = g (b (AffineMap.lineMap v w (t : ℝ), s))) :
    pairTurn g κ α β = Complex.segTurn (liftProduct κ a b s) v w := by
  have hm : ∀ t : unitInterval, AffineMap.lineMap v w (t : ℝ) ∈ M := fun t =>
    hseg (by rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ t.2)
  have e1 : ∀ t, sideValue g κ 1 (α t) = sideCoord κ 1 (a (AffineMap.lineMap v w (t : ℝ), s)) :=
    fun t => by rw [hαe]; exact (hl.sideValue_lift hp (hm t) ⟨hs.1.le, hs.2⟩ 1).1
  have e2 : ∀ t, sideValue g κ (-1) (β t) =
      sideCoord κ (-1) (b (AffineMap.lineMap v w (t : ℝ), s)) :=
    fun t => by rw [hβe]; exact (hl.sideValue_lift hp (hm t) ⟨hs.1.le, hs.2⟩ (-1)).2
  rw [hp.pairTurn_eq hα hβ hαO hβO (fun t => e1 t ▸ (hl.ne _ (hm t) s hs).1)
    (fun t => e2 t ▸ (hl.ne _ (hm t) s hs).2), Complex.segTurn]
  congr 2
  funext t
  rw [e1, e2, liftProduct]

end FurtherTheory.RegionGleam

end
