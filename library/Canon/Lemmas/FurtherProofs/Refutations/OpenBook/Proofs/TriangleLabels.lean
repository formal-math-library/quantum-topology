/-
The index of the triangles of a handle triple and their jumps across the exceptional circle.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.Discs
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.QuadraticIndex
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Classes.Turns
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.TranslatePair
import Canon.Lemmas.FloerTheory.TriangleEdges.FreeLoops
import Canon.Lemmas.FloerTheory.TriangleEdges.Proofs.Admissible
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Jumps
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.TripleRelations

/-!
# The index of triangles and their labels

Let the loops at a generator `x` of the first pair of a handle triple have index `2 n + w j`, for
their multiplicity `n` at the basepoint and their jump `j` across the exceptional circle, and let
the generator `q` of the second pair be torsion.  Then the numbers `μ - 2 n` of two classes of
triangles with the corners `x`, `q` and one third corner differ by `w` times the difference of their
jumps across that circle: the difference of the domains is the sum of the domains of a loop at `q`
without such a jump and of a loop at `x`.

## Main results

* `FurtherProofs.OpenBook.IsHandleTriple.shiftedIndex_eq`: the difference.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerTheory.AbsoluteGrading

noncomputable section

namespace FurtherProofs.OpenBook

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {i₀ : Fin d} {x q v : SymmetricProductSpace S d}

omit [RiemannSurface S] [Nonempty S] in
/-- A function on the regions of the last two families of a triple with one jump on each circle is,
less its value at the basepoint, a triply periodic domain. -/
theorem hasPeriodicBoundary_of_jumps {f : S → ℤ}
    (hf : ∀ p ∉ circleSet b ∪ circleSet c, ∀ᶠ w in 𝓝 p, f w = f p) {nb nc : Fin d → ℤ}
    (hjb : ∀ k t, (∀ j, b k (Circle.exp t) ∉ range (c j)) → HasJump f (b k) t (nb k))
    (hjc : ∀ k t, (∀ j, c k (Circle.exp t) ∉ range (b j)) → HasJump f (c k) t (nc k)) :
    HasPeriodicBoundary a b c z (fun p => f p - f z) 0 nb nc := by
  have hjump {γ : Circle → S} {t : ℝ} {k : ℤ} (h : HasJump f γ t k) :
      HasJump (fun p => f p - f z) γ t k :=
    h.mono fun ε h => (sub_sub_sub_cancel_right _ _ _).trans h
  refine ⟨fun p hp q hq => congrArg (· - f z) (BP.eq_of_mem_connectedComponentIn
    (U' := offTriple a b c) (fun w hw => hf w fun h => hw (h.elim (fun h => Or.inl (Or.inr h))
      Or.inr)) hq), sub_self _, fun i => hasCircleJump_of_forall_hasJump fun t ht => hjump ?_,
    fun i => hasCircleJump_of_forall_hasJump fun t ht => hjump (hjb i t fun j hj =>
      ht (Or.inl (Or.inr (mem_iUnion.2 ⟨j, hj⟩)))),
    fun i => hasCircleJump_of_forall_hasJump fun t ht => hjump (hjc i t fun j hj =>
      ht (Or.inl (Or.inr (mem_iUnion.2 ⟨j, hj⟩))))⟩
  have ev := (tendsto_sidePoint (a i) t).eventually (hf _ fun h => ht (Or.inl h))
  filter_upwards [nhdsWithin_le_nhds ev, nhdsWithin_le_nhds
    ((Continuous.tendsto' (f := fun e : ℝ => -e) (by fun_prop) _ _ neg_zero).eventually ev)]
    with e e₁ e₂
  rw [e₁, e₂, sub_self, Pi.zero_apply]

/-- **The difference of two classes of triangles** with the same corners in the numbers `μ - 2 n`
is a multiple of their difference in the jump across the exceptional circle. -/
theorem IsHandleTriple.shiftedIndex_eq (h : IsHandleTriple a b c z i₀) {P : S → ℤ}
    (hP : IsPeriodicDomain univ (circleSet a) (circleSet b) {z} P)
    (hne : ∃ p ∉ circleSet a ∪ circleSet b, P p ≠ 0)
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hq : q ∈ torus (range ∘ b) ∩ torus (range ∘ c)) {w : ℤ}
    (h0 : HasLoopIndex a b z i₀ w x)
    (ht : ∀ (γ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) q q) (μ n : ℤ),
      IsMaslovIndex (range ∘ b) (range ∘ c) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ b) (range ∘ c) z γ n → μ = 2 * n)
    {ψ ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x q v}
    {R : S → ℤ} {ja jb jc : Fin d → ℤ} (hR : HasPeriodicBoundary a b c z R ja jb jc)
    (hψ : IsTranslatedBy ψ ψ' R) {F F' : ℤ} (hF : HasShiftedIndex z ψ F)
    (hF' : HasShiftedIndex z ψ' F') : F' = F + w * jb i₀ := by
  have hT := h.isPointed
  have hd : 0 < d := i₀.pos
  have := hT.1.compactSpace
  have hz3 : z ∈ offTriple a b c := fun h =>
    h.elim (fun h => h.elim hT.2.1.2.2.2 hT.2.2.1.2.2.2) hT.2.2.2.1.2.2.2
  obtain ⟨hS, ha, hb, hc, hab, hac, hbc, -⟩ := id hT
  have hA := ha.isCurveFamily
  have hB := hb.isCurveFamily
  have hC := hc.isCurveFamily
  -- a loop at the second corner with the jumps across the last family
  obtain ⟨n, hn0, hn⟩ := h.exists_isNullCombination hP hne hR
  obtain ⟨φT, hφT⟩ := FloerTheory.TriangleEdges.exists_loop_of_combination hS
    (show 2 ≤ d ∨ (d = 1 ∧ d ≤ 1) by omega) hB hC hq (p := n) (q := jc) hn
  obtain ⟨fT, hfT⟩ := exists_isDomain φT
  obtain ⟨hjb, hjc⟩ := hφT fT hfT
  have hfb : HasPeriodicBoundary a b c z (fun p => fT p - fT z) 0 n jc :=
    hasPeriodicBoundary_of_jumps (fun p hp => hfT.eventually_eq hB hC hp) hjb hjc
  -- the rest is the domain of a loop at the first corner
  have hP' : HasPeriodicBoundary a b c z (R - fun p => fT p - fT z) ja (jb - n) 0 := by
    simpa [sub_eq_add_neg] using hR.combination 1 (-1) hfb
  obtain ⟨φ₀, f, k₀, hφ₀, hf⟩ := exists_isDomain_of_no_third_jump hT hd hx hP'
  have hmult {p : S} (hp : p ∈ offTriple a b c) :
      (∀ k, p ∉ (range ∘ a) k) ∧ (∀ k, p ∉ (range ∘ b) k) ∧ ∀ k, p ∉ (range ∘ c) k :=
    ⟨fun k h => hp (Or.inl (Or.inl (mem_iUnion.2 ⟨k, h⟩))),
      fun k h => hp (Or.inl (Or.inr (mem_iUnion.2 ⟨k, h⟩))),
      fun k h => hp (Or.inr (mem_iUnion.2 ⟨k, h⟩))⟩
  have hm₀ : ∀ p ∈ offTriple a b c, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a)
      (range ∘ b) p φ₀ (f p) := fun p hp => (hφ₀ p (fun h => hp (Or.inl h)) _).2 rfl
  have hmT : ∀ p ∈ offTriple a b c, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ b)
      (range ∘ c) p φT (fT p) := fun p hp => (hfT p (fun h => hp (h.elim
        (fun h => Or.inl (Or.inr h)) Or.inr)) _).2 rfl
  obtain ⟨μ₀, hμ₀, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hA hB hab.crosses φ₀
  obtain ⟨μT, hμT, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hB hC hbc.crosses φT
  have hT2 := ht φT μT _ hμT (hmT z hz3)
  obtain ⟨θ, hθa, hθc⟩ := HS.exists_angle_notMem_two hA hB hC
    (FloerTheory.GradingAgreement.isTransversePair_comm hab).crosses hbc.crosses i₀
  have hθa' : b i₀ (Circle.exp θ) ∉ circleSet a := fun h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact hθa j hj
  have hθc' : b i₀ (Circle.exp θ) ∉ circleSet c := fun h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact hθc j hj
  have hj : HasJump f (b i₀) θ (jb i₀) := by
    have h1 := Translates.hasJump_of_hasCircleJump (hP'.2.2.2.1 i₀) (θ := θ)
      ((notMem_otherCircles_iff hb.2.1).2 fun h => h.elim hθa' hθc')
    filter_upwards [h1, FloerTheory.TriangleEdges.eventually_sidePoint_notMem hB hA i₀ θ hθa,
      FloerTheory.TriangleEdges.eventually_sidePoint_notMem hB hC i₀ θ hθc] with ε e₁ e₂ e₃
    have hmem {p : S} (hp : ∀ j, (p ∉ range (b j) ∧ p ∉ range (a j)) ∧ p ∉ range (c j)) :
        p ∈ offTriple a b c := by
      rintro ((h | h) | h) <;> obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exacts [(hp j).1.2 hj, (hp j).1.1 hj, (hp j).2 hj]
    rw [hf _ (hmem fun j => ⟨(e₂ j).1, (e₃ j).1.2⟩), hf _ (hmem fun j => ⟨(e₂ j).2, (e₃ j).2.2⟩),
      add_sub_add_right_eq_sub, e₁, Pi.sub_apply, hn0, sub_zero]
  have h2 := h0 φ₀ μ₀ f θ (jb i₀) hμ₀ hφ₀ hθa' hj
  -- two translates by one domain have one index
  obtain ⟨L, -, -, hL⟩ := (hasQuadraticIndex_of_pos (x := x) (y := q) (v := v) hd hT).quadratic ψ
  have hRR : HasIntersectionPairing a b c z R R _ := ⟨_, _, _, _, _, _, hR, hR, rfl⟩
  have e₁ := hL ψ' R _ F F' ⟨_, _, _, hR⟩ hψ hRR hF hF'
  obtain ⟨μ, m, hμ, hm, rfl⟩ := id hF
  have e₂ := hL (spliceFirst φ₀ (spliceSecond φT ψ)) R _ _ (μ₀ + (μT + μ) - 2 * (f z + (fT z + m)))
    ⟨_, _, _, hR⟩ ⟨k₀ + fT z, fun p hp => by
      obtain ⟨hpa, hpb, hpc⟩ := hmult hp
      obtain ⟨m, hm⟩ := exists_isTriangleMultiplicity hpa hpb hpc ψ
      refine ⟨m, hm, ?_⟩
      have := isTriangleMultiplicity_spliceFirst hpa hpb hpc (hm₀ p hp)
        (isTriangleMultiplicity_spliceSecond hpa hpb hpc (hmT p hp) hm)
      rw [hf p hp, Pi.sub_apply] at this
      rwa [show R p - (fT p - fT z) + k₀ + (fT p + m) = m + R p + (k₀ + fT z) by ring] at this⟩
    hRR hF ⟨_, _, Polygon.isTriangleIndex_spliceFirst hA hB hC hab.crosses
      hbc.crosses hac.crosses hμ₀ (Polygon.isTriangleIndex_spliceSecond hA hB hC hab.crosses
        hbc.crosses hac.crosses hμT hμ), by
      obtain ⟨hpa, hpb, hpc⟩ := hmult hz3
      exact isTriangleMultiplicity_spliceFirst hpa hpb hpc (hm₀ z hz3)
        (isTriangleMultiplicity_spliceSecond hpa hpb hpc (hmT z hz3) hm), rfl⟩
  linear_combination e₁ - e₂ + h2 + hT2

/-- **Two classes of triangles with different corners**, compared by classes of discs from the
corners of the first to those of the second and back at the third corner. -/
theorem IsHandleTriple.exists_shiftedIndex_eq (h : IsHandleTriple a b c z i₀) {P : S → ℤ}
    (hP : IsPeriodicDomain univ (circleSet a) (circleSet b) {z} P)
    (hne : ∃ p ∉ circleSet a ∪ circleSet b, P p ≠ 0)
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hq : q ∈ torus (range ∘ b) ∩ torus (range ∘ c)) {w : ℤ}
    (h0 : HasLoopIndex a b z i₀ w x)
    (ht : ∀ (γ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) q q) (μ n : ℤ),
      IsMaslovIndex (range ∘ b) (range ∘ c) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ b) (range ∘ c) z γ n → μ = 2 * n)
    {x' q' v' : SymmetricProductSpace S d}
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x'}
    {τ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) q q'}
    {η : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v' v} {μ₁ μ₂ μ₃ n₁ n₂ n₃ : ℤ}
    (hμ₁ : IsMaslovIndex (range ∘ a) (range ∘ b) φ μ₁)
    (hμ₂ : IsMaslovIndex (range ∘ b) (range ∘ c) τ μ₂)
    (hμ₃ : IsMaslovIndex (range ∘ a) (range ∘ c) η μ₃)
    (hn₁ : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) z φ n₁)
    (hn₂ : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ b) (range ∘ c) z τ n₂)
    (hn₃ : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ c) z η n₃)
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x q v}
    {ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x' q' v'}
    {F F' : ℤ} (hF : HasShiftedIndex z ψ F) (hF' : HasShiftedIndex z ψ' F') :
    ∃ (R : S → ℤ) (ja jb jc : Fin d → ℤ), HasPeriodicBoundary a b c z R ja jb jc ∧
      IsTranslatedBy ψ (spliceFirst φ (spliceSecond τ (spliceThird ψ' η))) R ∧
      μ₁ - 2 * n₁ + (μ₂ - 2 * n₂) + (μ₃ - 2 * n₃) + F' = F + w * jb i₀ := by
  have hT := h.isPointed
  obtain ⟨-, ha, hb, hc, hab, hac, hbc, -⟩ := id hT
  have ha' := ha.isCurveFamily
  have hb' := hb.isCurveFamily
  have hc' := hc.isCurveFamily
  have hza : ∀ k, z ∉ (range ∘ a) k := fun k h => hT.2.1.2.2.2 (mem_iUnion.2 ⟨k, h⟩)
  have hzb : ∀ k, z ∉ (range ∘ b) k := fun k h => hT.2.2.1.2.2.2 (mem_iUnion.2 ⟨k, h⟩)
  have hzc : ∀ k, z ∉ (range ∘ c) k := fun k h => hT.2.2.2.1.2.2.2 (mem_iUnion.2 ⟨k, h⟩)
  obtain ⟨μ, n, hμ, hn, rfl⟩ := hF'
  obtain ⟨R, ⟨ja, jb, jc, hR⟩, hψ⟩ := FloerTheory.NegativeDefinite.exists_isTranslatedBy_of_vertices
    ha' hb' hc' z ψ (spliceFirst φ (spliceSecond τ (spliceThird ψ' η)))
  have key := h.shiftedIndex_eq hP hne hx hq h0 ht hR hψ hF
    ⟨_, _, Polygon.isTriangleIndex_spliceFirst ha' hb' hc' hab.crosses
      hbc.crosses hac.crosses hμ₁ (Polygon.isTriangleIndex_spliceSecond ha' hb' hc' hab.crosses
      hbc.crosses hac.crosses hμ₂ (Polygon.isTriangleIndex_spliceThird ha' hb' hc' hab.crosses
      hbc.crosses hac.crosses hμ hμ₃)), isTriangleMultiplicity_spliceFirst hza hzb hzc hn₁
      (isTriangleMultiplicity_spliceSecond hza hzb hzc hn₂ (isTriangleMultiplicity_spliceThird hza
        hzb hzc hn hn₃)), rfl⟩
  exact ⟨R, ja, jb, jc, hR, hψ, by linear_combination key⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The ends of a class of discs lie on both sets. -/
theorem mem_of_whitneyClass {X : Type*} [TopologicalSpace X] {A B : Set X} {x y : X}
    (φ : WhitneyClass A B x y) : x ∈ A ∩ B ∧ y ∈ A ∩ B := by
  obtain ⟨⟨u, h₁, h₂, h₃, h₄⟩, -⟩ := Quot.exists_rep φ
  have e₁ := h₁ ⟨-Complex.I, by simp⟩ rfl
  have e₂ := h₂ ⟨Complex.I, by simp⟩ rfl
  exact ⟨⟨e₁ ▸ h₃ _ (by simp) (by simp), e₁ ▸ h₄ _ (by simp) (by simp)⟩,
    e₂ ▸ h₃ _ (by simp) (by simp), e₂ ▸ h₄ _ (by simp) (by simp)⟩

/-- **The reversed class** has the opposite index and multiplicities. -/
theorem exists_reversed_class (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    {x y : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) :
    ∃ ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) y x,
      (∀ μ, IsMaslovIndex (range ∘ a) (range ∘ b) φ μ →
        IsMaslovIndex (range ∘ a) (range ∘ b) ψ (-μ)) ∧
      ∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ n,
        IsClassMultiplicity (range ∘ a) (range ∘ b) p φ n →
          IsClassMultiplicity (range ∘ a) (range ∘ b) p ψ (-n) := by
  obtain ⟨ψ, -, -, hf, hμ⟩ := exists_inverse_class ha hb hab hx hy φ
  obtain ⟨f, h⟩ := exists_isDomain φ
  exact ⟨ψ, hμ, fun p hp n hn => (hf f h p hp _).2 (congrArg Neg.neg ((h p hp n).1 hn))⟩

/-- **The constant class** has index and multiplicities zero. -/
theorem exists_constant_class (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    {x : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) :
    ∃ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x,
      IsMaslovIndex (range ∘ a) (range ∘ b) φ 0 ∧ ∀ p ∈ offCurves (range ∘ a) (range ∘ b),
        IsClassMultiplicity (range ∘ a) (range ∘ b) p φ 0 := by
  set φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x :=
    (WhitneyPath.classEquiv hx hx).symm (Path.Homotopic.Quotient.refl _)
  obtain ⟨ψ, hμ, hn⟩ := exists_reversed_class ha hb hab hx hx φ
  obtain ⟨μ, h, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ
  obtain ⟨f, hf⟩ := exists_isDomain φ
  exact ⟨juxtapose φ ψ, (isMaslovIndex_juxtapose ha hb hab hx hx hx h (hμ μ h) 0).2
    (add_neg_cancel μ).symm, fun p hp => add_neg_cancel (f p) ▸ isClassMultiplicity_juxtapose hp
      hx hx hx ((hf p hp _).2 rfl) (hn p hp _ ((hf p hp _).2 rfl))⟩

omit [RiemannSurface S] [Nonempty S] in
/-- The points `p` and `p'` are off the set `K`, and the jump of a function on the regions of its
complement across the closed curve `γ` at the angle `θ` is the difference of its values at `p` and
at `p'`: they lie on the left and on the right of the curve. -/
def AreBeside (K : Set S) (γ : Circle → S) (θ : ℝ) (p p' : S) : Prop :=
  p ∉ K ∧ p' ∉ K ∧ ∀ f : S → ℤ, (∀ x ∈ Kᶜ, ∀ y ∈ connectedComponentIn Kᶜ x, f y = f x) →
    ∀ n, HasJump f γ θ n → f p - f p' = n

omit [RiemannSurface S] [Nonempty S] in
/-- Points beside a curve are beside it for smaller sets. -/
theorem AreBeside.mono {K K' : Set S} {γ : Circle → S} {θ : ℝ} {p p' : S}
    (h : AreBeside K' γ θ p p') (hK : K ⊆ K') : AreBeside K γ θ p p' :=
  ⟨fun hp => h.1 (hK hp), fun hp => h.2.1 (hK hp), fun f hf => h.2.2 f fun x hx y hy =>
    hf x (fun hxK => hx (hK hxK)) y (connectedComponentIn_mono x (compl_subset_compl.2 hK) hy)⟩

/-- **Loops and the points beside the exceptional circle.** -/
theorem HasLoopIndex.eq_add {p p' : S} {w : ℤ} (h : HasLoopIndex a b z i₀ w x)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) {θ : ℝ}
    (hz : z ∈ offCurves (range ∘ a) (range ∘ b)) (hθ : b i₀ (Circle.exp θ) ∉ circleSet a)
    (hpp : AreBeside (circleSet a ∪ circleSet b) (b i₀) θ p p')
    {γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x} {μ n m m' : ℤ}
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ b) γ μ)
    (hn : IsClassMultiplicity (range ∘ a) (range ∘ b) z γ n)
    (hm : IsClassMultiplicity (range ∘ a) (range ∘ b) p γ m)
    (hm' : IsClassMultiplicity (range ∘ a) (range ∘ b) p' γ m') : μ = 2 * n + w * (m - m') := by
  obtain ⟨f, hf, -, ⟨s, t, -, -, hj⟩, hmult⟩ := Surgery.Plus.exists_discDomain ha hb γ
  have hj := hj i₀ θ hθ
  have hmult {q : S} (hq : q ∉ circleSet a ∪ circleSet b) :=
    hmult q (fun h => hq (Or.inl h)) fun h => hq (Or.inr h)
  rw [(hmult hz n).1 hn, (hmult hpp.1 m).1 hm, (hmult hpp.2.1 m').1 hm', hpp.2.2 f hf _ hj]
  exact h γ μ f θ _ hμ (fun q hq => hmult hq) hθ hj

/-- The class `φ` of discs has index less twice its multiplicity at `z` and less `w` times its jump
between `p'` and `p` equal to `k`. -/
def HasLabelledIndex (a b : Fin d → Circle → S) (z p p' : S) (w : ℤ)
    {x x' : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x') (k : ℤ) : Prop :=
  ∃ μ n m m' : ℤ, IsMaslovIndex (range ∘ a) (range ∘ b) φ μ ∧
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) z φ n ∧
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) p φ m ∧
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) p' φ m' ∧
    k = μ - 2 * n - w * (m - m')

/-- **Joined third corners.**  Two classes of triangles of a handle triple with one first and one
second corner have third corners that are joined by discs. -/
theorem IsHandleTriple.nonempty_whitneyClass (h : IsHandleTriple a b c z i₀)
    {v' : SymmetricProductSpace S d}
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x q v)
    (ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x q v') :
    Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v v') := by
  obtain ⟨hS, ha, hb, hc, -⟩ := id h.isPointed
  have hd := i₀.pos
  obtain ⟨⟨t, ht⟩, rfl⟩ := Quot.exists_rep ψ
  obtain ⟨⟨t', ht'⟩, rfl⟩ := Quot.exists_rep ψ'
  obtain ⟨A, B, C, hA, hB, hC, e⟩ := FarFloer.Signs.exists_paths_of_triangle ht
  obtain ⟨A', B', C', hA', hB', hC', e'⟩ := FarFloer.Signs.exists_paths_of_triangle ht'
  obtain ⟨N, hN⟩ := FarFloer.Signs.exists_turns_of_loop hb.isCurveFamily (B.symm.trans B')
    (FarFloer.Signs.mem_trans (FarFloer.Signs.mem_symm hB) hB')
  obtain ⟨μ, ν, hμν⟩ := h.exists_sum_eq N
  refine FloerTheory.NegativeDefinite.nonempty_whitneyClass_of_middle_turns hS (by omega)
    ha.isCurveFamily hb.isCurveFamily hc.isCurveFamily A B C hA hC A' B' C' hA' hC'
    (fun u => by rw [Circle.displacement_homotopic _ e, Circle.displacement_trans])
    (fun u => by rw [Circle.displacement_homotopic _ e', Circle.displacement_trans]) (n := N)
    (μ := μ) (ν := ν) (fun u => ?_) fun u => ?_
  · have := hN u
    rw [Circle.displacement_trans, Circle.displacement_symm] at this
    linarith
  · have := LinearMap.congr_fun hμν (Bruschlinsky.cls u)
    rw [LinearMap.add_apply] at this
    exact (circleSum_cls b hb.isCurveFamily.continuous N u).symm.trans (this.symm.trans
      (congrArg₂ _ (circleSum_cls a ha.isCurveFamily.continuous μ u)
        (circleSum_cls c hc.isCurveFamily.continuous ν u)))

/-- **The index of the triangles through some generators** and one second corner.  Let `A` and `C`
be potentials for the index of discs less `w` times their jump across the exceptional circle.  Then
that number is for all classes of triangles the difference of the potentials at the corners up to
one constant. -/
theorem IsHandleTriple.exists_forall_shiftedIndex_eq (h : IsHandleTriple a b c z i₀) {P : S → ℤ}
    (hP : IsPeriodicDomain univ (circleSet a) (circleSet b) {z} P)
    (hne : ∃ p ∉ circleSet a ∪ circleSet b, P p ≠ 0) {w : ℤ}
    {θ : ℝ} {p p' : S} (hθ : b i₀ (Circle.exp θ) ∉ circleSet a ∪ circleSet c)
    (hpp : AreBeside (offTriple a b c)ᶜ (b i₀) θ p p') {G : Set (SymmetricProductSpace S d)}
    {A C : SymmetricProductSpace S d → ℤ}
    (hG : ∀ x ∈ G, x ∈ torus (range ∘ a) ∩ torus (range ∘ b) ∧ HasLoopIndex a b z i₀ w x)
    (hq : q ∈ torus (range ∘ b) ∩ torus (range ∘ c))
    (ht : ∀ (γ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) q q) (μ n : ℤ),
      IsMaslovIndex (range ∘ b) (range ∘ c) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ b) (range ∘ c) z γ n → μ = 2 * n)
    (hA : ∀ x ∈ G, ∀ x' ∈ G, ∃ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x',
      HasLabelledIndex a b z p p' w φ (A x - A x'))
    (hC : ∀ (v v' : SymmetricProductSpace S d)
      (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v v'),
        HasLabelledIndex a c z p p' w φ (C v - C v')) :
    ∃ κ : ℤ, ∀ x ∈ G, ∀ (v : SymmetricProductSpace S d)
      (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x q v)
        (F m m' : ℤ), HasShiftedIndex z ψ F → IsTriangleMultiplicity p ψ m →
          IsTriangleMultiplicity p' ψ m' → F - w * (m - m') = κ + A x - C v := by
  by_cases hex : ∃ x₀ ∈ G, ∃ v₀, Nonempty
      (TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x₀ q v₀)
  swap
  · exact ⟨0, fun x hx v ψ => (hex ⟨x, hx, v, ⟨ψ⟩⟩).elim⟩
  obtain ⟨x₀, hx₀, v₀, ⟨ψ₀⟩⟩ := hex
  have hT := h.isPointed
  have hz3 : z ∈ offTriple a b c := fun h =>
    h.elim (fun h => h.elim hT.2.1.2.2.2 hT.2.2.1.2.2.2) hT.2.2.2.1.2.2.2
  obtain ⟨-, ha, hb, hc, hab, hac, hbc, -⟩ := id hT
  have ha' := ha.isCurveFamily
  have hb' := hb.isCurveFamily
  have hc' := hc.isCurveFamily
  have hmult {p : S} (hp : p ∈ offTriple a b c) :
      (∀ k, p ∉ (range ∘ a) k) ∧ (∀ k, p ∉ (range ∘ b) k) ∧ ∀ k, p ∉ (range ∘ c) k :=
    ⟨fun k h => hp (Or.inl (Or.inl (mem_iUnion.2 ⟨k, h⟩))),
      fun k h => hp (Or.inl (Or.inr (mem_iUnion.2 ⟨k, h⟩))),
      fun k h => hp (Or.inr (mem_iUnion.2 ⟨k, h⟩))⟩
  have hp3 : p ∈ offTriple a b c := not_not.1 hpp.1
  have hp3' : p' ∈ offTriple a b c := not_not.1 hpp.2.1
  obtain ⟨hza, hzb, hzc⟩ := hmult hz3
  obtain ⟨hpa, hpb, hpc⟩ := hmult hp3
  obtain ⟨hpa', hpb', hpc'⟩ := hmult hp3'
  obtain ⟨ι, hι, hι₀⟩ := exists_constant_class hb' hc' hbc.crosses hq
  have hι₀ {p : S} (hp : p ∈ offTriple a b c) : IsClassMultiplicity (range ∘ b) (range ∘ c) p ι 0 :=
    hι₀ p fun h => hp (h.elim (fun h => Or.inl (Or.inr h)) Or.inr)
  obtain ⟨μ₀, hμ₀, -⟩ := Polygon.existsUnique_isTriangleIndex ha' hb' hc' hab.crosses hbc.crosses
    hac.crosses ψ₀
  obtain ⟨n₀, hn₀⟩ := exists_isTriangleMultiplicity hza hzb hzc ψ₀
  obtain ⟨m₀, hm₀⟩ := exists_isTriangleMultiplicity hpa hpb hpc ψ₀
  obtain ⟨m₀', hm₀'⟩ := exists_isTriangleMultiplicity hpa' hpb' hpc' ψ₀
  refine ⟨μ₀ - 2 * n₀ - w * (m₀ - m₀') - A x₀ + C v₀, fun x hx v ψ F m m' hF hm hm' => ?_⟩
  obtain ⟨φ, μ₁, n₁, k₁, k₁', hμ₁, hn₁, hk₁, hk₁', e₁⟩ := hA x₀ hx₀ x hx
  obtain ⟨η⟩ := h.nonempty_whitneyClass (spliceFirst φ ψ) ψ₀
  obtain ⟨μ₂, n₂, k₂, k₂', hμ₂, hn₂, hk₂, hk₂', e₂⟩ := hC v v₀ η
  obtain ⟨R, ja, jb, jc, hR, hψ, key⟩ := h.exists_shiftedIndex_eq hP hne (hG x₀ hx₀).1 hq
    (hG x₀ hx₀).2 ht hμ₁ hι hμ₂ hn₁ (hι₀ hz3) hn₂ ⟨μ₀, n₀, hμ₀, hn₀, rfl⟩ hF
  have hjump : R p - R p' = jb i₀ := by
    refine hpp.2.2 R ?_ _ (Translates.hasJump_of_hasCircleJump (hR.2.2.2.1 i₀)
      ((notMem_otherCircles_iff hb.2.1).2 hθ))
    rw [compl_compl]
    exact hR.1
  obtain ⟨k, hk⟩ := hψ
  obtain ⟨r, hr, hr₁⟩ := hk p hp3
  obtain ⟨r', hr', hr₁'⟩ := hk p' hp3'
  have u₀ := (existsUnique_isTriangleMultiplicity hpa hpb hpc ψ₀).unique hr hm₀
  have u₀' := (existsUnique_isTriangleMultiplicity hpa' hpb' hpc' ψ₀).unique hr' hm₀'
  have u₁ := (existsUnique_isTriangleMultiplicity hpa hpb hpc _).unique hr₁
    (isTriangleMultiplicity_spliceFirst hpa hpb hpc hk₁ (isTriangleMultiplicity_spliceSecond hpa hpb
      hpc (hι₀ hp3) (isTriangleMultiplicity_spliceThird hpa hpb hpc hm hk₂)))
  have u₁' := (existsUnique_isTriangleMultiplicity hpa' hpb' hpc' _).unique hr₁'
    (isTriangleMultiplicity_spliceFirst hpa' hpb' hpc' hk₁' (isTriangleMultiplicity_spliceSecond
      hpa' hpb' hpc' (hι₀ hp3') (isTriangleMultiplicity_spliceThird hpa' hpb' hpc' hm' hk₂')))
  linear_combination key + e₁ + e₂ + w * (u₁ - u₁' - u₀ + u₀' - hjump)

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
