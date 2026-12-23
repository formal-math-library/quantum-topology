/-
The limit of triangles whose necks become long.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Gaps
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Taming
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Bubbling
import Canon.Lemmas.FloerAnalysis.TRI.FamilyInterpolation

/-!
# Breaking of triangles with a long neck

Let `u n` be triangles of bounded multiplicities of the family `F` with the strip `S` inserted at
its top vertex, for necks whose lengths tend to infinity.  A subsequence converges off points of
concentration to a triangle of `F`, and has windows at the three vertices with discs: of the path of
`F` at the first two vertices, and of translates of `S`, the two paths included, at the top vertex.

## Main results

* `FloerAnalysis.MultiAnalyticData.isStripFamily_of_isPathJoining`: joinings are strip families.
* `FloerAnalysis.MultiAnalyticData.exists_neckBreaking`: the limit.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

open Continuation (IsPathJoining translates)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {Jij Jjl J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {F : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {S : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T₀ T' : ℝ}

/-- A joining of two paths by paths of the data is a family over the strip between them. -/
theorem isStripFamily_of_isPathJoining (hil : i ≠ l) (hS : IsPathJoining S J J' T')
    (hSp : ∀ t, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (S t)) :
    IsStripFamily (range ∘ D.curve i) (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric univ
      J J' T' fun s t => S t s :=
  ⟨hS.isAlmostComplexFamily, fun s hs t =>
    ⟨⟨⟨(Δ.pairData i l hil).isData, isNearlySymmetricPathFor_const (hSp t) hs⟩, mem_univ _⟩,
      fun ht => congrFun (hS.eq_bot t ht.le) s, fun ht => congrFun (hS.eq_top t ht.le) s⟩⟩

/-- **The limit of triangles with long necks.**  A subsequence converges off points of concentration
to a triangle of the family without the strip and has windows at the three vertices. -/
theorem exists_neckBreaking (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hJij : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jij)
    (hJjl : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jjl)
    (hF : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jij Jjl J T₀ F) (hT₀ : 1 ≤ T₀)
    (hS : IsPathJoining S J J' T')
    (hSp : ∀ t, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (S t))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {κ : Type*} [Finite κ] (h : κ → C(SymmetricProductSpace D.Surface D.d, Circle))
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {ψ : ℕ → D.TriClass x y v}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {T : ℕ → ℝ}
    (hT : Tendsto T atTop atTop) (hTT₀ : ∀ n, T₀ < T n) (hTT' : ∀ n, T' < T n)
    (hu : ∀ n, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ)
      (insertTop (T n) F fun s t => S t s) (ψ n)) {M : ℕ}
    (hM : ∀ n, ∀ z ∈ Δ.marked, ∀ m, IsTriangleMultiplicity z (ψ n) m → m ≤ (M : ℤ)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (φ : ℕ → ℕ) (x' : D.Generator i j) (y' : D.Generator j l) (v' : D.Generator i l)
      (c₀ : D.TriClass x' y' v')
      (U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) (B₀ : Set (ℝ × ℝ)),
      StrictMono φ ∧ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F c₀ ∧
      Δ.IsBubbledCore (range D.w) e (fun n => u (φ n)) U B₀ ∧
      Nonempty (Δ.NeckWindows h e 1 (-1) (fun _ => Jij) Jij Jij (fun _ => ((0 : ℝ) : EReal))
        (fun n => u (φ n)) x x' δ) ∧
      Nonempty (Δ.NeckWindows h e (-I) (-1) (fun _ => Jjl) Jjl Jjl (fun _ => ((0 : ℝ) : EReal))
        (fun n => u (φ n)) y y' δ) ∧
      Nonempty (Δ.NeckWindows h e 1 1 S J J' (fun n => ((-(2 * T (φ n)) : ℝ) : EReal))
        (fun n => u (φ n)) v' v δ) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  have hJ' : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J' :=
    hS.eq_top T' le_rfl ▸ hSp T'
  have hL := Δ.isStripFamily_of_isPathJoining hil hS hSp
  have hK := fun n => hF.insertTop hL hT₀ (hTT₀ n) (hTT' n)
  have hsol := fun n => Δ.isStripSolution_triangle (hK n) (hu n)
    (Δ.triangle_regularity hij hjl hil hJij hJjl hJ' (hK n) (hu n)).1
  -- the values of the families
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t < -T', S t s = J s := fun s _ t ht =>
    congrFun (hS.eq_bot t ht.le) s
  have hpt : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (0 : ℝ) 1 → p ∈ triangleStrip := fun p hp =>
    ⟨⟨Ioo_subset_Icc_self hp, mem_univ _⟩, fun h0 => hp.1.ne' (congrArg Prod.fst h0)⟩
  have hlow : ∀ n (p : ℝ × ℝ), p.1 ∈ Ioo (0 : ℝ) 1 → p.2 < 2 * T n - T' →
      insertTop (T n) F (fun s t => S t s) (discChart 1 (p.1 + p.2 * I)) =
        F (discChart 1 (p.1 + p.2 * I)) := fun n p hp ht => by
    rw [discChart, one_mul]
    exact insertTop_eq_left hF.2.2.2.2 hb (hTT₀ n).le (trianglePoint_mem (hpt p hp))
      (by rwa [← trianglePoint, stripTime_trianglePoint (hpt p hp).1])
  have hmid : ∀ n (p : ℝ × ℝ), p.1 ∈ Icc (0 : ℝ) 1 → p.2 < -T₀ →
      insertTop (T n) F (fun s t => S t s) (discChart (-I) (p.1 + p.2 * I)) =
        F (discChart (-I) (p.1 + p.2 * I)) := fun n p hp ht => by
    have hw := re_coord_mem (p := p) ⟨hp, mem_univ _⟩
    have hz : discChart (-I) (p.1 + p.2 * I) ∈ puncturedTriangle :=
      ⟨mem_closedBall_zero_iff.2 (norm_discChart_le (by simp) hw),
        discChart_notMem_vertices hw (by rw [im_coord]; linarith)⟩
    refine insertTop_eq_left hF.2.2.2.2 hb (hTT₀ n).le hz
      ((stripTime_le_of_mem_incomingEnd hT₀ hz ?_).trans_lt (by linarith [hTT₀ n, hTT' n]))
    rw [show I * discChart (-I) (p.1 + p.2 * I) = stripMap (p.1 + p.2 * I) by
      rw [discChart]; linear_combination -stripMap ((p.1 : ℂ) + p.2 * I) * I_mul_I]
    exact stripMap_mem_incomingEnd hw (by rwa [im_coord])
  have htop : ∀ n (p : ℝ × ℝ), p.1 ∈ Ioo (0 : ℝ) 1 → T₀ < p.2 →
      insertTop (T n) F (fun s t => S t s) (discChart 1 (p.1 + p.2 * I)) =
        translates S J J' ((-(2 * T n) : ℝ) : EReal) p := fun n p hp ht => by
    have hp' := hpt p hp
    rw [discChart, one_mul]
    refine (insertTop_eq_right hF.2.2.2.2 hb (hTT' n) (trianglePoint_mem hp')
      (by rwa [stripTime_trianglePoint hp'.1])).trans ?_
    rw [stripTime_trianglePoint hp'.1, IsTriangleEnd.stripCoordinate_trianglePoint hp'.1,
      sub_eq_add_neg]
    rfl
  -- bounds
  obtain ⟨CE, hCE⟩ := Δ.exists_energy_le_insertTop hij hjl hil hJij hJjl hJ' hF hL hT₀ G
  obtain ⟨C, hC⟩ := exists_forall_dirichletIntegral_cornerForm_le G (he i j hij).contMDiff
  set A : ℝ := ((C * (CE * M) : ℝ≥0) : ℝ)
  have hA : ∀ (r : Circle) n, dirichletIntegral (e ∘ cornerForm (r : ℂ) (diskExtension (u n)))
      univ ≤ ENNReal.ofReal A := fun r n => by
    obtain ⟨-, -, hsm, -⟩ := hu n
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]
    refine (hC r (u n) hsm).trans ?_
    gcongr
    exact hCE (T n) (hTT₀ n) (hTT' n) x y v (ψ n) (u n) (hu n) M (hM n)
  have hA₁ : ∀ n, dirichletIntegral (e ∘ cornerForm 1 (diskExtension (u n))) univ ≤
      ENNReal.ofReal A := fun n => by simpa using hA 1 n
  have hA₂ : ∀ n, dirichletIntegral (e ∘ cornerForm (-I) (diskExtension (u n))) univ ≤
      ENNReal.ofReal A := fun n => hA circleNegI n
  obtain ⟨Ct, hCt, hgood⟩ :=
    Δ.exists_taming_cornerForm_insertTop hij hjl hil hJij hJjl hJ' hF hL hT₀
  -- the core
  obtain ⟨ε, hε, -, hε1, hεc⟩ := exists_regions_of_core (T₀ + 1) one_pos
  have hopen : ∀ c : ℝ, IsOpen {p : ℝ × ℝ | p.2 < c} := fun c =>
    isOpen_lt continuous_snd continuous_const
  obtain ⟨φ, x', y', v', c₀, U, q, B₁, B₂, B₃, hφ, hU, hP₁, hP₂, hP₃, hcore⟩ :=
    Δ.exists_bubbled_core hij hjl hil hF he (u := u) (E₁ := fun n => {p | p.2 < 2 * T n - T'})
      (E₂ := fun _ => {p | p.2 < -T₀})
      (fun n => ⟨((hsol n).1.mono (isOpen_upperDomain.inter (hopen _)) inter_subset_left)
          |>.congr_structure fun p hp => (hlow n p hp.2.1 hp.1.2).symm,
        ((hsol n).2.1.mono (isOpen_lowerDomain.inter (hopen _)) inter_subset_left)
          |>.congr_structure fun p hp => (hlow n p hp.2.1 hp.1.2).symm,
        ((hsol n).2.2.mono (isOpen_cornerDomain.inter (hopen _)) inter_subset_left)
          |>.congr_structure fun p hp => (hmid n p (Ioo_subset_Icc_self hp.2.1) hp.1.2).symm⟩)
      (fun z _ _ => ⟨1, one_pos, by
        filter_upwards [hT.eventually_gt_atTop ((z.2 + 1 + T') / 2)] with n hn p hp
        have := (abs_le.1 ((le_max_right _ _).trans (mem_closedBall.1 hp))).2
        show p.2 < 2 * T n - T'
        linarith⟩)
      (fun z _ hz => ⟨1 / 2, one_half_pos, Eventually.of_forall fun n p hp => by
        have := (abs_le.1 ((le_max_right _ _).trans (mem_closedBall.1 hp))).2
        show p.2 < -T₀
        linarith⟩)
      hA₁ hA₂ hCt (fun n r hr => hgood (T n) (hTT₀ n) (hTT' n) (hu n)
        (by rcases hr with rfl | rfl <;> simp)) (add_pos (zero_lt_one.trans_le hT₀) zero_lt_one) hε
            hε1 hεc
  -- how far out the ends begin
  obtain ⟨M₁, hM₁⟩ := exists_forall_abs_snd_lt (hP₁.finite.union (hP₂.finite.union hP₃.finite))
  set R : ℝ := T₀ + |M₁| + 3
  have hR₁ : T₀ + 1 < R ∧ M₁ < R ∧ ε < R := by
    have := le_abs_self M₁
    have := abs_nonneg M₁
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hball : ∀ {a b : ℝ × ℝ}, b ∈ closedBall a 1 → |b.2 - a.2| ≤ 1 := fun hb =>
    (le_max_right _ _).trans (mem_closedBall.1 hb)
  have hfar : ∀ {p : ℝ × ℝ}, ε < |p.2| → ε < dist p 0 := fun h =>
    lt_of_lt_of_le h (le_trans (by simp) (le_max_right _ _))
  have hW := hU.choose
  have hec := (he i j hij).isClosedEmbedding.continuous
  -- the three vertices, one after another
  obtain ⟨φ₁, hφ₁, ⟨L₁⟩⟩ := Δ.nonempty_neckWindows (ρ := fun _ => ((0 : ℝ) : EReal))
    (u := fun n => u (φ n)) hij (he i j hij) (Continuation.isPathJoining_const hJij.1)
    (fun _ => hJij) h norm_one (Or.inr rfl) (R := R) (O := {p | p.2 < -T₀})
    (fun z _ hz p hp => by
      show p.2 < -T₀
      linarith [(abs_le.1 (hball hp)).2])
    (fun n => ((hsol (φ n)).2.1.mono (hopen _) fun p hp => Or.inr
      (lt_trans (show p.2 < -T₀ from hp)
          (neg_lt_zero.2 (zero_lt_one.trans_le hT₀)))).congr_structure fun p hp => by
        have ht : p.2 < -T₀ := hp.1
        rw [hlow _ p hp.2.1 (by linarith [hTT₀ (φ n), hTT' (φ n)]),
          (Δ.eq_path_of_mem_ends hF ⟨Ioo_subset_Icc_self hp.2.1, mem_univ _⟩).1 ht
              (ht.trans_le (neg_nonpos.2 (zero_le_one.trans hT₀)))]
        rfl)
    hCt (fun n => hgood _ (hTT₀ _) (hTT' _) (hu (φ n)) norm_one) (fun n => hA₁ (φ n))
    (hP₁.tendsto.mono fun p hp => ⟨⟨⟨Or.inr (show p.2 < 0 by linarith [hp.1.out]), hfar (by
        rw [abs_of_neg (by linarith [hp.1.out])]
        linarith [hp.1.out, hR₁.2.2])⟩, hp.2⟩, fun hB => by
      have := hM₁ p (Or.inl hB)
      rw [abs_of_neg (by linarith [hp.1.out])] at this
      linarith [hp.1.out, hR₁.2.1]⟩)
    (x := x) (x' := x') (x₀ := x) (x₁ := x')
    (fun n a ha => (hu (φ n)).choose.1 a (by rw [ha]; push_cast; ring))
    (fun ε hε => exists_halfLine_dist_lt_of_vertex hec U norm_one (Or.inr rfl)
      (fun a ha => hW.1 a (by rw [ha]; push_cast; ring)) hε)
    (Or.inr ⟨rfl, rfl, rfl⟩) hδ
  obtain ⟨φ₂, hφ₂, ⟨L₂⟩⟩ := Δ.nonempty_neckWindows (ρ := fun _ => ((0 : ℝ) : EReal))
    (u := fun n => u (φ (φ₁ n))) hjl (he j l hjl) (Continuation.isPathJoining_const hJjl.1)
    (fun _ => hJjl) h (show ‖(-I : ℂ)‖ = 1 by simp) (Or.inr rfl) (R := R) (O := {p | p.2 < -T₀})
    (fun z _ hz p hp => by
      show p.2 < -T₀
      linarith [(abs_le.1 (hball hp)).2])
    (fun n => ((hsol _).2.2.mono (hopen _) fun p hp => show p.2 < 0 from
      lt_trans (show p.2 < -T₀ from hp) (neg_lt_zero.2 (zero_lt_one.trans_le hT₀))).congr_structure
          fun p hp => by
        have ht : p.2 < -T₀ := hp.1
        have hp' := Ioo_subset_Icc_self hp.2.1
        rw [hmid _ p hp' ht, (Δ.eq_path_of_mem_ends hF ⟨hp', mem_univ _⟩).2.1 ht
            (ht.trans_le (neg_nonpos.2 (zero_le_one.trans hT₀)))]
        rfl)
    hCt (fun n => hgood _ (hTT₀ _) (hTT' _) (hu _) (by simp)) (fun n => hA₂ _)
    ((hP₂.comp_subseq hφ₁ le_rfl).tendsto.mono fun p hp =>
      ⟨⟨show p.2 < -(T₀ + 1) by linarith [hp.1.out], hp.2⟩, fun hB => by
        have := hM₁ p (Or.inr (Or.inl hB))
        rw [abs_of_neg (by linarith [hp.1.out])] at this
        linarith [hp.1.out, hR₁.2.1]⟩)
    (x := y) (x' := y') (x₀ := y) (x₁ := y')
    (fun n a ha => (hu _).choose.2.1 a (by
      rw [ha]
      push_cast
      linear_combination I_mul_I))
    (fun ε hε => exists_halfLine_dist_lt_of_vertex hec U (by simp) (Or.inr rfl)
      (fun a ha => hW.2.1 a (by
        rw [ha]
        push_cast
        linear_combination I_mul_I)) hε)
    (Or.inr ⟨rfl, rfl, rfl⟩) hδ
  obtain ⟨φ₃, hφ₃, ⟨L₃⟩⟩ := Δ.nonempty_neckWindows
    (ρ := fun n => ((-(2 * T (φ (φ₁ (φ₂ n)))) : ℝ) : EReal)) (u := fun n => u (φ (φ₁ (φ₂ n)))) hil
    (he i l hil) hS hSp h norm_one (Or.inl rfl) (R := R) (O := {p | T₀ < p.2})
    (fun z _ hz p hp => by
      show T₀ < p.2
      linarith [(abs_le.1 (hball hp)).1])
    (fun n => ((hsol _).1.mono (isOpen_lt continuous_const continuous_snd) fun p hp => Or.inr
      (lt_trans (zero_lt_one.trans_le hT₀) (show T₀ < p.2 from hp))).congr_structure fun p hp =>
        (htop _ p hp.2.1 hp.1).symm)
    hCt (fun n => hgood _ (hTT₀ _) (hTT' _) (hu _) norm_one) (fun n => hA₁ _)
    ((hP₃.comp_subseq (hφ₁.comp hφ₂) le_rfl).tendsto.mono fun p hp =>
      ⟨⟨⟨Or.inr (show 0 < p.2 by linarith [hp.1.out]), hfar (by
        rw [abs_of_pos (by linarith [hp.1.out])]
        linarith [hp.1.out, hR₁.2.2])⟩, hp.2⟩, fun hB => by
          have := hM₁ p (Or.inr (Or.inr hB))
          rw [abs_of_pos (by linarith [hp.1.out])] at this
          linarith [hp.1.out, hR₁.2.1]⟩)
    (x := v) (x' := v') (x₀ := v') (x₁ := v)
    (fun n a ha => (hu _).choose.2.2.1 a (by rw [ha]; push_cast; ring))
    (fun ε hε => exists_halfLine_dist_lt_of_vertex hec U norm_one (Or.inl rfl)
      (fun a ha => hW.2.2.1 a (by rw [ha]; push_cast; ring)) hε)
    (Or.inl ⟨rfl, rfl, rfl⟩) hδ
  exact ⟨fun n => φ (φ₁ (φ₂ (φ₃ n))), x', y', v', c₀, U, _, hφ.comp (hφ₁.comp (hφ₂.comp hφ₃)), hU,
    hcore.comp_subseq (hφ₁.comp (hφ₂.comp hφ₃)), ⟨L₁.compSubseq (hφ₂.comp hφ₃)⟩,
    ⟨L₂.compSubseq hφ₃⟩, ⟨L₃⟩⟩

end FloerAnalysis.MultiAnalyticData
