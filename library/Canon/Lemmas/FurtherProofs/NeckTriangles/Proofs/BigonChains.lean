/-
The limits of the low discs of long necks.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckTurns
import Canon.Lemmas.FurtherProofs.FloerNaturality.Summand.TurningChain
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelEdges
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.BigonStrips
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.MovedBasepoint

/-!
# The limits of low discs

Along necks whose parameters tend to zero the outer parts of bounded low discs tend in windows to a
chain of discs of the pair, which has the index and the multiplicity of the discs.  As these meet
the centre of the neck, the chain is one disc, and it takes up all their crossings near the centre.
So infinitely many of them are confined, and the index of the torus at their corners is not one.

## Main results

* `FurtherProofs.NeckTriangles.index_sub_eq_of_chain_turns`: the index of a chain.
* `FurtherProofs.NeckTriangles.exists_frequently_isConfinedStrip_bigon`: sequences of discs.
-/

open MeasureTheory Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

/-- **The index of a chain.**  Let both families of a diagram with one basepoint have dual maps to
the circle.  When a disc and a chain of discs between the same generators turn alike for them,
`μ - 2 k` of the disc is the sum over the chain. -/
theorem index_sub_eq_of_chain_turns {D : PointedDiagram} (hk : D.k = 1) (i₀ : Fin D.k)
    {U V : Fin D.d → C(D.Surface, Circle)}
    (hU : ∀ i j, Circle.degree ((U i).comp ⟨D.lower j, D.isCurveFamily_lower.continuous j⟩) =
      if j = i then 1 else 0)
    (hV : ∀ i j, Circle.degree ((V i).comp ⟨D.upper j, D.isCurveFamily_upper.continuous j⟩) =
      if j = i then 1 else 0)
    {x y : D.Generator} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u) {μ k : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨u, hu⟩) μ)
    (hkw : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) (Quot.mk _ ⟨u, hu⟩) k)
    {l : ℕ} {p : Fin (l + 1) → D.Generator} (hp0 : p 0 = x) (hp1 : p (Fin.last l) = y)
    {v : Fin l → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : ∀ j, IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (p j.castSucc).1 (p j.succ).1 (v j)) {ν N : Fin l → ℤ}
    (hν : ∀ j, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨v j, hv j⟩) (ν j))
    (hN : ∀ j, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀)
      (Quot.mk _ ⟨v j, hv j⟩) (N j))
    (hturn : ∀ W ∈ range U ∪ range V, ∀ (Θ : C(closedBall (0 : ℂ) 1, ℝ))
      (Θ' : Fin l → C(closedBall (0 : ℂ) 1, ℝ)),
      (∀ z, Circle.exp (Θ z) = ClassExistence.productMap W (u z)) →
      (∀ j z, Circle.exp (Θ' j z) = ClassExistence.productMap W (v j z)) →
        Θ StripPath.topPoint - Θ StripPath.bottomPoint =
          ∑ j, (Θ' j StripPath.topPoint - Θ' j StripPath.bottomPoint)) :
    μ - 2 * k = ∑ j, ν j - 2 * ∑ j, N j := by
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  subst hp0 hp1
  obtain ⟨f, hf⟩ := exists_isDomain (Quot.mk _ ⟨u, hu⟩ :
    WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (p 0).1 (p (Fin.last l)).1)
  choose h hh using fun j => exists_isDomain (Quot.mk _ ⟨v j, hv j⟩ :
    WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (p j.castSucc).1 (p j.succ).1)
  obtain ⟨K, hK⟩ := Bubble.exists_eq_sum_add_const_of_turns (p := fun j => (p j).1)
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hU hV hu hf hv hh
    fun W hW Θ Θ' hΘ hΘ' zb zt hb ht => by
      obtain rfl : zb = StripPath.bottomPoint := Subtype.ext hb
      obtain rfl : zt = StripPath.topPoint := Subtype.ext ht
      exact hturn W hW Θ Θ' hΘ hΘ'
  have h₃ : μ = ∑ j, ν j + 2 * K * D.k := D.index_eq_sum_add_of_chain hμ rfl rfl hν
    fun q hq => ⟨fun j => h j q, fun j => (hh j q hq _).2 rfl, (hf q hq _).2 (hK q hq).symm⟩
  have h₅ : k = ∑ j, N j + K := by
    rw [(hf _ (D.w_notMem i₀) _).1 hkw, hK _ (D.w_notMem i₀)]
    exact congrArg (· + K) (Finset.sum_congr rfl fun j _ =>
      ((hh j _ (D.w_notMem i₀) _).1 (hN j)).symm)
  rw [hk, Nat.cast_one, mul_one] at h₃
  rw [h₃, h₅]
  ring

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0} {O : Set (SymmetricProductSpace D.Surface D.d)}
  {i j : Fin 3} {x y : D.Generator i j}

/-- **The chain.**  The outer parts of a sequence of bounded discs between `x` and `y` have windows
in which they tend to a chain of solutions from `x` to `y`, and the index of the discs less that of
the torus at their corners and twice the multiplicity is eventually the sum over the chain. -/
theorem exists_chain_bigon (hk1 : D.k = 1) (hT : T.IsThin) (hij : i < j) {k M : ℕ} {ρ t δ : ℕ → ℝ}
    (hδ0 : ∀ n, 0 < δ n) (hδ : Tendsto δ atTop (𝓝 0))
    (X : ∀ n, NeckBigon S B C O (ρ n) (t n) x y) (hX : ∀ n, (X n).IsBounded k M (δ n))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (T' : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve i)) e)
    {Z : ℕ → Fin ((2 + T.size) * M) → ℝ × ℝ}
    (hZ : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ∈ farFrom (Z n) (δ n) →
      (X n).IsSplitAt z) :
    ∃ (ψ : ℕ → ℕ) (m : ℕ) (c : ℕ → Fin m → ℝ) (B' : Fin m → Set (ℝ × ℝ))
      (w : Fin m → ℝ × ℝ → SymmetricProductSpace D.Surface D.d)
      (p : Fin (m + 1) → SymmetricProductSpace D.Surface D.d),
      StrictMono ψ ∧ (∀ l l', l ≠ l' → Tendsto (fun n => |c n l - c n l'|) atTop atTop) ∧
      (∀ l, IsStripSolution (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i))
          (fun z => J i j z.1) univ (w l) ∧
        IsPuncturedLimit (fun n z => e ((X (ψ n)).outer (z.1, z.2 + c n l))) 0 (B' l) (e ∘ w l) ∧
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ \ B' l, ∃ r > 0, ∀ᶠ n in atTop, ∀ a, Disjoint (closedBall z r)
          (closedBall ((Z (ψ n) a).1, (Z (ψ n) a).2 - c n l) (2 * δ (ψ n)))) ∧
      (∀ l, p l ∈ torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve i)) ∧
      p 0 = x.1 ∧ p (Fin.last m) = y.1 ∧
      (∀ l, (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
          dist (e (w l z)) (e (p l.castSucc)) < ε) ∧
        (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R,
          dist (e (w l z)) (e (p l.succ)) < ε) ∧
        ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w l z ≠ p l.castSucc) ∧
      ∀ (u : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
        (hu : ∀ l : Fin m, IsWhitneyDisk (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (p l.castSucc) (p l.succ) (u l)) (ν N : Fin m → ℤ),
        (∀ l, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm (u l) z = w l z) →
        (∀ l, IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j)
          (Quot.mk _ ⟨u l, hu l⟩) (ν l)) →
        (∀ l, IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) S.base
          (Quot.mk _ ⟨u l, hu l⟩) (N l)) →
        ∀ᶠ n in atTop, (X (ψ n)).index - T.discIndex i j ((X (ψ n)).corner 0) ((X (ψ n)).corner 1) -
          2 * (k : ℤ) = ∑ l, ν l - 2 * ∑ l, N l := by
  classical
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let P := (moveBasepoint D hk1 S.base_notMem).pair i j hij.ne
  have hreg := S.regular_path i j hij
  have hJ : (Δ.pairData i j hij.ne).IsPath (J i j) := hreg.path
  have hPk : P.k = 1 := hk1
  have : CompactSpace P.Surface := P.isOfType.compactSpace
  have : CompactSpace (SymmetricProductSpace P.Surface P.d) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : Subsingleton (Fin P.k) := Fin.subsingleton_iff_le_one.2 hPk.le
  let m₀ : Fin P.k := ⟨0, hPk ▸ one_pos⟩
  by_contra hG
  obtain ⟨E, hE⟩ := S.exists_lintegral_bigon_le hij T'.contMDiff
  have hv := fun n => (hX n).isNeckStrip hT (hZ n)
  have hcirc : Disjoint (S.coord.coord 0).source
      (Manifold3.circleSet P.lower ∪ Manifold3.circleSet P.upper) :=
    S.disjoint.mono_right fun z hz => Or.inl <| by
      rcases hz with hz | hz <;> obtain ⟨m, hm⟩ := mem_iUnion.1 hz
      exacts [mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨m, hm⟩⟩, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨m, hm⟩⟩]
  -- dual maps that are one on the disc of the point, and their continuations to the models
  obtain ⟨U, V', hU, hV, hUV⟩ := exists_dual_circleMaps_eq_one (D := P) m₀ (S.coord.coord 0)
    S.target hcirc
  let Wf : Fin P.d ⊕ Fin P.d → C(P.Surface, Circle) := Sum.elim U V'
  have hWf : ∀ l, ∀ a ∈ (S.coord.coord 0).source, ‖S.coord.coord 0 a‖ ≤ 2 → Wf l a = 1 := by
    intro l a ha hle
    rcases l with l | l
    exacts [(hUV l a ha hle).1, (hUV l a ha hle).2]
  have hC := fun n => (X n).isNeckTriple.toIsNeckCoordinate
  have hpow : ∀ n m, m ≠ 0 → t n ^ m ≤ 1 / 2 := fun n m hm =>
    (pow_le_of_le_one (hC n).pos.le ((hC n).lt_half.le.trans (by norm_num)) hm).trans
        (hC n).lt_half.le
  choose Wm hWold hWnew using fun n (l : Fin P.d ⊕ Fin P.d) =>
    exists_model_circleMap (D := P) (c := (X n).c) (W := Wf l) fun a ha => by
      obtain ⟨h1, h2⟩ := ((hC n).shrunk.mem_source a).1 ha
      exact hWf l a h1 (by linarith [hpow n 20 (by norm_num)])
  have hWinner : ∀ n l, ∀ a ∈ innerSide (X n).c S.coord (t n ^ 3), Wm n l a = 1 := by
    rintro n l a (ha | ⟨q, ⟨hq, hqs, hqb⟩, rfl⟩)
    · rw [← (newMap (X n).c).right_inv ha]
      exact hWnew n l _ ((newMap (X n).c).map_target ha)
    · rw [hWold n l q hq]
      exact hWf l q hqs (by linarith [hpow n 3 (by norm_num), mem_ball_zero_iff.1 hqb])
  have hcorner : ∀ n l {z : D.Generator i j} {z' : (X n).model.Generator i j} {e : AngleTorus},
      z'.1 = gluePoint (oldMap (X n).c) (z.1, newMap (X n).c e) →
      ClassExistence.productMap (Wm n l) z'.1 = ClassExistence.productMap (Wf l) z.1 := by
    intro n l z z' e h
    have hs := isSumFamily_curve (X n).target (X n).disjoint T.isTorusSystem i
    obtain ⟨s, rfl⟩ := mem_range_of_gluePoint_mem_torus (hc := (X n).target)
      (hdis := (X n).disjoint) T.isTorusSystem z.2.1 (h ▸ z'.2.1)
    refine (congrArg _ h).trans (productMap_gluePoint _ (fun a ha => hWold n l a ?_)
      (hWnew n l _ (hs.mem_source_new s)))
    obtain ⟨p, hp, hpz⟩ := z.2.1
    obtain ⟨m, rfl⟩ := mem_points_mk.1 (hpz ▸ ha)
    obtain ⟨r, hr⟩ := hp m
    exact hr ▸ hs.mem_source m r
  have hW : ∀ n l, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ a, 2 * δ n < dist z (Z n a)) →
      stripForm ((ClassExistence.productMap (d := D.d + 1) (Wm n l)).comp (X n).u) z =
        ClassExistence.productMap (Wf l) ((X n).outer z) := by
    intro n l z hz hfar
    have hy := (hZ n z hz fun a => (le_mul_of_one_le_left (hδ0 n).le one_le_two).trans_lt
        (hfar a)).split
    obtain ⟨hsrc, hin⟩ := (mem_splitChart_source _ _ _).1 (OpenPartialHomeomorph.map_target _ hy)
    rw [stripForm_eq_apply _ hz, ContinuousMap.comp_apply, ← stripForm_eq_apply _ hz,
      ← OpenPartialHomeomorph.right_inv _ hy, coe_splitChart]
    exact productMap_gluePoint _ (fun a ha => hWold _ _ a (hsrc a ha).1) (hWinner _ _ _ hin)
  have harea : ∀ n, ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ \ ⋃ l, closedBall (Z n l) (2 * δ n),
      ENNReal.ofReal (‖fderiv ℝ (e ∘ (X n).outer) z‖ ^ 2) ≤ ENNReal.ofReal (E * (C * M)) := by
    intro n
    rw [sdiff_eq]
    refine (hE (X n) (isClosed_iUnion_of_finite fun l => isClosed_closedBall).isOpen_compl
      fun z hz => hZ n z ⟨Ioo_subset_Icc_self hz.2.1, mem_univ _⟩ fun a => ?_).trans
      ((mul_le_mul_right (hX n).area_le _).trans_eq ?_)
    · linarith [not_le.1 fun h => hz.1 (mem_iUnion.2 ⟨a, mem_closedBall.2 h⟩), hδ0 n]
    · rw [ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_mul C.coe_nonneg,
        ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast]
  -- the chain
  obtain ⟨ψ, m, c, B', w, p, hψ, hgap, hwin, hp, hp0, hp1, hchain, hturn⟩ :=
    FloerNaturality.exists_turning_chain T'
      ((Δ.pairData i j hij.ne).isStructureFamily_const hJ Unit)
      (fun l a => ⟨(), by funext z; simp⟩)
      (fun r => ⟨id, (), strictMono_id, fun q z hz z' hz' =>
        (Δ.pairData i j hij.ne).tendsto_chartCoeff hJ q hz hz'⟩)
      (Z := Z) (δ := fun n => 2 * δ n) (by simpa using hδ.const_mul 2) (r := fun _ => ())
      (D := fun n => {z | ∀ l, δ n < dist z (Z n l)}) (v := fun n => (X n).outer)
      (fun n z hz l => lt_of_lt_of_le (lt_mul_of_one_lt_left (hδ0 n) one_lt_two : δ n < 2 * δ n)
        (not_lt.1 fun h => hz.2 (mem_iUnion.2 ⟨l, mem_ball.2 h⟩)))
      (fun n => (hv n).outer) (A := E * (C * M)) harea
      (x := x.1) (y := y.1) ⟨x.2.2, x.2.1⟩ ⟨y.2.2, y.2.1⟩
      (fun n => (Stab.exists_forall_dist_lt T'.isClosedEmbedding.continuous (hv n).tendsto_bot
        (hv n).tendsto_top).1)
      (fun n => (Stab.exists_forall_dist_lt T'.isClosedEmbedding.continuous (hv n).tendsto_bot
        (hv n).tendsto_top).2)
      (fun l => ClassExistence.productMap (d := P.d) (Wf l))
      (G := fun n l => (ClassExistence.productMap (d := D.d + 1) (Wm n l)).comp (X n).u)
      hW fun n l => ⟨(congrArg _ ((X n).mem.2.1.1 _ rfl)).trans (hcorner n l (X n).x'_eq),
        (congrArg _ ((X n).mem.2.1.2.1 _ rfl)).trans (hcorner n l (X n).y'_eq)⟩
  -- its index
  choose g φ f μ m' hg hf hμ hμeq hold hfk using fun n => (hX n).exists_class
  have hcl : ∀ i k, IsClosed (range (D.curve i k)) := fun i k =>
    (isCompact_range ((D.isCurveFamily_curve i).continuous k)).isClosed
  have hfw : ∀ n, f n S.base + m' n = k := fun n => by
    rw [← hfk n, (hC n).point_eq]
    exact congrArg (· + m' n) ((hf n).eq_of_mem_connectedComponentIn (hcl i) (hcl j)
      (P.w_notMem m₀) (connectedComponentIn_mono _
        (fun a ha => mem_offCurves_of_notMem_circleUnion ha)
        (S.source_subset (S.coord.point_mem 0)))).symm
  refine hG ?_
  refine ⟨ψ, m, c, B', w, p, hψ, hgap, fun l => ⟨(hwin l).1.choose_spec, (hwin l).2⟩, hp, hp0, hp1,
    hchain, fun u hu ν N hug hν hN => ?_⟩
  filter_upwards [hturn u hug fun l => ⟨(hu l).1 _ rfl, (hu l).2.1 _ rfl⟩] with n hn
  obtain ⟨⟨v, hvW⟩, hvφ⟩ := Quot.exists_rep (φ (ψ n))
  let q : Fin (m + 1) → P.Generator := fun l => ⟨p l, (hp l).2, (hp l).1⟩
  have h := index_sub_eq_of_chain_turns (D := P) hPk m₀ hU hV (x := x) (y := y) hvW
    (hvφ ▸ hμ _) (k := f (ψ n) S.base) (by
      rw [hvφ]
      exact (hf (ψ n) _ (P.w_notMem m₀) _).2 rfl) (p := q) (Subtype.ext hp0)
    (Subtype.ext hp1) hu hν hN fun W hW Θ Θ' hΘ hΘ' => ?_
  · linarith [hfw (ψ n), hμeq (ψ n)]
  obtain ⟨l, rfl⟩ : ∃ l, Wf l = W := by
    rcases hW with ⟨l, rfl⟩ | ⟨l, rfl⟩
    exacts [⟨Sum.inl l, rfl⟩, ⟨Sum.inr l, rfl⟩]
  obtain ⟨Θ₀, hΘ₀⟩ := Bubble.exists_angle_closedBall
    ((ClassExistence.productMap (d := D.d + 1) (Wm (ψ n) l)).comp (X (ψ n)).u)
  obtain ⟨-, hXW, hXc, -⟩ := (X (ψ n)).mem
  rw [← disc_turn_eq_of_model (X (ψ n)).target (X (ψ n)).disjoint T.isTorusSystem
    (hWold (ψ n) l) (hWnew (ψ n) l) hij (X (ψ n)).x'_eq (X (ψ n)).y'_eq hXW (hXc ▸ hg (ψ n)) hvW
    (hvφ ▸ hf (ψ n)) (hold (ψ n)) hΘ hΘ₀]
  exact hn l Θ₀ Θ' hΘ₀ hΘ'

/-- **Chains of index at most one** of strips of long necks that pass the neck `k > 0` times are one
disc, of index one and multiplicity `k`, and the strips are eventually confined. -/
theorem exists_confined_of_chain {D : PointedDiagram} (hk1 : D.k = 1) (i₀ : Fin D.k)
    {A : AnalyticData D} {J : MinusContinuation.DiagramPath D} (hJ : A.IsPath J)
    [Fact (1 ≤ (3 : ℝ≥0∞))] (hr : D.IsMinusRegular 3 J) {c₀ : BoundaryCoordinates D.Surface 1}
    (hc₀ : (c₀.coord 0).target = ball 0 4)
    (hdis : Disjoint (c₀.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper))
    (hnear : ∀ x : SymmetricProductSpace D.Surface D.d,
      (∃ a ∈ points x, a ∈ (c₀.coord 0).source) → x ∈ A.nearDiagonal)
    (hsource : (c₀.coord 0).source ⊆
      connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w i₀)) {B : ℝ}
    {x y : D.Generator} {k : ℕ} (hk : 0 < k) {ι : Type*} [Finite ι] {Z : ℕ → ι → ℝ × ℝ}
    {δ t : ℕ → ℝ} {c : ℕ → BoundaryCoordinates D.Surface 1} {β : ℕ → ℂ → ℝ}
    {v : ∀ n, ℝ × ℝ → SymmetricProductSpace (ModelSurface (c n)) (D.d + 1)}
    (hv : ∀ n, IsNeckStrip J c₀ B x.1 y.1 k (Z n) (δ n) (t n) (c n) (β n) (v n))
    (ht : Tendsto t atTop (𝓝 0)) (hδ0 : ∀ n, 0 < δ n) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {e : SymmetricProductSpace D.Surface D.d → W} (he : Topology.IsInducing e)
    {m : ℕ} {s : ℕ → Fin m → ℝ}
    (hgap : ∀ i j, i ≠ j → Tendsto (fun n => |s n i - s n j|) atTop atTop)
    {B' : Fin m → Set (ℝ × ℝ)} {w : Fin m → ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
    (hwin : ∀ j, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
        (fun z => J z.1) univ (w j) ∧
      IsPuncturedLimit
        (fun n z => e (outerPart (c n) c₀ (t n) (v n (z.1, z.2 + s n j)))) 0 (B' j) (e ∘ w j) ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ \ B' j, ∃ r > 0, ∀ᶠ n in atTop, ∀ i,
        Disjoint (closedBall z r) (closedBall ((Z n i).1, (Z n i).2 - s n j) (2 * δ n)))
    {p : Fin (m + 1) → SymmetricProductSpace D.Surface D.d}
    (hp : ∀ i, p i ∈ torus (range ∘ D.upper) ∩ torus (range ∘ D.lower))
    (hp0 : p 0 = x.1) (hp1 : p (Fin.last m) = y.1)
    (hchain : ∀ i, (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
        dist (e (w i z)) (e (p i.castSucc)) < ε) ∧
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R,
        dist (e (w i z)) (e (p i.succ)) < ε) ∧
      ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w i z ≠ p i.castSucc)
    (hdeg : ∀ (u : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (hu : ∀ l : Fin m, IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (p l.castSucc) (p l.succ) (u l)) (ν N : Fin m → ℤ),
      (∀ l, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm (u l) z = w l z) →
      (∀ l, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨u l, hu l⟩) (ν l)) →
      (∀ l, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀)
        (Quot.mk _ ⟨u l, hu l⟩) (N l)) →
      ∑ l, ν l - 2 * ∑ l, N l ≤ 1 - 2 * (k : ℤ))
    {O : Set (SymmetricProductSpace D.Surface D.d)} (hO : IsOpen O)
    (hcross : ∀ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ, (∃ z z', u z ≠ u z') → ∀ z, c₀.point 0 ∈ points (u z) →
        u z ∈ O ∧ (points (u z)).Nodup ∧
          ∀ a ∈ points (u z), a ∈ (c₀.coord 0).source → a = c₀.point 0) :
    (∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧
      ∀ᶠ n in atTop, IsConfinedStrip c₀ O (t n) r (c n) (β n) (v n)) ∧
    ∃ (u : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (hu : ∀ l : Fin m, IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (p l.castSucc) (p l.succ) (u l)) (ν N : Fin m → ℤ),
      (∀ l, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm (u l) z = w l z) ∧
      (∀ l, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨u l, hu l⟩) (ν l)) ∧
      (∀ l, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀)
        (Quot.mk _ ⟨u l, hu l⟩) (N l)) ∧
      ∑ l, ν l - 2 * ∑ l, N l = 1 - 2 * (k : ℤ) := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have : Subsingleton (Fin D.k) := Fin.subsingleton_iff_le_one.2 hk1.le
  -- an annulus in the region of the basepoint
  set W₀ : Set D.Surface := (c₀.coord 0).source ∩
    c₀.coord 0 ⁻¹' {ζ : ℂ | 0 < ‖ζ‖ ∧ ‖ζ‖ < 2} with hW₀
  have hW₀o : IsOpen W₀ := (c₀.coord 0).isOpen_inter_preimage
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  have hW₀ne : W₀.Nonempty := by
    have hζ : (1 : ℂ) ∈ (c₀.coord 0).target := by
      rw [hc₀, mem_ball_zero_iff]
      norm_num
    refine ⟨_, (c₀.coord 0).map_target hζ, ?_⟩
    rw [mem_preimage, (c₀.coord 0).right_inv hζ]
    norm_num
  obtain ⟨-, hpos, hfull⟩ := PointedDiagram.chain_count_of_index hJ hr he
    (W₀ := fun _ => W₀) (fun _ => hW₀o) (fun _ => hW₀ne)
    (fun l q hq => by rw [Subsingleton.elim l i₀]; exact hsource hq.1)
    (fun _ q hq s ⟨l, hl⟩ => hnear _ ⟨q, mem_points_mk.2 ⟨l, hl⟩, hq.1⟩)
    (Z := Z) (δ := fun n => 2 * δ n) (O := fun n => {z | ∀ l, δ n < dist z (Z n l)})
    (v := fun n z => outerPart (c n) c₀ (t n) (v n z))
    (fun n z hz l => lt_of_lt_of_le (lt_mul_of_one_lt_left (hδ0 n) one_lt_two : δ n < 2 * δ n)
      (not_lt.1 fun h => hz.2 (mem_iUnion.2 ⟨l, mem_ball.2 h⟩)))
    (fun n => (hv n).outer) (x := x) (y := y) (k := fun _ => k)
    (fun l q hq => (eventually_ncard_outerPart_le hv ht hδ0 hq.1 hq.2.1 hq.2.2).mono
      fun n ⟨h1, h2, h3⟩ => ⟨h2.subset h1, (ncard_le_ncard h1 h2).trans h3⟩)
    hgap hwin hp hp0 hp1 hchain fun u φ ν n hu hug hν hn => by
      choose hW hcls using fun l => (⟨(hu l).2.1, (hu l).2.2.1⟩ :
        ∃ hW, Quot.mk _ ⟨u l, hW⟩ = φ l)
      rw [Fintype.sum_subsingleton _ i₀, Fintype.sum_subsingleton _ i₀]
      exact hdeg u hW ν (fun l => n l i₀) hug (fun l => (hcls l).symm ▸ hν l)
        fun l => (hcls l).symm ▸ hn l i₀
  obtain rfl := hpos (by rwa [Fintype.sum_subsingleton _ i₀])
  obtain ⟨u, φ, hu, hne, hug, hφ, hφk⟩ := (hfull 0).1
  obtain ⟨hw, hlim, havoid⟩ := hwin 0
  have hφp : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (c₀.point 0) φ k := by
    have hq := hsource (c₀.point_mem 0)
    obtain ⟨f, hf⟩ := exists_isDomain φ
    exact (hf _ (connectedComponentIn_subset _ _ hq) _).2
      (((hf _ (D.w_notMem i₀) _).1 (hφk i₀)).trans (hf.eq_of_mem_connectedComponentIn
        (fun i => (D.isClosed_circles i).1) (fun i => (D.isClosed_circles i).2)
        (D.w_notMem i₀) hq).symm)
  refine ⟨exists_confined_of_window hJ hdis hnear hv ht hδ0 he hw hlim havoid hu hug hφp hc₀ hO
    fun z hz hzp => ?_, ?_⟩
  · rw [← hug z hz, stripForm_eq_apply _ hz] at hzp ⊢
    exact hcross φ hφ u hu hne _ hzp
  · have key : ∀ {a b : SymmetricProductSpace D.Surface D.d}, a = x.1 → b = y.1 →
        ∃ hW : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a b u,
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨u, hW⟩) 1 ∧
          IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀)
            (Quot.mk _ ⟨u, hW⟩) k := by
      rintro _ _ rfl rfl
      obtain ⟨-, hW, hcls, -⟩ := hu
      exact ⟨hW, hcls ▸ hφ, hcls ▸ hφk i₀⟩
    choose hW h1 h2 using fun l : Fin 1 => key (a := p l.castSucc) (b := p l.succ)
      (by rw [Subsingleton.elim l 0]; exact hp0) (by rw [Subsingleton.elim l 0]; exact hp1)
    exact ⟨fun _ => u, hW, fun _ => 1, fun _ => k,
      fun l => by rw [Subsingleton.elim l 0]; exact hug, h1, h2, by simp⟩

/-- **Some disc of a sequence is confined**, with one radius for infinitely many members, if the
discs meet the centre of the neck. -/
theorem exists_frequently_isConfinedStrip_bigon (hk1 : D.k = 1) (hT : T.IsThin) (hO : IsOpen O)
    (hξ : ∀ ξ ∈ S.crossings, ξ ∈ O) (hx : x ∈ V i j) (hy : y ∈ V i j) {k M : ℕ} (hk : 0 < k)
    {ρ t δ : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (hδ0 : ∀ n, 0 < δ n) (hδ : Tendsto δ atTop (𝓝 0))
    (X : ∀ n, NeckBigon S B C O (ρ n) (t n) x y) (hX : ∀ n, (X n).IsBounded k M (δ n)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ ∃ᶠ n in atTop,
      T.discIndex i j ((X n).corner 0) ((X n).corner 1) ≤ 0 ∧
      IsConfinedStrip S.coord O (t n) r (X n).c (X n).β (stripForm (X n).u) := by
  classical
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hij := (X 0).lt
  let P := (moveBasepoint D hk1 S.base_notMem).pair i j hij.ne
  have hreg := S.regular_path i j hij
  have hJ : (Δ.pairData i j hij.ne).IsPath (J i j) := hreg.path
  have hmin : P.IsMinusRegular 3 (J i j) := fun x y φ u ⟨_, hW, _, hhol⟩ hne =>
    hreg.regular hJ x y u ⟨hW, hhol⟩ (exists_apply_ne_apply (Or.inl hW.1) hne)
  have hPk : P.k = 1 := hk1
  have : CompactSpace P.Surface := P.isOfType.compactSpace
  have : CompactSpace (SymmetricProductSpace P.Surface P.d) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : Subsingleton (Fin P.k) := Fin.subsingleton_iff_le_one.2 hPk.le
  obtain ⟨m₀, e, T'⟩ := (Δ.pairData i j hij.ne).exists_isStripTarget
  have he := T'.isClosedEmbedding.isEmbedding.isInducing
  choose Z hZ using fun n => (hX n).exists_squares
  have hv := fun n => (hX n).isNeckStrip hT (hZ n)
  have hcirc : Disjoint (S.coord.coord 0).source
      (Manifold3.circleSet P.lower ∪ Manifold3.circleSet P.upper) :=
    S.disjoint.mono_right fun z hz => Or.inl <| by
      rcases hz with hz | hz <;> obtain ⟨m, hm⟩ := mem_iUnion.1 hz
      exacts [mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨m, hm⟩⟩, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨m, hm⟩⟩]
  obtain ⟨ψ, m, c, B', w, p, hψ, hgap, hwin, hp, hp0, hp1, hchain, hindex⟩ :=
    exists_chain_bigon hk1 hT hij hδ0 hδ X hX T' hZ
  obtain ⟨⟨r, hr, hr4, hev⟩, u, hu, ν, N, hug, hν, hN, hsum⟩ := exists_confined_of_chain (D := P)
    (A := (moveData hk1 S.base_notMem Δ S.base_mem).pairData i j hij.ne)
    hPk ⟨0, hPk ▸ one_pos⟩ hJ hmin S.target hcirc S.mem_nearDiagonal
    (S.source_subset.trans (connectedComponentIn_mono _
      fun a ha => mem_offCurves_of_notMem_circleUnion ha)) hk (fun n => { hv (ψ n) with })
    (ht.comp hψ.tendsto_atTop) (fun n => hδ0 (ψ n)) T'.isClosedEmbedding.isEmbedding.isInducing
    hgap hwin hp hp0 hp1 hchain
    (fun u hu ν N hug hν hN => by
      obtain ⟨n, hn⟩ := (hindex u hu ν N hug hν hN).exists
      linarith [(X (ψ n)).index_le]) hO fun φ hφ u hu hne z hz => by
        have h := S.disc_mem_crossings i j hij u ⟨hne, x, hx, y, hy, φ, 1, hφ, le_rfl, hu⟩ z hz
        exact ⟨hξ _ h, (S.points_crossing _ h).2⟩
  refine ⟨r, hr, hr4, fun h => ?_⟩
  obtain ⟨n, ⟨h1, h2⟩, h3⟩ := ((hev.and (hindex u hu ν N hug hν hN)).and
    (hψ.tendsto_atTop.eventually h)).exists
  exact h3 ⟨by linarith [(X (ψ n)).index_le_one], h1⟩

end FurtherProofs.NeckTriangles

end
