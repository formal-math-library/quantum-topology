/-
A change of a crossing and the way back as changes in a host.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.EdgeMaps
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.CubeChange
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.HostMap

/-!
# A change and the way back

In one ball of a cube a link changes from the picture `1` to the picture `0`, and later it changes
back.  The map of this surface is that of a bordism in which everything happens in a host, with the
angles of the change until the way back begins.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.Realization.exists_isHostChange_of_isMap`
-/

open scoped Manifold ContDiff Topology
open Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.SingularCube

open InstantonFloer.CubeExample Orbifold SkeinTriangle

section Equations

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {N : ℕ} {T : SaddleEquations}
  {L : (Fin N → Fin 3) → Set Y} {φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y}
  (Z : CubeEquations T L φ) (hL : IsSaddleCube L φ) {k : Fin N}

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] in
private theorem isLocalDiffeomorph_prodMap_ball (hL : IsSaddleCube L φ) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map id (φ k) : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ × Y) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph.prodMap (hL.isLocalDiffeomorph k)

include Z hL

omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] in
/-- A surface which is in the ball `k` the change from the picture `1` to the picture `0`, at the
time `a`. -/
private theorem exists_change (a : ℝ) : ∃ M : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y),
    ∀ {t : ℝ} {q : EuclideanSpace ℝ (Fin 3)} {l : M.Index}, ‖q‖ < 3 / 2 →
      (t, φ k q) ∈ M.source l → IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
        (M.equation l ∘ Prod.map id (φ k)) (fun x => T.moving 1 (x.1 - a, x.2)) (t, q) := by
  have h1 : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × Y => (p.1 - a + eventTime k (0 : Fin 1), p.2) :=
    isLocalDiffeomorph_time (θ := fun t => t - a + eventTime k (0 : Fin 1)) (by fun_prop)
      fun t => by simp
  refine ⟨(Z.surface hL 1).comap h1.contMDiff fun p =>
    ((h1 p).mfderivToContinuousLinearEquiv (by simp)).surjective, fun {t q l} hq hl => ?_⟩
  have h2 := Z.isConformalAt_surface (m := 1) (i := k) (j := 0) (t := t - a + eventTime k 0)
    (fun l => ⟨fun h => absurd h (by simp), fun h => absurd h (by simp)⟩) hL hq hl
  have h3 : ContDiff ℝ ∞ fun x : ℝ × EuclideanSpace ℝ (Fin 3) =>
    (x.1 - a + eventTime k (0 : Fin 1), x.2) := by fun_prop
  exact (h2.comp (x := (t, q)) h3.contMDiff).congr (.of_forall fun _ => rfl)
    (.of_forall fun x => by simp)

/-- **Equations of a change and the way back.**  The surface `E` is the link `v`, but in the ball
`k` it changes from the picture `1` to the picture `0`, at the time `a`, and back, at the time `e`.
It has equations which are those of the link where nothing changes, and those of the change up to
the time `b`. -/
private theorem exists_coneStructure {v : Fin N → Fin 3} (hv : v k = 1) {a b c e : ℝ}
    (hab : a + 1 < b) (hbe : b < e) (hec : e + 1 < c)
    {E : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}
    (hE : ∀ p : ℝ × Y, p.2 ∉ φ k '' closedBall 0 1 → (p ∈ E.zeros ↔ p.2 ∈ L v))
    (hE' : ∀ t q, ‖q‖ ≤ 1 →
      ((t, φ k q) ∈ E.zeros ↔ turnEquation 1 (min (t - a) (e + 1 - t), q) = 0)) :
    ∃ E' : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y), E'.zeros = E.zeros ∧
      {p | p.1 ≤ a ∨ c ≤ p.1 ∨ p.2 ∉ φ k '' ball 0 1} ⊆ (Z.cone v).stillSet E' ∧
      ∀ {t q l}, t ≤ b → ‖q‖ < 3 / 2 → (t, φ k q) ∈ E'.source l →
        IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (fun x => E'.equation l (x.1, φ k x.2))
          (fun x => T.moving 1 (x.1 - a, x.2)) (t, q) := by
  have hB (r : ℝ) : IsClosed (φ k '' closedBall 0 r) :=
    ((isCompact_closedBall 0 r).image (hL.isLocalDiffeomorph k).contMDiff.continuous).isClosed
  have hU (r : ℝ) : IsOpen (φ k '' ball 0 r) := (hL.isLocalDiffeomorph k).isOpenMap _ isOpen_ball
  have hq2 {q q' : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ < 3 / 2) (hq' : ‖q'‖ ≤ 1)
      (h : φ k q' = φ k q) : ‖q‖ = ‖q'‖ := by
    rw [hL.injOn k (mem_closedBall_zero_iff.2 (by linarith))
      (mem_closedBall_zero_iff.2 (by linarith)) h]
  have hmem {q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ ≤ 2) :
      φ k q ∈ L v ↔ turnEquation 1 (0, q) = 0 := by
    rw [hL.mem_iff v k hq, hv]
    exact .rfl
  -- the surface of the change agrees with the link where nothing changes
  obtain ⟨M, hM⟩ := exists_change Z hL (k := k) a
  let S : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y) :=
    (Z.cone v).comap contMDiff_snd surjective_mfderiv_snd
  have hMS {t : ℝ} {q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ < 3 / 2) (h : t ≤ a ∨ 1 ≤ ‖q‖) :
      (t, φ k q) ∈ S.agreeSet M := by
    obtain ⟨l, hl⟩ := M.exists_mem_source (t, φ k q)
    refine ⟨(), l, trivial, hl, IsConformalAt.of_comp (φ := Prod.map id (φ k)) (x := (t, q))
      ((hM hq hl).trans ?_) (isLocalDiffeomorph_prodMap_ball hL _)⟩
    have h1 : ContDiff ℝ ∞ fun x : ℝ × EuclideanSpace ℝ (Fin 3) => (x.1 - a, x.2) := by fun_prop
    have h2 := (Z.isConformalAt_ball v k hq.le).comp (φ := Prod.snd) (x := (t, q))
      contDiff_snd.contMDiff
    rw [hv] at h2
    exact ((T.isConformalAt_early 1 (x := (t - a, q)) (h.imp_left sub_nonpos.2)).comp
      (x := (t, q)) h1.contMDiff).trans h2.symm
  have hM0 {t : ℝ} (ht : t < e) {q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ < 3 / 2) :
      (t, φ k q) ∈ E.zeros ↔ (t, φ k q) ∈ M.zeros := by
    obtain ⟨l, hl⟩ := M.exists_mem_source (t, φ k q)
    rw [← M.isEquationSystem.eq_zero_iff hl]
    refine Iff.trans ?_ ((hM hq hl).eq_zero_iff.trans ((T.isEquation_moving 1).eq_zero_iff _)).symm
    rcases le_or_gt ‖q‖ 1 with hq1 | hq1
    · rw [hE' t q hq1, mem_ofPred]
      rcases le_total (t - a) (e + 1 - t) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, turnEquation_of_ge 1 (by linarith), turnEquation_of_ge 1 (by linarith)]
    · rw [hE _ fun ⟨q', hq', h⟩ => by
        linarith [hq2 hq (mem_closedBall_zero_iff.1 hq') h, mem_closedBall_zero_iff.1 hq'],
        hmem (by linarith)]
      exact (turnEquation_eq_zero_iff_of_one_le 1 0 hq1.le).trans
        (turnEquation_eq_zero_iff_of_one_le 1 _ hq1.le).symm
  -- the surface stands still in neighbourhoods
  have hS {p : ℝ × Y} (hp : p.1 < a + 1 / 8 ∨ e + 7 / 8 < p.1 ∨
      p.2 ∉ φ k '' closedBall 0 (19 / 20)) : p ∈ E.zeros ↔ p.2 ∈ L v := by
    by_cases hp1 : p.2 ∈ φ k '' closedBall 0 1
    · obtain ⟨t, y⟩ := p
      obtain ⟨q, hq, rfl⟩ := hp1
      rw [mem_closedBall_zero_iff] at hq
      rw [hE' t q hq, hmem (hq.trans one_le_two)]
      rcases hp with hp | hp | hp
      · rw [turnEquation_of_le _ ((min_le_left _ _).trans (by linarith))]
      · rw [turnEquation_of_le _ ((min_le_right _ _).trans (by linarith))]
      · have h1 : 7 / 8 ≤ ‖q‖ ^ 2 := by
          have h2 : 19 / 20 < ‖q‖ := not_le.1 fun h => hp ⟨q, mem_closedBall_zero_iff.2 h, rfl⟩
          nlinarith
        exact (turnEquation_eq_zero_iff_ray 1 (x := (_, q)) h1).trans
          (turnEquation_eq_zero_iff_ray 1 (x := (0, q)) h1).symm
    · exact hE p hp1
  have hO : Iio e ×ˢ (φ k '' ball 0 (5 / 4)) ⊆ Iic e ×ˢ (φ k '' closedBall 0 (5 / 4)) :=
    prod_mono Iio_subset_Iic_self (image_mono ball_subset_closedBall)
  obtain ⟨E', hEE', h1⟩ := ConeStructure.exists_agreeSet E.isSubmanifoldAt (κ := Bool)
    (C := fun i => cond i S M)
    (A := fun i => cond i {p | p.1 ≤ a ∨ c ≤ p.1 ∨ p.2 ∉ φ k '' ball 0 1}
      (Iic b ×ˢ (φ k '' closedBall 0 1)))
    (O := fun i => cond i ({p | p.1 < a + 1 / 8 ∨ e + 7 / 8 < p.1 ∨
      p.2 ∉ φ k '' closedBall 0 (19 / 20)} ∩ (S.agreeSet M ∪
        (Iic e ×ˢ (φ k '' closedBall 0 (5 / 4)))ᶜ)) (Iio e ×ˢ (φ k '' ball 0 (5 / 4))))
    (Bool.rec (isClosed_Iic.prod (hB 1)) ((isClosed_le continuous_fst continuous_const).union
      ((isClosed_le continuous_const continuous_fst).union
        ((hU 1).isClosed_compl.preimage continuous_snd))))
    (Bool.rec (isOpen_Iio.prod (hU _)) (((isOpen_lt continuous_fst continuous_const).union
      ((isOpen_lt continuous_const continuous_fst).union
        ((hB _).isOpen_compl.preimage continuous_snd))).inter
          ((S.isOpen_agreeSet M).union (isClosed_Iic.prod (hB _)).isOpen_compl)))
    (Bool.rec (prod_mono (Iic_subset_Iio.2 hbe) (image_mono (closedBall_subset_ball (by norm_num))))
      fun p hp => ⟨hp.imp (fun h => by linarith) (Or.imp (fun h => by linarith) fun h h' =>
        h (image_mono (closedBall_subset_ball (by norm_num)) h')), by
          refine or_iff_not_imp_right.2 fun h => ?_
          obtain ⟨t, y⟩ := p
          obtain ⟨ht, q, hq, rfl⟩ := not_not.1 h
          refine hMS (by linarith [mem_closedBall_zero_iff.1 hq]) (hp.imp_right fun h => ?_)
          rcases h with h | h
          exacts [absurd (h.trans ht) (by linarith),
            not_lt.1 fun h' => h ⟨q, mem_ball_zero_iff.2 h', rfl⟩]⟩)
    (Bool.rec (fun p ⟨ht, q, hq, h⟩ => by
      obtain ⟨t, y⟩ := p
      obtain rfl := h
      exact hM0 ht (by linarith [mem_ball_zero_iff.1 hq])) fun p hp => hS hp.1)
    (by
      rintro (_ | _) (_ | _) h p hp
      exacts [(h rfl).elim, ConeStructure.agreeSet_comm.le (hp.2.2.resolve_right (not_not.2
          (hO hp.1))), hp.1.2.resolve_right (not_not.2 (hO hp.2)), (h rfl).elim])
    ((isCompact_Icc (a := a) (b := c)).prod isCompact_univ |>.of_isClosed_subset
      isOpen_interior.isClosed_compl fun p hp => by
        refine ⟨⟨?_, ?_⟩, trivial⟩ <;> by_contra h2 <;> refine hp (mem_interior_iff_mem_nhds.2 ?_)
        · filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds (not_le.1 h2)]
            with q hq using mem_iUnion.2 ⟨true, .inl hq.le⟩
        · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds (not_le.1 h2)]
            with q hq using mem_iUnion.2 ⟨true, .inr (.inl hq.le)⟩)
  refine ⟨E', hEE', h1 true, fun {t q l} ht hq hl => ?_⟩
  have h2 : (t, φ k q) ∈ M.agreeSet E' := by
    rcases le_or_gt ‖q‖ 1 with hq1 | hq1
    · exact h1 false (mk_mem_prod ht ⟨q, mem_closedBall_zero_iff.2 hq1, rfl⟩)
    · refine ConeStructure.mem_agreeSet_trans (ConeStructure.agreeSet_comm.le
        (hMS hq (.inr hq1.le))) (h1 true (.inr (.inr fun ⟨q', hq', h⟩ => ?_)))
      rw [mem_ball_zero_iff] at hq'
      linarith [hq2 hq hq'.le h]
  obtain ⟨l', hl'⟩ := M.exists_mem_source (t, φ k q)
  exact ((ConeStructure.isConformalAt_of_mem_agreeSet h2 hl' hl).comp (φ := Prod.map id (φ k))
    (x := (t, q)) (isLocalDiffeomorph_prodMap_ball hL).contMDiff).trans (hM hq hl')

end Equations

/-- The end of a tongue keeps within the ball of radius `3 / 2`. -/
private theorem norm_smul_lt_of_isTongueEnd
    {β : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {ε m : ℝ}
    {Ψ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {r : EuclideanSpace ℝ (Fin 3) → ℝ} (hr : IsTongueEnd β ε m Ψ r)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ m) : ‖r p • p‖ < 3 / 2 :=
  hr.norm_lt p

variable {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {ι : Type}
  {U : ι → Set (ℂ × EuclideanSpace ℝ (Fin 3))} {f : ι → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ}
  {N M : ℕ} {X : SaddleCube N} {k : Fin N}

/-- **A change and the way back** happen in a host.  In the ball the link shows the picture `d - 1`.
The change takes place at the time `a`.  Between the times `b` and `c` it is undone. -/
theorem SaddleCube.Realization.exists_isHostChange_of_isMap (R : X.Realization M)
    (hR : IsAngular h U f R.saddles) {v : Fin N → Fin 3} (hv : v k = 1) {d : ZMod 3} {ε m : ℝ}
    (hε : ε ≠ 0) (hm : 1 ≤ m) {Ψ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΨ : IsHost (R.slice v).bundle sphereFrame (R.equations.cone v) (R.homeo v) ε m Ψ)
    {r : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hr : IsTongueEnd (X.ball k ∘ Knot.saddleTurn (1 - d)) ε m Ψ r) {a b c e s s' : ℝ}
    (hsa : s + 1 < a) (hab : a + 1 < b) (hbe : b < e) (hec : e + 1 < c) (hcs : c + 1 < s')
    {D : Set (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {n : (R.slice v).homology →+ (R.slice v).homology}
    (hn : (R.linkSlice v).IsMap (R.linkSlice v) D (s + 1) (s' - 1) n)
    (hD : ∀ t ∈ Icc (s + 1) (s' - 1), ∀ y ∉ X.ball k '' closedBall 0 1,
      (t, y) ∈ D ↔ y ∈ (X.link v).link.carrier)
    (hD' : ∀ t ∈ Icc (s + 1) (s' - 1), ∀ q, ‖q‖ ≤ 1 →
      ((t, X.ball k q) ∈ D ↔ turnEquation 1 (min (t - a) (e + 1 - t), q) = 0)) :
    ∃ (E : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold E) 4)
      (F : QuaternionBundle T),
      IsHostChange (R.slice v).bundle F sphereFrame (R.homeo v) ε m Ψ a c ∧
      (∀ t p l, t < b → ‖p‖ ≤ m → (t, Ψ (tonguePoint ε p)) ∈ E.source l →
        IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
          (fun x => E.equation l (x.1, Ψ (tonguePoint ε x.2)))
          (fun x => R.saddles.moving (d - 1) (x.1 - a, x.2)) (t, p)) ∧
      (∀ t p l, c < t ∨ 1 < ‖p‖ → ‖p‖ ≤ m → (t, Ψ (tonguePoint ε p)) ∈ E.source l →
        IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
          (fun x => E.equation l (x.1, Ψ (tonguePoint ε x.2)))
          (fun x => R.saddles.still (d - 1) x.2) (t, p)) ∧
      ∃ (B : Bordism (fun _ : Unit => R.slice v) fun _ : Unit => R.slice v)
        (i : OpenPartialHomeomorph B.Space (ConeManifold E)), i.source = univ ∧
        i.target = Ioo s s' ×ˢ univ ∧ B.bundle.AgreesAlong F.toMetricBundle i ∧
        (∀ p, p.1 < 0 → (i (B.incoming () p)).1 < s + 1) ∧
        (∀ p, 0 < p.1 → s' - 1 < (i (B.outgoing () p)).1) ∧ B.IsMap n := by
  have hX := X.isSaddleCube
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have hB : IsClosed (X.ball k '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image (hX.isLocalDiffeomorph k).contMDiff.continuous).isClosed
  have hBi : InjOn (X.ball k) (Metric.ball 0 (3 / 2)) := (hX.injOn k).mono
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
  have hΨB {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ m) :
      Ψ (tonguePoint ε p) = X.ball k (Knot.saddleTurn (1 - d) (r p • p)) :=
    hr.eventually_eq.self_of_nhdsSet p (mem_closedBall_zero_iff.2 hp)
  have hrp {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ m) :
      ‖Knot.saddleTurn (1 - d) (r p • p)‖ < 3 / 2 := by
    rw [LinearIsometryEquiv.norm_map]
    exact norm_smul_lt_of_isTongueEnd hr hp
  -- the equations of the surface
  obtain ⟨-, ⟨-, E₀, hE₀, -, hE₀D, -⟩, -⟩ := id hn
  have h0 (t : ℝ) : t ∈ Icc (s + 1) (s' - 1) ∨ (t < s + 1 ∨ s' - 1 < t) := by
    by_contra! h
    exact h.1 h.2
  have h1 {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hp : p.1 < s + 1 ∨ s' - 1 < p.1) :
      p ∈ E₀.zeros ↔ p.2 ∈ (X.link v).link.carrier :=
    ConeStructure.mem_zeros_iff_of_mem_stillSet (hp.elim (fun hp => hE₀.early ⟨hp.le, trivial⟩)
      fun hp => hE₀.late ⟨hp.le, trivial⟩)
  obtain ⟨E, hE₀E, hE, hEQ⟩ := exists_coneStructure R.equations hX hv hab hbe hec (E := E₀)
    (fun p hp => (h0 p.1).elim (fun h => (hE₀D p h).trans (hD p.1 h p.2 hp)) h1) fun t q hq => by
      rcases h0 t with h | h
      · exact (hE₀D _ h).trans (hD' t h q hq)
      · rw [h1 h, hX.mem_iff v k (by linarith), hv, turnEquation_of_le 1 (t := min _ _)]
        · exact .rfl
        · exact h.elim (fun h => (min_le_left _ _).trans (by linarith))
            fun h => (min_le_right _ _).trans (by linarith)
  -- the bundle
  have hGE : univ ×ˢ closure R.ground.region ⊆ R.ground.link.stillSet E := fun p hp =>
    ConeStructure.mem_stillSet_of_mem_agreeSet (R.subset_agreeSet v hp.2)
      (hE (.inr (.inr fun h => disjoint_left.1 (R.disjoint_region k) hp.2 (image_mono
        (ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two)) h))))
  obtain ⟨T, F, hF, hFE⟩ := (R.linkSlice v).exists_isTotal hGE
    ((isClosed_le continuous_fst continuous_const).union
      ((isClosed_le continuous_const continuous_fst).union
        (((hX.isLocalDiffeomorph k).isOpenMap _ isOpen_ball).isClosed_compl.preimage
          continuous_snd))) hE
  have hFE {p : ℝ × (R.slice v).Space} (hp : p.1 < a ∨ c < p.1 ∨
      R.homeo v p.2 ∉ X.ball k '' closedBall 0 1) := hFE p (hp.imp le_of_lt (Or.imp le_of_lt
        fun h h' => h (image_mono ball_subset_closedBall h')))
  obtain ⟨B, i, hi, hn⟩ := hn.exists_isEmbedded_of_isTotal hGE (fun p hp => hE₀E ▸ hE₀D p hp)
    (fun p hp => hE (hp.imp (fun hp => show p.1 ≤ a by linarith) fun hp => .inl
      (show c ≤ p.1 by linarith))) hF fun p hp => hFE (hp.imp (fun hp => by linarith) fun hp =>
        .inl (by linarith))
  have hO : IsOpen {p : ℝ × (R.slice v).Space | p.1 < a ∨ c < p.1 ∨
      R.homeo v p.2 ∉ X.ball k '' closedBall 0 1} := (isOpen_lt continuous_fst
    continuous_const).union ((isOpen_lt continuous_const continuous_fst).union
      (hB.isOpen_compl.preimage ((R.homeo v).continuous.comp continuous_snd)))
  refine ⟨E, T, F, R.isHostChange_of_isTotal hΨ hr hm hF
    (j := ((Homeomorph.refl ℝ).prodCongr (R.homeo v)).toOpenPartialHomeomorph.restrOpen _ hO)
    (fun _ _ => rfl) (.of_forall fun p hp => (hFE hp.2).1) (.of_forall fun p hp => (hFE hp.2).2)
    fun t _ x hx => ⟨trivial, or_iff_not_imp_left.2 fun h2 => or_iff_not_imp_left.2 fun h3 => ?_⟩,
    fun t p l ht hp hl => ?_, fun t p l ht hp hl => ?_, B, i, hi.source_eq, ?_, hi.agreesAlong,
    fun p hp => ?_, fun p hp => ?_, hn⟩
  · rw [(R.homeo v).apply_symm_apply]
    exact hx ⟨not_lt.1 h2, not_lt.1 h3⟩
  · refine hR.isConformalAt_moving_tongue hr (hX.isLocalDiffeomorph k) hBi
      hΨ.isLocalDiffeomorph.contMDiff hp ?_
    rw [show d - 1 + (1 - d) + 1 = 1 by ring]
    exact hEQ ht.le (hrp hp) (hΨB hp ▸ hl)
  · have h2 : (t, Ψ (tonguePoint ε p)) ∈ (R.equations.cone v).stillSet E := hE (ht.elim
      (fun ht => .inr (.inl ht.le)) fun hp1 => .inr (.inr fun ⟨q, hq, h⟩ => ?_))
    · have h3 : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
          fun x : ℝ × EuclideanSpace ℝ (Fin 3) => (x.1, Ψ (tonguePoint ε x.2)) :=
        contDiff_fst.contMDiff.prodMk ((hΨ.isLocalDiffeomorph_tongue hε).contMDiff.comp
          contDiff_snd.contMDiff)
      exact ((ConeStructure.isConformalAt_of_mem_agreeSet ((ConeStructure.stillSet_eq
        surjective_mfderiv_snd).le h2) (k := ()) trivial hl).comp (x := (t, p)) h3).trans
          ((R.showsPicture hΨ hr hR (hv.trans (add_sub_cancel d 1).symm) p () hp trivial).comp
            (φ := Prod.snd) (x := (t, p)) contDiff_snd.contMDiff)
    · rw [hΨB hp] at h
      rw [hBi (ball_subset_ball (by norm_num) hq) (mem_ball_zero_iff.2 (hrp hp)) h,
        mem_ball_zero_iff, LinearIsometryEquiv.norm_map] at hq
      exact hq.not_ge (hr.one_le hp1.le)
  · rw [hi.target_eq, add_sub_cancel_right, sub_add_cancel]
  · refine (congrArg Prod.fst (hi.incoming () p hp)).trans_lt ?_
    show s + 1 - 1 + 1 / 2 * (1 - p.1)⁻¹ < s + 1
    linarith [inv_lt_one_of_one_lt₀ (show 1 < 1 - p.1 by linarith)]
  · refine lt_of_lt_of_eq ?_ (congrArg Prod.fst (hi.outgoing () p hp)).symm
    show s' - 1 < s' - 1 + 1 + 1 / 2 * -(1 + p.1)⁻¹
    linarith [inv_lt_one_of_one_lt₀ (show 1 < 1 + p.1 by linarith)]

end FurtherProofs.SingularCube
