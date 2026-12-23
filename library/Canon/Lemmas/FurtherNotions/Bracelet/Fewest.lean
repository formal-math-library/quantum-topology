/-
A loop with the fewest crossings among those with a given holonomy.
-/
import Canon.Lemmas.CurveDiagram.HomotopicTrans
import Canon.Lemmas.FurtherNotions.Bracelet.Contraction
import Canon.Lemmas.FurtherNotions.Bracelet.LoopHolonomy
import Canon.Lemmas.FurtherNotions.Bracelet.Turns
import Canon.Lemmas.Surface.FundamentalGroupTorsion
import Canon.FurtherNotions.Agreement.TautBracelet

/-!
# Bracelets with the fewest crossings

If some loop of a diagram has the `k`-th power of the holonomy of a simple loop `L`, then so has a
taut one: a loop with the fewest crossings in its homotopy class.

* `FurtherNotions.Bracelet.exists_loopHolonomy_of_homotopic`: homotopic loops have the same holonomy, up
  to the direction.
* `FurtherNotions.Bracelet.isTrivialComponent_of_loopHolonomy_pow`: a loop contracts if some power of it
  does.
* `FurtherNotions.Bracelet.exists_isTautBracelet_of_loopHolonomy`: the taut loop.
-/

open Set Function Path.Homotopic.Quotient FundamentalGroup
open scoped Manifold ContDiff

namespace FurtherNotions.Bracelet

/-- The turns of a closed curve from two points are conjugate. -/
theorem exists_trans_track_turn {X : Type*} [TopologicalSpace X] {g : C(ℝ, X)} (hg : Periodic g 1)
    {x y : X} (h0 : g 0 = x) (h1 : g 1 = x) {a b : ℝ} (ha : g a = y) (hb : g b = y)
    (hab : b = a + 1) :
    ∃ p : Path.Homotopic.Quotient x y,
      (track g 0 1 h0 h1).trans p = p.trans (track g a b ha hb) := by
  subst hab
  refine ⟨track g 0 a h0 ha, ?_⟩
  have h : track g 0 a h0 ha = track g 1 (a + 1) h1 hb :=
    track_eq_of_forall (φ := fun u => u * a) (ψ := fun u => u * a + 1) (by fun_prop) (by fun_prop)
      (by simp) (by simp) (by simp) (by simp) _ _ _ _ fun u _ => (hg _).symm
  rw [track_trans, h, track_trans]

section Conjugate

variable {X : Type*} [TopologicalSpace X] {x y z : X} {T : Path.Homotopic.Quotient x x}
  {T' : Path.Homotopic.Quotient y y} {p : Path.Homotopic.Quotient x y}

/-- The inverses of conjugate loops are conjugate. -/
theorem symm_trans_eq (h : T.trans p = p.trans T') : T.symm.trans p = p.trans T'.symm := by
  have h1 : T.symm.trans ((T.trans p).trans T'.symm) = T.symm.trans ((p.trans T').trans T'.symm) :=
    by rw [h]
  rwa [trans_assoc T p, ← trans_assoc T.symm, symm_trans, refl_trans, trans_assoc p, trans_symm,
    trans_refl, eq_comm] at h1

/-- Conjugate loops are conjugate in the other direction. -/
theorem trans_symm_eq (h : T.trans p = p.trans T') : T'.trans p.symm = p.symm.trans T := by
  have h1 : p.symm.trans ((T.trans p).trans p.symm) = p.symm.trans ((p.trans T').trans p.symm) := by
    rw [h]
  rwa [trans_assoc T p, trans_symm, trans_refl, trans_assoc p, ← trans_assoc p.symm, symm_trans,
    refl_trans, eq_comm] at h1

/-- Conjugate loops give the same element of the fundamental group at a third point. -/
theorem trans_trans_symm_eq (h : T.trans p = p.trans T') (q : Path.Homotopic.Quotient z x) :
    (q.trans p).trans (T'.trans (q.trans p).symm) = q.trans (T.trans q.symm) := by
  have h1 : (q.trans p).symm = p.symm.trans q.symm := by
    obtain ⟨q, rfl⟩ := mk_surjective q
    obtain ⟨p, rfl⟩ := mk_surjective p
    rw [← mk_trans, ← mk_symm, ← mk_symm, ← mk_symm, ← mk_trans, Path.trans_symm]
  rw [h1, ← trans_assoc T', trans_symm_eq h, trans_assoc q, trans_assoc p.symm, ← trans_assoc p,
    trans_symm, refl_trans]

end Conjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S}

/-- **Homotopic loops have the same holonomy**, up to the direction. -/
theorem exists_loopHolonomy_of_homotopic {D D' : CurveDiagram I S P} (h : D.Homotopic D')
    (hD : D'.IsLoop) (j : Fin D.nL) (j' : Fin D'.nL) {x : ((P : Set S)ᶜ : Set S)}
    (ε : Path x (D.loopPath j).1) :
    ∃ ε' : Path x (D'.loopPath j').1, D'.loopHolonomy j' ε' = D.loopHolonomy j ε ∨
      (D'.loopHolonomy j' ε')⁻¹ = D.loopHolonomy j ε := by
  obtain ⟨d⟩ := h
  obtain ⟨σA, σL, hσ⟩ := d.one
  obtain ⟨ρ, -, hρ, hρ1⟩ := hσ (.inr j)
  have hj : σL j = j' := Fin.ext (by have := hD.2; omega)
  obtain ⟨f, hf, hfD⟩ := exists_loopCurve D j
  obtain ⟨g, hg, hgD⟩ := exists_loopCurve D' j'
  have f0 : f 0 = (D.loopPath j).1 := Subtype.ext (hfD 0)
  have f1 : f 1 = (D.loopPath j).1 := by rw [← f0, ← hf 0, zero_add]
  have g0 : g 0 = (D'.loopPath j').1 := Subtype.ext (hgD 0)
  have g1 : g 1 = (D'.loopPath j').1 := by rw [← g0, ← hg 0, zero_add]
  let pr : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hprc : Continuous pr := continuous_projIcc
  have hpr : ∀ u (hu : u ∈ Icc (0 : ℝ) 1), (pr u : ℝ) = u := fun u hu => by
    rw [show pr u = ⟨u, hu⟩ from projIcc_of_mem _ hu]
  let F : C(ℝ × ℝ, ((P : Set S)ᶜ : Set S)) := ⟨fun p => ⟨d.F (.inr j) (pr p.1, p.2),
    d.notMem_loop j (pr p.1).2 _⟩, ((d.continuousOn (.inr j)).comp_continuous (by fun_prop)
      fun p => ⟨(pr p.1).2, trivial⟩).subtype_mk _⟩
  let gρ : C(ℝ, ((P : Set S)ᶜ : Set S)) := g.comp ⟨ρ, ρ.continuous⟩
  have l0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have l1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hρ01 : ρ 1 = ρ 0 + 1 ∨ ρ 0 = ρ 1 + 1 := by
    rcases hρ rfl with h | h
    · exact .inl (by rw [← h, zero_add])
    · have h1 := h 0
      rw [zero_add] at h1
      exact .inr (by linarith)
  have hgρ : gρ 1 = gρ 0 := by
    change g (ρ 1) = g (ρ 0)
    rcases hρ01 with h | h
    · rw [h, hg]
    · rw [h, hg]
  obtain ⟨q, hq⟩ := exists_trans_track_eq (F := F) (f := f) (g := gρ) (fun r _ => Subtype.ext (by
      have := d.periodic j (pr r) 0
      rw [zero_add] at this
      exact this.symm)) (fun u _ => Subtype.ext (by
      change d.F (.inr j) (pr 0, u) = f u
      rw [hpr 0 l0, hfD]
      exact d.zero _ _ trivial)) (fun u _ => Subtype.ext (by
      change d.F (.inr j) (pr 1, u) = g (ρ u)
      rw [hpr 1 l1, hgD, ← hj]
      exact hρ1 _ trivial)) f0 f1 rfl hgρ
  -- one turn of `D` is conjugate to one turn of `D'` or of its reverse
  obtain ⟨q', G, hq', hG⟩ : ∃ (q' : Path.Homotopic.Quotient (D.loopPath j).1 (D'.loopPath j').1)
      (G : Path.Homotopic.Quotient (D'.loopPath j').1 (D'.loopPath j').1),
      (track f 0 1 f0 f1).trans q' = q'.trans G ∧
        (G = track g 0 1 g0 g1 ∨ G = (track g 0 1 g0 g1).symm) := by
    have e : track gρ 0 1 rfl hgρ = track g (ρ 0) (ρ 1) rfl hgρ :=
      track_eq_of_forall (φ := fun u => u) (ψ := ρ) (by fun_prop) ρ.continuous rfl rfl rfl rfl _ _ _
        _ fun u _ => rfl
    have e' : ∀ {G : Path.Homotopic.Quotient (D'.loopPath j').1 (D'.loopPath j').1} {p},
        G.trans p = p.trans (track gρ 0 1 rfl hgρ) →
          (track f 0 1 f0 f1).trans (q.trans p.symm) = (q.trans p.symm).trans G := fun h => by
      rw [← trans_assoc, hq, trans_assoc, trans_symm_eq h, trans_assoc]
    rcases hρ01 with h | h
    · obtain ⟨p, hp⟩ := exists_trans_track_turn hg g0 g1 (y := gρ 0) rfl hgρ h
      exact ⟨_, _, e' (hp.trans (congrArg p.trans e.symm)), .inl rfl⟩
    · obtain ⟨p, hp⟩ := exists_trans_track_turn hg g0 g1 (y := gρ 0) hgρ rfl h
      exact ⟨_, _, e' ((symm_trans_eq hp).trans
        (congrArg p.trans ((track_symm _ _ _).trans e.symm))), .inr rfl⟩
  obtain ⟨ε', hε⟩ := mk_surjective ((Path.Homotopic.Quotient.mk ε).trans q')
  refine ⟨ε', ?_⟩
  have key := trans_trans_symm_eq hq' (Path.Homotopic.Quotient.mk ε)
  rw [← hε] at key
  rw [loopHolonomy_eq hfD ε f0 f1, loopHolonomy_eq hgD ε' g0 g1, ← map_inv]
  rcases hG with rfl | rfl
  · exact .inl key
  · exact .inr key

/-- A trivial loop has trivial holonomy. -/
theorem loopHolonomy_eq_one {D : CurveDiagram I S P} {j : Fin D.nL}
    (h : D.IsTrivialComponent (.inr j)) {x : ((P : Set S)ᶜ : Set S)}
    (ε : Path x (D.loopPath j).1) : D.loopHolonomy j ε = 1 := by
  obtain ⟨F, y, hF0, hF1, hper⟩ := exists_contraction h
  obtain ⟨f, hf, hfD⟩ := exists_loopCurve D j
  have f0 : f 0 = (D.loopPath j).1 := Subtype.ext (hfD 0)
  have f1 : f 1 = (D.loopPath j).1 := by rw [← f0, ← hf 0, zero_add]
  obtain ⟨q, hq⟩ := exists_trans_track_eq (F := F) (f := f) (g := .const ℝ y) (x := _) (y := y)
    (fun r _ => by have := hper r 0; rw [zero_add] at this; exact this.symm)
    (fun u _ => Subtype.ext ((hF0 u).trans (hfD u).symm)) (fun u _ => hF1 u) f0 f1 rfl rfl
  have e : track (.const ℝ y) 0 1 rfl rfl = Path.Homotopic.Quotient.refl y :=
    track_eq_mk (.const ℝ y) rfl rfl (Path.segment 0 1) (Path.refl _) fun _ => rfl
  have hq' : (track f 0 1 f0 f1).trans q = q :=
    hq.trans ((congrArg q.trans e).trans (trans_refl q))
  have h1 : track f 0 1 f0 f1 = Path.Homotopic.Quotient.refl _ := by
    rw [← trans_refl (track f 0 1 f0 f1), ← trans_symm q, ← trans_assoc, hq']
  rw [loopHolonomy_eq hfD ε f0 f1, h1]
  exact map_one _

section Surface

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] {P : Finset S}

/-- **A loop contracts if some power of it does.** -/
theorem isTrivialComponent_of_loopHolonomy_pow (o : Manifold.Orientation (𝓡∂ 2) S)
    {L : CurveDiagram (𝓡∂ 2) S P} (hL : L.IsLoop) {i : Fin L.nL} {x : ((P : Set S)ᶜ : Set S)}
    (δ : Path x (L.loopPath i).1) {k : ℕ} (hk : k ≠ 0) (h : L.loopHolonomy i δ ^ k = 1) :
    L.IsTrivialComponent (.inr i) := by
  obtain ⟨hc, -⟩ := isLoopCurve_path hL i
  let U : TopologicalSpace.Opens S := ⟨(𝓡∂ 2).interior S \ (P : Set S),
    (ModelWithCorners.isOpen_interior (I := 𝓡∂ 2) (M := S) (n := ∞) (by simp)).sdiff
      P.finite_toSet.isClosed⟩
  let g : C(ℝ, U) := ⟨fun r => ⟨L.path (.inr i) r, hc.mem r⟩, hc.contMDiff.continuous.subtype_mk _⟩
  have hg : Periodic g 1 := fun r => Subtype.ext (hc.periodic r)
  have g1 : g 1 = g 0 := by simpa using hg 0
  have gk : g k = g 0 := by rw [← hg.nat_mul_eq k, mul_one]
  -- the contraction of `k` turns off the marked points
  obtain ⟨g', hg', hgL⟩ := exists_loopCurve L i
  have g0' : g' 0 = (L.loopPath i).1 := Subtype.ext (hgL 0)
  have gk' : g' k = (L.loopPath i).1 := by rw [← g0', ← hg'.nat_mul_eq k, mul_one]
  rw [loopHolonomy_pow_eq hg' hgL δ k g0' gk', MulEquiv.map_eq_one_iff] at h
  have h' : track g' 0 k g0' gk' = Path.Homotopic.Quotient.refl _ := h
  let γ : Path (0 : ℝ) k := ⟨⟨fun u : unitInterval => k * u, by fun_prop⟩, by simp, by simp⟩
  rw [← mk_push g' g0' gk' γ, ← mk_refl] at h'
  obtain ⟨K⟩ := Path.Homotopic.Quotient.eq.1 h'
  let F : unitInterval × unitInterval → S := fun p => (K (unitInterval.symm p.1, p.2)).1
  have hF0 : ∀ s : unitInterval, F (0, s) = g 0 := fun s => by
    change (K (unitInterval.symm 0, s)).1 = _
    rw [unitInterval.symm_zero, K.apply_one]
    rfl
  have hF1 : ∀ s : unitInterval, F (1, s) = g (k * s) := fun s => by
    change (K (unitInterval.symm 1, s)).1 = _
    rw [unitInterval.symm_one, K.apply_zero]
    exact hgL _
  have hFp : ∀ t, F (t, 0) = F (t, 1) := fun t =>
    congrArg Subtype.val ((K.source _).trans (K.target _).symm)
  obtain ⟨q, hq⟩ := exists_trans_track_turns (S := S) (P := P) (U := U) rfl (f := .const ℝ (g 0))
    (fun _ => rfl) hg (k := k) (F := F) (by fun_prop) hF0 hF1 hFp (fun p => (K _).2) (x := g 0)
    (y := g 0) rfl rfl rfl gk
  -- so `k` turns contract in the interior off the marked points, and one turn does
  have hk1 : track g 0 k rfl gk = Path.Homotopic.Quotient.refl _ := by
    have e : track (.const ℝ (g 0)) 0 1 rfl rfl = Path.Homotopic.Quotient.refl (g 0) :=
      track_eq_mk (.const ℝ (g 0)) rfl rfl (Path.segment 0 1) (Path.refl _) fun _ => rfl
    have hq' : q = q.trans (track g 0 k rfl gk) :=
      (refl_trans q).symm.trans ((congrArg (fun T => T.trans q) e).symm.trans hq)
    rw [← refl_trans (track g 0 k rfl gk), ← symm_trans q, trans_assoc, ← hq']
  have : BoundarylessManifold (𝓡∂ 2) U :=
    ⟨fun y => (𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.2 y.2.1⟩
  have h1 : fromPath (track g 0 1 rfl g1) = 1 := Surface.eq_one_of_pow_eq_one (o.restrictOpens U) hk
    (by rw [fromPath_track_pow hg rfl g1 k gk, hk1]; rfl)
  refine isTrivialComponent_of_track (U := U) (fun p hp h => h.2 hp) (f := g) (fun _ => rfl)
    (s := 0) (x := g 0) rfl (by rw [zero_add, g1]) ?_
  rw [← show track g 0 1 rfl g1 = Path.Homotopic.Quotient.refl _ from h1]
  congr 1
  exact zero_add _

/-- **A taut loop with a given holonomy.** Let a loop have the `k`-th power of the holonomy of a
simple loop `L`.  Then a loop with the fewest crossings in its homotopy class is a `k`-th bracelet
of `L`. -/
theorem exists_isTautBracelet_of_loopHolonomy (o : Manifold.Orientation (𝓡∂ 2) S)
    {L D : CurveDiagram (𝓡∂ 2) S P} (hL : L.IsLoop) (hs : L.IsSimple) {k : ℕ} (hk : 0 < k)
    (hD : D.IsLoop) {i : Fin L.nL} {j : Fin D.nL} {x : ((P : Set S)ᶜ : Set S)}
    {δ : Path x (L.loopPath i).1} {ε : Path x (D.loopPath j).1}
    (h : D.loopHolonomy j ε = L.loopHolonomy i δ ^ k) : ∃ D', IsTautBracelet L k D' := by
  obtain ⟨D', hD', hmin⟩ := (measure fun D' : CurveDiagram (𝓡∂ 2) S P => D'.cross.ncard).wf.has_min
    {D' | D.Homotopic D'} ⟨D, CurveDiagram.homotopic_refl D⟩
  have hl : D'.IsLoop := ⟨hD'.nA_eq ▸ hD.1, hD'.nL_eq ▸ hD.2⟩
  obtain ⟨ε', hε⟩ := exists_loopHolonomy_of_homotopic hD' hl j ⟨0, by rw [hl.2]; exact one_pos⟩ ε
  refine ⟨D', hk, hL, hs, hl, ⟨fun ⟨D'', h1, h2⟩ => hmin D'' (hD'.trans h1) h2, fun ⟨c, hc⟩ => ?_⟩,
    i, _, x, δ, ε', by rwa [← h]⟩
  obtain ⟨j' | j', hj⟩ := hD'.exists_isTrivialComponent hc
  · exact absurd j'.2 (by simp [hD.1])
  obtain rfl : j' = j := Fin.ext (by have := hD.2; omega)
  exact hs.2 _ (isTrivialComponent_of_loopHolonomy_pow o hL δ hk.ne'
    (h.symm.trans (loopHolonomy_eq_one hj ε)))

end Surface

end FurtherNotions.Bracelet
