/-
A point of a surface is pushed along any loop, other points and the disc about it being fixed.
-/
import Canon.Bridge.Proofs.Heegaard.Waldhausen.SphereIsotopy
import Canon.Lemmas.Manifold.PathAvoidThin

/-!
# Pushing a disc along a loop

A point of an oriented surface is pushed along a given loop by a diffeomorphism that is the identity
near finitely many other points and, at the end, near the point. It carries a path from one of the
other points to the path followed by the loop.

## Main definitions

* `FurtherProofs.FloerNaturality.Drags`: a diffeomorphism moves a point along a path.

## Main results

* `FurtherProofs.FloerNaturality.exists_drags_loop`: a disc is pushed along a loop.
-/

open Set Filter Topology Manifold Canon
open scoped ContDiff unitInterval

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

/-- A coordinate ball is connected. -/
theorem isPreconnected_chartBall {a : M} {r : ℝ}
    (hr : Metric.ball (extChartAt (𝓡 2) a a) r ⊆ (extChartAt (𝓡 2) a).target) :
    IsPreconnected (chartBall 2 a r) :=
  isPreconnected_of_forall_pair fun x hx y hy => by
    obtain ⟨p, hp⟩ := exists_path_segment hr hx hy
    exact ⟨range p, range_subset_iff.2 fun t => (hp t).1, ⟨0, p.source⟩, ⟨1, p.target⟩,
      isPreconnected_range p.continuous⟩

variable {P : Set M} {x y z : M}

variable (P) in
/-- A diffeomorphism that fixes the points of `P` during an isotopy moves `x` along the path: it
adds the path to the paths that come from `P`. -/
def Drags (Φ : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M) (q : Path x y) : Prop :=
  IsIsotopicToIdIn (𝓡 2) Pᶜ Φ ∧ Φ x = y ∧ ∀ z ∈ P, ∀ (p : Path z x) (p' : Path z y),
    (∀ t, p' t = Φ (p t)) → p'.Homotopic (p.trans q)

/-- Near the points of a closed set that is kept during the isotopy nothing moves. -/
theorem Drags.eventually_eq [T2Space M] {Φ : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M} {q : Path x y} (h : Drags P Φ q)
    (hz : z ∈ P) : ∀ᶠ w in 𝓝 z, Φ w = w :=
  h.1.eventually_eq_self fun h => h hz

/-- One path after another. -/
theorem Drags.trans {Φ Φ' : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M} {q : Path x y} {q' : Path y z} (h : Drags P Φ q)
    (h' : Drags P Φ' q') : Drags P (Φ.trans Φ') (q.trans q') := by
  obtain ⟨h1, rfl, h3⟩ := h
  obtain ⟨h1', rfl, h3'⟩ := h'
  refine ⟨h1'.comp h1, rfl, fun w hw p p' hp => ?_⟩
  have hw' : Φ w = w := h1.apply_of_notMem fun h => h hw
  have hp₁ := h3 w hw p ((p.map Φ.continuous).cast hw'.symm rfl) fun t => rfl
  have hp₂ := h3' w hw ((p.map Φ.continuous).cast hw'.symm rfl) p' hp
  exact hp₂.trans ((hp₁.hcomp (.refl _)).trans ⟨Path.Homotopy.transAssoc p q q'⟩)

/-- Homotopic paths. -/
theorem Drags.of_homotopic {Φ : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M} {q q' : Path x y} (h : Drags P Φ q)
    (hq : q.Homotopic q') : Drags P Φ q' :=
  ⟨h.1, h.2.1, fun w hw p p' hp => (h.2.2 w hw p p' hp).trans ((Path.Homotopic.refl _).hcomp hq)⟩

/-- Dragging does not see the names of the ends. -/
theorem Drags.of_cast {Φ : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M} {x' y' : M} {q : Path x y} {hx : x' = x} {hy : y' = y}
    (h : Drags P Φ (q.cast hx hy)) : Drags P Φ q := by
  subst hx hy
  exact h

/-- A push in a coordinate ball moves a point along any path in the ball. -/
theorem drags_of_chartBall {a : M} {r : ℝ}
    (hr : Metric.ball (extChartAt (𝓡 2) a a) r ⊆ (extChartAt (𝓡 2) a).target)
    (hP : chartBall 2 a r ⊆ Pᶜ) {Φ : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M}
    (hΦ : IsIsotopicToIdIn (𝓡 2) (chartBall 2 a r) Φ) (hx : Φ x = y) (q : Path x y)
    (hq : ∀ t, q t ∈ chartBall 2 a r) : Drags P Φ q := by
  refine ⟨hΦ.mono hP, hx, fun w hw p p' hp => ?_⟩
  subst hx
  obtain ⟨ψ, hs, -, h0, h1, C, -, hC, hid⟩ := id hΦ
  have hin : ∀ t u, u ∈ chartBall 2 a r → ψ t u ∈ chartBall 2 a r := fun t u hu => by
    by_contra h
    have hfix : ψ t (ψ t u) = ψ t u := hid t _ fun h' => h (hC h')
    exact h (((ψ t).injective hfix).symm ▸ hu)
  let H : (ContinuousMap.id M).Homotopy ⟨Φ, Φ.continuous⟩ :=
    { toFun := fun u => ψ u.1 u.2
      continuous_toFun := hs.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := h0
      map_one_left := congrFun h1 }
  have key := Path.Homotopic.map_trans_evalAt H p
  have hw' : Φ w = w := hΦ.apply_of_notMem fun h => hP h hw
  have hconst : ∀ {v : M} (c : Path w v) (hv : v = w) (b : Path v (Φ x)) (b' : Path w (Φ x)),
      (∀ t, c t = w) → (∀ t, b t = b' t) → (c.trans b).Homotopic b' := by
    rintro v c rfl b b' hc hb
    rw [show c = Path.refl _ from Path.ext (funext hc), show b = b' from Path.ext (funext hb)]
    exact ⟨Path.Homotopy.reflTrans b'⟩
  have hc := hconst (H.evalAt w) hw' (p.map Φ.continuous) p'
    (fun t => hid t w fun h => hP (hC h) hw) fun t => (hp t).symm
  refine (hc.symm.trans key.symm).trans ((Path.Homotopic.refl p).hcomp ?_)
  have hx0 := hq 0
  rw [q.source] at hx0
  exact homotopic_of_mem_chartBall hr _ q (fun t => hin t x hx0) hq

variable [IsManifold (𝓡 2) ∞ M] [T2Space M]

/-- Every path off a finite set is dragged along. -/
theorem exists_drags (hP : IsClosed P) (q : Path x y) (hq : ∀ t, q t ∉ P) :
    ∃ Φ : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M, Drags P Φ q := by
  choose r hr hrt hrP using fun s : I => exists_chartBall_subset (n := 2)
    (hP.isOpen_compl.mem_nhds (hq s))
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, htc⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun s => q ⁻¹' chartBall 2 (q s) (r s))
    (fun s => (isOpen_chartBall _ _).preimage q.continuous)
    fun s _ => mem_iUnion.2 ⟨s, mem_chartBall_self _ (hr s)⟩
  have key : ∀ k, ∃ Φ : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M, Drags P Φ (q.subpath 0 (t k)) := by
    intro k
    induction k with
    | zero =>
      rw [ht0, Path.subpath_self]
      refine ⟨Diffeomorph.refl _ M ∞, .id, rfl, fun w _ p p' hp => ?_⟩
      rw [show p' = p from Path.ext (funext hp)]
      exact ⟨(Path.Homotopy.transRefl p).symm⟩
    | succ k ih =>
      obtain ⟨Φ, hΦ⟩ := ih
      obtain ⟨a, ha⟩ := htc k
      have hsub : ∀ s, q.subpath (t k) (t (k + 1)) s ∈ chartBall 2 (q a) (r a) := fun s => by
        have h1 : Set.Icc.convexComb (t k) (t (k + 1)) s ∈ Set.uIcc (t k) (t (k + 1)) := by
          rw [← Path.range_subpathAux]
          exact mem_range_self s
        rw [Set.uIcc_of_le (htm (Nat.le_succ k))] at h1
        exact ha h1
      have hs0 := hsub 0
      have hs1 := hsub 1
      rw [Path.source] at hs0
      rw [Path.target] at hs1
      obtain ⟨_, hΦ', h1⟩ := exists_isIsotopicToIdIn_apply_eq (n := 2)
        (isOpen_chartBall (q a) (r a)) (isPreconnected_chartBall (hrt a)) hs0 hs1
      obtain ⟨Φ', rfl⟩ := hΦ'.exists_diffeomorph
      exact ⟨Φ.trans Φ', (hΦ.trans (drags_of_chartBall (hrt a) (hrP a) hΦ' h1 _ hsub)).of_homotopic
        ⟨Path.Homotopy.subpathTransSubpath q 0 (t k) (t (k + 1))⟩⟩
  obtain ⟨Φ, h⟩ := key n
  rw [hn n le_rfl, Path.subpath_zero_one] at h
  exact ⟨Φ, h.of_cast⟩

/-- **Pushing a disc along a loop.** A point is pushed along a loop off a closed set by a
diffeomorphism that is the identity near the closed set and the points of a finite set and, at the
end, near the point. -/
theorem exists_drags_loop (o : ManifoldOrientation (𝓡 2) M) {C : Set M} (hC : IsClosed C)
    (hP : P.Finite) {f : EuclideanSpace ℝ (Fin 2) → M} (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f)
    (h0 : f 0 ∉ P) (q : Path (f 0) (f 0)) (hq : ∀ t, q t ∉ C) :
    ∃ Φ : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M, Drags (C ∪ P) Φ q ∧ ∀ᶠ y in 𝓝 (f 0), Φ y = y := by
  have : Countable P := hP.countable
  obtain ⟨q', hq', hqq'⟩ := exists_homotopic_path_avoid_of_isOpen (n := 2)
    (P := EuclideanSpace ℝ (Fin 0)) (ι := P) (g := fun z _ => (z : M)) (W := fun _ => univ)
    (D := Pᶜ) hC.isOpen_compl (by simp) (fun _ => isOpen_univ) (fun _ => contMDiffOn_const)
    (fun z hz => mem_iUnion.2 ⟨⟨z, not_not.1 hz.2⟩, 0, mem_univ _, rfl⟩) q hq h0 h0
  have hCP := hC.union hP.isClosed
  have h0' : f 0 ∉ C ∪ P := fun h => h.elim (q.source ▸ hq 0) h0
  obtain ⟨Φ, hΦ⟩ := exists_drags hCP q' fun t h => h.elim (hq' t).1 (hq' t).2
  obtain ⟨r, hr, hrt, hrP⟩ :=
    exists_chartBall_subset (n := 2) (hCP.isOpen_compl.mem_nhds h0')
  have hm := mem_chartBall_self (n := 2) (f 0) hr
  obtain ⟨o', ho⟩ : ∃ o', PreservesOrientationAt (standardOrientation 2) o' f 0 :=
    (preservesOrientationAt_or_neg (o := standardOrientation 2) (o' := o)
      (bijective_differential (hf 0) (by simp))).elim (⟨_, ·⟩) (⟨_, ·⟩)
  obtain ⟨_, hΨ, hΨf⟩ := exists_isIsotopicToIdIn_germ (j := Φ ∘ f)
    ((hf 0).comp _ _ (Φ.isLocalDiffeomorph _)) (hf 0)
    (PreservesOrientationAt.comp (o' := o')
      (hΦ.1.isCompactlyIsotopicToId.isOrientationPreserving _) ho
      (Φ.contMDiff.mdifferentiableAt (by simp)) ((hf 0).contMDiffAt.mdifferentiableAt (by simp))) ho
    hΦ.2.1 (isOpen_chartBall (f 0) r) (show Φ (f 0) ∈ _ by rwa [hΦ.2.1])
  obtain ⟨Ψ, rfl⟩ := hΨ.exists_diffeomorph
  have h1 : Ψ (f 0) = f 0 := by
    have h := hΨf.self_of_nhds
    rwa [Function.comp_apply, Function.comp_apply, hΦ.2.1] at h
  refine ⟨Φ.trans Ψ, (hΦ.trans
    (drags_of_chartBall hrt hrP hΨ h1 (.refl _) fun _ => hm)).of_homotopic
      (Path.Homotopic.trans ⟨Path.Homotopy.transRefl q'⟩ hqq'.symm), ?_⟩
  rw [← hf.isLocalHomeomorph.map_nhds_eq 0]
  exact hΨf

end FurtherProofs.FloerNaturality

end
