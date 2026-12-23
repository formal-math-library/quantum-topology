/-
The classes of maps of a closed surface to the circle form the symplectic lattice.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.StandardSystem
import Canon.Bridge.Proofs.Surface.Genus
import Canon.Lemmas.Manifold.CircleClassRealisation
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.BandTwist
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.Levels
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Transvections

/-!
# The lattice of maps to the circle

The classes of maps of a closed oriented surface to the circle form the standard symplectic lattice,
and the diffeomorphisms induce all its isometries.

The pairing is a bilinear form on the classes.  The twist along a band acts by the transvection
along the class of the map across the band.  The classes of Humphries' curves span the lattice, and
the transvections along them generate its isometries.

## Main results

* `FurtherProofs.PropertyP.exists_circlePairing_eq`: the pairing on classes.
* `FurtherProofs.PropertyP.exists_isClassLattice`
* `FurtherProofs.PropertyP.exists_diffeomorph_cls_eq`: the diffeomorphisms are transitive on the
  maps to the circle with a turn.
-/

noncomputable section

open Set Function Topology Bruschlinsky
open Canon (IsAnnularBand)
open Canon.IsAnnularBand (dualMap)
open Surface.Johnson (Homology form)
open StableMappingClass.Unimodular
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {n : ℕ}
  {P : H1 S →ₗ[ℤ] H1 S →ₗ[ℤ] ℤ}

/-- The classes of maps to the circle are parametrised by the symplectic lattice such that its
isometries come from diffeomorphisms. -/
structure IsClassLattice (M : Homology n →+ H1 S) : Prop where
  surjective : Surjective M
  exists_diffeomorph : ∀ A ∈ isometries (form (g := n)), ∃ Φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S,
    ∀ v, pullback (Φ.toHomeomorph : C(S, S)) (M v) = M (A v)

/-- The transvections along a class come from diffeomorphisms. -/
def IsTwistClass (P : H1 S →ₗ[ℤ] H1 S →ₗ[ℤ] ℤ) (c : H1 S) : Prop :=
  ∀ k : ℤ, ∃ Φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S,
    ∀ u, pullback (Φ.toHomeomorph : C(S, S)) u = u + (k * P c u) • c

/-- The opposite class. -/
theorem IsTwistClass.neg {c : H1 S} (hc : IsTwistClass P c) : IsTwistClass P (-c) := fun k => by
  obtain ⟨Φ, hΦ⟩ := hc k
  exact ⟨Φ, fun u => by rw [hΦ]; simp⟩

variable [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]

/-- A map to the circle is homotopic to a smooth one. -/
theorem exists_contMDiff_cls_eq [PathConnectedSpace S] (c : H1 S) :
    ∃ d : C(S, Circle), ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x => (d x : ℂ)) ∧ cls d = c := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨u, rfl⟩ := cls_surjective c
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨d, hd, hdu⟩ := Manifold.exists_contMDiff_circle_fundamentalGroupEquiv_eq (I := 𝓡 2)
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 2) S) (loopDegree x u)
  refine ⟨d, hd, sub_eq_zero.1 (eq_zero_of_loopPairing_eq_zero x _ fun a => ?_)⟩
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective a.toMul
  obtain rfl : Additive.ofMul (Abelianization.of γ) = a := congrArg Additive.ofMul hγ
  rw [map_sub, AddMonoidHom.sub_apply, loopPairing_cls, hdu, sub_eq_zero]
  rfl

/-- Smooth maps of one class have the same pairings. -/
theorem circlePairing_eq_of_cls_eq (o : Manifold.Orientation (𝓡 2) S) {f f' b : C(S, Circle)}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x => (f x : ℂ))
    (hf' : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x => (f' x : ℂ))
    (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x => (b x : ℂ)) (h : cls f = cls f') :
    circlePairing o (fun x => (f x : ℂ)) (fun x => b x) =
      circlePairing o (fun x => (f' x : ℂ)) fun x => b x := by
  obtain ⟨η, hη⟩ := cls_eq_cls_iff.1 h
  have h1 (x) : (f' x : ℂ) * Complex.exp (η x * Complex.I) = f x := by
    rw [← Circle.coe_exp, ← hη, ← Circle.coe_mul]
    exact congrArg _ (mul_div_cancel _ _)
  rw [← funext h1]
  exact circlePairing_mul_exp_left o (contMDiff_of_mul_exp_eq hf' hf (fun x => (f' x).coe_ne_zero)
    η.continuous h1) hf' (fun x => (f' x).norm_coe) hb fun x => (b x).norm_coe

/-- The pairing is a bilinear form on classes of maps to the circle. -/
theorem exists_circlePairing_eq [PathConnectedSpace S] (o : Manifold.Orientation (𝓡 2) S) :
    ∃ P : H1 S →ₗ[ℤ] H1 S →ₗ[ℤ] ℤ, ∀ f b : C(S, Circle),
      ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x => (f x : ℂ)) →
      ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x => (b x : ℂ)) →
      circlePairing o (fun x => (f x : ℂ)) (fun x => b x) = P (cls f) (cls b) := by
  choose D hD hcls using exists_contMDiff_cls_eq (S := S)
  have h1 (f : C(S, Circle)) (x) : ‖(f x : ℂ)‖ = 1 := (f x).norm_coe
  choose p hp using fun c d => exists_int_circlePairing_eq o (hD c) (h1 _) (hD d) (h1 _)
  have key : ∀ f b : C(S, Circle), ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x => (f x : ℂ)) →
      ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x => (b x : ℂ)) →
      circlePairing o (fun x => (f x : ℂ)) (fun x => b x) = p (cls f) (cls b) := by
    intro f b hf hb
    rw [← hp, circlePairing_eq_of_cls_eq o hf (hD _) hb (hcls _).symm,
      circlePairing_swap o hb (h1 b) (hD _) (h1 _),
      circlePairing_eq_of_cls_eq o hb (hD _) (hD _) (hcls _).symm,
      ← circlePairing_swap o (hD _) (h1 _) (hD _) (h1 _)]
  have hswap (c d) : p d c = -p c d := by
    have := hp d c
    rw [circlePairing_swap o (hD c) (h1 _) (hD d) (h1 _), hp] at this
    exact_mod_cast this.symm
  have hadd (c c' d) : p (c + c') d = p c d + p c' d := by
    have h2 := key (D c * D c') (D d) ((contDiff_fst.mul contDiff_snd :
      ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1 * p.2).contMDiff.comp ((hD c).prodMk_space (hD c'))) (hD d)
    rw [cls_mul, hcls, hcls, hcls] at h2
    have h3 := circlePairing_mul_left o (hD c) (h1 _) (hD c') (h1 _) (hD d) (h1 _)
    rw [hp, hp] at h3
    exact_mod_cast h2.symm.trans h3
  have hsmul (k : ℤ) (c d) : p (k • c) d = k • p c d :=
    map_zsmul (AddMonoidHom.mk' (fun c => p c d) fun c c' => hadd c c' d) k c
  refine ⟨LinearMap.mk₂ ℤ p hadd hsmul (fun c d d' => ?_) (fun k c d => ?_), key⟩
  · rw [hswap, hadd, hswap c d, hswap c d']
    ring
  · rw [hswap, hsmul, hswap c d, smul_neg, neg_neg]

section

variable [PathConnectedSpace S]

/-- The class of the map across a band. -/
theorem isTwistClass_dualMap (o : Manifold.Orientation (𝓡 2) S)
    (hP : ∀ f b : C(S, Circle), ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x => (f x : ℂ)) →
      ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x => (b x : ℂ)) →
      circlePairing o (fun x => (f x : ℂ)) (fun x => b x) = P (cls f) (cls b))
    {e : ℝ × ℝ → S} (he : IsAnnularBand (𝓡 2) e) {d : C(S, Circle)} (hd : ∀ x, d x = dualMap e x) :
    IsTwistClass P (cls d) := fun k => by
  obtain ⟨σ, hσ, hσb⟩ := exists_circlePairing_dualMap_eq o he
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℤ, s * s = 1 ∧ (s : ℝ) = σ := by
    rcases abs_eq (zero_le_one' ℝ) |>.1 hσ with rfl | rfl
    · exact ⟨1, rfl, Int.cast_one⟩
    · exact ⟨-1, rfl, by simp⟩
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_cls_comp_eq he hd (k * s)
  refine ⟨Φ, fun u => ?_⟩
  obtain ⟨b, hb, rfl⟩ := exists_contMDiff_cls_eq u
  obtain ⟨m, hm⟩ := exists_hasDegree (f := fun x => (b x : ℂ)) (c := fun t => e (t, 0))
    (hb.continuous.comp (he.contMDiff.continuous.comp (by fun_prop))) (fun _ => Circle.norm_coe _)
    fun t => he.periodic t 0
  have h1 : P (cls d) (cls b) = s * m := by
    have h2 := hσb hb (fun _ => Circle.norm_coe _) hm
    simp only [← hd] at h2
    rw [hP d b (by simpa only [hd] using he.contMDiff_dualMap) hb] at h2
    exact_mod_cast h2
  rw [pullback_cls, hΦ hb hm, h1, mul_assoc]

/-- **Humphries' curves** give classes with transvections that come from diffeomorphisms. -/
theorem exists_twistClasses (o : Manifold.Orientation (𝓡 2) S) (hS : Surface.IsOfType S n 0 0)
    (hP : ∀ f b : C(S, Circle), ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x => (f x : ℂ)) →
      ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x => (b x : ℂ)) →
      circlePairing o (fun x => (f x : ℂ)) (fun x => b x) = P (cls f) (cls b)) :
    ∃ D : ℕ → H1 S, (∀ i, IsTwistClass P (D i)) ∧
      ∀ i ∈ Surface.humphriesIndices n, ∀ j ∈ Surface.humphriesIndices n,
        (Surface.humphriesMeets i j → P (D i) (D j) * P (D i) (D j) = 1) ∧
        (i ≠ j → ¬Surface.humphriesMeets i j → P (D i) (D j) = 0) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun i k => ⟨.refl _ _ _, fun u => (pullback_id u).trans (by simp)⟩, fun i hi => by
      simp [Surface.humphriesIndices] at hi⟩
  obtain ⟨c, -, hc⟩ := Canon.ClosedOrientedManifold.exists_humphriesCurves
    { carrier := S, orientation := o.toOther } (by omega) hS.isSurfaceOfType_other
  let I (j : ℕ) : Finset ℕ :=
    (Surface.humphriesIndices n).filter fun i => Disjoint (c i).range (c j).range
  choose e he he0 hec using fun j => Canon.exists_annularBand_subset o.toOther (γ := c j)
    (U := (⋃ i ∈ I j, (c i).range)ᶜ)
    ((I j).finite_toSet.isCompact_biUnion fun i _ => (c i).isCompact_range).isClosed.isOpen_compl
    (subset_compl_iff_disjoint_left.2 (disjoint_iUnion₂_left.2 fun i hi =>
      (Finset.mem_filter.1 hi).2))
  let u (i : ℕ) : C(S, Circle) :=
    ⟨dualMap (e i), continuous_induced_rng.2 (he i).contMDiff_dualMap.continuous⟩
  have hu (i) : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x => (u i x : ℂ) := (he i).contMDiff_dualMap
  have key {i j : ℕ} {k : ℤ} (h : HasDegree (fun x => (u j x : ℂ)) (fun t => e i (t, 0)) k) :
      |P (cls (u i)) (cls (u j))| = |k| := by
    have := abs_circlePairing_dualMap o (he i) (hu j) (fun _ => Circle.norm_coe _) h
    rw [show (fun x => (dualMap (e i) x : ℂ)) = fun x => (u i x : ℂ) from rfl,
      hP _ _ (hu i) (hu j)] at this
    exact_mod_cast this
  refine ⟨fun i => cls (u i), fun i => isTwistClass_dualMap o hP (he i) fun _ => rfl,
    fun i hi j hj => ⟨fun h => ?_, fun hij h => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := (hc j hj i hi).1 (by unfold Surface.humphriesMeets at h ⊢; omega)
    obtain ⟨p, hp⟩ := ncard_eq_one.1 h2
    obtain ⟨k, hk, hd⟩ := exists_hasDegree_dualMap (he j) (d := (he i).parallel 0)
      (he0 i ▸ he0 j ▸ h1) (he0 i ▸ he0 j ▸ hp)
    rw [← abs_mul_abs_self, key hd]
    rcases hk with rfl | rfl <;> rfl
  · have h1 := (hc i hi j hj).2 hij h
    rw [← abs_eq_zero, key (k := 0) ⟨0, continuous_const, by simp, fun t => ?_⟩, abs_zero]
    have h2 : e i (t, 0) ∈ (c i).range := he0 i ▸ ⟨t, rfl⟩
    have h3 : dualMap (e j) (e i (t, 0)) = 1 := extend_apply' _ _ _ fun h =>
      hec j h (mem_iUnion₂.2 ⟨i, Finset.mem_filter.2 ⟨hi, h1⟩, h2⟩)
    exact (congrArg ((↑) : Circle → ℂ) h3).trans (by simp)

/-- The classes of Humphries' curves with signs such that the successive ones of the chain pair to
`-1`, and so does the last one with the fourth. -/
theorem exists_twistChain (o : Manifold.Orientation (𝓡 2) S) (hS : Surface.IsOfType S n 0 0)
    (hP : ∀ f b : C(S, Circle), ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x => (f x : ℂ)) →
      ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x => (b x : ℂ)) →
      circlePairing o (fun x => (f x : ℂ)) (fun x => b x) = P (cls f) (cls b))
    (hswap : ∀ u v, P v u = -P u v) :
    ∃ (x : ℕ → H1 S) (y : H1 S), (∀ k, k < 2 * n → IsTwistClass P (x k)) ∧ IsTwistClass P y ∧
      (∀ k, k + 1 < 2 * n → P (x k) (x (k + 1)) = -1) ∧
      (∀ k l, k < 2 * n → l < 2 * n → k ≠ l + 1 → l ≠ k + 1 → P (x k) (x l) = 0) ∧
      (2 ≤ n → P y (x 3) = -1) ∧ ∀ k, 2 ≤ n → k < 2 * n → k ≠ 3 → P y (x k) = 0 := by
  obtain ⟨D, hD, hDD⟩ := exists_twistClasses o hS hP
  have hm {k : ℕ} (hk : k < 2 * n) : k + 1 ∈ Surface.humphriesIndices n := by
    unfold Surface.humphriesIndices
    split_ifs <;> simp <;> omega
  have hm0 (hn : 2 ≤ n) : 0 ∈ Surface.humphriesIndices n := by
    simp [Surface.humphriesIndices, hn]
  have hs {s : ℤ} (h : s * s = 1) (i) : IsTwistClass P (s • D i) := by
    rcases mul_self_eq_one_iff.1 h with rfl | rfl
    · rw [one_smul]
      exact hD i
    · rw [neg_one_smul]
      exact (hD i).neg
  let ε : ℕ → ℤ := fun k => k.rec 1 fun k e => -(e * P (D (k + 1)) (D (k + 2)))
  have hp {k : ℕ} (hk : k + 1 < 2 * n) :
      P (D (k + 1)) (D (k + 2)) * P (D (k + 1)) (D (k + 2)) = 1 :=
    (hDD _ (hm (by omega)) _ (hm hk)).1 (.inl ⟨by omega, rfl⟩)
  have hε {k : ℕ} (hk : k < 2 * n) : ε k * ε k = 1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      show -(ε k * _) * -(ε k * _) = 1
      rw [neg_mul_neg, mul_mul_mul_comm, ih (by omega), hp hk, one_mul]
  have hη (hn : 2 ≤ n) : P (D 0) (D 4) * P (D 0) (D 4) = 1 :=
    (hDD _ (hm0 hn) _ (hm (k := 3) (by omega))).1 (by simp [Surface.humphriesMeets])
  refine ⟨fun k => ε k • D (k + 1), if 2 ≤ n then -(ε 3 * P (D 0) (D 4)) • D 0 else 0,
    fun k hk => hs (hε hk) _, ?_, fun k hk => ?_, fun k l hk hl h1 h2 => ?_, fun hn => ?_,
    fun k hn hk h3 => ?_⟩
  · split_ifs with hn
    · refine hs ?_ _
      rw [neg_mul_neg, mul_mul_mul_comm, hε (by omega), hη hn, one_mul]
    · exact fun k => ⟨.refl _ _ _, fun u => (pullback_id u).trans (by simp)⟩
  · show P (ε k • _) (-(ε k * _) • _) = -1
    simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul]
    linear_combination -(P (D (k + 1)) (D (k + 2)) * P (D (k + 1)) (D (k + 2))) *
      hε (k := k) (by omega) - hp hk
  · simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul]
    rcases eq_or_ne k l with rfl | h
    · rw [self_eq_neg.1 (hswap (D (k + 1)) (D (k + 1)))]
      simp
    · rw [(hDD _ (hm hk) _ (hm hl)).2 (by omega) (by unfold Surface.humphriesMeets; omega)]
      simp
  · simp only [if_pos hn, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
    linear_combination -(P (D 0) (D 4) * P (D 0) (D 4)) * hε (k := 3) (by omega) - hη hn
  · simp only [if_pos hn, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
    rw [(hDD _ (hm0 hn) _ (hm hk)).2 (by omega) (by unfold Surface.humphriesMeets; omega)]
    simp

end

/-- **The classes of maps of a closed surface to the circle are the symplectic lattice.** -/
theorem exists_isClassLattice (o : Manifold.Orientation (𝓡 2) S) (hS : Surface.IsOfType S n 0 0) :
    ∃ M : Homology n →+ H1 S, IsClassLattice M := by
  have := hS.pathConnectedSpace
  obtain ⟨P, hP⟩ := exists_circlePairing_eq o
  have hswap (u v) : P v u = -P u v := by
    obtain ⟨f, hf, rfl⟩ := exists_contMDiff_cls_eq u
    obtain ⟨b, hb, rfl⟩ := exists_contMDiff_cls_eq v
    have := circlePairing_swap o hf (fun _ => Circle.norm_coe _) hb fun _ => Circle.norm_coe _
    rw [hP b f hb hf, hP f b hf hb] at this
    exact_mod_cast this
  obtain ⟨x, y, hx, hy, hx1, hx0, hy1, hy0⟩ := exists_twistChain o hS hP hswap
  let M : Homology n →ₗ[ℤ] H1 S := Finsupp.linearCombination ℤ
    (Sum.elim (fun i => ∑ l ∈ Finset.range (i + 1), x (2 * l)) fun i => x (2 * i + 1))
  have hMa (i : Fin n) : M (Finsupp.single (.inl i) 1) = ∑ l ∈ Finset.range (i + 1), x (2 * l) := by
    simp [M]
  have hMb (i : Fin n) : M (Finsupp.single (.inr i) 1) = x (2 * i + 1) := by simp [M]
  have hsum {i j : ℕ} (hi : i < n) (hj : j < n) :
      P (∑ l ∈ Finset.range (i + 1), x (2 * l)) (x (2 * j + 1)) = if i = j then -1 else 0 := by
    induction i with
    | zero =>
      rw [Finset.sum_range_one]
      split_ifs with h
      · rw [← h]
        exact hx1 _ (by omega)
      · exact hx0 _ _ (by omega) (by omega) (by omega) (by omega)
    | succ i ih =>
      rw [Finset.sum_range_succ, map_add, LinearMap.add_apply, ih (by omega)]
      rcases eq_or_ne i j with rfl | h
      · rw [if_pos rfl, if_neg (by omega), hswap (x (2 * i + 1)), mul_add_one,
          hx1 (2 * i + 1) (by omega)]
        rfl
      rw [if_neg h, zero_add]
      split_ifs with h'
      · rw [← h']
        exact hx1 _ (by omega)
      · exact hx0 _ _ (by omega) (by omega) (by omega) (by omega)
  have hM (v w) : P (M v) (M w) = form v w := by
    suffices h : P.compl₁₂ M M = form from LinearMap.congr_fun₂ h v w
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring <| Finsupp.lhom_ext' fun q =>
      LinearMap.ext_ring ?_
    show P (M (Finsupp.single p 1)) (M (Finsupp.single q 1)) =
      form (Finsupp.single p 1) (Finsupp.single q 1)
    rcases p with i | i <;> rcases q with j | j
    · rw [hMa, hMa, form_single_inl]
      simp only [map_sum, LinearMap.sum_apply]
      refine (Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun m hm => ?_).trans (by simp)
      rw [Finset.mem_range] at hl hm
      exact hx0 _ _ (by omega) (by omega) (by omega) (by omega)
    · rw [hMa, hMb, hsum i.2 j.2, form_single_inr]
      rcases eq_or_ne i j with rfl | h
      · simp
      · simp [h, Fin.val_ne_of_ne h]
    · rw [hMb, hMa, hswap, hsum j.2 i.2, form_single_inl]
      rcases eq_or_ne i j with rfl | h
      · simp
      · simp [h, Fin.val_ne_of_ne h.symm]
    · rw [hMb, hMb, form_single_inr, hx0 _ _ (by omega) (by omega) (by omega) (by omega)]
      simp
  obtain ⟨hsurj, hdet⟩ := surjective_of_form hS hM
  let G : Subgroup (Homology n ≃ₗ[ℤ] Homology n) :=
    { carrier := {A | A ∈ isometries form ∧ ∃ Φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S,
        ∀ v, pullback (Φ.toHomeomorph : C(S, S)) (M v) = M (A v)}
      one_mem' := ⟨one_mem _, .refl _ _ _, fun v => pullback_id _⟩
      mul_mem' := fun {A B} ⟨hA, Φ, hΦ⟩ ⟨hB, Ψ, hΨ⟩ => ⟨mul_mem hA hB, Φ.trans Ψ, fun v => by
        rw [LinearEquiv.mul_apply, ← hΦ, ← hΨ, ← pullback_comp]
        rfl⟩
      inv_mem' := fun {A} ⟨hA, Φ, hΦ⟩ => ⟨inv_mem hA, Φ.symm, fun v => by
        obtain ⟨w, rfl⟩ := A.surjective v
        rw [← hΦ, ← pullback_comp, show (A⁻¹ : Homology n ≃ₗ[ℤ] Homology n) (A w) = w from
          A.symm_apply_apply w]
        exact (congrArg (pullback · _) (ContinuousMap.ext Φ.apply_symm_apply)).trans
          (pullback_id _)⟩ }
  have tw {v} (h : IsTwistClass P (M v)) : HasTransvections G v := fun k => by
    obtain ⟨Φ, hΦ⟩ := h k
    obtain ⟨A, hA, hAx⟩ := exists_isometry_transvection v k
    exact ⟨A, ⟨hA, Φ, fun w => by rw [hΦ, hM, hAx, map_add, map_zsmul]⟩, hAx⟩
  refine ⟨M.toAddMonoidHom, hsurj, fun A hA => (isometries_le (G := G) (fun A hA => hA.1)
    (fun i => tw ?_) (fun i hi => tw ?_) (fun i j hij => tw ?_) hA).2⟩
  · rw [hMb]
    exact hx _ (by omega)
  · obtain hi | hi : i.1 = 0 ∨ i.1 = 1 := by omega
    · rw [hMa, hi, Finset.sum_range_one]
      exact hx _ (by omega)
    rwa [← sub_eq_zero.1 (hdet (y - M (Finsupp.single (.inl i) 1)) fun p => ?_)]
    rw [map_sub, LinearMap.sub_apply, hM, sub_eq_zero]
    rcases p with j | j
    · rw [hMa, form_single_inl, map_sum]
      exact (Finset.sum_eq_zero fun l hl => hy0 _ (by omega)
        (by rw [Finset.mem_range] at hl; omega) (by omega)).trans (by simp)
    · rw [hMb, form_single_inr]
      rcases eq_or_ne i j with rfl | h
      · rw [hi, hy1 (by omega)]
        simp
      · rw [hy0 _ (by omega) (by omega) fun h' => h (Fin.ext (by omega))]
        simp [h]
  · rw [map_sub, hMa, hMa, hij, Finset.sum_range_succ, add_sub_cancel_left]
    exact hx _ (by omega)

/-- **The diffeomorphisms of a closed surface are transitive, up to homotopy, on the maps to the
circle that are onto on the fundamental group.** -/
theorem exists_diffeomorph_cls_eq (o : Manifold.Orientation (𝓡 2) S)
    (hS : Surface.IsOfType S n 0 0) {x : S} {d γ : C(S, Circle)}
    (hd : Surjective (loopDegree x d)) (hγ : Surjective (loopDegree x γ)) :
    ∃ Φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S, cls (d.comp (Φ.toHomeomorph : C(S, S))) = cls γ := by
  obtain ⟨M, hM⟩ := exists_isClassLattice o hS
  have key {u : C(S, Circle)} (hu : Surjective (loopDegree x u)) :
      ∃ v, M v = cls u ∧ IsPrimitive form v := by
    obtain ⟨v, hv⟩ := hM.surjective (cls u)
    obtain ⟨a, ha⟩ := hu (.ofAdd 1)
    obtain ⟨w, hw⟩ := exists_form_eq (((loopPairing x).flip (.ofMul (.of a))).comp M)
    refine ⟨v, hv, -w, ?_⟩
    rw [map_neg, ← (isLattice_form n).swap, ← hw, AddMonoidHom.comp_apply, hv]
    exact (loopPairing_cls x u a).trans (congrArg Multiplicative.toAdd ha)
  obtain ⟨v, hv, hv1⟩ := key hd
  obtain ⟨w, hw, hw1⟩ := key hγ
  obtain ⟨A, hA, rfl⟩ := exists_isometry_eq hv1 hw1
  obtain ⟨Φ, hΦ⟩ := hM.exists_diffeomorph A hA
  exact ⟨Φ, by rw [← pullback_cls, ← hv, hΦ, hw]⟩

end FurtherProofs.PropertyP
