/-
Fibres which are not visible.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.End.Places
import Canon.Lemmas.FurtherProofs.PropertyP.End.SlabCover
import Canon.Lemmas.FurtherProofs.PropertyP.End.Vanishing
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CompactCover

/-!
# Fibres which are not visible

Let two maps of a closed three-manifold to the circle be given.  If a function of the connections on
the covering on which they have square roots has at most two classes of critical points, all of them
regular, then no fibre of positive complexity is visible.

## Main results

* `FurtherProofs.PropertyP.CountsSolutions.not_isVisible`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Asymptotics
open InstantonFloer (cylinderFrame)
open InstantonFloer.Closed (Form OrientedFrame PerturbationFamily criticalSet)

noncomputable section

namespace FurtherProofs.PropertyP

/-- A sequence which grows is not zero for large indices. -/
theorem HasGrowth.exists_ne_zero {r : ℝ} {u : ℕ → ℂ} (hu : HasGrowth r u) (hr : 0 < r) (m : ℕ) :
    ∃ k ≥ m, u k ≠ 0 := by
  by_contra! h
  refine hu 0 le_rfl hr ((isBigO_zero _ _).congr' ?_ .rfl)
  filter_upwards [eventually_ge_atTop m] with k hk using (h k hk).symm

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {a b E : N → ℂ}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {R : RootData (Fin 2) N}

/-- **The part of a twisted space before the hole** of a cylinder which it contains. -/
theorem HoledCylinder.IsIn.exists_isCylinderMap (H : IsStack a b [(0, E)])
    {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ} {v : N → ℍ[ℝ]}
    {X : TwistedSpace} {j : (H.cylinder hf).piece → X.toPiece} (hj : (H.cylinder hf).IsIn v X j)
    (h0 : R.toFun 0 = a) (h1 : R.toFun 1 = b) :
    ∃ Ψ : ℝ × R.Cover → X, IsCylinderMap (𝓡 4) (𝓡 3) (Fin 2 → ℤˣ) (Ioo 0 1) Ψ ∧
      (∀ p : ℝ × R.Cover, p.1 ∈ Ioo (0 : ℝ) 1 → 0 < (Matrix.of fun i k =>
        X.isLocalFrameOn.coeff k (Ψ p) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) Ψ p
          (cylinderFrame (R.liftFrame f) i p))).det) ∧
      (∀ p : ℝ × R.Cover, p.1 ∈ Ioo (0 : ℝ) 1 →
        ∃ z, Ψ p = j z ∧ (H.cylinder hf).base z = (p.1 + -1, R.proj p.2)) ∧
      ∀ x ∈ ((H.slab hf).map hj.isPart).region,
        x ∈ Ψ '' ({((H.slab hf).map hj.isPart).time x} ×ˢ univ) := by
  obtain ⟨Θ, hΘ, hΘb, hΘs⟩ := H.exists_isCylinderMap hf h0 h1
  have hS : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → t + -1 ∈ Ioo (-1 : ℝ) 0 := fun ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hΦ : IsCylinderMap (𝓡 4) (𝓡 3) (Fin 2 → ℤˣ) (Ioo 0 1) fun p : ℝ × R.Cover =>
    Θ (p.1 + -1, p.2) := (hΘ.comp_add isOpen_Ioo (-1)).mono fun _ ht => hS ht
  have hj' := hj.isPart
  let Ψ : ℝ × R.Cover → X := fun p => j (Θ (p.1 + -1, p.2))
  have hd : ∀ p : ℝ × R.Cover, p.1 ∈ Ioo (0 : ℝ) 1 → ∀ v : ℝ × EuclideanSpace ℝ (Fin 3),
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) Ψ p v : EuclideanSpace ℝ (Fin 4)) =
        mfderiv (𝓡 4) (𝓡 4) j (Θ (p.1 + -1, p.2))
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) Θ (p.1 + -1, p.2) v) := fun p hp v =>
    congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) => L v)
      (((hj'.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
        (hΘ.hasMFDerivAt_comp_add isOpen_Ioo (-1) (hS hp))).mfderiv
  refine ⟨Ψ, ⟨hj'.contMDiff.comp_contMDiffOn hΦ.contMDiffOn,
    fun p hp => ?_, hj'.injective.comp_injOn hΦ.injOn, fun g t y ht =>
      (congrArg j (hΦ.smul g t y ht)).trans (hj'.map_smul g _)⟩, fun p hp => ?_,
      fun p hp => ⟨_, rfl, (hΘb (p.1 + -1, p.2) (hS hp)).1⟩, ?_⟩
  · exact (congrArg Function.Bijective (funext (hd p hp))).mpr
      ((hj'.bijective_mfderiv _).comp (hΘ.bijective_mfderiv (p.1 + -1, p.2) (hS hp)))
  · obtain ⟨A, hA, hA'⟩ := hj'.exists_matrix (Θ (p.1 + -1, p.2))
    refine hA.trans_eq (congrArg Matrix.det (Matrix.ext fun i k => ?_))
    have h3 : (cylinderFrame (R.liftFrame f) i p : ℝ × EuclideanSpace ℝ (Fin 3)) =
        cylinderFrame (R.liftFrame f) i (p.1 + -1, p.2) := Fin.cases rfl (fun _ => rfl) i
    have h2 := (hd p hp (cylinderFrame (R.liftFrame f) i p)).trans
      ((congrArg (fun v => mfderiv (𝓡 4) (𝓡 4) j (Θ (p.1 + -1, p.2))
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) Θ (p.1 + -1, p.2) v)) h3).trans
        ((congrArg (mfderiv (𝓡 4) (𝓡 4) j (Θ (p.1 + -1, p.2)))
          ((hΘb (p.1 + -1, p.2) (hS hp)).2 i)).trans (hA' i)))
    exact ((congrArg (X.isLocalFrameOn.coeff k (Ψ p)) h2).trans
      (X.isLocalFrameOn.coeff_sum_smul (mem_univ (Ψ p)) (A i) k)).symm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hΘs x hx
    have h2 : ((H.slab hf).map hj.isPart).time (j (Θ p)) = p.1 + 1 := by
      refine (hj'.injective.extend_apply _ _ _).trans ?_
      show (((H.cylinder hf).base (Θ p)).1 - -1) / (0 - -1) = _
      rw [(hΘb p hp).1]
      norm_num
    refine ⟨(p.1 + 1, p.2), ⟨h2.symm, mem_univ _⟩, ?_⟩
    show j (Θ (p.1 + 1 + -1, p.2)) = _
    rw [add_neg_cancel_right]

variable [ConnectedSpace R.Cover] [MeasurableSpace R.Cover] [BorelSpace R.Cover]
  {o : Manifold.Orientation (𝓡 3) R.Cover} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {T : SliceTerm e.isFrame pairTwist} {κ : Type*} [Fintype κ]
  {x : κ → Form R.Cover} {n : Counting} {c : TwistedSpace → ℝ} {L : Set R.Cover} {β α : ℝ}

omit [T2Space N] [CompactSpace N] in
/-- **Fibres are not visible** if a function of the connections on the covering has at most two
classes of critical points, which are regular. -/
theorem CountsSolutions.not_isVisible (hn : CountsSolutions n c) (hi : IsInvariant n)
    (hα : 0 < α * complexity E) (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    {v : N → ℍ[ℝ]} (hv : IsNormalField f E v) (h0 : R.toFun 0 = a) (h1 : R.toFun 1 = b)
    (he : e.toFun = R.liftFrame f) (hL : IsClosed L) (hL' : L ≠ univ)
    (hLG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ L, g • y ∈ L)
    (hT : ∀ (Y : TwistedSpace) (b : ℝ) (τ : Y → ℝ) (R' : R.Cover → Matrix (Fin 4) (Fin 4) ℝ)
      (j : OpenPartialHomeomorph (ℝ × R.Cover) Y) (ρ : ℝ → ℝ),
      IsProductPart (Fin 2 → ℤˣ) e.toFun Y.frame (Ioo (-b) b) τ R' j → ContDiff ℝ ∞ ρ →
      HasCompactSupport ρ → tsupport ρ ⊆ Ioo (-b) b →
      ∃ Q : Perturbation (I := 𝓡 4) Y.frame pairTwist, Q.IsSlabTerm T (Ioo (-b) b) τ R' j ρ ∧
        Q.support ⊆ j '' (Ioo (-b) b ×ˢ L))
    (hS : ∀ A, IsConnection (𝓡 3) pairTwist A → T.toFun A = P.gradient π A)
    (hβ : ∀ A, IsConnection (𝓡 3) pairTwist A → |T.function A| ≤ β)
    (hQ : IsQuietNear P π pairTwist x) (hx : ∀ k, x k ∈ criticalSet P π)
    (hx' : ∀ k, IsConnection (𝓡 3) pairTwist (x k))
    (hirr : ∀ k, IsIrreducibleOn (𝓡 3) e.toFun pairTwist (x k) univ) (hκ : Fintype.card κ ≤ 2) :
    ¬ IsVisible n α N a b E := by
  rintro ⟨_, _, _, H, hV⟩
  obtain ⟨X, j, hj, l, hX, hl, hlj, hg⟩ := hV f hf v hv
  obtain ⟨Ψ, hΨ, hpos, hΨj, hΨs⟩ := hj.exists_isCylinderMap H (R := R) h0 h1
  obtain ⟨m, hm⟩ := hn.eq_zero hi (he ▸ R.isTwist f) (fun g y => RootData.eq_one_of_smul_eq) hL hL'
    hLG hT hS hβ hQ hx hx' hirr hκ hX hΨ (he ▸ hpos) fun p hp => (hlj p hp).mono_right (by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨z, hz, -⟩ := hΨj q hq.1
      exact ⟨z, hz.symm⟩)
  obtain ⟨k, hk, hk0⟩ := hg.exists_ne_zero (by linarith) m
  refine hk0 (Int.cast_eq_zero.2 (hm _ sliceTime ?_ (Slab.isSeparated_places hl ?_)
    (fun i _ => sliceTime_mem_Ioo i) (fun i j hij _ => sliceTime_lt hij) fun i hi x hx => ?_))
  · rwa [Slab.length_places, List.length_map, List.length_replicate]
  · exact fun p hp x hx hxS => (disjoint_left.1 (hlj p hp) hx (image_subset_range _ _ hxS)).elim
  · obtain ⟨h2, h3⟩ := Slab.time_eq_of_mem_zeros_places hi hx
    rw [← zero_add i, ← h3]
    exact hΨs x h2

end FurtherProofs.PropertyP
