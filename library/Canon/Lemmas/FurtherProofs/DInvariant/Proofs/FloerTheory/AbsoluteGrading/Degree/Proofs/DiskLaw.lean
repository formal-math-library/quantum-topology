import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.DiskIdentity
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.BoundaryClass
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.ExistsPairData
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Uniqueness

/-!
# The law of discs

Boundary lifts of a representative give to the two ends of a class of discs the same class and, for
every choice of the orientations, crossing values that differ by the shifted index.  So the values
of two generators joined by a class of index `μ` and multiplicity `m` differ by `μ - 2 m`, when the
class of the first reaches the centre.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.exists_path_to_zero`: the zeros
  of the section are joined to the basepoint off the systems.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.HasValue.sub_eq`: the law. -/

open Set Function Metric Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.IND FloerAnalysis.TransverseField HeegaardFloer.ModelDisk
  FiniteTypeFoundations.MoritaCore

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

/-- Oriented lifts of a boundary. -/
theorem isBoundaryLift_orient {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    {g : Fin d → Circle → S} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {a b : ℝ}
    {v : Fin d → ℝ → ℝ} (δ : Fin d → Bool) (hv : IsBoundaryLift g u a b v) :
    IsBoundaryLift (orient δ g) u a b fun k r => signAngle δ (fun j => v j r) k := by
  refine ⟨fun k => ?_, fun r hr => ?_⟩
  · by_cases h : δ k
    · simpa [signAngle, h] using hv.1 k
    · simpa [signAngle, h] using (hv.1 k).fun_neg
  · simp only [orient_exp_signAngle]
    exact hv.2 r hr

namespace GradingModel

variable {n : ℕ} {M : GradingModel n} {s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}
  {x y : SymmetricProductSpace M.Surface n}

/-- The zeros of the section are joined to the basepoint inside the disc. -/
theorem exists_path_to_zero (M : GradingModel n) {q : M.Surface} (hq : q ∈ M.zeros) :
    ∃ δ : ℝ → M.Surface, Continuous δ ∧ δ 0 = M.base ∧ δ 1 = q ∧ ∀ t, δ t ∈ M.disc := by
  have h := M.disc_connected.joinedIn _ (mem_of_mem_nhds M.disc_mem) _
    (interior_subset (M.zeros_subset hq))
  refine ⟨h.somePath.extend, h.somePath.continuous_extend, h.somePath.extend_zero,
    h.somePath.extend_one, fun t => ?_⟩
  obtain ⟨τ, hτ⟩ : h.somePath.extend t ∈ range h.somePath :=
    h.somePath.extend_range ▸ mem_range_self t
  exact hτ ▸ h.somePath_mem τ

/-- The signed count of the zeros of the data of several systems. -/
theorem IsSystemsData.sum_sign {ι : Type*} {t : ι → M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}
    {W : Set M.Surface} {δ : ι → Fin n → Bool} {K : IndexData M.Surface}
    (h : M.IsSystemsData t W δ K) : ∑ q ∈ K.zeros, K.sign q = 4 * (2 - 2 * (n : ℤ)) := by
  rw [h.zeros_eq, h.sign_eq, M.sum_sign]

/-- **The law of discs.** -/
theorem HasValue.sub_eq (hs : M.IsGeneral s)
    {φ : WhitneyClass (torus (range ∘ M.circle)) (torus (range ∘ M.movedCircle s)) x y} {μ m : ℤ}
    (hμ : IsMaslovIndex (range ∘ M.circle) (range ∘ M.movedCircle s) φ μ)
    (hm : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ M.circle)
      (range ∘ M.movedCircle s) M.base φ m)
    {qx qy : ℚ} (hqx : M.HasValue s x qx) (hqy : M.HasValue s y qy)
    (hc : ∀ θ θ', SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (θ k))) = x →
      SymmetricProductSpace.mk (fun k => M.movedCircle s k (Circle.exp (θ' k))) = x →
      IsCentred (M.standardSpan ℚ) (M.movedSpan s ℚ) (M.classMap ℚ (frameWinding 1))
        (M.classMap ℚ (frameWinding (M.reading s))) (M.positionClass s θ θ')) :
    qx - qy = (μ - 2 * m : ℤ) := by
  classical
  obtain ⟨θ, θ', I, hx, hx', hI, rfl⟩ := hqx
  obtain ⟨χ, χ', J, hy₀, hy₀', hJ, hqy₀⟩ := id hqy
  obtain ⟨⟨u₀, hu₀⟩, rfl⟩ := Quot.exists_rep φ
  obtain ⟨u, hu, hom, hconst⟩ := exists_homotopic_constant_quarter hu₀
  have hq : (Quot.mk _ ⟨u₀, hu₀⟩ :
      WhitneyClass (torus (range ∘ M.circle)) (torus (range ∘ M.movedCircle s)) x y) =
        Quot.mk _ ⟨u, hu⟩ := Quot.sound hom
  rw [hq] at hμ hm
  have hg := M.circle_attaching.isCurveFamily
  have hg' := M.isCurveFamily_movedCircle s
  -- lifts through the angles at the first end
  have htri : IsWhitneyTriangle (torus fun k => range (M.circle k))
      (torus fun k => range (M.movedCircle s k)) (torus fun k => range (M.movedCircle s k))
      x y y u :=
    ⟨hu.1, fun e he => hconst e (by simp [he]) (by simp [he]) (by simp [he]), hu.2.1, hu.2.2.1,
      fun e hn hp _ => hu.2.2.2 e hn hp, fun e hn hp _ => hu.2.2.2 e hn hp⟩
  have hπ := Real.pi_pos
  obtain ⟨hfx, hfy, hfv⟩ := diskExtension_vertices htri
  obtain ⟨-, hedge⟩ := Polygon.isPolygonMap_of_isWhitneyTriangle
    (q := SymmetricProductSpace.mk) (a := M.circle) (b := M.movedCircle s)
    (c := M.movedCircle s) htri
  obtain ⟨va₀, hva₀⟩ : ∃ w, IsBoundaryLift M.circle u (-(π / 2)) (π / 2) w :=
    exists_isBoundaryLift hg (hedge 0 (by omega))
  obtain ⟨vb₀, hvb₀⟩ : ∃ w, IsBoundaryLift (M.movedCircle s) u π (3 * π / 2) w :=
    exists_isBoundaryLift hg' (hedge 2 (by omega))
  obtain ⟨va, hva, hθ⟩ := exists_lift_through hg hva₀ (left_mem_Icc.2
      (neg_le_self (div_nonneg hπ.le zero_le_two)))
    (hx.trans ((congrArg (diskExtension u) exp_neg_pi_div_two_mul_I).trans hfx).symm)
  obtain ⟨vb, hvb, hθ'⟩ := exists_lift_through hg' hvb₀ (right_mem_Icc.2 (by linarith))
    (hx'.trans ((congrArg (diskExtension u) exp_three_pi_div_two_mul_I).trans hfx).symm)
  set aY := fun k => va k (π / 2)
  set bY := fun k => vb k π
  have haY : SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (aY k))) = y :=
    (hva.2 _ (right_mem_Icc.2 (neg_le_self (div_nonneg hπ.le zero_le_two)))).trans
      ((congrArg (diskExtension u) exp_pi_div_two_mul_I').trans hfv)
  have hbY : SymmetricProductSpace.mk (fun k => M.movedCircle s k (Circle.exp (bY k))) = y :=
    (hvb.2 _ (left_mem_Icc.2 (by linarith))).trans
      ((congrArg (diskExtension u) Complex.exp_pi_mul_I).trans hfy)
  rw [HasValue.unique hs ⟨aY, bY, J, haY, hbY, hJ, rfl⟩ hqy]
  -- the two ends for each choice of orientations
  have hconn : ∀ {ι : Type} {t : ι → M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}
      {W : Set M.Surface} {δ : ι → Fin n → Bool} {K : IndexData M.Surface},
      M.IsSystemsData t W δ K → (∀ i, t i ∈ M.fixedGroup) → ∀ i j, ∀ q ∈ K.zeros,
        ∃ γ : ℝ → M.Surface, Continuous γ ∧ γ 0 = M.base ∧ γ 1 = q ∧ ∀ r,
          γ r ∉ (⋃ k, range (orient (δ i) (M.movedCircle (t i)) k)) ∪
            ⋃ k, range (orient (δ j) (M.movedCircle (t j)) k) := by
    intro ι t W δ K hK ht i j q hq
    obtain ⟨γ, hγ, h₀, h₁, hd⟩ := M.exists_path_to_zero (hK.zeros_eq ▸ hq)
    refine ⟨γ, hγ, h₀, h₁, fun r h => ?_⟩
    simp only [range_orient] at h
    rcases h with h | h <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exacts [M.notMem_movedCircle (ht i) (hd r) k hk, M.notMem_movedCircle (ht j) (hd r) k hk]
  have hclass : ∀ {A B : Fin n → Set M.Surface}, A = range ∘ M.circle →
      B = range ∘ M.movedCircle s → ∃ hu' : IsWhitneyDisk (torus A) (torus B) x y u,
        IsMaslovIndex A B (Quot.mk _ ⟨u, hu'⟩ : WhitneyClass (torus A) (torus B) x y) μ ∧
          HasClassMultiplicity SymmetricProductSpace.mk A B M.base
            (Quot.mk _ ⟨u, hu'⟩ : WhitneyClass (torus A) (torus B) x y) m := by
    rintro _ _ rfl rfl
    exact ⟨hu, hμ, hm⟩
  have hkey : ∀ ε ε', crossingValue (I ε ε') (M.tether ε) (M.movedTether s ε') (orient ε M.circle)
      (orient ε' (M.movedCircle s)) (signAngle ε θ) (signAngle ε' θ') -
      crossingValue (J ε ε') (M.tether ε) (M.movedTether s ε') (orient ε M.circle)
        (orient ε' (M.movedCircle s)) (signAngle ε aY) (signAngle ε' bY) = (μ - 2 * m : ℤ) := by
    intro ε ε'
    obtain ⟨K, hK⟩ := exists_isSystemsData (pairMaps_mem hs.mem) (pairMaps_crosses hs)
      (fun _ => ⟨0, 1, zero_ne_one, fun k _ => by fin_cases k <;> simp⟩)
      ((finite_cornerSet (s := s) hx).union (finite_cornerSet (s := s) haY))
      (Or.inl (Or.inl rfl))
      (Fin.forall_fin_two.2 ⟨fun k => Or.inl (Or.inr (Or.inl (Or.inl ⟨k, rfl⟩))),
        fun k => Or.inl (Or.inr (Or.inl (Or.inr ⟨k, rfl⟩)))⟩)
      (fun p hp => hp.elim (cornerSet_stems hs hx hx' p) (cornerSet_stems hs haY hbY p)) ![ε, ε']
    have hKx : M.IsPairData s x ε ε' K :=
      hK.isPairData (i := 0) (j := 1) rfl hs.mem subset_union_left
    have hKy : M.IsPairData s y ε ε' K :=
      hK.isPairData (i := 0) (j := 1) rfl hs.mem subset_union_right
    rw [crossingValue_pair_congr hs hx hx' hKx (hI ε ε'),
      crossingValue_pair_congr hs haY hbY hKy (hJ ε ε')]
    obtain ⟨hu', hμ', hm'⟩ := hclass (funext fun k => range_orient ε M.circle k)
      (funext fun k => range_orient ε' (M.movedCircle s) k)
    obtain ⟨-, -, e⟩ := degreeDrop_eq_of_lifts hK.index (hK.system 0) (hK.system 1)
      (crosses_orient hg hg' (SmallTranslate.crosses_of_isTransversePair hs.transverse) ε ε')
      (hK.tether 0) (hK.tether 1)
      (fun p hp => Or.inl (Or.inr (Or.inr hp))) (fun p hp => Or.inr (Or.inr (Or.inr hp)))
      hK.sum_sign (hconn hK (pairMaps_mem hs.mem) 0 1) hu' hconst (isBoundaryLift_orient ε hva)
      (isBoundaryLift_orient ε' hvb)
      (ax := signAngle ε θ) (aY := signAngle ε aY) (bY := signAngle ε' bY)
      (bx := signAngle ε' θ')
      (funext fun k => congrArg (fun w => signAngle ε w k) hθ.symm) rfl rfl
      (funext fun k => congrArg (fun w => signAngle ε' w k) hθ'.symm) hμ' hm'
    exact e.symm
  -- the classes of the two ends
  have hcls : M.positionClass s θ θ' = M.positionClass s aY bY := by
    have hJ' := hJ (fun _ => true) (fun _ => true)
    have ht : ∀ g : Fin n → Circle → M.Surface, orient (fun _ => true) g = g := fun g =>
      funext fun k => funext fun t => by simp [orient]
    have hb := hJ'.tether.boundary
    have hb' := hJ'.moved_tether.boundary
    rw [ht] at hb hb'
    have hcont := fun γ hγ => (hJ'.tether.pushable γ hγ).continuous
    have hcont' := fun γ hγ => (hJ'.moved_tether.pushable γ hγ).continuous
    have hcyc := isCycle_position_sub hg.continuous hg'.continuous hcont hcont' hb hb'
      (hx.trans hx'.symm)
    have hcyc' := isCycle_position_sub hg.continuous hg'.continuous hcont hcont' hb hb'
      (haY.trans hbY.symm)
    have hvc : IsBoundaryLift (M.movedCircle s) u (π / 2) π fun k _ => bY k := by
      refine ⟨fun k => continuousOn_const, fun t ht' => ?_⟩
      have hn : ‖Complex.exp (t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
      rw [hbY, diskExtension, dif_pos (mem_closedBall_zero_iff.2 hn.le)]
      refine (hconst ⟨_, mem_closedBall_zero_iff.2 hn.le⟩ hn ?_ ?_).symm
      · rw [Complex.exp_ofReal_mul_I_re]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le ht'.1
            (le_add_of_le_of_nonneg ht'.2 (div_nonneg hπ.le zero_le_two))
      · rw [Complex.exp_ofReal_mul_I_im]
        exact Real.sin_nonneg_of_nonneg_of_le_pi ((div_nonneg hπ.le zero_le_two).trans ht'.1) ht'.2
    have esub : ∀ P Q : Chain M.Surface, P - Q = P + (-1 : ℚ) • Q := fun P Q => by
      rw [neg_one_smul, sub_eq_add_neg]
    have h := chainClass_positions_disk_eq_zero hg.continuous hg'.continuous hva hvc hvb
      (τa := M.tether fun _ => true) (τb := M.movedTether s fun _ => true)
      (ax := θ) (av := aY) (bY := bY) (bx := θ') hθ.symm rfl rfl rfl rfl hθ'.symm
      (esub _ _ ▸ hcyc.add (hcyc'.smul (-1)))
    rw [esub, chainClass_add hcyc (hcyc'.smul (-1)), chainClass_smul hcyc', neg_one_smul,
      ← sub_eq_add_neg, sub_eq_zero] at h
    exact h
  rw [degreeOf, degreeOf, ← hcls, add_sub_add_right_eq_sub,
    pairValue_sub_pairValue M.form_spec.2.1 M.standardSpan_isotropic
      (M.movedSpan_isotropic hs.mem) (hc θ θ' hx hx')]
  have e := Finset.sum_congr rfl fun ε (_ : ε ∈ (Finset.univ : Finset (Fin n → Bool))) =>
    Finset.sum_congr rfl fun ε' (_ : ε' ∈ (Finset.univ : Finset (Fin n → Bool))) => hkey ε ε'
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e
  have hN : (Fintype.card (Fin n → Bool) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [meanNumber]
  rw [add_sub_add_right_eq_sub, ← sub_div, e]
  field_simp

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
