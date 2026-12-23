import Canon.Lemmas.FloerAnalysis.CLS.TriangleFromArcs
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.DiskLaw
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.MovedPair

/-!
# Torsion and the centre

Whole turns along the two systems with equal classes bound a disc from a generator to itself, and
its index less twice its multiplicity is, up to sign, the growth of the number.  So when all such
classes have index twice the multiplicity, the growth vanishes on the common classes of the two
Lagrangians, and the class of the generator reaches the centre.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.chainShift_eq_zero_of_torsion`:
  no growth.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.isCentred_of_torsion`: the
  centre is reached. -/

open Set Function Metric Module Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.IND FloerAnalysis.TransverseField HeegaardFloer.ModelDisk
  FiniteTypeFoundations.MoritaCore

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

open scoped Manifold ContDiff Topology Real unitInterval

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

namespace GradingModel

variable {n : ℕ} {M : GradingModel n} {s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}
  {x : SymmetricProductSpace M.Surface n} {θ θ' : Fin n → ℝ}

/-- **Torsion leaves no growth**: whole turns of the two systems with one class keep the number. -/
theorem chainShift_eq_zero_of_torsion (hn : 0 < n) (hs : M.IsGeneral s)
    (hx : SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (θ k))) = x)
    (hx' : SymmetricProductSpace.mk (fun k => M.movedCircle s k (Circle.exp (θ' k))) = x)
    (htor : ∀ (φ : WhitneyClass (torus (range ∘ M.circle)) (torus (range ∘ M.movedCircle s)) x x)
      (μ m : ℤ), IsMaslovIndex (range ∘ M.circle) (range ∘ M.movedCircle s) φ μ →
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ M.circle)
          (range ∘ M.movedCircle s) M.base φ m → μ = 2 * m)
    {N K : Fin n → ℤ} (hNK : M.standardSum N = M.movedSum s K) :
    chainShift M.form (M.classMap ℚ (frameWinding 1)) (M.classMap ℚ (frameWinding (M.reading s)))
      (M.positionClass s θ θ') (M.standardSum N) (M.movedSum s K) = 0 := by
  have hg := M.circle_attaching.isCurveFamily
  have hg' := M.isCurveFamily_movedCircle s
  set ζ := fun k => θ k + N k * (2 * π) with hζ
  set ζ' := fun k => θ' k + K k * (2 * π) with hζ'
  have hexp : ∀ (a : ℝ) (m : ℤ), Circle.exp (a + m * (2 * π)) = Circle.exp a := fun a m =>
    Circle.exp_eq_exp.2 ⟨m, rfl⟩
  have hy : SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (ζ k))) = x := by
    simpa only [hζ, hexp] using hx
  have hy' : SymmetricProductSpace.mk (fun k => M.movedCircle s k (Circle.exp (ζ' k))) = x := by
    simpa only [hζ', hexp] using hx'
  -- the turns make a disc
  set A := fun k => curvePath (M.circle k) (hg.continuous k) (θ k) (ζ k)
  set B := fun k => curvePath (M.movedCircle s k) (hg'.continuous k) (θ' k) (ζ' k)
  set pa := ((Path.pi A).map SymmetricProductSpace.mk.continuous).cast hx.symm hy.symm
  set pB := ((Path.pi B).map SymmetricProductSpace.mk.continuous).cast hx'.symm hy'.symm
  have hB : ∀ r, pB r ∈ torus (range ∘ M.movedCircle s) := fun r =>
    ⟨fun k => B k r, fun k => ⟨_, rfl⟩, rfl⟩
  obtain ⟨u, hu, hbd⟩ := Surgery.exists_isWhitneyDisk_of_turns M.isOfType
    (show 2 ≤ n ∨ (n = 1 ∧ n ≤ 1) by omega) pa (pB.trans (Path.refl x))
    (Tα := torus (range ∘ M.circle)) (Tβ := torus (range ∘ M.movedCircle s))
    (fun r => ⟨fun k => A k r, fun k => ⟨_, rfl⟩, rfl⟩)
    (fun r => by
      rw [Path.trans_apply]
      split
      exacts [hB _, by simpa using hB 0])
    fun v => by
      have := M.isOfType.pathConnectedSpace
      choose Ha hHa using fun k => Surgery.exists_isCircleLift v (hg.continuous k)
      choose Hb hHb using fun k => Surgery.exists_isCircleLift v (hg'.continuous k)
      have e : ∀ (c : C(Circle, M.Surface)) (H : ℝ → ℝ), Surgery.IsCircleLift v c H → ∀ (a : ℝ)
          (m : ℤ), (H (a + m * (2 * π)) - H a) / (2 * π) =
            (m : ℝ) * (Circle.degree (v.comp c) : ℝ) := fun c H hH a m => by
        rw [Circle.lift_add_int_mul (f := v.comp c) hH.1 (fun r => hH.2 r)]
        field_simp
        exact add_sub_cancel_left _ _
      obtain ⟨c₀, hc₀⟩ := Circle.exp_surjective (ClassExistence.productMap (d := n) v x)
      rw [Circle.displacement_trans, Circle.displacement_eq _ (Path.refl x)
        (ContinuousMap.const _ c₀) (fun _ => hc₀), ContinuousMap.const_apply,
        ContinuousMap.const_apply, sub_self, zero_div, add_zero,
        Joined.displacement_productMap, Joined.displacement_productMap]
      simp only [A, B, ζ, ζ', Surgery.displacement_curvePath _ (hHa _),
        Surgery.displacement_curvePath _ (hHb _)]
      have hc := LinearMap.congr_fun hNK (cls v)
      simp only [standardSum, movedSum, LinearMap.sum_apply, LinearMap.smul_apply,
        circleClass_apply, degree_cls, smul_eq_mul] at hc
      have hc' : ((∑ k, N k * Circle.degree (v.comp (M.generatorMap (.inl k))) : ℤ) : ℝ) =
          ((∑ k, K k * Circle.degree (v.comp ((⟨s, s.continuous⟩ : C(M.Surface, M.Surface)).comp
            (M.generatorMap (.inl k)))) : ℤ) : ℝ) := by
        exact_mod_cast hc
      push_cast at hc'
      convert hc' using 1
      · exact Finset.sum_congr rfl fun k _ => e (M.generatorMap (.inl k)) _ (hHa k) _ _
      · exact Finset.sum_congr rfl fun k _ =>
          e ((⟨s, s.continuous⟩ : C(M.Surface, M.Surface)).comp (M.generatorMap (.inl k))) _
            (hHb k) _ _
  have hπ := Real.pi_pos
  have hext : ∀ {τ : ℝ} {z : closedBall (0 : ℂ) 1}, Complex.exp (τ * Complex.I) = z →
      diskExtension u (Complex.exp (τ * Complex.I)) = u z := fun {τ z} h => by
    rw [h, diskExtension, dif_pos (Subtype.coe_prop _), Subtype.coe_eta]
  have hconst : ∀ e : closedBall (0 : ℂ) 1, ‖(e : ℂ)‖ = 1 → (e : ℂ).re ≤ 0 → 0 ≤ (e : ℂ).im →
      u e = x := fun e he hr hi => by
    obtain ⟨t, ht, -, hhi⟩ := Surgery.exists_strip_zero_eq he hr
    obtain rfl : WhitneyPath.strip (t, 0) = e := Subtype.ext ht
    rw [(hbd t).2, Path.trans_apply]
    rcases (hhi hi).eq_or_lt with e | e
    · rw [dif_pos e.ge, show (⟨2 * (t : ℝ), _⟩ : I) = 1 from Subtype.ext (by
        simp only [Icc.coe_one]; linarith), pB.target]
    · rw [dif_neg (not_le.2 e)]
      rfl
  -- its lifts
  set va := fun k τ => θ k + (τ / π + 1 / 2) * (ζ k - θ k) with hva'
  set vb := fun k τ => θ' k + (3 - 2 * (τ / π)) * (ζ' k - θ' k) with hvb'
  have hva : IsBoundaryLift M.circle u (-(π / 2)) (π / 2) va := by
    refine ⟨fun k => by simp only [va]; fun_prop, fun τ hτ => ?_⟩
    have h1 : τ / π + 1 / 2 ∈ Icc (0 : ℝ) 1 := by
      rw [mem_Icc, div_add_div _ _ hπ.ne' two_ne_zero, le_div_iff₀ (by positivity),
        div_le_one (by positivity)]
      constructor <;> nlinarith [hτ.1, hτ.2]
    rw [hext (z := WhitneyPath.strip (⟨_, h1⟩, 1)) (by
      rw [FloerAnalysis.coe_strip_right]; congr 3; field_simp; exact eq_sub_iff_add_eq.2 rfl),
          (hbd _).1]
    refine congrArg _ (funext fun k => congrArg (M.circle k) (congrArg Circle.exp ?_))
    simp only [va]
    ring
  have hvb : IsBoundaryLift (M.movedCircle s) u π (3 * π / 2) vb := by
    refine ⟨fun k => by simp only [vb]; fun_prop, fun τ hτ => ?_⟩
    have h1 : τ / π ∈ Icc (1 : ℝ) (3 / 2) :=
      ⟨by rw [le_div_iff₀ hπ]; linarith [hτ.1], by rw [div_le_iff₀ hπ]; linarith [hτ.2]⟩
    have h2 : 3 / 2 - τ / π ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 h1.2, sub_le_comm.1
        (le_trans (by norm_num) h1.1)⟩
    rw [hext (z := WhitneyPath.strip (⟨_, h2⟩, 0)) (by
      rw [FloerAnalysis.coe_strip_left]; congr 3; field_simp; exact eq_sub_iff_add_eq.2
          (add_sub_cancel _ _)), (hbd _).2,
      Path.trans_apply, dif_pos (show 3 / 2 - τ / π ≤ 1 / 2 from sub_le_comm.1
          (le_trans (by norm_num) h1.1))]
    refine congrArg _ (funext fun k => congrArg (M.movedCircle s k) (congrArg Circle.exp ?_))
    simp only [vb]
    ring
  -- data and invariants
  obtain ⟨D, hD⟩ := exists_isSystemsData (pairMaps_mem hs.mem) (pairMaps_crosses hs)
    (fun _ => ⟨0, 1, zero_ne_one, fun k _ => by fin_cases k <;> simp⟩)
    (finite_cornerSet (s := s) hx) (Or.inl rfl)
    (Fin.forall_fin_two.2 ⟨fun k => Or.inr (Or.inl (Or.inl ⟨k, rfl⟩)),
      fun k => Or.inr (Or.inl (Or.inr ⟨k, rfl⟩))⟩)
    (fun p hp => cornerSet_stems hs hx hx' p hp) ![fun _ => true, fun _ => true]
  have hI : M.IsPairData s x (fun _ => true) (fun _ => true) D :=
    hD.isPairData (i := 0) (j := 1) rfl hs.mem subset_rfl
  have ht : ∀ g : Fin n → Circle → M.Surface, orient (fun _ => true) g = g := fun g =>
    funext fun k => funext fun t => by simp [orient]
  have hsa : ∀ θ : Fin n → ℝ, signAngle (fun _ => true) θ = θ := fun θ => funext fun k => rfl
  have hA' := hI.standard
  have hB' := hI.moved
  have hτ := hI.tether
  have hτ' := hI.moved_tether
  rw [ht] at hA' hB' hτ hτ'
  have hoff : ∀ {t : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}, t ∈ M.fixedGroup →
      ∀ p ∈ M.disc, p ∉ ⋃ k, range (M.movedCircle t k) := fun ht p hp h => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact M.notMem_movedCircle ht hp k hk
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hg hg'
    (SmallTranslate.crosses_of_isTransversePair hs.transverse) (Quot.mk _ ⟨u, hu⟩ :
      WhitneyClass (torus (range ∘ M.circle)) (torus (range ∘ M.movedCircle s)) x x)
  obtain ⟨m, hm⟩ := CLS.exists_hasClassMultiplicity
    (p := M.base) (a := range ∘ M.circle) (b := range ∘ M.movedCircle s)
    (fun k h => hA'.basepoint_notMem (mem_iUnion.2 ⟨k, h⟩))
    (fun k h => hB'.basepoint_notMem (mem_iUnion.2 ⟨k, h⟩))
    (Quot.mk _ ⟨u, hu⟩ :
      WhitneyClass (torus (range ∘ M.circle)) (torus (range ∘ M.movedCircle s)) x x)
  obtain ⟨-, -, e⟩ := degreeDrop_eq_of_lifts hI.index hA' hB'
    (SmallTranslate.crosses_of_isTransversePair hs.transverse) hτ hτ'
    (fun p hp => Or.inr (Or.inr hp)) (fun p hp => Or.inr (Or.inr hp)) hD.sum_sign
    (fun q hq => by
      obtain ⟨γ, hγ, h₀, h₁, hd⟩ := M.exists_path_to_zero (hI.zeros_eq ▸ hq)
      exact ⟨γ, hγ, h₀, h₁, fun r h => h.elim (hoff (pairMaps_mem hs.mem 0) _ (hd r))
        (hoff hs.mem _ (hd r))⟩)
    hu hconst hva hvb (ax := θ) (aY := ζ) (bY := ζ') (bx := θ')
    (funext fun k => by simp only [va]; field_simp; ring)
    (funext fun k => by simp only [va]; field_simp; ring)
    (funext fun k => by simp only [vb]; field_simp; ring)
    (funext fun k => by simp only [vb]; field_simp; ring) hμ hm
  have e' := crossingValue_turned hs hx hx' hI N K
  rw [hsa, hsa, hsa, hsa, ht, ht] at e'
  rw [htor _ μ m hμ hm, sub_self, Int.cast_zero, e'] at e
  linarith

/-- The standard system spans a Lagrangian. -/
theorem orthogonal_standardSpan : M.form.orthogonal (M.standardSpan ℚ) = M.standardSpan ℚ := by
  obtain ⟨hQ, -, hn, hfin, hdim⟩ := (exists_intersectionForm ℚ M.isOfType M.isDualPair
    M.circle_attaching M.dual_attaching).choose_spec
  exact hQ.orthogonal_span_eq hn hdim M.isDualPair M.circle_attaching M.dual_attaching

/-- So does a moved system. -/
theorem orthogonal_movedSpan (hs : s ∈ M.fixedGroup) :
    M.form.orthogonal (M.movedSpan s ℚ) = M.movedSpan s ℚ := by
  obtain ⟨-, -, -, hfin, -⟩ := (exists_intersectionForm ℚ M.isOfType M.isDualPair
    M.circle_attaching M.dual_attaching).choose_spec
  have hn := M.form_spec.2.2
  have hinj : Injective (M.pushClass s) := fun a b h => sub_eq_zero.1 <| hn.1 _ fun c => by
    rw [map_sub, LinearMap.sub_apply, ← form_pushClass hs a c, ← form_pushClass hs b c, h,
      sub_self]
  have hsurj := LinearMap.surjective_of_injective hinj
  refine le_antisymm (fun p hp => ?_) fun p hp q hq => M.movedSpan_isotropic hs q hq p hp
  obtain ⟨p, rfl⟩ := hsurj p
  rw [← map_standardSpan] at hp ⊢
  refine Submodule.mem_map_of_mem (orthogonal_standardSpan (M := M) ▸ fun q hq => ?_)
  have := hp _ (Submodule.mem_map_of_mem hq)
  rwa [form_pushClass hs] at this

/-- **At a torsion generator the class reaches the centre.** -/
theorem isCentred_of_torsion (hs : M.IsGeneral s)
    (hx : SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (θ k))) = x)
    (hx' : SymmetricProductSpace.mk (fun k => M.movedCircle s k (Circle.exp (θ' k))) = x)
    (htor : ∀ (φ : WhitneyClass (torus (range ∘ M.circle)) (torus (range ∘ M.movedCircle s)) x x)
      (μ m : ℤ), IsMaslovIndex (range ∘ M.circle) (range ∘ M.movedCircle s) φ μ →
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ M.circle)
          (range ∘ M.movedCircle s) M.base φ m → μ = 2 * m) :
    IsCentred (M.standardSpan ℚ) (M.movedSpan s ℚ) (M.classMap ℚ (frameWinding 1))
      (M.classMap ℚ (frameWinding (M.reading s))) (M.positionClass s θ θ') := by
  obtain ⟨-, -, -, hfin, -⟩ := (exists_intersectionForm ℚ M.isOfType M.isDualPair
    M.circle_attaching M.dual_attaching).choose_spec
  obtain ⟨-, halt, hn⟩ := M.form_spec
  refine (isCentred_iff_chainShift_diag halt M.standardSpan_isotropic
    (M.movedSpan_isotropic hs.mem) hn orthogonal_standardSpan (orthogonal_movedSpan hs.mem)).2
    fun m hm => ?_
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    have h : m ∈ M.standardSpan ℚ := hm.1
    rw [standardSpan, range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at h
    simp [chainShift, h]
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hm.1
  obtain ⟨q', hq'⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hm.2
  obtain ⟨⟨b, hb⟩, hN⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) (Sum.elim q q')
  choose N hN using hN
  set c : ℚ := (b : ℚ)
  have hc : c ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hb)
  simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at hN
  have eN : c • m = M.standardSum fun k => N (.inl k) := by
    rw [← hq, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, hN]; rfl
  have eK : c • m = M.movedSum s fun k => N (.inr k) := by
    rw [← hq', Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, hN]; rfl
  have e := chainShift_eq_zero_of_torsion hpos hs hx hx' htor (eN.symm.trans eK)
  rw [← eN, ← eK, chainShift_diag halt, map_smul, LinearMap.smul_apply, smul_eq_mul] at e
  rw [chainShift_diag halt]
  exact (mul_eq_zero.1 e).resolve_left hc

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
