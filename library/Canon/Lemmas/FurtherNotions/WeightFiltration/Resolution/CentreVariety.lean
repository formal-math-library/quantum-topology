/-
The centre of the equations of a stage is a torus variety.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.CentreChart
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.StageCentre

/-!
# The centre as a variety

The centre of the equations of a stage of weak resolution is a smooth closed subvariety of the stage
that is stable under the torus.

## Main results

* `FurtherNotions.WeightFiltration.IsChart.of_surjective`: local coordinates on a closed subvariety that
  is given locally by some of the local coordinates.
* `FurtherNotions.WeightFiltration.Stage.exists_centre`
-/

open MvPolynomial

namespace FurtherNotions.WeightFiltration

/-- **Local coordinates on a subvariety.**  Let a closed subvariety with the ring of functions `B`
be given near a point by the vanishing of some of the local coordinates.  Then the others are local
coordinates on it. -/
theorem IsChart.of_surjective {A B ι κ : Type*} [CommRing A] [Algebra ℂ A] [IsNoetherianRing A]
    [CommRing B] [Algebra ℂ B] [Finite ι] [Finite κ] {π : A →ₐ[ℂ] B} (hπ : Function.Surjective π)
    {ψ : B →ₐ[ℂ] ℂ} {y : ι → A} {x : κ → A} (h : IsChart (ψ.comp π) (Sum.elim y x))
    (hy : ∀ a, π a = 0 → ∃ u, ψ (π u) ≠ 0 ∧ u * a ∈ Ideal.span (Set.range y))
    (hy' : ∀ i, ∃ u, ψ (π u) ≠ 0 ∧ π (u * y i) = 0) : IsChart ψ fun i => π (x i) := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  obtain ⟨hx, ⟨u, D, hu, hD, hD'⟩, hspan⟩ := h
  -- the functions that vanish on the subvariety near the point
  let M : Ideal A := glue {ψ.comp π} fun _ => RingHom.ker π
  have hM : ∀ {a}, a ∈ M ↔ ∃ u, ψ (π u) ≠ 0 ∧ π (u * a) = 0 := fun {a} =>
    ⟨fun h => h _ rfl, fun h q hq => by rw [Set.mem_singleton_iff.1 hq]; exact h⟩
  have hyM : Ideal.span (Set.range y) ≤ M :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun i => hM.2 (hy' i))
  have hDM : ∀ i a, π a = 0 → D (Sum.inr i) a ∈ M := by
    intro i a ha
    obtain ⟨v, hv, hva⟩ := hy a ha
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hva
    have h1 : D (Sum.inr i) (v * a) ∈ M := by
      rw [← hc, map_sum]
      refine sum_mem fun j _ => ?_
      rw [Derivation.leibniz,
        show D (Sum.inr i) (y j) = 0 from hD' (Sum.inr i) (Sum.inl j) (by simp), smul_zero,
        zero_add]
      exact Ideal.mul_mem_right _ _ (hyM (Ideal.subset_span ⟨j, rfl⟩))
    have h2 : a ∈ M := hM.2 ⟨1, by simp, by simpa using ha⟩
    have h3 : v * D (Sum.inr i) a ∈ M := by
      have := sub_mem h1 (Ideal.mul_mem_right (D (Sum.inr i) v) _ h2)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at this
      convert this using 1
      ring
    obtain ⟨w, hw, hwa⟩ := hM.1 h3
    exact hM.2 ⟨w * v, by simp [hw, hv], by rwa [mul_assoc]⟩
  obtain ⟨Q, hQ⟩ := IsNoetherian.noetherian (RingHom.ker π)
  have hQ' : ∀ q ∈ Q, π q = 0 := fun q hq => hQ.le (Ideal.subset_span hq)
  choose! w hw hwD using fun q hq i => hM.1 (hDM i q (hQ' q hq))
  let W : A := ∏ q ∈ Q, ∏ i, w q i
  have hW : ψ (π W) ≠ 0 := by
    simp only [W, map_prod, Finset.prod_ne_zero_iff]
    exact fun q hq i _ => hw q hq i
  have hWD : ∀ i a, π a = 0 → π ((W • D (Sum.inr i)) a) = 0 := by
    intro i a ha
    have ha' : a ∈ Ideal.span (Q : Set A) := hQ.ge ha
    clear ha
    induction ha' using Submodule.span_induction with
    | mem q hq =>
      have hdvd : w q i ∣ W := (Finset.dvd_prod_of_mem (w q) (Finset.mem_univ i)).trans
        (Finset.dvd_prod_of_mem (fun q => ∏ i, w q i) hq)
      obtain ⟨t, ht⟩ := hdvd
      rw [Derivation.smul_apply, smul_eq_mul, ht, mul_right_comm, map_mul, hwD q hq i, zero_mul]
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | smul r a ha h =>
      rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, h,
        show π a = 0 from hQ.le ha, mul_zero, zero_mul, add_zero]
  refine ⟨fun i => hx (Sum.inr i), ⟨π (W * u), fun i => Derivation.liftOfSurjective hπ (hWD i), ?_,
    fun i => ?_, fun i j hij => ?_⟩, fun b hb => ?_⟩
  · rw [map_mul, map_mul]
    exact mul_ne_zero hW hu
  · rw [Derivation.liftOfSurjective_apply, Derivation.smul_apply, smul_eq_mul]
    exact congr_arg (fun a => π (W * a)) (hD (Sum.inr i))
  · rw [Derivation.liftOfSurjective_apply, Derivation.smul_apply, smul_eq_mul,
      show D (Sum.inr i) (x j) = 0 from hD' (Sum.inr i) (Sum.inr j) (by simpa using hij), mul_zero,
      map_zero]
  · obtain ⟨a, rfl⟩ := hπ b
    obtain ⟨v, hv, hva⟩ := hspan a hb
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hva
    choose t ht hty using hy'
    refine ⟨π ((∏ i, t i) * v), ?_, ?_⟩
    · rw [map_mul, map_mul]
      refine mul_ne_zero ?_ hv
      simpa [Finset.prod_ne_zero_iff] using ht
    · rw [← map_mul, mul_assoc, ← hc, Fintype.sum_sum_type, mul_add, map_add, Finset.mul_sum,
        map_sum, Finset.sum_eq_zero, zero_add, Finset.mul_sum, map_sum]
      · refine sum_mem fun i _ => ?_
        rw [← mul_assoc, map_mul]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
      · intro i _
        obtain ⟨s, hs⟩ := Finset.dvd_prod_of_mem t (Finset.mem_univ i)
        rw [hs, show t i * s * (c (Sum.inl i) * Sum.elim y x (Sum.inl i)) =
          s * c (Sum.inl i) * (t i * y i) by simp only [Sum.elim_inl]; ring, map_mul, hty, mul_zero]

/-- The points of an affine variety form a Zariski closed set. -/
theorem isZariskiClosed_range {A ι : Type*} [CommRing A] [Algebra ℂ A] {z : ι → A}
    (hz : Algebra.adjoin ℂ (Set.range z) = ⊤) :
    IsZariskiClosed (Set.range fun (ψ : A →ₐ[ℂ] ℂ) i => ψ (z i)) := by
  have hπ : Function.Surjective (aeval z : MvPolynomial ι ℂ →ₐ[ℂ] A) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, hz]
  refine ⟨{F | aeval z F = 0}, fun y => ⟨?_, fun hy => ?_⟩⟩
  · rintro ⟨ψ, rfl⟩ F hF
    have := congr_arg ψ (show aeval z F = 0 from hF)
    rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at this
    rwa [← coe_aeval_eq_eval]
  · have hy' : RingHom.ker (aeval z : MvPolynomial ι ℂ →ₐ[ℂ] A) ≤
        RingHom.ker (aeval y : MvPolynomial ι ℂ →ₐ[ℂ] ℂ) := fun F hF => by
      rw [RingHom.mem_ker, ← hy F hF, ← coe_aeval_eq_eval]
      rfl
    refine ⟨AlgHom.liftOfSurjective _ hπ (aeval y) hy', _root_.funext fun i => ?_⟩
    have h := AlgHom.liftOfSurjective_apply _ hπ (aeval y) hy' (X i)
    rwa [aeval_X, aeval_X] at h

/-- The points at which no block of coordinates vanishes form an open set. -/
theorem TorusSpace.isOpen_stable {κ : Type} (S : TorusSpace κ) : IsOpen S.stable := by
  have : S.stable = ⋂ j, ⋃ i ∈ S.block j, {y | y i ≠ 0} := by
    ext
    simp [stable]
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_biUnion fun i _ =>
    isOpen_ne_fun (continuous_apply i) continuous_const

namespace Stage

variable {κ : Type} {d : ℕ} {X : Stage κ d}

variable (X) in
/-- The points of a stage as a torus variety. -/
def toTorusVariety : TorusVariety κ where
  toTorusSpace := X.toTorusSpace
  carrier := (Set.range fun (φ : X.ring →ₐ[ℂ] ℂ) i => φ (X.coord i)) ∩ X.stable
  exists_isZariskiClosed := ⟨_, isZariskiClosed_range X.adjoin_coord, rfl⟩
  isSubmanifoldAt := by
    rintro _ ⟨⟨φ, rfl⟩, hφ⟩
    obtain ⟨n, -, x, hx⟩ := X.exists_isChart φ hφ
    obtain ⟨r, g, hg, hg', hgY⟩ := hx.isSubmanifoldAt X.adjoin_coord
    refine ⟨r, g, hg, hg', ?_⟩
    filter_upwards [hgY, X.isOpen_stable.mem_nhds hφ] with y hy hys
    rw [← hy]
    exact and_iff_left hys
  torusAct_mem := by
    rintro t _ ⟨⟨φ, rfl⟩, hφ⟩
    have h : torusAct X.weight t (fun i => φ (X.coord i)) =
        fun i => φ.comp (X.act t) (X.coord i) := by
      ext i
      rw [AlgHom.comp_apply, X.act_coord, map_smul]
      rfl
    rw [h]
    exact ⟨⟨_, rfl⟩, X.comp_act_mem_points hφ t⟩
  isBounded := by
    obtain ⟨C, hC⟩ := X.isBounded
    refine ⟨C, ?_⟩
    rintro _ ⟨⟨φ, rfl⟩, hφ⟩
    exact hC _ ⟨hφ, φ, fun i => rfl⟩

/-- The image of the torus variety of a stage in the projective space. -/
theorem image_toTorusVariety : X.toTorusVariety.image = X.pointImage := by
  ext p
  constructor
  · rintro ⟨_, ⟨⟨φ, rfl⟩, hφ⟩, rfl⟩
    exact ⟨φ, hφ, rfl⟩
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨_, ⟨⟨φ, rfl⟩, hφ⟩, rfl⟩

/-- **The centre of the equations of a stage is a stage**, with any equations. -/
theorem exists_centre {v : List ℚ} {I : ℚ → Ideal X.ring}
    (hI : IsGlobalCentre X.points X.weightedEqs v I)
    (hact : ∀ t c, ∀ a ∈ I c, X.act t a ∈ I c) : ∃ Y : Stage κ d, Y.pointImage =
      (fun φ k => φ (X.coord (X.base k))) '' {φ ∈ X.points | ∀ a ∈ I 1, φ a = 0} := by
  have : IsNoetherianRing X.ring := Algebra.FiniteType.isNoetherianRing ℂ X.ring
  -- a weight that does not exceed those of the centre
  obtain ⟨c, hc, hcv⟩ : ∃ c > 0, ∀ w ∈ v, c ≤ w := by
    have hpos : ∀ w ∈ v, 0 < w := fun w => hI.pos
    clear hI
    induction v with
    | nil => exact ⟨1, one_pos, by simp⟩
    | cons w v ih =>
      obtain ⟨c, hc, hcv⟩ := ih fun w hw => hpos w (List.mem_cons_of_mem _ hw)
      exact ⟨min w c, lt_min (hpos w List.mem_cons_self) hc, by
        simpa using fun w hw => .inr (hcv w hw)⟩
  have hzero : ∀ φ ∈ X.points, (∀ a ∈ I c, φ a = 0) ↔ ∀ a ∈ I 1, φ a = 0 := by
    refine fun φ hφ => ⟨fun h a ha => ?_, fun h a => hI.apply_eq_zero hφ h hc⟩
    by_contra hφa
    obtain ⟨b, hb, hφb⟩ := hI.exists_apply_ne_zero φ hφ ⟨a, ha, hφa⟩ c
    exact hφb (h b hb)
  let π : X.ring →ₐ[ℂ] X.ring ⧸ I c := Ideal.Quotient.mkₐ ℂ (I c)
  have hπ : Function.Surjective π := Ideal.Quotient.mkₐ_surjective ℂ (I c)
  have hπ0 : ∀ {a}, π a = 0 ↔ a ∈ I c := Ideal.Quotient.eq_zero_iff_mem
  let Y : Stage κ d :=
    { X.toTorusSpace with
      ring := X.ring ⧸ I c
      coord := fun i => π (X.coord i)
      adjoin_coord := ?_
      act := fun t => Ideal.quotientMapₐ (I c) (X.act t) (hact t c)
      act_coord := fun t i => ?_
      exists_isChart := fun ψ hψ => ?_
      isBounded := ?_
      eqs := ⊥
      act_mem_eqs := by simp }
  · refine ⟨Y, Set.ext fun p => ⟨?_, ?_⟩⟩
    · rintro ⟨(ψ : X.ring ⧸ I c →ₐ[ℂ] ℂ), hψ, rfl⟩
      exact ⟨ψ.comp π, ⟨hψ, (hzero (ψ.comp π) hψ).1 fun a ha => by
        rw [AlgHom.comp_apply, hπ0.2 ha, map_zero]⟩, rfl⟩
    · rintro ⟨φ, ⟨hφ, hφI⟩, rfl⟩
      exact ⟨Ideal.Quotient.liftₐ (I c) φ ((hzero φ hφ).2 hφI), hφ, rfl⟩
  · rw [Set.range_comp' π X.coord, ← AlgHom.map_adjoin, X.adjoin_coord, Algebra.map_top,
      AlgHom.range_eq_top]
    exact hπ
  · change π (X.act t (X.coord i)) = _
    rw [X.act_coord, map_smul]
  · have hφI : ∀ a ∈ I 1, ψ.comp π a = 0 := (hzero (ψ.comp π) hψ).1 fun a ha => by
      rw [AlgHom.comp_apply, hπ0.2 ha, map_zero]
    obtain ⟨f, l, h, -, rfl, hIl⟩ := hI.exists_isCentreNear (ψ.comp π) hψ hφI
    obtain ⟨n, hn, x, hx⟩ := X.exists_isChart (ψ.comp π) hψ
    obtain ⟨S, hS⟩ := h.exists_isChart hx
    have hchart := hS.of_surjective hπ (fun a ha => ?_) fun i => ?_
    · refine ⟨_, ?_, hchart.exists_fin⟩
      exact ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans (by simp)).trans hn
    · obtain ⟨n, hn⟩ := (hIl c).1 a (hπ0.1 ha)
      refine ⟨f ^ n, ?_, weightIdeal_le_of_pos (fun p hp => ?_) hc hn⟩
      · rw [map_pow, map_pow]
        exact pow_ne_zero n h.apply_ne_zero
      · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hp
        exact Ideal.subset_span ⟨i, rfl⟩
    · have hi := List.get_mem l i
      obtain ⟨n, hn⟩ := (hIl c).2 (l.get i).1 (weightIdeal_antitone l
        (hcv _ (List.mem_map_of_mem hi)) (mem_weightIdeal_of_mem hi))
      refine ⟨f ^ n, ?_, hπ0.2 hn⟩
      rw [map_pow, map_pow]
      exact pow_ne_zero n h.apply_ne_zero
  · obtain ⟨C, hC⟩ := X.isBounded
    refine ⟨C, ?_⟩
    rintro y ⟨hy, ψ, hψ⟩
    exact hC _ ⟨hy, ψ.comp π, hψ⟩

end Stage

end FurtherNotions.WeightFiltration
