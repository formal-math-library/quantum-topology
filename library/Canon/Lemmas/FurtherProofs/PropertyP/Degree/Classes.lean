/-
The translates of a connection in the classes of other connections.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.Gauge
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.Sweep

/-!
# The classes of the translates of connections

Let every translate of some connections at which a sum of transports vanishes be equivalent to one
of them.  The zeros of the moved sum of transports of a connection belong to the connections of its
class under gauge transformations and translations, in equal numbers.

## Main definition

* `FurtherProofs.PropertyP.IsPlaneMotion.movedPoints`: the points of the covering whose height
  moves a connection to the class of another one.

## Main results

* `FurtherProofs.PropertyP.IsPlaneMotion.ncard_movedPoints_eq`: their numbers are equal.
* `FurtherProofs.PropertyP.IsPlaneMotion.sign_det_frameDeriv_movedSum`: the signs of the zeros.
* `FurtherProofs.PropertyP.IsPlaneMotion.sum_sign_ne_zero`: the sum of the signs.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- A sum is not zero if multiples of its parts over the classes have a common value. -/
theorem sum_ne_zero_of_forall_mul_eq {α : Type*} [Fintype α] [Nonempty α] (r : Setoid α)
    [DecidableRel r] {f : α → ℝ} {n : α → ℕ} {c : ℝ} (hc : c ≠ 0)
    (h : ∀ k, n k * ∑ j with r j k, f j = c) : ∑ k, f k ≠ 0 := by
  classical
  have h1 : 0 < c * ∑ k, f k := by
    rw [Finset.sum_partition r, Finset.mul_sum]
    refine Finset.sum_pos (fun x hx => ?_) (Finset.univ_nonempty.image _)
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    have h2 : ∑ j with (⟦j⟧ : Quotient r) = ⟦k⟧, f j = ∑ j with r j k, f j :=
      Finset.sum_congr (Finset.filter_congr fun j _ => Quotient.eq) fun _ _ => rfl
    have h3 := h k
    have h4 : ∑ j with r j k, f j ≠ 0 := fun h4 => hc (by rw [← h3, h4, mul_zero])
    have h5 : (n k : ℝ) ≠ 0 := fun h5 => hc (by rw [← h3, h5, zero_mul])
    rw [h2, ← h3, mul_assoc]
    exact mul_pos ((Nat.cast_nonneg _).lt_of_ne' h5) (mul_self_pos.2 h4)
  exact right_ne_zero_of_mul h1.ne'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [Group G] [MulAction G M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {v : Fin 4 → M → ℂ} {ρ : M → ℂ} {μ : ℂ → M → M} {A B : Fin 4 → M → ℍ[ℝ]} {q : G → ℍ[ℝ]} {y y' : M}

namespace IsPlaneMotion

variable (h : IsPlaneMotion G e v ρ μ)

/-- The points of the covering whose height moves the connection `A` to the class of `B`, and which
lie over the translate of `y`. -/
def movedPoints (q : G → ℍ[ℝ]) (A B : Fin 4 → M → ℍ[ℝ]) (y : M) : Set h.rootData.Cover :=
  {p | IsGaugeEquivalent e q (fun i x => A i (μ (h.height p) x)) B ∧
    μ (-h.height p) (h.rootData.proj p) = y}

theorem exp_height (p : h.rootData.Cover) :
    Complex.exp (Real.pi * h.height p) = h.rootData.root () p := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [height, mul_div_cancel₀ _ hπ, Complex.exp_log (RootData.root_ne_zero () p)]

/-- The motion by the height depends on the root only. -/
theorem move_height {p : h.rootData.Cover} {z : ℂ}
    (hz : Complex.exp (Real.pi * z) = h.rootData.root () p) (x : M) : μ (h.height p) x = μ z x := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((h.exp_height p).trans hz.symm)
  have hπ : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h1 : h.height p = z + n * (2 * Complex.I) := by
    refine mul_left_cancel₀ hπ (hn.trans ?_)
    ring
  have h2 : Function.Periodic (fun z => μ z x) (2 * Complex.I) := fun z => by
    simp only [h.add, h.two_rounds]
  rw [h1]
  exact h2.int_mul n z

include h in
/-- The translates of the points over one are points of the covering. -/
theorem exists_proj_eq_move (hy : ρ y = 1) (z : ℂ) : ∃ p : h.rootData.Cover,
    h.rootData.proj p = μ z y ∧ Complex.exp (Real.pi * z) = h.rootData.root () p :=
  ⟨⟨(μ z y, fun _ => Complex.exp (Real.pi * z)), fun _ => by
    show Complex.exp (Real.pi * z) ^ 2 = ρ (μ z y)
    rw [h.place_eq, hy, mul_one, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring⟩, rfl, rfl⟩

theorem ncard_movedPoints (hy : ρ y = 1) : (h.movedPoints q A B y).ncard =
    {r : ℂ | ∃ z, Complex.exp (Real.pi * z) = r ∧
      IsGaugeEquivalent e q (fun i x => A i (μ z x)) B}.ncard := by
  have hinj : InjOn (h.rootData.root ()) (h.movedPoints q A B y) := fun p hp p' hp' hr => by
    refine RootData.Cover.ext ?_ fun _ => hr
    have h1 : ∀ {p}, p ∈ h.movedPoints q A B y → h.rootData.proj p = μ (h.height p) y :=
      fun {p} hp => by rw [← hp.2, h.move_neg]
    rw [h1 hp, h1 hp', height, height, hr]
  rw [← hinj.ncard_image]
  congr 1
  ext r
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, h.exp_height p, hp.1⟩
  · rintro ⟨z, rfl, hz⟩
    obtain ⟨p, hp, hr⟩ := h.exists_proj_eq_move hy z
    have h1 := h.move_height hr
    exact ⟨p, ⟨by simpa only [h1] using hz, by rw [hp, ← h1, h.neg_move]⟩, hr.symm⟩

/-- **The numbers of translates in the classes** are equal. -/
theorem ncard_movedPoints_eq (hy : ρ y = 1) (hy' : ρ y' = 1) {z : ℂ}
    (hB : IsGaugeEquivalent e q (fun i x => A i (μ z x)) B) :
    (h.movedPoints q A B y).ncard = (h.movedPoints q A A y').ncard := by
  rw [h.ncard_movedPoints hy, h.ncard_movedPoints hy']
  refine Eq.trans ?_ (ncard_image_of_injective _
    (mul_right_injective₀ (Complex.exp_ne_zero (Real.pi * z))))
  congr 1
  ext r
  constructor
  · rintro ⟨z', rfl, hz'⟩
    refine ⟨_, ⟨z' + -z, rfl, ?_⟩, ?_⟩
    · have h1 := h.isGaugeEquivalent_comp (hz'.trans hB.symm) (-z)
      simpa only [← h.add, add_neg_cancel, h.zero] using h1
    · beta_reduce
      rw [← Complex.exp_add]
      congr 1
      ring
  · rintro ⟨_, ⟨z', rfl, hz'⟩, rfl⟩
    refine ⟨z' + z, ?_, ?_⟩
    · rw [mul_add, add_comm, Complex.exp_add]
    · have h1 := h.isGaugeEquivalent_comp hz' z
      simp only [← h.add] at h1
      exact h1.trans hB

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [FiniteDimensional ℝ E] {x₀ : M}
  {κ : Type*} [Fintype κ] {γ : κ → PathSystem e G x₀} {w : κ → M → ℝ}
  (he : IsLocalFrameOn I E ∞ e univ) (hw : IsTransportWeight γ w) (ht : IsTwist e q)
include he hw ht

/-- **The signs of the zeros of the moved sums** are those of the equivalent connections. -/
theorem sign_det_frameDeriv_movedSum (hA : IsConnection I q A) (hy : transportSum q γ w B y = 0)
    {p : h.rootData.Cover} (hp : p ∈ h.movedPoints q A B y) :
    SignType.sign (quaternionBasis.det fun l => frameDeriv (h.rootData.liftFrame e) l
      (fun p => movedSum q γ w μ A (h.height p) (h.rootData.proj p)) p) =
        SignType.sign (quaternionBasis.det (movedDeriv e ρ q γ w μ B y)) := by
  have hA' := h.isConnection_comp hA (h.height p)
  have h1 := (hw.transportSum_eq_zero_iff ht he hA' hp.1).1 hy
  obtain ⟨⟨u, hu, rfl⟩, rfl⟩ := hp
  have h2 := ne_zero_of_mem_gaugeGroup hu
  have h3 := funext (h.movedDeriv_gaugeTransform he hw ht hA' hu h1)
  rw [h3, sign_det_mul_mul (inv_ne_zero (h2 _)) (h2 _)]
  exact congrArg (fun v => SignType.sign (quaternionBasis.det v))
    (funext (h.frameDeriv_movedSum_height hw hA p))

/-- **The sum of the signs is not zero** if every connection has the same number of translates which
are zeros, counted with signs. -/
theorem sum_sign_ne_zero {α : Type*} [Fintype α] [Nonempty α] {A : α → Fin 4 → M → ℍ[ℝ]}
    {y : α → M} {c : ℝ} (hA : ∀ k, IsConnection I q (A k)) (hy : ∀ k, ρ (y k) = 1)
    (hS : ∀ k, transportSum q γ w (A k) (y k) = 0)
    (hne : ∀ k j, IsGaugeEquivalent e q (A k) (A j) → y k = y j → k = j)
    (hall : ∀ k z x, ρ x = 1 → transportSum q γ w (fun i x => A k i (μ z x)) x = 0 →
      ∃ j, IsGaugeEquivalent e q (fun i x => A k i (μ z x)) (A j) ∧ x = y j)
    (hr : ∀ k, quaternionBasis.det (movedDeriv e ρ q γ w μ (A k) (y k)) ≠ 0)
    (hc : c ≠ 0) (hsum : ∀ k, ∑ᶠ p ∈ {p | movedSum q γ w μ (A k) (h.height p)
      (h.rootData.proj p) = 0}, (SignType.sign (quaternionBasis.det fun l =>
        frameDeriv (h.rootData.liftFrame e) l (fun p => movedSum q γ w μ (A k) (h.height p)
          (h.rootData.proj p)) p) : ℝ) = c) :
    ∑ k, (SignType.sign (quaternionBasis.det (movedDeriv e ρ q γ w μ (A k) (y k))) : ℝ) ≠ 0 := by
  classical
  -- the translations between the classes
  let r : Setoid α :=
    { r := fun j k => ∃ z, IsGaugeEquivalent e q (fun i x => A k i (μ z x)) (A j)
      iseqv := ⟨fun k => ⟨0, by simpa only [h.zero] using .refl (A k)⟩, fun ⟨z, hz⟩ => ⟨-z, ?_⟩,
        fun ⟨z, hz⟩ ⟨z', hz'⟩ => ⟨z' + z, ?_⟩⟩ }
  · refine sum_ne_zero_of_forall_mul_eq r hc
      (n := fun k => (h.movedPoints q (A k) (A k) (y k)).ncard) fun k => ?_
    have hsign := fun j p (hp : p ∈ h.movedPoints q (A k) (A j) (y j)) =>
      congrArg (SignType.cast (α := ℝ)) (h.sign_det_frameDeriv_movedSum he hw ht (hA k) (hS j) hp)
    have hZ : {p | movedSum q γ w μ (A k) (h.height p) (h.rootData.proj p) = 0} =
        ⋃ j, h.movedPoints q (A k) (A j) (y j) := by
      ext p
      rw [mem_iUnion]
      refine ⟨fun hp => (hall k _ _ (h.place_height p) hp).imp fun j hj => hj, fun ⟨j, hj⟩ => ?_⟩
      have h1 := (hw.transportSum_eq_zero_iff ht he (h.isConnection_comp (hA k) _) hj.1).1 (hS j)
      rw [← hj.2] at h1
      exact h1
    have hfin : {p | movedSum q γ w μ (A k) (h.height p) (h.rootData.proj p) = 0}.Finite := by
      refine not_infinite.1 fun hinf => ?_
      refine hc ((hsum k).symm.trans (finsum_mem_eq_zero_of_infinite ?_))
      refine hinf.mono fun p hp => ⟨hp, ?_⟩
      rw [hZ, mem_iUnion] at hp
      obtain ⟨j, hj⟩ := hp
      rw [Function.mem_support, hsign j p hj]
      rcases (hr j).lt_or_gt with h1 | h1 <;> simp [h1]
    rw [← hsum k]
    rw [hZ] at hfin ⊢
    rw [finsum_mem_iUnion, finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.sum_filter]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hj : (h.movedPoints q (A k) (A j) (y j)).Finite :=
        hfin.subset (subset_iUnion (fun j => h.movedPoints q (A k) (A j) (y j)) j)
      rw [finsum_mem_congr rfl (hsign j), finsum_mem_eq_finite_toFinset_sum _ hj, Finset.sum_const,
        ← ncard_eq_toFinset_card _ hj, nsmul_eq_mul]
      split_ifs with hjk
      · obtain ⟨z, hz⟩ := hjk
        rw [h.ncard_movedPoints_eq (hy j) (hy k) hz]
      · rw [ncard_eq_zero hj |>.2 (eq_empty_of_forall_notMem fun p hp => hjk ⟨_, hp.1⟩)]
        simp
    · exact fun j j' hj => disjoint_left.2 fun p hp hp' =>
        hj (hne _ _ (hp.1.symm.trans hp'.1) (hp.2.symm.trans hp'.2))
    · exact fun j => hfin.subset (subset_iUnion (fun j => h.movedPoints q (A k) (A j) (y j)) j)
  · have h1 := h.isGaugeEquivalent_comp hz.symm (-z)
    simpa only [← h.add, add_neg_cancel, h.zero] using h1
  · have h1 := h.isGaugeEquivalent_comp hz' z
    simp only [← h.add] at h1
    exact h1.trans hz

end IsPlaneMotion

end FurtherProofs.PropertyP
