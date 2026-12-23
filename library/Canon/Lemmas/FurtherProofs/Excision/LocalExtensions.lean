/-
Extensions of an isomorphism of bifold bundles to lifts, near each point.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FreeAutomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Official.MovedLifts

/-!
# Extensions of isomorphisms to lifts

An isomorphism of bifold bundles extends to lifts of the bundles near each point, in two ways which
differ by a sign.  So it extends over an open set when the signs of the local extensions can be
chosen such that they fit.

## Main result

* `FarTopology.Excision.exists_signs`: extensions over open sets as signs.
-/

open scoped Quaternion Topology
open Set Filter InstantonWeb
open FarTopology.Excision.CircleModel (eq_or_neg_of_lifts)
open FurtherProofs.Orbifold.Official

namespace FarTopology.Excision

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P Q : BifoldBundle A} {R R' : Set M}
  {L : SpinLift P R} {L' : SpinLift Q R'} {τ : FrameZeroForm A} {T O : Set M} {m : M}
  {u u' u'' : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ]}

/-- Over the point `m` the quaternions `u` are those of `u'`, up to the sign `e`. -/
def IsSignAt (L : SpinLift P R) (L' : SpinLift Q R')
    (u u' : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ])
    (e : ℤˣ) (m : M) : Prop :=
  ∀ p ∈ L.pieces, ∀ q ∈ L'.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2, A.chart p.1 x = m → A.chart q.1 y = m →
    u p q x y = e • u' p q x y

variable {e e' : ℤˣ}

/-- The relation is symmetric. -/
theorem IsSignAt.symm (h : IsSignAt L L' u u' e m) : IsSignAt L L' u' u e m :=
  fun p hp q hq x hx y hy h1 h2 => by
    rw [h p hp q hq x hx y hy h1 h2, smul_smul, Int.units_mul_self, one_smul]

/-- Signs multiply. -/
theorem IsSignAt.trans (h : IsSignAt L L' u u' e m) (h' : IsSignAt L L' u' u'' e' m) :
    IsSignAt L L' u u'' (e * e') m :=
  fun p hp q hq x hx y hy h1 h2 => by
    rw [h p hp q hq x hx y hy h1 h2, h' p hp q hq x hx y hy h1 h2, smul_smul]

/-- The sign is unique. -/
theorem IsSignAt.eq (h : IsSignAt L L' u u' e m) (h' : IsSignAt L L' u u' e' m)
    (hu : IsLiftedIso L L' τ T u') (hm : m ∈ T) (hR : m ∈ R) (hR' : m ∈ R') : e = e' := by
  obtain ⟨p, hp, x, hx, rfl⟩ := L.exists_piece m hR
  obtain ⟨q, hq, y, hy, hxy⟩ := L'.exists_piece _ hR'
  have h1 := (h p hp q hq x hx y hy rfl hxy).symm.trans (h' p hp q hq x hx y hy rfl hxy)
  have h2 : u' p q x y ≠ 0 := norm_ne_zero_iff.1 (by
    rw [(hu.liftsRotation hp hq hx hy hxy.symm hm).1]; exact one_ne_zero)
  have h3 : ((e : ℤ) : ℝ) • u' p q x y = ((e' : ℤ) : ℝ) • u' p q x y := by
    rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    exact h1
  exact Units.ext (by exact_mod_cast smul_left_injective ℝ h2 h3)

/-- **Two extensions differ by a sign** which is constant near each point. -/
theorem exists_isSignAt (h : IsLiftedIso L L' τ O u) (h' : IsLiftedIso L L' τ O u')
    (hO : IsOpen O) (hm : m ∈ O) (hR : m ∈ R) (hR' : m ∈ R') :
    ∃ e, ∀ᶠ z in 𝓝 m, IsSignAt L L' u u' e z := by
  obtain ⟨p, hp, x, hx, rfl⟩ := L.exists_piece m hR
  obtain ⟨q, hq, y, hy, hxy⟩ := L'.exists_piece _ hR'
  have hx' := (L.isOpen_piece p hp).2 x hx
  obtain ⟨V, ψ, hV, hxV, hVd, rfl, hψm, hψs, hψc⟩ := A.exists_lift p.1 q.1 x hx'.1.1 y
    ((L'.isOpen_piece q hq).2 y hy).1.1 hxy.symm
  have hψ : A.IsLift p.1 q.1 V ψ := ⟨hV, hVd, hψm, hψs, hψc⟩
  have hW : {r ∈ V ∩ p.2 | ψ r ∈ q.2 ∧ A.chart p.1 r ∈ O} ∈ 𝓝 x := by
    filter_upwards [hV.mem_nhds hxV, (L.isOpen_piece p hp).1.mem_nhds hx,
      (hψs.continuousOn.continuousAt (hV.mem_nhds hxV)).eventually
        ((L'.isOpen_piece q hq).1.mem_nhds hy),
      ((A.continuousOn_chart p.1).continuousAt ((A.isOpen_domain p.1).mem_nhds hx'.1.1)).eventually
        (hO.mem_nhds hm)] with r h1 h2 h3 h4 using ⟨⟨h1, h2⟩, h3, h4⟩
  have h1 {r} (hr : r ∈ {r ∈ V ∩ p.2 | ψ r ∈ q.2 ∧ A.chart p.1 r ∈ O}) :=
    eq_or_neg_of_lifts
      (h.liftsRotation hp hq hr.1.2 hr.2.1 (hψc r hr.1.1).symm hr.2.2)
      (h'.liftsRotation hp hq hr.1.2 hr.2.1 (hψc r hr.1.1).symm hr.2.2)
  obtain ⟨e, he⟩ : ∃ e : ℤˣ, u p q x (ψ x) = e • u' p q x (ψ x) :=
    (h1 (mem_of_mem_nhds hW)).elim (fun h => ⟨1, by simpa using h⟩) fun h => ⟨-1, by simpa using h⟩
  have h2 : ∀ᶠ r in 𝓝 x, u p q r (ψ r) = e • u' p q r (ψ r) := by
    have h3 : ContinuousAt (fun r => u p q r (ψ r) - e • u' p q r (ψ r)) x :=
      ((h.continuousOn hp hq hψ).continuousAt hW).sub
        (((h'.continuousOn hp hq hψ).continuousAt hW).const_smul e)
    have h4 : ∀ᶠ r in 𝓝 x, ‖u p q r (ψ r) - e • u' p q r (ψ r)‖ < 2 :=
      h3.norm.eventually (gt_mem_nhds (by simp [he]))
    filter_upwards [hW, h4] with r hr h5
    have h6 := (h'.liftsRotation hp hq hr.1.2 hr.2.1 (hψc r hr.1.1).symm hr.2.2).1
    have h7 : ‖(2 : ℝ) • u' p q r (ψ r)‖ = 2 := by rw [norm_smul, h6]; norm_num
    rcases h1 hr with h8 | h8 <;> rcases Int.units_eq_one_or e with rfl | rfl
    · simpa using h8
    · rw [h8, Units.neg_smul, one_smul, sub_neg_eq_add, ← two_smul ℝ, h7] at h5
      exact (lt_irrefl _ h5).elim
    · rw [h8, one_smul, ← neg_add', norm_neg, ← two_smul ℝ, h7] at h5
      exact (lt_irrefl _ h5).elim
    · simpa using h8
  obtain ⟨G, hG, hGo, hxG⟩ := eventually_nhds_iff.1 (h2.and hW)
  refine ⟨e, eventually_of_mem ((A.isOpen_image p.1 G hGo fun r hr =>
    hVd (hG r hr).2.1.1).mem_nhds (mem_image_of_mem _ hxG)) ?_⟩
  rintro _ ⟨r, hr, rfl⟩ p' hp' q' hq' x' hx' y' hy' h3 h4
  obtain ⟨h5, h6⟩ := hG r hr
  have h7 := h.mul_eq hp hp' hq hq' h6.1.2 hx' h6.2.1 hy' h3.symm
    (hψc r h6.1.1).symm h4.symm h6.2.2
  have h8 := h'.mul_eq hp hp' hq hq' h6.1.2 hx' h6.2.1 hy' h3.symm
    (hψc r h6.1.1).symm h4.symm h6.2.2
  rw [h5, mul_smul_comm, ← h8, ← smul_mul_assoc] at h7
  exact mul_right_cancel₀ (norm_ne_zero_iff.1 (by
    rw [(L.liftsRotation p hp p' hp' r h6.1.2 x' hx' h3.symm).1]; exact one_ne_zero)) h7

/-- Extensions are local. -/
theorem isLiftedIso_of_forall (h : ∀ m ∈ T, ∃ O u' e, IsOpen O ∧ m ∈ O ∧
    IsLiftedIso L L' τ O u' ∧ ∀ᶠ z in 𝓝 m, IsSignAt L L' u u' e z) : IsLiftedIso L L' τ T u := by
  refine ⟨fun {p q x y} hp hq hx hy h1 h2 => ?_, fun {p p' q q' x x' y y'} hp hp' hq hq' hx hx' hy
    hy' h1 h2 h3 h4 => ?_, fun {p q U ψ} hp hq hψ r₀ hr₀ => ?_⟩
  · obtain ⟨O, u', e, -, hm, h3, h4⟩ := h _ h2
    rw [h4.self_of_nhds p hp q hq x hx y hy rfl h1.symm]
    have h5 := h3.liftsRotation hp hq hx hy h1 hm
    rcases Int.units_eq_one_or e with rfl | rfl
    · rwa [one_smul]
    · exact ⟨by simpa using h5.1, fun v => by simpa using h5.2 v⟩
  · obtain ⟨O, u', e, -, hm, h5, h6⟩ := h _ h4
    rw [h6.self_of_nhds p' hp' q' hq' x' hx' y' hy' h1.symm (h3.symm),
      h6.self_of_nhds p hp q hq x hx y hy rfl h2.symm, smul_mul_assoc, mul_smul_comm,
      h5.mul_eq hp hp' hq hq' hx hx' hy hy' h1 h2 h3 hm]
  · obtain ⟨O, u', e, hO, hm, h1, h2⟩ := h _ hr₀.2.2
    have h3 : ContinuousAt (A.chart p.1) r₀ := (A.continuousOn_chart p.1).continuousAt
      ((A.isOpen_domain p.1).mem_nhds (hψ.2.1 hr₀.1.1))
    refine (((h1.continuousOn hp hq hψ r₀ ⟨hr₀.1, hr₀.2.1, hm⟩).mono_of_mem_nhdsWithin
      ?_).const_smul e).congr_of_eventuallyEq_of_mem ?_ hr₀
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (h3.eventually (hO.mem_nhds hm))] with r hr hrO using ⟨hr.1, hr.2.1, hrO⟩
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (h3.eventually h2)]
        with r hr h4 using h4 p hp q hq r hr.1.2 (ψ r) hr.2.1 rfl (hψ.2.2.2.2 r hr.1.1)

/-- The signs `σ` compare extensions of the isomorphism `τ` near the points of `T`. -/
def HasSigns (L : SpinLift P R) (L' : SpinLift Q R') (τ : FrameZeroForm A) (T : Set M)
    (σ : M → M → ℤˣ) : Prop :=
  ∃ (O : M → Set M) (v : M → A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n →
    Coord n → ℍ[ℝ]), ∀ m ∈ T, IsOpen (O m) ∧ m ∈ O m ∧ O m ⊆ T ∧
      IsLiftedIso L L' τ (O m) (v m) ∧ ∀ z ∈ O m, IsSignAt L L' (v m) (v z) (σ m z) z

/-- An isomorphism has extensions near each point, which are compared by signs. -/
theorem exists_hasSigns (hτ : P.IsBundleIso Q τ) (L : SpinLift P R) (L' : SpinLift Q R')
    (hT : IsOpen T) (hTR : T ⊆ R ∩ R') : ∃ σ, HasSigns L L' τ T σ := by
  have hex (m : M) (hm : m ∈ T) : ∃ O v, IsOpen O ∧ m ∈ O ∧ O ⊆ T ∧ IsLiftedIso L L' τ O v := by
    obtain ⟨O, v, hO, hmO, hv⟩ := exists_isLiftedIso_nhds hτ L L' (hTR hm).1 (hTR hm).2
    exact ⟨O ∩ T, v, hO.inter hT, ⟨hmO, hm⟩, inter_subset_right, hv.mono inter_subset_left⟩
  choose! O v hO hmO hOT hv using hex
  have hσ : ∀ m ∈ T, ∀ z ∈ O m, ∃ e, IsSignAt L L' (v m) (v z) e z := fun m hm z hz => by
    have hz' := hOT m hm hz
    obtain ⟨e, he⟩ := exists_isSignAt ((hv m hm).mono inter_subset_left)
      ((hv z hz').mono inter_subset_right) ((hO m hm).inter (hO z hz')) ⟨hz, hmO z hz'⟩ (hTR hz').1
        (hTR hz').2
    exact ⟨e, he.self_of_nhds⟩
  choose! σ hσ using hσ
  exact ⟨σ, O, v, fun m hm => ⟨hO m hm, hmO m hm, hOT m hm, hv m hm, hσ m hm⟩⟩

/-- Near each point the signs for two points differ by a constant. -/
theorem HasSigns.eventually_eq {σ : M → M → ℤˣ} (h : HasSigns L L' τ T σ) (hTR : T ⊆ R ∩ R')
    (hm : m ∈ T) : ∀ᶠ m' in 𝓝 m, ∀ᶠ z in 𝓝 m', σ m z = σ m m' * σ m' z := by
  obtain ⟨O, v, h⟩ := h
  choose! hO hmO hOT hv hσ using h
  filter_upwards [(hO m hm).mem_nhds (hmO m hm)] with z hz
  have hz' := hOT m hm hz
  obtain ⟨e, he⟩ := exists_isSignAt ((hv m hm).mono inter_subset_left)
    ((hv z hz').mono inter_subset_right) ((hO m hm).inter (hO z hz')) ⟨hz, hmO z hz'⟩ (hTR hz').1
      (hTR hz').2
  obtain rfl := (hσ m hm z hz).eq he.self_of_nhds (hv z hz') (hmO z hz') (hTR hz').1 (hTR hz').2
  filter_upwards [he, (hO m hm).mem_nhds hz, (hO z hz').mem_nhds (hmO z hz')] with y h1 h2 h3
  have hy := hOT m hm h2
  exact (hσ m hm y h2).eq (h1.trans (hσ z hz' y h3)) (hv y hy) (hmO y hy) (hTR hy).1 (hTR hy).2

/-- The isomorphism extends over an open set when it has a function there whose changes near each
point are the signs. -/
theorem HasSigns.isCompatible_iff {σ : M → M → ℤˣ} (h : HasSigns L L' τ T σ) (hTR : T ⊆ R ∩ R')
    {N : Set M} (hN : IsOpen N) (hNT : N ⊆ T) : L.IsCompatible L' N τ ↔
      ∃ ε : M → ℤˣ, ∀ m ∈ N, ∀ᶠ z in 𝓝 m, ε z = ε m * σ m z := by
  obtain ⟨O, v, h⟩ := h
  choose! hO hmO hOT hv hσ using h
  have hR := hNT.trans hTR
  refine ⟨fun h => ?_, fun ⟨ε, hε⟩ => ?_⟩
  · obtain ⟨u, hu⟩ := FurtherProofs.Orbifold.Official.isCompatible_iff.1 h
    choose! ε hε using fun m (hm : m ∈ N) => exists_isSignAt (hu.mono inter_subset_left)
      ((hv m (hNT hm)).mono inter_subset_right) (hN.inter (hO m (hNT hm))) ⟨hm, hmO m (hNT hm)⟩
        (hR hm).1 (hR hm).2
    refine ⟨ε, fun m hm => ?_⟩
    filter_upwards [hε m hm, hN.mem_nhds hm, (hO m (hNT hm)).mem_nhds (hmO m (hNT hm))]
      with z h1 h2 h3
    exact (hε z h2).self_of_nhds.eq (h1.trans (hσ m (hNT hm) z h3)) (hv z (hNT h2))
      (hmO z (hNT h2)) (hR h2).1 (hR h2).2
  · refine FurtherProofs.Orbifold.Official.isCompatible_iff.2
      ⟨fun p q x y => ε (A.chart p.1 x) • v (A.chart p.1 x) p q x y, isLiftedIso_of_forall
        fun m hm => ⟨O m, v m, ε m, hO m (hNT hm), hmO m (hNT hm), hv m (hNT hm), ?_⟩⟩
    filter_upwards [hε m hm, (hO m (hNT hm)).mem_nhds (hmO m (hNT hm))] with z h1 h2
    have h3 : IsSignAt L L' (fun p q x y => ε (A.chart p.1 x) • v (A.chart p.1 x) p q x y) (v z)
        (ε z) z := fun p _ q _ x _ y _ h4 _ => h4 ▸ rfl
    have h4 := h3.trans (hσ m (hNT hm) z h2).symm
    rwa [h1, mul_assoc, Int.units_mul_self, mul_one] at h4

/-- **Extensions as signs.**  Extensions of an isomorphism near each point, compared with each
other, are signs `σ`, and the isomorphism extends over an open set when it has a function there
whose changes near each point are these signs. -/
theorem exists_signs (hτ : P.IsBundleIso Q τ) (L : SpinLift P R) (L' : SpinLift Q R) :
    ∃ σ : M → M → ℤˣ, (∀ m ∈ R, ∀ᶠ m' in 𝓝 m, ∀ᶠ z in 𝓝 m', σ m z = σ m m' * σ m' z) ∧
      ∀ N, IsOpen N → N ⊆ R → (L.IsCompatible L' N τ ↔
        ∃ ε : M → ℤˣ, ∀ m ∈ N, ∀ᶠ z in 𝓝 m, ε z = ε m * σ m z) := by
  have hR : R ⊆ R ∩ R := (inter_self R).ge
  obtain ⟨σ, h⟩ := exists_hasSigns hτ L L' (isOpen_of_spinLift L) hR
  exact ⟨σ, fun _ => h.eventually_eq hR, fun _ => h.isCompatible_iff hR⟩

end FarTopology.Excision
