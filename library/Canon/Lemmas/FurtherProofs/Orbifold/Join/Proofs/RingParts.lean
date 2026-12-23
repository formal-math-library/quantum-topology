/-
The join over orbifolds is cut along the ring.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Time
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Unfold
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.RingCut

/-!
# The join cut along the ring

If the two copies of `S` lie in different slices of `Y`, the join of the cylinder over `Y` is cut
along the product of `S` and the unit circle.  Its parts are the cylinders over the slices on both
sides, without round tubes.

## Main results

* `FurtherProofs.Orbifold.Join.IsJoin.exists_ringCut`: the parts of the join.
* `FurtherProofs.Orbifold.Join.IsUnfolding.isPart_left`,
  `FurtherProofs.Orbifold.Join.IsUnfolding.isPart_right`: they are cylinders without tubes.
-/

open scoped Manifold Quaternion
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

open SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {Y : Type} [TopologicalSpace Y] [OrbifoldSpace (𝓡 3) Y]
  {T : MetricFrame (𝓡 3) Y 3} {F : QuaternionBundle T}

/-- The slices are open parts. -/
theorem IsDivision.isOpen_range {ι : Type} {N : ι → 𝒮} {y : ∀ i, (datum (N i)).Slice → Y}
    {m : ∀ i, (datum (N i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : IsDivision N F y m) (i : ι) :
    IsOpen (range (y i)) := by
  refine IsOpenMap.isOpen_range (IsOpenMap.of_nhds_le fun x => ?_)
  obtain ⟨j, hx, h1, -⟩ := h.isCoveredAt i x
  rw [← map_congr h1, j.map_nhds_eq hx, h1.eq_of_nhds]

namespace Join

open InstantonKnot.Join (far fold)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S Z : Type} [TopologicalSpace S] [OrbifoldSpace J S] [TopologicalSpace Z]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) Z] {TS : MetricFrame J S 2}
  {T₀ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) Z 4} {G : QuaternionBundle TS} {F₀ : QuaternionBundle T₀}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {i : OpenPartialHomeomorph (ℝ × Y) Z}
  {r : OpenPartialHomeomorph (ℝ × ℝ × S) Z} {t : Z → ℝ} {ι₁ ι₂ η : Type} {N₁ : ι₁ → 𝒮}
  {N₂ : ι₂ → 𝒮} {K : η → 𝒮} {y : ∀ i, (datum (Sum.elim N₁ N₂ i)).Slice → Y}
  {m : ∀ i, (datum (Sum.elim N₁ N₂ i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {k : ∀ j, (datum (K j)).Slice → S × Circle} {n : ∀ j, (datum (K j)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {b : ℝ} {e : OpenPartialHomeomorph Z (ℝ × Y)}

/-- The ring does not reach far out. -/
private theorem abs_im_fold_le {w : ℂ} (h : ‖w‖ ≤ far) (h' : ‖w⁻¹‖ ≤ far) :
    |(fold w).im| ≤ far := by
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [fold, norm_div, Complex.norm_two]
  linarith [norm_sub_le w w⁻¹]

/-- The slices which are named first are the complement of the other ones. -/
private theorem IsDivision.compl_eq (hy : IsDivision (Sum.elim N₁ N₂) F y m) :
    {x | ∃ j z, y (.inr j) z = x}ᶜ = {x | ∃ j z, y (.inl j) z = x} := by
  ext x
  obtain ⟨⟨i | i, z⟩, rfl⟩ := hy.bijective.2 x
  · refine iff_of_true (fun ⟨i', z', h⟩ => ?_) ⟨i, z, rfl⟩
    exact Sum.inr_ne_inl (congrArg Sigma.fst (@hy.bijective.1 ⟨.inr i', z'⟩ ⟨.inl i, z⟩ h))
  · refine iff_of_false (fun h => h ⟨i, z, rfl⟩) fun ⟨i', z', h⟩ => ?_
    exact Sum.inl_ne_inr (congrArg Sigma.fst (@hy.bijective.1 ⟨.inl i', z'⟩ ⟨.inr i, z⟩ h))

/-- **The join is cut along the ring.** -/
theorem IsJoin.exists_ringCut [T2Space Z] [Nonempty S] [Finite ι₁] [Finite ι₂] [Finite η]
    [∀ i, Nonempty (datum (N₁ i)).Slice] [∀ i, Nonempty (datum (N₂ i)).Slice]
    [∀ j, Nonempty (datum (K j)).Slice] (h : IsJoin u i r t) (hu : IsPair u)
    (huF : ∀ b, G.cylinder.AgreesAlong F.toMetricBundle (u b))
    (hi : F.cylinder.AgreesAlong F₀.toMetricBundle i)
    (hr : G.cylinder.cylinder.AgreesAlong F₀.toMetricBundle r)
    (hY : HasIndexStep (indexStep 𝒮) (𝓡 3) Y) (hy : IsDivision (Sum.elim N₁ N₂) F y m)
    (hk : IsRing K G k n) (h₁ : ∀ p, ∃ i x, y (.inl i) x = u false p)
    (h₂ : ∀ p, ∃ i x, y (.inr i) x = u true p) (hb : far ≤ b) :
    ∃ (X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁ N₂))
      (L : Bordism (Sum.elim N₁ noSlice) (Sum.elim N₁ K))
      (R : Bordism (Sum.elim N₂ K) (Sum.elim N₂ noSlice))
      (c : _) (c' : _) (a : _) (a₁ : _) (a₂ : _) (U : Z → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      X.IsComposite L R (a₁.trans a.symm) (a₂.trans a.symm) c c' ∧
        X.IsPart F₀ univ (fun j p => i (p.1 - b, y j p.2)) (fun j p => i (p.1 + b, y j p.2))
          (fun j p => m j p.2) (fun j p => m j p.2) a (fun x => U (a x)) ∧
        L.IsPart F₀ (i '' {q ∈ i.source | ∃ j x, y (.inl j) x = q.2})
          (Sum.rec (fun j p => i (p.1 - b, y (.inl j) p.2)) fun j => j.elim)
          (Sum.rec (fun j p => i (p.1 + b, y (.inl j) p.2))
            fun j p => r (ring (k j) (-(1 + p.1)⁻¹, p.2)))
          (Sum.rec (fun j p => m (.inl j) p.2) fun j => j.elim)
          (Sum.rec (fun j p => m (.inl j) p.2) fun j p => n j p.2) a₁ (fun x => U (a₁ x)) ∧
        R.IsPart F₀ (i '' {q ∈ i.source | ∃ j x, y (.inr j) x = q.2})
          (Sum.rec (fun j p => i (p.1 - b, y (.inr j) p.2))
            fun j p => r (ring (k j) ((1 - p.1)⁻¹, p.2)))
          (Sum.rec (fun j p => i (p.1 + b, y (.inr j) p.2)) fun j => j.elim)
          (Sum.rec (fun j p => m (.inr j) p.2) fun j p => n j p.2)
          (Sum.rec (fun j p => m (.inr j) p.2) fun j => j.elim) a₂ fun x => U (a₂ x) := by
  have hfar : 1 < far := Real.one_lt_exp_iff.2 (by positivity)
  have hb0 := (zero_le_one.trans hfar.le).trans hb
  have ht := h.isTimed hu hi hr (hfar.le.trans hb)
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have : ∀ i, Nonempty (datum (Sum.elim N₁ N₂ i)).Slice :=
    Sum.rec (fun i => (inferInstance : Nonempty (datum (N₁ i)).Slice))
      fun i => (inferInstance : Nonempty (datum (N₂ i)).Slice)
  set D : Set Y := {x | ∃ i z, y (.inr i) z = x}
  have hDc : Dᶜ = {x | ∃ i z, y (.inl i) z = x} := IsDivision.compl_eq hy
  have hD : IsClopen D := by
    refine ⟨⟨hDc ▸ ?_⟩, ?_⟩
    · exact (congrArg IsOpen (Set.ext fun x => mem_iUnion)).mp
        (isOpen_iUnion fun i => hy.isOpen_range (.inl i))
    · exact (congrArg IsOpen (Set.ext fun x => mem_iUnion)).mp
        (isOpen_iUnion fun i => hy.isOpen_range (.inr i))
  have h₁ (p) : u false p ∉ D := hDc.ge (h₁ p)
  obtain ⟨d, hd, hds, hdm, hdd⟩ := hk.exists_neck (F₀ := F₀) true hr h.source_right.ge
  have hdt (j) (z) (hz : z ∈ (d j).target) : |t z| ≤ b := by
    obtain ⟨p, hp, rfl⟩ := (d j).image_source_eq_target.ge hz
    have hp := ((hds j).le hp).1
    rw [hd, polar_true, h.time_right _ toPlane_ring_ne_zero]
    refine (abs_im_fold_le ?_ ?_).trans hb
    · rw [norm_toPlane_ring, far, Real.exp_le_exp]
      nlinarith [Real.pi_pos, hp.2]
    · rw [norm_inv, norm_toPlane_ring, ← Real.exp_neg, far, Real.exp_le_exp]
      nlinarith [Real.pi_pos, hp.1]
  have hmem {s : ℝ} (x : Y) (hs' : b < |s|) :
      (x ∉ D → i (s, x) ∈ i '' {q ∈ i.source | q.2 ∉ D}) ∧
        (x ∈ D → i (s, x) ∈ i '' {q ∈ i.source | q.2 ∈ D}) :=
    ⟨fun hx => ⟨_, ⟨ht.mem_source _ hs', hx⟩, rfl⟩, fun hx => ⟨_, ⟨ht.mem_source _ hs', hx⟩, rfl⟩⟩
  have hneg {s : ℝ} (hs : s < -b) : b < |s| := lt_abs.2 (.inr (lt_neg.1 hs))
  have hpos {s : ℝ} (hs : b < s) : b < |s| := lt_abs.2 (.inl hs)
  have hl (j x) : y (.inl j) x ∉ D := hDc.ge ⟨j, x, rfl⟩
  have hr' (j x) : y (.inr j) x ∈ D := ⟨j, x, rfl⟩
  obtain ⟨e, e', he, he', h3⟩ := ht.exists_isMarkedCut hb0 (h.hasIndexStep hu huF hi hr hY) hy hy
    hdm hdd hdt (h.isCut_ring hu hk hD h₂ h₁ hd hds _)
    ⟨_, (hmem (u false (0, s₀)) (hpos (lt_add_one b))).1 (h₁ _)⟩
    ⟨_, (hmem (u true (0, s₀)) (hpos (lt_add_one b))).2 (h₂ _)⟩
    (fun j x s hs => (hmem _ (hneg hs)).1 (hl j x)) (fun j x s hs => (hmem _ (hneg hs)).2 (hr' j x))
    (fun j x s hs => (hmem _ (hpos hs)).1 (hl j x)) fun j x s hs => (hmem _ (hpos hs)).2 (hr' j x)
  obtain ⟨X, L, R, c, c', a, a₁, a₂, U, h4, h5, h6, h7⟩ := h3.exists_isComposite_trans
  refine ⟨X, L, R, c, c', a, a₁, a₂, U, h4,
    h5.congr rfl (fun j p _ => he j p) (fun j p _ => he' j p) (fun _ _ => rfl) fun _ _ => rfl,
    h6.congr ?_ (Sum.rec (fun j p _ => he (.inl j) p) fun j => j.elim)
      (Sum.rec (fun j p _ => he' (.inl j) p) fun j p _ => hd j _)
      (Sum.rec (fun _ _ => rfl) fun j => j.elim) (Sum.rec (fun _ _ => rfl) fun _ _ => rfl),
    h7.congr rfl (Sum.rec (fun j p _ => he (.inr j) p) fun j p _ => hd j _)
      (Sum.rec (fun j p _ => he' (.inr j) p) fun j => j.elim)
      (Sum.rec (fun _ _ => rfl) fun _ _ => rfl) (Sum.rec (fun _ _ => rfl) fun j => j.elim)⟩
  exact congrArg (fun D : Set Y => i '' {q ∈ i.source | q.2 ∈ D}) hDc

/-- **The first part of the join** is the cylinder without the first round tube. -/
theorem IsUnfolding.isPart_left (he : IsUnfolding u i r e)
    (heF : F₀.AgreesAlong F.cylinder.toMetricBundle e) (h : IsJoin u i r t) (hb : far ≤ b)
    (hy : IsDivision (Sum.elim N₁ N₂) F y m)
    (h₁ : ∀ p, ∃ i x, y (.inl i) x = u false p) (h₂ : ∀ p, ∃ i x, y (.inr i) x = u true p)
    {L : Bordism (Sum.elim N₁ noSlice) (Sum.elim N₁ K)} {a U}
    (hL : L.IsPart F₀ (i '' {q ∈ i.source | ∃ j x, y (.inl j) x = q.2})
      (Sum.rec (fun j p => i (p.1 - b, y (.inl j) p.2)) fun j => j.elim)
      (Sum.rec (fun j p => i (p.1 + b, y (.inl j) p.2))
        fun j p => r (ring (k j) (-(1 + p.1)⁻¹, p.2)))
      (Sum.rec (fun j p => m (.inl j) p.2) fun j => j.elim)
      (Sum.rec (fun j p => m (.inl j) p.2) fun j p => n j p.2) a U) :
    L.IsPart F.cylinder
      {q | (∃ j x, y (.inl j) x = q.2) ∧ ∀ p, tube (u false) p = q → 1 < ‖toPlane p‖}
      (Sum.rec (fun j p => (p.1 - b, y (.inl j) p.2)) fun j => j.elim)
      (Sum.rec (fun j p => (p.1 + b, y (.inl j) p.2))
        fun j p => tube (u false) (polar false (k j) (-(1 + p.1)⁻¹, p.2)))
      (Sum.rec (fun j p => m (.inl j) p.2) fun j => j.elim)
      (Sum.rec (fun j p => m (.inl j) p.2) fun j p => n j p.2) (a.trans e) U := by
  have h2 (p) : ¬∃ j x, y (.inl j) x = u true p :=
    fun h3 => (IsDivision.compl_eq hy).ge h3 (h₂ p)
  refine (hL.trans heF.isPositive (S := fun _ => .refl ℝ ℍ[ℝ]) (fun _ _ _ => rfl) heF.isCovered
    ?_).congr ?_ (Sum.rec (fun j p hp => he.apply_far h ?_ _) fun j => j.elim)
      (Sum.rec (fun j p hp => he.apply_far h ?_ _) fun j p hp => he.apply_ring false _ _ ?_)
      (Sum.rec (fun _ _ => rfl) fun j => j.elim) (Sum.rec (fun _ _ => rfl) fun _ _ => rfl)
  · rintro _ ⟨q, hq, rfl⟩
    exact he.source_eq.ge (i.map_source hq.1)
  · refine (he.image_eq (A := {q | ∃ j x, y (.inl j) x = q.2})
      (Bool.rec (.inl fun p _ => h₁ p.2) (.inr fun p _ => h2 p.2))).trans (Set.ext fun q => ?_)
    refine ⟨fun hq => ⟨hq.1, hq.2 false⟩, fun hq => ⟨hq.1, Bool.rec hq.2 ?_⟩⟩
    rintro p rfl
    exact absurd hq.1 (h2 p.2)
  · exact hb.trans (le_abs.2 (.inr (by linarith)))
  · exact hb.trans (le_abs.2 (.inl (by linarith)))
  · have h3 : 0 < (1 + p.1)⁻¹ := inv_pos.2 (by linarith)
    exact (congrArg (· ∈ Ioo 0 1) (neg_neg _)).mpr ⟨h3, inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- **The second part of the join** is the cylinder without the second round tube. -/
theorem IsUnfolding.isPart_right (he : IsUnfolding u i r e)
    (heF : F₀.AgreesAlong F.cylinder.toMetricBundle e) (h : IsJoin u i r t) (hb : far ≤ b)
    (hy : IsDivision (Sum.elim N₁ N₂) F y m)
    (h₁ : ∀ p, ∃ i x, y (.inl i) x = u false p) (h₂ : ∀ p, ∃ i x, y (.inr i) x = u true p)
    {R : Bordism (Sum.elim N₂ K) (Sum.elim N₂ noSlice)} {a U}
    (hR : R.IsPart F₀ (i '' {q ∈ i.source | ∃ j x, y (.inr j) x = q.2})
      (Sum.rec (fun j p => i (p.1 - b, y (.inr j) p.2))
        fun j p => r (ring (k j) ((1 - p.1)⁻¹, p.2)))
      (Sum.rec (fun j p => i (p.1 + b, y (.inr j) p.2)) fun j => j.elim)
      (Sum.rec (fun j p => m (.inr j) p.2) fun j p => n j p.2)
      (Sum.rec (fun j p => m (.inr j) p.2) fun j => j.elim) a U) :
    R.IsPart F.cylinder
      {q | (∃ j x, y (.inr j) x = q.2) ∧ ∀ p, tube (u true) p = q → 1 < ‖toPlane p‖}
      (Sum.rec (fun j p => (p.1 - b, y (.inr j) p.2))
        fun j p => tube (u true) (polar true (k j) ((1 - p.1)⁻¹, p.2)))
      (Sum.rec (fun j p => (p.1 + b, y (.inr j) p.2)) fun j => j.elim)
      (Sum.rec (fun j p => m (.inr j) p.2) fun j p => n j p.2)
      (Sum.rec (fun j p => m (.inr j) p.2) fun j => j.elim) (a.trans e) U := by
  have h2 (p) : ¬∃ j x, y (.inr j) x = u false p := (IsDivision.compl_eq hy).ge (h₁ p)
  refine (hR.trans heF.isPositive (S := fun _ => .refl ℝ ℍ[ℝ]) (fun _ _ _ => rfl) heF.isCovered
    ?_).congr ?_
      (Sum.rec (fun j p hp => he.apply_far h ?_ _) fun j p hp => he.apply_ring true _ _ ?_)
      (Sum.rec (fun j p hp => he.apply_far h ?_ _) fun j => j.elim)
      (Sum.rec (fun _ _ => rfl) fun _ _ => rfl) (Sum.rec (fun _ _ => rfl) fun j => j.elim)
  · rintro _ ⟨q, hq, rfl⟩
    exact he.source_eq.ge (i.map_source hq.1)
  · refine (he.image_eq (A := {q | ∃ j x, y (.inr j) x = q.2})
      (Bool.rec (.inr fun p _ => h2 p.2) (.inl fun p _ => h₂ p.2))).trans (Set.ext fun q => ?_)
    refine ⟨fun hq => ⟨hq.1, hq.2 true⟩, fun hq => ⟨hq.1, Bool.rec ?_ hq.2⟩⟩
    rintro p rfl
    exact absurd hq.1 (h2 p.2)
  · exact hb.trans (le_abs.2 (.inr (by linarith)))
  · exact ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩
  · exact hb.trans (le_abs.2 (.inl (by linarith)))

end Join

end FurtherProofs.Orbifold
