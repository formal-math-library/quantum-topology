/-
Cylinders over orbifolds cut along the boundaries of tubes.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Polar
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Timed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Crossing
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.MarkedCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Cross

/-!
# Cylinders without tubes

A collar of a closed two-orbifold in a closed three-orbifold gives a tube in the cylinder over it.
The cylinder is cut along the boundary of the tube, which is the product of the two-orbifold and the
circle.

## Main results

* `FurtherProofs.Orbifold.Join.exists_lateCut`, `FurtherProofs.Orbifold.Join.exists_earlyCut`:
  the tube as the second part or as the first one.
* `FurtherProofs.Orbifold.Join.exists_lateTube`, `FurtherProofs.Orbifold.Join.exists_earlyTube`:
  the same in the cylinder over one slice.
-/

open scoped Manifold Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold.Join

open InstantonKnot.Join (far)
open SliceType

/-- The tube has no points far out. -/
private theorem notMem_tube {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
    {w : OpenPartialHomeomorph (ℝ × S) Y} {q : ℝ × Y} (hq : far < |q.1|) :
    q ∈ (tube w '' {p | ‖toPlane p‖ ≤ 1})ᶜ := by
  rintro ⟨p, hp, rfl⟩
  have h1 : 1 < far := Real.one_lt_exp_iff.2 (by positivity)
  exact ((Complex.abs_im_le_norm (toPlane p)).trans (le_trans hp h1.le)).not_gt hq

/-- The necks about a tube have no points far out. -/
private theorem abs_polar_le {S X : Type} {k : X → S × Circle} {o : Bool} {p : ℝ × X}
    (hp : p.1 ∈ Ioo (-1 : ℝ) 1) : |(polar o k p).1| ≤ far := by
  refine (Complex.abs_im_le_norm (toPlane (polar o k p))).trans ?_
  rw [norm_toPlane_polar, far, Real.exp_le_exp]
  have h1 : (bif o then p.1 else -p.1) < 1 := by
    cases o
    · exact neg_lt.1 hp.1
    · exact hp.2
  nlinarith [Real.pi_pos]

variable {𝒮 : Type*} [SliceType 𝒮] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S Y : Type} [TopologicalSpace S] [CompactSpace S] [Nonempty S] [OrbifoldSpace J S]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [OrbifoldSpace (𝓡 3) Y] {TS : MetricFrame J S 2}
  {G : QuaternionBundle TS} {T : MetricFrame (𝓡 3) Y 3} {F : QuaternionBundle T} {η : Type}
  [Finite η] {K : η → 𝒮} [∀ j, Nonempty (datum (K j)).Slice]
  {k : ∀ j, (datum (K j)).Slice → S × Circle} {n : ∀ j, (datum (K j)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {w : OpenPartialHomeomorph (ℝ × S) Y} {ι : Type} [Finite ι] {N : ι → 𝒮}
  [∀ j, Nonempty (datum (N j)).Slice] {y : ∀ j, (datum (N j)).Slice → Y}
  {m : ∀ j, (datum (N j)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **The cylinder over `Y` is cut along a tube**, which is the second part. -/
theorem exists_lateCut (hY : HasIndexStep (indexStep 𝒮) (𝓡 3) Y) (hy : IsDivision N F y m)
    (hs : w.source = univ) (hw : G.cylinder.AgreesAlong F.toMetricBundle w) (hk : IsRing K G k n)
    {b : ℝ} (hb : far ≤ b) :
    ∃ (X : Bordism (Sum.elim N noSlice) (Sum.elim N noSlice))
      (L : Bordism (Sum.elim N noSlice) (Sum.elim N K))
      (C : Bordism (Sum.elim noSlice K) (Sum.elim noSlice noSlice))
      (left : _) (right : _) (c : _) (c' : _) (a : _) (a₁ : _) (a₂ : _) (V : _) (V₁ : _) (V₂ : _),
      X.IsComposite L C left right c c' ∧
        X.IsPart F.cylinder univ (Sum.rec (fun j p => (p.1 - b, y j p.2)) fun i => i.elim)
          (Sum.rec (fun j p => (p.1 + b, y j p.2)) fun i => i.elim)
          (Sum.rec (fun j p => m j p.2) fun i => i.elim)
          (Sum.rec (fun j p => m j p.2) fun i => i.elim) a V ∧
        L.IsPart F.cylinder {q | ∀ p, tube w p = q → 1 < ‖toPlane p‖}
          (Sum.rec (fun j p => (p.1 - b, y j p.2)) fun i => i.elim)
          (Sum.rec (fun j p => (p.1 + b, y j p.2))
            fun j p => tube w (polar false (k j) (-(1 + p.1)⁻¹, p.2)))
          (Sum.rec (fun j p => m j p.2) fun i => i.elim)
          (Sum.rec (fun j p => m j p.2) fun j p => n j p.2) a₁ V₁ ∧
        C.IsPart F.cylinder (tube w '' {p | ‖toPlane p‖ < 1})
          (Sum.rec (fun i => i.elim) fun j p => tube w (polar false (k j) ((1 - p.1)⁻¹, p.2)))
          (Sum.rec (fun i => i.elim) fun i => i.elim)
          (Sum.rec (fun i => i.elim) fun j p => n j p.2)
          (Sum.rec (fun i => i.elim) fun i => i.elim) a₂ V₂ := by
  have : ∀ i, Nonempty (datum (Sum.elim N noSlice i)).Slice :=
    Sum.rec (fun j => (inferInstance : Nonempty (datum (N j)).Slice)) fun i => i.elim
  have hts : (tube w).source = univ := eq_univ_of_forall fun p => ⟨mem_univ _, hs ▸ mem_univ p.2⟩
  obtain ⟨c, hc, hcs, hca, hcd⟩ := hk.exists_neck (F₀ := F.cylinder) false
    (agreesAlong_tube hw) (hts.ge.trans' (subset_univ _))
  have hct (j) (z) (hz : z ∈ (c j).target) : |z.1| ≤ b := by
    obtain ⟨p, hp, rfl⟩ := (c j).image_source_eq_target.ge hz
    rw [hc]
    exact (abs_polar_le ((hcs j).le hp).1).trans hb
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hout {q : ℝ × Y} (hq : b < |q.1|) := notMem_tube (w := w) (hb.trans_lt hq)
  obtain ⟨e, e', he, he', h1⟩ := (isTimed_refl F b).exists_isMarkedCut
    ((Real.exp_pos _).le.trans hb) hY.prod hy.elim_noSlice hy.elim_noSlice hca hcd hct
    (hk.isCut false hts hc hcs _)
    ⟨(b + 1, w (0, s₀)), hout ((lt_add_one _).trans_le (le_abs_self _))⟩
    ⟨_, (0, 0, s₀), (norm_zero.trans_lt one_pos : ‖(0 : ℂ)‖ < 1), rfl⟩
    (fun _ x s hs => hout (lt_abs.2 (.inr (lt_neg.1 hs)))) (fun i => i.elim)
    (fun _ x s hs => hout (lt_abs.2 (.inl hs))) fun i => i.elim
  obtain ⟨X, L, C, left, right, d, d', a, a₁, a₂, V, V₁, V₂, h4, h5, h6, h7⟩ :=
    h1.exists_isComposite
  refine ⟨X, L, C, left, right, d, d', a, a₁, a₂, V, V₁, V₂, h4,
    h5.congr rfl (Sum.rec (fun j p _ => he (.inl j) p) fun i => i.elim)
      (Sum.rec (fun j p _ => he' (.inl j) p) fun i => i.elim)
      (Sum.rec (fun _ _ => rfl) fun i => i.elim) (Sum.rec (fun _ _ => rfl) fun i => i.elim),
    h6.congr ?_ (Sum.rec (fun j p _ => he (.inl j) p) fun i => i.elim)
      (Sum.rec (fun j p _ => he' (.inl j) p) fun j p _ => hc j _)
      (Sum.rec (fun _ _ => rfl) fun i => i.elim) (Sum.rec (fun _ _ => rfl) fun _ _ => rfl),
    h7.congr rfl (Sum.rec (fun i => i.elim) fun j p _ => hc j _)
      (Sum.rec (fun i => i.elim) fun i => i.elim) (Sum.rec (fun i => i.elim) fun _ _ => rfl)
      (Sum.rec (fun i => i.elim) fun i => i.elim)⟩
  ext q
  exact ⟨fun hq p hp => not_le.1 fun h => hq ⟨p, h, hp⟩, fun hq ⟨p, hp, h⟩ => (hq p h).not_ge hp⟩

/-- **The cylinder over `Y` is cut along a tube**, which is the first part. -/
theorem exists_earlyCut (hY : HasIndexStep (indexStep 𝒮) (𝓡 3) Y) (hy : IsDivision N F y m)
    (hs : w.source = univ) (hw : G.cylinder.AgreesAlong F.toMetricBundle w) (hk : IsRing K G k n)
    {b : ℝ} (hb : far ≤ b) :
    ∃ (X : Bordism (Sum.elim noSlice N) (Sum.elim noSlice N))
      (C : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice K))
      (R : Bordism (Sum.elim N K) (Sum.elim N noSlice))
      (left : _) (right : _) (c : _) (c' : _) (a : _) (a₁ : _) (a₂ : _) (V : _) (V₁ : _) (V₂ : _),
      X.IsComposite C R left right c c' ∧
        X.IsPart F.cylinder univ (Sum.rec (fun i => i.elim) fun j p => (p.1 - b, y j p.2))
          (Sum.rec (fun i => i.elim) fun j p => (p.1 + b, y j p.2))
          (Sum.rec (fun i => i.elim) fun j p => m j p.2)
          (Sum.rec (fun i => i.elim) fun j p => m j p.2) a V ∧
        C.IsPart F.cylinder (tube w '' {p | ‖toPlane p‖ < 1})
          (Sum.rec (fun i => i.elim) fun i => i.elim)
          (Sum.rec (fun i => i.elim) fun j p => tube w (polar true (k j) (-(1 + p.1)⁻¹, p.2)))
          (Sum.rec (fun i => i.elim) fun i => i.elim)
          (Sum.rec (fun i => i.elim) fun j p => n j p.2) a₁ V₁ ∧
        R.IsPart F.cylinder {q | ∀ p, tube w p = q → 1 < ‖toPlane p‖}
          (Sum.rec (fun j p => (p.1 - b, y j p.2))
            fun j p => tube w (polar true (k j) ((1 - p.1)⁻¹, p.2)))
          (Sum.rec (fun j p => (p.1 + b, y j p.2)) fun i => i.elim)
          (Sum.rec (fun j p => m j p.2) fun j p => n j p.2)
          (Sum.rec (fun j p => m j p.2) fun i => i.elim) a₂ V₂ := by
  have : ∀ i, Nonempty (datum (Sum.elim noSlice N i)).Slice :=
    Sum.rec (fun i => i.elim) fun j => (inferInstance : Nonempty (datum (N j)).Slice)
  have hts : (tube w).source = univ := eq_univ_of_forall fun p => ⟨mem_univ _, hs ▸ mem_univ p.2⟩
  obtain ⟨c, hc, hcs, hca, hcd⟩ := hk.exists_neck (F₀ := F.cylinder) true
    (agreesAlong_tube hw) (hts.ge.trans' (subset_univ _))
  have hct (j) (z) (hz : z ∈ (c j).target) : |z.1| ≤ b := by
    obtain ⟨p, hp, rfl⟩ := (c j).image_source_eq_target.ge hz
    rw [hc]
    exact (abs_polar_le ((hcs j).le hp).1).trans hb
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hout {q : ℝ × Y} (hq : b < |q.1|) := notMem_tube (w := w) (hb.trans_lt hq)
  obtain ⟨e, e', he, he', h1⟩ := (isTimed_refl F b).exists_isMarkedCut
    ((Real.exp_pos _).le.trans hb) hY.prod hy.noSlice_elim hy.noSlice_elim hca hcd hct
    (hk.isCut true hts hc hcs _)
    ⟨_, (0, 0, s₀), (norm_zero.trans_lt one_pos : ‖(0 : ℂ)‖ < 1), rfl⟩
    ⟨(b + 1, w (0, s₀)), hout ((lt_add_one _).trans_le (le_abs_self _))⟩
    (fun i => i.elim) (fun _ x s hs => hout (lt_abs.2 (.inr (lt_neg.1 hs)))) (fun i => i.elim)
    fun _ x s hs => hout (lt_abs.2 (.inl hs))
  obtain ⟨X, C, R, left, right, d, d', a, a₁, a₂, V, V₁, V₂, h4, h5, h6, h7⟩ :=
    h1.exists_isComposite
  refine ⟨X, C, R, left, right, d, d', a, a₁, a₂, V, V₁, V₂, h4,
    h5.congr rfl (Sum.rec (fun i => i.elim) fun j p _ => he (.inr j) p)
      (Sum.rec (fun i => i.elim) fun j p _ => he' (.inr j) p)
      (Sum.rec (fun i => i.elim) fun _ _ => rfl) (Sum.rec (fun i => i.elim) fun _ _ => rfl),
    h6.congr rfl (Sum.rec (fun i => i.elim) fun i => i.elim)
      (Sum.rec (fun i => i.elim) fun j p _ => hc j _) (Sum.rec (fun i => i.elim) fun i => i.elim)
      (Sum.rec (fun i => i.elim) fun _ _ => rfl),
    h7.congr ?_ (Sum.rec (fun j p _ => he (.inr j) p) fun j p _ => hc j _)
      (Sum.rec (fun j p _ => he' (.inr j) p) fun i => i.elim)
      (Sum.rec (fun _ _ => rfl) fun _ _ => rfl) (Sum.rec (fun _ _ => rfl) fun i => i.elim)⟩
  ext q
  exact ⟨fun hq p hp => not_le.1 fun h => hq ⟨p, h, hp⟩, fun hq ⟨p, hp, h⟩ => (hq p h).not_ge hp⟩

variable {A : 𝒮} [Nonempty (datum A).Slice] {z : (datum A).Slice → Y}
  {l : (datum A).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {X : Bordism (fun _ : Unit => A) fun _ : Unit => A}

omit [T2Space Y] [CompactSpace Y] in
/-- The cylinder over a slice as a part of the cylinder over an orbifold. -/
private theorem exists_isPart (hX : X.IsCylinder)
    (hy : IsDivision (fun _ : Unit => A) F (fun _ => z) fun _ => l) :
    ∃ a S, X.IsPart F.cylinder univ (fun _ p => (p.1 - far, z p.2)) (fun _ p => (p.1 + far, z p.2))
      (fun _ p => l p.2) (fun _ p => l p.2) a S := by
  obtain ⟨e, he, hes, hem⟩ := exists_piece (.refl F.cylinder.toMetricBundle)
    (hy.isCoveredAt ()) (hy.map_mul ()) (hy.bijective.1.comp (sigma_mk_injective (i := ())))
    (s := 0) isOpen_univ fun _ _ _ => mem_univ _
  have he (p) : e p = (p.1, z p.2) := (he p).trans (Prod.ext (add_zero _) rfl)
  have hes : e.source = univ := hes.trans (eq_univ_of_forall fun p => mem_univ p.1)
  have het : e.target = univ := by
    rw [← e.image_source_eq_target, hes]
    refine eq_univ_of_forall fun q => ?_
    obtain ⟨⟨_, x⟩, hx⟩ := hy.bijective.2 q.2
    exact ⟨(q.1, x), mem_univ _, (he _).trans (Prod.ext rfl hx)⟩
  obtain ⟨a, R, h⟩ := hem.exists_isPart hes (Real.exp_pos _).le hX
  exact ⟨a, R, h.congr het (fun _ p _ => he _) (fun _ p _ => he _) (fun _ _ => rfl) fun _ _ => rfl⟩

/-- **A cylinder is cut along a tube**, which is the second part. -/
theorem exists_lateTube (hY : HasIndexStep (indexStep 𝒮) (𝓡 3) Y) (hX : X.IsCylinder)
    (hy : IsDivision (fun _ : Unit => A) F (fun _ => z) fun _ => l)
    (hs : w.source = univ) (hw : G.cylinder.AgreesAlong F.toMetricBundle w) (hk : IsRing K G k n) :
    ∃ (Z : Bordism (Sum.elim (fun _ : Unit => A) noSlice) (Sum.elim (fun _ : Unit => A) noSlice))
      (L : Bordism (Sum.elim (fun _ : Unit => A) noSlice) (Sum.elim (fun _ : Unit => A) K))
      (C : Bordism (Sum.elim noSlice K) (Sum.elim noSlice noSlice))
      (left : _) (right : _) (c : _) (c' : _) (j : _) (U : _) (a : _) (V : _),
      Z.IsComposite L C left right c c' ∧
        (Z.reindex (Equiv.sumEmpty _ _).symm (Equiv.sumEmpty _ _).symm).IsIsomorphism X j U ∧
        L.IsPart F.cylinder {q | ∀ p, tube w p = q → 1 < ‖toPlane p‖}
          (Sum.rec (fun _ p => (p.1 - far, z p.2)) fun i => i.elim)
          (Sum.rec (fun _ p => (p.1 + far, z p.2))
            fun j p => tube w (polar false (k j) (-(1 + p.1)⁻¹, p.2)))
          (Sum.rec (fun _ p => l p.2) fun i => i.elim)
          (Sum.rec (fun _ p => l p.2) fun j p => n j p.2) a V := by
  obtain ⟨Z, L, C, left, right, c, c', a, a₁, -, V, V₁, -, h1, h2, h3, -⟩ :=
    exists_lateCut hY hy hs hw hk le_rfl
  obtain ⟨a', V', h4⟩ := exists_isPart hX hy
  obtain ⟨R, h5⟩ :=
    (h2.reindex (Equiv.sumEmpty _ _).symm (Equiv.sumEmpty _ _).symm).isIsomorphism h4
  exact ⟨Z, L, C, left, right, c, c', _, R, a₁, V₁, h1, h5, h3⟩

/-- **A cylinder is cut along a tube**, which is the first part. -/
theorem exists_earlyTube (hY : HasIndexStep (indexStep 𝒮) (𝓡 3) Y) (hX : X.IsCylinder)
    (hy : IsDivision (fun _ : Unit => A) F (fun _ => z) fun _ => l)
    (hs : w.source = univ) (hw : G.cylinder.AgreesAlong F.toMetricBundle w) (hk : IsRing K G k n) :
    ∃ (Z : Bordism (Sum.elim noSlice fun _ : Unit => A) (Sum.elim noSlice fun _ : Unit => A))
      (C : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice K))
      (R : Bordism (Sum.elim (fun _ : Unit => A) K) (Sum.elim (fun _ : Unit => A) noSlice))
      (left : _) (right : _) (c : _) (c' : _) (j : _) (U : _) (a : _) (V : _),
      Z.IsComposite C R left right c c' ∧
        (Z.reindex (Equiv.emptySum _ _).symm (Equiv.emptySum _ _).symm).IsIsomorphism X j U ∧
        R.IsPart F.cylinder {q | ∀ p, tube w p = q → 1 < ‖toPlane p‖}
          (Sum.rec (fun _ p => (p.1 - far, z p.2))
            fun j p => tube w (polar true (k j) ((1 - p.1)⁻¹, p.2)))
          (Sum.rec (fun _ p => (p.1 + far, z p.2)) fun i => i.elim)
          (Sum.rec (fun _ p => l p.2) fun j p => n j p.2)
          (Sum.rec (fun _ p => l p.2) fun i => i.elim) a V := by
  obtain ⟨Z, C, R, left, right, c, c', a, -, a₂, V, -, V₂, h1, h2, -, h3⟩ :=
    exists_earlyCut hY hy hs hw hk le_rfl
  obtain ⟨a', V', h4⟩ := exists_isPart hX hy
  obtain ⟨U, h5⟩ :=
    (h2.reindex (Equiv.emptySum _ _).symm (Equiv.emptySum _ _).symm).isIsomorphism h4
  exact ⟨Z, C, R, left, right, c, c', _, U, a₂, V₂, h1, h5, h3⟩

end FurtherProofs.Orbifold.Join
