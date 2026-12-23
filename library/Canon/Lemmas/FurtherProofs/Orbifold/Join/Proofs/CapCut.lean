/-
Cylinders over orbifolds cut along the boundaries of two tubes.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.HalfNeck
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.TimedCut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Crossing
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Cross

/-!
# Cylinders without wide tubes

Two collars of a closed two-orbifold in a closed three-orbifold give tubes in the cylinder over it.
The cylinder is cut along the boundaries of these tubes.

## Main result

* `FurtherProofs.Orbifold.Join.exists_capsCut`
-/

open scoped Manifold Quaternion
open Set Function Real

noncomputable section

namespace FurtherProofs.Orbifold.Join

open InstantonKnot.Join (far)
open SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S Y : Type} [TopologicalSpace S] [CompactSpace S] [Nonempty S] [OrbifoldSpace J S]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [OrbifoldSpace (𝓡 3) Y] {TS : MetricFrame J S 2}
  {G : QuaternionBundle TS} {T : MetricFrame (𝓡 3) Y 3} {F : QuaternionBundle T}
  {ι : Type} [Finite ι] [Nonempty ι] {N : ι → 𝒮} [∀ j, Nonempty (datum (N j)).Slice]
  {y : ∀ j, (datum (N j)).Slice → Y} {m : ∀ j, (datum (N j)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

omit [OrbifoldSpace J S] in
/-- The cylinder over `Y` is cut along the boundaries of tubes.  The maps `f` are polar coordinates
of their planes. -/
private theorem exists_tubesCut (hY : HasIndexStep (indexStep 𝒮) (𝓡 3) Y) (hy : IsDivision N F y m)
    {Q : Type} [Finite Q] [Nonempty Q] [TopologicalSpace Q] [DiscreteTopology Q]
    {u : Q → OpenPartialHomeomorph (ℝ × S) Y} (hs : ∀ q, (u q).source = univ)
    (hd : Pairwise (onFun Disjoint fun q => (u q).target)) {κ : Type} [Finite κ] {K : κ → 𝒮}
    {c : ∀ j, OpenPartialHomeomorph (ℝ × (datum (K j)).Slice) (ℝ × Y)}
    {n : ∀ j, (datum (K j)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hc : ∀ j, IsMark F.cylinder (K j) (c j) fun p => n j p.2)
    (hcs : ∀ j, (c j).source = Ioo (-1) 1 ×ˢ univ)
    {f : ∀ j, ℝ × (datum (K j)).Slice → Q × ℝ × ℝ × S}
    (hf : ∀ j p, c j p = tube (u (f j p).1) (f j p).2)
    (hfn : ∀ j p, ‖toPlane (f j p).2‖ = exp (π * (1 - p.1)))
    (hfi : Injective fun p : Σ j, ℝ × (datum (K j)).Slice => f p.1 p.2)
    (hfs : ∀ x : Q × ℝ × ℝ × S, toPlane x.2 ≠ 0 → ∃ j p, f j p = x) {b : ℝ} (hb : far ≤ b) :
    ∃ (X : Bordism (Sum.elim N noSlice) (Sum.elim N noSlice))
      (L : Bordism (Sum.elim N noSlice) (Sum.elim N K))
      (C : Bordism (Sum.elim noSlice K) (Sum.elim noSlice noSlice))
      (d : _) (d' : _) (a : _) (a₁ : _) (a₂ : _) (V : _) (V₁ : _) (V₂ : _),
      X.IsComposite L C (a₁.trans a.symm) (a₂.trans a.symm) d d' ∧
        X.IsPart F.cylinder univ (Sum.rec (fun j p => (p.1 - b, y j p.2)) fun i => i.elim)
          (Sum.rec (fun j p => (p.1 + b, y j p.2)) fun i => i.elim)
          (Sum.rec (fun j p => m j p.2) fun i => i.elim)
          (Sum.rec (fun j p => m j p.2) fun i => i.elim) a V ∧
        L.IsPart F.cylinder {x | ∀ q p, tube (u q) p = x → exp π < ‖toPlane p‖}
          (Sum.rec (fun j p => (p.1 - b, y j p.2)) fun i => i.elim)
          (Sum.rec (fun j p => (p.1 + b, y j p.2)) fun j p => c j (-(1 + p.1)⁻¹, p.2))
          (Sum.rec (fun j p => m j p.2) fun i => i.elim)
          (Sum.rec (fun j p => m j p.2) fun j p => n j p.2) a₁ V₁ ∧
        C.IsPart F.cylinder (⋃ q, tube (u q) '' {p | ‖toPlane p‖ < exp π})
          (Sum.rec (fun i => i.elim) fun j p => c j ((1 - p.1)⁻¹, p.2))
          (Sum.rec (fun i => i.elim) fun i => i.elim)
          (Sum.rec (fun i => i.elim) fun j p => n j p.2)
          (Sum.rec (fun i => i.elim) fun i => i.elim) a₂ V₂ := by
  have hts (q) : (tube (u q)).source = univ :=
    eq_univ_of_forall fun p => ⟨mem_univ _, hs q ▸ mem_univ p.2⟩
  have hfar : exp (π * 2) < far := exp_lt_exp.2 (by linarith [pi_pos])
  -- all tubes together
  have hinj : Injective fun x : Q × ℝ × ℝ × S => tube (u x.1) x.2 := by
    rintro ⟨q, p⟩ ⟨q', p'⟩ h
    have h1 : u q p.2 = u q' p'.2 := congrArg Prod.snd h
    obtain rfl : q = q' := by_contra fun hq => disjoint_left.1 (hd hq)
      ((u q).map_source (hs q ▸ mem_univ p.2)) (h1 ▸ (u q').map_source (hs q' ▸ mem_univ p'.2))
    exact Prod.ext rfl ((tube (u q)).injOn ((hts q).ge (mem_univ p)) ((hts q).ge (mem_univ p')) h)
  have hopen : Topology.IsOpenEmbedding fun x : Q × ℝ × ℝ × S => tube (u x.1) x.2 := by
    refine .of_continuous_injective_isOpenMap (continuous_prod_of_discrete_left.2 fun q => ?_) hinj
      (isOpenMap_prod_of_discrete_left.2 fun q => ?_)
    · exact continuousOn_univ.1 (hts q ▸ (tube (u q)).continuousOn)
    · exact fun O hO =>
        (tube (u q)).isOpen_image_of_subset_source hO ((hts q).ge.trans' (subset_univ _))
  set Φ := hopen.toOpenPartialHomeomorph fun x : Q × ℝ × ℝ × S => tube (u x.1) x.2
  have hcut := isCut_of_level (Φ := Φ) (g := fun x => ‖toPlane x.2‖ - exp π)
    ((continuous_toPlane.comp continuous_snd).norm.sub continuous_const) ?_ (subset_univ _)
    hcs (f := f) hf (fun _ _ => mem_univ _) (fun j t x ht => ?_) (fun j t x ht _ => ?_)
    (fun x => ?_)
    (fun k => k.elim : ∀ k, OpenPartialHomeomorph (ℝ × (datum (noSlice k : 𝒮)).Slice) (ℝ × Y))
  · have hcd : Pairwise (onFun Disjoint fun j => (c j).target) := fun j j' hj =>
      disjoint_left.2 fun z hz hz' => hj <| by
        obtain ⟨p, -, rfl⟩ := (c j).image_source_eq_target.ge hz
        obtain ⟨p', -, h1⟩ := (c j').image_source_eq_target.ge hz'
        rw [hf, hf] at h1
        exact (congrArg Sigma.fst (@hfi ⟨j', p'⟩ ⟨j, p⟩ (hinj h1))).symm
    have hct (j) (z) (hz : z ∈ (c j).target) : |z.1| ≤ b := by
      obtain ⟨p, hp, rfl⟩ := (c j).image_source_eq_target.ge hz
      rw [hf]
      refine (Complex.abs_im_le_norm (toPlane (f j p).2)).trans
        ((hfn j p).le.trans ((exp_le_exp.2 ?_).trans (hfar.le.trans hb)))
      exact mul_le_mul_of_nonneg_left (by linarith [((hcs j).le hp).1.1]) pi_pos.le
    obtain ⟨q₀⟩ := ‹Nonempty Q›
    obtain ⟨s₀⟩ := ‹Nonempty S›
    have hout (z : ℝ × Y) (hz : b < |z.1|) : z ∈ (Φ '' {x | ‖toPlane x.2‖ - exp π ≤ 0})ᶜ := by
      rintro ⟨p, hp, rfl⟩
      exact ((Complex.abs_im_le_norm (toPlane p.2)).trans ((sub_nonpos.1 hp).trans
        ((exp_le_exp.2 (by linarith [pi_pos])).trans (hfar.le.trans hb)))).not_gt hz
    obtain ⟨X, L, C, d, d', a, a₁, a₂, V, V₁, V₂, h4, h5, h6, h7⟩ :=
      (isTimed_refl F b).exists_isComposite ((exp_pos _).le.trans hb) hY.prod hy hc hcd hct hcut
      hout
      ⟨_, (q₀, 0, 0, s₀), sub_neg.2 (norm_zero.trans_lt (exp_pos π) : ‖(0 : ℂ)‖ < exp π), rfl⟩
    have hU : (Φ '' {x | ‖toPlane x.2‖ - exp π ≤ 0})ᶜ =
        {x | ∀ q p, tube (u q) p = x → exp π < ‖toPlane p‖} := by
      ext x
      exact ⟨fun hx q p hp => not_le.1 fun h => hx ⟨(q, p), sub_nonpos.2 h, hp⟩,
        fun hx ⟨p, hp, h⟩ => (hx p.1 p.2 h).not_ge (sub_nonpos.1 hp)⟩
    have hV : Φ '' {x | ‖toPlane x.2‖ - exp π < 0} =
        ⋃ q, tube (u q) '' {p | ‖toPlane p‖ < exp π} := by
      ext x
      rw [mem_iUnion]
      exact ⟨fun ⟨p, hp, h⟩ => ⟨p.1, p.2, (sub_neg.1 hp : ‖toPlane p.2‖ < exp π), h⟩,
        fun ⟨q, p, hp, h⟩ => ⟨(q, p), (sub_neg.2 hp : ‖toPlane p‖ - exp π < 0), h⟩⟩
    rw [hU] at h6
    rw [hV] at h7
    exact ⟨X, L, C, d, d', a, a₁, a₂, V, V₁, V₂, h4, h5, h6, h7⟩
  · have h1 : {x : Q × ℝ × ℝ × S | ‖toPlane x.2‖ - exp π ≤ 0} =
        univ ×ˢ (toPlane ⁻¹' Metric.closedBall 0 (exp π)) := by
      ext x
      simp
    rw [h1]
    exact isCompact_univ.prod (isCompact_preimage_toPlane (isCompact_closedBall 0 _))
  · rw [hfn, sub_pos, exp_lt_exp]
    nlinarith [pi_pos]
  · rw [hfn, sub_neg, exp_lt_exp]
    nlinarith [pi_pos]
  · rw [sub_eq_zero]
    constructor
    · intro h1
      obtain ⟨j, ⟨s, z⟩, rfl⟩ := hfs x (norm_pos_iff.1 (h1 ▸ exp_pos π))
      rw [hfn, exp_eq_exp] at h1
      obtain rfl : s = 0 := by
        have h2 := mul_left_cancel₀ pi_ne_zero (h1.trans (mul_one π).symm)
        linarith
      exact ⟨j, z, rfl⟩
    · rintro ⟨j, z, rfl⟩
      rw [hfn, sub_zero, mul_one]

variable {η : Type} [Finite η] {K : η → 𝒮} [∀ j, Nonempty (datum (K j)).Slice]
  {k : ∀ j, (datum (K j)).Slice → S × Circle} {n : ∀ j, (datum (K j)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **The cylinder over `Y` is cut along the boundaries of two tubes**, which are the second
part. -/
theorem exists_capsCut (hY : HasIndexStep (indexStep 𝒮) (𝓡 3) Y) (hy : IsDivision N F y m)
    {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} (hu : IsPair u)
    (huF : ∀ q, G.cylinder.AgreesAlong F.toMetricBundle (u q)) (hk : IsRing K G k n) {b : ℝ}
    (hb : far ≤ b) :
    ∃ (X : Bordism (Sum.elim N noSlice) (Sum.elim N noSlice))
      (L : Bordism (Sum.elim N noSlice) (Sum.elim N (Sum.elim K K)))
      (C : Bordism (Sum.elim noSlice (Sum.elim K K)) (Sum.elim noSlice noSlice))
      (d : _) (d' : _) (a : _) (a₁ : _) (a₂ : _) (V : _) (V₁ : _) (V₂ : _),
      X.IsComposite L C (a₁.trans a.symm) (a₂.trans a.symm) d d' ∧
        X.IsPart F.cylinder univ (Sum.rec (fun j p => (p.1 - b, y j p.2)) fun i => i.elim)
          (Sum.rec (fun j p => (p.1 + b, y j p.2)) fun i => i.elim)
          (Sum.rec (fun j p => m j p.2) fun i => i.elim)
          (Sum.rec (fun j p => m j p.2) fun i => i.elim) a V ∧
        L.IsPart F.cylinder {x | ∀ q p, tube (u q) p = x → exp π < ‖toPlane p‖}
          (Sum.rec (fun j p => (p.1 - b, y j p.2)) fun i => i.elim)
          (Sum.rec (fun j p => (p.1 + b, y j p.2))
            (Sum.rec (fun j p => tube (u false) (halfPolar false (k j) (-(1 + p.1)⁻¹, p.2)))
              fun j p => tube (u true) (halfPolar false (k j) (-(1 + p.1)⁻¹, p.2))))
          (Sum.rec (fun j p => m j p.2) fun i => i.elim)
          (Sum.rec (fun j p => m j p.2) (Sum.rec (fun j p => n j p.2) fun j p => n j p.2)) a₁ V₁ ∧
        C.IsPart F.cylinder (⋃ q, tube (u q) '' {p | ‖toPlane p‖ < exp π})
          (Sum.rec (fun i => i.elim)
            (Sum.rec (fun j p => tube (u false) (halfPolar false (k j) ((1 - p.1)⁻¹, p.2)))
              fun j p => tube (u true) (halfPolar false (k j) ((1 - p.1)⁻¹, p.2))))
          (Sum.rec (fun i => i.elim) fun i => i.elim)
          (Sum.rec (fun i => i.elim) (Sum.rec (fun j p => n j p.2) fun j p => n j p.2))
          (Sum.rec (fun i => i.elim) fun i => i.elim) a₂ V₂ := by
  have hts (q) : (tube (u q)).source = univ := eq_univ_of_forall fun p =>
    ⟨mem_univ _, hu.source_eq q ▸ mem_univ p.2⟩
  choose c hc hcs hcm using fun q => hk.exists_halfNeck (F₀ := F.cylinder) false
    (agreesAlong_tube (huF q)) ((hts q).ge.trans' (subset_univ _))
  let f : ∀ j, ℝ × (datum (Sum.elim K K j)).Slice → Bool × ℝ × ℝ × S :=
    Sum.rec (fun j p => (false, halfPolar false (k j) p)) fun j p => (true, halfPolar false (k j) p)
  have hfi : Injective fun p : Σ j, ℝ × (datum (Sum.elim K K j)).Slice => f p.1 p.2 := by
    have key {j j'} {p : ℝ × (datum (K j)).Slice} {p' : ℝ × (datum (K j')).Slice}
        (h : halfPolar false (k j) p = halfPolar false (k j') p') :
        (⟨j, p⟩ : Σ j, ℝ × (datum (K j)).Slice) = ⟨j', p'⟩ := hk.halfPolar_injective false h
    rintro ⟨j | j, p⟩ ⟨j' | j', p'⟩ h
    · obtain ⟨⟩ := key (congrArg Prod.snd h)
      rfl
    · exact absurd (congrArg Prod.fst h) Bool.false_ne_true
    · exact absurd (congrArg Prod.fst h).symm Bool.false_ne_true
    · obtain ⟨⟩ := key (congrArg Prod.snd h)
      rfl
  have hfs (x : Bool × ℝ × ℝ × S) (hx : toPlane x.2 ≠ 0) : ∃ j p, f j p = x := by
    obtain ⟨q, x⟩ := x
    obtain ⟨j, p, rfl⟩ := hk.exists_halfPolar_eq false hx
    cases q
    · exact ⟨.inl j, p, rfl⟩
    · exact ⟨.inr j, p, rfl⟩
  have hd : Pairwise (onFun Disjoint fun q => (u q).target) := fun q q' h => by
    cases q <;> cases q'
    exacts [absurd rfl h, hu.disjoint, hu.disjoint.symm, absurd rfl h]
  obtain ⟨X, L, C, d, d', a, a₁, a₂, V, V₁, V₂, h4, h5, h6, h7⟩ :=
    exists_tubesCut (K := Sum.elim K K) (c := Sum.rec (c false) (c true)) (n := Sum.rec n n) hY hy
      hu.source_eq hd (Sum.rec (hcm false) (hcm true)) (Sum.rec (hcs false) (hcs true)) (f := f)
      (Sum.rec (hc false) (hc true)) (Sum.rec (fun _ _ => norm_toPlane_halfPolar)
        fun _ _ => norm_toPlane_halfPolar) hfi hfs hb
  exact ⟨X, L, C, d, d', a, a₁, a₂, V, V₁, V₂, h4, h5,
    h6.congr rfl (Sum.rec (fun _ _ _ => rfl) fun i => i.elim)
      (Sum.rec (fun _ _ _ => rfl) (Sum.rec (fun j p _ => hc false j _) fun j p _ => hc true j _))
      (fun _ _ => rfl) (Sum.rec (fun _ _ => rfl) (Sum.rec (fun _ _ => rfl) fun _ _ => rfl)),
    h7.congr rfl
      (Sum.rec (fun i => i.elim) (Sum.rec (fun j p _ => hc false j _) fun j p _ => hc true j _))
      (Sum.rec (fun i => i.elim) fun i => i.elim)
      (Sum.rec (fun i => i.elim) (Sum.rec (fun _ _ => rfl) fun _ _ => rfl)) fun _ _ => rfl⟩

end FurtherProofs.Orbifold.Join
