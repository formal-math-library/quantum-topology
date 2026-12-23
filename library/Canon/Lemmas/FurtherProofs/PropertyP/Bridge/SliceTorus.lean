/-
Insertions at odd tori in the slices of a cylinder.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckMap
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusTube
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TubeTime

/-!
# Odd tori in the slices of a cylinder

The fibre of a map of a three-manifold to the circle may be a torus.  If the covering of a cylinder
with holes is connected over it, then insertions at this torus give zero.

## Main definitions

* `FurtherProofs.PropertyP.IsSliceTorus a b u c`: the fibre of `u` over `-1` is such a torus.

## Main results

* `FurtherProofs.PropertyP.VanishesOnTori.places_cons_eq_zero`: insertions between holes.
* `FurtherProofs.PropertyP.VanishesOnTori.number_cons_eq_zero`: insertions before the holes.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module
open InstantonFloer (isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {a a' b u : N → ℂ} {c : (Fin 2 → ℝ) × ℝ → N}

/-- The fibre of `u` over `-1` is a torus with the coordinates `c`, two of them along the torus and
of period one, and the covering given by the roots of `a` and `b` is connected over the torus. -/
structure IsSliceTorus (a b u : N → ℂ) (c : (Fin 2 → ℝ) × ℝ → N) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, (Fin 2 → ℝ) × ℝ) (𝓡 3) ∞ c
  eq_iff (p p' : (Fin 2 → ℝ) × ℝ) :
    c p = c p' ↔ p.2 = p'.2 ∧ ∀ i, ∃ m : ℤ, p.1 i = p'.1 i + m
  exists_eq (x : N) : u x = -1 → ∃ s, c (s, 0) = x
  exists_root : ∃ ρ : Fin 2 → (Fin 2 → ℝ) × ℝ → ℂ, (∀ i, Continuous (ρ i)) ∧
    (∀ i p, ρ i p ^ 2 = ![a, b] i (c p)) ∧
    ∀ i (s s' : Fin 2 → ℝ) h (m : Fin 2 → ℤ), (∀ i, s' i = s i + m i) →
      ρ i (s', h) = (-1) ^ m i * ρ i (s, h)

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {n : Counting}
  {L : List (ℝ × (N → ℂ))} {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {v : N → ℍ[ℝ]}
  {X : TwistedSpace} {l : List (Place X.toPiece)}

/-- A neighbourhood of an odd torus in a slice between holes. -/
theorem IsSliceTorus.exists_isPart (hc : IsSliceTorus a' b u c) (H : IsStack a b L)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) {α β : ℝ} (hαβ : α < β)
    (h₁ : ∀ t ∈ Ioo α β, ∀ y, (t, y) ∈ (H.cylinder hf).part)
    (ha : IsSquareTimes {p : ℝ × N | p.1 ∈ Ioo α β} (fun p => a' p.2)
      fun p => a p.2 * stackHole L p) :
    ∃ k : torusPiece 0 isLocalFrameOn_planeFrame → (H.cylinder hf).piece, Piece.IsPart k ∧
      (∀ y, ((H.cylinder hf).base (k y)).1 ∈ Ioo α β) ∧
      ∀ x, ((H.cylinder hf).base x).1 = (α + β) / 2 → u ((H.cylinder hf).base x).2 = -1 →
        x ∈ range k := by
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ := hc.exists_root
  -- the times of the tube
  let δ : ℝ := (β - α) / 8
  let τ : ℝ → ℝ := fun x => (α + β) / 2 + δ * tubeTime x
  have hδ : 0 < δ := div_pos (sub_pos.2 hαβ) (by norm_num)
  have hτ1 (x : ℝ) : τ x ∈ Ioo α β := by
    obtain ⟨h1, h2⟩ := abs_lt.1 (abs_tubeTime_lt x)
    have h3 : δ * 4 = (β - α) / 2 := by ring
    constructor <;> simp only [τ] <;> nlinarith
  have hτs : ContDiff ℝ ∞ τ := contDiff_const.add (contDiff_const.mul contDiff_tubeTime)
  have hτd (x : ℝ) : HasDerivAt τ (δ * deriv tubeTime x) x :=
    ((contDiff_tubeTime.differentiable (by simp) x).hasDerivAt.const_mul δ).const_add _
  have hτi : Function.Injective τ := fun x x' hx =>
    strictMono_tubeTime.injective (mul_left_cancel₀ hδ.ne' (add_left_cancel hx))
  have hτl : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ τ := fun x =>
    isLocalDiffeomorphAt_of_hasFDerivAt_bijective (.of_forall fun _ => hτs.contDiffAt)
      (hτd x).hasFDerivAt (by
        have h1 : δ * deriv tubeTime x ≠ 0 := (mul_pos hδ (deriv_tubeTime_pos x)).ne'
        refine ⟨fun y y' hy => ?_, fun y => ⟨y / (δ * deriv tubeTime x), ?_⟩⟩
        · simpa [h1] using hy
        · simp [h1])
  -- the coordinates of the tube
  let A : (ℂ × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ((Fin 2 → ℝ) × ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p => (p.1.im, p.2.ofLp, p.1.re)
        map_add' := fun _ _ => rfl
        map_smul' := fun r p => by ext <;> simp
        invFun := fun q => (⟨q.2.2, q.1⟩, WithLp.toLp 2 q.2.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let g : ℂ × EuclideanSpace ℝ (Fin 2) → ℝ × N := fun p => (τ p.1.im, c (p.2.ofLp, p.1.re))
  have hg : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 3)) ∞ g := fun p => by
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, ℝ × ((Fin 2 → ℝ) × ℝ)) ∞ A p := A.toDiffeomorph.isLocalDiffeomorph p
    have h2 := (hτl p.1.im).prodMap (hc.isLocalDiffeomorph (p.2.ofLp, p.1.re))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
    have h3 := h1.comp _ _ h2
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h3
    exact h3
  have hgi (p p') (hp : g p = g p') : p.1 = p'.1 ∧ ∀ i, ∃ m : ℤ, p.2 i = p'.2 i + m := by
    obtain ⟨h1, h2⟩ := (hc.eq_iff _ _).1 (congrArg Prod.snd hp)
    exact ⟨Complex.ext h1 (hτi (congrArg Prod.fst hp)), h2⟩
  obtain ⟨r, hr, hr1⟩ := ha
  let C := H.cylinder hf
  have hgC (p) : g p ∈ C.part := h₁ _ (hτ1 _) _
  obtain ⟨q₀, hq₀⟩ : g 0 ∈ range C.base := by
    rw [HoledCylinder.range_base]
    exact hgC 0
  have : Nonempty (C.isLabelling.piece HoledCylinder.finrank_cylinder
    (isLocalFrameOn_cylinderFrame C.isLocalFrameOn)) := ⟨q₀⟩
  have hq : Continuous fun p : ℂ × EuclideanSpace ℝ (Fin 2) => (p.2.ofLp, p.1.re) := by fun_prop
  have hgp (z : ℂ) {s s' : EuclideanSpace ℝ (Fin 2)} {m : Fin 2 → ℤ}
      (hm : ∀ i, (s' i : ℝ) = s i + m i) : g (z, s') = g (z, s) :=
    congrArg (Prod.mk (τ z.im)) ((hc.eq_iff _ _).2 ⟨rfl, fun i => ⟨m i, hm i⟩⟩)
  have hsq (p) : (ρ 0 (p.2.ofLp, p.1.re) * r (g p)) ^ 2 = C.label 0 (g p) := by
    rw [mul_pow, hρ1, mul_comm]
    exact (hr1 (g p) (hτ1 _)).2.symm
  obtain ⟨k, hk, hk1⟩ := exists_isPart_tube (hA := C.isLabelling)
    (hE := HoledCylinder.finrank_cylinder) (he := isLocalFrameOn_cylinderFrame C.isLocalFrameOn)
    hg hgC (ρ := ![fun p => ρ 0 (p.2.ofLp, p.1.re) * r (g p), fun p => ρ 1 (p.2.ofLp, p.1.re)])
    (Fin.forall_fin_two.2 ⟨((hρ 0).comp hq).mul (hr.comp_continuous hg.contMDiff.continuous
      fun p => hτ1 _), (hρ 1).comp hq⟩)
    (Fin.forall_fin_two.2 ⟨hsq, fun p => hρ1 1 _⟩)
    (fun p s s' m hm => ⟨hgp p hm, Fin.forall_fin_two.2 ⟨by
      show ρ 0 (s'.ofLp, p.re) * r (g (p, s')) = _ * (ρ 0 (s.ofLp, p.re) * r (g (p, s)))
      rw [hgp p hm, hρ2 0 _ _ _ _ hm, mul_assoc], hρ2 1 _ _ _ _ hm⟩⟩) hgi
  refine ⟨k, hk, fun y => ?_, fun x hx hxu => ?_⟩
  · obtain ⟨q, hq⟩ := (hk1 _).2 ⟨y, rfl⟩
    have h1 : τ q.1.im = (C.base (k y)).1 := congrArg Prod.fst hq
    exact h1 ▸ hτ1 _
  · obtain ⟨s, hs⟩ := hc.exists_eq _ hxu
    refine (hk1 x).1 ⟨(0, WithLp.toLp 2 s), Prod.ext ?_ hs⟩
    refine Eq.trans ?_ hx.symm
    simp [g, τ, tubeTime_eq_self (t := 0) (by simp)]

/-- **Insertions at odd tori** between holes give zero. -/
theorem VanishesOnTori.places_cons_eq_zero (h : VanishesOnTori n) (hn : IsInvariant n)
    (hc : IsSliceTorus a' b u c) (hu : IsCircleMap u) (H : IsStack a b L)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) {α β : ℝ} (hαβ : α < β)
    (h₁ : ∀ t ∈ Ioo α β, ∀ y, (t, y) ∈ (H.cylinder hf).part)
    (ha : IsSquareTimes {p : ℝ × N | p.1 ∈ Ioo α β} (fun p => a' p.2)
      fun p => a p.2 * stackHole L p)
    {j : (H.cylinder hf).piece → X.toPiece} (hj : (H.cylinder hf).IsIn v X j) (hX : X.IsConnected)
    (hl : IsSeparated l) (hlj : ∀ p ∈ l, Disjoint p.zeros (range j))
    (w : List (((H.cylinder hf).slab hαβ h₁).map hj.isPart).angles) :
    n X ((((H.cylinder hf).slab hαβ h₁).map hj.isPart).places 0
      (⟨_, ((H.cylinder hf).isAngle_slab hαβ h₁ hu).map hj.isPart⟩ :: w) ++ l) = 0 := by
  have h01 := slot_mem (Nat.lt_succ_self (4 * 0))
  have hβα : 0 < β - α := sub_pos.2 hαβ
  set a₀ : ℝ := α + slotTime (4 * 0) * (β - α) with ha₀
  set b₀ : ℝ := α + slotTime (4 * 0 + 1) * (β - α) with hb₀
  have h2 : α < a₀ := lt_add_of_pos_right _ (mul_pos h01.1 hβα)
  have h3 : a₀ < b₀ := by nlinarith [h01.2.1]
  have h4 : b₀ < β := by nlinarith [h01.2.2]
  have h5 : Ioo a₀ b₀ ⊆ Ioo α β := Ioo_subset_Ioo h2.le h4.le
  obtain ⟨r, hr, hr1⟩ := ha
  obtain ⟨k, hk, hk1, hk2⟩ := hc.exists_isPart H hf h3 (fun t ht => h₁ t (h5 ht))
    ⟨r, hr.mono fun p hp => h5 hp, fun p hp => hr1 p (h5 hp)⟩
  let S := ((H.cylinder hf).slab hαβ h₁).map hj.isPart
  have hS (x : (H.cylinder hf).piece) : S.time (j x) = (((H.cylinder hf).base x).1 - α) / (β - α) :=
    hj.isPart.injective.extend_apply _ _ x
  have hfree : S.IsFree l (slotTime (4 * 0)) 1 := fun p hp x hx hxS =>
    (disjoint_left.1 (hlj p hp) hx (image_subset_range _ _ hxS)).elim
  have hfree' : S.IsFree (S.places (0 + 1) w ++ l) (slotTime (4 * 0)) (slotTime (4 * 0 + 1)) :=
    (hfree.mono le_rfl h01.2.2.le).places_append (slotTime_lt (by norm_num))
  refine h.eq_zero hn hX (hj.isPart.comp hk) (Slab.isSeparated_places (k := 0)
    (w := ⟨_, ((H.cylinder hf).isAngle_slab hαβ h₁ hu).map hj.isPart⟩ :: w) hl hfree) ?_
      fun p hp => disjoint_left.2 ?_
  · rintro _ ⟨⟨x, -, rfl⟩, hx0⟩
    have h6 := hj.isPart.injective.extend_apply (fun x => u ((H.cylinder hf).base x).2) 0 x
    have h7 : (stepBetween (slotTime (4 * 0)) (slotTime (4 * 0 + 1)) (S.time (j x)) : ℂ) +
        (1 - stepBetween (slotTime (4 * 0)) (slotTime (4 * 0 + 1)) (S.time (j x))) *
          Function.extend j (fun x => u ((H.cylinder hf).base x).2) 0 (j x) = 0 := hx0
    rw [h6] at h7
    have h8 := eq_half_of_add_eq_zero (hu.norm_eq_one _) h7
    rw [h8] at h7
    rw [hS, stepBetween_eq_half_iff h01.2.1, div_eq_iff hβα.ne'] at h8
    obtain ⟨y, rfl⟩ := hk2 x (by linarith) (by
      push_cast at h7
      linear_combination 2 * h7)
    exact ⟨y, rfl⟩
  · rintro _ hx ⟨y, rfl⟩
    obtain ⟨h6, h7⟩ := hk1 y
    refine hfree' p hp _ hx ⟨k y, h5 ⟨h6, h7⟩, rfl⟩ ?_
    rw [Function.comp_apply, hS, mem_Icc, le_div_iff₀ hβα, div_le_iff₀ hβα]
    constructor <;> linarith

/-- **Insertions at odd tori** before the holes give zero. -/
theorem VanishesOnTori.number_cons_eq_zero (h : VanishesOnTori n) (hn : IsInvariant n)
    (hc : IsSliceTorus a b u c) (hu : IsCircleMap u) (H : IsStack a b L)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    {j : (H.cylinder hf).piece → X.toPiece} (hj : (H.cylinder hf).IsIn v X j) (hX : X.IsConnected)
    (hl : IsSeparated l) (hlj : ∀ p ∈ l, Disjoint p.zeros (range j))
    (w : List {E : N → ℂ // IsCircleMap E}) : H.number hf n hj l (⟨u, hu⟩ :: w) = 0 := by
  have h1 : IsSquareTimes {p : ℝ × N | p.1 ∈ Ioo (-1) 0} (fun _ => (1 : ℂ))
      fun p => stackHole L (p.1, p.2) :=
    isSquareTimes_stackHole continuousOn_fst continuousOn_snd
      fun k hk => ⟨(H.hole k hk).2, fun p hp => lt_of_lt_of_le hp.2 (H.hole k hk).1.1⟩
  obtain ⟨r, hr, hr1⟩ := h1
  exact h.places_cons_eq_zero hn hc hu H hf (neg_one_lt_zero (R := ℝ))
    (fun _ ht y => H.mem_part hf ht y) ⟨r, hr, fun p hp => ⟨(hr1 p hp).1, by
      have h2 : stackHole L p = r p ^ 2 * 1 := (hr1 p hp).2
      linear_combination a p.2 * h2⟩⟩ hj hX hl hlj _

end FurtherProofs.PropertyP
