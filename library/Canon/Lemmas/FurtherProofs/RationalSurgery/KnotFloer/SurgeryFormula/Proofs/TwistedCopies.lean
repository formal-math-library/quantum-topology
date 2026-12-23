/-
The two copies that the second map of the twisted surgery triangle reaches.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalIdentity
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedBound
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedTieDomains
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedTieTriangles
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.TwistedEntries

/-!
# The two copies of the second map

The copy of the residue `k` and the label `l` is `q l + k` modulo `q m`.  A triangle of the second
map from `x` through the corner of the residue `k` to `v` with the difference `d` of its
multiplicities has the number `E = q (d + a + A v) + k`, where `A v` is the level of `v`; it is
minus `q` times the label of `x` modulo `N₂ = n + q m` and is the copy of its entry modulo `q m`.
Below a level `E` is bounded, so with labels in a window of `N₂` an entry lies in the copy of the
label or in that of the label moved by `n`, in the first only from a bound on and in the second
only below one, once `a` and `m - a` are large.  Whatever `a` is, such a copy is reached with one
value of `E` alone when `m` is large, so the entry counts one class of triangles.

## Main definitions

* `KnotFloer.SurgeryFormula.residueCopy`: the copy of a residue and a label.
* `KnotFloer.SurgeryFormula.HasRadiusBound`: triangles below a level are bounded on either side
  of the band.

## Main results

* `KnotFloer.SurgeryFormula.IsFarPicture.exists_hasRadiusBound`: the bound of a far picture.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_difference`: the bounds and the label.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.copy_of_triangle`, `copy_of_secondMap`: the two copies
  and their bounds.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.coefficientsInto_secondMap_copy`: one value of `E`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Degeneration (Gen Disc)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- *The copy* of the residue `k` and the label `l`: `q l + k` modulo `q m`. -/
def residueCopy {q m : ℕ} (k : Fin q) (l : ZMod m) : ZMod (q * m) :=
  ((q * l.val + (k : ℕ) : ℕ) : ZMod (q * m))

/-- The copy of an integer label. -/
theorem residueCopy_intCast {q m : ℕ} [NeZero m] (k : Fin q) (E : ℤ) :
    residueCopy k (E : ZMod m) = ((q * E + (k : ℕ) : ℤ) : ZMod (q * m)) := by
  rw [residueCopy, ← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine ⟨E / m, ?_⟩
  push_cast [ZMod.val_intCast]
  linear_combination -(q : ℤ) * Int.mul_ediv_add_emod E m

/-- Different labels have different copies of one residue. -/
theorem residueCopy_injective {q m : ℕ} [NeZero m] (k : Fin q) :
    Injective (residueCopy k : ZMod m → ZMod (q * m)) := by
  have hlt : ∀ l : ZMod m, q * l.val + (k : ℕ) < q * m := fun l =>
    (Nat.add_lt_add_left k.2 _).trans_le
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left q (ZMod.val_lt l))
  intro l l' h
  refine ZMod.val_injective m ?_
  have h' := congrArg ZMod.val h
  simp only [residueCopy, ZMod.val_natCast_of_lt (hlt _), add_left_inj] at h'
  exact Nat.eq_of_mul_eq_mul_left (Fin.pos k) h'

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {F : WindingFrame S (t + 1)}
  {δ : Circle → S} {p : S} {N : ℕ} {B : ℤ}

/-- *A bound outside the band*: the domains of triangles of the second map that are non-negative
and below `N` at `p` lie in `[0, B]` on the radius of the longitude on both sides of the band. -/
def HasRadiusBound (F : WindingFrame S (t + 1)) (δ : Circle → S) (p : S) (N : ℕ) (B : ℤ) : Prop :=
  ∀ {x y v : SymmetricProductSpace S (t + 1)} {f : S → ℤ},
    HS.IsTriangleDomain F.lower (fractionalFamily F δ) F.core x y v f →
    (∀ u ∈ (univ \ (circleSet F.lower ∪ circleSet (fractionalFamily F δ))) \ circleSet F.core,
      0 ≤ f u) → f p ≤ N →
    f (F.band F.μ (F.s₀, -(1 / 2))) ∈ Icc 0 B ∧ f (F.band F.μ (F.s₀, 3 / 4)) ∈ Icc 0 B

variable [RiemannSurface S]

/-- **The bound of a far picture**, one for all twisted systems at it. -/
theorem IsFarPicture.exists_hasRadiusBound {e : ℕ} {cs : Fin e → Circle → S} {Q K C : Set S}
    {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
    {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S} {z : Finset S}
    {R : Set ℝ} (P : IsFarPicture F cs Q K C circ lo hi ch qf z p R) (N : ℕ) :
    ∃ B : ℤ, ∀ {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {L : Knot.Link (𝓡 3) Y 1}
      {T : Knot.Tube L} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ}
      {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S},
      IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ →
      IsFarGap T φT ι F σ (K ∪ C) R η → HasRadiusBound F δ p N B := by
  obtain ⟨B, hB⟩ := P.exists_radius_bound (N : ℤ)
  refine ⟨B, ?_⟩
  intro Y _ _ L T φT ι a₀ δ₀ σ q n m a ε b c η φ γ δ D G x y v f h hnn hN
  refine hB D G h (fun u hu => hnn u ⟨⟨trivial, ?_⟩, D.far_notMem P G (P.subset hu) 3⟩) hN
  exact fun h => h.elim (D.far_notMem P G (P.subset hu) 0) (D.far_notMem P G (P.subset hu) 2)

variable [Nonempty S] {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
  {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {ι : S → Y}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ : Circle → S}
  {Hb : Fin (t + 1) → ℝ → ℝ} {M : Fin (t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ} {Hδ : ℝ → ℝ}

namespace IsTwistedSystem

open FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsTwistedSystem (families)

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
  (hM : F.IsBandLifts Hb M)
  (hδ : IsFractionalLift F a₀ δ₀ q (n + q * m) ε (b + c) (twistLevel q n m a ε (b + c)) δ
    (M F.μ) R Hδ)
  (hp : ∀ i, p ∉ circleSet (families F φ γ δ i)) (Δ : MultiAnalyticData (D.quadruple p hp))
  {L : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x} {τ : ℝ}
  (hL : IsTriangleFamily (range ∘ (D.quadruple p hp).curve 0)
    (range ∘ (D.quadruple p hp).curve 2) (range ∘ (D.quadruple p hp).curve 3) Δ.marked
    Δ.nearDiagonal Δ.metric Jab Jbc Jac τ L)
  {θ' : Fin q → Gen (fractionalFamily F δ) F.core}
  (hθ' : ∀ k, (θ' k).1 = SymmetricProductSpace.mk fun i =>
    fractionalFamily F δ i (spiralCorner F.μ a₀ δ₀ q (n + q * m) k i))
  (hB : HasRadiusBound F δ p N B) (hright : B + 2 * |n| < m - a - 1)

include D hM hδ Δ hL hθ' hB hright

/-- **The bounds and the label of a triangle of the second map below a level**: its difference of
multiplicities at the two points beside the meridian is bounded, and `q` times it moved by `a` and
the level of its end, plus its residue, is the label of its source. -/
theorem exists_difference {x : Gen F.lower (fractionalFamily F δ)} {k : Fin q}
    {v : Gen F.lower F.core}
    (u : Weighted.Triangle F.lower (fractionalFamily F δ) F.core L x (θ' k) v) {j : ℤ}
    (hj : j ≤ N) (h0 : IsTriangleMultiplicity (twistedPoints F p 0) u.1.1 j) {lab : ℤ}
    (hlab : (lab : ZMod (n + q * m).natAbs) = -(q * surgeryLabel (n + q * m).natAbs
      (fractionalFamily F δ) (familyLifts F M Hδ) x.1)) :
    ∃ d : ℤ, (∀ i i', IsTriangleMultiplicity (twistedPoints F p 1) u.1.1 i →
        IsTriangleMultiplicity (twistedPoints F p 2) u.1.1 i' → i' - i = d) ∧
      (∃ i i', IsTriangleMultiplicity (twistedPoints F p 1) u.1.1 i ∧
        IsTriangleMultiplicity (twistedPoints F p 2) u.1.1 i') ∧
      d ∈ Icc (-(a + 1) - B) (B + |n| * (B + 2) + (m - a - 1) * (B + 1)) ∧
      (B < a + 1 → d ≤ m - a - 1 + B + 2 * |n|) ∧
      n + q * m ∣ lab - (q * (d + F.coreGrading Hb v.1 + a) + (k : ℕ)) := by
  obtain ⟨f, hf, hnn, hmult⟩ : ∃ f : S → ℤ,
      HS.IsTriangleDomain F.lower (fractionalFamily F δ) F.core x.1 (θ' k).1 v.1 f ∧
      (∀ w ∈ (univ \ (circleSet F.lower ∪ circleSet (fractionalFamily F δ))) \ circleSet F.core,
        0 ≤ f w) ∧
      ∀ w, w ∉ circleSet F.lower → w ∉ circleSet (fractionalFamily F δ) → w ∉ circleSet F.core →
        ∀ i, IsTriangleMultiplicity w u.1.1 i ↔ i = f w :=
    HS.exists_nonneg_domain_of_mem_triangleModuli Δ hL u.2.2
  have hoff : ∀ r i, twistedPoints F p r ∉ circleSet (families F φ γ δ i) :=
    D.twistedPoints_notMem hp
  have hiff : ∀ r i, IsTriangleMultiplicity (twistedPoints F p r) u.1.1 i ↔
      i = f (twistedPoints F p r) :=
    fun r => hmult _ (hoff r 0) (hoff r 2) (hoff r 3)
  have hpos : ∀ r, 0 ≤ f (twistedPoints F p r) := fun r =>
    hnn _ ⟨⟨trivial, fun h => h.elim (hoff r 0) (hoff r 2)⟩, hoff r 3⟩
  obtain ⟨hlo, hhi⟩ := hB hf hnn (((hiff 0 j).1 h0) ▸ hj)
  obtain ⟨s, s', hs, -, hjump⟩ := hf.upper
  have hk : torusParam (fractionalFamily F δ) (θ' k).1 F.μ =
      strandParam a₀ δ₀ q (n + q * m) (k : ℕ) 0 := by
    rw [(D.torusParam_spiralCorner k (hθ' k)).1, spiralCorner, update_self]
  -- the middle of a window
  obtain ⟨W, hW⟩ : ∃ W : ℤ, (q : ℝ) * s F.μ = a₀ + W * (2 * π) := by
    have he := (exp_eq_torusParam (D.isCurveFamily 2) hs F.μ).trans hk
    obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 he
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast D.first.strands.pos.ne'
    refine ⟨strandWindow q (n + q * m) (k : ℕ) + i * q, ?_⟩
    rw [hi]
    field_simp
    push_cast
    ring
  have hjump' : ∀ r, δ (Circle.exp r) ∉ circleSet F.lower ∪ circleSet F.core →
      HasJump f δ r (crossCount r (s F.μ) (s' F.μ)) := fun r hr => by
    simpa only [fractionalFamily_self] using
      hjump F.μ r (by rwa [fractionalFamily_self])
  have hwz : 0 ≤ f F.wPoint ∧ 0 ≤ f F.zPoint := ⟨hpos 1, hpos 2⟩
  obtain ⟨-, hd⟩ := D.window_mem hf.const hjump' hW hlo hhi hwz.1 hwz.2 hright
  refine ⟨f F.zPoint - f F.wPoint, fun i i' hi hi' => ?_,
    ⟨_, _, (hiff 1 _).2 rfl, (hiff 2 _).2 rfl⟩, hd,
    fun hleft => (D.jump_cases hf.const hjump' hW hlo hhi hwz.1 hwz.2 hleft hright).2.2, ?_⟩
  · rw [(hiff 1 i).1 hi, (hiff 2 i').1 hi']
    rfl
  -- the label
  obtain ⟨x₀, hx₀, hcut⟩ := D.second.exists_cutBase
  have hx₀' : x₀ ∈ Ioo (a₀ + δ₀ * (3 / 4)) (a₀ + 2 * π - δ₀ * (3 / 4)) :=
    ⟨by linarith [hx₀.1, D.second.frame.pos], by linarith [hx₀.2, D.second.frame.pos]⟩
  have hr : (0 : ℤ) ≤ (k : ℕ) ∧ ((k : ℕ) : ℤ) < q :=
    ⟨Int.natCast_nonneg _, by exact_mod_cast k.2⟩
  have h := D.second.triangle_label D.isMiddleCluster hx₀' hM hδ x.2 (θ' k).2 hr
    (hk.trans (by rw [show (q : ℤ) * a + (k : ℕ) = (k : ℕ) + (a : ℤ) * q by ring,
      D.second.strandParam_add_mul])) v.2 (ψ := u.1.1)
    (fun w h₁ h₂ h₃ => (hmult w (fun h => (mem_iUnion.1 h).elim h₁)
      (fun h => (mem_iUnion.1 h).elim h₂) (fun h => (mem_iUnion.1 h).elim h₃) _).2 rfl)
    (hcut 0) (N' := (n + q * m).natAbs)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.natAbs_dvd.2 dvd_rfl))
  rw [← Int.natAbs_dvd, ← ZMod.intCast_eq_intCast_iff_dvd_sub, hlab]
  exact eq_neg_of_add_eq_zero_left h

variable [NeZero m]

/-- **The two copies of a triangle.**  A triangle of the second map of multiplicity below `N`
lies in the copy of the label, from `M₀` on, or in that of the label moved by `n`, below `N₀`,
once `a + 1` exceeds the bound outside the band and the window of labels reaches left of all
`E`; the bound may be that of a lower level than the one of the counts. -/
theorem copy_of_triangle
    {wt : Gen F.lower F.core × Fin q → ZMod m}
    (hwt : ∀ v k, wt (v, k) = ((a + F.coreGrading Hb v.1 : ℤ) : ZMod m))
    {x : Gen F.lower (fractionalFamily F δ)} {lab A : ℤ}
    (hrange : lab ∈ Ico A (A + (n + q * m)))
    (hlab : (lab : ZMod (n + q * m).natAbs) = -(q * surgeryLabel (n + q * m).natAbs
      (fractionalFamily F δ) (familyLifts F M Hδ) x.1))
    {C : ℤ} {v : Gen F.lower F.core} (hC : |F.coreGrading Hb v.1| ≤ C) {k : Fin q} {l : ZMod m}
    (u : Weighted.Triangle F.lower (fractionalFamily F δ) F.core L x (θ' k) v) {j i i' : ℤ}
    (hj : j ≤ N) (h0 : IsTriangleMultiplicity (twistedPoints F p 0) u.1.1 j)
    (hi : IsTriangleMultiplicity (twistedPoints F p 1) u.1.1 i)
    (hi' : IsTriangleMultiplicity (twistedPoints F p 2) u.1.1 i')
    (hl : (i' : ZMod m) - i = l - wt (v, k))
    (hleft : B < a + 1) (hA : A ≤ -(q * (1 + B + C)))
    (hA' : q * (m + B + 2 * |n| + C) ≤ A + 2 * (n + q * m)) {M₀ N₀ : ℤ}
    (hM₀ : M₀ ≤ -(q * (1 + B + C))) (hN₀ : q * (B + 3 * |n| + C + 1) ≤ N₀) :
    residueCopy k l = (lab : ZMod (q * m)) ∧ M₀ ≤ lab ∨
      residueCopy k l = (lab : ZMod (q * m)) + n ∧ lab < N₀ := by
  obtain ⟨d, hd, -, ⟨hd1, -⟩, hd2, hdvd⟩ :=
    D.exists_difference hM hδ hp Δ hL hθ' hB hright u hj h0 hlab
  have hd2 := hd2 hleft
  obtain ⟨hC1, hC2⟩ := abs_le.1 hC
  have hq : (0 : ℤ) < q := by exact_mod_cast D.first.strands.pos
  have hk0 : (0 : ℤ) ≤ (k : ℕ) := Int.natCast_nonneg _
  have hk1 : ((k : ℕ) : ℤ) < q := by exact_mod_cast k.2
  obtain ⟨hs1, hs2⟩ := abs_lt.1 D.slope_lt
  rw [hwt, ← Int.cast_sub, hd i i' hi hi'] at hl
  have hcopy : residueCopy k l =
      ((q * (d + F.coreGrading Hb v.1 + a) + (k : ℕ) : ℤ) : ZMod (q * m)) := by
    rw [← residueCopy_intCast]
    congr 1
    linear_combination (norm := (push_cast; ring)) -hl
  set E : ℤ := q * (d + F.coreGrading Hb v.1 + a) + (k : ℕ)
  have hE1 : -(q * (1 + B + C)) ≤ E := by
    linarith [mul_le_mul_of_nonneg_left
      (show -(1 + B + C) ≤ d + F.coreGrading Hb v.1 + a by linarith) hq.le]
  have hE2 : E < q * (m + B + 2 * |n| + C) := by
    linarith [mul_le_mul_of_nonneg_left
      (show d + F.coreGrading Hb v.1 + a ≤ m + B + 2 * |n| + C - 1 by linarith) hq.le]
  obtain ⟨i₀, hi₀⟩ := hdvd
  have hN₂ : 0 < n + q * m := by linarith
  obtain ⟨hr1, hr2⟩ := hrange
  have h1 : -2 < i₀ := lt_of_mul_lt_mul_left (a := n + q * m) (by linarith) hN₂.le
  have h2 : i₀ < 1 := lt_of_mul_lt_mul_left (a := n + q * m) (by linarith) hN₂.le
  rcases (show i₀ = 0 ∨ i₀ = -1 by omega) with rfl | rfl
  · refine Or.inl ⟨?_, by linarith⟩
    rw [hcopy, show E = lab by linarith]
  · refine Or.inr ⟨?_, ?_⟩
    · rw [hcopy, show E = lab + n + ((q * m : ℕ) : ℤ) by push_cast; linarith]
      push_cast
      rw [← Nat.cast_mul, ZMod.natCast_self, add_zero]
    · have := le_mul_of_one_le_left (abs_nonneg n) (show (1 : ℤ) ≤ q by omega)
      linarith [neg_abs_le n]

variable
  {J₁ J₂ J₃ J₄ J₅ : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {L₁ L₃ L₄ : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {θ : Fin q → Gen (shiftedFamily F φ γ) (fractionalFamily F δ)}
  (h : TwistedInputs N m F.lower (shiftedFamily F φ γ) (fractionalFamily F δ) F.core
    (twistedPoints F p) J₁ J₂ J₃ J₄ J₅ L₁ L L₃ L₄ Jr θ θ')
  {wt : Gen F.lower F.core × Fin q → ZMod m}
  (hwt : ∀ v k, wt (v, k) = ((a + F.coreGrading Hb v.1 : ℤ) : ZMod m))
  {x : Gen F.lower (fractionalFamily F δ)} {lab A : ℤ}
  (hrange : lab ∈ Ico A (A + (n + q * m)))
  (hlab : (lab : ZMod (n + q * m).natAbs) = -(q * surgeryLabel (n + q * m).natAbs
    (fractionalFamily F δ) (familyLifts F M Hδ) x.1))
  {C : ℤ} {v : Gen F.lower F.core} (hC : |F.coreGrading Hb v.1| ≤ C) {k : Fin q} {l : ZMod m}
  {j : ℤ} (hj : j < N)

include h hwt hrange hlab hC hj

/-- **The two copies.**  Below `N` an entry of the second map that is not zero lies in the copy of
the label, from `M₀` on, or in that of the label moved by `n`, below `N₀`, once `a + 1` exceeds
the bound outside the band and the window of labels reaches left of all `E`. -/
theorem copy_of_secondMap (hleft : B < a + 1) (hA : A ≤ -(q * (1 + B + C)))
    (hA' : q * (m + B + 2 * |n| + C) ≤ A + 2 * (n + q * m)) {M₀ N₀ : ℤ}
    (hM₀ : M₀ ≤ -(q * (1 + B + C))) (hN₀ : q * (B + 3 * |n| + C + 1) ≤ N₀)
    (hne : coefficientsInto (secondMap N m F.lower (fractionalFamily F δ) F.core
      (twistedPoints F p) L θ') wt x ((v, k), l) j ≠ 0) :
    residueCopy k l = (lab : ZMod (q * m)) ∧ M₀ ≤ lab ∨
      residueCopy k l = (lab : ZMod (q * m)) + n ∧ lab < N₀ := by
  obtain ⟨u, h0, i, i', hi, hi', hl⟩ := h.exists_of_secondMap hj hne
  exact D.copy_of_triangle hM hδ hp Δ hL hθ' hB hright hwt hrange hlab hC u hj.le h0 hi hi' hl
    hleft hA hA' hM₀ hN₀

omit h in
/-- **One value of `E` in each copy.**  When `m` is large, whatever `a` is, the entry of the
second map into the copy of the label moved by `s`, which is zero or `n + q m`, is the parity of
the number of the triangles with that value of `E`. -/
theorem coefficientsInto_secondMap_copy
    (h₂ : TriangleEnds (baseValue N) F.lower (fractionalFamily F δ) F.core (twistedPoints F p) J₂ J₅
      J₃ L) (hn : n ≠ 0) {s : ℤ} (hs : s = 0 ∨ s = n + q * m) {K : ℤ}
    (hlo : A - K * (n + q * m) ≤ -(q * (B + 1 + C)))
    (hhi : q * (B + |n| * (B + 2) + (m - a - 1) * (B + 1) + C + a + 1) ≤ A + K * (n + q * m))
    (hbig : |n| * (K + 1) < q * m)
    (hcopy : residueCopy k l = ((lab + s : ℤ) : ZMod (q * m))) :
    coefficientsInto (secondMap N m F.lower (fractionalFamily F δ) F.core
      (twistedPoints F p) L θ') wt x ((v, k), l) j =
      (Nat.card {u : Weighted.Triangle F.lower (fractionalFamily F δ) F.core L x (θ' k) v //
        IsTriangleMultiplicity (twistedPoints F p 0) u.1.1 j ∧
          ∃ i i', IsTriangleMultiplicity (twistedPoints F p 1) u.1.1 i ∧
            IsTriangleMultiplicity (twistedPoints F p 2) u.1.1 i' ∧
            q * (i' - i + F.coreGrading Hb v.1 + a) + (k : ℕ) = lab + s} : ZMod 2) := by
  rw [TwistedInputs.coefficientsInto_secondMap_of_ends h₂ θ' wt x _ hj]
  refine congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun u =>
    and_congr_right fun h0 => ?_))
  obtain ⟨d, hd, -, ⟨hd1, hd2⟩, -, hdvd⟩ :=
    D.exists_difference hM hδ hp Δ hL hθ' hB hright u hj.le h0 hlab
  set E : ℤ := q * (d + F.coreGrading Hb v.1 + a) + (k : ℕ) with hE
  constructor
  · rintro ⟨i, i', hi, hi', hl⟩
    refine ⟨i, i', hi, hi', ?_⟩
    rw [hd i i' hi hi', ← hE]
    rw [hwt, ← Int.cast_sub, hd i i' hi hi'] at hl
    have e : residueCopy k l = (E : ZMod (q * m)) := by
      rw [hE, ← residueCopy_intCast]
      congr 1
      linear_combination (norm := (push_cast; ring)) -hl
    obtain ⟨i₀, hi₀⟩ : n + q * m ∣ lab + s - E := by
      rw [show lab + s - E = lab - E + s by ring]
      refine hdvd.add ?_
      rcases hs with rfl | rfl <;> simp
    have hmod : ((q * m : ℕ) : ℤ) ∣ lab + s - E :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (e.symm.trans hcopy)
    obtain ⟨hC1, hC2⟩ := abs_le.1 hC
    have hq : (0 : ℤ) < q := by exact_mod_cast D.first.strands.pos
    have hk1 : ((k : ℕ) : ℤ) < q := by exact_mod_cast k.2
    obtain ⟨hs1, hs2⟩ := abs_lt.1 D.slope_lt
    have hN₂ : 0 < n + q * m := by linarith
    obtain ⟨hr1, hr2⟩ := hrange
    have hE1 : -(q * (B + 1 + C)) ≤ E := by
      linarith [mul_le_mul_of_nonneg_left
        (show -(B + 1 + C) ≤ d + F.coreGrading Hb v.1 + a by linarith) hq.le,
        Int.natCast_nonneg (k : ℕ)]
    have hE2 : E < q * (B + |n| * (B + 2) + (m - a - 1) * (B + 1) + C + a + 1) := by
      linarith [mul_le_mul_of_nonneg_left (show d + F.coreGrading Hb v.1 + a ≤
        B + |n| * (B + 2) + (m - a - 1) * (B + 1) + C + a by linarith) hq.le]
    have hs' : 0 ≤ s ∧ s ≤ n + q * m := by rcases hs with rfl | rfl <;> constructor <;> linarith
    have hi1 : -K < i₀ := lt_of_mul_lt_mul_left (a := n + q * m) (by linarith) hN₂.le
    have hi2 : i₀ < K + 2 := lt_of_mul_lt_mul_left (a := n + q * m) (by linarith) hN₂.le
    have hzero : n * i₀ = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd (m := ((q * m : ℕ) : ℤ)) ?_ ?_
      · rw [show n * i₀ = lab + s - E - ((q * m : ℕ) : ℤ) * i₀ by push_cast; linarith]
        exact hmod.sub (dvd_mul_right _ _)
      · rw [abs_mul]
        push_cast
        exact (mul_le_mul_of_nonneg_left (abs_le.2 ⟨by omega, by omega⟩ : |i₀| ≤ K + 1)
          (abs_nonneg n)).trans_lt hbig
    obtain rfl := (mul_eq_zero.1 hzero).resolve_left hn
    linarith
  · rintro ⟨i, i', hi, hi', he⟩
    refine ⟨i, i', hi, hi', ?_⟩
    rw [← he, ← residueCopy_intCast] at hcopy
    rw [hwt, residueCopy_injective k hcopy]
    push_cast
    ring

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
