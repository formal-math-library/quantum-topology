/-
Flat connections over products with the circle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.AgreeAt
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.TimeInterval
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.RigidRing
import Canon.Lemmas.FurtherProofs.Orbifold.Union.Winding

/-!
# Flat connections over products with the circle

Let a bundle over the product of `S` and the circle come from `S`.  The product of `S` and an arc of
the circle agrees with the product with the line.  If flat connections are rigid there, then the
product with the circle consists of two parts over which they are rigid.

## Main results

* `FurtherProofs.Orbifold.Join.exists_agreesAlong_times`,
  `FurtherProofs.Orbifold.Join.exists_agreesAlong_arc`: the arcs.
* `FurtherProofs.Orbifold.Join.isRigidRing`: **rigidity**.
-/

open scoped Manifold ContDiff Quaternion Real Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold.Join

variable {S : Type*} [TopologicalSpace S] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [OrbifoldSpace I (S × Circle)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [OrbifoldSpace I' S]
  {n : ℕ} {T : MetricFrame I (S × Circle) (n + 1)} {TS : MetricFrame I' S n}
  {G : QuaternionBundle TS} {F : QuaternionBundle T}
  (hF : ∀ p, G.cylinder.AgreesAt F.toMetricBundle
    (fun p => (p.2, Circle.exp (-(2 * π * p.1)))) p)
include hF

/-- The cylinder over a part of the circle. -/
theorem exists_agreesAlong_times [Nonempty S] {c d : ℝ} (hd : d ≤ c + 1) :
    ∃ k : OpenPartialHomeomorph (ℝ × S) (S × Circle), k.source = Ioo c d ×ˢ univ ∧
      (∀ p, k p = (p.2, Circle.exp (-(2 * π * p.1)))) ∧
        G.cylinder.AgreesAlong F.toMetricBundle k := by
  refine MetricBundle.exists_agreesAlong_of_agreesAt (F' := G.cylinder.toMetricBundle)
    (isOpen_Ioo.prod isOpen_univ) (fun p hp q hq h => ?_) fun x _ => hF x
  obtain ⟨m, hm⟩ := circleExp_eq_iff.1 (Prod.ext_iff.1 h).2
  have h1 := hp.1
  have h2 := hq.1
  have h3 : m < 1 := by exact_mod_cast (by linarith [h1.2, h2.1] : (m : ℝ) < 1)
  have h4 : -1 < m := by exact_mod_cast (by linarith [h1.1, h2.2] : -1 < (m : ℝ))
  obtain rfl : m = 0 := by omega
  exact Prod.ext (by simpa using hm) (Prod.ext_iff.1 h).1

/-- **An arc of the circle**: the product with it agrees with the product with the line. -/
theorem exists_agreesAlong_arc [Nonempty S] {c d : ℝ} (hcd : c < d) (hd : d ≤ c + 1) :
    ∃ k : OpenPartialHomeomorph (ℝ × S) (S × Circle), k.source = univ ∧
      k.target = {p | ∃ t ∈ Ioo c d, Circle.exp (-(2 * π * t)) = p.2} ∧
        G.cylinder.AgreesAlong F.toMetricBundle k := by
  obtain ⟨k, hk, hk', hkF⟩ := exists_agreesAlong_times hF hd
  obtain ⟨j, hj, hj', hjG⟩ := G.exists_agreesAlong_interval hcd
  refine ⟨j.trans k, ?_, ?_, hjG.trans hkF⟩
  · rw [OpenPartialHomeomorph.trans_source, hj, univ_inter, hk, ← hj']
    exact eq_univ_of_forall fun x => j.map_source (hj ▸ mem_univ x)
  · rw [OpenPartialHomeomorph.trans_target, hj', ← hk,
      inter_eq_left.2 (show k.target ⊆ k.symm ⁻¹' k.source from fun x hx => k.map_target hx),
      ← k.image_source_eq_target, hk]
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.1, hq.1, (congrArg Prod.snd (hk' q)).symm⟩
    · rintro ⟨t, ht, hp⟩
      exact ⟨(t, p.1), ⟨ht, mem_univ _⟩, (hk' _).trans (Prod.ext rfl hp)⟩

/-- **Flat connections are rigid** over the two arcs which omit a point, and over both halves of the
circle. -/
theorem isRigidRing [I.Boundaryless] [I'.Boundaryless] [T2Space S] [Nonempty S]
    [SimplyConnectedSpace (OrbifoldSpace.Cover (𝓘(ℝ, ℝ).prod I') (ℝ × S))]
    {s : Finset (OrbifoldSpace.Move (𝓘(ℝ, ℝ).prod I') (ℝ × S))}
    {e : OrbifoldSpace.Move (𝓘(ℝ, ℝ).prod I') (ℝ × S)}
    (h : ∀ {T₁ : MetricFrame (𝓘(ℝ, ℝ).prod I') (ℝ × S) (n + 1)} {F₁ : QuaternionBundle T₁},
      G.cylinder.IsCovered F₁.toMetricBundle (.refl _) (fun _ => .refl ℝ ℍ[ℝ]) →
        F₁.IsFourfold s e) :
    F.IsRigidRing {p | (p.2 : ℂ) ≠ 1} {p | (p.2 : ℂ) ≠ -1} {p | 0 < (p.2 : ℂ).im}
      {p | (p.2 : ℂ).im < 0} := by
  have key {c d : ℝ} (hcd : c < d) (hd : d ≤ c + 1) :
      F.IsRigidOver {p | ∃ t ∈ Ioo c d, Circle.exp (-(2 * π * t)) = p.2} := by
    obtain ⟨k, hk, hk', hkF⟩ := exists_agreesAlong_arc hF hcd hd
    obtain ⟨T₁, F₁, h1, h2⟩ := QuaternionBundle.exists_isIdentification_of_agreesAlong hkF hk
    exact hk' ▸ (h h1).isRigidOver h2 hk
  have key' (c : ℝ) : F.IsRigidOver {p | (p.2 : ℂ) ≠ Circle.exp (-(2 * π * c))} := by
    convert key (c := c) (d := c + 1) (by linarith) le_rfl using 1
    ext p
    exact Circle.coe_inj.not.trans exists_circleExp_eq_iff.symm
  constructor
  · simpa using key' 0
  · have h1 := key' (1 / 2)
    rwa [Circle.coe_exp, show 2 * π * (1 / 2) = π by ring, Complex.ofReal_neg, neg_mul,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one] at h1
  · convert key (c := 1 / 2) (d := 1) (by norm_num) (by norm_num) using 1
    ext p
    exact exists_circleExp_eq_iff_pos.symm
  · convert key (c := 0) (d := 1 / 2) (by norm_num) (by norm_num) using 1
    ext p
    exact exists_circleExp_eq_iff_neg.symm
  · refine eq_univ_of_forall fun p => or_iff_not_imp_left.2 fun h1 h2 => ?_
    have h3 := (not_not.1 h1).symm.trans h2
    norm_num at h3
  · ext p
    refine ⟨fun h1 => ?_, ?_⟩
    · obtain h2 | h2 | h2 := lt_trichotomy (p.2 : ℂ).im 0
      exacts [.inr h2, ((circle_eq_one_or_eq_neg_one h2).elim h1.1 h1.2).elim, .inl h2]
    · rintro (h1 | h1) <;> refine ⟨fun h2 => ?_, fun h2 => ?_⟩ <;> simp [h2] at h1

end FurtherProofs.Orbifold.Join
