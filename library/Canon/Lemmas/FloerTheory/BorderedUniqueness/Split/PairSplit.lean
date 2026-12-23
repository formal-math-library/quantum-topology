/-
Discs that vanish at the neck are pairs of discs of the two capped pieces.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Avoided
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.PairTori
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.TriangleProduct
import Canon.Lemmas.FloerAnalysis.HS.PairData

/-!
# Discs that vanish at the neck

Let structures on the tuples of a glued surface be the complex structure at the tuples with a
point outside the two cores, and let a disc of them be in a class with multiplicity zero at the
neck marks.  Then its points stay in the two parts, so it is a pair of a disc of the capped left
piece and a disc of a capped piece, of the arc of its start.

## Main results

* `FloerTheory.BorderedUniqueness.Cap.forall_points_mem_parts`: the points stay in the parts.
* `FloerTheory.BorderedUniqueness.Cap.exists_discPair`: the two discs.
-/

open scoped Manifold ContDiff Topology
open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Manifold3
open BorderedFloer BorderedFloer.Gluing FarFloer.Based
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Cap

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- The half of the unit circle on one side of the imaginary axis is connected. -/
theorem isPreconnected_halfCircle {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) :
    IsPreconnected {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (σ * z).re} := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσn : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have key : ((↑) : closedBall (0 : ℂ) 1 → ℂ) ''
      {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (σ * z).re} =
      (fun t : ℝ => σ * Complex.exp (t * Complex.I)) '' Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    ext z
    constructor
    · rintro ⟨w, ⟨hw, hre⟩, rfl⟩
      refine ⟨(σ * w).arg, abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hre), ?_⟩
      have h := Complex.norm_mul_exp_arg_mul_I (σ * w)
      rw [norm_mul, hσn, hw, one_mul, Complex.ofReal_one, one_mul] at h
      show σ * Complex.exp _ = _
      rw [h, ← mul_assoc, hσ2, one_mul]
    · rintro ⟨t, ht, rfl⟩
      have hn : ‖σ * Complex.exp (t * Complex.I)‖ = 1 := by
        rw [norm_mul, hσn, Complex.norm_exp_ofReal_mul_I, one_mul]
      refine ⟨⟨_, mem_closedBall_zero_iff.2 hn.le⟩, ⟨hn, ?_⟩, rfl⟩
      rw [← mul_assoc, hσ2, one_mul, Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonneg_of_mem_Icc ht
  rw [key]
  exact isPreconnected_Icc.image _ (by fun_prop)

variable {J : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
    (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
  (hJ : ∀ s ∈ Icc (0 : ℝ) 1,
    ∀ t : SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d,
    (∃ r ∈ points t, r ∉ leftCore L H ∪ rightCore L H) →
      ∀ v : Fin (gluedBased L H).d → ℂ, J s t v = Complex.I • v)
  {x y : (gluedBased L H).Generator}
  {φ : WhitneyClass (torus (range ∘ (gluedBased L H).lower))
    (torus (range ∘ (gluedBased L H).upper)) x.1 y.1}
  (h0 : ∀ m ∈ neckMarks L H, IsClassMultiplicity (range ∘ (gluedBased L H).lower)
    (range ∘ (gluedBased L H).upper) m φ 0)
  {u : C(closedBall (0 : ℂ) 1,
    SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
  (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) J
    (torus (range ∘ (gluedBased L H).lower)) (torus (range ∘ (gluedBased L H).upper)) x.1 y.1 φ)

include hJ h0 hu

/-- **The points of the disc stay in the two parts.** -/
theorem forall_points_mem_parts (z : closedBall (0 : ℂ) 1) :
    ∀ r ∈ points (u z), r ∈ leftPart L H ∪ rightPart L H := by
  intro r hr
  by_contra hout
  obtain ⟨hCU, hKW⟩ := cores_subset_parts L H
  have hrV : r ∈ (leftCore L H ∪ rightCore L H)ᶜ := fun h =>
    hout (h.imp (fun h => hCU h) fun h => hKW h)
  have hupper : circleSet (upperCircle L H) ⊆ leftCore L H ∪ rightCore L H := by
    refine iUnion_subset fun a => ?_
    rcases a with a | a
    · exact ((upper_subset_cores L H 0).2 a).trans subset_union_left
    · exact ((upper_subset_cores L H 0).1 a).trans subset_union_right
  have hset : (⋃ k, range ((gluedBased L H).lower k) ∪ range ((gluedBased L H).upper k)) =
      circleSet (lowerCircle L H) ∪ circleSet (upperCircle L H) := by
    rw [iUnion_union_distrib, ← circleSet_comp (lowerCircle L H) (lowerIndex L H),
      ← circleSet_comp (upperCircle L H) (upperIndex L H)]
    rfl
  refine notMem_points_of_standard (V := (leftCore L H ∪ rightCore L H)ᶜ) ?_ hu
    ((isCompact_cores L H).1.union (isCompact_cores L H).2).isClosed.isOpen_compl hJ ?_ hrV
    (fun hy => ?_) z hr
  · simp only [Function.comp_apply, iUnion_union_distrib, compl_union]
    exact (dense_compl_iUnion_range (gluedBased L H).isCurveFamily_lower).inter_of_isOpen_right
      (dense_compl_iUnion_range (gluedBased L H).isCurveFamily_upper)
      (isClosed_iUnion_of_finite fun k => ((gluedBased L H).isClosed_circles k).2).isOpen_compl
  · intro q hq hqa hqb
    have hqo : q ∈ (circleSet (lowerCircle L H) ∪ circleSet (upperCircle L H))ᶜ := fun h => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hset.ge h)
      exact hk.elim (hqa k) (hqb k)
    obtain ⟨m, hm, hmc⟩ := exists_mark_of_notMem_cores L H hupper (fun h => hq (.inl h))
      (fun h => hq (.inr h)) fun h => hqo (.inl h)
    refine CLS.hasClassMultiplicity_of_mem_connectedComponentIn
      (fun k => ((gluedBased L H).isClosed_circles k).1)
      (fun k => ((gluedBased L H).isClosed_circles k).2) ?_ ?_ (h0 m hm)
    · show m ∉ ⋃ k, range ((gluedBased L H).lower k) ∪ range ((gluedBased L H).upper k)
      rw [hset]
      exact connectedComponentIn_subset _ _ hmc
    · show q ∈ connectedComponentIn
        (⋃ k, range ((gluedBased L H).lower k) ∪ range ((gluedBased L H).upper k))ᶜ m
      rw [hset]
      exact connectedComponentIn_eq hmc ▸ mem_connectedComponentIn hqo
  · obtain ⟨p, -, q, -, hpq, hpC, hqK⟩ := exists_eq_appendTuple_of_mem_upper L H 0 y.2.2
    exact hout ((Multiset.mem_add.1 ((Stab.points_appendTuple (p, q)).subst (motive := (r ∈ ·))
      ((congrArg points hpq).subst (motive := (r ∈ ·)) hy))).imp
        (fun h => hCU (hpC _ h)) fun h => hKW (hqK _ h))

/-- **The two discs.**  If the class starts at the pair of two generators, the disc is the pair of
a disc of the capped left piece and one of the capped piece, which end at a pair. -/
theorem exists_discPair {i : Fin 2} {a : (leftBased L H i).Generator}
    {b : (cappedBased L H i).Generator} (hx : x.1 = Stab.appendTuple (a.1, b.1)) :
    ∃ (a' : (leftBased L H i).Generator) (b' : (cappedBased L H i).Generator)
      (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (gluedBased L H).Surface L.genus))
      (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (gluedBased L H).Surface H.genus)),
      y.1 = Stab.appendTuple (a'.1, b'.1) ∧
      IsWhitneyDisk (torus (range ∘ (leftBased L H i).lower))
        (torus (range ∘ (leftBased L H i).upper)) a.1 a'.1 v ∧
      IsWhitneyDisk (torus (range ∘ (cappedBased L H i).lower))
        (torus (range ∘ (cappedBased L H i).upper)) b.1 b'.1 w ∧
      (∀ z, u z = Stab.appendTuple (v z, w z)) ∧ (∀ z, ∀ r ∈ points (v z), r ∈ leftPart L H) ∧
      ∀ z, ∀ r ∈ points (w z), r ∈ rightPart L H := by
  obtain ⟨hCU, hKW⟩ := cores_subset_parts L H
  have hd : Disjoint (OpenPartialHomeomorph.ofSet (leftPart L H) (isOpen_leftPart L H)).target
      (rightPart L H) := disjoint_leftPart_rightPart L H
  have hua : ∀ r ∈ points a.1, r ∈ leftPart L H := fun r hr => by
    obtain ⟨p, hp, hpa⟩ := a.2.2
    obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (hpa ▸ hr)
    exact hCU ((upper_subset_cores L H i).2 k (hp k))
  have hub : ∀ r ∈ points b.1, r ∈ rightPart L H := fun r hr => by
    obtain ⟨p, hp, hpb⟩ := b.2.2
    obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (hpb ▸ hr)
    exact hKW ((upper_subset_cores L H i).1 k (hp k))
  have hW := hu.2.choose
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  set zb : closedBall (0 : ℂ) 1 := ⟨-Complex.I, by simp⟩
  set zt : closedBall (0 : ℂ) 1 := ⟨Complex.I, by simp⟩
  obtain ⟨v, w, hvw⟩ := exists_pairSplit (isOpen_rightPart L H) hd u
    (forall_points_mem_parts hJ h0 hu) (z₀ := zb) (q := (a.1, b.1)) ⟨hua, hub⟩
    ((hW.1 zb rfl).trans (hx.trans (gluePair_parts L H _).symm))
  have heq : ∀ z, u z = Stab.appendTuple (v z, w z) := fun z =>
    ((hvw z).2.symm).trans (gluePair_parts L H _)
  have hinj : ∀ {z}, ∀ {p : SymmetricProductSpace (gluedBased L H).Surface L.genus}
      {q : SymmetricProductSpace (gluedBased L H).Surface H.genus},
      (∀ r ∈ points p, r ∈ leftPart L H) → (∀ r ∈ points q, r ∈ rightPart L H) →
      u z = Stab.appendTuple (p, q) → v z = p ∧ w z = q := fun {z p q} hp hq h =>
    Prod.ext_iff.1 (Stab.injOn_appendTuple (disjoint_leftPart_rightPart L H)
      (x₁ := (v z, w z)) ⟨(hvw z).1.1, (hvw z).1.2⟩ (x₂ := (p, q)) ⟨hp, hq⟩
      ((heq z).symm.trans h))
  obtain ⟨hvb, hwb⟩ := hinj hua hub ((hW.1 zb rfl).trans hx)
  obtain ⟨p, hp, q, hq, hpq, hpC, hqK⟩ := exists_eq_appendTuple_of_mem_upper L H i y.2.2
  obtain ⟨hvt, hwt⟩ := hinj (fun r hr => hCU (hpC r hr)) (fun r hr => hKW (hqK r hr))
    ((hW.2.1 zt rfl).trans hpq)
  -- the boundary
  obtain ⟨hA, hB⟩ := torus_gluedBased L H i
  have hT : ∀ {c : Fin L.genus → Set (GluedSurface L H)} {γ : Fin H.genus → Set (GluedSurface L H)}
      {A : Fin (L.genus + H.genus) → Set (GluedSurface L H)}
      {Z : Set (SymmetricProductSpace (GluedSurface L H) H.genus)},
      IsTorusBlock (OpenPartialHomeomorph.ofSet (leftPart L H) (isOpen_leftPart L H))
        (rightPart L H) c γ A Z →
      IsClosed (torus γ) → ∀ {S : Set (closedBall (0 : ℂ) 1)}, IsPreconnected S →
      (∀ z ∈ S, u z ∈ torus A) → zb ∈ S → b.1 ∈ torus γ →
      ∀ z ∈ S, v z ∈ torus c ∧ w z ∈ torus γ := fun hblock hγ S hS hSA hzb hb z hz =>
    hblock.mem_of_isPreconnected hγ hS (f := v) w.continuous (fun z => (hvw z).1)
      (fun z hz => (hvw z).2.symm ▸ hSA z hz) hzb (hwb.symm ▸ hb) hz
  obtain ⟨Zl, hZl⟩ := exists_isTorusBlock_lower L H i
  obtain ⟨Zu, hZu⟩ := exists_isTorusBlock_upper L H i
  have hcl : ∀ {n : ℕ} {c : Fin n → Circle → GluedSurface L H}, IsCurveFamily c →
      IsClosed (torus (range ∘ c)) := fun hc =>
    isClosed_torus_of_isCompact fun k => isCompact_range (hc.continuous k)
  have hlo : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re →
      v z ∈ torus (range ∘ (leftBased L H i).lower) ∧
        w z ∈ torus (range ∘ (cappedBased L H i).lower) := fun z h₁ h₂ =>
    hT hZl (hcl (cappedBased L H i).isCurveFamily_lower)
      (S := {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).re})
      (by simpa using isPreconnected_halfCircle (σ := 1) (.inl rfl))
      (fun z hz => hA ▸ hW.2.2.1 z hz.1 hz.2)
      ⟨by simp [zb], by simp [zb]⟩ b.2.1 z ⟨h₁, h₂⟩
  have hup : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 →
      v z ∈ torus (range ∘ (leftBased L H i).upper) ∧
        w z ∈ torus (range ∘ (cappedBased L H i).upper) := fun z h₁ h₂ =>
    hT hZu (hcl (cappedBased L H i).isCurveFamily_upper)
      (S := {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).re ≤ 0})
      (by simpa using isPreconnected_halfCircle (σ := -1) (.inr rfl))
      (fun z hz => hB ▸ hW.2.2.2 z hz.1 hz.2)
      ⟨by simp [zb], by simp [zb]⟩ b.2.2 z ⟨h₁, h₂⟩
  have hzt : ‖((zt : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 := by simp [zt]
  obtain ⟨hvl, hwl⟩ := hlo zt hzt (by simp [zt])
  refine ⟨⟨p, hvt ▸ hvl, hp⟩, ⟨q, hwt ▸ hwl, hq⟩, v, w, hpq,
    ⟨fun z hz => ?_, fun z hz => ?_, fun z h₁ h₂ => (hlo z h₁ h₂).1,
      fun z h₁ h₂ => (hup z h₁ h₂).1⟩,
    ⟨fun z hz => ?_, fun z hz => ?_, fun z h₁ h₂ => (hlo z h₁ h₂).2,
      fun z h₁ h₂ => (hup z h₁ h₂).2⟩, heq, fun z => (hvw z).1.1, fun z => (hvw z).1.2⟩
  · rwa [show z = zb from Subtype.ext hz]
  · rwa [show z = zt from Subtype.ext hz]
  · rwa [show z = zb from Subtype.ext hz]
  · rwa [show z = zt from Subtype.ext hz]

end FloerTheory.BorderedUniqueness.Cap

end
