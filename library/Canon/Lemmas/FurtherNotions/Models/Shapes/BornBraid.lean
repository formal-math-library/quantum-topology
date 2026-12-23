/-
Braids pass through bare annuli.
-/
import Canon.Models.StatementNotions.Shapes.BareMap
import Canon.Lemmas.FurtherNotions.Models.Shapes.BornShift
import Canon.Lemmas.FurtherNotions.Models.Shapes.DotsThrough
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidMaps
import Mathlib.Logic.Equiv.Fintype

/-!
# Braids and bare annuli

A braid below the axis, followed by a bare annulus, may be made after the annulus is born: shifts
of the radius exchange the two events, whose places in the disc are apart.  So every permutation
of the strands is that of a braid which passes through the map of the bare annulus.

## Main results

* `Lasagna.CablePerm.withPair`: a permutation of the strands with the new pair at rest.
* `Lasagna.Theory.exists_braid_bareMap`: a braid passes through the bare annulus.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- A permutation of the copies, the further pair kept fixed. -/
def CablePerm.withPair (σ : CablePerm k) (i : Fin m) : CablePerm (addPair k i) := fun j =>
  ((σ j).1.viaEmbedding (Fin.castLEEmb (Strand.le_addPair k i j).1),
    (σ j).2.viaEmbedding (Fin.castLEEmb (Strand.le_addPair k i j).2))

/-- It permutes the old strands and fixes the new ones. -/
theorem CablePerm.withPair_spec (σ : CablePerm k) (i : Fin m) :
    (∀ a, (σ.withPair i).onStrands (Strand.old i a) = Strand.old i (σ.onStrands a)) ∧
      (σ.withPair i).onStrands (Strand.newPos k i) = Strand.newPos k i ∧
      (σ.withPair i).onStrands (Strand.newNeg k i) = Strand.newNeg k i := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨j, x | x⟩
    · exact congrArg (fun y => (⟨j, Sum.inl y⟩ : Strand (addPair k i)))
        ((σ j).1.viaEmbedding_apply (Fin.castLEEmb (Strand.le_addPair k i j).1) x)
    · exact congrArg (fun y => (⟨j, Sum.inr y⟩ : Strand (addPair k i)))
        ((σ j).2.viaEmbedding_apply (Fin.castLEEmb (Strand.le_addPair k i j).2) x)
  · refine congrArg (fun y => (⟨i, Sum.inl y⟩ : Strand (addPair k i)))
      ((σ i).1.viaEmbedding_apply_of_notMem _ _ ?_)
    rintro ⟨x, hx⟩
    exact x.2.ne (congrArg Fin.val hx)
  · refine congrArg (fun y => (⟨i, Sum.inr y⟩ : Strand (addPair k i)))
      ((σ i).2.viaEmbedding_apply_of_notMem _ _ ?_)
    rintro ⟨x, hx⟩
    exact x.2.ne (congrArg Fin.val hx)

namespace Shape

/-- The arc passes by the braids below the axis. -/
theorem bornArc_ne_of_lower {i : Fin m} {z : ℂ}
    (h : z.im < 0 ∨ ∃ a : Strand k, a.1 = i ∧ z = a.point) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    bornArc k i s ≠ z := by
  rcases h with h | ⟨a, ha, rfl⟩
  · intro e
    rcases bornArc_eq_end k i hs (e ▸ h.le) with rfl | rfl <;> rw [← e] at h
    · rw [(bornArc_ends k i).1, point_im] at h; exact lt_irrefl _ h
    · rw [(bornArc_ends k i).2, point_im] at h; exact lt_irrefl _ h
  · exact bornArc_ne_point k i a ha hs

/-- Moving strands with a further pair at rest. -/
theorem strands_withPair {i : Fin m} (w : Strand k → ℝ → ℂ) (w' : Strand (addPair k i) → ℝ → ℂ)
    (hold : ∀ a, w' (Strand.old i a) = w a)
    (hP : w' (Strand.newPos k i) = fun _ => (Strand.newPos k i).point)
    (hN : w' (Strand.newNeg k i) = fun _ => (Strand.newNeg k i).point) (J : Set ℝ) :
    strands (addPair k i) w' J = strands k w J ∪ pairStrands k i J := by
  ext q
  simp only [mem_union, strands, pairStrands, mem_ofPred_eq]
  constructor
  · rintro ⟨a, ρ, hρ, c, hc, rfl⟩
    rcases Strand.old_or_new k i a with ⟨b, rfl⟩ | rfl | rfl
    · obtain ⟨h1, -, h3⟩ := Strand.old_spec k i b
      exact .inl ⟨b, ρ, hρ, c, hc, by rw [hold, h1, h3]⟩
    · exact .inr ⟨_, .inl rfl, ρ, hρ, c, hc, by rw [hP]; simp⟩
    · exact .inr ⟨_, .inr rfl, ρ, hρ, c, hc, by rw [hN]; simp⟩
  · rintro (⟨b, ρ, hρ, c, hc, rfl⟩ | ⟨a, rfl | rfl, ρ, hρ, c, hc, rfl⟩)
    · obtain ⟨h1, -, h3⟩ := Strand.old_spec k i b
      exact ⟨Strand.old i b, ρ, hρ, c, hc, by rw [hold, h1, h3]⟩
    · exact ⟨_, ρ, hρ, c, hc, by rw [hP]; simp⟩
    · exact ⟨_, ρ, hρ, c, hc, by rw [hN]; simp⟩

end Shape

/-- A braid below the axis that moves between the radii `5/8` and `7/8` only. -/
theorem exists_narrowBraid (σ : CablePerm k) :
    ∃ b : CableBraid k, b.perm = σ ∧
      (∀ a ρ, ρ ≤ 5 / 8 → b.path a ρ = a.point) ∧
      (∀ a ρ, 7 / 8 ≤ ρ → b.path a ρ = (σ.onStrands a).point) ∧
      (∀ a ρ, (b.path a ρ).im < 0 ∨ ∃ a' : Strand k, a'.1 = a.1 ∧ b.path a ρ = a'.point) ∧
      (∀ a c ρ, a.1 = c.1 → b.path a ρ = b.path c ρ → a = c) ∧ ∀ a ρ, ‖b.path a ρ‖ < 1 := by
  obtain ⟨b, rfl, ⟨⟨hd, hends, hball, hinj⟩, hflat⟩, him⟩ := exists_lowerBraid σ
  have hclamp : ∀ ρ : ℝ, ∃ ρ' ∈ Icc (1 / 2 : ℝ) 1, ∀ a, b.path a ρ = b.path a ρ' := fun ρ => by
    rcases le_total ρ (1 / 2) with h | h
    · exact ⟨1 / 2, by norm_num, fun a => ((hflat a).1 ρ h).trans ((hflat a).1 _ le_rfl).symm⟩
    rcases le_total ρ 1 with h' | h'
    · exact ⟨ρ, ⟨h, h'⟩, fun a => rfl⟩
    · exact ⟨1, by norm_num, fun a => ((hflat a).2 ρ h').trans ((hflat a).2 _ le_rfl).symm⟩
  have hinj' : ∀ a c ρ, a.1 = c.1 → b.path a ρ = b.path c ρ → a = c := fun a c ρ hac h => by
    obtain ⟨ρ', hρ', e⟩ := hclamp ρ
    exact hinj a c ρ' hρ' hac (by rw [← e, ← e, h])
  have hball' : ∀ a ρ, ‖b.path a ρ‖ < 1 := fun a ρ => by
    obtain ⟨ρ', hρ', e⟩ := hclamp ρ
    exact e a ▸ hball a ρ' hρ'
  refine ⟨⟨b.perm, fun a ρ => b.path a (2 * ρ - 3 / 4), fun a => (hd a).comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const), fun a => ⟨?_, ?_⟩,
    fun a ρ _ => hball' a _, fun a c ρ _ => hinj' a c _⟩, rfl,
    fun a ρ h => (hflat a).1 _ (by linarith), fun a ρ h => (hflat a).2 _ (by linarith),
    fun a ρ => him a _, fun a c ρ => hinj' a c _, fun a ρ => hball' a _⟩
  exacts [(hflat a).1 _ (by norm_num), (hflat a).2 _ (by norm_num)]

variable {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {R : Type w} [CommRing R] {F : Type}
  [CommRing F] {N : ℕ}

/-- A braid of each permutation passes through the bare annulus in every theory.  After the annulus
it is made by the layer of the strands that move with the new pair at rest. -/
theorem exists_braidLayers (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m)
    (σ : CablePerm k) :
    ∃ (b : CableBraid k) (E : Diagram (fun _ : Unit => cable T k) (cable T k))
      (b' : CableBraid (addPair k i))
      (E' : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i))),
      b.perm = σ ∧ E.IsBraid T b ∧ b'.perm = σ.withPair i ∧ IsFlatBraid b'.perm b'.path ∧
      (∀ x, (E'.ball ()).toFun x = (1 / 2 : ℝ) • x) ∧
      E'.surface.HasShape T (Shape.strands (addPair k i) b'.path (Icc (1 / 2) 1)) ∧
      ∀ {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N),
        A.bareMap T k i ∘ₗ A.totalMap E = A.totalMap E' ∘ₗ A.bareMap T k i := by
  classical
  obtain ⟨b, hperm, hlow, hhigh, him, hinj, hball⟩ := exists_narrowBraid σ
  have hd : ∀ a, ContDiff ℝ ∞ (b.path a) := b.isBraidPath.1
  have harc : ∀ a, a.1 = i → ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, bornArc k i s ≠ b.path a ρ :=
    fun a ha ρ s hs => Shape.bornArc_ne_of_lower ((him a ρ).imp_right
      fun ⟨a', h1, h2⟩ => ⟨a', h1.trans ha, h2⟩) hs
  -- the braid with the further pair
  obtain ⟨hσo, hσP, hσN⟩ := σ.withPair_spec i
  let γ : Strand (addPair k i) → ℝ → ℂ := fun e =>
    if h : ∃ a, Strand.old i a = e then b.path h.choose else fun _ => e.point
  have hγo : ∀ a, γ (Strand.old i a) = b.path a := fun a => by
    have h : ∃ c, Strand.old i c = Strand.old i a := ⟨a, rfl⟩
    simp only [γ, dif_pos h, Strand.old_injective h.choose_spec]
  have hγn : ∀ c : Bool, γ (Strand.born k i c) = fun _ => (Strand.born k i c).point := fun c => by
    have h : ¬∃ a, Strand.old i a = Strand.born k i c :=
      fun ⟨a, e⟩ => Strand.old_ne_born a c e
    simp only [γ, dif_neg h]
  have hpnew : ∀ c : Bool, ∃ s ∈ Icc (0 : ℝ) 1, (Strand.born k i c).point = bornArc k i s :=
    fun c => ⟨_, by cases c <;> simp, Strand.point_born c⟩
  have hrest : ∀ e, (∀ r ≤ (1 / 2 : ℝ), γ e r = e.point) ∧
      ∀ r, (1 : ℝ) ≤ r → γ e r = ((σ.withPair i).onStrands e).point := fun e => by
    rcases Strand.old_or_born e with ⟨a, rfl⟩ | ⟨c, rfl⟩
    · rw [hγo, hσo, Strand.point_old, Strand.point_old]
      exact ⟨fun r h => hlow a r (by linarith), fun r h => hhigh a r (by linarith)⟩
    · rw [hγn]
      cases c
      exacts [⟨fun _ _ => rfl, fun _ _ => by rw [hσN]⟩, ⟨fun _ _ => rfl, fun _ _ => by rw [hσP]⟩]
  have hγ : IsBraidPath (σ.withPair i) γ := by
    refine ⟨fun e => ?_, fun e => ⟨(hrest e).1 _ le_rfl, (hrest e).2 _ le_rfl⟩, fun e ρ _ => ?_,
      fun e e' ρ _ hee h => ?_⟩ <;>
      rcases Strand.old_or_born e with ⟨a, rfl⟩ | ⟨c, rfl⟩
    · rw [hγo]; exact hd a
    · rw [hγn]; exact contDiff_const
    · rw [hγo]; exact hball a ρ
    · rw [hγn]; exact norm_point_lt_one _
    · rcases Strand.old_or_born e' with ⟨a', rfl⟩ | ⟨c', rfl⟩
      · rw [hγo, hγo] at h
        rw [hinj a a' ρ hee h]
      · rw [hγo, hγn] at h
        obtain ⟨s, hs, e⟩ := hpnew c'
        exact absurd (h.trans e).symm (harc a (hee.trans (Strand.fst_born c')) ρ s hs)
    · rcases Strand.old_or_born e' with ⟨a', rfl⟩ | ⟨c', rfl⟩
      · rw [hγo, hγn] at h
        obtain ⟨s, hs, e⟩ := hpnew c
        exact absurd (e.symm.trans h) (harc a' (hee.symm.trans (Strand.fst_born c)) ρ s hs)
      · rw [hγn, hγn] at h
        exact Strand.point_injective hee h
  let b' : CableBraid (addPair k i) := ⟨σ.withPair i, γ, hγ⟩
  -- the layers
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨E, hEb, hE⟩ := Shape.exists_strandDiagram T hh b.path hd σ.onStrands
    σ.onStrands_keeps (fun a => hlow a _ (by norm_num))
    (fun a => hhigh a _ (by norm_num)) (fun a c ρ _ => hinj a c ρ)
  obtain ⟨E', hEb', hE'⟩ := Shape.exists_strandDiagram T hh γ hγ.1 (σ.withPair i).onStrands
    (σ.withPair i).onStrands_keeps (fun a => (hγ.2.1 a).1)
    (fun a => (hγ.2.1 a).2) hγ.2.2.2
  obtain ⟨ε, hε, hεw⟩ := exists_between (Shape.endWidth_spec T k i).1
  have hε' : ε < 1 / 4 := hεw.trans_le (Shape.endWidth_spec T k i).2
  obtain ⟨B, hBb, hB⟩ := Shape.exists_bareLayer T k i hε hε'
  -- the composites and the one between them
  set w : Strand k → ℝ → ℂ := fun a ρ => b.path a (ρ / (1 / 2))
  have hwd : ∀ a, ContDiff ℝ ∞ (w a) := fun a => (hd a).comp (contDiff_id.div_const _)
  have hw0 : ∀ a ρ, ρ ≤ 5 / 16 → w a ρ = a.point := fun a ρ h => hlow a _ (by linarith)
  have hw1 : ∀ a ρ, 7 / 16 ≤ ρ → w a ρ = (σ.onStrands a).point := fun a ρ h =>
    hhigh a _ (by linarith)
  have hexists : ∀ c : ℝ, c ≤ 1 → 1 / 4 < 3 / 4 * c →
      ∃ D : Diagram (fun _ : Unit => cable T k) (cable T (addPair k i)),
        (∀ x, (D.ball ()).toFun x = (1 / 4 : ℝ) • x) ∧ D.surface.HasShape T
          (Shape.strands k w (Icc (1 / 4) 1) ∪ Shape.bornShape k i ε c) := fun c hc hc' =>
    Shape.exists_bornLayer T k i (by norm_num) hε hε' hc hc' w hwd σ.onStrands σ.onStrands_keeps
      σ.onStrands.surjective (fun a => hw0 a _ (by norm_num)) (fun a => hw1 a _ (by norm_num))
      (fun a c ρ _ => hinj a c _) fun a ha ρ _ => harc a ha _
  obtain ⟨D₁, h1b, h1⟩ := hexists 1 le_rfl (by norm_num)
  obtain ⟨X, hXb, hX⟩ := hexists (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨D₂, h2b, h2⟩ := Shape.exists_bornLayer T k i (r := 1 / 4) (c := 1 / 2) (by norm_num) hε
    hε' (by norm_num) (by norm_num) b.path hd σ.onStrands σ.onStrands_keeps
    σ.onStrands.surjective (fun a => hlow a _ (by norm_num)) (fun a => hhigh a _ (by norm_num))
    (fun a c ρ _ => hinj a c ρ) fun a ha ρ _ => harc a ha ρ
  have s1 : Shape.strands k w (Icc (1 / 4) 1) ∪ Shape.bornShape k i ε 1 =
      Shape.bareShape k i ε (1 / 2) ∪
        Shape.scale (1 / 2) (Shape.strands k b.path (Icc (1 / 2) 1)) := by
    have e : Shape.strands k w (Icc (1 / 2) 1) = Shape.strands k (Shape.constPath k)
        (Icc (1 / 2) 1) := by
      rw [← Shape.strands_eq_const_of_rest (w := fun a _ => (σ.onStrands a).point) σ.onStrands
        (CablePerm.onStrands_keeps σ) fun a ρ _ => ⟨rfl, deriv_const _ _⟩]
      refine Shape.strands_congr k fun a ρ hρ => ?_
      filter_upwards [Ioi_mem_nhds (show (7 / 16 : ℝ) < ρ by linarith [hρ.1])] with x hx
      exact hw1 a x (le_of_lt hx)
    rw [Shape.scale_strands (by norm_num) b.path _ (fun a => (hd a).differentiable (by simp)),
      image_mul_left_Icc' (by norm_num : (0 : ℝ) < 1 / 2),
      show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num, mul_one,
      ← Shape.strands_Icc_union k (show (1 : ℝ) / 4 ≤ 1 / 2 by norm_num)
        (show (1 : ℝ) / 2 ≤ 1 by norm_num), e, Shape.bareShape]
    simp only [w]
    ac_rfl
  have s2 : Shape.strands k b.path (Icc (1 / 4) 1) ∪ Shape.bornShape k i ε (1 / 2) =
      Shape.strands (addPair k i) γ (Icc (1 / 2) 1) ∪
        Shape.scale (1 / 2) (Shape.bareShape k i ε (1 / 2)) := by
    have e : Shape.strands k b.path (Icc (1 / 4) (1 / 2)) = Shape.strands k (Shape.constPath k)
        (Icc (1 / 4) (1 / 2)) := by
      refine Shape.strands_congr k fun a ρ hρ => ?_
      filter_upwards [Iio_mem_nhds (show ρ < (5 / 8 : ℝ) by linarith [hρ.2])] with x hx
      exact hlow a x (le_of_lt hx)
    have hb' : Shape.bornShape k i ε (1 / 2) = Shape.scale (1 / 2) (Shape.bornShape k i ε 1) ∪
        Shape.pairStrands k i (Icc (1 / 2) 1) := by
      rw [Shape.scale_bornShape_union k i hε hε' one_pos le_rfl (by norm_num) (by norm_num),
        mul_one]
    rw [hb', Shape.bareShape, Shape.scale_union, Shape.scale_strands_const k (by norm_num),
      Shape.strands_withPair b.path γ hγo (hγn true) (hγn false),
      show ((1 : ℝ) / 2 * (1 / 2)) = 1 / 4 by norm_num, mul_one,
      ← Shape.strands_Icc_union k (show (1 : ℝ) / 4 ≤ 1 / 2 by norm_num)
        (show (1 : ℝ) / 2 ≤ 1 by norm_num), e]
    ac_rfl
  refine ⟨b, E, b', E', hperm, Shape.isBraid_of_hasShape T b hEb hE, rfl, ⟨hγ, hrest⟩, hEb', hE',
    fun A => ?_⟩
  -- the annulus is born earlier, then the braid is made later
  have hwarc : ∀ a, a.1 = i → ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, bornArc k i s ≠ w a ρ :=
    fun a ha ρ => harc a ha _
  have e1 : A.totalMap X = A.totalMap D₁ := by
    refine A.totalMap_eq_of_bornShift D₁ X (by norm_num) hε hε' (by norm_num) (by norm_num) h1b
      hXb h1 hX (C := ⋃ a ∈ {a : Strand k | a.1 = i}, w a '' Icc (1 / 4) 1)
      ((Set.toFinite _).isCompact_biUnion fun a _ =>
        isCompact_Icc.image (hwd a).continuous).isClosed ?_ ?_ fun l p v h =>
      Shape.strands_pos_and_re (fun ρ hρ => by linarith [hρ.1]) h
    · intro s hs h
      simp only [mem_iUnion₂] at h
      obtain ⟨a, ha, ρ, -, e⟩ := h
      exact hwarc a ha ρ s hs e.symm
    · rintro p v ⟨a, ρ, hρ, s, -, e⟩
      simp only [Prod.mk.injEq] at e
      obtain ⟨ha, rfl, -⟩ := e
      simp only [mem_iUnion₂]
      exact ⟨a, ha.symm, ρ, hρ, rfl⟩
  have hpw : (fun a ρ => w a (ρ / 2)) = b.path := funext fun a => funext fun ρ => by
    simp only [w]
    ring_nf
  have e2 : A.totalMap D₂ = A.totalMap X := by
    refine A.totalMap_eq_of_strandShift X D₂ (a := 5 / 16) (b := 7 / 16) (c := 2) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) two_pos (by norm_num) (by norm_num) hXb h2b hwd
      (fun a ρ h => (hw0 a ρ h).trans (hw0 a _ le_rfl).symm)
      (fun a ρ h => (hw1 a ρ h).trans (hw1 a _ le_rfl).symm) hX (hpw.symm ▸ h2)
      (i := i) (C := bornArc k i '' Icc 0 1)
      (isCompact_Icc.image (contDiff_bornArc k i).continuous).isClosed ?_ ?_
      fun l p v h => Shape.bornShape_pos_and_re hε hε' (by norm_num) h
    · rintro a ha ρ - ⟨s, hs, e⟩
      exact hwarc a ha ρ s hs e
    · rintro l p v ⟨u, -, s, -, e⟩
      simp only [Prod.mk.injEq] at e
      obtain ⟨hl, rfl, -⟩ := e
      exact ⟨hl, _, Shape.bornTime_mem hε hε' _, rfl⟩
  rw [← A.totalMap_eq_bareMap ⟨hε, hεw⟩ B hBb hB,
    ← A.totalMap_comp E B D₁ hEb hBb (fun x => by rw [h1b]; norm_num) hE hB h1 s1,
    ← A.totalMap_comp B E' D₂ hBb hEb' (fun x => by rw [h2b]; norm_num) hB hE' h2 s2, e2, e1]

/-- **A braid passes through a bare annulus**, the new pair at rest. -/
theorem Theory.exists_braid_bareMap (A : Theory.{v} R N) (T : Knot.Tube L)
    (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) (σ : CablePerm k) :
    ∃ (b : CableBraid k) (E : Diagram (fun _ : Unit => cable T k) (cable T k))
      (b' : CableBraid (addPair k i))
      (E' : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i))),
      b.perm = σ ∧ E.IsBraid T b ∧ E'.IsBraid T b' ∧
      ((∀ a, b'.perm.onStrands (Strand.old i a) = Strand.old i (σ.onStrands a)) ∧
        b'.perm.onStrands (Strand.newPos k i) = Strand.newPos k i ∧
        b'.perm.onStrands (Strand.newNeg k i) = Strand.newNeg k i) ∧
      A.bareMap T k i ∘ₗ A.totalMap E = A.totalMap E' ∘ₗ A.bareMap T k i := by
  obtain ⟨b, E, b', E', hb, hE, hb', -, hE'b, hE', h⟩ := exists_braidLayers T k i σ
  exact ⟨b, E, b', E', hb, hE, Shape.isBraid_of_hasShape T b' hE'b hE', hb' ▸ σ.withPair_spec i,
    h A⟩

/-- **A braid passes through a dotted annulus**, the new pair at rest. -/
theorem Theory.exists_braid_strandDot_bareMap (A : Theory.{0} F N) (T : Knot.Tube L)
    (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) (σ : CablePerm k) :
    ∃ (b : CableBraid k) (E : Diagram (fun _ : Unit => cable T k) (cable T k))
      (b' : CableBraid (addPair k i))
      (E' : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i))),
      b.perm = σ ∧ b'.perm = σ.withPair i ∧ E.IsBraid T b ∧ E'.IsBraid T b' ∧
      ∀ {p : ℤ × ℤ}, Even p.1 → ∀ (x : A.space roundUnknot p) (v),
        A.strandDot T (Strand.newPos k i) x (A.bareMap T k i (A.totalMap E v)) =
          A.totalMap E' (A.strandDot T (Strand.newPos k i) x (A.bareMap T k i v)) := by
  obtain ⟨b, E, b', E', hb, hE, hb', hflat, hE'b, hE', h⟩ := exists_braidLayers T k i σ
  refine ⟨b, E, b', E', hb, hb', hE, Shape.isBraid_of_hasShape T b' hE'b hE', fun hp x v => ?_⟩
  have hdot := A.totalMap_flatBraid_comp_strandDot hflat hE'b hE' (Strand.newPos k i) hp x
  rw [hb', (σ.withPair_spec i).2.1] at hdot
  rw [← LinearMap.comp_apply (A.bareMap T k i), h A]
  exact (LinearMap.congr_fun hdot _).symm

end Lasagna

end
