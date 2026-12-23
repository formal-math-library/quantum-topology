/-
Slabs and insertions of a capped system, and their composites along schedules.
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.System
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.PathMap
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Profile

/-!
# Slabs, insertions and schedules

A slab of a capped system between two regular heights gives a map of link homology; at a regular
height in the cap of a point, a class of the section is inserted by the ball product.  A schedule lists
the points with regular heights at which to insert them, in increasing order, and gives the composite
of the slabs and insertions.

## Main definitions

* `CappedSystem.slab`, `CappedSystem.ins`: the two kinds of steps.
* `CappedSystem.IsSchedule`, `CappedSystem.fold`: schedules and their composites.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo

/-- Two homological degrees that are equal give the same space. -/
def SpaceTheory.castDeg {k : Type} [Field k] (A : SpaceTheory k) {L : SpaceLink} {n m : ℤ}
    (e : n = m) : A.space L n →ₗ[k] A.space L m := e ▸ LinearMap.id

@[simp]
theorem SpaceTheory.castDeg_rfl {k : Type} [Field k] (A : SpaceTheory k) {L : SpaceLink} {n : ℤ}
    (x : A.space L n) : A.castDeg rfl x = x := rfl

namespace CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [DecidableEq ι]
  (X : CappedSystem P ι)

/-- The family `J` lives at the height and is regular there. -/
structure IsLevel (J : Finset ι) (q : P × ℝ) : Prop where
  /-- The family lives there. -/
  mem : q ∈ (X.family J).dom
  /-- The height is regular for it. -/
  isRegular : (X.family J).IsRegular q

/-- The link of a level. -/
def link {J : Finset ι} {q : P × ℝ} (h : X.IsLevel J q) : SpaceLink :=
  LevelFamily.levelLink h.isRegular

theorem isLevelLink_link {J : Finset ι} {q : P × ℝ} (h : X.IsLevel J q) :
    (X.family J).IsLevelLink q (X.link h) :=
  LevelFamily.isLevelLink_levelLink h.isRegular

/-- The link of a section. -/
def sectLink {i : ι} {q : P × ℝ} (h : q ∈ (X.sect i).dom) : SpaceLink :=
  LevelFamily.levelLink (X.sect_regular' i q h)

theorem isLevelLink_sectLink {i : ι} {q : P × ℝ} (h : q ∈ (X.sect i).dom) :
    (X.sect i).IsLevelLink q (X.sectLink h) :=
  LevelFamily.isLevelLink_levelLink (X.sect_regular' i q h)

/-- The straight rested path of heights over a parameter. -/
def slabPath (p : P) (a b : ℝ) (t : ℝ) : P × ℝ := (p, a) + restProfile t • ((p, b) - (p, a))

theorem slabPath_zero (p : P) (a b : ℝ) : slabPath p a b 0 = (p, a) := by
  simp [slabPath, restProfile_of_le (show (0 : ℝ) ≤ 1 / 8 by norm_num)]

theorem slabPath_one (p : P) (a b : ℝ) : slabPath p a b 1 = (p, b) := by
  simp [slabPath, restProfile_of_ge (show (7 / 8 : ℝ) ≤ 1 by norm_num)]

/-- The heights at which a family lives form an interval. -/
theorem mem_dom_of_between {J : Finset ι} {p : P} {a b t : ℝ} (ha : (p, a) ∈ (X.family J).dom)
    (hb : (p, b) ∈ (X.family J).dom) (h₁ : a ≤ t) (h₂ : t ≤ b) : (p, t) ∈ (X.family J).dom := by
  rw [X.dom_family'] at ha hb ⊢
  exact ⟨fun i hi => h₂.trans_lt (hb.1 i hi), fun i hi => (ha.2 i hi).trans_le h₁⟩

theorem isTransversal_slabPath {J : Finset ι} {p : P} {a b : ℝ} (hab : a ≤ b)
    (ha : X.IsLevel J (p, a)) (hb : X.IsLevel J (p, b)) :
    (X.family J).IsTransversal (slabPath p a b) := by
  have hr : ∀ r : ℝ, (p, a) + r • ((p, b) - (p, a)) = (p, a + r * (b - a)) := fun r => by simp
  refine LevelFamily.isTransversal_restPath _ _ (fun r hr' => ?_) ha.isRegular hb.isRegular
    fun r hr' U g hg x hx => ?_
  · rw [hr]
    exact X.mem_dom_of_between ha.mem hb.mem (by nlinarith [hr'.1]) (by nlinarith [hr'.2])
  rw [hr] at hx ⊢
  rcases hab.eq_or_lt with rfl | hlt
  · simp only [sub_self, mul_zero, add_zero] at hx ⊢
    intro y
    obtain ⟨v, hv⟩ := ha.isRegular.2 U g hg x hx y
    exact ⟨(v, 0), by simpa using hv⟩
  · intro y
    have hdom : (p, a + r * (b - a)) ∈ (X.family J).dom :=
      X.mem_dom_of_between ha.mem hb.mem (by nlinarith [hr'.1]) (by nlinarith [hr'.2])
    obtain ⟨v, hv⟩ := X.isSurfaceOver' J p U g hg (x, a + r * (b - a)) hx hdom y
    refine ⟨(v.1, v.2 / (b - a)), ?_⟩
    show fderiv ℝ g _ ((v.2 / (b - a)) • ((p, b) - (p, a)), v.1) = y
    rw [show (v.2 / (b - a)) • ((p, b) - (p, a)) = ((0 : P), v.2) by
      simp [div_mul_cancel₀ _ (sub_pos.2 hlt).ne']]
    exact hv

variable {k : Type} [Field k] (A : SpaceTheory k)

/-- The map of a slab. -/
def slab {J : Finset ι} {p : P} {a b : ℝ} (hab : a ≤ b) (ha : X.IsLevel J (p, a))
    (hb : X.IsLevel J (p, b)) (n : ℤ) : A.space (X.link ha) n →ₗ[k] A.space (X.link hb) n :=
  A.pathMap (X.isTransversal_slabPath hab ha hb)
    (by rw [slabPath_zero]; exact X.isLevelLink_link ha)
    (by rw [slabPath_one]; exact X.isLevelLink_link hb) n

theorem IsLevel.erase [FiniteDimensional ℝ P] {X : CappedSystem P ι} {J : Finset ι} {q : P × ℝ}
    {i : ι} (h : X.IsLevel J q) (hiJ : i ∈ J) (hi : q ∈ (X.sect i).dom) :
    X.IsLevel (J.erase i) q := by
  have hr := (X.isUnion' J i hiJ).isRegular ⟨h.mem, hi⟩ h.isRegular (X.sect_regular' i q hi)
  exact ⟨hr.1, hr⟩

/-- A good height is a level of every family that lives there. -/
theorem isLevel_of_isGood {J : Finset ι} {q : P × ℝ} (h : X.IsGood q)
    (hq : q ∈ (X.family J).dom) : X.IsLevel J q :=
  ⟨hq, h J hq⟩

theorem radius_pos {q : P × ℝ} {i : ι} (hi : q ∈ (X.sect i).dom) : 0 < X.radius i q := by
  rw [X.dom_sect'] at hi
  exact X.radius_pos' i q hi.1 hi.2

/-- A section is split from the link of a level of a set that contains its point. -/
theorem isBallSplit {J : Finset ι} {q : P × ℝ} {i : ι} (hiJ : i ∈ J) (h : X.IsLevel J q)
    (hi : q ∈ (X.sect i).dom) :
    IsBallSplit (X.link h) (X.sectLink hi) (X.centre i q.1) (X.radius i q) := by
  refine ⟨fun x hx => ?_, Set.disjoint_left.2 fun x hx => ?_, X.radius_pos hi⟩
  · rw [(X.isLevelLink_sectLink hi).1] at hx
    exact X.sect_mem_ball' i q hi x hx
  · rw [(X.isLevelLink_link h).1] at hx
    exact X.family_notMem_ball' J i hiJ q h.mem hi x hx

theorem isLevelLink_insert [FiniteDimensional ℝ P] {J : Finset ι} {q : P × ℝ} {i : ι} (hiJ : i ∈ J) (h : X.IsLevel J q)
    (hi : q ∈ (X.sect i).dom) :
    (X.family (J.erase i)).IsLevelLink q
      ((X.link h).insert (X.sectLink hi) (X.isBallSplit hiJ h hi)) :=
  (X.isUnion' J i hiJ).isLevelLink_append ⟨h.mem, hi⟩ h.isRegular (X.sect_regular' i q hi)
    (X.isLevelLink_link h) (X.isLevelLink_sectLink hi) (X.isBallSplit hiJ h hi).disjoint

variable {A} (B : BallProduct A) [FiniteDimensional ℝ P]

/-- Inserting classes of a section. -/
def ins {J : Finset ι} {q : P × ℝ} {i : ι} (hiJ : i ∈ J) (h : X.IsLevel J q)
    (hi : q ∈ (X.sect i).dom) {a b c : ℤ} (e : a + b = c) :
    A.space (X.sectLink hi) b →ₗ[k] A.space (X.link h) a →ₗ[k] A.space (X.link (h.erase hiJ hi)) c :=
  ((B.mul (X.isBallSplit hiJ h hi) e).compr₂
    (A.relabel (h.erase hiJ hi).isRegular (X.isLevelLink_insert hiJ h hi)
      (X.isLevelLink_link (h.erase hiJ hi)) c)).flip

/-- The list `l` of points with the heights `a`, run from the height `t` with the set `J` to the
height `τ`, inserts all of `J` at regular heights of their caps, upwards. -/
def IsSchedule (p : P) (a : ι → ℝ) : Finset ι → ℝ → List ι → ℝ → Prop
  | J, t, [], τ => J = ∅ ∧ t ≤ τ ∧ X.IsLevel J (p, t) ∧ X.IsLevel ∅ (p, τ)
  | J, t, i :: l, τ => i ∈ J ∧ t ≤ a i ∧ X.IsLevel J (p, t) ∧ X.IsLevel J (p, a i) ∧
      (p, a i) ∈ (X.sect i).dom ∧ IsSchedule p a (J.erase i) (a i) l τ

omit [FiniteDimensional ℝ P] in
theorem IsSchedule.start {X : CappedSystem P ι} {p : P} {a : ι → ℝ} :
    ∀ {J : Finset ι} {t : ℝ} {l : List ι} {τ : ℝ}, X.IsSchedule p a J t l τ →
      X.IsLevel J (p, t)
  | _, _, [], _, h => h.2.2.1
  | _, _, _ :: _, _, h => h.2.2.1

omit [FiniteDimensional ℝ P] in
theorem IsSchedule.finish {X : CappedSystem P ι} {p : P} {a : ι → ℝ} :
    ∀ {J : Finset ι} {t : ℝ} {l : List ι} {τ : ℝ}, X.IsSchedule p a J t l τ →
      X.IsLevel ∅ (p, τ)
  | _, _, [], _, h => h.2.2.2
  | _, _, _ :: _, _, h => IsSchedule.finish h.2.2.2.2.2

variable {p : P} {a : ι → ℝ} (ha : ∀ i, (p, a i) ∈ (X.sect i).dom) {d : ι → ℤ}
  (v : ∀ i, A.space (X.sectLink (ha i)) (d i))

/-- The composite of slabs and insertions along a schedule. -/
def fold : ∀ (J : Finset ι) (t : ℝ) (l : List ι) (τ : ℝ) (hs : X.IsSchedule p a J t l τ)
    {n m : ℤ}, n + (l.map d).sum = m →
      A.space (X.link hs.start) n →ₗ[k] A.space (X.link hs.finish) m
  | J, t, [], τ, hs, n, m, e =>
    have hJ : J = ∅ := hs.1
    have hτ : X.IsLevel J (p, τ) := hJ ▸ hs.2.2.2
    (A.pathMap (X.isTransversal_slabPath hs.2.1 hs.2.2.1 hτ)
      (by rw [slabPath_zero]; exact X.isLevelLink_link hs.2.2.1)
      (by rw [slabPath_one]; subst hJ; exact X.isLevelLink_link hs.2.2.2) m) ∘ₗ
      A.castDeg (by simpa using e)
  | J, t, i :: l, τ, hs, n, m, e =>
    fold (J.erase i) (a i) l τ hs.2.2.2.2.2 (n := n + d i) (m := m)
        (by simpa [add_assoc] using e) ∘ₗ
      X.ins B hs.1 hs.2.2.2.1 hs.2.2.2.2.1 rfl (v i) ∘ₗ
      X.slab A hs.2.1 hs.2.2.1 hs.2.2.2.1 n

end CappedSystem

end Lasagna.GlTwo

end
