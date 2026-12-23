/-
A Khovanov class modulo two that multiplication by `x` at a marked point does not kill.
-/
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Diagram.CircleParity
import Canon.Lemmas.Khovanov.MarkedPointModTwo
import Canon.Lemmas.Khovanov.Torsion.PairingWeight
import Canon.Lemmas.LinkPoly.JonesAtOne
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A class modulo two that survives multiplication by `x`

Over the field with two elements the Khovanov complex of a planar diagram is not exact: the sum
over the enhanced states of the parity signs of their numbers of circles is
`± (-2) ^ components`, and it would vanish for an exact complex, as every edge of the cube changes
the number of circles by one.  As `ν X + X ν = 1` modulo two, some class is not killed by the
multiplication `X` by `x` at a given arc.

## Main results

* `KhovanovB.exists_cycle_notMem_range`: the complex modulo two is not exact;
* `KhovanovB.exists_markedClass`: a homogeneous cycle `y` modulo two and a homogeneous weight
  that vanishes on boundaries and is `1` on `X y`.
-/

namespace KhovanovB

open Diagram Finset

variable {D : PD}

/-- The number of circles of a nonzero entry of the differential changes its parity. -/
theorem numCircles_parity_of_incidence_ne_zero {x y : EnhancedState D}
    (h : incidence D x y ≠ 0) :
    decide (D.numCircles y.state % 2 = 1) = !decide (D.numCircles x.state % 2 = 1) := by
  simp only [incidence, cubeIncidence] at h
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hedge : x.state c = false ∧ y.state = Function.update x.state c true := by
    by_contra hn
    apply hc
    unfold edgeIncidence
    rw [if_neg (fun h' => hn ⟨h'.1, h'.2.1⟩), mul_zero]
  have key := PD.IsPlanar.numCircles_update D.isPlanar x.state c
  rw [hedge.1, Bool.not_false, ← hedge.2] at key
  rcases key with key | key <;>
    by_cases hp : D.numCircles x.state % 2 = 1 <;>
      simp [hp] <;> omega

/-- **The Khovanov complex modulo two of a planar diagram is not exact.** -/
theorem exists_cycle_notMem_range (D : PD) :
    ∃ y : EnhancedState D → ZMod 2, differential (ZMod 2) D y = 0 ∧
      y ∉ LinearMap.range (differential (ZMod 2) D) := by
  classical
  by_contra hex
  push Not at hex
  set d := differential (ZMod 2) D with hd
  let par : EnhancedState D → Bool := fun x => decide (D.numCircles x.state % 2 = 1)
  -- extension by zero from the enhanced states of one parity
  let ι : ∀ b : Bool, ({x // par x = b} → ZMod 2) →ₗ[ZMod 2] (EnhancedState D → ZMod 2) :=
    fun b =>
    { toFun := fun f x => if h : par x = b then f ⟨x, h⟩ else 0
      map_add' := fun f g => by funext x; dsimp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun r f => by
        funext x; dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  have hι : ∀ b, Function.Injective (ι b) := by
    intro b f g hfg
    funext x
    simpa [ι, x.2] using congrFun hfg x.1
  have hflip : ∀ b f x, par x = b → d (ι b f) x = 0 := by
    intro b f x hx
    rw [hd, differential_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : par z = b
    · by_cases hinc : incidence D z x = 0
      · simp [hinc]
      · have h1 : par x = !par z := numCircles_parity_of_incidence_ne_zero hinc
        rw [hx, hz] at h1
        cases b <;> simp at h1
    · simp [ι, hz]
  have hsplit : ∀ (b : Bool) (y : EnhancedState D → ZMod 2),
      (∀ x, par x ≠ b → y x = 0) → y = ι b fun x => y x.1 := by
    intro b y hy
    funext x
    by_cases hx : par x = b
    · simp [ι, hx]
    · simp [ι, hx, hy x hx]
  have hker : ∀ b, (LinearMap.ker (d ∘ₗ ι b)).map (ι b) = LinearMap.range (d ∘ₗ ι (!b)) := by
    intro b
    apply le_antisymm
    · rintro _ ⟨f, hf, rfl⟩
      obtain ⟨u, hu⟩ := hex (ι b f) hf
      refine ⟨fun x => u x.1, ?_⟩
      funext x
      by_cases hx : par x = b
      · have h1 : u = (ι (!b) fun x => u x.1) + ι b fun x => u x.1 := by
          funext z
          by_cases hz : par z = b
          · simp [ι, hz]
          · have : par z = !b := by cases b <;> simpa using hz
            simp [ι, this]
        have h2 := congrFun hu x
        rw [h1, map_add, Pi.add_apply, hflip b _ x hx, add_zero] at h2
        exact h2
      · have hx' : par x = !b := by cases b <;> simpa using hx
        show d (ι (!b) _) x = _
        rw [hflip (!b) _ x hx']
        simp [ι, hx]
    · rintro _ ⟨u, rfl⟩
      refine ⟨fun x => d (ι (!b) u) x.1, ?_, ?_⟩
      · show d (ι b fun x => d (ι (!b) u) x.1) = 0
        rw [← hsplit b (d (ι (!b) u)) fun x hx => hflip (!b) u x (by cases b <;> simpa using hx)]
        rw [hd, ← LinearMap.comp_apply, differential_comp_differential (ZMod 2) D.isPlanar,
          LinearMap.zero_apply]
      · exact (hsplit b (d (ι (!b) u)) fun x hx =>
          hflip (!b) u x (by cases b <;> simpa using hx)).symm
  have hdim : ∀ b, Fintype.card {x // par x = b} =
      Module.finrank (ZMod 2) (LinearMap.range (d ∘ₗ ι b)) +
        Module.finrank (ZMod 2) (LinearMap.range (d ∘ₗ ι (!b))) := by
    intro b
    have h := LinearMap.finrank_range_add_finrank_ker (d ∘ₗ ι b)
    rw [Module.finrank_fintype_fun_eq_card] at h
    have e := (Submodule.equivMapOfInjective (ι b) (hι b) (LinearMap.ker (d ∘ₗ ι b))).finrank_eq
    rw [hker] at e
    omega
  have heq : Fintype.card {x // par x = true} = Fintype.card {x // par x = false} := by
    rw [hdim, hdim, Bool.not_true, Bool.not_false, add_comm]
  have hsum : ∑ x : EnhancedState D, (if par x = true then (-1 : ℤ) else 1) = 0 := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, ← Fintype.card_subtype, heq,
      Fintype.card_subtype]
    have : (Finset.univ.filter fun x => ¬ par x = true) =
        Finset.univ.filter fun x => par x = false := by
      ext x; simp
    rw [this]
    simp
  have hval : ∑ x : EnhancedState D, (if par x = true then (-1 : ℤ) else 1) =
      ∑ s : D.State, (-2 : ℤ) ^ D.numCircles s := by
    rw [EnhancedState.sum_eq_sum_sigma]
    refine Finset.sum_congr rfl fun s _ => ?_
    show ∑ _ℓ : D.Circle s → Bool,
        (if decide (D.numCircles s % 2 = 1) = true then (-1 : ℤ) else 1) = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      D.card_circle, nsmul_eq_mul, Nat.cast_pow,
      show (-2 : ℤ) = (-1) * 2 from by norm_num, mul_pow, mul_comm]
    congr 1
    rcases Nat.even_or_odd (D.numCircles s) with he | ho
    · have := Nat.even_iff.1 he
      simp [this, he.neg_one_pow]
    · have := Nat.odd_iff.1 ho
      simp [this, ho.neg_one_pow]
  rw [hval, PD.sum_neg_two_pow_numCircles] at hsum
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)) hsum

/-- Multiplication by `x` on the circle through an arc, on the chains of the Khovanov complex. -/
def xAt (R : Type*) [CommRing R] (D : PD) (p : D.Edge) :
    (EnhancedState D → R) →ₗ[R] (EnhancedState D → R) :=
  markedLift R D p ∘ₗ
    LinearMap.funLeft R R (Subtype.val :
      {x : EnhancedState D // x.label (D.circleOf x.state p) = false} → EnhancedState D)

/-- The coordinates of a chain multiplied by `x` at an arc. -/
theorem xAt_apply (R : Type*) [CommRing R] (p : D.Edge) (f : EnhancedState D → R)
    (y : EnhancedState D) : xAt R D p f y = if y.label (D.circleOf y.state p) then
      f ⟨y.state, Function.update y.label (D.circleOf y.state p) false⟩ else 0 :=
  rfl

/-- Multiplication by `x` at an arc is a chain map. -/
theorem differential_xAt (R : Type*) [CommRing R] (p : D.Edge) (f : EnhancedState D → R) :
    differential R D (xAt R D p f) = xAt R D p (differential R D f) := by
  classical
  let d : ({x : EnhancedState D // x.label (D.circleOf x.state p) = false} → R) →ₗ[R]
      ({x : EnhancedState D // x.label (D.circleOf x.state p) = false} → R) :=
    Matrix.vecMulLinear (Matrix.of fun x y => ((incidence D x.1 y.1 : ℤ) : R))
  have hd : ∀ g y, d g y = ∑ x, g x * ((incidence D x.1 y.1 : ℤ) : R) := fun g y => rfl
  show differential R D (markedLift R D p fun z => f z.1) = _
  rw [differential_markedLift D.isPlanar p d hd, differential_comp_val D.isPlanar p d hd]
  rfl

/-- Multiplication by `x` keeps the height and lowers the degree by two. -/
theorem xAt_mem_bracketPiece (R : Type*) [CommRing R] (p : D.Edge) {i j : ℤ}
    {f : EnhancedState D → R} (hf : f ∈ bracketPiece R D i j) :
    xAt R D p f ∈ bracketPiece R D i (j - 2) := by
  intro y hy
  rw [xAt_apply] at hy
  by_cases hl : y.label (D.circleOf y.state p) = true
  · rw [if_pos hl] at hy
    obtain ⟨h1, h2⟩ := hf _ hy
    refine ⟨h1, ?_⟩
    have h3 := EnhancedState.qDegree_update (D := D) y.state y.label (D.circleOf y.state p)
    have h4 : Function.update y.label (D.circleOf y.state p) true = y.label := by
      rw [← hl, Function.update_eq_self]
    rw [h4, h2] at h3
    exact h3
  · exact absurd (if_neg hl) hy

/-- **A class modulo two that survives multiplication by `x`.**  For every arc `p` of a planar
diagram there are a cycle `y` modulo two of height `i` and degree `j` and a weight of height `i`
and degree `j - 2` that vanishes on all boundaries and is `1` on `X_p y`. -/
theorem exists_markedClass (D : PD) (p : D.Edge) :
    ∃ (i j : ℤ) (y g : EnhancedState D → ZMod 2), y ∈ bracketPiece (ZMod 2) D i j ∧
      g ∈ bracketPiece (ZMod 2) D i (j - 2) ∧ differential (ZMod 2) D y = 0 ∧
        (∀ x, ∑ z, (incidence D x z : ZMod 2) * g z = 0) ∧
          ∑ z, xAt (ZMod 2) D p y z * g z = 1 := by
  classical
  have h2 : (2 : ZMod 2) = 0 := rfl
  set d := differential (ZMod 2) D with hd
  set ν := relabelSum (ZMod 2) D with hν
  set X := xAt (ZMod 2) D p with hX
  have hνd : ∀ f, d (ν f) = ν (d f) := differential_relabelSum h2 D.isPlanar
  have hXd : ∀ f, d (X f) = X (d f) := differential_xAt (ZMod 2) p
  obtain ⟨y0, hy0, hy0r⟩ := exists_cycle_notMem_range D
  obtain ⟨y1, hy1, hy1r⟩ : ∃ y1, d y1 = 0 ∧ X y1 ∉ LinearMap.range d := by
    by_contra hall
    push Not at hall
    apply hy0r
    obtain ⟨u, hu⟩ := hall y0 hy0
    obtain ⟨u', hu'⟩ := hall (ν y0) (by rw [hνd, hy0, map_zero])
    refine ⟨u' + ν u, ?_⟩
    rw [map_add, hνd, hu, hu']
    exact markedLift_relabelSum_add h2 p y0
  obtain ⟨⟨i, j⟩, hij⟩ : ∃ k : ℤ × ℤ, X (bidegreePart k.1 k.2 y1) ∉ LinearMap.range d := by
    by_contra hall
    push Not at hall
    apply hy1r
    have hy : y1 = ∑ k ∈ Finset.univ.image fun x : EnhancedState D => (x.height, x.qDegree),
        bidegreePart k.1 k.2 y1 := by
      funext x
      rw [Finset.sum_apply, Finset.sum_eq_single (x.height, x.qDegree)]
      · simp [bidegreePart]
      · intro b _ hb
        have : ¬ (x.height = b.1 ∧ x.qDegree = b.2) := fun hh => hb (Prod.ext hh.1.symm hh.2.symm)
        simp [bidegreePart, this]
      · intro hh
        exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ x)) hh
    rw [hy, map_sum]
    exact Submodule.sum_mem _ fun k _ => hall k
  simp only at hij
  set y := bidegreePart i j y1 with hy
  have hycyc : d y = 0 := by
    have h := differential_bidegreePart (R := ZMod 2) D.isPlanar (i + 1) j y1
    rw [add_sub_cancel_right, ← hd, hy1] at h
    rw [hy, h]
    funext x
    simp [bidegreePart]
  have hXy : X y ∈ bracketPiece (ZMod 2) D i (j - 2) :=
    xAt_mem_bracketPiece (ZMod 2) p (bidegreePart_mem_bracketPiece i j y1)
  obtain ⟨φ, hφ1, hφ2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hij inferInstance
  refine ⟨i, j, y, bidegreePart i (j - 2) fun z => φ (Pi.single z 1),
    bidegreePart_mem_bracketPiece _ _ _, bidegreePart_mem_bracketPiece _ _ _, hycyc, fun x => ?_,
    ?_⟩
  · have hφd : φ (d (Pi.single x 1)) = 0 :=
      (Submodule.eq_bot_iff _).1 hφ2 _ ⟨_, LinearMap.mem_range_self d _, rfl⟩
    by_cases hx : x.height = i - 1 ∧ x.qDegree = j - 2
    · rw [← hφd, LinearMap.pi_apply_eq_sum_univ φ (d (Pi.single x 1))]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hdz : d (Pi.single x 1) z = (incidence D x z : ZMod 2) := by
        rw [hd, differential_apply, Finset.sum_eq_single x]
        · simp
        · intro w _ hw; simp [hw]
        · simp
      rw [hdz, smul_eq_mul]
      by_cases hinc : incidence D x z = 0
      · simp [hinc]
      · obtain ⟨h1, h2'⟩ := incidence_ne_zero D.isPlanar hinc
        rw [bidegreePart, if_pos ⟨by omega, by omega⟩]
        congr 2
        funext w
        simp [Pi.single_apply, eq_comm]
    · refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hinc : incidence D x z = 0
      · simp [hinc]
      · obtain ⟨h1, h2'⟩ := incidence_ne_zero D.isPlanar hinc
        rw [bidegreePart, if_neg (fun hz => hx ⟨by omega, by omega⟩), mul_zero]
  · have hval : ∑ z, X y z * φ (Pi.single z 1) = φ (X y) := by
      rw [LinearMap.pi_apply_eq_sum_univ φ (X y)]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [smul_eq_mul]
      congr 2
      funext w
      simp [Pi.single_apply, eq_comm]
    refine Eq.trans ?_ ((by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) (φ (X y)) hφ1)
    rw [← hval]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : X y z = 0
    · simp [hz]
    · rw [bidegreePart, if_pos (hXy z hz)]

end KhovanovB
