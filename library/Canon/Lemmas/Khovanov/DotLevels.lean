/-
Dots that are independent on canonical classes of one level are injective above that level.
-/
import Canon.Khovanov.BasepointAction
import Canon.Lemmas.Khovanov.FilteredRankBound
import Canon.Lemmas.Khovanov.MarkedPointModTwo
import Canon.Lemmas.Lee.Canonical
import Canon.Lemmas.Lee.HomologicalGrading
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dots above the level of canonical classes

Let some canonical classes of Lee homology of a planar diagram have filtration level `a` in
homological degree `i`, where `H^{i,a}` has dimension at most one and `H^{i,a+1}` is zero.  If the
colours of these classes at `n` arcs are independent and `H^{i,a+2}` has dimension at most `n`,
then a class of `H^{i,a+2}` killed by multiplication by `x` at all these arcs is zero.

The change of the label at an arc is diagonal on canonical classes, and its part from the degree
`a + 2` to the degree `a` is multiplication by `x`.

## Main results

* `KhovanovB.leeFlip_mem_atLeast`, `KhovanovB.lead_leeFlip`: the leading part of the change of a
  label.
* `KhovanovB.exists_differential_eq_of_basepointMap`: the statement over the rationals.
* `KhovanovB.exists_differential_eq_of_basepointMap_of_charZero`: the same cycles over a field of
  characteristic zero, with the hypotheses over the rationals.
-/

namespace KhovanovB

open Diagram FilteredRank EulerPoincare Module

variable {D : PD}

/-- The rational chains of height `k` and degree `N` of the bracket. -/
abbrev levelPiece (D : PD) (k N : ℤ) : Submodule ℚ (EnhancedState D → ℚ) :=
  piece (fun x : EnhancedState D => x.height) (fun x => x.qDegree) ℚ k N

/-- The rational chains of height `k` in the degrees from `N` on. -/
abbrev levelAtLeast (D : PD) (k N : ℤ) : Submodule ℚ (EnhancedState D → ℚ) :=
  atLeast (fun x : EnhancedState D => x.height) (fun x => x.qDegree) ℚ k N

/-- The rational classes of height `k` and degree `N` of the bracket, as quotients of cycles. -/
abbrev LevelClasses (D : PD) (k N : ℤ) : Type :=
  cycles (differential ℚ D) (levelPiece D k N) ⧸
    boundaries (differential ℚ D) (levelPiece D k N) (levelPiece D (k - 1) N)

/-- The part of a rational chain in the degree `N`. -/
abbrev levelLead (D : PD) (N : ℤ) :
    (EnhancedState D → ℚ) →ₗ[ℚ] (EnhancedState D → ℚ) :=
  lead (fun x : EnhancedState D => x.qDegree) ℚ N

/-- The degree of an enhanced state with the label at an arc changed. -/
theorem qDegree_flip_eq (e : D.Edge) (x : EnhancedState D) :
    (x.flip e).qDegree =
      x.qDegree + if x.label (D.circleOf x.state e) = true then 2 else -2 := by
  obtain ⟨s, ℓ⟩ := x
  have h := EnhancedState.qDegree_update D s ℓ (D.circleOf s e)
  cases hl : ℓ (D.circleOf s e)
  · have he : Function.update ℓ (D.circleOf s e) false = ℓ := by
      rw [← hl, Function.update_eq_self]
    rw [he] at h
    simp only [EnhancedState.flip, hl, Bool.not_false, Bool.false_eq_true, if_false]
    omega
  · have he : Function.update ℓ (D.circleOf s e) true = ℓ := by
      rw [← hl, Function.update_eq_self]
    rw [he] at h
    simp only [EnhancedState.flip, hl, Bool.not_true, if_true]
    omega

/-- Changing a label lowers the degrees by at most two. -/
theorem leeFlip_mem_atLeast (e : D.Edge) {k N : ℤ} {f : EnhancedState D → ℚ}
    (hf : f ∈ levelAtLeast D k (N + 2)) : leeFlip e f ∈ levelAtLeast D k N := by
  intro y hy
  rw [leeFlip_apply] at hy
  obtain ⟨h1, h2⟩ := hf _ hy
  refine ⟨h1, ?_⟩
  simp only [qDegree_flip_eq] at h2 ⊢
  split_ifs at h2 <;> omega

/-- The part of a changed label two degrees down is multiplication by `x`. -/
theorem lead_leeFlip (e : D.Edge) {k N : ℤ} {f : EnhancedState D → ℚ}
    (hf : f ∈ levelAtLeast D k (N + 2)) :
    levelLead D N (leeFlip e f) = basepointMap ℚ D e (levelLead D (N + 2) f) := by
  funext y
  have hd := qDegree_flip_eq e y
  rw [lead_apply, basepointMap_apply, leeFlip_apply]
  by_cases hl : y.label (D.circleOf y.state e) = true
  · have he : y.flip e = ⟨y.state, Function.update y.label (D.circleOf y.state e) false⟩ := by
      simp [EnhancedState.flip, hl]
    rw [if_pos hl] at hd ⊢
    rw [← he, lead_apply]
    exact if_congr (by omega) rfl rfl
  · rw [if_neg hl] at hd ⊢
    split_ifs with hy
    · by_contra h0
      have h2 := (hf _ h0).2
      simp only at h2
      omega
    · rfl

/-- Multiplication by `x` lowers the degree by two. -/
theorem basepointMap_mem_piece (e : D.Edge) {k N : ℤ} {f : EnhancedState D → ℚ}
    (hf : f ∈ levelPiece D k (N + 2)) : basepointMap ℚ D e f ∈ levelPiece D k N := by
  have hat : f ∈ levelAtLeast D k (N + 2) := fun x hx => ⟨(hf x hx).1, (hf x hx).2.ge⟩
  rw [← lead_of_mem_piece _ _ hf, ← lead_leeFlip e hat]
  intro x hx
  rw [lead_apply] at hx
  by_cases hq : x.qDegree = N
  · rw [if_pos hq] at hx
    exact ⟨(leeFlip_mem_atLeast e hat x hx).1, hq⟩
  · exact absurd (if_neg hq) hx

/-- The part in the lowest degree of a cycle of Lee's differential, as a class. -/
noncomputable def leadClass (hD : D.IsPlanar) (k N : ℤ) :
    cycles (leeDifferential D) (levelAtLeast D k N) →ₗ[ℚ] LevelClasses D k N :=
  (Submodule.mkQ _).comp ((levelLead D N).restrict fun f hf => by
    refine ⟨?_, fun x hx => ?_⟩
    · show differential ℚ D (levelLead D N f) = 0
      rw [← (leeDifferential_mem_atLeast_and_lead hD k N hf.2).2, LinearMap.mem_ker.1 hf.1,
        map_zero]
    · rw [lead_apply] at hx
      by_cases hq : x.qDegree = N
      · rw [if_pos hq] at hx
        exact ⟨(hf.2 x hx).1, hq⟩
      · exact absurd (if_neg hq) hx)

theorem exists_sub_of_leadClass_eq_zero (hD : D.IsPlanar) {k N : ℤ}
    (f : cycles (leeDifferential D) (levelAtLeast D k N)) (hf : leadClass hD k N f = 0) :
    ∃ u, (f : EnhancedState D → ℚ) - leeDifferential D u ∈
      cycles (leeDifferential D) (levelAtLeast D k (N + 1)) := by
  obtain ⟨u, hu, hu'⟩ := Submodule.mem_map.1
    (Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 hf))
  exact ⟨u, sub_mem_cycles_atLeast_succ
    (fun k n f hf => (leeDifferential_mem_atLeast_and_lead hD k n hf).1)
    (fun k n f hf => (leeDifferential_mem_atLeast_and_lead hD k n hf).2)
    (leeDifferential_leeDifferential_of_isPlanar hD) f.2 hu hu'⟩

/-- A functional on `ℚ ^ n` is given by its values at the unit vectors. -/
theorem linearMap_apply_eq_sum {n : ℕ} (l : (Fin n → ℚ) →ₗ[ℚ] ℚ) (v : Fin n → ℚ) :
    l v = ∑ j, l (Pi.single j 1) * v j := by
  conv_lhs => rw [pi_eq_sum_univ v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  congr 2
  funext i
  simp [Pi.single_apply, eq_comm]

/-- **Dots independent on canonical classes of level `a` are injective in degree `a + 2`.** -/
theorem exists_differential_eq_of_basepointMap (hD : D.IsPlanar) (o : D.Orientation) {i a : ℤ}
    {n : ℕ} (e : Fin n → D.Edge)
    (h0 : finrank ℚ (homology ℚ D o i a) ≤ 1)
    (h1 : finrank ℚ (homology ℚ D o i (a + 1)) = 0)
    (h2 : finrank ℚ (homology ℚ D o i (a + 2)) ≤ n)
    (S : Set {x : EnhancedState D // x.IsAlternating})
    (hS : ∀ x ∈ S, leeCanonical hD x ∈ leeHomologyDegree D o i ⊓ leeFiltration D o a)
    (hS' : ∀ x ∈ S, leeCanonical hD x ∉ leeFiltration D o (a + 1))
    (hind : ∀ c : Fin n → ℚ, (∀ x ∈ S, ∀ y ∈ S,
        ∑ j, c j * LeeCube.sg (x.1.label (D.circleOf x.1.state (e j))) =
          ∑ j, c j * LeeCube.sg (y.1.label (D.circleOf y.1.state (e j)))) → c = 0)
    {k N : ℤ} (hk : k = i + ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))
    (hN : N = a + (-((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) +
      2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)))
    {z : EnhancedState D → ℚ} (hz : z ∈ bracketPiece ℚ D k (N + 2))
    (hdz : differential ℚ D z = 0)
    (hx : ∀ j, ∃ u ∈ bracketPiece ℚ D (k - 1) N,
      differential ℚ D u = basepointMap ℚ D (e j) z) :
    ∃ u ∈ bracketPiece ℚ D (k - 1) (N + 2), differential ℚ D u = z := by
  classical
  have hQ : ∀ b,
      finrank ℚ (homology ℚ D o i b) = finrank ℚ (LevelClasses D k (N + (b - a))) := by
    intro b
    rw [finrank_homology, ← hk,
      show N + (b - a) = b + (-((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) +
        2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) by omega]
    rfl
  rw [hQ, sub_self, add_zero] at h0
  rw [hQ, add_sub_cancel_left] at h1 h2
  suffices hcl : (Submodule.Quotient.mk ⟨z, LinearMap.mem_ker.2 hdz,
      hz⟩ : LevelClasses D k (N + 2)) = 0 by
    obtain ⟨u, hu, hu'⟩ := Submodule.mem_map.1
      (Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 hcl))
    exact ⟨u, hu, hu'⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (LevelClasses D k (N + 2)) := finrank_zero_iff.1 (Nat.le_zero.1 h2)
    exact Subsingleton.elim _ _
  obtain ⟨x₁, hx₁⟩ : S.Nonempty := by
    by_contra hne
    have := congrFun (hind (fun _ => 1) fun x hx' => absurd ⟨x, hx'⟩ hne) ⟨0, hn⟩
    simp at this
  let Z : ℤ → Submodule ℚ (EnhancedState D → ℚ) := fun M =>
    cycles (leeDifferential D) (levelAtLeast D k M)
  let cls : (M : ℤ) → Z M →ₗ[ℚ] LeeHomology D := fun M =>
    (Submodule.mkQ _).comp (Submodule.inclusion inf_le_left)
  have hcls : ∀ (M : ℤ) (f : Z M), cls M f ∈ leeFiltration D o (a + (M - N)) := fun M f =>
    Submodule.mem_map.2 ⟨Submodule.inclusion inf_le_left f,
      (mem_qFiltration_iff D o _ _).2 fun x hx' => by
        have h := (f.2.2 x hx').2
        simp only at h
        omega, rfl⟩
  have hcls0 : ∀ f : Z N, cls N f ∈ leeFiltration D o a := fun f => by
    simpa using hcls N f
  have hclseq : ∀ (M M' : ℤ) (f : Z M) (g : Z M') (u : EnhancedState D → ℚ),
      (f : EnhancedState D → ℚ) - g = leeDifferential D u → cls M f = cls M' g :=
    fun M M' f g u hu => (Submodule.Quotient.eq (leeBoundaries D)).2
      (Submodule.mem_comap.2 ⟨u, hu.symm⟩)
  -- a representative of each canonical class
  have hrep : ∀ x ∈ S, ∃ f : Z N, cls N f = leeCanonical hD x := by
    intro x hx'
    obtain ⟨hxd, hxf⟩ := hS x hx'
    obtain ⟨w, hw, hw'⟩ := Submodule.mem_map.1 hxf
    have hwq : ∀ y, (w : EnhancedState D → ℚ) y ≠ 0 → a ≤ y.qDegree
        + ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ)
        - 2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) :=
      (mem_qFiltration_iff D o a _).1 hw
    refine ⟨⟨heightPartKer D k w, (heightPartKer D k w).2, fun y hy => ?_⟩, ?_⟩
    · have hy' : heightPart D k (w : EnhancedState D → ℚ) y ≠ 0 := hy
      rw [heightPart_apply] at hy'
      by_cases hh : y.height = k
      · rw [if_pos hh] at hy'
        have := hwq y hy'
        exact ⟨hh, by dsimp only; omega⟩
      · exact absurd (if_neg hh) hy'
    · have hp := leeHomologyPart_of_mem o hxd
      rw [← hk, ← hw', Submodule.mkQ_apply, leeHomologyPart_mk] at hp
      exact hp.trans hw'
  -- a class of zero leading part
  have hstep : ∀ f : Z N, leadClass hD k N f = 0 →
      ∃ g : Z (N + 2), ∃ u, (f : EnhancedState D → ℚ) - (g : EnhancedState D → ℚ) =
        leeDifferential D u := by
    intro f hf
    obtain ⟨u, hu⟩ := exists_sub_of_leadClass_eq_zero hD f hf
    have : Subsingleton (LevelClasses D k (N + 1)) := finrank_zero_iff.1 h1
    obtain ⟨v, hv⟩ := exists_sub_of_leadClass_eq_zero hD ⟨_, hu⟩ (Subsingleton.elim _ _)
    rw [show N + 1 + 1 = N + 2 by ring] at hv
    exact ⟨⟨_, hv⟩, u + v, by rw [map_add]; dsimp only; abel⟩
  have hup1 : ∀ f : Z N, leadClass hD k N f = 0 → cls N f ∈ leeFiltration D o (a + 1) := by
    intro f hf
    obtain ⟨u, hu⟩ := exists_sub_of_leadClass_eq_zero hD f hf
    have h := hcls (N + 1) ⟨_, hu⟩
    rw [add_sub_cancel_left] at h
    exact (hclseq N (N + 1) f ⟨_, hu⟩ u (sub_sub_cancel _ _)).symm ▸ h
  -- the group in degree `a` is a line
  have hQ1 : finrank ℚ (LevelClasses D k N) = 1 := by
    refine le_antisymm h0 (Nat.one_le_iff_ne_zero.2 fun h => ?_)
    have : Subsingleton (LevelClasses D k N) := finrank_zero_iff.1 h
    obtain ⟨f, hf⟩ := hrep x₁ hx₁
    exact hS' x₁ hx₁ (hf ▸ hup1 f (Subsingleton.elim _ _))
  obtain ⟨κ⟩ : Nonempty (LevelClasses D k N ≃ₗ[ℚ] ℚ) :=
    ⟨LinearEquiv.ofFinrankEq _ _ (by rw [hQ1, finrank_self])⟩
  let Λ : Z N →ₗ[ℚ] ℚ := κ.toLinearMap.comp (leadClass hD k N)
  have hΛ : ∀ f, Λ f = 0 → leadClass hD k N f = 0 := fun f hf => κ.map_eq_zero_iff.1 hf
  -- multiplication by `x` at the arcs
  let X : Fin n → (LevelClasses D k (N + 2) →ₗ[ℚ] LevelClasses D k N) := fun j =>
    Submodule.mapQ _ _ ((basepointMap ℚ D (e j)).restrict fun f hf =>
      (⟨basepointMap_mem_ker ℚ D _ hf.1, basepointMap_mem_piece _ hf.2⟩ :
        _ ∈ cycles (differential ℚ D) (levelPiece D k N))) <| by
      rintro ⟨f, hf⟩ hb
      obtain ⟨u, hu, hu'⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hb)
      exact Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨basepointMap ℚ D (e j) u,
        basepointMap_mem_piece _ hu, (differential_basepointMap ℚ D _ u).trans
          (congrArg (basepointMap ℚ D (e j)) hu')⟩)
  let Φ : LevelClasses D k (N + 2) →ₗ[ℚ] Fin n → ℚ :=
    LinearMap.pi fun j => κ.toLinearMap.comp (X j)
  let fl : Fin n → (Z (N + 2) →ₗ[ℚ] Z N) := fun j => (leeFlip (e j)).restrict fun f hf =>
    (⟨LinearMap.mem_ker.2 (by
        rw [← LinearMap.comp_apply, ← leeFlip_comp_leeDifferential hD, LinearMap.comp_apply,
          LinearMap.mem_ker.1 hf.1, map_zero]),
      leeFlip_mem_atLeast _ hf.2⟩ : _ ∈ Z N)
  have hfl : ∀ j g, Φ (leadClass hD k (N + 2) g) j = Λ (fl j g) := fun j g =>
    congrArg κ (congrArg Submodule.Quotient.mk (Subtype.ext (lead_leeFlip (e j) g.2.2).symm))
  have hsurj : LinearMap.range (Φ.comp (leadClass hD k (N + 2))) = ⊤ := by
    by_contra hne
    obtain ⟨l, hl0, hl⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have hc := hind (fun j => l (Pi.single j 1)) fun x hx' y hy' => ?_
    · exact hl0 (LinearMap.ext fun v => by
        rw [linearMap_apply_eq_sum l v]
        simp [show ∀ j, l (Pi.single j 1) = 0 from congrFun hc])
    set c : Fin n → ℚ := fun j => l (Pi.single j 1)
    obtain ⟨fx, hfx⟩ := hrep x hx'
    obtain ⟨fy, hfy⟩ := hrep y hy'
    have hΛx : Λ fx ≠ 0 := fun h => hS' x hx' (hfx ▸ hup1 fx (hΛ _ h))
    obtain ⟨g, u, hgu⟩ := hstep (Λ fy • fx - Λ fx • fy) <| hΛ _ <| by
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    have hclass : cls (N + 2) g = Λ fy • leeCanonical hD x - Λ fx • leeCanonical hD y := by
      rw [← hfx, ← hfy, ← map_smul, ← map_smul, ← map_sub]
      exact (hclseq N (N + 2) _ g u hgu).symm
    have hzero : Λ (∑ j, c j • fl j g) = 0 := by
      simp only [map_sum, map_smul, smul_eq_mul, ← hfl]
      rw [← linearMap_apply_eq_sum l]
      exact LinearMap.mem_ker.1 (hl (LinearMap.mem_range_self _ g))
    have hsum := hup1 _ (hΛ _ hzero)
    have hflip : ∀ j, cls N (fl j g) = leeFlipH hD (e j) (cls (N + 2) g) := fun j => rfl
    simp only [map_sum, map_smul, hflip, hclass, map_sub, leeFlipH_leeCanonical] at hsum
    set σx := ∑ j, c j * LeeCube.sg (x.1.label (D.circleOf x.1.state (e j)))
    set σy := ∑ j, c j * LeeCube.sg (y.1.label (D.circleOf y.1.state (e j)))
    have hg1 : cls (N + 2) g ∈ leeFiltration D o (a + 1) := by
      refine Submodule.mem_map.2 ⟨Submodule.inclusion inf_le_left g,
        (mem_qFiltration_iff D o _ _).2 fun w hw => ?_, rfl⟩
      have h := (g.2.2 w hw).2
      simp only at h
      omega
    rw [hclass] at hg1
    have hfin : (Λ fx * (σx - σy)) • leeCanonical hD y ∈ leeFiltration D o (a + 1) := by
      convert sub_mem hsum (Submodule.smul_mem _ σx hg1) using 1
      have hσ : ∀ (t : ℚ) (w : {x : EnhancedState D // x.IsAlternating}),
          ∑ j, c j •
              (t • (LeeCube.sg (w.1.label (D.circleOf w.1.state (e j))) • leeCanonical hD w))
            = (t * ∑ j, c j * LeeCube.sg (w.1.label (D.circleOf w.1.state (e j)))) •
              leeCanonical hD w := fun t w => by
        simp only [smul_smul, Finset.mul_sum, Finset.sum_smul, mul_left_comm (c _)]
      simp only [smul_sub, Finset.sum_sub_distrib, hσ]
      simp only [← smul_sub]
      module
    by_contra hne'
    exact hS' y hy' ((Submodule.smul_mem_iff _ (mul_ne_zero hΛx (sub_ne_zero.2 hne'))).1 hfin)
  have hΦs : LinearMap.range Φ = ⊤ :=
    top_le_iff.1 (hsurj ▸ LinearMap.range_comp_le_range _ _)
  have hrk := Φ.finrank_range_add_finrank_ker
  rw [hΦs, finrank_top, finrank_fin_fun] at hrk
  have hker : LinearMap.ker Φ = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  refine (LinearMap.ker_eq_bot'.1 hker) _ (funext fun j => ?_)
  obtain ⟨u, hu, hu'⟩ := hx j
  exact κ.map_eq_zero_iff.2 ((Submodule.Quotient.mk_eq_zero _).2
    (Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨u, hu, hu'⟩)))

/-- **The same over a field of characteristic zero**, the dimensions being those over the
rationals. -/
theorem exists_differential_eq_of_basepointMap_of_charZero (K : Type*) [Field K] [CharZero K]
    (hD : D.IsPlanar) (o : D.Orientation) {i a : ℤ} {n : ℕ} (e : Fin n → D.Edge)
    (h0 : finrank ℚ (homology ℚ D o i a) ≤ 1)
    (h1 : finrank ℚ (homology ℚ D o i (a + 1)) = 0)
    (h2 : finrank ℚ (homology ℚ D o i (a + 2)) ≤ n)
    (S : Set {x : EnhancedState D // x.IsAlternating})
    (hS : ∀ x ∈ S, leeCanonical hD x ∈ leeHomologyDegree D o i ⊓ leeFiltration D o a)
    (hS' : ∀ x ∈ S, leeCanonical hD x ∉ leeFiltration D o (a + 1))
    (hind : ∀ c : Fin n → ℚ, (∀ x ∈ S, ∀ y ∈ S,
        ∑ j, c j * LeeCube.sg (x.1.label (D.circleOf x.1.state (e j))) =
          ∑ j, c j * LeeCube.sg (y.1.label (D.circleOf y.1.state (e j)))) → c = 0)
    {k N : ℤ} (hk : k = i + ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))
    (hN : N = a + (-((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) +
      2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)))
    {z : EnhancedState D → K} (hz : z ∈ bracketPiece K D k (N + 2))
    (hdz : differential K D z = 0)
    (hx : ∀ j, ∃ u ∈ bracketPiece K D (k - 1) N,
      differential K D u = basepointMap K D (e j) z) :
    ∃ u ∈ bracketPiece K D (k - 1) (N + 2), differential K D u = z := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ K
  have hnat : ∀ (π : K →ₗ[ℚ] ℚ) (f : EnhancedState D → K),
      differential ℚ D (fun x => π (f x)) = fun y => π (differential K D f y) := by
    intro π f
    funext y
    rw [differential_apply, differential_apply, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_comm (f x), ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
  have hmem : ∀ (π : K →ₗ[ℚ] ℚ) {p q : ℤ} {f : EnhancedState D → K},
      f ∈ bracketPiece K D p q → (fun x => π (f x)) ∈ bracketPiece ℚ D p q :=
    fun π _ _ f hf x hx' => hf x fun h => hx' (by simp [h])
  have hcoord : ∀ l, ∃ u ∈ bracketPiece ℚ D (k - 1) (N + 2),
      differential ℚ D u = fun x => b.coord l (z x) := by
    refine fun l => exists_differential_eq_of_basepointMap hD o e h0 h1 h2 S hS hS' hind hk hN
      (hmem _ hz) ?_ fun j => ?_
    · rw [hnat, hdz]
      funext y
      exact map_zero _
    · obtain ⟨u, hu, hu'⟩ := hx j
      refine ⟨fun x => b.coord l (u x), hmem _ hu, ?_⟩
      rw [hnat, hu']
      funext y
      rw [basepointMap_apply, basepointMap_apply, apply_ite (b.coord l), map_zero]
  choose u hu hu' using hcoord
  let T := Finset.univ.biUnion fun x => (b.repr (z x)).support
  refine ⟨∑ l ∈ T, fun x => u l x • b l,
    Submodule.sum_mem _ fun l _ x hx' => hu l x fun h =>
    hx' (by simp [h]), funext fun y => ?_⟩
  have hterm : ∀ l, differential K D (fun x => u l x • b l) y = b.coord l (z y) • b l := by
    intro l
    rw [← congrFun (hu' l) y, differential_apply, differential_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_intCast]
    ring
  rw [map_sum, Finset.sum_apply, Finset.sum_congr rfl fun l _ => hterm l]
  conv_rhs => rw [← b.linearCombination_repr (z y), Finsupp.linearCombination_apply]
  have hsub : (b.repr (z y)).support ⊆ T := fun l hl =>
    Finset.mem_biUnion.2 ⟨y, Finset.mem_univ _, hl⟩
  exact (Finsupp.sum_of_support_subset (b.repr (z y)) hsub (fun l q => q • b l) fun l _ =>
    zero_smul ℚ (b l)).symm

end KhovanovB
