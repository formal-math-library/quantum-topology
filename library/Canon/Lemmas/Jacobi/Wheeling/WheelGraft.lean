import Canon.Lemmas.Jacobi.Wheeling.GraftLaws
import Canon.Lemmas.Jacobi.Wheeling.Palette
import Canon.Lemmas.Jacobi.Wheeling.MarkOne
import Canon.Lemmas.Jacobi.Wheeling.StrutFuse

/-!
# Grafting rooted trees into wheels

The operator calculus behind the two facts about wheels with legs of two colours that the proof of
the wheeling theorem uses: grafting a comb into a wheel acts on the word of the wheel by a
tangential derivation, and the divergence of a comb is a sum of wheels.

Everything takes place in one space of Jacobi diagrams with the colours of a
`Jacobi.TangleSpace.Palette`. A wheel is the closure of a rim, and the rim of a word is built from
the seed by attaching teeth at its open end (`Jacobi.TangleSpace.rim`). A rooted element `T`
*realizes* a noncommutative polynomial `g` (`Jacobi.TangleSpace.Realizes`) when grafting `T` at
the open end of a rim acts as minus `g`, and marking one leg of `T` gives the rims of the right
quotients of `g` by the variables. The rooted struts realize the variables, and the bracket with
a variable realizes the commutator, so the combs realize the iterated commutators.

## Main results

* `Jacobi.TangleSpace.graftAt_a_wheel`: the graft of an element that realizes `g` into the wheel
  of `b`, at the colour of the variable `j`, is minus the wheel of `d b`, where `d` is the
  derivation with `d x_j = x_j * g - g * x_j` that kills the other variable.
* `Jacobi.TangleSpace.fuseSum_a_of_realizes`: the sum of all mergings of the root of such an
  element into its legs of the colour of `x_j` is minus the wheel of `x_j * q j`, where
  `g = ∑ j, q j * x_j`.

The inputs are the laws of the sums of all mergings: they commute at disjoint colours, satisfy
the Jacobi identity, and are natural for the recolouring of legs and for the marking of one leg.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k]


/-- Every noncommutative polynomial is a constant plus a sum of multiples of the variables on
the right. -/
theorem _root_.FreeAlgebra.exists_eq_algebraMap_add_sum_mul_ι {X : Type*} [Fintype X]
    [DecidableEq X] (b : FreeAlgebra k X) :
    ∃ (c : k) (q : X → FreeAlgebra k X),
      b = algebraMap k (FreeAlgebra k X) c + ∑ i, q i * FreeAlgebra.ι k i := by
  induction b using FreeAlgebra.induction with
  | grade0 c => exact ⟨c, 0, by simp⟩
  | grade1 i => exact ⟨0, fun j => if j = i then 1 else 0, by simp [ite_mul]⟩
  | mul a b ha hb =>
    obtain ⟨ca, qa, ha⟩ := ha
    obtain ⟨cb, qb, hb⟩ := hb
    refine ⟨ca * cb, fun i => cb • qa i + a * qb i, ?_⟩
    have e : a * algebraMap k (FreeAlgebra k X) cb
        = algebraMap k (FreeAlgebra k X) (ca * cb) + ∑ i, (cb • qa i) * FreeAlgebra.ι k i := by
      rw [← Algebra.commutes, ← Algebra.smul_def]
      conv_lhs => rw [ha]
      rw [smul_add, Finset.smul_sum, Algebra.smul_def cb (algebraMap k (FreeAlgebra k X) ca),
        ← map_mul, mul_comm cb ca]
      simp only [smul_mul_assoc]
    conv_lhs => rw [hb]
    rw [mul_add, Finset.mul_sum, e]
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc]
    rw [add_assoc]
  | add a b ha hb =>
    obtain ⟨ca, qa, ha⟩ := ha
    obtain ⟨cb, qb, hb⟩ := hb
    refine ⟨ca + cb, fun i => qa i + qb i, ?_⟩
    conv_lhs => rw [ha, hb]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    abel

variable {S : Type} {κ : S → SiteKind}
  [hκ : Fact (∀ t, κ t = SiteKind.interval ∨ κ t = SiteKind.asterisk)] (p : Palette κ)

/-- The span of the classes of the diagrams without legs on the strands that have `ir` legs of
the colour `r`, `ie` of the colour `e`, `iρ` of the colour `ρ` and `it` of the colour `t`. -/
def Prof (ir ie iρ it : ℕ) : Submodule k (TangleSpace k κ) :=
  legSpan κ (fun n => n p.r = ir ∧ n p.e = ie ∧ n p.ρ = iρ ∧ n p.t = it ∧
    ∀ s, κ s = SiteKind.interval → n s = 0)

/-- The numbers of legs of the four auxiliary colours add up in a product. -/
theorem prof_mul {i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : ℕ} {x y : TangleSpace k κ}
    (hx : x ∈ Prof p i₁ i₂ i₃ i₄) (hy : y ∈ Prof p j₁ j₂ j₃ j₄) :
    x * y ∈ Prof p (i₁ + j₁) (i₂ + j₂) (i₃ + j₃) (i₄ + j₄) :=
  mul_mem_legSpan hx hy fun m n hm hn =>
    ⟨by rw [Pi.add_apply, hm.1, hn.1], by rw [Pi.add_apply, hm.2.1, hn.2.1],
      by rw [Pi.add_apply, hm.2.2.1, hn.2.2.1], by rw [Pi.add_apply, hm.2.2.2.1, hn.2.2.2.1],
      fun s hs => by rw [Pi.add_apply, hm.2.2.2.2 s hs, hn.2.2.2.2 s hs]⟩

/-- The elements without legs on the strands are central. -/
theorem prof_comm {i₁ i₂ i₃ i₄ : ℕ} {x : TangleSpace k κ} (hx : x ∈ Prof p i₁ i₂ i₃ i₄)
    (y : TangleSpace k κ) : x * y = y * x :=
  mul_comm_of_mem_freeLegged (mem_freeLegged_of_mem_legSpan hx fun _ hn => hn.2.2.2.2) y

/-- The sum of all mergings of the legs of a colour `q` maps a span with given numbers of legs of
the auxiliary colours into the span with the numbers that result from the loss of one leg of
colour `q`. -/
theorem prof_fuse {s q : S} (hs : κ s = SiteKind.asterisk) (hq : κ q = SiteKind.asterisk)
    {i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : ℕ} {x : TangleSpace k κ} (hx : x ∈ Prof p i₁ i₂ i₃ i₄)
    (h : ∀ n m : S → ℕ, m q + 1 = n q → (∀ c, c ≠ q → m c = n c) → n p.r = i₁ → n p.e = i₂ →
      n p.ρ = i₃ → n p.t = i₄ → m p.r = j₁ ∧ m p.e = j₂ ∧ m p.ρ = j₃ ∧ m p.t = j₄) :
    fuseSum κ s q hs hq x ∈ Prof p j₁ j₂ j₃ j₄ :=
  fuseSum_mem_legSpan hs hq hx fun n m hn h1 h2 => by
    obtain ⟨e1, e2, e3, e4⟩ := h n m h1 h2 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1
    refine ⟨e1, e2, e3, e4, fun s' hs' => ?_⟩
    rw [h2 s' (fun h => by rw [h, hq] at hs'; cases hs')]
    exact hn.2.2.2.2 s' hs'

/-- Merging a root lowers the number of roots by one. -/
theorem prof_fuse_r {s : S} (hs : κ s = SiteKind.asterisk) {ir ie iρ it : ℕ}
    {x : TangleSpace k κ} (hx : x ∈ Prof p (ir + 1) ie iρ it) :
    fuseSum κ s p.r hs p.hr x ∈ Prof p ir ie iρ it :=
  prof_fuse p hs p.hr hx fun n m h1 h2 e1 e2 e3 e4 =>
    ⟨by omega, by rw [h2 _ p.e_ne_r, e2], by rw [h2 _ p.ρ_ne_r, e3], by rw [h2 _ p.t_ne_r, e4]⟩

/-- Merging a leg of colour `ρ` lowers the number of legs of colour `ρ` by one. -/
theorem prof_fuse_ρ {s : S} (hs : κ s = SiteKind.asterisk) {ir ie iρ it : ℕ}
    {x : TangleSpace k κ} (hx : x ∈ Prof p ir ie (iρ + 1) it) :
    fuseSum κ s p.ρ hs p.hρ x ∈ Prof p ir ie iρ it :=
  prof_fuse p hs p.hρ hx fun n m h1 h2 e1 e2 e3 e4 =>
    ⟨by rw [h2 _ p.ρ_ne_r.symm, e1], by rw [h2 _ p.e_ne_ρ, e2], by omega,
      by rw [h2 _ p.ρ_ne_t.symm, e4]⟩

/-- Merging a leg of colour `t` lowers the number of legs of colour `t` by one. -/
theorem prof_fuse_t {s : S} (hs : κ s = SiteKind.asterisk) {ir ie iρ it : ℕ}
    {x : TangleSpace k κ} (hx : x ∈ Prof p ir ie iρ (it + 1)) :
    fuseSum κ s p.t hs p.ht x ∈ Prof p ir ie iρ it :=
  prof_fuse p hs p.ht hx fun n m h1 h2 e1 e2 e3 e4 =>
    ⟨by rw [h2 _ p.t_ne_r.symm, e1], by rw [h2 _ p.e_ne_t, e2], by rw [h2 _ p.ρ_ne_t, e3],
      by omega⟩

variable [DecidableEq S]

/-- A tooth has one leg of colour `t` and no other leg of an auxiliary colour. -/
theorem tooth_mem (j : Fin 2) : tooth (k := k) p j ∈ Prof p 0 0 0 1 :=
  of_struts_mem_legSpan _ 1 ⟨by simp [p.t_ne_r.symm, (p.a_ne_r j).symm],
    by simp [p.e_ne_t, (p.a_ne_e j).symm], by simp [p.ρ_ne_t, (p.a_ne_ρ j).symm], by simp,
    fun s hs => by
      have h1 : s ≠ p.t := fun h => by rw [h, p.ht] at hs; cases hs
      have h2 : s ≠ p.a j := fun h => by rw [h, p.ha j] at hs; cases hs
      simp [h1, h2]⟩

/-- The seed has one leg of colour `e`, one of colour `ρ`, and no other leg of an auxiliary
colour. -/
theorem seed_mem : seed (k := k) p ∈ Prof p 0 1 1 0 :=
  of_struts_mem_legSpan _ 1 ⟨by simp [p.ρ_ne_r.symm, p.e_ne_r.symm], by simp, by simp,
    by simp [p.ρ_ne_t.symm, p.e_ne_t.symm],
    fun s hs => by
      have h1 : s ≠ p.ρ := fun h => by rw [h, p.hρ] at hs; cases hs
      have h2 : s ≠ p.e := fun h => by rw [h, p.he] at hs; cases hs
      simp [h1, h2]⟩

/-- A rooted strut has one root and no other leg of an auxiliary colour. -/
theorem rootStrut_mem (i : Fin 2) : rootStrut (k := k) p i ∈ Prof p 1 0 0 0 :=
  of_struts_mem_legSpan _ 1 ⟨by simp, by simp [p.e_ne_r, (p.a_ne_e i).symm],
    by simp [p.ρ_ne_r, (p.a_ne_ρ i).symm], by simp [p.t_ne_r, (p.a_ne_t i).symm],
    fun s hs => by
      have h1 : s ≠ p.r := fun h => by rw [h, p.hr] at hs; cases hs
      have h2 : s ≠ p.a i := fun h => by rw [h, p.ha i] at hs; cases hs
      simp [h1, h2]⟩

/-- Attaching a tooth keeps the numbers of legs of the auxiliary colours. -/
theorem app_mem (j : Fin 2) {ir ie iρ it : ℕ} {Y : TangleSpace k κ} (hY : Y ∈ Prof p ir ie iρ it) :
    app p j Y ∈ Prof p ir ie iρ it := by
  have h := prof_mul p (tooth_mem (k := k) p j) hY
  rw [zero_add, zero_add, zero_add, add_comm] at h
  exact prof_fuse_t p p.hρ h

/-- The bracket of an element with one root and no other leg of an auxiliary colour with a
variable is again such an element. -/
theorem next_mem {T : TangleSpace k κ} (hT : T ∈ Prof p 1 0 0 0) (j : Fin 2) :
    next p T j ∈ Prof p 1 0 0 0 := by
  have h := prof_mul p hT (tooth_mem (k := k) p j)
  exact prof_fuse_t p p.hr h

/-- The action of a polynomial keeps the numbers of legs of the auxiliary colours. -/
theorem rimRep_mem (a : FreeAlgebra k (Fin 2)) {ir ie iρ it : ℕ} {Y : TangleSpace k κ}
    (hY : Y ∈ Prof p ir ie iρ it) : rimRep p a Y ∈ Prof p ir ie iρ it := by
  induction a using FreeAlgebra.induction generalizing Y with
  | grade0 c =>
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
    exact Submodule.smul_mem _ c hY
  | grade1 j =>
    rw [rimRep_ι, LinearMap.neg_apply]
    exact Submodule.neg_mem _ (app_mem p j hY)
  | mul a b ha hb =>
    rw [map_mul, Module.End.mul_apply]
    exact ha (hb hY)
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ (ha hY) (hb hY)

/-- A rim has one leg of colour `e`, one of colour `ρ`, and no other leg of an auxiliary colour. -/
theorem rim_mem (a : FreeAlgebra k (Fin 2)) : rim p a ∈ Prof (k := k) p 0 1 1 0 :=
  rimRep_mem p a (seed_mem p)

/-- The product of a tooth and an element has one more leg of colour `t`. -/
theorem tooth_mul_mem (j : Fin 2) {ir ie iρ it : ℕ} {Y : TangleSpace k κ}
    (hY : Y ∈ Prof p ir ie iρ it) : tooth p j * Y ∈ Prof p ir ie iρ (it + 1) := by
  have h := prof_mul p (tooth_mem (k := k) p j) hY
  rwa [zero_add, zero_add, zero_add, add_comm] at h

omit [DecidableEq S] in
/-- The product of an element with one root and an element without roots has one root. -/
theorem tree_mul_mem {T : TangleSpace k κ} (hT : T ∈ Prof p 1 0 0 0) {ie iρ it : ℕ}
    {Y : TangleSpace k κ} (hY : Y ∈ Prof p 0 ie iρ it) : T * Y ∈ Prof p 1 ie iρ it := by
  have h := prof_mul p hT hY
  rwa [add_zero, zero_add, zero_add, zero_add] at h

/-- Grafting the rooted strut of the variable `i` at the open ends attaches a tooth of the
variable `i`. -/
theorem graftAt_ρ_rootStrut (i : Fin 2) {ie iρ : ℕ} {Y : TangleSpace k κ}
    (hY : Y ∈ Prof p 0 ie iρ 0) :
    graftAt κ p.ρ p.r p.hρ p.hr (rootStrut p i) Y = app p i Y := by
  have hG : rootStrut (k := k) p i ∈ legSpan κ (fun n => n p.ρ = 0) :=
    legSpan_mono (fun n hn => hn.2.2.1) (rootStrut_mem p i)
  have e1 : rootStrut (k := k) p i = recolourAll κ p.t p.r p.ht p.hr p.t_ne_r (tooth p i) :=
    (recolourAll_of_struts_left p.ht p.hr p.t_ne_r _ _ 1).symm
  have e2 : recolourAll κ p.t p.r p.ht p.hr p.t_ne_r Y = Y :=
    recolourAll_eq_self _ _ _ (legSpan_mono (fun n hn => hn.2.2.2.1) hY)
  have hZ : tooth p i * Y ∈ Prof p 0 ie iρ (0 + 1) := tooth_mul_mem p i hY
  rw [graftAt_of_noLegs p.hρ p.hr hG, e1]
  conv_lhs => rw [← e2]
  rw [← recolourAll_mul, fuseSum_recolourAll_right p.ht p.hr p.t_ne_r p.hρ p.ρ_ne_t p.ρ_ne_r,
    fuseSum_eq_zero_of_mem_legSpan p.hρ p.hr hZ (fun n hn => Or.inl hn.1), add_zero]
  exact recolourAll_eq_self _ _ _
    (legSpan_mono (fun n hn => hn.2.2.2.1) (prof_fuse_t p p.hρ hZ))

/-- Grafting at the open ends the bracket of `T` with the variable `j` is the commutator of the
attaching of a tooth of `j` with the grafting of `T`: the Jacobi identity at the open end. -/
theorem graftAt_ρ_next {T : TangleSpace k κ} (hT : T ∈ Prof p 1 0 0 0) (j : Fin 2) {ie iρ : ℕ}
    {Y : TangleSpace k κ} (hY : Y ∈ Prof p 0 ie iρ 0) :
    graftAt κ p.ρ p.r p.hρ p.hr (next p T j) Y
      = app p j (graftAt κ p.ρ p.r p.hρ p.hr T Y)
        - graftAt κ p.ρ p.r p.hρ p.hr T (app p j Y) := by
  have hTρ : T ∈ legSpan κ (fun n => n p.ρ = 0) := legSpan_mono (fun n hn => hn.2.2.1) hT
  have hNρ : next p T j ∈ legSpan κ (fun n => n p.ρ = 0) :=
    legSpan_mono (fun n hn => hn.2.2.1) (next_mem p hT j)
  rw [graftAt_of_noLegs p.hρ p.hr hNρ, graftAt_of_noLegs p.hρ p.hr hTρ,
    graftAt_of_noLegs p.hρ p.hr hTρ]
  have hZ : T * tooth p j * Y ∈ Prof p 1 ie iρ (0 + 1) := by
    rw [mul_assoc]
    exact tree_mul_mem p hT (tooth_mul_mem p j hY)
  have s1 : next p T j * Y = fuseSum κ p.r p.t p.hr p.ht (T * tooth p j * Y) :=
    (fuseSum_mul_of_mem_legSpan_right p.hr p.ht
      (legSpan_mono (fun n hn => ⟨hn.1, hn.2.2.2.1⟩) hY) _).symm
  have jac := fuseSum_jacobi p.hρ p.hr p.ht p.ρ_ne_r p.ρ_ne_t p.t_ne_r.symm (T * tooth p j * Y)
  have s2 : fuseSum κ p.ρ p.r p.hρ p.hr (T * tooth p j * Y)
      = tooth p j * fuseSum κ p.ρ p.r p.hρ p.hr (T * Y) := by
    rw [prof_comm p hT, mul_assoc, fuseSum_mul_of_mem_legSpan_left p.hρ p.hr
      (legSpan_mono (fun n hn => ⟨hn.2.2.1, hn.1⟩) (tooth_mem p j))]
  have s3 : fuseSum κ p.r p.t p.hr p.ht (fuseSum κ p.ρ p.r p.hρ p.hr (T * tooth p j * Y)) = 0 :=
    fuseSum_eq_zero_of_mem_legSpan p.hr p.ht (prof_fuse_r p p.hρ hZ)
      (fun n hn => Or.inr hn.1)
  have s4 : fuseSum κ p.ρ p.t p.hρ p.ht (T * tooth p j * Y) = T * app p j Y := by
    rw [mul_assoc, fuseSum_mul_of_mem_legSpan_left p.hρ p.ht
      (legSpan_mono (fun n hn => ⟨hn.2.2.1, hn.2.2.2.1⟩) hT), app_apply]
  rw [map_add, s3, add_zero, s2, s4] at jac
  rw [s1, app_apply, ← jac]
  abel

/-- Grafting at the marked legs commutes with attaching a tooth at the open ends. -/
theorem graftAt_e_app {T : TangleSpace k κ} (hT : T ∈ Prof p 1 0 0 0) (i : Fin 2)
    (Y : TangleSpace k κ) :
    graftAt κ p.e p.r p.he p.hr T (app p i Y) = app p i (graftAt κ p.e p.r p.he p.hr T Y) := by
  have hTe : T ∈ legSpan κ (fun n => n p.e = 0) := legSpan_mono (fun n hn => hn.2.1) hT
  rw [graftAt_of_noLegs p.he p.hr hTe, graftAt_of_noLegs p.he p.hr hTe, app_apply, app_apply,
    ← fuseSum_mul_of_mem_legSpan_left p.hρ p.ht
      (legSpan_mono (fun n hn => ⟨hn.2.2.1, hn.2.2.2.1⟩) hT),
    fuseSum_comm p.he p.hr p.hρ p.ht p.e_ne_ρ p.e_ne_t p.ρ_ne_r.symm p.t_ne_r.symm,
    ← mul_assoc, prof_comm p hT, mul_assoc,
    fuseSum_mul_of_mem_legSpan_left p.he p.hr
      (legSpan_mono (fun n hn => ⟨hn.2.1, hn.1⟩) (tooth_mem p i))]

omit hκ in
/-- A tooth of the variable `i` has no leg of the colour of another variable and no root. -/
theorem tooth_mem_noLegs_a {i j : Fin 2} (h : i ≠ j) :
    tooth (k := k) p i ∈ legSpan κ (fun n => n (p.a j) = 0 ∧ n p.r = 0) :=
  have hne : p.a j ≠ p.a i := fun e => h (p.a_injective e).symm
  of_struts_mem_legSpan _ 1 ⟨by simp [(p.a_ne_t j), hne],
    by simp [p.t_ne_r.symm, (p.a_ne_r i).symm]⟩

omit hκ in
/-- The seed has no leg of the colour of a variable and no root. -/
theorem seed_mem_noLegs_a (j : Fin 2) :
    seed (k := k) p ∈ legSpan κ (fun n => n (p.a j) = 0 ∧ n p.r = 0) :=
  of_struts_mem_legSpan _ 1 ⟨by simp [(p.a_ne_ρ j), (p.a_ne_e j)],
    by simp [p.ρ_ne_r.symm, p.e_ne_r.symm]⟩

/-- Grafting `T` at the colour of the variable `j` commutes with attaching a tooth of the
variable `i`, up to the graft at the open ends of the bracket of `T` with `j`, which arises when
`i = j` from the graft into the new tooth. -/
theorem graftAt_a_app {T : TangleSpace k κ} (hT : T ∈ Prof p 1 0 0 0) (j i : Fin 2)
    {ie iρ : ℕ} {Y : TangleSpace k κ} (hY : Y ∈ Prof p 0 ie iρ 0) :
    graftAt κ (p.a j) p.r (p.ha j) p.hr T (app p i Y)
      = app p i (graftAt κ (p.a j) p.r (p.ha j) p.hr T Y)
        + if i = j then graftAt κ p.ρ p.r p.hρ p.hr (next p T j) Y else 0 := by
  rw [app_apply, graftAt_fuseSum (p.ha j) p.hr p.hρ p.ht (p.a_ne_ρ j) (p.a_ne_t j)
      p.ρ_ne_r.symm p.t_ne_r.symm (legSpan_mono (fun n hn => ⟨hn.2.2.1, hn.2.2.2.1⟩) hT),
    graftAt_mul (p.ha j) p.hr (legSpan_mono (fun n hn => hn.1) (tooth_mem p i))
      (legSpan_mono (fun n hn => hn.1) hY) (prof_comm p hT _), map_add, add_comm, app_apply]
  congr 1
  by_cases h : i = j
  · subst h
    rw [if_pos rfl]
    have hN := next_mem p hT i
    have s2 : graftAt κ (p.a i) p.r (p.ha i) p.hr T (tooth p i)
        = recolourAll κ p.r p.t p.hr p.ht p.t_ne_r.symm (next p T i) :=
      graftAt_struts (p.ha i) p.hr p.ht _ p.t_ne_r.symm (p.a_ne_r i)
        (legSpan_mono (fun n hn => ⟨hn.1, hn.2.2.2.1⟩) hT)
    have eY : recolourAll κ p.r p.t p.hr p.ht p.t_ne_r.symm Y = Y :=
      recolourAll_eq_self _ _ _ (legSpan_mono (fun n hn => hn.1) hY)
    have hW : next p T i * Y ∈ Prof p 1 ie iρ 0 := tree_mul_mem p hN hY
    rw [s2]
    conv_lhs => rw [← eY]
    rw [← recolourAll_mul, fuseSum_recolourAll_right p.hr p.ht p.t_ne_r.symm p.hρ p.ρ_ne_r p.ρ_ne_t,
      fuseSum_eq_zero_of_mem_legSpan p.hρ p.ht hW (fun n hn => Or.inl hn.2.2.2.1), add_zero,
      graftAt_of_noLegs p.hρ p.hr (legSpan_mono (fun n hn => hn.2.2.1) hN)]
    exact recolourAll_eq_self _ _ _
      (legSpan_mono (fun n hn => hn.1) (prof_fuse_r p p.hρ hW))
  · rw [if_neg h, graftAt_apply,
      fuseSum_mul_of_mem_legSpan_right (p.ha j) p.hr (tooth_mem_noLegs_a p h), sub_self, zero_mul,
      map_zero]

/-- The graft into the seed at the colour of a variable vanishes. -/
theorem graftAt_a_seed (T : TangleSpace k κ) (j : Fin 2) :
    graftAt κ (p.a j) p.r (p.ha j) p.hr T (seed p) = 0 := by
  rw [graftAt_apply, fuseSum_mul_of_mem_legSpan_right (p.ha j) p.hr (seed_mem_noLegs_a p j),
    sub_self]

/-- The grafts into the seed at its two ends are opposite. -/
theorem graftAt_e_seed {T : TangleSpace k κ} (hT : T ∈ Prof p 1 0 0 0) :
    graftAt κ p.e p.r p.he p.hr T (seed p) = - graftAt κ p.ρ p.r p.hρ p.hr T (seed p) := by
  rw [graftAt_of_noLegs p.he p.hr (legSpan_mono (fun n hn => hn.2.1) hT),
    graftAt_of_noLegs p.hρ p.hr (legSpan_mono (fun n hn => hn.2.2.1) hT)]
  exact fuseSum_mul_struts_symm p.he p.hρ p.hr _ p.e_ne_r p.ρ_ne_r
    (legSpan_mono (fun n hn => ⟨hn.1, hn.2.1, hn.2.2.1⟩) hT)

omit [DecidableEq S] in
/-- Grafting at the colour of a variable commutes with closing the rims, the merging of the open
ends into the marked legs. -/
theorem graftAt_a_cl {T : TangleSpace k κ} (hT : T ∈ Prof p 1 0 0 0) (j : Fin 2)
    (Y : TangleSpace k κ) :
    graftAt κ (p.a j) p.r (p.ha j) p.hr T (fuseSum κ p.e p.ρ p.he p.hρ Y)
      = fuseSum κ p.e p.ρ p.he p.hρ (graftAt κ (p.a j) p.r (p.ha j) p.hr T Y) :=
  graftAt_fuseSum (p.ha j) p.hr p.he p.hρ (p.a_ne_e j) (p.a_ne_ρ j)
    p.e_ne_r.symm p.ρ_ne_r.symm (legSpan_mono (fun _ hn => ⟨hn.2.1, hn.2.2.1⟩) hT) Y

omit [DecidableEq S] in
/-- Grafting at the marked leg of a closed rim is closing the sum of the grafts at the marked
leg and at the open end. -/
theorem graftAt_e_cl {T : TangleSpace k κ} (hT : T ∈ Prof p 1 0 0 0) {Y : TangleSpace k κ}
    (hY : Y ∈ Prof p 0 1 1 0) :
    graftAt κ p.e p.r p.he p.hr T (fuseSum κ p.e p.ρ p.he p.hρ Y)
      = fuseSum κ p.e p.ρ p.he p.hρ
        (graftAt κ p.e p.r p.he p.hr T Y + graftAt κ p.ρ p.r p.hρ p.hr T Y) := by
  have h := graftAt_add_graftAt_fuseSum p.he p.hρ p.hr p.e_ne_ρ p.e_ne_r p.ρ_ne_r
    (legSpan_mono (fun n hn => ⟨hn.2.1, hn.2.2.1⟩) hT) Y
  have hC : fuseSum κ p.e p.ρ p.he p.hρ Y ∈ Prof p 0 1 0 0 := prof_fuse_ρ p p.he hY
  have h0 : graftAt κ p.ρ p.r p.hρ p.hr T (fuseSum κ p.e p.ρ p.he p.hρ Y) = 0 := by
    rw [graftAt_of_noLegs p.hρ p.hr (legSpan_mono (fun n hn => hn.2.2.1) hT)]
    exact fuseSum_eq_zero_of_mem_legSpan p.hρ p.hr (tree_mul_mem p hT hC)
      (fun n hn => Or.inr hn.2.2.1)
  rw [h0, add_zero] at h
  exact h

/-- Grafting at the colour of the variable `j` after the marked legs have been given the colour
of the variable `i` is grafting at that colour and, when `i = j`, also at the marked legs,
before the recolouring. -/
theorem graftAt_a_recolourAll {T : TangleSpace k κ} (hT : T ∈ Prof p 1 0 0 0) (j i : Fin 2)
    (Z : TangleSpace k κ) :
    graftAt κ (p.a j) p.r (p.ha j) p.hr T
        (recolourAll κ p.e (p.a i) p.he (p.ha i) (p.a_ne_e i).symm Z)
      = recolourAll κ p.e (p.a i) p.he (p.ha i) (p.a_ne_e i).symm
        (graftAt κ (p.a j) p.r (p.ha j) p.hr T Z
          + if i = j then graftAt κ p.e p.r p.he p.hr T Z else 0) := by
  have hTe : T ∈ legSpan κ (fun n => n p.e = 0) := legSpan_mono (fun n hn => hn.2.1) hT
  have eT : recolourAll κ p.e (p.a i) p.he (p.ha i) (p.a_ne_e i).symm T = T :=
    recolourAll_eq_self _ _ _ hTe
  have hd : fuseSum κ (p.a j) p.r (p.ha j) p.hr T ∈ Prof p 0 0 0 0 :=
    prof_fuse_r p (p.ha j) hT
  have ed : recolourAll κ p.e (p.a i) p.he (p.ha i) (p.a_ne_e i).symm
      (fuseSum κ (p.a j) p.r (p.ha j) p.hr T) = fuseSum κ (p.a j) p.r (p.ha j) p.hr T :=
    recolourAll_eq_self _ _ _ (legSpan_mono (fun n hn => hn.2.1) hd)
  have e3 : T * recolourAll κ p.e (p.a i) p.he (p.ha i) (p.a_ne_e i).symm Z
      = recolourAll κ p.e (p.a i) p.he (p.ha i) (p.a_ne_e i).symm (T * Z) := by
    rw [recolourAll_mul, eT]
  have e4 : fuseSum κ (p.a j) p.r (p.ha j) p.hr T
        * recolourAll κ p.e (p.a i) p.he (p.ha i) (p.a_ne_e i).symm Z
      = recolourAll κ p.e (p.a i) p.he (p.ha i) (p.a_ne_e i).symm
        (fuseSum κ (p.a j) p.r (p.ha j) p.hr T * Z) := by
    rw [recolourAll_mul, ed]
  rw [graftAt_apply, e3, e4]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, fuseSum_recolourAll_left p.he (p.ha i) (p.a_ne_e i).symm p.hr p.e_ne_r.symm
      (p.a_ne_r i).symm, ← map_sub, graftAt_apply, graftAt_of_noLegs p.he p.hr hTe]
    congr 1
    abel
  · rw [if_neg h, add_zero, fuseSum_recolourAll p.he (p.ha i) (p.a_ne_e i).symm (p.ha j) p.hr
      (p.a_ne_e j) (fun e => h (p.a_injective e).symm) p.e_ne_r.symm (p.a_ne_r i).symm, ← map_sub,
      graftAt_apply]

open FreeAlgebra (ι)

/-- The wheel of a polynomial `a` with marked spoke at the variable `j`: the rim of `a` is
closed by merging its open end into its marked leg, which then takes the colour of `j`. For a
word `w` it is, up to the sign `(-1) ^ |w|`, the wheel of the word `w j`. -/
def wheelOfRim (j : Fin 2) : FreeAlgebra k (Fin 2) →ₗ[k] TangleSpace k κ :=
  recolourAll κ p.e (p.a j) p.he (p.ha j) (p.a_ne_e j).symm ∘ₗ fuseSum κ p.e p.ρ p.he p.hρ ∘ₗ
    (LinearMap.applyₗ (seed p)) ∘ₗ (rimRep p).toLinearMap

/-- The wheel of a polynomial is the closed rim with its marked leg recoloured. -/
theorem wheelOfRim_apply (j : Fin 2) (a : FreeAlgebra k (Fin 2)) :
    wheelOfRim p j a = recolourAll κ p.e (p.a j) p.he (p.ha j) (p.a_ne_e j).symm
      (fuseSum κ p.e p.ρ p.he p.hρ (rim p a)) := rfl

/-- A rooted element `T` realizes the noncommutative polynomial `g`: `T` has one root and no
other leg of an auxiliary colour, grafting `T` at an open end acts as minus the polynomial `g`
on rims, and marking one leg of `T` at the colour of a variable `j` and moving the root to the
open end gives the rim of the polynomial `q j`, where `g = ∑ j, q j * x_j`. -/
structure Realizes (T : TangleSpace k κ) (g : FreeAlgebra k (Fin 2)) : Prop where
  mem : T ∈ Prof p 1 0 0 0
  graft_root : ∀ {ie iρ : ℕ} {Y : TangleSpace k κ}, Y ∈ Prof p 0 ie iρ 0 →
    graftAt κ p.ρ p.r p.hρ p.hr T Y = - rimRep p g Y
  mark : ∃ q : Fin 2 → FreeAlgebra k (Fin 2), g = ∑ j, q j * ι k j ∧
    ∀ j, recolourAll κ p.r p.ρ p.hr p.hρ p.ρ_ne_r.symm
      (markOne κ (p.a j) p.e (p.ha j) p.he (p.a_ne_e j) T) = rim p (q j)

/-- The rooted strut of the variable `i` realizes the variable `i`. -/
theorem realizes_rootStrut (i : Fin 2) : Realizes (k := k) p (rootStrut p i) (ι k i) where
  mem := rootStrut_mem p i
  graft_root := fun hY => by
    rw [graftAt_ρ_rootStrut p i hY, rimRep_ι, LinearMap.neg_apply, neg_neg]
  mark := by
    refine ⟨fun j => if j = i then 1 else 0, by simp [ite_mul], fun j => ?_⟩
    by_cases h : j = i
    · subst h
      beta_reduce
      rw [if_pos rfl, rim_one, rootStrut,
        markOne_of_struts_right (p.ha j) p.he (p.a_ne_e j) (p.a_ne_r j).symm p.e_ne_r.symm,
        recolourAll_of_struts_left p.hr p.hρ p.ρ_ne_r.symm p.e_ne_r.symm p.e_ne_ρ.symm, seed]
    · beta_reduce
      rw [if_neg h, rim_zero, rootStrut,
        markOne_of_struts_of_ne (p.ha j) p.he (p.a_ne_e j) _ (p.a_ne_r j).symm
          (fun e => h (p.a_injective e).symm), map_zero]

/-- Marking a leg of the colour of a variable adds one leg of colour `e`. -/
theorem markOne_mem_prof (j : Fin 2) {ir ie iρ it : ℕ} {T : TangleSpace k κ}
    (hT : T ∈ Prof p ir ie iρ it) :
    markOne κ (p.a j) p.e (p.ha j) p.he (p.a_ne_e j) T ∈ Prof p ir (ie + 1) iρ it :=
  markOne_mem_legSpan (p.ha j) p.he (p.a_ne_e j) hT fun n m hn h1 h2 h3 =>
    ⟨by rw [h3 _ (p.a_ne_r j).symm p.e_ne_r.symm, hn.1], by rw [h2, hn.2.1],
      by rw [h3 _ (p.a_ne_ρ j).symm p.e_ne_ρ.symm, hn.2.2.1],
      by rw [h3 _ (p.a_ne_t j).symm p.e_ne_t.symm, hn.2.2.2.1],
      fun s hs => by
        rw [h3 s (fun h => by rw [h, p.ha j] at hs; cases hs)
          (fun h => by rw [h, p.he] at hs; cases hs)]
        exact hn.2.2.2.2 s hs⟩

/-- Moving the root to the open end turns the merging of the free end of a tooth into the root
into the merging of that end into the open end. -/
theorem recolourAll_fuseSum_mul {X E : TangleSpace k κ} {ie : ℕ} (hX : X ∈ Prof p 1 ie 0 0)
    {je : ℕ} (hE : E ∈ Prof p 0 je 0 1) :
    recolourAll κ p.r p.ρ p.hr p.hρ p.ρ_ne_r.symm (fuseSum κ p.r p.t p.hr p.ht (X * E))
      = fuseSum κ p.ρ p.t p.hρ p.ht (recolourAll κ p.r p.ρ p.hr p.hρ p.ρ_ne_r.symm X * E) := by
  have hW : X * E ∈ Prof p (1 + 0) (ie + je) (0 + 0) (0 + 1) := prof_mul p hX hE
  have eE : recolourAll κ p.r p.ρ p.hr p.hρ p.ρ_ne_r.symm E = E :=
    recolourAll_eq_self _ _ _ (legSpan_mono (fun n hn => hn.1) hE)
  conv_rhs => rw [← eE]
  rw [← recolourAll_mul,
    fuseSum_recolourAll_left p.hr p.hρ p.ρ_ne_r.symm p.ht p.t_ne_r p.ρ_ne_t.symm,
    fuseSum_eq_zero_of_mem_legSpan p.hρ p.ht hW (fun n hn => Or.inr hn.2.2.1), add_zero]

/-- If `T` realizes `g`, then the bracket of `T` with the variable `j` realizes the commutator
`g * x_j - x_j * g`. -/
theorem realizes_next {T : TangleSpace k κ} {g : FreeAlgebra k (Fin 2)} (h : Realizes p T g)
    (j : Fin 2) : Realizes p (next p T j) (g * ι k j - ι k j * g) where
  mem := next_mem p h.mem j
  graft_root := fun {ie iρ Y} hY => by
    rw [graftAt_ρ_next p h.mem j hY, h.graft_root hY, h.graft_root (app_mem p j hY), map_sub,
      map_mul, map_mul, rimRep_ι]
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply, map_neg]
    abel
  mark := by
    obtain ⟨q, hq, hm⟩ := h.mark
    refine ⟨fun i => (if j = i then g else 0) - ι k j * q i, ?_, fun i => ?_⟩
    · simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, mul_assoc, ← Finset.mul_sum, ← hq]
    · have hX := markOne_mem_prof p i h.mem
      have e1 : markOne κ (p.a i) p.e (p.ha i) p.he (p.a_ne_e i) (tooth p j)
          = if j = i then of k κ (struts p.t p.e p.e_ne_t.symm 1) else 0 := by
        by_cases hji : j = i
        · subst hji
          rw [if_pos rfl, tooth,
            markOne_of_struts_right (p.ha j) p.he (p.a_ne_e j) (p.a_ne_t j).symm p.e_ne_t.symm]
        · rw [if_neg hji, tooth,
            markOne_of_struts_of_ne (p.ha i) p.he (p.a_ne_e i) _ (p.a_ne_t i).symm
              (fun e => hji (p.a_injective e))]
      have hE : of k κ (struts p.t p.e p.e_ne_t.symm 1) ∈ Prof p 0 1 0 1 :=
        of_struts_mem_legSpan _ 1 ⟨by simp [p.t_ne_r.symm, p.e_ne_r.symm], by simp,
          by simp [p.ρ_ne_t, p.e_ne_ρ.symm], by simp, fun s hs => by
            have h1 : s ≠ p.t := fun h => by rw [h, p.ht] at hs; cases hs
            have h2 : s ≠ p.e := fun h => by rw [h, p.he] at hs; cases hs
            simp [h1, h2]⟩
      have t1 : recolourAll κ p.r p.ρ p.hr p.hρ p.ρ_ne_r.symm (fuseSum κ p.r p.t p.hr p.ht
          (markOne κ (p.a i) p.e (p.ha i) p.he (p.a_ne_e i) T * tooth p j))
          = app p j (rim p (q i)) := by
        rw [recolourAll_fuseSum_mul p hX (tooth_mem p j), hm i, prof_comm p (rim_mem p (q i)),
          ← app_apply]
      have t2 : recolourAll κ p.r p.ρ p.hr p.hρ p.ρ_ne_r.symm (fuseSum κ p.r p.t p.hr p.ht
          (T * markOne κ (p.a i) p.e (p.ha i) p.he (p.a_ne_e i) (tooth p j)))
          = rim p (if j = i then g else 0) := by
        rw [e1]
        by_cases hji : j = i
        · subst hji
          rw [if_pos rfl, if_pos rfl, recolourAll_fuseSum_mul p h.mem hE,
            fuseSum_recolourAll_mul_struts p.hρ p.hr p.ht p.e_ne_ρ.symm p.e_ne_t.symm
              p.ρ_ne_r.symm p.ρ_ne_t p.t_ne_r.symm p.e_ne_r.symm
              (legSpan_mono (fun n hn => ⟨hn.1, hn.2.2.1, hn.2.2.2.1⟩) h.mem),
            ← graftAt_of_noLegs p.hρ p.hr (legSpan_mono (fun n hn => hn.2.2.1) h.mem),
            ← seed, h.graft_root (seed_mem p), neg_neg, rim]
        · rw [if_neg hji, if_neg hji, mul_zero, map_zero, map_zero, rim_zero]
      rw [next, ← fuseSum_markOne (p.ha i) p.he (p.a_ne_e i) p.hr p.ht (p.a_ne_r i).symm
        p.e_ne_r.symm (p.a_ne_t i).symm p.e_ne_t.symm, markOne_mul, map_add, map_add, t1, t2,
        rim_sub, rim_ι_mul, sub_neg_eq_add, add_comm]

variable {T : TangleSpace k κ} {g : FreeAlgebra k (Fin 2)}

/-- Grafting at the marked legs commutes with the action of the polynomials. -/
theorem graftAt_e_rimRep (hT : T ∈ Prof p 1 0 0 0) (a : FreeAlgebra k (Fin 2))
    (Y : TangleSpace k κ) :
    graftAt κ p.e p.r p.he p.hr T (rimRep p a Y)
      = rimRep p a (graftAt κ p.e p.r p.he p.hr T Y) := by
  induction a using FreeAlgebra.induction generalizing Y with
  | grade0 c =>
    rw [AlgHom.commutes, Module.algebraMap_end_apply, map_smul, Module.algebraMap_end_apply]
  | grade1 i =>
    rw [rimRep_ι, LinearMap.neg_apply, map_neg, graftAt_e_app p hT, LinearMap.neg_apply]
  | mul a b ha hb =>
    rw [map_mul, Module.End.mul_apply, ha, hb, Module.End.mul_apply]
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply, map_add, ha, hb, LinearMap.add_apply]

/-- Grafting at the colour of the variable `j` an element that realizes `g` is, on the rims, a
derivation over the derivation `d` of the polynomials with `d x_j = x_j * g - g * x_j` that
kills the other variable. -/
theorem graftAt_a_rimRep (h : Realizes p T g) (j : Fin 2)
    (d : FreeAlgebra k (Fin 2) →ₗ[k] FreeAlgebra k (Fin 2))
    (hd : ∀ a b, d (a * b) = d a * b + a * d b)
    (hdι : ∀ i, d (ι k i) = if i = j then ι k j * g - g * ι k j else 0)
    (a : FreeAlgebra k (Fin 2)) {ie iρ : ℕ} {Y : TangleSpace k κ} (hY : Y ∈ Prof p 0 ie iρ 0) :
    graftAt κ (p.a j) p.r (p.ha j) p.hr T (rimRep p a Y)
      = rimRep p a (graftAt κ (p.a j) p.r (p.ha j) p.hr T Y) - rimRep p (d a) Y := by
  have hd1 : d 1 = 0 := by
    have h1 := hd 1 1
    rw [mul_one, mul_one, one_mul] at h1
    exact left_eq_add.mp h1
  induction a using FreeAlgebra.induction generalizing Y with
  | grade0 c =>
    rw [AlgHom.commutes, Module.algebraMap_end_apply, map_smul, Module.algebraMap_end_apply,
      Algebra.algebraMap_eq_smul_one, map_smul, hd1, smul_zero, map_zero, LinearMap.zero_apply,
      sub_zero]
  | grade1 i =>
    rw [rimRep_ι, LinearMap.neg_apply, map_neg, graftAt_a_app p h.mem j i hY,
      LinearMap.neg_apply, hdι]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_pos rfl, (realizes_next p h i).graft_root hY,
        ← neg_sub (g * ι k i) (ι k i * g), map_neg, LinearMap.neg_apply]
      abel
    · rw [if_neg hij, if_neg hij, add_zero, map_zero, LinearMap.zero_apply, sub_zero]
  | mul a b ha hb =>
    rw [map_mul, Module.End.mul_apply, ha (rimRep_mem p b hY), hb hY, hd, map_sub, map_add,
      map_mul, map_mul, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply,
      Module.End.mul_apply]
    abel
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply, map_add, ha hY, hb hY, LinearMap.add_apply, map_add,
      map_add, LinearMap.add_apply]
    abel

/-- Grafting an element `T` that realizes `g` into the wheels, at the colour of the variable
`j`: for a cyclic linear map `W` on the noncommutative polynomials whose value at `a * x_i` is
minus the wheel of `a` with marked spoke at `i`, the graft of `T` into `W b` is `- W (d b)`, for
the derivation `d` with `d x_j = x_j * g - g * x_j` that kills the other variable. -/
theorem graftAt_a_wheel (h : Realizes p T g) (j : Fin 2)
    (W : FreeAlgebra k (Fin 2) →ₗ[k] TangleSpace k κ)
    (hW : ∀ a i, W (a * ι k i) = - wheelOfRim p i a) (hW1 : W 1 = 0)
    (hWc : ∀ a b, W (a * b) = W (b * a))
    (d : FreeAlgebra k (Fin 2) →ₗ[k] FreeAlgebra k (Fin 2))
    (hd : ∀ a b, d (a * b) = d a * b + a * d b)
    (hdι : ∀ i, d (ι k i) = if i = j then ι k j * g - g * ι k j else 0)
    (b : FreeAlgebra k (Fin 2)) :
    graftAt κ (p.a j) p.r (p.ha j) p.hr T (W b) = - W (d b) := by
  have hd1 : d 1 = 0 := by
    have h1 := hd 1 1
    rw [mul_one, mul_one, one_mul] at h1
    exact left_eq_add.mp h1
  have key : ∀ (a : FreeAlgebra k (Fin 2)) (i : Fin 2),
      graftAt κ (p.a j) p.r (p.ha j) p.hr T (W (a * ι k i)) = - W (d (a * ι k i)) := by
    intro a i
    have r1 : graftAt κ (p.a j) p.r (p.ha j) p.hr T (rim p a) = - rim p (d a) := by
      rw [rim, graftAt_a_rimRep p h j d hd hdι a (seed_mem p), graftAt_a_seed, map_zero,
        zero_sub, rim]
    rw [hW, map_neg, wheelOfRim_apply, graftAt_a_recolourAll p h.mem j i, graftAt_a_cl p h.mem j,
      r1, hd, hdι]
    by_cases hij : i = j
    · subst hij
      have r2 : graftAt κ p.e p.r p.he p.hr T (rim p a) = rim p (a * g) := by
        rw [rim, graftAt_e_rimRep p h.mem, graftAt_e_seed p h.mem, h.graft_root (seed_mem p),
          neg_neg, rim_mul, rim]
      have r3 : graftAt κ p.ρ p.r p.hρ p.hr T (rim p a) = - rim p (g * a) := by
        rw [h.graft_root (rim_mem p a), rim_mul]
      have c1 : W (a * (ι k i * g)) = - wheelOfRim p i (g * a) := by
        rw [← mul_assoc, hWc, ← mul_assoc, hW]
      have c2 : W (a * (g * ι k i)) = - wheelOfRim p i (a * g) := by
        rw [← mul_assoc, hW]
      rw [if_pos rfl, if_pos rfl, graftAt_e_cl p h.mem (rim_mem p a), r2, r3, mul_sub]
      simp only [map_add, map_sub, map_neg, c1, c2, hW, wheelOfRim_apply]
      abel
    · rw [if_neg hij, if_neg hij, add_zero, mul_zero, add_zero, hW, wheelOfRim_apply, map_neg,
        map_neg]
  obtain ⟨c, q, rfl⟩ := FreeAlgebra.exists_eq_algebraMap_add_sum_mul_ι b
  have e0 : W (algebraMap k (FreeAlgebra k (Fin 2)) c) = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hW1, smul_zero]
  have e1 : d (algebraMap k (FreeAlgebra k (Fin 2)) c) = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hd1, smul_zero]
  simp only [map_add, e0, e1, zero_add, map_sum]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => key (q i) i

/-- The divergence of an element `T` that realizes `g`: the sum of all mergings of the root of
`T` into its legs of the colour of the variable `j` is `- W (x_j * q j)`, where
`g = ∑ j, q j * x_j`, for a cyclic map `W` as in `graftAt_a_wheel`. -/
theorem fuseSum_a_of_realizes (h : Realizes p T g)
    (W : FreeAlgebra k (Fin 2) →ₗ[k] TangleSpace k κ)
    (hW : ∀ a i, W (a * ι k i) = - wheelOfRim p i a) (hWc : ∀ a b, W (a * b) = W (b * a)) :
    ∃ q : Fin 2 → FreeAlgebra k (Fin 2), g = ∑ j, q j * ι k j ∧
      ∀ j, fuseSum κ (p.a j) p.r (p.ha j) p.hr T = - W (ι k j * q j) := by
  obtain ⟨q, hq, hm⟩ := h.mark
  refine ⟨q, hq, fun j => ?_⟩
  have hX := markOne_mem_prof p j h.mem
  have e1 : fuseSum κ p.e p.ρ p.he p.hρ (recolourAll κ p.r p.ρ p.hr p.hρ p.ρ_ne_r.symm
      (markOne κ (p.a j) p.e (p.ha j) p.he (p.a_ne_e j) T))
      = fuseSum κ p.e p.r p.he p.hr (markOne κ (p.a j) p.e (p.ha j) p.he (p.a_ne_e j) T) := by
    rw [fuseSum_recolourAll_right p.hr p.hρ p.ρ_ne_r.symm p.he p.e_ne_r p.e_ne_ρ,
      fuseSum_eq_zero_of_mem_legSpan p.he p.hρ hX (fun n hn => Or.inl hn.2.2.1), add_zero]
    exact recolourAll_eq_self _ _ _
      (legSpan_mono (fun n hn => hn.1) (prof_fuse_r p p.he hX))
  rw [fuseSum_eq_recolourAll_fuseSum_markOne (p.ha j) p.he (p.a_ne_e j) p.hr (p.a_ne_r j).symm
    p.e_ne_r.symm (legSpan_mono (fun n hn => hn.2.1) h.mem), ← e1, hm j, hWc, hW, neg_neg,
    wheelOfRim_apply]

end TangleSpace

end Jacobi

end
