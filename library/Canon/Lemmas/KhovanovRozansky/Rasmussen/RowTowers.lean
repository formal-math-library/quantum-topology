import Canon.Lemmas.KhovanovRozansky.Rasmussen.TopRow
import Canon.Lemmas.KhovanovRozansky.Moves.ResolvedTower
import Canon.Lemmas.KhovanovRozansky.VertexSyzygy
import Canon.Lemmas.Soergel.Rasmussen.DetectionWideEdge
import Canon.Lemmas.Soergel.Rasmussen.TowerBalanced

/-!
# The row of a closed braid in terms of the towers of its resolutions

The quotient `ℚ[Mark w] ⧸ innerIdeal n w ε` of a resolution `ε` of a braid word `w` is the tower
of Bott–Samelson functors of the wide letters of `ε` over the polynomials in the strands. In this
identification the cycles of the row are the elements of the tower killed by all `θ_s`, its
boundaries are those of them that no map of bimodules into the polynomials detects at the top
coefficient, and the maps along the edges of the cube are the two maps of a letter. The degree of
the tower is the same at all the resolutions of one cube degree.

## Main definitions

* `KhovanovRozansky.Rasmussen.resolved w ε`: the word with the resolution of every letter.
* `KhovanovRozansky.Rasmussen.towerClass`: the class of an element of the tower of a resolution.

## Main results

* `KhovanovRozansky.Rasmussen.bijective_towerClass`, `mem_classPiece_iff_exists`: the tower is
  the quotient, with the degrees.
* `KhovanovRozansky.Rasmussen.mem_vertexCycles_iff_exists`,
  `KhovanovRozansky.Rasmussen.towerClass_mem_vertexBoundaries_iff`: cycles and boundaries.
* `KhovanovRozansky.Rasmussen.towerClass_resolvedCounit`, `towerClass_resolvedUnit`: the edges.
-/

noncomputable section

open MvPolynomial MatrixFactorization Soergel Soergel.BimoduleComplex

namespace KhovanovRozansky

namespace Rasmussen

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-! ### The resolved word -/

/-- The letters of a word with their resolutions. -/
def resolved (ε : Fin w.length → Bool) : List (Fin (m - 1) × Bool) :=
  List.ofFn fun j => ((w.get j).1, ε j)

/-- The resolution of a word has the length of the word. -/
theorem length_resolved (ε : Fin w.length → Bool) : (resolved w ε).length = w.length :=
  List.length_ofFn

/-- The ideal of the resolved letters is the ideal of the cube of the word at the resolution. -/
private theorem resolvedIdeal_ofFn {ι : Type} :
    ∀ (w : List (Fin (m - 1) × Bool)) (μ : ℕ → Fin m → ι) (ε : Fin w.length → Bool),
      resolvedIdeal (List.ofFn fun j => ((w.get j).1, ε j)) μ = (wordCube n w μ).I ε
  | [], _, _ => rfl
  | (i, e) :: w, μ, ε => by
    rw [wordCube_cons_I, ← resolvedIdeal_ofFn w (fun a => μ (a + 1)) (Fin.tail ε)]
    exact congrArg (fun r => resolvedIdeal r μ) (List.ofFn_succ (f := fun j =>
      ((((i, e) :: w).get j).1, ε j)))

/-- The ideal of the resolved word, in the marks, is the ideal of the resolution. -/
theorem resolvedIdeal_resolved (ε : Fin w.length → Bool) :
    resolvedIdeal (resolved w ε) (markOf w) = innerIdeal n w ε :=
  (resolvedIdeal_ofFn n w (markOf w) ε).trans (wordCube_I_markOf n w ε)

/-- The resolved words of the two resolutions of a letter differ in that letter. -/
theorem exists_resolved_update_eq (ε : Fin w.length → Bool) (j : Fin w.length) :
    ∃ r₁ r₂, r₁.length = (j : ℕ) ∧
      ∀ b, resolved w (Function.update ε j b) = r₁ ++ ((w.get j).1, b) :: r₂ := by
  refine ⟨(resolved w ε).take j, (resolved w ε).drop (j + 1), ?_, fun b => ?_⟩
  · rw [List.length_take, length_resolved, min_eq_left j.isLt.le]
  · have h : resolved w (Function.update ε j b) = (resolved w ε).set j ((w.get j).1, b) := by
      refine List.ext_getElem (by simp [resolved]) fun l hl hl' => ?_
      simp only [resolved, List.getElem_ofFn, List.getElem_set]
      by_cases hlj : (j : ℕ) = l
      · subst hlj
        simp
      · rw [if_neg hlj, Function.update_of_ne fun h => hlj (Fin.val_eq_of_eq h).symm]
    rw [h, List.set_eq_take_append_cons_drop, if_pos (by simp [resolved])]

/-- The number of wide letters is the number of places where the resolution is one. -/
private theorem length_wideLetters_ofFn :
    ∀ {L : ℕ} (f : Fin L → Fin (m - 1)) (ε : Fin L → Bool),
      ((wideLetters (List.ofFn fun j => (f j, ε j))).length : ℤ) = ∑ j, if ε j then 1 else 0
  | 0, _, _ => by simp [wideLetters]
  | L + 1, f, ε => by
    rw [List.ofFn_succ, Fin.sum_univ_succ,
      ← length_wideLetters_ofFn (fun j => f j.succ) fun j => ε j.succ]
    cases ε 0 <;> simp [wideLetters, add_comm]

/-- The degree in the tower is `j - (n - 1) writhe + (n - 1) m + i` at all the resolutions of
cube degree `i`. -/
theorem vertexDegree_sub_length_wideLetters (j : ℤ) (ε : Fin w.length → Bool) :
    vertexDegree n w j ε - (wideLetters (resolved w ε)).length =
      j - ((n : ℤ) - 1) * writhe w + ((n : ℤ) - 1) * m + cubeDegree w ε := by
  rw [vertexDegree, resolved, length_wideLetters_ofFn, cubeDegree, add_sub_assoc,
    Finset.card_filter, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  cases ε l <;> cases (w.get l).2 <;> simp

/-! ### The tower of a resolution -/

variable (ε : Fin w.length → Bool)

/-- The class, in the quotient of the resolution `ε`, of an element of the tower of a resolved
word. -/
def towerClass (r : List (Fin (m - 1) × Bool)) :
    (resolvedTower r).carrier →ₗ[ℚ] MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε :=
  (Ideal.Quotient.mkₐ ℚ (innerIdeal n w ε)).toLinearMap ∘ₗ resolvedPoly r (markOf w)

/-- The class of a tower element is the class of its resolved polynomial modulo the inner ideal. -/
theorem towerClass_apply (r : List (Fin (m - 1) × Bool)) (u : (resolvedTower r).carrier) :
    towerClass n w ε r u = Ideal.Quotient.mk (innerIdeal n w ε) (resolvedPoly r (markOf w) u) :=
  rfl

variable {ε} {r : List (Fin (m - 1) × Bool)}

/-- The class map of a resolution is bijective and classes of a degree come from that degree of the
tower. -/
private theorem bijective_towerClass_and_exists (h : r = resolved w ε) :
    Function.Bijective (towerClass n w ε r) ∧ ∀ (d : ℤ) q, HasDegree q d →
      ∃ u ∈ (resolvedTower r).piece (d - (wideLetters r).length) 0,
        towerClass n w ε r u = Ideal.Quotient.mk (innerIdeal n w ε) q := by
  have hlen : r.length = w.length := by rw [h, length_resolved]
  have hI : resolvedIdeal r (markOf w) = innerIdeal n w ε := by rw [h, resolvedIdeal_resolved]
  obtain ⟨hbij, hdeg⟩ := bijective_mk_resolvedPoly r (markOf w)
    (fun a b s t ha hb => markOf_inj w a b s t (hlen ▸ ha) (hlen ▸ hb))
    (fun x => by rw [hlen]; exact exists_markOf w x)
  rw [hI] at hbij
  simp only [hI] at hdeg
  refine ⟨hbij, fun d q hq => ?_⟩
  obtain ⟨u, hu, hq'⟩ := hdeg d q hq
  exact ⟨u, hu, Ideal.Quotient.eq.2 hq'⟩

/-- **The quotient of a resolution is the tower of its wide letters.** -/
theorem bijective_towerClass (h : r = resolved w ε) : Function.Bijective (towerClass n w ε r) :=
  (bijective_towerClass_and_exists n w h).1

/-- The classes of degree `d` are those of the elements of the tower of degree `d` minus the
number of wide edges. -/
theorem mem_classPiece_iff_exists (h : r = resolved w ε) {d : ℤ}
    {x : MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε} :
    x ∈ classPiece n w ε d ↔
      ∃ u ∈ (resolvedTower r).piece (d - (wideLetters r).length) 0,
        towerClass n w ε r u = x := by
  rw [mem_classPiece_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (bijective_towerClass_and_exists n w h).2 d q hq
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, (hasDegree_resolvedPoly r (markOf w) hu).congr (sub_add_cancel _ _), rfl⟩

/-- The class of an element moved by the operator of a level and a position. -/
theorem towerClass_resolvedOp (h : r = resolved w ε) {a : ℕ} (ha : a ≤ w.length) (s : Fin m)
    (u : (resolvedTower r).carrier) :
    towerClass n w ε r (resolvedOp r a s u) =
      Ideal.Quotient.mk (innerIdeal n w ε) (X (markOf w a s)) * towerClass n w ε r u := by
  rw [towerClass_apply, towerClass_apply, ← map_mul, Ideal.Quotient.eq,
    ← resolvedIdeal_resolved n w ε, ← h]
  exact resolvedPoly_resolvedOp r (markOf w) a (by rwa [h, length_resolved]) s u

/-- The left multiplication is that by the mark of the level `0`. -/
theorem towerClass_xl (h : r = resolved w ε) (s : Fin m) (u : (resolvedTower r).carrier) :
    towerClass n w ε r ((resolvedTower r).xl s u) =
      Ideal.Quotient.mk (innerIdeal n w ε) (X (outerMark w s)) * towerClass n w ε r u := by
  rw [← resolvedOp_zero, towerClass_resolvedOp n w h (Nat.zero_le _), markOf_zero]

/-- The right multiplication is that by the mark of the last level. -/
theorem towerClass_xr (h : r = resolved w ε) (s : Fin m) (u : (resolvedTower r).carrier) :
    towerClass n w ε r ((resolvedTower r).xr s u) =
      Ideal.Quotient.mk (innerIdeal n w ε) (X (lastMark w s)) * towerClass n w ε r u := by
  have hlen : r.length = w.length := by rw [h, length_resolved]
  rw [← resolvedOp_length, hlen, towerClass_resolvedOp n w h le_rfl, markOf_length]

/-- The operator `θ_s` of the tower is the multiplication by that of the closing arc. -/
theorem towerClass_theta (h : r = resolved w ε) (s : Fin m) (u : (resolvedTower r).carrier) :
    towerClass n w ε r ((resolvedTower r).theta s u) =
      arcTheta n w ε s * towerClass n w ε r u := by
  rw [BimoduleComplex.theta, LinearMap.sub_apply, map_sub, towerClass_xl n w h,
    towerClass_xr n w h, ← sub_mul, ← map_sub]
  rfl

/-- The operator `π_s` of the tower is the multiplication by that of the closing arc. -/
theorem towerClass_arcOp (h : r = resolved w ε) (s : Fin m) (u : (resolvedTower r).carrier) :
    towerClass n w ε r ((resolvedTower r).arcOp n s u) =
      arcPi n w ε s * towerClass n w ε r u := by
  have hpow : ∀ (T : Module.End ℚ (resolvedTower r).carrier) q,
      (∀ x, towerClass n w ε r (T x) = q * towerClass n w ε r x) →
      ∀ (k : ℕ) x, towerClass n w ε r ((T ^ k) x) = q ^ k * towerClass n w ε r x := by
    intro T q hT k
    induction k with
    | zero => intro x; simp
    | succ k ih => intro x; rw [pow_succ', Module.End.mul_apply, hT, ih, pow_succ', mul_assoc]
  have hpi : arcPi n w ε s = ∑ k ∈ Finset.range (n + 1),
      Ideal.Quotient.mk (innerIdeal n w ε) (X (outerMark w s)) ^ k *
        Ideal.Quotient.mk (innerIdeal n w ε) (X (lastMark w s)) ^ (n - k) := by
    simp only [← map_pow, ← map_mul, ← map_sum]
    rfl
  rw [hpi, Finset.sum_mul, BimoduleComplex.arcOp, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Module.End.mul_apply, hpow _ _ (towerClass_xl n w h s),
    hpow _ _ (towerClass_xr n w h s), mul_assoc]

/-- The cycles of a resolution are the elements of the tower killed by all `θ_s`. -/
theorem mem_vertexCycles_iff_exists (h : r = resolved w ε) {d : ℤ}
    {x : MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε} :
    x ∈ vertexCycles n w ε d ↔
      ∃ u ∈ (resolvedTower r).piece (d - (wideLetters r).length) 0,
        (∀ s, (resolvedTower r).theta s u = 0) ∧ towerClass n w ε r u = x := by
  rw [mem_vertexCycles_iff, mem_classPiece_iff_exists n w h]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hθ⟩
    refine ⟨u, hu, fun s => (bijective_towerClass n w h).1 ?_, rfl⟩
    rw [towerClass_theta n w h, hθ s, map_zero]
  · rintro ⟨u, hu, hθ, rfl⟩
    exact ⟨⟨u, hu, rfl⟩, fun s => by rw [← towerClass_theta n w h, hθ s, map_zero]⟩

/-- The components of a fixed degree of a family of boundaries. -/
private theorem mem_vertexBoundaries_of_sum {d : ℤ} {x : MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε}
    (hx : x ∈ classPiece n w ε d) (z : Fin m → MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε)
    (hz : ∀ s t, arcTheta n w ε s * z t = arcTheta n w ε t * z s)
    (hsum : ∑ s, arcPi n w ε s * z s = x) : x ∈ vertexBoundaries n w ε d := by
  obtain ⟨p, hp, rfl⟩ := (mem_classPiece_iff n w).1 hx
  choose q hq using fun s => Ideal.Quotient.mk_surjective (z s)
  set I := innerIdeal n w ε
  set ωc := fun (c : ℤ) (f : MvPolynomial (Mark w) ℚ) =>
    weightedHomogeneousComponent (fun _ : Mark w => (2 : ℤ)) c f with hω
  have hne : ∀ s j', secondMark w j' ≠ outerMark w s := fun s => by
    rw [outerMark_apply]
    exact secondMark_ne_zero w s
  have hθd : ∀ s, IsWeightedHomogeneous (fun _ : Mark w => (2 : ℤ))
      (rowPair n w X ε (outerMark w s)).2 (2 : ℤ) := fun s =>
    (hasDegree_rowPair_snd n w ε (outerMark w s)).congr
      (by rw [wideShift_of_forall_ne w ε _ (hne s), add_zero])
  have hπd : ∀ s, IsWeightedHomogeneous (fun _ : Mark w => (2 : ℤ))
      (rowPair n w X ε (outerMark w s)).1 (2 * n : ℤ) := fun s =>
    (hasDegree_rowPair_fst n w ε (outerMark w s)).congr
      (by rw [wideShift_of_forall_ne w ε _ (hne s), sub_zero])
  have hmul : ∀ (f g : MvPolynomial (Mark w) ℚ) (e c : ℤ),
      IsWeightedHomogeneous (fun _ : Mark w => (2 : ℤ)) g e →
      ωc c (g * f) = g * ωc (c - e) f := fun f g e c hg => by
    rw [hω]
    simp only
    rw [mul_comm, weightedHomogeneousComponent_mul_of_isWeightedHomogeneous _ hg, mul_comm]
  refine (mem_vertexBoundaries_iff n w).2
    ⟨fun s => Ideal.Quotient.mk I (ωc (d - 2 * n) (q s)), fun s => ?_, fun s t => ?_, ?_⟩
  · exact (mem_classPiece_iff n w).2 ⟨_, weightedHomogeneousComponent_isWeightedHomogeneous
      (w := fun _ : Mark w => (2 : ℤ)) (d - 2 * n) (q s), rfl⟩
  · have h1 := hz s t
    rw [← hq s, ← hq t, arcTheta, arcTheta, ← map_mul, ← map_mul, Ideal.Quotient.eq] at h1
    have h2 := weightedHomogeneousComponent_mem_innerIdeal n w ε h1 (d - 2 * n + 2)
    change ωc (d - 2 * n + 2) _ ∈ I at h2
    simp only [hω, map_sub] at h2
    rw [arcTheta, arcTheta, ← map_mul, ← map_mul, Ideal.Quotient.eq]
    have e1 := hmul (q t) _ 2 (d - 2 * n + 2) (hθd s)
    have e2 := hmul (q s) _ 2 (d - 2 * n + 2) (hθd t)
    simp only [hω, add_sub_cancel_right] at e1 e2
    rwa [e1, e2] at h2
  · rw [← Finset.sum_congr rfl fun s _ => congrArg (arcPi n w ε s * ·) (hq s)] at hsum
    simp only [arcPi, ← map_mul, ← map_sum, Ideal.Quotient.eq] at hsum ⊢
    have h2 := weightedHomogeneousComponent_mem_innerIdeal n w ε hsum d
    rw [map_sub, map_sum, hp.weightedHomogeneousComponent_same] at h2
    have e := fun s => hmul (q s) _ (2 * n : ℤ) d (hπd s)
    simp only [hω] at e
    simp only [e] at h2
    refine Eq.trans ?_ (Ideal.Quotient.eq.2 h2)
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ => (map_mul _ _ _).symm

/-- **The boundaries of a resolution are the cycles that no map of bimodules into the
polynomials detects.** -/
theorem towerClass_mem_vertexBoundaries_iff (hn : 0 < n) (h : r = resolved w ε) {d : ℤ}
    {u : (resolvedTower r).carrier}
    (hu : u ∈ (resolvedTower r).piece (d - (wideLetters r).length) 0) :
    towerClass n w ε r u ∈ vertexBoundaries n w ε d ↔
      (∀ s, (resolvedTower r).theta s u = 0) ∧ (resolvedTower r).IsUndetected n u := by
  constructor
  · intro hb
    obtain ⟨z, -, hz, hsum⟩ := (mem_vertexBoundaries_iff n w).1 hb
    choose y hy using fun s => (bijective_towerClass n w h).2 (z s)
    have himg : u ∈ rowImage (resolvedTower r).theta ((resolvedTower r).arcOp n) := by
      refine ⟨y, fun s t => (bijective_towerClass n w h).1 ?_, (bijective_towerClass n w h).1 ?_⟩
      · rw [towerClass_theta n w h, towerClass_theta n w h, hy, hy, hz s t]
      · rw [map_sum]
        simp only [towerClass_arcOp n w h, hy, hsum]
    refine ⟨fun s => apply_eq_zero_of_mem_rowImage
      ((resolvedTower r).theta_comp_arcOp_comm n) ?_ himg s,
      isUndetected_of_mem_rowImage hn himg⟩
    rw [Finset.sum_congr rfl fun i _ => (resolvedTower r).theta_comp_arcOp n i]
    exact (isBalanced_regular ℚ m n).bsOn (wideLetters r)
  · rintro ⟨hθ, hund⟩
    obtain ⟨y, hy, hsum⟩ := isDetected_bsOn_regular n m (wideLetters r) u hθ hund
    refine mem_vertexBoundaries_of_sum n w ((mem_classPiece_iff_exists n w h).2 ⟨u, hu, rfl⟩)
      (fun s => towerClass n w ε r (y s)) (fun s t => ?_) ?_
    · rw [← towerClass_theta n w h, ← towerClass_theta n w h, hy s t]
    · rw [← hsum, map_sum]
      simp only [towerClass_arcOp n w h]

/-! ### The edges -/

/-- At a generator the map of the edge is the map to the oriented resolution. -/
theorem towerClass_resolvedCounit (j : Fin w.length) (hw : (w.get j).2 = true)
    {r₁ r₂ : List (Fin (m - 1) × Bool)}
    (hdst : r₁ ++ ((w.get j).1, false) :: r₂ = resolved w ε)
    (u : (resolvedTower (r₁ ++ ((w.get j).1, true) :: r₂)).carrier) :
    towerClass n w ε _ (resolvedCounit (w.get j).1 r₂ r₁ u) =
      edgeMap n w ε j (towerClass n w (Function.update ε j (w.get j).2) _ u) := by
  rw [towerClass_apply, towerClass_apply, edgeMap_mk, if_pos hw, one_mul, Ideal.Quotient.eq,
    ← resolvedIdeal_resolved n w ε, ← hdst]
  exact resolvedPoly_resolvedCounit (w.get j).1 r₁ r₂ (markOf w) u

/-- At the inverse of a generator the map of the edge is the map to the wide edge. -/
theorem towerClass_resolvedUnit (j : Fin w.length) (hw : (w.get j).2 = false)
    {r₁ r₂ : List (Fin (m - 1) × Bool)} (hr₁ : r₁.length = (j : ℕ))
    (hdst : r₁ ++ ((w.get j).1, true) :: r₂ = resolved w ε)
    (u : (resolvedTower (r₁ ++ ((w.get j).1, false) :: r₂)).carrier) :
    towerClass n w ε _ (resolvedUnit (w.get j).1 r₂ r₁ u) =
      edgeMap n w ε j (towerClass n w (Function.update ε j (w.get j).2) _ u) := by
  rw [towerClass_apply, towerClass_apply, edgeMap_mk, Ideal.Quotient.eq]
  have h := resolvedPoly_resolvedUnit (w.get j).1 r₁ r₂ (markOf w) u
  rw [show resolvedIdeal (r₁ ++ ((w.get j).1, true) :: r₂) (markOf w) = innerIdeal n w ε by
    rw [hdst, resolvedIdeal_resolved], hr₁, markOf_val, markOf_val_succ] at h
  simp only [hw, Bool.false_eq_true, if_false]
  exact h

end Rasmussen

end KhovanovRozansky
