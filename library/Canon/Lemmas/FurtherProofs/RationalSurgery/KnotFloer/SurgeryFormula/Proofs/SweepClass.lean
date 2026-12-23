/-
The homotopy of a sweep in terms of the maps of the classes.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.WeightedSums
import Canon.Lemmas.KnotFloer.SurgeryFormula.LevelTriangles
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.ClassComparison
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalIdentity

/-!
# A sweep and the class maps

With the levels of the knot those of the cores moved by a constant, the class map of a label `t`
counts at the corner of the residue of `t` the selected triangles of the level `t / q` less the
constant.  So its coefficients at `z` are the counts of the number of the label, and the selected
triangles of `t + N` at the next corner are those of that number moved by `N`: a sweep makes the
coefficients at `z`, followed by its map, homotopic below `N₀` to the second map on the label.
Every residue has a window, and the one after it in the windows is its residue moved by `N`.

## Main results

* `KnotFloer.SurgeryFormula.exists_next_residue`: the corners of a residue.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.exists_sweep_classMap`: the homotopy of one label.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Finsupp HeegaardFloer HeegaardFloer.CurveFamily Manifold3 Manifold3.TunnelFilling
  FloerAnalysis FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
  FloerAnalysis.Weighted FloerAnalysis.FlavourLevels
open FloerAnalysis.Isotopy (IsBand)
open FloerAnalysis.Degeneration (Gen Disc)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

/-- **The next residue.**  The residue moved by `N` is one window further on. -/
theorem exists_next_residue {q : ℕ} (hq : 0 < q) {N : ℤ} (h : IsCoprime (q : ℤ) N) (r : Fin q) :
    ∃ r' : Fin q, (∀ t : ℤ, t % q = (r : ℕ) → (t + N) % q = (r' : ℕ)) ∧
      (strandWindow q N (r' : ℕ) - strandWindow q N (r : ℕ) - 1) % (q : ℤ) = 0 := by
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have h0 := Int.emod_nonneg (((r : ℕ) : ℤ) + N) hqz.ne'
  have h1 := Int.emod_lt_of_pos (((r : ℕ) : ℤ) + N) hqz
  refine ⟨⟨((((r : ℕ) : ℤ) + N) % q).toNat, by omega⟩, fun t ht => ?_, ?_⟩
  · rw [Int.toNat_of_nonneg h0, Int.add_emod, ht, Int.add_emod_emod]
  · refine Int.emod_eq_zero_of_dvd ?_
    have e := strandWindow_spec h (((r : ℕ) : ℤ) + N)
    simp only [strandWindow, strandTurns] at e ⊢
    rw [Int.toNat_of_nonneg h0, Int.emod_def]
    have g := Int.gcd_eq_gcd_ab (q : ℤ) N
    rw [Int.isCoprime_iff_gcd_eq_one.1 h] at g
    push_cast at g
    exact ⟨-(Int.gcdA q N) - (((r : ℕ) : ℤ) + N) / q * Int.gcdB q N, by linear_combination -g⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β γ : Fin d → Circle → S} {w z : S}
  {K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- The selected triangles of a level, counted by the multiplicity at `w`, are all the triangles
of the number of that level. -/
theorem natCard_selected_eq (hw : w ∉ circleSet α ∧ w ∉ circleSet β ∧ w ∉ circleSet γ)
    {A : SymmetricProductSpace S d → ℤ}
    {q : ℤ} (hq : q ≠ 0) (a r l : ℤ) (x : Gen α β) (θ : Gen β γ) (v : Gen α γ) (j : ℤ) :
    Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K
        (LevelTriangles.selection (range ∘ α) (range ∘ β) (range ∘ γ) w z A l) x.1 θ.1 v.1 //
      IsTriangleMultiplicity w u.1.1.1 j} =
    Nat.card {u : Weighted.Triangle α β γ K x θ v // IsTriangleMultiplicity w u.1.1 j ∧
      ∃ k, IsTriangleMultiplicity z u.1.1 k ∧ q * (k - j + A v.1 + a) + r = q * (l + a) + r} := by
  have hoff : ∀ {p : S}, (p ∉ circleSet α ∧ p ∉ circleSet β ∧ p ∉ circleSet γ) →
      (∀ k, p ∉ (range ∘ α) k) ∧ (∀ k, p ∉ (range ∘ β) k) ∧ ∀ k, p ∉ (range ∘ γ) k := fun h =>
    ⟨fun k hk => h.1 (mem_iUnion.2 ⟨k, hk⟩), fun k hk => h.2.1 (mem_iUnion.2 ⟨k, hk⟩),
      fun k hk => h.2.2 (mem_iUnion.2 ⟨k, hk⟩)⟩
  refine Nat.card_congr ⟨fun u => ⟨u.1.1, u.2, ?_⟩, fun u => ⟨⟨u.1, ?_⟩, u.2.1⟩,
    fun u => rfl, fun u => rfl⟩
  · obtain ⟨m, k, hm, hk, he⟩ := u.1.2
    obtain rfl : m = j := (existsUnique_isTriangleMultiplicity (hoff hw).1 (hoff hw).2.1
      (hoff hw).2.2 u.1.1.1.1).unique hm u.2
    exact ⟨k, hk, by rw [he]; ring⟩
  · obtain ⟨k, hk, he⟩ := u.2.2
    refine ⟨j, k, u.2.1, hk, ?_⟩
    have e : q * (k - j + A v.1 + a) = q * (l + a) := by linarith
    linarith [mul_left_cancel₀ hq e]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {L₀ : Knot.Link (𝓡 3) Y 1}
  {t₀ : ℕ} {T : Knot.Tube L₀} {φ : Fin t₀ → E3 → Y} {ι : S → Y} {F : WindingFrame S (t₀ + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ} {ε b η : ℝ} {L : ℤ → ℝ → ℝ} {δ : Circle → S}
  {Hb : Fin (t₀ + 1) → ℝ → ℝ} {a : ℕ}
  {K₀ K₃ : ℂ → ∀ x : SymmetricProductSpace S (t₀ + 1),
    TangentSpace 𝓘(ℝ, Fin (t₀ + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t₀ + 1) → ℂ) x}
  {N₀ : ℕ} {kz c₀ : Gen F.lower F.core → Gen F.lower F.core → ℤ → ZMod 2}
  {cb : Gen F.lower (fractionalFamily F δ) → Gen F.lower (fractionalFamily F δ) → ℤ → ZMod 2}
  {r r' : Fin q} {θ θ' : Gen (fractionalFamily F δ) F.core}

/-- **One label of a sweep in the class maps.**  If the counts `kz` carry the counts at `z` of the
number `t` at the corner `θ` to those at `w` of `t + N` at `θ'` up to homotopy for every
labelling, then they carry the coefficients at `z` of the class map of a label to the selected
counts at the next corner. -/
theorem IsFractionalSystem.exists_sweep_classMap
    (D : IsFractionalSystem T φ ι F a₀ δ₀ σ q N ε b η L δ) (hmid : IsMiddleCluster F q a ε b L)
    (hsweep : ∀ (lab : Gen F.lower (fractionalFamily F δ) → ℤ)
      (fz fh : Gen F.lower (fractionalFamily F δ) → Gen F.lower F.core → ℤ → ZMod 2) (t : ℤ),
      (∀ x x', ∀ n < (N₀ : ℤ), cb x x' n ≠ 0 → lab x = lab x') →
      (∀ x v, lab x = t → ∀ j < (N₀ : ℤ), fz x v j =
        (Nat.card {u : Weighted.Triangle F.lower (fractionalFamily F δ) F.core K₀ x θ v //
          IsTriangleMultiplicity F.zPoint u.1.1 j ∧ ∃ k, IsTriangleMultiplicity F.wPoint u.1.1 k ∧
            q * (j - k + F.coreGrading Hb v.1 + a) + (r : ℕ) = t} : ZMod 2)) →
      (∀ x v, lab x = t → ∀ j < (N₀ : ℤ), fh x v j =
        (Nat.card {u : Weighted.Triangle F.lower (fractionalFamily F δ) F.core K₃ x θ' v //
          IsTriangleMultiplicity F.wPoint u.1.1 j ∧ ∃ k, IsTriangleMultiplicity F.zPoint u.1.1 k ∧
            q * (k - j + F.coreGrading Hb v.1 + a) + (r' : ℕ) = t + N} : ZMod 2)) →
      ∃ H : {x // lab x = t} → Gen F.lower F.core → ℤ → ZMod 2, (∀ x v n, n < 0 → H x v n = 0) ∧
        ∀ (x : {x // lab x = t}) v, ∀ n < (N₀ : ℤ),
          convolve (fun x : {x // lab x = t} => fz x) kz x v n + fh x v n =
            convolve (fun x x' : {x // lab x = t} => cb x x') H x v n + convolve H c₀ x v n)
    (hnn : ∀ {x v} (u : Weighted.Triangle F.lower (fractionalFamily F δ) F.core K₀ x θ v) k,
      IsTriangleMultiplicity F.wPoint u.1.1 k → 0 ≤ k)
    {lab : Gen F.lower (fractionalFamily F δ) → ℤ}
    (hlab : ∀ x x', ∀ n < (N₀ : ℤ), cb x x' n ≠ 0 → lab x = lab x') {t : ℤ}
    (ht : t % q = (r : ℕ)) (ht' : (t + N) % q = (r' : ℕ)) {G : Type*}
    (e₀ : Gen F.lower F.core ≃ G) {A : G → ℤ} {κ : ℤ}
    (hA : ∀ v, A (e₀ v) = F.coreGrading Hb v.1 + κ)
    {f : ({x // lab x = t} →₀ FU) →ₗ[FU] (G →₀ FU)}
    (hf : ∀ (x : {x // lab x = t}) v (k : ℕ), (f (single x 1) (e₀ v)).coeff (single 0 k) =
      (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ F.lower)
          (range ∘ fractionalFamily F δ) (range ∘ F.core) K₀
          (LevelTriangles.selection (range ∘ F.lower) (range ∘ fractionalFamily F δ)
            (range ∘ F.core) F.wPoint F.zPoint (F.coreGrading Hb) (t / q - κ))
          x.1.1 θ.1 v.1 //
        IsTriangleMultiplicity F.wPoint u.1.1.1 (k : ℤ)} : ZMod 2))
    {eh : Gen F.lower (fractionalFamily F δ) → Gen F.lower F.core → ℤ → ZMod 2}
    (heh : ∀ x v, lab x = t → ∀ j < (N₀ : ℤ), eh x v j =
      (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ F.lower)
          (range ∘ fractionalFamily F δ) (range ∘ F.core) K₃
          (LevelTriangles.selection (range ∘ F.lower) (range ∘ fractionalFamily F δ)
            (range ∘ F.core) F.wPoint F.zPoint (F.coreGrading Hb) ((t + N) / q - κ))
          x.1 θ'.1 v.1 //
        IsTriangleMultiplicity F.wPoint u.1.1.1 j} : ZMod 2)) :
    ∃ H : {x // lab x = t} → Gen F.lower F.core → ℤ → ZMod 2, (∀ x v n, n < 0 → H x v n = 0) ∧
      ∀ (x : {x // lab x = t}) v, ∀ n < (N₀ : ℤ),
        convolve (coeffCounts f e₀ fun g => A g - t / q) kz x v n + eh x v n =
          convolve (fun x x' : {x // lab x = t} => cb x x') H x v n + convolve H c₀ x v n := by
  classical
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast D.strands.pos.ne'
  have hoff : ∀ {p : S}, p = F.zPoint ∨ p = F.wPoint →
      p ∉ circleSet F.lower ∧ p ∉ circleSet (fractionalFamily F δ) ∧ p ∉ circleSet F.core := by
    intro p hp
    obtain ⟨s, hs, h0, rfl⟩ : ∃ s : ℝ, |s| ≤ 1 / 4 ∧ s ≠ 0 ∧ F.band F.μ (F.s₀, s) = p := by
      rcases hp with rfl | rfl
      exacts [⟨1 / 4, by norm_num, by norm_num, rfl⟩, ⟨-(1 / 4), by norm_num, by norm_num, rfl⟩]
    have := D.point_notMem hs h0 fun j => hmid.radius_ne D.strands.pos j hs
    exact ⟨fun h => this (Or.inl (Or.inl h)), fun h => this (Or.inl (Or.inr h)),
      fun h => this (Or.inr h)⟩
  have hE : ∀ {E : ℤ} {s : Fin q}, E % q = (s : ℕ) →
      (q : ℤ) * (E / q - κ + a) + (s : ℕ) = E - q * (κ - a) := fun {E s} h => by
    linear_combination -h + Int.mul_ediv_add_emod E q
  refine Exists.elim (hsweep (fun x => lab x - q * (κ - a))
    (fun x v j => if h : lab x = t then coeffCounts f e₀ (fun g => A g - t / q) ⟨x, h⟩ v j else 0)
    eh (t - q * (κ - a)) (fun x x' n hn h => congrArg (· - _) (hlab x x' n hn h))
    (fun x v hx j _ => ?_) (fun x v hx j hj => ?_)) fun H ⟨nH, hH⟩ => ?_
  · have hx' : lab x = t := by omega
    rw [dif_pos hx', coeffCounts]
    simp only [hA]
    set k₀ : ℤ := j + (F.coreGrading Hb v.1 + κ - t / q)
    have hiff : ∀ u : Weighted.Triangle F.lower (fractionalFamily F δ) F.core K₀ x θ v,
        (IsTriangleMultiplicity F.zPoint u.1.1 j ∧ ∃ k, IsTriangleMultiplicity F.wPoint u.1.1 k ∧
          q * (j - k + F.coreGrading Hb v.1 + a) + (r : ℕ) = t - q * (κ - a)) ↔
        IsTriangleMultiplicity F.wPoint u.1.1 k₀ ∧ IsTriangleMultiplicity F.zPoint u.1.1 j := by
      refine fun u => ⟨fun ⟨hj, k, hk, he⟩ => ⟨?_, hj⟩,
        fun ⟨hk, hj⟩ => ⟨hj, k₀, hk, ?_⟩⟩
      · rw [← hE ht] at he
        have := mul_left_cancel₀ hqz (add_right_cancel he)
        rwa [show k₀ = k by omega]
      · rw [← hE ht]
        congr 2
        omega
    split_ifs with h0
    · rw [hf ⟨x, hx'⟩ v k₀.toNat, Int.toNat_of_nonneg h0,
        natCard_selected_eq (hoff (Or.inr rfl)) hqz a (r : ℕ)]
      refine congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun u => ?_))
      rw [hiff]
      refine and_congr_right fun hm => ⟨fun ⟨k, hk, he⟩ => ?_, fun hj => ⟨j, hj, ?_⟩⟩
      · have := mul_left_cancel₀ hqz (add_right_cancel he)
        rwa [show j = k by omega]
      · congr 2
        omega
    · rw [Nat.card_eq_zero.2 (Or.inl ⟨fun u => h0 (hnn u.1 k₀ ((hiff u.1).1 u.2).1)⟩),
        Nat.cast_zero]
  · have hx' : lab x = t := by omega
    rw [heh x v hx' j hj, natCard_selected_eq (hoff (Or.inr rfl)) hqz a (r' : ℕ),
      hE ht', show t + N - q * (κ - a) = t - q * (κ - a) + N by ring]
  · let e : {x // lab x = t} ≃ {x // lab x - q * (κ - a) = t - q * (κ - a)} :=
      Equiv.subtypeEquivRight fun x => ⟨fun h => by omega, fun h => by omega⟩
    refine ⟨fun x => H (e x), fun x => nH (e x), fun x v n hn => ?_⟩
    refine Eq.trans ?_ ((hH (e x) v n hn).trans ?_)
    · simp only [convolve]
      refine congrArg (· + _) (finsum_congr fun y => Finset.sum_congr rfl fun k _ => ?_)
      simp only [show lab (e x).1 = t from x.2, dite_true]
      rfl
    · simp only [convolve]
      refine congrArg₂ (· + ·) ?_ rfl
      exact (finsum_comp_equiv e (f := fun y : {x // lab x - q * (κ - a) = t - q * (κ - a)} =>
        ∑ k ∈ Finset.Icc 0 n, cb x.1 y.1 k * H y v (n - k))).symm

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
