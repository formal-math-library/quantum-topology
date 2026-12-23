/-
Lemmas only: the domains of triangles of low index are bounded.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Edges.Proofs.BlockGuard
import Canon.Lemmas.FloerAnalysis.HS.MultiDataExists
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.OldClasses

/-!
# The domains of triangles of low index

Let the first or the second corner of some triangles be a torsion generator of two families of a
block.  Two classes with the same corners then differ by a loop at the last corner and periodic
domains of the block, whatever their indices are.  So under a guard of the block at the last corner
larger domains have larger index, also when constants are added, and by Dickson's lemma the domains
of index at most zero that are nowhere negative are bounded.

## Main definitions

* `FurtherProofs.NeckTriangles.HasCornerLoops`: triangles that differ by loops at the last corner.

## Main results

* `FurtherProofs.NeckTriangles.HasCornerLoops.of_second`,
  `FurtherProofs.NeckTriangles.HasCornerLoops.of_first`: triangles with a torsion corner.
* `FurtherProofs.NeckTriangles.HasCornerLoops.exists_bound`: the bound for three corners.
* `FurtherProofs.NeckTriangles.exists_hasLowTriangleBound`,
  `FurtherProofs.NeckTriangles.exists_hasLowTriangleBound_of_first`: the bounds for a triple.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FurtherTheory.FloerNaturality
open FloerTheory (mem_offCurves_of_notMem)

noncomputable section

namespace FurtherProofs.NeckTriangles

variable {n : ℕ} {D : MultiDiagram n} {i j l : Fin n} {B : AddSubgroup (D.Surface → ℤ)}
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}

/-- Classes of triangles with the corners `x`, `y`, `v` differ by loops at the last corner and
members of `B`. -/
def HasCornerLoops (B : AddSubgroup (D.Surface → ℤ)) (x : D.Generator i j) (y : D.Generator j l)
    (v : D.Generator i l) : Prop :=
  ∀ (ψ₀ ψ : D.TriClass x y v) (μ₀ μ : ℤ) (f₀ f : D.Surface → ℤ),
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ₀ μ₀ →
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
    HS.IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ₀ f₀ →
    HS.IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ f →
    ∃ (φ : D.DiscClass v v) (m : ℤ) (g : D.Surface → ℤ), ∃ P ∈ B,
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) φ (μ - μ₀ + 2 * m) ∧
      IsDomain (range ∘ D.curve i) (range ∘ D.curve l) φ g ∧
      ∀ q ∉ ⋃ a, familySet D.curve a, g q + P q = f q - f₀ q + m

namespace HasCornerLoops

variable (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)

include hij hjl hil

/-- Classes differ by loops at the last corner when their jumps across the second family can be
changed by members of `B`. -/
theorem of_jumps (h : ∀ (ψ₀ : D.TriClass x y v) (μ₀ : ℤ) (f₀ : D.Surface → ℤ),
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ₀ μ₀ →
    HS.IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ₀ f₀ → ∀ p : Fin D.d → ℤ,
    ∃ (ψ₁ : D.TriClass x y v) (e : D.Surface → ℤ) (m : ℤ), (fun q => e q - m) ∈ B ∧
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ₁
        (2 * m + μ₀) ∧
      HS.IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ₁ (e + f₀) ∧
      ∀ k t, (∀ m, D.curve j k (Circle.exp t) ∉ range (D.curve i m)) →
        (∀ m, D.curve j k (Circle.exp t) ∉ range (D.curve l m)) →
          HasJump e (D.curve j k) t (p k)) : HasCornerLoops B x y v := by
  intro ψ₀ ψ μ₀ μ f₀ f hμ₀ hμ hf₀ hf
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have hc := D.isCurveFamily_curve l
  have hbc := (D.pair j l hjl).crosses
  choose t hti htl using fun k => HS.exists_angle_notMem_two ha hb hc (D.pair j i hij.symm).crosses
    hbc k
  choose p hp using fun k => HS.exists_hasJump_second ha hb hc hf (hti k) (htl k)
  choose p₀ hp₀ using fun k => HS.exists_hasJump_second ha hb hc hf₀ (hti k) (htl k)
  obtain ⟨ψ₁, e, m, he, hμ₁, hf₁, hj⟩ := h ψ₀ μ₀ f₀ hμ₀ hf₀ fun k => p k - p₀ k
  obtain ⟨φ, hφ, hφm⟩ := HS.exists_class_difference_second ha hb hc (D.pair i j hij).crosses hbc
    (D.pair i l hil).crosses x.2.1 x.2.2 y.2.1 y.2.2 v.2.1 v.2.2 v.2.1 v.2.2 hμ₁ hμ hf₁ hf
    fun k => ⟨t k, p k, hti k, htl k, hp k, by
      simpa using (hj k (t k) (hti k) (htl k)).add (hp₀ k)⟩
  obtain ⟨g, hg⟩ := exists_isDomain φ
  refine ⟨φ, -m, g, _, he, ?_, hg, fun r hr => ?_⟩
  · convert hφ using 1
    ring
  · have hoff : ∀ a k, r ∉ range (D.curve a k) := fun a k h =>
      hr (mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨k, h⟩⟩)
    have := (hg r (mem_offCurves_of_notMem (hoff i) (hoff l)) _).1
      (hφm r (hoff i) (hoff j) (hoff l))
    simp only [Pi.add_apply] at this ⊢
    omega

variable {T : Set (Fin n)} (hk : D.k = 1) (m₀ : Fin D.k) (hT : IsBlock D T) (hj : j ∈ T)

include hk hT hj

/-- **Triangles whose second corner is a torsion generator of a block** differ by loops. -/
theorem of_second (hl : l ∈ T)
    (hy : IsTorsionGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m₀) y) :
    HasCornerLoops (blockDomains D T) x y v := by
  refine of_jumps hij hjl hil fun ψ₀ μ₀ f₀ hμ₀ hf₀ p => ?_
  obtain ⟨π, e, hν, he, hπ⟩ := (exists_torsionLoop hk m₀ hjl (hT j hj l hl) hy p).1
  exact ⟨spliceSecond π ψ₀, e, e (D.w m₀), sub_const_mem_blockDomains hk m₀ hjl hj hl he,
    Polygon.isTriangleIndex_spliceSecond (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
      (D.isCurveFamily_curve l) (D.pair i j hij).crosses (D.pair j l hjl).crosses
      (D.pair i l hil).crosses hν hμ₀,
    fun w h₁ h₂ h₃ => isTriangleMultiplicity_spliceSecond (a := range ∘ D.curve i)
      (b := range ∘ D.curve j) (c := range ∘ D.curve l) h₁ h₂ h₃
      ((he w (mem_offCurves_of_notMem h₂ h₃) _).2 rfl) (hf₀ w h₁ h₂ h₃),
    fun k t _ => hπ k t⟩

/-- **Triangles whose first corner is a torsion generator of a block** differ by loops. -/
theorem of_first (hi : i ∈ T)
    (hx : IsTorsionGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m₀) x) :
    HasCornerLoops (blockDomains D T) x y v := by
  refine of_jumps hij hjl hil fun ψ₀ μ₀ f₀ hμ₀ hf₀ p => ?_
  obtain ⟨π, e, hν, he, hπ⟩ := (exists_torsionLoop hk m₀ hij (hT i hi j hj) hx p).2
  exact ⟨spliceFirst π ψ₀, e, e (D.w m₀), sub_const_mem_blockDomains hk m₀ hij hi hj he,
    Polygon.isTriangleIndex_spliceFirst (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
      (D.isCurveFamily_curve l) (D.pair i j hij).crosses (D.pair j l hjl).crosses
      (D.pair i l hil).crosses hν hμ₀,
    fun w h₁ h₂ h₃ => isTriangleMultiplicity_spliceFirst (a := range ∘ D.curve i)
      (b := range ∘ D.curve j) (c := range ∘ D.curve l) h₁ h₂ h₃
      ((he w (mem_offCurves_of_notMem h₁ h₂) _).2 rfl) (hf₀ w h₁ h₂ h₃),
    fun k t h _ => hπ k t h⟩

omit hij hjl hil hk hT hj in
/-- **Comparable domains.**  Under a guard a domain with the constant `e₀` added that is nowhere
more than another with `e` added, of no larger index and the same parity, equals it. -/
theorem eq_of_le (h : HasCornerLoops B x y v) {S : Set (D.Generator i l)}
    (hS : HasDomainGuard D B ∅ S) (hv : v ∈ S) {ψ₀ ψ : D.TriClass x y v} {μ₀ μ e₀ e s : ℤ}
    {f₀ f : D.Surface → ℤ}
    (hμ₀ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ₀ μ₀)
    (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ)
    (hf₀ : HS.IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ₀ f₀)
    (hf : HS.IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ f)
    (hs : μ₀ + 2 * e₀ = μ + 2 * e + 2 * s) (hs0 : 0 ≤ s)
    (hff : ∀ q ∉ ⋃ a, familySet D.curve a, f₀ q + e₀ ≤ f q + e) :
    ∀ q ∉ ⋃ a, familySet D.curve a, f₀ q + e₀ = f q + e ∧ s = 0 := by
  obtain ⟨φ, c, g, P, hP, hφ, hg, he⟩ := h ψ₀ ψ μ₀ μ f₀ f hμ₀ hμ hf₀ hf
  have key := hS v hv φ (e₀ - e - s + c) g P hP (by convert hφ using 1; omega) hg
    (fun p hp => absurd hp (notMem_empty p)) fun p hp => by
      have := hff p hp
      rw [he p hp]
      omega
  intro q hq
  have h₁ := key q hq
  have h₂ := hff q hq
  rw [he q hq] at h₁
  omega

omit hk hT hj in
/-- **The bound for three corners.**  Under a guard the domains of index at most zero that are
nowhere negative are bounded, with constants added. -/
theorem exists_bound (h : HasCornerLoops B x y v) {S : Set (D.Generator i l)}
    (hS : HasDomainGuard D B ∅ S) (hv : v ∈ S) :
    ∃ N : ℕ, ∀ (ψ : D.TriClass x y v) (f : D.Surface → ℤ) (μ m : ℤ),
      HS.IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ f →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
      μ + 2 * m ≤ 0 → (∀ p ∉ ⋃ a, familySet D.curve a, 0 ≤ f p + m) →
        ∀ p ∉ ⋃ a, familySet D.curve a, f p + m ≤ (N : ℤ) := by
  obtain ⟨Δ⟩ := D.nonempty_multiAnalyticData
  have hoff := Δ.marked_finite_and_off
  have : Finite Δ.marked := hoff.1.to_subtype
  -- every value is one at a marked point
  have hval : ∀ p ∉ ⋃ a, familySet D.curve a, ∃ z : Δ.marked, ∀ {ψ : D.TriClass x y v}
      {f : D.Surface → ℤ}, HS.IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ f →
        f z = f p := fun p hp => by
    obtain ⟨z, hz, hzp⟩ := Δ.meetsEveryRegion p hp
    refine ⟨⟨z, hz⟩, fun {ψ f} hf => ?_⟩
    obtain ⟨F, hF, -, hFf⟩ := D.exists_triangleDomain_of_class hij hjl hil ψ
    have hfF : ∀ q ∉ ⋃ a, familySet D.curve a, f q = F q := fun q hq => (hFf q hq _).1
      (hf q (HasBlockGuard.notMem_range hq i) (HasBlockGuard.notMem_range hq j)
        (HasBlockGuard.notMem_range hq l))
    rw [hfF z (hoff.2 z hz), hfF p hp]
    exact (isPreconnected_connectedComponentIn).constant
      (hF.mono (connectedComponentIn_subset _ _)) hzp (mem_connectedComponentIn hp)
  -- the domains of one parity
  have key : ∀ r : Fin 2, ∃ N : ℕ, ∀ (ψ : D.TriClass x y v) (f : D.Surface → ℤ) (μ m : ℤ) (s : ℕ),
      HS.IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ f →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
      μ + 2 * m = -(2 * s + r.1 : ℤ) → (∀ z : Δ.marked, 0 ≤ f z + m) →
        ∀ z : Δ.marked, f z + m ≤ (N : ℤ) := fun r => by
    let R : Set ((Δ.marked → ℕ) × ℕ) := {q | ∃ (ψ : D.TriClass x y v) (f : D.Surface → ℤ) (μ m : ℤ),
      HS.IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ f ∧
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ ∧
      μ + 2 * m = -(2 * q.2 + r.1 : ℤ) ∧ ∀ z : Δ.marked, f z + m = q.1 z}
    have hR : R.Finite := by
      refine IsAntichain.finite_of_wellQuasiOrdered (r := (· ≤ ·)) ?_ wellQuasiOrdered_le
      rintro ⟨a, s⟩ ⟨ψ, f, μ, m, hf, hμ, hs, ha⟩ ⟨a', s'⟩ ⟨ψ', f', μ', m', hf', hμ', hs', ha'⟩
        hne ⟨hle, hss⟩
      dsimp only at hle hss hs hs' ha ha'
      have hEq := h.eq_of_le hS hv hμ hμ' hf hf' (e₀ := m) (e := m') (s := s' - s) (by omega)
        (by omega) fun q hq => by
          obtain ⟨z, hz⟩ := hval q hq
          rw [← hz hf, ← hz hf', ha z, ha' z]
          exact_mod_cast hle z
      obtain ⟨q, hq⟩ := D.dense_compl_curves.nonempty
      have hw := (hEq q hq).2
      refine hne (Prod.ext (funext fun z => ?_) (show s = s' by omega))
      have := (hEq z (hoff.2 z z.2)).1
      rw [ha z, ha' z] at this
      exact_mod_cast this
    obtain ⟨N, hN⟩ := ((hR.image Prod.fst).biUnion fun a _ => finite_range a).bddAbove
    refine ⟨N, fun ψ f μ m s hf hμ hs hnn z => ?_⟩
    exact (Int.self_le_toNat _).trans (Nat.cast_le.2 (hN (mem_biUnion
      (x := fun z : Δ.marked => (f z + m).toNat) ⟨(_, s), ⟨ψ, f, μ, m, hf, hμ, hs, fun z =>
        (Int.toNat_of_nonneg (hnn z)).symm⟩, rfl⟩ (mem_range_self z))))
  choose N hN using key
  refine ⟨max (N 0) (N 1), fun ψ f μ m hf hμ hm hnn p hp => ?_⟩
  obtain ⟨z, hz⟩ := hval p hp
  rw [← hz hf]
  have hnn' : ∀ z : Δ.marked, 0 ≤ f z + m := fun z => hnn z (hoff.2 z z.2)
  obtain ⟨s, hs | hs⟩ : ∃ s : ℕ, μ + 2 * m = -(2 * s + 0 : ℤ) ∨ μ + 2 * m = -(2 * s + 1 : ℤ) :=
    ⟨((-(μ + 2 * m)) / 2).toNat, by omega⟩
  · exact (hN 0 ψ f μ m s hf hμ hs hnn' z).trans (Nat.cast_le.2 (le_max_left _ _))
  · exact (hN 1 ψ f μ m s hf hμ hs hnn' z).trans (Nat.cast_le.2 (le_max_right _ _))

end HasCornerLoops

section Triple

variable {D : MultiDiagram 3} (hk : D.k = 1) {V : ∀ i j, Set (D.Generator i j)}

include hk

/-- The bound for selected corners whose triangles differ by loops. -/
theorem exists_hasLowTriangleBound_of_hasCornerLoops {B : AddSubgroup (D.Surface → ℤ)}
    (h : ∀ x ∈ V 0 1, ∀ y ∈ V 1 2, ∀ v ∈ V 0 2, HasCornerLoops B x y v)
    (hS : HasDomainGuard D B ∅ (V 0 2)) : ∃ N, HasLowTriangleBound D V N := by
  have : Finite (D.Generator 0 1) := (D.pair 0 1 (by decide)).finite_generator
  have : Finite (D.Generator 1 2) := (D.pair 1 2 (by decide)).finite_generator
  have : Finite (D.Generator 0 2) := (D.pair 0 2 (by decide)).finite_generator
  choose! N hN using fun x hx y hy v hv =>
    (h x hx y hy v hv).exists_bound (by decide) (by decide) (by decide) hS hv
  obtain ⟨L, hL⟩ := Finite.exists_le fun q : D.Generator 0 1 × D.Generator 1 2 × D.Generator 0 2 =>
    N q.1 q.2.1 q.2.2
  exact ⟨L, fun x hx y hy v hv ψ f μ m hf hμ hm hnn p hp =>
    (hN x hx y hy v hv ψ f μ m hf hμ (by rwa [hk, Nat.cast_one, mul_one] at hm) hnn p hp).trans
      (Nat.cast_le.2 (hL (x, y, v)))⟩

variable (m₀ : Fin D.k) {T : Set (Fin 3)} (hT : IsBlock D T) (h1 : 1 ∈ T)

include hT h1

/-- **The bound.**  Under a guard of a block that contains the second and the third family, the
domains of triangles of low index are bounded when the second corners are torsion generators. -/
theorem exists_hasLowTriangleBound (h2 : 2 ∈ T)
    (hV : ∀ y ∈ V 1 2, IsTorsionGenerator (range ∘ D.curve 1) (range ∘ D.curve 2) (D.w m₀) y)
    (hS : HasBlockGuard D T ∅ (V 0 2)) : ∃ N, HasLowTriangleBound D V N :=
  exists_hasLowTriangleBound_of_hasCornerLoops hk (fun _ _ y hy _ _ => .of_second (by decide)
    (by decide) (by decide) hk m₀ hT h1 h2 (hV y hy)) hS

/-- **The bound, turned round.**  The same for a block that contains the first and the second
family, when the first corners are torsion generators. -/
theorem exists_hasLowTriangleBound_of_first (h0 : 0 ∈ T)
    (hV : ∀ x ∈ V 0 1, IsTorsionGenerator (range ∘ D.curve 0) (range ∘ D.curve 1) (D.w m₀) x)
    (hS : HasBlockGuard D T ∅ (V 0 2)) : ∃ N, HasLowTriangleBound D V N :=
  exists_hasLowTriangleBound_of_hasCornerLoops hk (fun x hx _ _ _ _ => .of_first (by decide)
    (by decide) (by decide) hk m₀ hT h1 h0 (hV x hx)) hS

end Triple

end FurtherProofs.NeckTriangles

end
