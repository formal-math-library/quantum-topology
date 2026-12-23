/-
The map on a class of a twisted curve onto the hook of the knot's complex.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.LevelTriangles
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.FractionalClasses
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.FractionalDiag
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.SurgeryDiagram
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.DiagramPeriodic
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.KnotRigid

/-!
# The hook at the end of the seam

The last step of a seam ends at a twisted curve with `a` left turns.  For a class with one
generator over each generator of the knot's diagram, each on the strand of the class within the
window, the counts of the level `⌊t / q⌋` at the beginnings of the spirals are odd on the diagonal
and steps off it, and steps form no cycle.  So the triangles through the corner of the residue of
`t` give a chain map of the class into the knot complex of level at most `⌊t / q⌋` whose part onto
the hook is bijective.  The odd counts hold for all families near the complex structure.  The
class is such a one when `q a + t` is away from both ends of the window by the bound on the turns;
for labels in one period from `M` on, `M` below minus that bound, some `a` that is bounded
independently of `m` does so.

## Main results

* `KnotFloer.SurgeryFormula.exists_left_turns`: the left turns of every label of a window.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_windowClass`: the class over the generators.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_hookMap`: the map of the class.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.eventually_odd_hook`: the odd counts.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.isAdmissibleDiagram_cores`: at every point.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Function Filter Metric HeegaardFloer HeegaardFloer.CurveFamily Manifold3
  Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery KnotFloer Finsupp

noncomputable section

namespace KnotFloer.SurgeryFormula

/-- **Left turns for every label of a window.**  For labels in `[M, M + n + q m)`, `M` far below,
a bounded number of turns puts `q a + t` at a distance over `C` from both ends of `[0, q m)`. -/
theorem exists_left_turns {q : ℕ} (hq : 0 < q) (n : ℤ) {C M : ℤ} (hC : 0 ≤ C)
    (hM : M + C + |n| ≤ 0) :
    ∃ A₀ m₀ : ℕ, A₀ < m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ t ∈ Ico M (M + (n + q * m)),
      ∃ a : ℕ, a ≤ A₀ ∧ C < q * a + t ∧ q * a + t + C < q * m := by
  have hqz : (1 : ℤ) ≤ q := by exact_mod_cast hq
  refine ⟨(C + 1 - M).toNat + 1, (C + 1 - M).toNat + (2 * C).toNat + q + 3, by omega,
    fun m hm t ht => ?_⟩
  obtain ⟨ht₁, ht₂⟩ := ht
  have hn := le_abs_self n
  have hqm : (m : ℤ) ≤ q * m := le_mul_of_one_le_left (Nat.cast_nonneg m) hqz
  rcases lt_or_ge C t with h | h
  · exact ⟨0, Nat.zero_le _, by simpa using h, by simp; omega⟩
  · have h₁ := Int.lt_ediv_add_one_mul_self (C - t) (show (0 : ℤ) < q by omega)
    have h₂ := Int.ediv_mul_le (C - t) (show (q : ℤ) ≠ 0 by omega)
    have h₀ : 0 ≤ (C - t) / (q : ℤ) := Int.ediv_nonneg (by omega) (by omega)
    have h₃ : (C - t) / (q : ℤ) ≤ C - t := Int.ediv_le_self _ (by omega)
    refine ⟨((C - t) / (q : ℤ)).toNat + 1, by omega, ?_⟩
    push_cast
    rw [Int.toNat_of_nonneg h₀, mul_add, mul_comm (q : ℤ) ((C - t) / (q : ℤ)), mul_one]
    constructor <;> linarith [show (C + 1) + q + C < (m : ℤ) by omega]

namespace IsTwistedSystem

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
private abbrev FU : Type := MvPolynomial (Fin 1) (ZMod 2)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t₀ : ℕ} {T : Knot.Tube K} {φT : Fin t₀ → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → Y}
  {F : WindingFrame S (t₀ + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ}
  {ε b c η φ : ℝ} {γ δ : Circle → S} {Hb : Fin (t₀ + 1) → ℝ → ℝ}
  {M : Fin (t₀ + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ} {Hw : ℝ → ℝ} {x₀ : ℝ} {t : ℤ} [NeZero m]
  (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
  {p : S} (hp : ∀ i, p ∉ circleSet (families F φ γ δ i))
  (hfarBand : ∀ j (r : ℝ × ℝ), |r.2| ≤ 1 / 2 → F.band j r ≠ p)
  {P : Type*} {cP : P → Fin (t₀ + 1)} {X : P → ℝ → ℝ}
  (hX : IsGapPlaces T ι F a₀ δ₀ σ η cP X) (hη : b + ε * q ≤ F.s₀ + η / 2)
  (hrange : ∀ v, generatorStrand F q a Hb t v ∈ Ico (max 0 (-n)) (q * m + min 0 n))
  {k : Fin q} (hk : t % q = ((k : ℕ) : ℤ))
  {L : Type*} {lab : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ fractionalFamily F δ)) → L} {l : L}
  (E : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) ≃ {x // lab x ∈ ({l} : Set L)})
  (hE : ∀ v, torusParam (fractionalFamily F δ) (E v).1.1 =
    largeTuple F.μ a₀ δ₀ q (n + q * m) (twistLevel q n m a ε (b + c)) F.s₀ (torusParam F.core v.1)
      (generatorStrand F q a Hb t v))
  {θ : ↥(torus (range ∘ fractionalFamily F δ) ∩ torus (range ∘ F.core))}
  (hθ : θ.1 = SymmetricProductSpace.mk fun j =>
    fractionalFamily F δ j (spiralCorner F.μ a₀ δ₀ q (n + q * m) k j))
  (hrig : ∀ v : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)),
    WindingFrame.IsRigidOutside (M := D.quadruple p hp) F (torusParam F.core v.1)
      (descentLevel q m a ε (b + c) (descentStrand q a k
        ((generatorStrand F q a Hb t v / q - a : ℤ) : ZMod m)))
      (coreLevel F.s₀ (torusParam F.core v.1 F.μ))
      (spiralHeight F q a ε (b + c) (torusParam F.core v.1) k
        ((generatorStrand F q a Hb t v / q - a : ℤ) : ZMod m)) 0 2 3)
  (Δ : MultiAnalyticData (D.quadruple p hp))

omit [Nonempty S] [NeZero m] in
include D in
/-- **The class over the generators of the knot's diagram.**  Where the turns are at most `B` and
`q a + t` is over `q B + |n|` from both ends of `[0, q m)`, the class of `-(q a + t)` has one
generator over each generator of the knot, on a strand of the window. -/
theorem exists_windowClass {H : Fin (t₀ + 1) → ℝ → ℝ}
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H)
    (hM : F.IsBandLifts Hb M)
    (hHw : IsFractionalLift F a₀ δ₀ q (n + q * m) ε (b + c)
      (twistLevel q n m a ε (b + c)) δ (M F.μ) R Hw)
    {N : ℕ} (hN : (N : ℤ) = n + q * m) {B : ℤ}
    (hB : ∀ ρ, IsCrossingTuple (range ∘ F.lower) F.core ρ → |baseTurns F.s₀ F.μ Hb ρ| ≤ B)
    (hB' : ∀ τ (i : ℤ) x, x ∈ gapInterval a₀ δ₀ → τ F.μ = Circle.exp ((x + i * (2 * π)) / q) →
      IsCrossingTuple (range ∘ F.lower) (fractionalFamily F δ) τ →
      ∃ k : ℤ, |k| ≤ q * B ∧ (q : ZMod N) * ∑ j, turnLabel N (update H F.μ Hw j) (τ j) = k)
    (hlo : q * B + |n| < q * a + t) (hhi : q * a + t + (q * B + |n|) < q * m) :
    (∀ v, generatorStrand F q a Hb t v ∈ Ico (max 0 (-n)) (q * m + min 0 n)) ∧
      ∃ E : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) ≃
          {y : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ fractionalFamily F δ)) //
            (q : ZMod N) * surgeryLabel N (fractionalFamily F δ) (update H F.μ Hw) y =
              ((-(q * a + t) : ℤ) : ZMod N)},
        ∀ v, torusParam (fractionalFamily F δ) (E v).1.1 = largeTuple F.μ a₀ δ₀ q (n + q * m)
          (twistLevel q n m a ε (b + c)) F.s₀ (torusParam F.core v.1)
            (generatorStrand F q a Hb t v) := by
  have hn := le_abs_self n
  have hn' := neg_abs_le n
  have hmin : -|n| ≤ min 0 n := le_min (by linarith [abs_nonneg n]) hn'
  have hmax : max 0 (-n) ≤ |n| := max_le (abs_nonneg n) (by linarith)
  refine ⟨fun v => ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := abs_le.1 (hB _ (isCrossingTuple_torusParam v))
    have h₃ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg q : (0 : ℤ) ≤ q)
    have h₄ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg q : (0 : ℤ) ≤ q)
    simp only [generatorStrand, classStrand, mul_add]
    constructor <;> linarith
  have hsec := D.second
  have hwin := isClassWindow_twistLevel (n := n) D.second.gap.toIsSlotGap D.second.strands.pos
    D.width_pos
    (show |b + c - F.s₀| + ε * q < η by
      rw [abs_of_pos (by linarith [D.radius_lt])]
      linarith [D.lt_gap, D.neg]) D.turns_lt
  rw [← hN] at hwin hsec hHw ⊢
  exact hsec.exists_classEquiv hW hM hHw hwin hB hB' (by linarith) (by linarith) (by linarith)
    (by linarith)

section Counts

variable (hx₀ : x₀ ∈ Ioo (a₀ + δ₀ * (3 / 4)) (a₀ + 2 * π - δ₀ * (3 / 4)))
  {Q K' : Set S} {circ : S → Fin (t₀ + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qd : S → ZMod 4 → S}
  (hfar : HS.IsFarData F.lower F.core Q K' circ lo hi ch qd) (hHK : Disjoint F.halfBands K')
  (hwQ : F.band F.μ (F.s₀, -(3 / 4)) ∈ Q) (hzQ : F.band F.μ (F.s₀, 3 / 4) ∈ Q)
  (hpQ : p ∈ Q) (hpδ : p ∉ circleSet (fractionalFamily F δ))
  (hadmw : IsAdmissibleDiagram univ F.lower F.core {F.band F.μ (F.s₀, -(3 / 4))})
  (hadmz : IsAdmissibleDiagram univ F.lower F.core {F.band F.μ (F.s₀, 3 / 4)})
  (hadmp : IsAdmissibleDiagram univ F.lower F.core {p})
  (hM : F.IsBandLifts Hb M)
  (hHw : IsFractionalLift F a₀ δ₀ q (n + q * m) ε (b + c)
    (twistLevel q n m a ε (b + c)) δ (M F.μ) R Hw)
  (hcut : ∀ i : ℤ, δ (Circle.exp (cutPosition x₀ q i)) ∉ circleSet F.lower)

include hfarBand hX hη hrange hk hE hθ hrig Δ hx₀ hfar hHK hwQ hzQ hpQ hpδ hadmw hadmz hadmp hM hHw
  hcut

/-- **The map of the class at the end of the seam.**  With counts of the level `⌊t / q⌋` and odd
numbers of rigid triangles at the spirals it has bijective part onto the hook. -/
theorem exists_hookMap {Jab Jbc Jac : (D.quadruple p hp).PathOn} {T₀ : ℝ}
    {J : ℂ → ∀ x : SymmetricProductSpace S (t₀ + 1),
      TangentSpace 𝓘(ℝ, Fin (t₀ + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t₀ + 1) → ℂ) x}
    (hfam : IsTriangleFamily (range ∘ (D.quadruple p hp).curve 0)
      (range ∘ (D.quadruple p hp).curve 2) (range ∘ (D.quadruple p hp).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T₀ (show (D.quadruple p hp).FamilyOn from J))
    {Kab Kbc Kac : ℝ → ∀ x : SymmetricProductSpace S (t₀ + 1),
      TangentSpace 𝓘(ℝ, Fin (t₀ + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t₀ + 1) → ℂ) x}
    (hcnt : LevelTriangles.HasCounts (range ∘ F.lower) (range ∘ fractionalFamily F δ)
      (range ∘ F.core) F.wPoint F.zPoint (fun v => F.coreGrading Hb v) (t / q) Kab Kbc Kac J θ)
    (hlab : ∀ x y, minusDifferential (range ∘ F.lower) (range ∘ fractionalFamily F δ)
      (fun _ : Fin 1 => F.wPoint) Kab (single x 1) y ≠ 0 → lab y = lab x)
    (hodd : ∀ v, Odd (rigidTriangles (range ∘ F.lower) (range ∘ fractionalFamily F δ)
      (range ∘ F.core) (fun _ : Fin 1 => p) J (E v).1.1 θ.1 v.1).ncard) :
    ∃ f : ({x // lab x ∈ ({l} : Set L)} →₀ FU) →ₗ[FU]
        (↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) →₀ FU),
      HasLevelLE f (fun v => F.coreGrading Hb v.1) (t / q) ∧
      Function.Bijective (hookPart f (fun v => F.coreGrading Hb v.1) (t / q)) ∧
      (∀ x v (i : ℕ), (f (single x 1) v).coeff (single 0 i) =
        (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ F.lower)
            (range ∘ fractionalFamily F δ) (range ∘ F.core) J
            (LevelTriangles.selection (range ∘ F.lower) (range ∘ fractionalFamily F δ)
              (range ∘ F.core) F.wPoint F.zPoint (fun v => F.coreGrading Hb v) (t / q))
            x.1.1 θ.1 v.1 //
          IsTriangleMultiplicity F.wPoint u.1.1.1 (i : ℤ)} : ZMod 2)) ∧
      f ∘ₗ classPart lab l (minusDifferential (range ∘ F.lower) (range ∘ fractionalFamily F δ)
          (fun _ : Fin 1 => F.wPoint) Kab) =
        minusDifferential (range ∘ F.lower) (range ∘ F.core) (fun _ : Fin 1 => F.wPoint) Kac ∘ₗ
          f := by
  have hpt : ∀ s : ℝ, |s| ≤ 1 / 4 → s ≠ 0 → (∀ i, F.band F.μ (F.s₀, s) ∉ range (F.lower i)) ∧
      (∀ i, F.band F.μ (F.s₀, s) ∉ range (fractionalFamily F δ i)) ∧
      ∀ i, F.band F.μ (F.s₀, s) ∉ range (F.core i) := fun s hs h0 =>
    ⟨fun i h => D.segment_notMem hs (Or.inl (Or.inl (mem_iUnion.2 ⟨i, h⟩))),
      fun i h => D.segment_notMem hs (Or.inr (mem_iUnion.2 ⟨i, h⟩)),
      fun i h => F.notMem_core (hs.trans_lt (by norm_num)) h0 (mem_iUnion.2 ⟨i, h⟩)⟩
  have hcorner : torusParam (fractionalFamily F δ) θ.1 F.μ =
      strandParam a₀ δ₀ q (n + q * m) (q * a + t % q) 0 := by
    rw [congrArg (torusParam (fractionalFamily F δ)) hθ,
      torusParam_mk D.second.isCurveFamily_family, spiralCorner, Function.update_self, hk,
      add_comm ((q : ℤ) * a), mul_comm (q : ℤ) a, D.second.strandParam_add_mul]
  have hq := (D.quadruple p hp).isCurveFamily_curve
  refine hcnt.exists_classMap (hpt _ (by norm_num) (by norm_num))
    (hpt _ (by norm_num) (by norm_num))
    (hq 0) (hq 2) (hq 3) ((D.quadruple p hp).transverse 0 2 (by decide))
    ((D.quadruple p hp).transverse 2 3 (by decide))
    ((D.quadruple p hp).transverse 0 3 (by decide)) hlab E.symm
    (R := fun x y => HookStep F a₀ δ₀ q (n + q * m) (twistLevel q n m a ε (b + c)) δ a x₀ Hb t
      (E.symm x) (E.symm y))
    (fun x => ?_) (fun x y hxy hne => ?_) fun x hx => ?_
  · obtain ⟨v, rfl⟩ := E.surjective x
    rw [E.symm_apply_apply]
    exact (congrArg Nat.cast (D.natCard_selected_self hx₀ hfar hHK hwQ hzQ hpQ hpδ hadmw hadmz hadmp
      hp hfarBand hM hHw hcut hX hη v (hrange v) hk (hrig v) (hE v) hθ Δ hfam)).trans
      (ZMod.natCast_eq_one_iff_odd.2 (hodd v))
  · have hx := hE (E.symm x)
    rw [E.apply_symm_apply] at hx
    refine D.hookStep_of_natCard_ne_zero hx₀ hrange hM hHw hcut (E.symm.injective.ne hxy) hx
      hcorner (fun ψ ⟨u, hu⟩ => ?_) hne
    obtain ⟨f, hfd, hnn, hf⟩ := HS.exists_nonneg_domain_of_mem_triangleModuli Δ (i := 0) (j := 2)
      (l := 3) hfam hu
    exact ⟨f, hfd, hnn, fun w h1 h2 h3 => (hf w (fun h => (mem_iUnion.1 h).elim h1)
      (fun h => (mem_iUnion.1 h).elim h2) (fun h => (mem_iUnion.1 h).elim h3) _).2 rfl⟩
  · exact D.not_transGen_hookStep hx₀ hrange hfar hHK hwQ hzQ hadmw hadmz (E.symm x)
      (Relation.TransGen.lift E.symm (fun _ _ h => h) x x hx)

end Counts

include hfarBand hX hη hrange hk hE hθ hrig

/-- **The odd counts at the spirals** of a class: along families that tend to the complex
structure they hold eventually at every generator. -/
theorem eventually_odd_hook {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 2 < r) (hr' : r ≠ ⊤)
    (hfred : HasTriangleFredholm (range ∘ (D.quadruple p hp).curve 0)
      (range ∘ (D.quadruple p hp).curve 2) (range ∘ (D.quadruple p hp).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 r)
    (hindex : HasTriangleFredholmIndex (range ∘ (D.quadruple p hp).curve 0)
      (range ∘ (D.quadruple p hp).curve 2) (range ∘ (D.quadruple p hp).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 r)
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (D.quadruple p hp).d → ℂ)
        (SymmetricProductSpace (D.quadruple p hp).Surface (D.quadruple p hp).d)}
    (hJ : ∀ i j, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J i j))
    (hlim : ∀ j, Tendsto (fun i => J i j) atTop
      (𝓝 (complexStructurePath (SymmetricProductSpace (D.quadruple p hp).Surface (D.quadruple p
          hp).d))))
    {J' : ℕ → EndomorphismFamily 𝓘(ℝ, Fin (D.quadruple p hp).d → ℂ)
      (SymmetricProductSpace (D.quadruple p hp).Surface (D.quadruple p hp).d)}
    (hfam : ∀ i, IsTriangleFamily (range ∘ (D.quadruple p hp).curve 0)
      (range ∘ (D.quadruple p hp).curve 2) (range ∘ (D.quadruple p hp).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric (J i 0) (J i 1) (J i 2) 1 (J' i))
    (hK : Tendsto J' atTop
      (𝓝 fun _ => complexStructure (SymmetricProductSpace (D.quadruple p hp).Surface (D.quadruple
          p hp).d))) :
    ∀ᶠ i in atTop, ∀ v, Odd (rigidTriangles (range ∘ (D.quadruple p hp).curve 0)
      (range ∘ (D.quadruple p hp).curve 2) (range ∘ (D.quadruple p hp).curve 3)
      (D.quadruple p hp).w (J' i) (E v).1.1 θ.1 v.1).ncard := by
  have : Finite ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) :=
    (finite_generators ((D.quadruple p hp).isCurveFamily_curve 0)
      ((D.quadruple p hp).isCurveFamily_curve 3)
      ((D.quadruple p hp).transverse 0 3 (by decide))).to_subtype
  exact eventually_all.2 fun v => eventually_odd_rigid_spiral D (isCrossingTuple_torusParam v) k
    ((generatorStrand F q a Hb t v / q - a : ℤ) : ZMod m) p hp hfarBand (hrig v) hX hη
    (D.eq_spiral_start hX hη hk (hrange v) (hE v)) hθ (mk_torusParam (c := F.core) v.2.2).symm
    Δ hr hr' hfred hindex hJ hlim hfam hK

end IsTwistedSystem

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {t : ℕ}
  {T : Knot.Tube K} {φT : Fin t → E3 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X}
  {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ}
  {ε b c η φ : ℝ} {γ δ : Circle → S}

/-- **The cores with the lower circles are admissible at every point off them**: in the three-sphere
a periodic domain is constant. -/
theorem IsTwistedSystem.isAdmissibleDiagram_cores
    (D : IsTwistedSystem T φT (Diag.level C ∘ Φ) F a₀ δ₀ σ q n m a
      ε b c η φ γ δ)
    (h : SurfaceCollar (Manifold.sphereOrientation 3) T φT oX C)
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hφ : IsTunnelCharts T.closedTube φT)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φT))
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ) {p : S} (hp : ∀ i, p ∉ circleSet (families F φ γ δ i)) {u : S}
    (hu : u ∉ circleSet F.lower ∪ circleSet F.core) :
    IsAdmissibleDiagram univ F.lower F.core {u} := by
  intro f hf _ y hy
  have h0 := PointedDiagram.IsDiagramOf.eq_zero_of_forall_isNull
    (D.isDiagramOf_cores h ho hφ hH hoS hΦ hp) rfl Diag.isNull_sphere_three
    (φ := fun y => f y - f p) ⟨fun x hx y hy => by simp only [hf.1 x hx y hy],
      fun y hy => by obtain ⟨_, rfl⟩ := hy; exact sub_self _,
      fun x hx ch hch r hr => by
        have e := hf.2.2 x hx ch hch r hr
        have e4 : (∑ j : ZMod 4, (-1 : ℤ) ^ j.val) = 0 := by decide
        simp only [mul_sub, Finset.sum_sub_distrib, e, ← Finset.sum_mul, e4, zero_mul, sub_self]⟩
  have hfu : f u = 0 := hf.2.1 u rfl
  have hu0 : f u - f p = 0 := h0 u hu
  have hy0 : f y - f p = 0 := h0 y hy.2
  omega

end KnotFloer.SurgeryFormula

end
