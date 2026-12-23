/-
Lemmas only: guards give the antichains of triangles for families with different spans.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.GuardedSetting
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ExchangedLoops
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.LowTriangles

/-!
# Triangles with a torsion corner between families with different spans

Let one corner of the triangles be a torsion generator of two families, and let the windings along
the middle family that come from the two others be windings along the other one of that pair, as for
the circles of two handlebodies that make a connected sum of copies of `S¹ × S²`.  Then two classes
with the same corners differ by a loop at the last corner and periodic domains of that pair, so
guards give all the antichains that the maps with a top generator in the corner need.

## Main results

* `FurtherProofs.FloerNaturality.hasCornerLoops_second`,
  `FurtherProofs.FloerNaturality.hasCornerLoops_first`: torsion corners.
* `FurtherProofs.FloerNaturality.isProductSetting_of_loops`: the antichains.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.HasBlockGuard (notMem_range notMem_of_mem_w)
open FloerTheory (mem_offCurves_of_notMem)
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FurtherProofs.NeckTriangles (HasCornerLoops)

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} {m : Fin D.k} {f f₁ f₂ : Flavour}
  {B : AddSubgroup (D.Surface → ℤ)} {W : Set D.Surface} {x : D.Generator i j} {y : D.Generator j l}
  {v : D.Generator i l}

/-- Triangles differ by loops when the relations of the circles have splices. -/
theorem hasCornerLoops_of_splice (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (h : ∀ p : Fin D.d → ℤ, familyWinding D j p ∈ familySpan D i ⊔ familySpan D l →
      ∀ ψ : D.TriClass x y v, ∃ (ψ' : D.TriClass x y v) (n : ℤ) (e : D.Surface → ℤ),
        (fun w => e w - n) ∈ B ∧
        (∀ μ, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
          IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ'
            (2 * n + μ)) ∧
        (∀ f, HS.IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ f →
          HS.IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ' (e + f)) ∧
        ∀ k t, (∀ m, D.curve j k (Circle.exp t) ∉ range (D.curve i m)) →
          (∀ m, D.curve j k (Circle.exp t) ∉ range (D.curve l m)) →
            HasJump e (D.curve j k) t (p k)) : HasCornerLoops B x y v := by
  intro ψ₀ ψ μ₀ μ f₀ f hμ₀ hμ hf₀ hf
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have hc := D.isCurveFamily_curve l
  have hab := (D.pair i j hij).crosses
  have hbc := (D.pair j l hjl).crosses
  have hac := (D.pair i l hil).crosses
  obtain ⟨p, hpm, hp⟩ := exists_triangle_relation hf₀ hf
  obtain ⟨ψ', n, e, he, hμ', hf', hp'⟩ := h p hpm ψ₀
  choose t hti htl using fun k => HS.exists_angle_notMem_two ha hb hc (D.pair j i hij.symm).crosses
    hbc k
  obtain ⟨φ, hφ, hφm⟩ := HS.exists_class_difference_second ha hb hc hab hbc hac x.2.1 x.2.2 y.2.1
    y.2.2 v.2.1 v.2.2 v.2.1 v.2.2 (hμ' μ₀ hμ₀) hμ (hf' f₀ hf₀) hf fun k => by
      obtain ⟨r, hr⟩ := HS.exists_hasJump_second ha hb hc hf (hti k) (htl k)
      refine ⟨t k, r, hti k, htl k, hr, ?_⟩
      convert (hr.sub (hp k _ (hti k) (htl k))).add (hp' k _ (hti k) (htl k)) using 1 <;> abel
  obtain ⟨g, hg⟩ := exists_isDomain φ
  refine ⟨φ, -n, g, _, he, ?_, hg, fun r hr => ?_⟩
  · convert hφ using 1
    ring
  · have := (hg r (mem_offCurves_of_notMem (notMem_range hr i) (notMem_range hr l)) _).1
      (hφm r (notMem_range hr i) (notMem_range hr j) (notMem_range hr l))
    simp only [Pi.add_apply] at this
    omega

section Splices

variable (hk : D.k = 1) (m₀ : Fin D.k) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)

include hk m₀ hij hjl hil

/-- **A torsion corner at the second vertex.** -/
theorem hasCornerLoops_second (hB : blockDomains D {j, l} ≤ B)
    (hy : IsTorsionGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m₀) y)
    (h : familySpan D j ⊓ (familySpan D i ⊔ familySpan D l) ≤ familySpan D l) :
    HasCornerLoops B x y v := by
  refine hasCornerLoops_of_splice hij hjl hil fun p hp ψ => ?_
  obtain ⟨q, hq⟩ := mem_familySpan_iff.1 (neg_mem (h ⟨familyWinding_mem j p, hp⟩))
  obtain ⟨π, e, hν, he, hπ, -⟩ := exists_exchangedLoop hk m₀ hjl hy (p := p) (q := q)
    (by rw [hq, add_neg_cancel])
  exact ⟨spliceSecond π ψ, _, e,
    hB (sub_const_mem_blockDomains hk m₀ hjl (Or.inl rfl) (Or.inr rfl) he),
    fun μ hμ => Polygon.isTriangleIndex_spliceSecond (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.pair i j hij).crosses
      (D.pair j l hjl).crosses (D.pair i l hil).crosses hν hμ,
    fun f hf w h₁ h₂ h₃ => isTriangleMultiplicity_spliceSecond (a := range ∘ D.curve i)
      (b := range ∘ D.curve j) (c := range ∘ D.curve l) h₁ h₂ h₃
      ((he w (mem_offCurves_of_notMem h₂ h₃) _).2 rfl) (hf w h₁ h₂ h₃),
    fun k t _ h₂ => hπ k t h₂⟩

/-- **A torsion corner at the first vertex.** -/
theorem hasCornerLoops_first (hB : blockDomains D {i, j} ≤ B)
    (hx : IsTorsionGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m₀) x)
    (h : familySpan D j ⊓ (familySpan D i ⊔ familySpan D l) ≤ familySpan D i) :
    HasCornerLoops B x y v := by
  refine hasCornerLoops_of_splice hij hjl hil fun p hp ψ => ?_
  obtain ⟨q, hq⟩ := mem_familySpan_iff.1 (neg_mem (h ⟨familyWinding_mem j p, hp⟩))
  obtain ⟨π, e, hν, he, -, hπ⟩ := exists_exchangedLoop hk m₀ hij hx (p := q) (q := p)
    (by rw [hq, neg_add_cancel])
  exact ⟨spliceFirst π ψ, _, e,
    hB (sub_const_mem_blockDomains hk m₀ hij (Or.inl rfl) (Or.inr rfl) he),
    fun μ hμ => Polygon.isTriangleIndex_spliceFirst (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.pair i j hij).crosses
      (D.pair j l hjl).crosses (D.pair i l hil).crosses hν hμ,
    fun f hf w h₁ h₂ h₃ => isTriangleMultiplicity_spliceFirst (a := range ∘ D.curve i)
      (b := range ∘ D.curve j) (c := range ∘ D.curve l) h₁ h₂ h₃
      ((he w (mem_offCurves_of_notMem h₁ h₂) _).2 rfl) (hf w h₁ h₂ h₃),
    fun k t h₁ _ => hπ k t h₁⟩

end Splices

/-- Comparable classes of triangles of one index have one domain. -/
theorem isTriangleMultiplicity_of_hasCornerLoops (h : HasCornerLoops B x y v)
    {S : Set (D.Generator i l)} (hS : HasDomainGuard D B W S) (hv : v ∈ S) {ψ ψ' : D.TriClass x y v}
    {μ : ℤ} (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ)
    (hμ' : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ' μ)
    (hW : ∀ p ∈ W, p ∉ ⋃ a, familySet D.curve a)
    (hw : ∀ p ∈ W, ∀ k, IsTriangleMultiplicity p ψ k → IsTriangleMultiplicity p ψ' k)
    (hle : ∀ q ∉ ⋃ a, familySet D.curve a, ∀ k k', IsTriangleMultiplicity q ψ k →
      IsTriangleMultiplicity q ψ' k' → k ≤ k') {q : D.Surface}
    (hq : q ∉ ⋃ a, familySet D.curve a) {k : ℤ} (hk : IsTriangleMultiplicity q ψ k) :
    IsTriangleMultiplicity q ψ' k := by
  obtain ⟨f, hf⟩ := HS.exists_isTriangleMultiplicities ψ
  obtain ⟨f', hf'⟩ := HS.exists_isTriangleMultiplicities ψ'
  have h₁ : ∀ {r}, r ∉ ⋃ a, familySet D.curve a → IsTriangleMultiplicity r ψ (f r) := fun hr =>
    hf _ (notMem_range hr i) (notMem_range hr j) (notMem_range hr l)
  have h₂ : ∀ {r}, r ∉ ⋃ a, familySet D.curve a → IsTriangleMultiplicity r ψ' (f' r) := fun hr =>
    hf' _ (notMem_range hr i) (notMem_range hr j) (notMem_range hr l)
  have huniq : ∀ {r}, r ∉ ⋃ a, familySet D.curve a → ∀ {ψ : D.TriClass x y v} {n n' : ℤ},
      IsTriangleMultiplicity r ψ n → IsTriangleMultiplicity r ψ n' → n = n' := fun hr ψ _ _ =>
    (existsUnique_isTriangleMultiplicity (a := range ∘ D.curve i) (b := range ∘ D.curve j)
      (c := range ∘ D.curve l) (notMem_range hr i) (notMem_range hr j) (notMem_range hr l)
      ψ).unique
  have hl := h ψ ψ' μ μ f f' hμ hμ' hf hf'
  simp only [sub_self, zero_add] at hl
  rw [huniq hq hk (h₁ hq), hS.eq_of_le hv hW hl
    (fun p hp => huniq (hW p hp) (hw p hp _ (h₁ (hW p hp))) (h₂ (hW p hp)))
    (fun p hp => hle p hp _ _ (h₁ hp) (h₂ hp)) q hq]
  exact h₂ hq

/-- **The antichains of triangles** from guards at the last vertex. -/
theorem isProductSetting_of_loops (Δ : MultiAnalyticData D) (hk : D.k = 1) (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) {S₁ : Set (D.Generator i j)} {S₂ : Set (D.Generator j l)}
    {S₃ : Set (D.Generator i l)} (h₁ : IsDiscSetting (D.pair i j hij) f₁ S₁)
    (h₂ : IsDiscSetting (D.pair j l hjl) f₂ S₂) (h₃ : IsClassClosed (D.pair i l hil) S₃)
    (g₃ : HasDomainGuard D B (range D.w) S₃)
    (g₃' : (-1 : ℤ) ∈ f.levels → HasDomainGuard D B ∅ S₃)
    (h : ∀ x ∈ S₁, ∀ y ∈ S₂, ∀ v ∈ S₃, HasCornerLoops B x y v) :
    IsProductSetting D m f₁ f₂ f S₁ S₂ S₃ where
  ne := ⟨hij, hjl, hil⟩
  one := hk
  fst := h₁
  snd := h₂
  top := isDiscSetting_of_hasDomainGuard hil h₃ g₃ g₃'
  triangles x hx y hy v hv _ _ _ hμ hμ' hw hle _ hq _ :=
    isTriangleMultiplicity_of_hasCornerLoops (h x hx y hy v hv) g₃ hv hμ hμ' notMem_of_mem_w
      (by rintro _ ⟨m, rfl⟩; exact hw m) (fun q hq => hle q hq (notMem_empty q)) hq
  finite hf μ x hx y hy v hv := finite_setOf_isTriangleMultiplicity Δ hij hjl hil μ
    fun _ _ _ _ hμ hμ' hn hn' hle => (existsUnique_isTriangleMultiplicity
      (fun k => D.w_notMem_circle' m i k) (fun k => D.w_notMem_circle' m j k)
      (fun k => D.w_notMem_circle' m l k) _).unique
        (isTriangleMultiplicity_of_hasCornerLoops (h x hx y hy v hv) (g₃' hf) hv hμ hμ'
          (fun _ h => absurd h (notMem_empty _)) (fun _ h => absurd h (notMem_empty _)) hle
          (D.w_notMem_familySet m) hn) hn'

end FurtherProofs.FloerNaturality
