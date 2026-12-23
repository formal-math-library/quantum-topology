/-
Exactness of the maps of two bordisms of a surgery triangle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.LateRow
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.LateMatrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.RowLinks
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.RowSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.LineImages
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.NeckSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Parts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Proofs.Composites
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Proofs.LatitudeRelation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Proofs.RowExact
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Round

/-!
# Exactness in a surgery triangle

The maps of two consecutive bordisms of a surgery triangle are exact at the slice between them.  Go
once round the triangle from this slice to itself, past the other two slices.  The unions of two
consecutive parts contain lines of the projective plane, and the reflections in these lines make the
composites of the maps homotopic to zero.  On the whole way round two such homotopies are compared,
with a bijective difference.

## Main result

* `FurtherProofs.InstantonKnot.IsTriangle.IsTrace.exists_range_eq_ker`: **exactness**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold Function
open Kirby (ProjectivePlane)
open FurtherProofs.PropertyP (FormSpace)
open InstantonFloer.Admissible FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.InstantonKnot.IsTriangle

open Circuit Bordism Join QuaternionBundle.Ends FurtherProofs.InstantonKnot.LongNeck

variable {N : Fin 3 → FloerSlice} {κ : ℝ × ℂ → (N 0).Space} {f : (N 0).Space → (N 1).Space}
  {ν : ℝ × ℂ → (N 1).Space} {f' : (N 0).Space → (N 2).Space} {ν' : ℝ × ℂ → (N 2).Space}
  {hτ : IsTube (unroll κ)}
  {ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) (N 0).Space (N k).Space ∞}
  {τ' : ∀ k, Circle × ℂ → (N k).Space} {h : IsTriangle N κ f ν f' ν' hτ ψ τ'}
  {T : MetricFrame (𝓡 4) (Circuit hτ) 4} {F : QuaternionBundle T} {w : Fin 3 → ℝ}
  {o₀ : ∀ N : FloerSlice, N.datum.Signs}

section Row

variable {k : Fin 3} {N₀ N₂ : FloerSlice}
  {A : Bordism (fun _ : Unit => N k) fun _ : Unit => N₂}
  {B : Bordism (fun _ : Unit => N₂) fun _ : Unit => N₀}
  {C : Bordism (fun _ : Unit => N₀) fun _ : Unit => N k}
  {Z : Bordism (fun _ : Unit => N k) fun _ : Unit => N₀}
  {Z' : Bordism (fun _ : Unit => N₂) fun _ : Unit => N k}
  {X : Bordism (fun _ : Unit => N k) fun _ : Unit => N k}
  {j : OpenPartialHomeomorph X.Space (Circuit hτ)}
  {m₁ : A.Model} {m₂ : B.Model} {m₃ : C.Model} {m₁₂ : Z.Model} {m₂₃ : Z'.Model} {m : X.Model}
  {s₁ : A.Space → ℝ} {s₂ t₂ : B.Space → ℝ} {s₃ : C.Space → ℝ} {u : Z.Space → ℝ} {v : Z'.Space → ℝ}
  {a b : ℝ} {nA : LongNeck m₁₂.frame u m₃.frame s₃ m.frame b}
  {nB : LongNeck m₁.frame s₁ m₂.frame s₂ m₁₂.frame a}
  {nC : LongNeck m₁.frame s₁ m₂₃.frame v m.frame a}
  {nD : LongNeck m₂.frame t₂ m₃.frame s₃ m₂₃.frame b} {r r' : Unit → ℕ}

/-- **Exactness** from three bordisms in a row whose unions contain lines of the plane. -/
private theorem IsBundle.range_eq_ker_of_isRow (hF : h.IsBundle F) (hw : h.IsTwisted w)
    (ho₀ : ∀ N : FloerSlice, N.IsOfficial (o₀ N))
    (hσ : ∀ {N N' : FloerSlice} {X : Bordism (fun _ : Unit => N) fun _ : Unit => N'} (m : X.Model)
      (Q : Perturbation m.bundle), Nonempty (SignSystem m.ends Q o₀ r r'))
    -- the bordisms
    (hX : X.IsEmbedded F (between hτ k (k + 3)) (fun _ => earlyEnd (neck hτ (h.isFilling k)))
      (fun _ => lateEnd (neck hτ (h.isFilling k))) j)
    (hA : nA.JoinsEnds m.bundle m₁₂.ends.outgoing m₃.ends.outgoing.swap)
    (hA' : nA.HasOuterEnds m₁₂.ends.outgoing m₃.ends.outgoing.swap m.ends.outgoing.swap)
    (hB : nB.JoinsEnds m₁₂.bundle m₁.ends.outgoing m₂.ends.outgoing.swap)
    (hB' : nB.HasOuterEnds m₁.ends.outgoing m₂.ends.outgoing.swap m₁₂.ends.outgoing.swap)
    (hC : nC.JoinsEnds m.bundle m₁.ends.outgoing m₂₃.ends.outgoing.swap)
    (hC' : nC.HasOuterEnds m₁.ends.outgoing m₂₃.ends.outgoing.swap m.ends.outgoing.swap)
    (hD : nD.JoinsEnds m₂₃.bundle m₂.ends.outgoing m₃.ends.outgoing.swap)
    (hD' : nD.HasOuterEnds m₂.ends.outgoing m₃.ends.outgoing.swap m₂₃.ends.outgoing.swap)
    (hrow : IsRow nA nB nC nD)
    -- the lines
    {γ : ℝ} (hγ : ∀ l : Fin 2, ∀ δ ≥ γ, IsCompact (nearLine hτ (k + 1 + l.castSucc) δ))
    (hγ' : ∀ l : Fin 2, nearLine hτ (k + 1 + l.castSucc) γ ⊆ between hτ k (k + 3))
    (hl : ∀ x, j x ∈ nearLine hτ (k + 1 + (0 : Fin 2).castSucc) γ → m.ends.time x ≤ 0 ∧
      ∃ z, m₁₂.ends.time z ≤ 0 ∧ nA.left z = x)
    (hl' : ∀ x, j x ∈ nearLine hτ (k + 1 + (1 : Fin 2).castSucc) γ → m.ends.time x ≤ 0 ∧
      ∃ z, m₂₃.ends.time z ≤ 0 ∧ nC.right z = x)
    -- regular data on the pieces
    {Q₁ : Perturbation m₁.bundle} {Q₂ : Perturbation m₂.bundle} {Q₃ : Perturbation m₃.bundle}
    (hQ₁ : (1, Q₁.toFun) ∈ m₁.ends.lateData 1) (hQ₂ : (1, Q₂.toFun) ∈ m₂.ends.lateData 1)
    (hQ₃ : (1, Q₃.toFun) ∈ m₃.ends.lateData 1) {σ₁ : SignSystem m₁.ends Q₁ o₀ r r'}
    {σ₂ : SignSystem m₂.ends Q₂ o₀ r r'} {σ₃ : SignSystem m₃.ends Q₃ o₀ r r'}
    {p₁ : Family m₁.bundle Unit} {p₂ : Family m₂.bundle Unit} {p₃ : Family m₃.bundle Unit}
    (h₁ : p₁.IsRegularIn m₁.ends Q₁ (m₁.ends.cylindricalData 1) 0)
    (h₂ : p₂.IsRegularIn m₂.ends Q₂ (m₂.ends.cylindricalData 1) 0)
    (h₃ : p₃.IsRegularIn m₃.ends Q₃ (m₃.ends.cylindricalData 1) 0)
    -- the slabs
    {c e : ℝ} (hc : 0 < c) (hce : c + 3 ≤ e) (hea : e < a) (heb : e + 2 ≤ b) {S₁ : Slab a}
    {S₂ : Slab b} (hS₁ : c + 3 ≤ S₁.lower) (hS₂ : c + 3 ≤ S₂.lower)
    (k₁ : p₁.IsCylindricalAfter m₁.ends c) (k₂ : p₂.IsCylindricalAfter m₂.ends c)
    (k₃ : p₃.IsCylindricalAfter m₃.ends c)
    (u₁ : p₁.IsStretchable m₁.ends.outgoing nC.isNeckTime_left S₁ e 1)
    (u₂ : p₂.IsStretchable m₂.ends.outgoing nD.isNeckTime_left S₂ e 1)
    -- the operators over the pieces
    {ρ₀ : ℝ} (hρ₀ : 2 * ρ₀ ≤ c) (hb : Nonempty N₀.Generator → Nonempty (N k).Generator →
      Nonempty N₂.Generator → ∃ (x : {B // N₂.datum.term.IsCritical B})
        (x' : {B // N₀.datum.term.IsCritical B}) (y : {B // (N k).datum.term.IsCritical B}),
        p₁.HasBorder m₁.ends.outgoing (Sum.rec (fun _ => x) fun _ => y) ρ₀ ∧
        p₂.HasBorder m₂.ends.outgoing (Sum.rec (fun _ => x') fun _ => x) ρ₀ ∧
        p₃.HasBorder m₃.ends.outgoing.swap (Sum.rec (fun _ => x') fun _ => y) ρ₀)
    -- the composite of the first and the last map
    {h₀ : (N₀.Generator →₀ ℂ) →ₗ[ℂ] N₂.Generator →₀ ℂ} {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (e₁ : N₂.orientation.differential ∘ₗ h₀ + h₀ ∘ₗ N₀.orientation.differential =
      z₀ • (Entries.chainMap fun x y => (σ₁.number h₁.toIsOver univ (limits x y) : ℂ)) ∘ₗ
        Entries.chainMap fun x y => (σ₃.number h₃.toIsOver univ (limits x y) : ℂ))
    (hf : (N k).orientation.differential ∘ₗ
        (Entries.chainMap fun x y => (σ₃.number h₃.toIsOver univ (limits x y) : ℂ)) =
      (Entries.chainMap fun x y => (σ₃.number h₃.toIsOver univ (limits x y) : ℂ)) ∘ₗ
        N₀.orientation.differential)
    (hg : N₂.orientation.differential ∘ₗ
        (Entries.chainMap fun x y => (σ₁.number h₁.toIsOver univ (limits x y) : ℂ)) =
      (Entries.chainMap fun x y => (σ₁.number h₁.toIsOver univ (limits x y) : ℂ)) ∘ₗ
        (N k).orientation.differential) :
    LinearMap.range (homologyMap _ hf) = LinearMap.ker (homologyMap _ hg) := by
  have ho := isOriented_latitudeFrame
  set L : Fin 2 → Fin 3 := fun l => k + 1 + l.castSucc with hL
  obtain ⟨β, hβ, hM, hX1, hZ1, hZ2⟩ := ((eventually_gt_atTop (γ + 1)).and <|
    (hF.eventually_exists_bijective hw ho₀ hσ hX).and <| (eventually_all.2 fun l =>
      hF.eventually_exists_isReflectionOn (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (M := X.Space) ho (L l)).and <|
    (hF.eventually_exists_isReflectionOn (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (M := Z.Space) ho (L 0)).and <|
    hF.eventually_exists_isReflectionOn (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (M := Z'.Space) ho (L 1)).exists
  have hγβ : γ ≤ β := ((lt_add_one γ).trans hβ).le
  have hβγ (l : Fin 2) : nearLine hτ (L l) β ⊆ nearLine hτ (L l) γ := nearLine_subset hγβ
  have hβt (l : Fin 2) : nearLine hτ (L l) β ⊆ j.target :=
    (hβγ l).trans ((hγ' l).trans hX.target_eq.superset)
  have hRt (l : Fin 2) (x) (hx : j x ∈ nearLine hτ (L l) γ) : m.ends.time x ≤ 0 := by
    fin_cases l
    exacts [(hl x hx).1, (hl' x hx).1]
  -- the reflections of the union
  have f0 := m.agreesAlong.symm.trans hX.agreesAlong
  rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] at f0
  have f2 (l : Fin 2) := hX1 l (hβt l) f0.isPositive (fun _ _ _ => rfl) f0.isCovered
  simp only [hX.source_eq, univ_inter] at f2
  choose R U hRc hR hRj hRs using f2
  obtain ⟨ρ, hM⟩ := hM m hR hRc hRs fun l => (hRj l).isReflection hX.source_eq
  -- the reflections of two pieces
  have f3 : m₁₂.bundle.toMetricBundle.AgreesAlong F.toMetricBundle (nA.left.trans j) :=
    MetricBundle.AgreesAlong.trans ⟨hA.isIdentification_left.toIsIdentification.isPositive,
      hA.isIdentification_left.isCovered⟩ f0
  have f4 : m₂₃.bundle.toMetricBundle.AgreesAlong F.toMetricBundle (nC.right.trans j) :=
    MetricBundle.AgreesAlong.trans ⟨hC.isIdentification_right.toIsIdentification.isPositive,
      hC.isIdentification_right.isCovered⟩ f0
  obtain ⟨fA, fA'⟩ := subset_target_trans hX.source_eq (hβt 0) (f := nA.left)
    (D := {z | m₁₂.ends.time z ≤ 0}) (fun z hz => nA.isNeckHalf_left.source_eq.ge
      (show u z < 2 * b by linarith [nA.pos, hA.isEndTime_left.neg_of_nonpos hz]))
    fun x hx => (hl x (hβγ 0 hx)).2
  obtain ⟨fC, fC'⟩ := subset_target_trans hX.source_eq (hβt 1) (f := nC.right)
    (D := {z | m₂₃.ends.time z ≤ 0}) (fun z hz => nC.isNeckHalf_right.source_eq.ge
      (show v z < 2 * a by linarith [nC.pos, hC.isEndTime_right.neg_of_nonpos hz]))
    fun x hx => (hl' x (hβγ 1 hx)).2
  obtain ⟨RA, UA, hRAc, hRA, hRAj, hRAs⟩ := hZ1 (a := nA.left.trans j) fA f3.isPositive
    (fun _ _ _ => rfl) f3.isCovered
  obtain ⟨RC, UC, hRCc, hRC, hRCj, hRCs⟩ := hZ2 (a := nC.right.trans j) fC f4.isPositive
    (fun _ _ _ => rfl) f4.isCovered
  -- late terms and signs
  set R₀ : ℝ := max ρ 1 + 1 with hR₀
  have hR₀1 : 1 ≤ R₀ := by linarith [le_max_right ρ 1]
  have hR₀' : 0 < R₀ := by linarith
  obtain ⟨Q, q1, q2, q3, q4⟩ := m.ends.exists_isLate hR₀'
  obtain ⟨Q₁₂, q5, q6, q7, q8⟩ := m₁₂.ends.exists_isLate one_pos
  obtain ⟨Q₂₃, q9, q10, q11, q12⟩ := m₂₃.ends.exists_isLate one_pos
  have hQ : m.ends.IsLateTerm Q R₀ := ⟨q1, q2, q3, _, q4⟩
  have hQ₁₂ : m₁₂.ends.IsLateTerm Q₁₂ 1 := ⟨q5, q6, q7, _, q8⟩
  have hQ₂₃ : m₂₃.ends.IsLateTerm Q₂₃ 1 := ⟨q9, q10, q11, _, q12⟩
  obtain ⟨σ⟩ := hσ m Q
  obtain ⟨σ₁₂⟩ := hσ m₁₂ Q₁₂
  obtain ⟨σ₂₃⟩ := hσ m₂₃ Q₂₃
  have hl₀ : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hn (n : ℕ) : (0 : ℝ) ≤ n := n.cast_nonneg
  obtain ⟨χA, -, xA⟩ := exists_isNeckSign hA hA' S₂ hn σ σ₁₂ σ₃ m.ends.isReindexed_swap_outgoing
    m₁₂.ends.isReindexed_outgoing m₃.ends.isReindexed_swap_outgoing hl₀ (by simp) (by simp)
    (by simp) hR₀' q1 q2 q4
  obtain ⟨χB, -, xB⟩ := exists_isNeckSign hB hB' S₁ hn σ₁₂ σ₁ σ₂ m₁₂.ends.isReindexed_swap_outgoing
    m₁.ends.isReindexed_outgoing m₂.ends.isReindexed_swap_outgoing hl₀ (by simp) (by simp) (by simp)
    one_pos q5 q6 q8
  obtain ⟨χC, -, xC⟩ := exists_isNeckSign hC hC' S₁ hn σ σ₁ σ₂₃ m.ends.isReindexed_swap_outgoing
    m₁.ends.isReindexed_outgoing m₂₃.ends.isReindexed_swap_outgoing hl₀ (by simp) (by simp)
    (by simp) hR₀' q1 q2 q4
  obtain ⟨χD, -, xD⟩ := exists_isNeckSign hD hD' S₂ hn σ₂₃ σ₂ σ₃ m₂₃.ends.isReindexed_swap_outgoing
    m₂.ends.isReindexed_outgoing m₃.ends.isReindexed_swap_outgoing hl₀ (by simp) (by simp) (by simp)
    one_pos q9 q10 q12
  have r₁ := m₁.ends.isReindexed_outgoing.isRegularIn_iff.2
    (m₁.ends.isReindexed_outgoing.cylindricalData_eq 1 ▸ h₁)
  have r₂ := m₂.ends.isReindexed_outgoing.isRegularIn_iff.2
    (m₂.ends.isReindexed_outgoing.cylindricalData_eq 1 ▸ h₂)
  have r₃ := m₃.ends.isReindexed_swap_outgoing.isRegularIn_iff.2
    (m₃.ends.isReindexed_swap_outgoing.cylindricalData_eq 1 ▸ h₃)
  replace k₁ := m₁.ends.isReindexed_outgoing.isCylindricalAfter k₁
  replace k₂ := m₂.ends.isReindexed_outgoing.isCylindricalAfter k₂
  replace k₃ := m₃.ends.isReindexed_swap_outgoing.isCylindricalAfter k₃
  have l₁ := m₁.ends.isReindexed_outgoing.isLate_iff.2 hQ₁.2.2
  have l₂ := m₂.ends.isReindexed_outgoing.isLate_iff.2 hQ₂.2.2
  have l₃ := m₃.ends.isReindexed_swap_outgoing.isLate_iff.2 hQ₃.2.2
  have hχ (g₀ : Nonempty N₀.Generator) (g₁ : Nonempty (N k).Generator)
      (g₂ : Nonempty N₂.Generator) : ∀ᶠ m in atTop, ∀ᶠ n in atTop, ∀ᶠ n' in atTop,
        ∀ᶠ m' in atTop, χA n * χB m = χC m' * χD n' := by
    obtain ⟨x, x', y, b₁, b₂, b₃⟩ := hb g₀ g₁ g₂
    refine hrow.eventually_mul_eq hA hA' hB hB' hC hC' hD hD' xA xB xC xD
      (IsReindexed.hasSigns _ _ σ₁₂ _ _ _ _ _ _) (IsReindexed.hasSigns _ _ σ₂ _ _ _ _ _ _) hl₀ hc
      hρ₀ hce hea heb hS₁ u₁.upper_le hS₂ u₂.upper_le k₁ k₂ k₃ one_pos l₁ l₂ l₃ r₁.toIsIn r₂.toIsIn
      r₃.toIsIn one_pos (m.ends.isReindexed_swap_outgoing.isLateTerm_iff.2 ⟨fun x hx => hR₀1.trans
        (q1 x hx), q2, q3.mono fun x hx => lt_of_lt_of_le hx hR₀1, _, q4⟩)
      (m₁₂.ends.isReindexed_outgoing.isLateTerm_iff.2 hQ₁₂)
      (m₂₃.ends.isReindexed_swap_outgoing.isLateTerm_iff.2 hQ₂₃) b₁ b₂ b₃
  -- the images of data
  have h𝒟 : m.ends.cylindricalData 1 ⊆ m.ends.slicedData R₀ :=
    (cylindricalData_subset one_pos).trans (slicedData_mono hR₀1)
  have him (l : Fin 2) (z) (hz : z ∈ m.ends.cylindricalData 1) :
      (hR l).image z ∈ m.ends.slicedData R₀ :=
    h𝒟 <| image_mem_cylindricalData hz
      (hRc l).isClosed (fun x hx => hRt l x (hβγ l hx)) (hR l)
  let K (l : Fin 2) : Set X.Space := j ⁻¹' nearLine hτ (L l) (γ + 1)
  let 𝒯 (l : Fin 2) (d e : Family m.bundle Unit) : Prop := ∃ g g' : Family m.bundle Unit,
    g.IsRegularIn m.ends Q {z ∈ m.ends.cylindricalData 1 | m.bundle.IsTermOff (K l) z.2} 0 ∧
    g'.IsRegularIn m.ends Q (m.ends.slicedData R₀) 0 ∧
      (g'.metric (), g'.term ()) = (hR l).image (g.metric (), g.term ()) ∧
        d.CoincidesAt () g () ∧ e.CoincidesAt () g' ()
  refine Bordism.range_eq_ker_of_isRow hA hA' hB hB' hC hC' hD hD' ho₀ hQ₁ hQ₂ hQ₃ h₁ h₂ h₃ hR₀1
    hQ₁₂ hQ₂₃ hQ xA xB xC xD hχ hRAc fA' hRA hRAs hRCc fC' hRC hRCs (T := 𝒯 0) (T' := 𝒯 1) ?hT ?hT'
    ?hM ?hV hz₀ e₁ hf hg
  case hT =>
    intro n s t d e hs ht hd hds het
    refine hA.exists_image_left hA' S₂ n.cast_nonneg hds het hd hX.source_eq (lt_add_one γ) hβ
      (hγ 0 _ (by linarith)).isClosed (hRc 0) (hR 0) (hRj 0) hRAc.isClosed hRA hRAj
      (fun x hx => ⟨fun h => ?_, (hl x hx).2⟩) mem_cylindricalData_congr (him 0) ?_ ?_ ht
    · exact (hR₀'.trans_le (hQ.le_time x h)).not_ge (hl x hx).1
    · exact isTermOff_of_mem_lateData (hs.mem ()) one_pos fun x hx => lt_of_le_of_lt hx one_pos
    · exact fun x => hs.posDef _ x
  case hT' =>
    intro n s t d e hs ht hd hds het
    refine hC.exists_image_right hC' S₁ n.cast_nonneg hds het hd hX.source_eq (lt_add_one γ) hβ
      (hγ 1 _ (by linarith)).isClosed (hRc 1) (hR 1) (hRj 1) hRCc.isClosed hRC hRCj
      (fun x hx => ⟨fun h => ?_, (hl' x hx).2⟩) mem_cylindricalData_congr (him 1) ?_ ?_ ht
    · exact (hR₀'.trans_le (hQ.le_time x h)).not_ge (hl' x hx).1
    · exact isTermOff_of_mem_lateData (hs.mem ()) one_pos fun x hx => lt_of_le_of_lt hx one_pos
    · exact fun x => hs.posDef _ x
  case hM =>
    rintro s t s' t' a a' w ⟨g, g', h1, h2, h3, h4, h5⟩ ⟨d, d', h6, h7, h8, h9, h10⟩ ha ha' hw
    have y := Model.comparisonLaws ho₀ q3 σ
    have hc {s t g g' : Family m.bundle Unit} {l} {a : Module.End ℂ ((N k).Generator →₀ ℂ)}
        (ha : IsPathMap σ (m.ends.slicedData R₀) s t a) (h1 : g.IsRegularIn m.ends Q
          {z ∈ m.ends.cylindricalData 1 | m.bundle.IsTermOff (K l) z.2} 0)
        (h2 : g'.IsRegularIn m.ends Q (m.ends.slicedData R₀) 0) (h4 : s.CoincidesAt () g ())
        (h5 : t.CoincidesAt () g' ()) : IsPathMap σ (m.ends.slicedData R₀) g g' a :=
      ha.congr y mem_slicedData_congr h4 h5 ⟨⟨h1.toIsOver, fun x => h𝒟 (h1.mem x).1⟩,
        h1.isRegularTo⟩ h2
    refine hM (by linarith [le_max_left ρ 1]) hQ σ one_pos hR₀1 (K := K)
      (𝒟 := fun l => {z ∈ m.ends.cylindricalData 1 | m.bundle.IsTermOff (K l) z.2})
      (fun l => ?_) (fun l => ?_) (fun l => isLateClosed_isTermOff one_pos fun x hx =>
        hRt l x (nearLine_subset (by linarith) hx)) (fun l z hz => ⟨hz.2, him l z hz.1⟩)
      (g := ![g, d]) (g' := ![g', d']) (c := ![a, a']) (Fin.forall_fin_two.2 ⟨h1, h6⟩)
      (Fin.forall_fin_two.2 ⟨h3, h8⟩)
      (Fin.forall_fin_two.2 ⟨hc ha h1 h2 h4 h5, hc ha' h6 h7 h9 h10⟩)
      (hw.congr y mem_slicedData_congr h4 h9 ⟨⟨h1.toIsOver, fun x => h𝒟 (h1.mem x).1⟩,
        h1.isRegularTo⟩ ⟨⟨h6.toIsOver, fun x => h𝒟 (h6.mem x).1⟩, h6.isRegularTo⟩)
    · exact (preimage_mono (nearLine_subset_interior _ hβ)).trans
        (preimage_interior_subset_interior_preimage
          (continuousOn_univ.1 (hX.source_eq ▸ j.continuousOn)))
    · exact disjoint_left.2 fun x hx hx' => (hR₀'.trans_le (hQ.le_time x hx)).not_ge
        (hRt l x (nearLine_subset (lt_add_one γ).le hx'))
  case hV =>
    have hN (N : FloerSlice) : Unit → N.datum.IsMorse := fun _ => N.isMorse
    exact hrow.exists_forall_areLinked hA hA' hB hB' hC hC' hD hD' hc hce hea heb hS₁ hS₂ k₁ k₂ k₃
      one_pos l₁ l₂ l₃ r₁ r₂ r₃ hR₀'
      (m.ends.isReindexed_swap_outgoing.isLateTerm_iff.2 hQ) (by simp) (by simp) (hN _) (hN _)
      (hN _) (hN _) (fun _ => m.exists_time_pos) (fun _ => m₁.exists_time_pos)
      (fun _ => m₂.exists_time_pos) (fun _ => m₃.exists_time_pos) u₁ u₂

end Row

variable {W : ∀ i, Bordism (fun _ : Unit => N i) fun _ : Unit => N (i + 1)}

/-- **The maps of two bordisms of the triangle are exact** at the slice between them. -/
theorem IsTrace.exists_range_eq_ker (hW : h.IsTrace F W) (hF : h.IsBundle F) (hw : h.IsTwisted w)
    (ho₀ : ∀ N : FloerSlice, N.IsOfficial (o₀ N))
    (hσ : ∀ {N N' : FloerSlice} {X : Bordism (fun _ : Unit => N) fun _ : Unit => N'} (m : X.Model)
      (Q : Perturbation m.bundle), Nonempty (SignSystem m.ends Q o₀ 0 0))
    (i : Fin 3) :
    ∃ (c : Entries (fun _ : Unit => N i) fun _ : Unit => N (i + 1))
      (c' : Entries (fun _ : Unit => N (i + 1)) fun _ : Unit => N (i + 1 + 1))
      (h : (N (i + 1)).orientation.differential ∘ₗ c.chainMap =
        c.chainMap ∘ₗ (N i).orientation.differential)
      (h' : (N (i + 1 + 1)).orientation.differential ∘ₗ c'.chainMap =
        c'.chainMap ∘ₗ (N (i + 1)).orientation.differential),
      Bordism.IsCount o₀ (W i) 0 0 c ∧ Bordism.IsCount o₀ (W (i + 1)) 0 0 c' ∧
        LinearMap.range (homologyMap c.chainMap h) =
          LinearMap.ker (homologyMap c'.chainMap h') := by
  have hi : i + 1 + 1 + 1 = i := by
    revert i
    decide
  -- the times of the necks
  set v : ℝ := (((i + 1 : Fin 3) : ℕ) : ℝ) with hv
  have t0 : Circuit.clock v = Circuit.clock ((i + 1 : Fin 3) : ℕ) := rfl
  have t1 := clock_succ t0
  have t2 : Circuit.clock (v + 2) = Circuit.clock i := by
    rw [← hi, ← clock_succ t1]
    ring_nf
  have t3 : Circuit.clock (v + 3) = Circuit.clock ((i + 1 : Fin 3) : ℕ) := by
    rw [← clock_succ t2]
    ring_nf
  have t4 : Circuit.clock (v - 1) = Circuit.clock i := by
    rw [← t2]
    exact clock_eq_clock_iff.2 ⟨-1, by push_cast; ring⟩
  have n0 := isNeckAt_neck (hτ := hτ) (h.isFilling (i + 1)) t0
  have n1 := isNeckAt_neck (hτ := hτ) (h.isFilling (i + 1 + 1)) t1
  have n2 := isNeckAt_neck (hτ := hτ) (h.isFilling i) t2
  have n3 := isNeckAt_neck (hτ := hτ) (h.isFilling (i + 1)) t3
  have n4 := isNeckAt_neck (hτ := hτ) (h.isFilling i) t4
  have a0 := hF.agreesAlong (i + 1)
  have a1 := hF.agreesAlong (i + 1 + 1)
  have a2 := hF.agreesAlong i
  -- the three bordisms and their unions
  obtain ⟨jA, hA⟩ := hW.exists_isEmbedded (i + 1)
  obtain ⟨jC, hC⟩ := hW.exists_isEmbedded i
  have hC' := hC
  rw [between_eq_between t2.symm (b' := v + 3) (by ring)] at hC
  rw [between_eq_between t4.symm (b' := v) (by ring)] at hC'
  obtain ⟨B, jB, -, hB⟩ := exists_isEmbedded_between (by linarith) (by linarith) n1 n2 a1 a2
  obtain ⟨Z, jZ, -, hZ⟩ := exists_isEmbedded_between (by linarith) (by linarith) n0 n2 a0 a2
  obtain ⟨Z', jZ', -, hZ'⟩ := exists_isEmbedded_between (by linarith) (by linarith) n1 n3 a1 a0
  obtain ⟨X, j, -, hX⟩ := exists_isEmbedded_between (by linarith) (by linarith) n0 n3 a0 a0
  obtain ⟨Z'', jZ'', -, hZ''⟩ := exists_isEmbedded_between (by linarith) (by linarith) n4 n1 a2 a1
  have hAB := n1.areAdjacent a1 (a := v) (b := v + 2) ⟨by linarith, by linarith⟩ (by linarith)
  have hBC := n2.areAdjacent a2 (a := v + 1) (b := v + 3) ⟨by linarith, by linarith⟩ (by linarith)
  have hZC := n2.areAdjacent a2 (a := v) (b := v + 3) ⟨by linarith, by linarith⟩ (by linarith)
  have hCA := n0.areAdjacent a0 (a := v - 1) (b := v + 1) ⟨by linarith, by linarith⟩ (by linarith)
  -- the lines
  set L : Fin 2 → Fin 3 := fun l => i + 1 + 1 + l.castSucc with hL
  have l0 {q : planePart} (hq : share (i + 1) q = 0) : plane hτ q ∈ between hτ (v - 1) (v + 1) :=
    plane_mem_between hτ hq t0 (by linarith) (by linarith)
  have l1 {q : planePart} (hq : share (L 0) q = 0) : plane hτ q ∈ between hτ v (v + 2) :=
    plane_mem_between hτ hq (t1.trans (by simp [hL])) (by linarith) (by linarith)
  have l2 {q : planePart} (hq : share (L 1) q = 0) : plane hτ q ∈ between hτ (v + 1) (v + 3) :=
    plane_mem_between hτ hq (t2.trans (congrArg _ (by rw [← hi]; rfl))) (by linarith) (by linarith)
  obtain ⟨γ, hγ⟩ := eventually_atTop.1 ((eventually_isCompact_nearLine
    (hZ.target_eq ▸ jZ.open_target) fun q => l1).and (eventually_isCompact_nearLine
      (hZ'.target_eq ▸ jZ'.open_target) fun q => l2))
  -- late models with regular data
  have e1 : Nonempty (W (i + 1)).Space := ⟨(W (i + 1)).incoming () (0, Classical.arbitrary _)⟩
  have e2 : Nonempty B.Space := ⟨B.incoming () (0, Classical.arbitrary _)⟩
  have e3 : Nonempty (W i).Space := ⟨(W i).incoming () (0, Classical.arbitrary _)⟩
  obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hγ γ le_rfl
  obtain ⟨ρ, hrow, hnull⟩ := ((eventually_exists_isRow hA hB hC hZ hZ' hX hAB hBC hZC
    (between_mono (by linarith) le_rfl) (between_inter_between (by linarith) (by linarith)
      (by linarith)) g1 g2 g3 g4).and
        (hF.eventually_exists_nullHomotopy hZ'' hC' hA hCA (fun q => l0) ho₀ hσ)).exists
  obtain ⟨m₁, d1, d1'⟩ := (W (i + 1)).exists_model ρ
  obtain ⟨m₂, d2, d2'⟩ := B.exists_model ρ
  obtain ⟨m₃, d3, d3'⟩ := (W i).exists_model ρ
  have hin {k : Unit → ℕ} : Injective k := injective_of_subsingleton k
  obtain ⟨Q₁, σ₁, p₁, h₁, hQ₁, c₁⟩ := m₁.exists_isCount hin hin (hσ m₁) one_pos
  obtain ⟨Q₂, σ₂, p₂, h₂, hQ₂, c₂⟩ := m₂.exists_isCount hin hin (hσ m₂) one_pos
  obtain ⟨Q₃, σ₃, p₃, h₃, hQ₃, c₃⟩ := m₃.exists_isCount hin hin (hσ m₃) one_pos
  obtain ⟨h₀, z₀, hz₀, e₁⟩ := hnull m₃ m₁ ⟨d3, d3'⟩ ⟨d1, d1'⟩ σ₃ σ₁ one_pos hQ₃ hQ₁ h₃ h₁
  -- the necks
  obtain ⟨s₁, hs₁⟩ := m₁.ends.outgoing.isEndSystem.exists_isEndTime .inl
  obtain ⟨s₂, hs₂⟩ := m₂.ends.outgoing.swap.isEndSystem.exists_isEndTime .inl
  obtain ⟨t₂, ht₂⟩ := m₂.ends.outgoing.isEndSystem.exists_isEndTime .inl
  obtain ⟨s₃, hs₃⟩ := m₃.ends.outgoing.swap.isEndSystem.exists_isEndTime .inl
  have r₁ := m₁.ends.isReindexed_outgoing.isRegularIn_iff.2
    (m₁.ends.isReindexed_outgoing.cylindricalData_eq 1 ▸ h₁)
  have r₂ := m₂.ends.isReindexed_outgoing.isRegularIn_iff.2
    (m₂.ends.isReindexed_outgoing.cylindricalData_eq 1 ▸ h₂)
  have r₃ := m₃.ends.isReindexed_swap_outgoing.isRegularIn_iff.2
    (m₃.ends.isReindexed_swap_outgoing.cylindricalData_eq 1 ▸ h₃)
  have hr (k : Fin 3) : Unit → (N k).datum.term.IsRegular := fun _ => (N k).isRegular
  have hc : ∀ᶠ ρ in atTop, Nonempty (N i).Generator → Nonempty (N (i + 1)).Generator →
      Nonempty (N (i + 1 + 1)).Generator →
      ∃ (x : {B // (N (i + 1 + 1)).datum.term.IsCritical B})
        (x' : {B // (N i).datum.term.IsCritical B})
        (y : {B // (N (i + 1)).datum.term.IsCritical B}),
        p₁.HasBorder m₁.ends.outgoing (Sum.rec (fun _ => x) fun _ => y) ρ ∧
        p₂.HasBorder m₂.ends.outgoing (Sum.rec (fun _ => x') fun _ => x) ρ ∧
        p₃.HasBorder m₃.ends.outgoing.swap (Sum.rec (fun _ => x') fun _ => y) ρ := by
    by_cases hn : Nonempty (N i).Generator ∧ Nonempty (N (i + 1)).Generator ∧
      Nonempty (N (i + 1 + 1)).Generator
    · obtain ⟨⟨x'⟩, ⟨y⟩, ⟨x⟩⟩ := hn
      obtain ⟨x', -⟩ := Quotient.exists_rep ((N _).classEquiv.symm x')
      obtain ⟨y, -⟩ := Quotient.exists_rep ((N _).classEquiv.symm y)
      obtain ⟨x, -⟩ := Quotient.exists_rep ((N _).classEquiv.symm x)
      filter_upwards [r₁.toIsCylindrical.eventually_hasBorder (Sum.rec (hr _) (hr _))
          (Sum.rec (fun _ => x) fun _ => y),
        r₂.toIsCylindrical.eventually_hasBorder (Sum.rec (hr _) (hr _))
          (Sum.rec (fun _ => x') fun _ => x),
        r₃.toIsCylindrical.eventually_hasBorder (Sum.rec (hr _) (hr _))
          (Sum.rec (fun _ => x') fun _ => y)] with ρ b₁ b₂ b₃ _ _ _
      exact ⟨x, x', y, b₁, b₂, b₃⟩
    · exact .of_forall fun _ g₀ g₁ g₂ => (hn ⟨g₀, g₁, g₂⟩).elim
  obtain ⟨c, hc, hb, k₁, k₂, k₃⟩ := ((eventually_gt_atTop 0).and <|
    ((tendsto_id.atTop_div_const two_pos).eventually hc).and <| h₁.toIsCylindrical.eventually.and <|
      h₂.toIsCylindrical.eventually.and h₃.toIsCylindrical.eventually).exists
  have hN (k : Fin 3) : Unit → (N k).datum.IsMorse := fun _ => (N k).isMorse
  obtain ⟨δ₁, hδ₁, u₁⟩ := r₁.exists_forall_isStretchable hs₁ (by simp) (by simp)
    (Sum.rec (hN _) (hN _)) (fun _ => m₁.exists_time_pos) (b := c + 4) (by linarith)
  obtain ⟨δ₂, hδ₂, u₂⟩ := r₂.exists_forall_isStretchable ht₂ (by simp) (by simp)
    (Sum.rec (hN _) (hN _)) (fun _ => m₂.exists_time_pos) (b := c + 4) (by linarith)
  obtain ⟨δ, hδ, hδ', hδ''⟩ : ∃ δ > 0, δ < min δ₁ δ₂ ∧ δ < 1 := by
    obtain ⟨δ, h1, h2⟩ := exists_between (lt_min (lt_min hδ₁ hδ₂) one_pos)
    exact ⟨δ, h1, lt_min_iff.1 h2⟩
  let S : Slab (c + 6) := ⟨c + 3, c + 3 + δ, by linarith, by linarith, by linarith⟩
  obtain ⟨m₁₂, m₂₃, m, u, u', nA, nB, nC, nD, hA₁, hA₂, hB₁, hB₂, hC₁, hC₂, hD₁, hD₂, hrow, l3,
    l4⟩ := hrow m₁ m₂ m₃ ⟨d1, d1'⟩ ⟨d2, d2'⟩ ⟨d3, d3'⟩ hs₁ hs₂ ht₂ hs₃ (a := c + 6) (b := c + 6)
      (by linarith) (by linarith)
  -- the maps
  have hd (N : FloerSlice) : N.differential * N.differential = 0 := (ho₀ N).differential_mul_self
  have y₁ := comparisonLaws_of_isLateClosed σ₁ ho₀ (by simp) (fun _ => m₁.exists_time_pos)
    (isLateClosed_cylindricalData one_pos) one_pos hQ₁
  have y₃ := comparisonLaws_of_isLateClosed σ₃ ho₀ (by simp) (fun _ => m₃.exists_time_pos)
    (isLateClosed_cylindricalData one_pos) one_pos hQ₃
  refine ⟨_, _, y₃.comp_chainMap hd h₃, y₁.comp_chainMap hd h₁, c₃, c₁, ?_⟩
  refine hF.range_eq_ker_of_isRow hw ho₀ hσ hX hA₁ hA₂ hB₁ hB₂ hC₁ hC₂ hD₁ hD₂ hrow (γ := γ)
    (Fin.forall_fin_two.2 ⟨fun δ hδ => (hγ δ hδ).1.1, fun δ hδ => (hγ δ hδ).2.1⟩)
    (Fin.forall_fin_two.2 ⟨g2.trans (between_mono le_rfl (by linarith)),
      g4.trans (between_mono (by linarith) le_rfl)⟩) l3 l4 hQ₁ hQ₂ hQ₃ h₁ h₂ h₃ (σ₂ := σ₂) hc
    (e := c + 4) (by linarith) (by linarith) (by linarith) (S₁ := S) (S₂ := S) le_rfl le_rfl k₁ k₂
    k₃ (u₁ S (show 0 < c + 3 by linarith) (show c + 3 + δ < c + 4 by linarith)
      (show c + 3 + δ - (c + 3) < δ₁ by linarith [hδ'.trans_le (min_le_left δ₁ δ₂)]))
    (u₂ S (show 0 < c + 3 by linarith) (show c + 3 + δ < c + 4 by linarith)
      (show c + 3 + δ - (c + 3) < δ₂ by linarith [hδ'.trans_le (min_le_right δ₁ δ₂)]))
    (mul_div_cancel₀ c two_ne_zero).le hb hz₀ e₁ _ _

end FurtherProofs.InstantonKnot.IsTriangle
