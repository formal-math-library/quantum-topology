/-
Exactness of the maps of two bordisms, from three bordisms in a row.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.RowData
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.RowLinks
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.LinkedPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Proofs.JoinedImages

/-!
# Exactness from three bordisms in a row

Three bordisms follow each other, and the third one ends at the slice at which the first one begins.
The unions of two of them have reflections.  These are homotopies from the composites of the maps to
zero, up to factors.  They also give data on the union of all three which are related by two
reflections.  If the relation of these data is known, then the maps of the last and of the first
bordism are exact.

## Main result

* `FurtherProofs.InstantonKnot.Bordism.range_eq_ker_of_isRow`: **exactness**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold Function
open FurtherProofs.PropertyP (FormSpace)
open InstantonFloer.Admissible FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

open QuaternionBundle.Ends FurtherProofs.InstantonKnot.LongNeck

variable {N₀ N₁ N₂ : FloerSlice} {A : Bordism (fun _ : Unit => N₁) fun _ : Unit => N₂}
  {B : Bordism (fun _ : Unit => N₂) fun _ : Unit => N₀}
  {C : Bordism (fun _ : Unit => N₀) fun _ : Unit => N₁}
  {Z : Bordism (fun _ : Unit => N₁) fun _ : Unit => N₀}
  {Z' : Bordism (fun _ : Unit => N₂) fun _ : Unit => N₁}
  {X : Bordism (fun _ : Unit => N₁) fun _ : Unit => N₁}
  {m₁ : A.Model} {m₂ : B.Model} {m₃ : C.Model} {m₁₂ : Z.Model} {m₂₃ : Z'.Model} {m : X.Model}
  {s₁ : A.Space → ℝ} {s₂ t₂ : B.Space → ℝ} {s₃ : C.Space → ℝ} {u : Z.Space → ℝ} {v : Z'.Space → ℝ}
  {a b : ℝ} {nA : LongNeck m₁₂.frame u m₃.frame s₃ m.frame b}
  {nB : LongNeck m₁.frame s₁ m₂.frame s₂ m₁₂.frame a}
  {nC : LongNeck m₁.frame s₁ m₂₃.frame v m.frame a}
  {nD : LongNeck m₂.frame t₂ m₃.frame s₃ m₂₃.frame b}
  {o₀ : ∀ N : FloerSlice, N.datum.Signs} {r r' : Unit → ℕ}

/-- **Exactness** from three bordisms in a row. -/
theorem range_eq_ker_of_isRow
    (hA : nA.JoinsEnds m.bundle m₁₂.ends.outgoing m₃.ends.outgoing.swap)
    (hA' : nA.HasOuterEnds m₁₂.ends.outgoing m₃.ends.outgoing.swap m.ends.outgoing.swap)
    (hB : nB.JoinsEnds m₁₂.bundle m₁.ends.outgoing m₂.ends.outgoing.swap)
    (hB' : nB.HasOuterEnds m₁.ends.outgoing m₂.ends.outgoing.swap m₁₂.ends.outgoing.swap)
    (hC : nC.JoinsEnds m.bundle m₁.ends.outgoing m₂₃.ends.outgoing.swap)
    (hC' : nC.HasOuterEnds m₁.ends.outgoing m₂₃.ends.outgoing.swap m.ends.outgoing.swap)
    (hD : nD.JoinsEnds m₂₃.bundle m₂.ends.outgoing m₃.ends.outgoing.swap)
    (hD' : nD.HasOuterEnds m₂.ends.outgoing m₃.ends.outgoing.swap m₂₃.ends.outgoing.swap)
    (ho₀ : ∀ N : FloerSlice, N.IsOfficial (o₀ N)) {S₁ : Slab a} {S₂ : Slab b}
    -- regular data on the pieces
    {Q₁ : Perturbation m₁.bundle} {Q₂ : Perturbation m₂.bundle} {Q₃ : Perturbation m₃.bundle}
    (hQ₁ : (1, Q₁.toFun) ∈ m₁.ends.lateData 1) (hQ₂ : (1, Q₂.toFun) ∈ m₂.ends.lateData 1)
    (hQ₃ : (1, Q₃.toFun) ∈ m₃.ends.lateData 1) {σ₁ : SignSystem m₁.ends Q₁ o₀ r r'}
    {σ₂ : SignSystem m₂.ends Q₂ o₀ r r'} {σ₃ : SignSystem m₃.ends Q₃ o₀ r r'}
    {p₁ : Family m₁.bundle Unit} {p₂ : Family m₂.bundle Unit} {p₃ : Family m₃.bundle Unit}
    (h₁ : p₁.IsRegularIn m₁.ends Q₁ (m₁.ends.cylindricalData 1) 0)
    (h₂ : p₂.IsRegularIn m₂.ends Q₂ (m₂.ends.cylindricalData 1) 0)
    (h₃ : p₃.IsRegularIn m₃.ends Q₃ (m₃.ends.cylindricalData 1) 0)
    -- late terms on the unions and signs
    {Q₁₂ : Perturbation m₁₂.bundle} {Q₂₃ : Perturbation m₂₃.bundle} {Q : Perturbation m.bundle}
    {R : ℝ} (hR : 1 ≤ R) (hQ₁₂ : m₁₂.ends.IsLateTerm Q₁₂ 1) (hQ₂₃ : m₂₃.ends.IsLateTerm Q₂₃ 1)
    (hQ : m.ends.IsLateTerm Q R) {σ₁₂ : SignSystem m₁₂.ends Q₁₂ o₀ r r'}
    {σ₂₃ : SignSystem m₂₃.ends Q₂₃ o₀ r r'} {σ : SignSystem m.ends Q o₀ r r'}
    {χA χB χC χD : ℕ → ℤ}
    (xA : IsNeckSign hA hA' S₂ atTop (fun n => n.cast_nonneg)
      (incomingFirst σ m.ends.isReindexed_swap_outgoing)
      (outgoingFirst σ₁₂ m₁₂.ends.isReindexed_outgoing)
      (incomingFirst σ₃ m₃.ends.isReindexed_swap_outgoing) χA)
    (xB : IsNeckSign hB hB' S₁ atTop (fun n => n.cast_nonneg)
      (incomingFirst σ₁₂ m₁₂.ends.isReindexed_swap_outgoing)
      (outgoingFirst σ₁ m₁.ends.isReindexed_outgoing)
      (incomingFirst σ₂ m₂.ends.isReindexed_swap_outgoing) χB)
    (xC : IsNeckSign hC hC' S₁ atTop (fun n => n.cast_nonneg)
      (incomingFirst σ m.ends.isReindexed_swap_outgoing)
      (outgoingFirst σ₁ m₁.ends.isReindexed_outgoing)
      (incomingFirst σ₂₃ m₂₃.ends.isReindexed_swap_outgoing) χC)
    (xD : IsNeckSign hD hD' S₂ atTop (fun n => n.cast_nonneg)
      (incomingFirst σ₂₃ m₂₃.ends.isReindexed_swap_outgoing)
      (outgoingFirst σ₂ m₂.ends.isReindexed_outgoing)
      (incomingFirst σ₃ m₃.ends.isReindexed_swap_outgoing) χD)
    (hχ : Nonempty N₀.Generator → Nonempty N₁.Generator → Nonempty N₂.Generator →
      ∀ᶠ m in atTop, ∀ᶠ n in atTop, ∀ᶠ n' in atTop, ∀ᶠ m' in atTop, χA n * χB m = χC m' * χD n')
    -- reflections of the unions of two pieces
    {K : Set Z.Space} (hK : IsCompact K) (hK0 : ∀ x ∈ K, m₁₂.ends.time x ≤ 0)
    {i : Equiv.Perm Z.Space} {U : Z.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hi : m₁₂.bundle.IsSymmetry (fun _ : ℝ => i) (fun _ => U) K)
    (his : (hi.isEquivalence 0 hK).HasSign (-1)) {K' : Set Z'.Space} (hK' : IsCompact K')
    (hK0' : ∀ x ∈ K', m₂₃.ends.time x ≤ 0) {i' : Equiv.Perm Z'.Space}
    {U' : Z'.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hi' : m₂₃.bundle.IsSymmetry (fun _ : ℝ => i') (fun _ => U') K')
    (his' : (hi'.isEquivalence 0 hK').HasSign (-1))
    -- the relation for these reflections
    {T T' : Family m.bundle Unit → Family m.bundle Unit → Prop}
    (hT : ∀ (n : ℕ) {s t : Family m₁₂.bundle Unit} {d e : Family m.bundle Unit},
      s.IsRegularIn m₁₂.ends Q₁₂ (m₁₂.ends.lateData 1) 0 →
      (t.metric (), t.term ()) = hi.image (s.metric (), s.term ()) →
      d.IsRegularIn m.ends Q (m.ends.cylindricalData 1) 0 →
      (hA.lengthened S₂ n.cast_nonneg).IsJoinedAt (hA.longerFrames hA' S₂ n.cast_nonneg d) () s ()
        p₃ () →
      (hA.lengthened S₂ n.cast_nonneg).IsJoinedAt (hA.longerFrames hA' S₂ n.cast_nonneg e) () t ()
        p₃ () → T d e)
    (hT' : ∀ (n : ℕ) {s t : Family m₂₃.bundle Unit} {d e : Family m.bundle Unit},
      s.IsRegularIn m₂₃.ends Q₂₃ (m₂₃.ends.lateData 1) 0 →
      (t.metric (), t.term ()) = hi'.image (s.metric (), s.term ()) →
      d.IsRegularIn m.ends Q (m.ends.cylindricalData 1) 0 →
      (hC.lengthened S₁ n.cast_nonneg).IsJoinedAt (hC.longerFrames hC' S₁ n.cast_nonneg d) () p₁ ()
        s () →
      (hC.lengthened S₁ n.cast_nonneg).IsJoinedAt (hC.longerFrames hC' S₁ n.cast_nonneg e) () p₁ ()
        t () → T' d e)
    (hM : ∀ {s t s' t'} {a a' w : Module.End ℂ (N₁.Generator →₀ ℂ)}, T s t → T' s' t' →
      IsPathMap σ (m.ends.slicedData R) s t a → IsPathMap σ (m.ends.slicedData R) s' t' a' →
      IsPathMap σ (m.ends.slicedData R) s s' w → ∃ B K : Module.End ℂ (N₁.Generator →₀ ℂ),
        Function.Bijective B ∧ a - a' - 2 • w =
          B + N₁.orientation.differential ∘ₗ K - K ∘ₗ N₁.orientation.differential)
    -- data which are joined in two orders
    (hV : ∃ k : ℕ, ∀ l ≥ k, ∀ n ≥ k, ∀ n' ≥ k, ∀ l' ≥ k, ∀ {y : Family m₁₂.bundle Unit}
      {y' : Family m₂₃.bundle Unit} {p p' : Family m.bundle Unit},
      (hB.lengthened S₁ l.cast_nonneg).IsJoinedAt (hB.longerFrames hB' S₁ l.cast_nonneg y) () p₁ ()
        p₂ () →
      (hA.lengthened S₂ n.cast_nonneg).IsJoinedAt (hA.longerFrames hA' S₂ n.cast_nonneg p) () y ()
        p₃ () →
      (hD.lengthened S₂ n'.cast_nonneg).IsJoinedAt (hD.longerFrames hD' S₂ n'.cast_nonneg y') ()
        p₂ () p₃ () →
      (hC.lengthened S₁ l'.cast_nonneg).IsJoinedAt (hC.longerFrames hC' S₁ l'.cast_nonneg p') ()
        p₁ () y' () → Family.AreLinked m.ends.outgoing.swap Q
          (m.ends.outgoing.swap.cylindricalData 1) p p')
    -- the composite of the first and the last map
    {h₀ : (N₀.Generator →₀ ℂ) →ₗ[ℂ] N₂.Generator →₀ ℂ} {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (e₁ : N₂.orientation.differential ∘ₗ h₀ + h₀ ∘ₗ N₀.orientation.differential =
      z₀ • (Entries.chainMap fun x y => (σ₁.number h₁.toIsOver univ (limits x y) : ℂ)) ∘ₗ
        Entries.chainMap fun x y => (σ₃.number h₃.toIsOver univ (limits x y) : ℂ))
    (hf : N₁.orientation.differential ∘ₗ
        (Entries.chainMap fun x y => (σ₃.number h₃.toIsOver univ (limits x y) : ℂ)) =
      (Entries.chainMap fun x y => (σ₃.number h₃.toIsOver univ (limits x y) : ℂ)) ∘ₗ
        N₀.orientation.differential)
    (hg : N₂.orientation.differential ∘ₗ
        (Entries.chainMap fun x y => (σ₁.number h₁.toIsOver univ (limits x y) : ℂ)) =
      (Entries.chainMap fun x y => (σ₁.number h₁.toIsOver univ (limits x y) : ℂ)) ∘ₗ
        N₁.orientation.differential) :
    LinearMap.range (homologyMap _ hf) = LinearMap.ker (homologyMap _ hg) := by
  obtain hN₁ | hN₁ := isEmpty_or_nonempty N₁.Generator
  · exact Subsingleton.elim _ _
  have hd (N : FloerSlice) : N.differential * N.differential = 0 := (ho₀ N).differential_mul_self
  have hk := (comparisonLaws_of_isLateClosed σ₂ ho₀ (by simp) (fun _ => m₂.exists_time_pos)
    (isLateClosed_cylindricalData one_pos) one_pos hQ₂).comp_chainMap hd h₂
  have hE : N₁.orientation.differential ∘ₗ N₁.orientation.differential = 0 :=
    N₁.matrix_injective ((N₁.matrix_mul_matrix _ _).symm.trans (hd N₁))
  have y := Model.comparisonLaws ho₀ hQ.isLate σ
  have hn (n : ℕ) : (0 : ℝ) ≤ n := n.cast_nonneg
  have hl : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hR0 : 0 < R := by linarith
  have h𝒟 : m.ends.cylindricalData 1 ⊆ m.ends.slicedData R :=
    (cylindricalData_subset one_pos).trans (slicedData_mono hR)
  have z₁₂ : (1, Q₁₂.toFun) ∈ m₁₂.ends.lateData 1 := ⟨fun _ _ => rfl, fun A x hx =>
    Q₁₂.eq_zero fun h => (hQ₁₂.le_time x h).not_gt hx, hQ₁₂.isLate⟩
  have z₂₃ : (1, Q₂₃.toFun) ∈ m₂₃.ends.lateData 1 := ⟨fun _ _ => rfl, fun A x hx =>
    Q₂₃.eq_zero fun h => (hQ₂₃.le_time x h).not_gt hx, hQ₂₃.isLate⟩
  refine range_eq_ker_of_eventually (S := {p | p.IsRegularIn m.ends Q (m.ends.slicedData R) 0})
    (R := IsPathMap σ (m.ends.slicedData R)) (l := atTop)
    (R₁ := IsPathMap σ₁₂ (m₁₂.ends.cylindricalData 1))
    (R₂ := IsPathMap σ₂₃ (m₂₃.ends.cylindricalData 1))
    (X₁ := fun n x => x.IsIn m₁₂.ends Q₁₂ (m₁₂.ends.cylindricalData 1) ∧
      (hB.lengthened S₁ (hn n)).IsJoinedAt (hB.longerFrames hB' S₁ (hn n) x) () p₁ () p₂ ())
    (X₂ := fun n x => x.IsIn m₂₃.ends Q₂₃ (m₂₃.ends.cylindricalData 1) ∧
      (hD.lengthened S₂ (hn n)).IsJoinedAt (hD.longerFrames hD' S₂ (hn n) x) () p₂ () p₃ ())
    (J := fun n p d => d.IsIn m.ends Q (m.ends.cylindricalData 1) ∧
      (hA.lengthened S₂ (hn n)).IsJoinedAt (hA.longerFrames hA' S₂ (hn n) d) () p () p₃ ())
    (J' := fun n p d => d.IsIn m.ends Q (m.ends.cylindricalData 1) ∧
      (hC.lengthened S₁ (hn n)).IsJoinedAt (hC.longerFrames hC' S₁ (hn n) d) () p₁ () p ())
    (χ₁ := fun n => χB n) (χ₂ := fun n => χD n) (χ := fun n => χA n) (χ' := fun n => χC n)
    (T₁ := fun s t => s.IsRegularIn m₁₂.ends Q₁₂ (m₁₂.ends.lateData 1) 0 ∧
      (t.metric (), t.term ()) = hi.image (s.metric (), s.term ()))
    (T₂ := fun s t => s.IsRegularIn m₂₃.ends Q₂₃ (m₂₃.ends.lateData 1) 0 ∧
      (t.metric (), t.term ()) = hi'.image (s.metric (), s.term ()))
    (T := T) (T' := T') (c := -2 * homotopySign Unit) hf hg hk hE hz₀ e₁ y.isPathSystem hM ?hN ?hN'
    ?hJ ?hJ' ?hU ?hU' ?hT ?hT' ?hV ?hW
  case hN =>
    obtain ⟨R', hR'⟩ := hQ₁₂.exists_isSliceTermAfter
    exact eventually_exists_isJoinedAt_image xB hl (by simp) (by simp) (by simp)
      (fun _ => m₁₂.exists_time_pos) (fun _ => m₁.exists_time_pos) (fun _ => m₂.exists_time_pos)
      one_pos hQ₁₂.le_time hQ₁₂.isLocalOver hQ₁₂.isLate hR' ho₀ hK hK0 hi his hQ₁ hQ₂ h₁ h₂
  case hN' =>
    obtain ⟨R', hR'⟩ := hQ₂₃.exists_isSliceTermAfter
    exact eventually_exists_isJoinedAt_image xD hl (by simp) (by simp) (by simp)
      (fun _ => m₂₃.exists_time_pos) (fun _ => m₂.exists_time_pos) (fun _ => m₃.exists_time_pos)
      one_pos hQ₂₃.le_time hQ₂₃.isLocalOver hQ₂₃.isLate hR' ho₀ hK' hK0' hi' his' hQ₂ hQ₃ h₂ h₃
  case hJ =>
    obtain ⟨R', hR'⟩ := hQ.exists_isSliceTermAfter
    exact fun h => h.eventually_exists_isJoinedAt_left m.ends.isReindexed_swap_outgoing
      m₁₂.ends.isReindexed_outgoing m₃.ends.isReindexed_swap_outgoing hl hR0 hQ.le_time
      hQ.isLocalOver hR' one_pos z₁₂ hQ₃ h₃.toIsIn
  case hJ' =>
    obtain ⟨R', hR'⟩ := hQ.exists_isSliceTermAfter
    exact fun h => h.eventually_exists_isJoinedAt_right m.ends.isReindexed_swap_outgoing
      m₁.ends.isReindexed_outgoing m₂₃.ends.isReindexed_swap_outgoing hl hR0 hQ.le_time
      hQ.isLocalOver hR' one_pos hQ₁ z₂₃ h₁.toIsIn
  case hU =>
    obtain ⟨R', hR'⟩ := hQ.exists_isSliceTermAfter
    exact fun h => (eventually_isPathMap_left xA hl (by simp) (by simp) (by simp)
      (fun _ => m.exists_time_pos) (fun _ => m₁₂.exists_time_pos) (fun _ => m₃.exists_time_pos)
      hR0 hQ.le_time hQ.isLocalOver hR' ho₀ one_pos z₁₂ hQ₃ y h𝒟 mem_slicedData_congr h h₃).mono
        fun n h d e hd he => h d e ⟨hd.1.toIsOver, fun x => h𝒟 (hd.1.mem x)⟩
          ⟨he.1.toIsOver, fun x => h𝒟 (he.1.mem x)⟩ hd.2 he.2
  case hU' =>
    obtain ⟨R', hR'⟩ := hQ.exists_isSliceTermAfter
    exact fun h => (eventually_isPathMap_right xC hl (by simp) (by simp) (by simp)
      (fun _ => m.exists_time_pos) (fun _ => m₁.exists_time_pos) (fun _ => m₂₃.exists_time_pos)
      hR0 hQ.le_time hQ.isLocalOver hR' ho₀ one_pos hQ₁ z₂₃ y h𝒟 mem_slicedData_congr h₁ h).mono
        fun n h d e hd he => h d e ⟨hd.1.toIsOver, fun x => h𝒟 (hd.1.mem x)⟩
          ⟨he.1.toIsOver, fun x => h𝒟 (he.1.mem x)⟩ hd.2 he.2
  case hT =>
    exact fun hst => .of_forall fun n d hd e hsd hte =>
      hT n hst.1 hst.2 ⟨hsd.1, hd.isRegularTo⟩ hsd.2 hte.2
  case hT' =>
    exact fun hst => .of_forall fun n d hd e hsd hte =>
      hT' n hst.1 hst.2 ⟨hsd.1, hd.isRegularTo⟩ hsd.2 hte.2
  case hV =>
    obtain ⟨k, hk⟩ := hV
    filter_upwards [eventually_ge_atTop k] with l hl
    filter_upwards [eventually_ge_atTop k] with n hn
    filter_upwards [eventually_ge_atTop k] with n' hn'
    filter_upwards [eventually_ge_atTop k] with l' hl' x d hd x' d' hd' hx hxd hx' hxd'
    exact isPathMap_zero_of_areLinked y mem_slicedData_congr (by simp) (fun _ => m.exists_time_pos)
      hd hd' m.ends.isReindexed_swap_outgoing
      ((m.ends.isReindexed_swap_outgoing.cylindricalData_eq 1).subset.trans h𝒟)
      (hk l hl n hn n' hn' l' hl' hx.2 hxd.2 hx'.2 hxd'.2)
  case hW =>
    intro hk0
    have h₀ : Nonempty N₀.Generator := not_isEmpty_iff.1 fun h => hk0 (Subsingleton.elim _ _)
    have h₂ : Nonempty N₂.Generator := not_isEmpty_iff.1 fun h => hk0 (Subsingleton.elim _ _)
    exact (hχ h₀ hN₁ h₂).mono fun l h => h.mono fun n h => h.mono fun n' h => h.mono fun l' h => by
      exact_mod_cast h

end FurtherProofs.InstantonKnot.Bordism
