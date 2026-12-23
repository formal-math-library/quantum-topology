/-
Two framed manifolds with an end are joined along a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Glue
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Restrict

/-!
# The union along a neck

From two framed manifolds with opposite infinite ends one gets, for every length, a manifold with a
neck of this length, of which they are the halves.

## Main results

* `FurtherProofs.PropertyP.Piece.exists_isLongNeck`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

namespace Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X L R : Piece G q}

/-- The slope of a function which is `±s` up to a constant in an identification. -/
theorem abs_frameDeriv_le_of_identification {i : OpenPartialHomeomorph L X}
    (hi : IsFrameIdentification L.frame X.frame i) {s : L → ℝ} (hs : IsNeckTimeFunction G L.frame s)
    {σ : X → ℝ} (hσ : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ σ) {a c : ℝ} (ha : |a| = 1)
    (h : ∀ x ∈ i.source, σ (i x) = a * s x + c) {x : L} (hx : x ∈ i.source) (m : Fin 4) :
    |frameDeriv X.frame m σ (i x)| ≤ 1 := by
  have h1 : HasDerivAt (fun t => a * t + c) a (s x) := by
    simpa using ((hasDerivAt_id (s x)).const_mul a).add_const c
  have h2 : σ ∘ i =ᶠ[𝓝 x] fun x => a * s x + c := by
    filter_upwards [i.open_source.mem_nhds hx] with y hy using h y hy
  have h3 := frameDeriv_comp_real (e := L.frame) h1.differentiableAt
    (hs.contMDiff.mdifferentiableAt (x := x) (by simp)) m
  rw [← hi.frameDeriv_comp hx m (hσ.mdifferentiableAt (by simp)), frameDeriv, h2.mfderiv_eq]
  refine (congrArg abs h3).trans_le ?_
  rw [h1.deriv, abs_mul, ha, one_mul]
  exact hs.abs_frameDeriv_le m x

/-- **The union along a neck.**  Parts of two pieces on which the time is between `0` and `2 T` are
identified so that the time is reversed.  Then there is a piece with a neck of length `2 T` whose
halves they are. -/
theorem exists_isLongNeck {s : L → ℝ} {s' : R → ℝ} (hs : IsNeckTimeFunction G L.frame s)
    (hs' : IsNeckTimeFunction G R.frame s') {T : ℝ} (hT : 0 < T) {σ₀ : OpenPartialHomeomorph L R}
    (hσ : IsFrameIdentification L.frame R.frame σ₀) (hne : σ₀.source.Nonempty)
    (hsource : σ₀.source = {x | 0 < s x ∧ s x < 2 * T})
    (htarget : σ₀.target = {y | 0 < s' y ∧ s' y < 2 * T})
    (htime : ∀ x ∈ σ₀.source, s' (σ₀ x) = 2 * T - s x)
    (hsmul : ∀ (g : G), ∀ x ∈ σ₀.source, σ₀ (g • x) = g • σ₀ x) :
    ∃ (X : Piece G q) (i : OpenPartialHomeomorph L X) (k : OpenPartialHomeomorph R X) (σ : X → ℝ),
      IsLongNeck G L.frame R.frame X.frame i k s s' σ T ∧ ∀ x ∈ σ₀.source, i x = k (σ₀ x) := by
  have hc : Continuous s := hs.contMDiff.continuous
  have hc' : Continuous s' := hs'.contMDiff.continuous
  let U : Opens L := ⟨{x | s x < 2 * T}, isOpen_lt hc continuous_const⟩
  let V : Opens R := ⟨{y | s' y < 2 * T}, isOpen_lt hc' continuous_const⟩
  let W : Opens L := ⟨σ₀.source, σ₀.open_source⟩
  have hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U := fun g x hx => (hs.smul g x).trans_lt hx
  have hV : ∀ (g : G), ∀ y ∈ V, g • y ∈ V := fun g y hy => (hs'.smul g y).trans_lt hy
  have hW : ∀ (g : G), ∀ x ∈ W, g • x ∈ W := fun g x hx => by
    have h1 : x ∈ σ₀.source := hx
    show g • x ∈ σ₀.source
    rw [hsource] at h1 ⊢
    simpa only [mem_ofPred_eq, hs.smul] using h1
  have hWs : ∀ x : W, 0 < s x ∧ s x < 2 * T := fun x => by
    have h1 : (x : L) ∈ σ₀.source := x.2
    rwa [hsource] at h1
  have hWs' : ∀ x : W, s' (σ₀ x) = 2 * T - s x := fun x => htime x x.2
  obtain ⟨x₀, hx₀⟩ := hne
  have : Nonempty U := ⟨⟨x₀, (hWs ⟨x₀, hx₀⟩).2⟩⟩
  have : Nonempty V := ⟨⟨σ₀ x₀, by
    show s' (σ₀ x₀) < 2 * T
    rw [hWs' ⟨x₀, hx₀⟩]
    linarith [(hWs ⟨x₀, hx₀⟩).1]⟩⟩
  -- the neck
  have hk₀ : IsEmbedding (X := L.restrict W hW) (Y := R) (fun x : W => σ₀ x) :=
    isEmbedding_of_identification hσ (fun _ h => h) fun g x hx => hsmul g x hx
  have hj := isEmbedding_codRestrict (isEmbedding_val W hW) U hU fun x => (hWs x).2
  have hk := isEmbedding_codRestrict hk₀ V hV fun x => (hWs' x).trans_lt (by linarith [(hWs x).1])
  have hVW : ∀ y : V, 0 < s' y → ∃ x : W, σ₀ x = y := fun y hy => by
    have h1 : (y : R) ∈ σ₀.target := by
      rw [htarget]
      exact ⟨hy, y.2⟩
    exact ⟨⟨_, σ₀.map_target h1⟩, σ₀.right_inv h1⟩
  have hL : (fun x : W => (⟨x, (hWs x).2⟩ : U)) '' {x | 0 ≤ s x - T} = {x : U | T ≤ s x} := by
    ext x
    refine ⟨?_, fun hx => ⟨⟨x, ?_⟩, ?_, rfl⟩⟩
    · rintro ⟨y, hy, rfl⟩
      have h1 : 0 ≤ s y - T := hy
      exact sub_nonneg.1 h1
    · show (x : L) ∈ σ₀.source
      rw [hsource]
      exact ⟨hT.trans_le hx, x.2⟩
    · exact sub_nonneg.2 (show T ≤ s x from hx)
  have hR : (fun x : W => (⟨σ₀ x, (hWs' x).trans_lt (by linarith [(hWs x).1])⟩ : V)) ''
      {x | s x - T ≤ 0} = {y : V | T ≤ s' y} := by
    ext y
    refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      show T ≤ s' (σ₀ x)
      rw [hWs']
      have h1 : s x - T ≤ 0 := hx
      linarith
    · obtain ⟨x, hx⟩ := hVW y (hT.trans_le hy)
      refine ⟨x, ?_, Subtype.ext hx⟩
      have h1 : T ≤ s' (σ₀ x) := hx ▸ hy
      rw [hWs'] at h1
      show s x - T ≤ 0
      linarith
  obtain ⟨X, l, r, hl, hr, hP, hlr, hX⟩ := exists_glue hj hk (t := fun x : W => s x - T)
    (hL ▸ isClosed_le continuous_const (hc.comp continuous_subtype_val))
    (hR ▸ isClosed_le continuous_const (hc'.comp continuous_subtype_val))
  obtain ⟨σ, hσl, hσr, hσc⟩ := exists_function hl.injective hl.isLocalDiffeomorph hr.injective
    hr.isLocalDiffeomorph hX (f := fun x : U => s x - T) (g := fun y : V => T - s' y)
    (fun x y h => by
      obtain ⟨p, rfl, rfl⟩ := hlr x y h
      show s p.1 - T = T - s' (σ₀ p.1)
      rw [hWs' p]
      ring) ((hs.contMDiff.comp contMDiff_subtype_val).sub contMDiff_const)
      (contMDiff_const.sub (hs'.contMDiff.comp contMDiff_subtype_val))
  obtain ⟨i, hi, hi', hi1, hil⟩ := exists_identification_of_restrict hl
  obtain ⟨k, hk, hk', hk1, hkr⟩ := exists_identification_of_restrict hr
  have hVl : ∀ y : V, 0 < s' y → ∃ x : U, l x = r y := fun y hy => by
    obtain ⟨x, hx⟩ := hVW y hy
    refine ⟨⟨x, (hWs x).2⟩, (hP x).trans (congrArg r (Subtype.ext hx))⟩
  have hUr : ∀ x : U, 0 < s x → ∃ y : V, r y = l x := fun x hx =>
    ⟨_, (hP ⟨x, by
      show (x : L) ∈ σ₀.source
      rw [hsource]
      exact ⟨hx, x.2⟩⟩).symm⟩
  have hUs : ∀ x : U, s x < 2 * T := fun x => x.2
  have hVs : ∀ y : V, s' y < 2 * T := fun y => y.2
  have hlT : ∀ x : U, σ (l x) < T := fun x => (hσl x).trans_lt (by linarith [hUs x])
  have hrT : ∀ y : V, -σ (r y) < T := fun y =>
    (congrArg Neg.neg (hσr y)).trans_lt (by linarith [hVs y])
  refine ⟨X, i, k, σ, ⟨⟨hi1, hi, ?_, fun x hx => ?_, fun g x hx => ?_⟩,
    ⟨hk1, hk, ?_, fun y hy => ?_, fun g y hy => ?_⟩, ⟨hσc, fun g z => ?_, fun m z => ?_⟩, hs, hs'⟩,
    fun x hx => ?_⟩
  · rw [hi']
    ext z
    refine ⟨?_, fun hz => ?_⟩
    · rintro ⟨x, rfl⟩
      exact hlT x
    · rcases hX z with h1 | ⟨y, rfl⟩
      · exact h1
      · have h1 : T - s' y.1 < T := (hσr y).symm.trans_lt hz
        exact hVl y (by linarith)
  · exact (congrArg σ (hil ⟨x, hx⟩)).trans (hσl ⟨x, hx⟩)
  · exact (hil ⟨g • x, hU g x hx⟩).trans ((hl.map_smul g (⟨x, hx⟩ : U)).trans
      (congrArg (g • ·) (hil ⟨x, hx⟩).symm))
  · rw [hk']
    ext z
    refine ⟨?_, fun hz => ?_⟩
    · rintro ⟨y, rfl⟩
      exact hrT y
    · rcases hX z with ⟨x, rfl⟩ | h1
      · have h1 : -(s x.1 - T) < T := (congrArg Neg.neg (hσl x)).symm.trans_lt hz
        exact hUr x (by linarith)
      · exact h1
  · exact (congrArg (fun z => -σ z) (hkr ⟨y, hy⟩)).trans ((congrArg Neg.neg (hσr ⟨y, hy⟩)).trans
      (neg_sub _ _))
  · exact (hkr ⟨g • y, hV g y hy⟩).trans ((hr.map_smul g (⟨y, hy⟩ : V)).trans
      (congrArg (g • ·) (hkr ⟨y, hy⟩).symm))
  · rcases hX z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ((congrArg σ (hl.map_smul g x)).symm.trans (hσl _)).trans
        ((congrArg (· - T) (hs.smul g x.1)).trans (hσl x).symm)
    · exact ((congrArg σ (hr.map_smul g y)).symm.trans (hσr _)).trans
        ((congrArg (T - ·) (hs'.smul g y.1)).trans (hσr y).symm)
  · rcases hX z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · have h1 := abs_frameDeriv_le_of_identification hi1 hs hσc (a := 1) (c := -T) (by simp)
        (fun x hx => by
          rw [hi] at hx
          refine ((congrArg σ (hil ⟨x, hx⟩)).trans (hσl ⟨x, hx⟩)).trans ?_
          ring) (x := x.1) (by rw [hi]; exact x.2) m
      exact (congrArg (fun z => |frameDeriv X.frame m σ z|) (hil x)).symm.trans_le h1
    · have h1 := abs_frameDeriv_le_of_identification hk1 hs' hσc (a := -1) (c := T) (by simp)
        (fun y hy => by
          rw [hk] at hy
          refine ((congrArg σ (hkr ⟨y, hy⟩)).trans (hσr ⟨y, hy⟩)).trans ?_
          ring) (x := y.1) (by rw [hk]; exact y.2) m
      exact (congrArg (fun z => |frameDeriv X.frame m σ z|) (hkr y)).symm.trans_le h1
  · have h1 := hWs ⟨x, hx⟩
    refine (hil ⟨x, h1.2⟩).trans ((hP ⟨x, hx⟩).trans (hkr ⟨σ₀ x, ?_⟩).symm)
    show s' (σ₀ x) < 2 * T
    rw [htime x hx]
    linarith [h1.1]

end Piece

end FurtherProofs.PropertyP
