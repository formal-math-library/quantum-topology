/-
Lemmas only: a sampled start from a cut of space with a piece carried to it.
-/
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Assembly.Carried
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Assembly.ClassGlue
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Assembly.ModelPiece
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Assembly.SampledStart
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Coarse.StageA
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Families.Carry
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Families.Generic
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Families.Parts
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Families.ZeroLink
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Fine.Axis
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Fine.Family
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Fine.InnerRegion
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Fine.SmoothedSign

/-!
# The sampled start of a cut

Let a taut piece with sutures on every component of its edge be carried to the outside of a cut of
space, let the suture of the cut be a link and let both signed parts of its edge carry the loops
inside.  The cut moves to general position, then to the value of a two-sided set of cubes and a
function cutting it, and on a fine subdivision to the smoothed signs.  The piece, the link and the
parts follow, so the signed layout of the fine cubes is a sampled start for a twin of the piece.

## Main results

* `FloerLinks.Detection.exists_isSignedStart`, `FloerLinks.Detection.exists_hasSampledStart`
-/

noncomputable section

open Set Function Grid.Cubical Canon.Sutured
open Canon (SphereThree toSphereThree)
open FloerLinks.Lattice
open scoped Manifold ContDiff

namespace FloerLinks.Detection

variable {n : ℕ} {f s : EuclideanSpace ℝ (Fin 3) → ℝ}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {P : Piece SphereThree} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}

/-- The start when the link turns in the positive sense. -/
theorem exists_isSignedStart_of_pos (hf : ContDiff ℝ ∞ f) (hs : ContDiff ℝ ∞ s)
    (hc : IsCompact {x | f x ≤ 0}) (hreg : ∀ x, f x = 0 → fderiv ℝ f x ≠ 0)
    (htr : ∀ x, f x = 0 → s x = 0 → Surjective (fderiv ℝ (fun y => (f y, s y)) x))
    (hK : L.toSphere.IsotopicB K)
    (hrange : (⋃ i, range (L i)) = {x | f x = 0 ∧ s x = 0})
    (hturn : ∀ i t v w,
      0 < (1 : ℝ) * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![deriv (L i) t, v, w] →
        0 < fderiv ℝ f (L i t) v * fderiv ℝ s (L i t) w -
          fderiv ℝ f (L i t) w * fderiv ℝ s (L i t) v)
    (hP : IsCarried P e f s) (ht : P.IsTaut) (hfill : P.filled = ∅) (hE : P.HasEdgeSutures)
    (hne : P.sutures.Nonempty)
    (hparts : ∀ (b : Bool) a, f a ≤ 0 → ∃ A : Set (EuclideanSpace ℝ (Fin 3)),
      A ⊆ {x | f x = 0 ∧ 0 ≤ (bif b then 1 else -1) * s x} ∧ IsPathConnected A ∧
      (∀ x, f x = 0 → 0 ≤ (bif b then 1 else -1) * s x → JoinedIn {x | f x ≤ 0} a x → x ∈ A) ∧
      (∀ x ∈ A, JoinedIn {x | f x ≤ 0} a x) ∧
      ∃ o ∈ A, ∀ p : Path o o, range p ⊆ {x | f x ≤ 0} →
        ∃ q : Path o o, range q ⊆ A ∧ ∃ F : Path.Homotopy p q, range F ⊆ {x | f x ≤ 0}) :
    ∃ P' : Piece SphereThree, P'.IsTaut ∧ P'.height = P.height ∧ P'.sutures = P.sutures ∧
      P'.filled = ∅ ∧ ∃ N Q σ c₀, IsSignedStart K N Q σ c₀ P' := by
  -- general position
  obtain ⟨H₁, S₁, h₁, e₁f, e₁s, hgen⟩ := exists_isGenericCut hf hs hc hreg htr
  subst e₁f e₁s
  -- the coarse interface
  obtain ⟨N, Q₀, g, hint, hfam⟩ := exists_coarse_interface hgen
  obtain ⟨M₁, hM₁, hlayered⟩ := hint.exists_threshold_layered
  obtain ⟨M₂, hclass⟩ := hint.exists_isCurveOf
  obtain ⟨M₃, -, hsmooth⟩ := hint.exists_threshold_smoothedSign
  -- one width for all of them
  obtain ⟨M, hM, hM₁', hM₂, hM₃⟩ : ∃ M : ℕ, 0 < M ∧ M₁ ≤ M ∧ M₂ ≤ M ∧ M₃ ≤ M :=
    ⟨M₁ + M₂ + M₃ + 1, by omega, by omega, by omega, by omega⟩
  set κ : ℝ := 1 / M with hκdef
  have hκ : 0 < κ := by positivity
  have hκ₁ : κ ≤ 1 := by
    rw [hκdef, one_div]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hM)
  obtain ⟨H₂, S₂, h₂, e₂f, e₂s, e₂H, e₂S⟩ := hfam κ hκ hκ₁
  obtain ⟨h₃, hzero, hmixed⟩ := hsmooth M hM₃
  set Q := fineCubes M Q₀ with hQdef
  set sg := sampledSign (N * M) g
  have hQ : IsTwoSided Q := hint.twoSided.fineCubes hM
  have hNM : 0 < N * M := Nat.mul_pos hint.pos hM
  set T := smoothedSign (N * M) Q sg
  have hT : ContDiff ℝ ∞ T := contDiff_smoothedSign
  have hsigns : ∀ y, sideValue (N * M) 1 Q y = 1 / 16 →
      (IsPureAt (N * M) 1 (signedLayout Q sg) y true → T y < 0) ∧
        (IsPureAt (N * M) 1 (signedLayout Q sg) y false → 0 < T y) := fun y hy =>
    hQ.smoothedSign_signs_of_lt (by linarith) (by linarith)
  have hneg := fun y hy => (hsigns y hy).1
  have hpos := fun y hy => (hsigns y hy).2
  have hmix : ∀ y, sideValue (N * M) 1 Q y = 1 / 16 →
      ¬IsPureAt (N * M) 1 (signedLayout Q sg) y true →
      ¬IsPureAt (N * M) 1 (signedLayout Q sg) y false →
      ∃ w : Space, (∀ q, ¬IsInOverlap (N * M) 1 y q → w (axisIndex q) = 0) ∧
        fderiv ℝ (sideValue (N * M) 1 Q) y w = 0 ∧ 0 < fderiv ℝ T y w ∧
          0 ≤ balanceSlope (N * M) 1 (signedLayout Q sg) y w := fun y hy h₁ h₂ =>
    (hmixed y h₁ h₂).imp fun w hw => ⟨hw.1, hw.2.1, hw.2.2.1, by
      rw [hQ.balanceSlope_signedLayout (cubeOf_notMem_of_sideValue_lt (by linarith))]
      exact hw.2.2.2⟩
  have hinner : ∀ y, sideValue (N * M) 1 Q y = 15 / 16 →
      (IsPureAt (N * M) 1 (signedLayout Q sg) y true → 0 < T y) ∧
        (IsPureAt (N * M) 1 (signedLayout Q sg) y false → T y < 0) := fun y hy => by
    have hm := hQ.cubeOf_mem_of_le_sideValue hy.ge
    constructor <;> intro h <;>
      simpa [hm, sideSgn] using hQ.smoothedSign_pos_of_isPureAt (by linarith) (by linarith) h
  have hUU : (fun y => 1 / 16 - sideValue (N * M) 1 Q y) =
      fun y => 1 / 16 - sideValue N κ Q₀ y := funext fun y => by
      rw [hQdef, sideValue_fineCubes hM, hκdef, ← one_div]
  -- the piece, the link and the parts along the families
  obtain ⟨ea, hPa⟩ := h₁.exists_isCarried hP
  obtain ⟨eb, hPb⟩ := h₂.exists_isCarried (P := P) (e := ea) (by rw [e₂f, e₂s]; exact hPa)
  rw [e₂H, e₂S, ← hUU] at hPb
  obtain ⟨ec, hPc⟩ := h₃.exists_isCarried (P := P) (e := eb) (by simpa using hPb)
  simp only [sub_self, zero_mul, one_mul, zero_add] at hPc
  obtain ⟨La, hLa, hra, hta⟩ := h₁.exists_link L hrange hturn
  obtain ⟨Lb, hLb, hrb, htb⟩ := h₂.exists_link La (σ := 1) (by rw [e₂f, e₂s]; exact hra)
    (by rw [e₂f, e₂s]; exact hta)
  rw [e₂H, e₂S] at hrb htb
  have hpartsc : ∀ (b : Bool) a, 1 / 16 - sideValue (N * M) 1 Q a ≤ 0 → ∃ A : Set Space,
      A ⊆ {x | 1 / 16 - sideValue (N * M) 1 Q x = 0 ∧ 0 ≤ (bif b then 1 else -1) * T x} ∧
      IsPathConnected A ∧
      (∀ x, 1 / 16 - sideValue (N * M) 1 Q x = 0 → 0 ≤ (bif b then 1 else -1) * T x →
        JoinedIn {x | 1 / 16 - sideValue (N * M) 1 Q x ≤ 0} a x → x ∈ A) ∧
      (∀ x ∈ A, JoinedIn {x | 1 / 16 - sideValue (N * M) 1 Q x ≤ 0} a x) ∧
      ∃ o ∈ A, ∀ p : Path o o, range p ⊆ {x | 1 / 16 - sideValue (N * M) 1 Q x ≤ 0} →
        ∃ q : Path o o, range q ⊆ A ∧
          ∃ F : Path.Homotopy p q, range F ⊆ {x | 1 / 16 - sideValue (N * M) 1 Q x ≤ 0} := by
    intro b
    have ha := h₁.exists_part b (hparts b)
    have hb := h₂.exists_part b (by rw [e₂f, e₂s]; exact ha)
    rw [e₂H, e₂S, ← hUU] at hb
    have hc' := h₃.exists_part b (by simpa using hb)
    simpa using hc'
  -- the layout
  obtain ⟨z, hz⟩ := hne
  obtain ⟨y₀, hy₀⟩ : ∃ y, sideValue (N * M) 1 Q y = 1 / 16 := by
    obtain ⟨x, hx⟩ : ec.symm z ∈ range toSphereThree := by
      rw [Canon.range_toSphereThree]
      intro hx
      exact hPc.pole.ne' ((congrArg P.height ((congrArg ec hx.symm).trans
        (ec.apply_symm_apply z))).trans hz.1)
    refine ⟨x, (sub_eq_zero.1 ((hPc.height x).2.1 ?_)).symm⟩
    rw [hx, ec.apply_symm_apply]
    exact hz.1
  have hneQ : (outerFaces Q).Nonempty :=
    let ⟨f, hf, _⟩ := exists_face_vertexNear (κ := 1) (N := N * M) (P := Q) (y := y₀) one_pos
      le_rfl (by rw [hy₀]; norm_num) (by rw [hy₀]; norm_num)
    ⟨f, hf⟩
  have : Infinite Vertex := .of_injective (fun k : ℤ => (⟨k, 0, 0⟩ : Vertex)) fun a b h => by
    simpa using h
  obtain ⟨c₀, hc₀⟩ := Infinite.exists_notMem_finset Q
  have hout : ∀ c ∉ Q, SameRegion (↑(outerFaces Q) : Set Square) c₀ c := fun c hcQ =>
    hQ.sameRegion_of_isCarried hNM one_pos le_rfl hPc hc₀ hcQ
  obtain ⟨P', htw, ht', hfill', hmodel⟩ := hQ.exists_model_piece (σ := sg) hNM one_pos le_rfl hc₀
    hout ht hfill hT hPc hneg hpos hmix
  refine ⟨P', ht', htw.1, htw.sutures_eq, hfill', N * M, Q, sg, c₀, hNM, hQ, hlayered M hM₁', hneQ,
    hQ.exists_edgeChained_of_isCarried hNM one_pos le_rfl hPc hE hneg hpos, hc₀, hout,
    ⟨1, ec.symm, hmodel⟩,
    fun c hcQ => hQ.isProductRegion_signedLayout hNM hcQ hT hzero hinner hpartsc,
    fun S next hS hchain => hclass M hM₂ Lb 1 one_pos hrb htb K
      ((hLa.trans hLb).symm.toSphere.trans hK) S next hS fun u v => ?_⟩
  exact (sum_level_zero_signedLayout Q sg u v).trans (hchain u v)

/-- **A signed start from a cut of space**, for a twin of the piece or of its exchange. -/
theorem exists_isSignedStart (hf : ContDiff ℝ ∞ f) (hs : ContDiff ℝ ∞ s)
    (hc : IsCompact {x | f x ≤ 0}) (hreg : ∀ x, f x = 0 → fderiv ℝ f x ≠ 0)
    (htr : ∀ x, f x = 0 → s x = 0 → Surjective (fderiv ℝ (fun y => (f y, s y)) x))
    (hK : L.toSphere.IsotopicB K)
    {σ : ℝ} (hσ : σ ≠ 0) (hrange : (⋃ i, range (L i)) = {x | f x = 0 ∧ s x = 0})
    (hturn : ∀ i t v w,
      0 < σ * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![deriv (L i) t, v, w] →
        0 < fderiv ℝ f (L i t) v * fderiv ℝ s (L i t) w -
          fderiv ℝ f (L i t) w * fderiv ℝ s (L i t) v)
    (hP : IsCarried P e f s) (ht : P.IsTaut) (hfill : P.filled = ∅) (hE : P.HasEdgeSutures)
    (hne : P.sutures.Nonempty)
    (hparts : ∀ (b : Bool) a, f a ≤ 0 → ∃ A : Set (EuclideanSpace ℝ (Fin 3)),
      A ⊆ {x | f x = 0 ∧ 0 ≤ (bif b then 1 else -1) * s x} ∧ IsPathConnected A ∧
      (∀ x, f x = 0 → 0 ≤ (bif b then 1 else -1) * s x → JoinedIn {x | f x ≤ 0} a x → x ∈ A) ∧
      (∀ x ∈ A, JoinedIn {x | f x ≤ 0} a x) ∧
      ∃ o ∈ A, ∀ p : Path o o, range p ⊆ {x | f x ≤ 0} →
        ∃ q : Path o o, range q ⊆ A ∧ ∃ F : Path.Homotopy p q, range F ⊆ {x | f x ≤ 0}) :
    ∃ P' : Piece SphereThree, P'.IsTaut ∧ P'.height = P.height ∧ P'.sutures = P.sutures ∧
      P'.filled = ∅ ∧ ∃ N Q σ c₀, IsSignedStart K N Q σ c₀ P' := by
  rcases hσ.lt_or_gt with hneg | hpos
  · have hd : ∀ x, fderiv ℝ (fun y => -s y) x = -fderiv ℝ s x := fun x => fderiv_fun_neg
    have hparts' := fun (b : Bool) a ha => hparts (!b) a ha
    have hb : ∀ b : Bool, (bif !b then (1 : ℝ) else -1) = -(bif b then 1 else -1) := fun b => by
      cases b <;> simp
    simp only [hb, neg_mul, ← mul_neg] at hparts'
    have hEn : P.neg.HasEdgeSutures := by
      unfold Piece.HasEdgeSutures
      rw [Piece.sutures_neg]
      exact hE
    have htr' : ∀ x, f x = 0 → -s x = 0 →
        Surjective (fderiv ℝ (fun y => (f y, -s y)) x) := fun x hx hsx p => by
      obtain ⟨v, hv⟩ := htr x hx (neg_eq_zero.1 hsx) (p.1, -p.2)
      refine ⟨v, ?_⟩
      rw [(hf.differentiable (by simp) x).fderiv_prodMk (hs.neg.differentiable (by simp) x), hd]
      rw [(hf.differentiable (by simp) x).fderiv_prodMk (hs.differentiable (by simp) x)] at hv
      simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq] at hv
      simp [hv.1, hv.2]
    have hturn' : ∀ i t v w,
        0 < (1 : ℝ) * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![deriv (L i) t, v, w] →
          0 < fderiv ℝ f (L i t) v * fderiv ℝ (fun y => -s y) (L i t) w -
            fderiv ℝ f (L i t) w * fderiv ℝ (fun y => -s y) (L i t) v := fun i t v w hdet => by
      have hswap : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![deriv (L i) t, w, v] =
          -(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![deriv (L i) t, v, w] := by
        simp only [Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply]
        simp
        ring
      have hσdet : 0 < σ *
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![deriv (L i) t, w, v] := by
        rw [hswap, mul_neg, ← neg_mul]
        exact mul_pos (neg_pos.2 hneg) (by simpa using hdet)
      have := hturn i t w v hσdet
      rw [hd, neg_apply, neg_apply]
      linarith
    obtain ⟨P', h1, h2, h3, h4, h5⟩ := exists_isSignedStart_of_pos hf hs.neg hc hreg htr' hK
      (hrange.trans (by simp)) hturn' hP.neg ht.neg hfill hEn (by rwa [Piece.sutures_neg]) hparts'
    exact ⟨P', h1, h2, h3.trans Piece.sutures_neg, h4, h5⟩
  · exact exists_isSignedStart_of_pos hf hs hc hreg htr hK hrange
      (fun i t v w h => hturn i t v w (mul_pos hpos (by simpa using h))) hP ht hfill hE hne hparts

/-- **A sampled start from a cut of space**, for a twin of the piece or of its exchange. -/
theorem exists_hasSampledStart (hf : ContDiff ℝ ∞ f) (hs : ContDiff ℝ ∞ s)
    (hc : IsCompact {x | f x ≤ 0}) (hreg : ∀ x, f x = 0 → fderiv ℝ f x ≠ 0)
    (htr : ∀ x, f x = 0 → s x = 0 → Surjective (fderiv ℝ (fun y => (f y, s y)) x))
    (hK : L.toSphere.IsotopicB K)
    {σ : ℝ} (hσ : σ ≠ 0) (hrange : (⋃ i, range (L i)) = {x | f x = 0 ∧ s x = 0})
    (hturn : ∀ i t v w,
      0 < σ * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![deriv (L i) t, v, w] →
        0 < fderiv ℝ f (L i t) v * fderiv ℝ s (L i t) w -
          fderiv ℝ f (L i t) w * fderiv ℝ s (L i t) v)
    (hP : IsCarried P e f s) (ht : P.IsTaut) (hfill : P.filled = ∅) (hE : P.HasEdgeSutures)
    (hne : P.sutures.Nonempty)
    (hparts : ∀ (b : Bool) a, f a ≤ 0 → ∃ A : Set (EuclideanSpace ℝ (Fin 3)),
      A ⊆ {x | f x = 0 ∧ 0 ≤ (bif b then 1 else -1) * s x} ∧ IsPathConnected A ∧
      (∀ x, f x = 0 → 0 ≤ (bif b then 1 else -1) * s x → JoinedIn {x | f x ≤ 0} a x → x ∈ A) ∧
      (∀ x ∈ A, JoinedIn {x | f x ≤ 0} a x) ∧
      ∃ o ∈ A, ∀ p : Path o o, range p ⊆ {x | f x ≤ 0} →
        ∃ q : Path o o, range q ⊆ A ∧ ∃ F : Path.Homotopy p q, range F ⊆ {x | f x ≤ 0}) :
    ∃ P' : Piece SphereThree, P'.IsTaut ∧ P'.height = P.height ∧ P'.sutures = P.sutures ∧
      P'.filled = ∅ ∧ HasSampledStart K P' := by
  obtain ⟨P', h1, h2, h3, h4, _, _, _, _, h5⟩ :=
    exists_isSignedStart hf hs hc hreg htr hK hσ hrange hturn hP ht hfill hE hne hparts
  exact ⟨P', h1, h2, h3, h4, h5.hasSampledStart⟩

end FloerLinks.Detection

end
