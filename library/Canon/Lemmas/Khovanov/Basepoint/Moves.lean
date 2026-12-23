/-
Marked arcs along relabellings and the three Reidemeister moves on cubes of circles.
-/
import Canon.Lemmas.Khovanov.Basepoint.Cancellation
import Canon.Lemmas.Khovanov.WeightTransport

/-!
# The moves and the actions of marked arcs

A renaming of arcs, a curl, a bigon and a triangle give equivalences of Khovanov homology.  These
intertwine multiplication by `x` at two arcs as soon as both lie outside the move and, in every
state of the face that is kept, on corresponding circles.

## Main results

* `KhovanovB.basepointEquiv_of_relabel`
* `KhovanovB.basepointEquiv_of_curl`
* `KhovanovB.basepointEquiv_of_bigon`
* `KhovanovB.basepointEquiv_of_triangle`
-/

namespace KhovanovB

open WeightedCube CircleWeight Diagram Diagram.PD Function CubeFace KhovanovR3
open ReidemeisterII (Gen)

variable {R : Type*} [CommRing R] {D D' : PD}

/-- The weight of a marked arc vanishes on the other arcs. -/
theorem single_eq_zero_of_notMem {W : Set D.Edge} {a : D.Edge} (ha : a ∉ W) :
    ∀ z ∈ W, (Pi.single a 1 : D.Edge → ℤ) z = 0 :=
  fun _ hz => Pi.single_eq_of_ne (fun (h : _ = a) => ha (h ▸ hz)) _

/-- The weight of an arc, pushed forward along a map to the arc `x`, is the weight of `x`. -/
theorem circleWeight_const_single (x : D.Edge) (a : D'.Edge) (s : D.State) :
    circleWeight (D.circleOf s) (circleWeight (fun _ : D'.Edge => x) (Pi.single a 1)) =
      markWeight D x s := by
  funext C
  rw [circleWeight_comp]
  unfold markWeight circleWeight
  rw [Finset.sum_eq_single a (fun z _ hz => by simp [hz]) (fun h => absurd (Finset.mem_univ a) h),
    Finset.sum_eq_single x (fun z _ hz => by simp [hz]) (fun h => absurd (Finset.mem_univ x) h)]
  simp

/-- **Renaming crossings and arcs.**  An arc and an arc through the same circles as its image act
alike. -/
theorem basepointEquiv_of_relabel (π : D.Crossing ≃ D'.Crossing) (ξ : D.Edge → D'.Edge)
    (hξ : Surjective ξ)
    (hker : ∀ s z₁ z₂, D.circleOf s z₁ = D.circleOf s z₂ ↔
      D'.circleOf (CubeRelabel.relabelState π s) (ξ z₁) =
        D'.circleOf (CubeRelabel.relabelState π s) (ξ z₂))
    (hpq : ∀ s c,
      (D'.circleOf (CubeRelabel.relabelState π s) (D'.edgeOf (π c, 0)) =
          D'.circleOf (CubeRelabel.relabelState π s) (ξ (D.edgeOf (c, 0))) ∧
        D'.circleOf (CubeRelabel.relabelState π s) (D'.edgeOf (π c, 2)) =
          D'.circleOf (CubeRelabel.relabelState π s) (ξ (D.edgeOf (c, 2)))) ∨
      (D'.circleOf (CubeRelabel.relabelState π s) (D'.edgeOf (π c, 0)) =
          D'.circleOf (CubeRelabel.relabelState π s) (ξ (D.edgeOf (c, 2))) ∧
        D'.circleOf (CubeRelabel.relabelState π s) (D'.edgeOf (π c, 2)) =
          D'.circleOf (CubeRelabel.relabelState π s) (ξ (D.edgeOf (c, 0))))) :
    BasepointEquiv R D' D fun a' a => ∀ s, D'.circleOf (CubeRelabel.relabelState π s) a' =
      D'.circleOf (CubeRelabel.relabelState π s) (ξ a) := by
  let β := CubeRelabel.enhancedEquiv D.circleOf D'.circleOf π ξ D.circleOf_surjective
    D'.circleOf_surjective hξ hker
  refine basepointEquiv_of_matching _ ((trivialMatching _).trans β) (fun k => k.elim)
    (fun k => k.elim) (fun k => k.elim) ?_ (fun s => CubeRelabel.reorderSign π s)
    (fun s => CubeRelabel.reorderSign_mul_self π s) (fun x y => ?_) (fun _ _ k => k.elim) ?_
  · exact fun _ _ _ =>
      { sum_pair := fun _ _ k => k.elim
        lower_pair := fun k => k.elim
        inl_mid := fun k => k.elim
        mid_inl := fun k => k.elim
        inl_rest := fun k => k.elim
        rest_inl := fun _ k => k.elim
        mid_rest := fun k => k.elim
        rest_mid := fun _ k => k.elim }
  · refine (CubeRelabel.cubeIncidence_enhancedEquiv D.circleOf_surjective D'.circleOf_surjective
      hξ hker (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) (fun c => D'.edgeOf (c, 0))
      (fun c => D'.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
      CubeRelabel.mulCoeff_comm CubeRelabel.comulCoeff_comm hpq (fun s c hs hne => ?_) x y).trans
      (by ring)
    rcases D.isPlanar.circleOf_merge_or_split s c hs with ⟨-, h2, -⟩ | ⟨h1, -, -⟩
    · exact h2
    · exact absurd h1 hne
  · intro a' a hrel
    refine sameWeights_of_genMatches (φ := id) (φ' := ξ) D.circleOf_surjective
      D'.circleOf_surjective (fun x => ⟨⟨fun z => ⟨z, rfl⟩, fun z' => ?_, fun z₁ z₂ => hker _ _ _⟩,
        fun z => CubeRelabel.enhancedEquiv_snd D.circleOf_surjective D'.circleOf_surjective hξ
          hker x z⟩) (fun x y => ?_) fun x z => ?_
    · obtain ⟨z, rfl⟩ := hξ z'
      exact ⟨z, rfl⟩
    · show CubeRelabel.relabelState π y.1 = CubeRelabel.relabelState π x.1 ↔ _
      exact (CubeRelabel.relabelState π).injective.eq_iff
    · show markWeight D' a' (CubeRelabel.relabelState π x.1)
          (D'.circleOf (CubeRelabel.relabelState π x.1) (ξ z)) =
        markWeight D a x.1 (D.circleOf x.1 z)
      rw [markWeight_eq, markWeight_eq, hrel x.1]
      exact if_congr (hker x.1 a z).symm rfl rfl

variable {f : D.Crossing → D'.Crossing} {W : Set D'.Edge} {φ : D.Edge → D'.Edge}

/-- **A curl.**  An arc outside the loop and an arc whose image lies on the same circles in the
states without small circle act alike. -/
theorem basepointEquiv_of_curl {κ : D'.Crossing} {ext : Bool → D.State → D'.State}
    {Z : D'.Edge} {β : Bool}
    (hC : IsCurl D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) D'.circleOf
      (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) f κ ext φ W Z β) :
    BasepointEquiv R D' D fun a' x =>
      a' ∉ W ∧ ∀ s, D'.circleOf (ext (!β) s) a' = D'.circleOf (ext (!β) s) (φ x) := by
  classical
  have hMS := isMergeSplit_of_isPlanar D.isPlanar
  have hMS' := isMergeSplit_of_isPlanar D'.isPlanar
  have hψ : ∀ a' x, (a' ∉ W ∧ ∀ s, D'.circleOf (ext (!β) s) a' =
      D'.circleOf (ext (!β) s) (φ x)) → ∀ s z, (Pi.single a' 1 : D'.Edge → ℤ) z ≠ 0 →
        D'.circleOf (ext (!β) s) z =
          D'.circleOf (ext (!β) s) (φ ((fun _ : D'.Edge => x) z)) := by
    intro a' x h s z hz
    obtain rfl : z = a' := by
      by_contra hne
      exact hz (Pi.single_eq_of_ne hne _)
    exact h.2 s
  have hε : ∀ (a' : D'.Edge) (x : D.Edge), markWeight D x = fun s =>
      circleWeight (D.circleOf s) (circleWeight (fun _ : D'.Edge => x) (Pi.single a' 1)) :=
    fun a' x => funext fun s => (circleWeight_const_single x a' s).symm
  obtain ⟨η, hη, hgauge⟩ := CubeGauge.exists_gauge_face f hC.face.inj (ext β)
    (fun s c v => hC.ext_update β s c v) (hC.ext_j β)
  have hI' := isCubeIncidence_cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
    (fun c => D'.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
  have hI := (isCubeIncidence_cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff).gauge η
  cases β
  · obtain ⟨e, h₁, h₂, h₃, hdiag, hoff, hinc, hcross⟩ := hC.exists_matching_false hMS' hMS hI hI'
      CubeRelabel.mulCoeff_comm CubeRelabel.comulCoeff_comm
      ReidemeisterII.isUnital_mulCoeff_comulCoeff hgauge
    refine basepointEquiv_of_matching _ e (fun k => CubeCommutes.edgeSign (ext false k.1) κ)
      (fun k => CubeRelabel.edgeSign_mul_self _ _) (fun k k' => ?_)
      (fun a' x h => respects_of_curl_points_false hMS' hC (single_eq_zero_of_notMem h.1)
        (hψ a' x h) e h₁ h₂ h₃) η hη hinc
      (fun x y k => by rw [hcross k y, mul_zero]) fun a' x h => ?_
    · by_cases hk : k = k'
      · subst hk
        rw [if_pos rfl]
        exact hdiag k
      · rw [if_neg hk]
        exact hoff k k' hk
    · rw [hε a' x]
      exact sameWeights_of_curl_points hMS' hC (single_eq_zero_of_notMem h.1) (hψ a' x h) h₃
  · obtain ⟨e, h₁, h₂, h₃, hdiag, hoff, hinc, hcross⟩ := hC.exists_matching_true hMS' hMS hI hI'
      CubeRelabel.mulCoeff_comm CubeRelabel.comulCoeff_comm
      ReidemeisterII.isUnital_mulCoeff_comulCoeff hgauge
    refine basepointEquiv_of_matching _ e (fun k => CubeCommutes.edgeSign (ext false k.1) κ)
      (fun k => CubeRelabel.edgeSign_mul_self _ _) (fun k k' => ?_)
      (fun a' x h => respects_of_curl_points_true hMS' hC (single_eq_zero_of_notMem h.1)
        (hψ a' x h) e h₁ h₂ h₃) η hη hinc
      (fun x y k => by rw [hcross x k, zero_mul]) fun a' x h => ?_
    · by_cases hk : k = k'
      · subst hk
        rw [if_pos rfl]
        exact hdiag k
      · rw [if_neg hk]
        exact hoff k k' hk
    · rw [hε a' x]
      exact sameWeights_of_curl_points hMS' hC (single_eq_zero_of_notMem h.1) (hψ a' x h) h₃

/-- **A bigon.**  An arc outside the bigon and an arc whose image lies on the same circles in the
kept face act alike. -/
theorem basepointEquiv_of_bigon {κa κb : D'.Crossing} {A B : D'.Edge} {ext : D.State → D'.State}
    (hB : ReidemeisterII.IsBigon D'.circleOf (fun c => D'.edgeOf (c, 0))
      (fun c => D'.edgeOf (c, 2)) κa κb W A B)
    (hF : IsFace D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) D'.circleOf
      (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) f ext φ ∅)
    (hFa : ∀ s, ext s κa = false) (hFb : ∀ s, ext s κb = true)
    (hcases : ∀ c', c' = κa ∨ c' = κb ∨ ∃ c, f c = c') :
    BasepointEquiv R D' D fun a' x =>
      a' ∉ W ∧ ∀ s, D'.circleOf (ext s) a' = D'.circleOf (ext s) (φ x) := by
  classical
  have hMS := isMergeSplit_of_isPlanar D.isPlanar
  have hMS' := isMergeSplit_of_isPlanar D'.isPlanar
  obtain ⟨η, hη, hgauge⟩ := CubeGauge.exists_gauge_face f hF.inj ext hF.ext_update hF.ext_apply
  have hI' := isCubeIncidence_cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
    (fun c => D'.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
  have hI := (isCubeIncidence_cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff).gauge η
  obtain ⟨e, h₀, hU, hK, h₁, hR, hdiag₀, hdiag₁, hoff, hinc, hcross₀, hcross₁⟩ :=
    exists_matching_of_isBigon hB hF hFa hFb hcases hMS hMS' hI hI' CubeRelabel.mulCoeff_comm
      CubeRelabel.comulCoeff_comm ReidemeisterII.isUnital_mulCoeff_comulCoeff hgauge
  refine basepointEquiv_of_matching _ e
    (Sum.elim (fun T => CubeCommutes.edgeSign T.1.1 κa)
      fun T => CubeCommutes.edgeSign (e (Sum.inl (Sum.inr T))).1 κb)
    (fun k => by rcases k with T | T <;> exact CubeRelabel.edgeSign_mul_self _ _)
    (fun k k' => ?_)
    (fun a' x h => respects_of_bigon_points hB (single_eq_zero_of_notMem h.1) hFa hFb e h₀ hU hK
      h₁ hR) η hη hinc (fun x y k => ?_) fun a' x h => ?_
  · by_cases hk : k = k'
    · subst hk
      rw [if_pos rfl]
      rcases k with T | T
      · exact hdiag₀ T
      · exact hdiag₁ T
    · rw [if_neg hk]
      exact hoff k k' hk
  · rcases k with T | T
    · rw [hcross₀ x T, zero_mul]
    · rw [hcross₁ T y, mul_zero]
  · rw [show markWeight D x = fun s => circleWeight (D.circleOf s)
        (circleWeight (fun _ : D'.Edge => x) (Pi.single a' 1)) from
      funext fun s => (circleWeight_const_single x a' s).symm]
    refine sameWeights_of_bigon_points hF (fun s z hz => ?_) hR
    obtain rfl : z = a' := by
      by_contra hne
      exact hz (Pi.single_eq_of_ne hne _)
    exact h.2 s

variable {p₁ p₂ p₃ : D.Dart} {π : D.Crossing ≃ D'.Crossing} {Φ : D.Dart ≃ D'.Dart}

/-- **A triangle.**  The two images of a common arc, outside both triangles, act alike. -/
theorem basepointEquiv_of_triangle (h : IsTriangle D p₁ p₂ p₃)
    (hF : IsFlipVia D D' p₁ p₂ p₃ π Φ) (hl : D.loops = D'.loops)
    (hov : ¬ (D.isOver p₁ = D.isOver p₂ ∧ D.isOver p₂ = D.isOver p₃))
    (hfib : ∀ y₁ y₂, outerEdge D p₁ p₂ p₃ y₁ = outerEdge D p₁ p₂ p₃ y₂ ↔
      flipOuterEdge (a := p₁) (b := p₂) (c := p₃) Φ hl y₁ = flipOuterEdge Φ hl y₂) :
    BasepointEquiv R D' D fun a' a => a ∉ innerEdges D p₁ p₂ p₃ ∧
      a' ∉ innerEdges D' (Φ (D.opp p₁)) (Φ (D.opp p₂)) (Φ (D.opp p₃)) ∧
      ∃ y, outerEdge D p₁ p₂ p₃ y = a ∧ flipOuterEdge Φ hl y = a' := by
  classical
  obtain ⟨x₁, x₂, x₃, h12, h13, h23, ho1, ho2⟩ := exists_corners hov
  have hP := isTrianglePair_of_isFlipVia h hF hl D.isPlanar D'.isPlanar h12 h13 h23 ho1 ho2
  have hm := CubeRelabel.mulCoeff_comm
  have hΔ := CubeRelabel.comulCoeff_comm
  have hU := ReidemeisterII.isUnital_mulCoeff_comulCoeff
  have hI := isCubeIncidence_cubeIncidence D.circleOf (fun k => D.edgeOf (k, 0))
    (fun k => D.edgeOf (k, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
  have hI' := isCubeIncidence_pull π (isCubeIncidence_cubeIncidence D'.circleOf
    (fun k => D'.edgeOf (k, 0)) (fun k => D'.edgeOf (k, 2)) CubeCommutes.mulCoeff
    CubeCommutes.comulCoeff)
  obtain ⟨e₀, e₀', β, v, hM, hM', hv, hβ, hβst, hred, hvst⟩ :=
    hP.exists_matchings_of_antisymm hm hΔ hU (pullSign_mul_self π) (pullSign_antisymm π) hI hI'
  refine basepointEquiv_of_matchings _ e₀ (e₀'.trans (push π D'.Circle))
    (matchSign CubeCommutes.edgeSign _ _ _ _) (matchSign (pullSign π) _ _ _ _)
    (fun k => by rcases k with T | T <;> exact CubeRelabel.edgeSign_mul_self _ _)
    (fun k => by rcases k with T | T <;> exact pullSign_mul_self π _ _) (fun k k' => ?_)
    (fun k k' => ?_)
    (fun a' a hr => respects_of_triangle_points hP.tri (single_eq_zero_of_notMem hr.1) hM)
    (fun a' a hr => (respects_of_triangle_points hP.tri' (single_eq_zero_of_notMem hr.2.1)
      hM').push)
    (Matrix.of fun x y => KhovanovR3.redMatrix (CubeCommutes.cubeIncidence D.circleOf
      (fun k => D.edgeOf (k, 0)) (fun k => D.edgeOf (k, 2)) CubeCommutes.mulCoeff
      CubeCommutes.comulCoeff) e₀ x.1 y.1)
    (Matrix.of fun x y => KhovanovR3.redMatrix (fun u u' => CubeCommutes.cubeIncidence D'.circleOf
      (fun k => D'.edgeOf (k, 0)) (fun k => D'.edgeOf (k, 2)) CubeCommutes.mulCoeff
      CubeCommutes.comulCoeff (push π D'.Circle u) (push π D'.Circle u')) e₀' x.1 y.1)
    (fun x y => ?_) (fun x y => ?_) β v hv (fun x y hxy => ?_) (fun x y => hred x y)
    (fun a' a hr => ?_)
  · by_cases hk : k = k'
    · subst hk
      rw [if_pos rfl]
      exact hM.inc_matched hP.tri hI hU k
    · rw [if_neg hk]
      exact hM.inc_offdiag hP.tri hI hU hk
  · by_cases hk : k = k'
    · subst hk
      rw [if_pos rfl]
      exact hM'.inc_matched hP.tri' hI' hU k
    · rw [if_neg hk]
      exact hM'.inc_offdiag hP.tri' hI' hU hk
  · rw [Matrix.of_apply]
    unfold KhovanovR3.redMatrix zig
    rw [hM.rest x, hM.rest y]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    rw [hM.inc_matched hP.tri hI hU k]
  · rw [Matrix.of_apply]
    simp only [Equiv.trans_apply]
    unfold KhovanovR3.redMatrix zig
    rw [hM'.rest x, hM'.rest y]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    have hk := hM'.inc_matched hP.tri' hI' hU k
    beta_reduce at hk ⊢
    rw [hk]
    rfl
  · rw [hM.rest x, hM.rest y] at hxy
    exact hvst y x hxy
  · obtain ⟨hV, hW, y, rfl, rfl⟩ := hr
    have hw : ∀ z, (Pi.single (flipOuterEdge Φ hl y) 1 : D'.Edge → ℤ) (flipOuterEdge Φ hl z) =
        (Pi.single (outerEdge D p₁ p₂ p₃ y) 1 : D.Edge → ℤ) (outerEdge D p₁ p₂ p₃ z) := by
      intro z
      by_cases hz : outerEdge D p₁ p₂ p₃ z = outerEdge D p₁ p₂ p₃ y
      · rw [(hfib z y).1 hz, hz, Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hz, Pi.single_eq_of_ne fun hc => hz ((hfib z y).2 hc)]
    have hS := sameWeights_of_triangle_points hP hfib (single_eq_zero_of_notMem hV)
      (single_eq_zero_of_notMem hW) hw hβ hβst
    refine ⟨fun g hg x => ?_, fun x y' => ?_⟩
    · refine Eq.trans ?_ ((hS.sum g hg x).trans (congrArg (fun z : Gen D.Circle =>
        ∑ C, g (markWeight D (outerEdge D p₁ p₂ p₃ y) z.1 C) (z.2 C)) (hM.rest x).symm))
      exact congrArg (fun z : Gen (pullCirc π D'.Circle) =>
        ∑ C, g (circleWeight (pullCircle π D'.circleOf z.1)
          (Pi.single (flipOuterEdge Φ hl y) 1) C) (z.2 C)) (hM'.rest (β x))
    · simp only [Equiv.trans_apply]
      rw [lowerEntry_push, hM'.rest (β x), hM'.rest (β y'), hM.rest x, hM.rest y']
      exact hS.lower x y'

end KhovanovB
