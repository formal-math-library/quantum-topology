/-
The annular homology of weighted diagrams under relabellings and the three Reidemeister moves.
-/
import Canon.Lemmas.Khovanov.WeightedCancellation
import Canon.Lemmas.Khovanov.WeightTransport
import Canon.Lemmas.Khovanov.PlanarWeightedCube
import Canon.Lemmas.Khovanov.CurlBigonHomology
import Canon.Lemmas.Khovanov.CubeRelabel
import Canon.Lemmas.KhovanovR3.FlipCube

/-!
# Weighted diagrams and the Reidemeister moves

A diagram code with an integer weight on its arcs has an annular homology with three gradings
and three operators (`KhovanovB.WeightedCube.annularPart`, `KhovanovB.WeightedCube.weightOps`,
`KhovanovB.WeightedCube.triDeg`).  This file shows that it is unchanged, up to the shifts of the
gradings, by a change of the names of crossings and arcs that keeps the weights of all circles,
and by the removal of a curl, of a bigon and by the move across a triangle, when the arcs inside
the move have weight zero.

## Main results

* `KhovanovB.WeightedCube.planarEquiv_of_relabel`
* `KhovanovB.WeightedCube.planarEquiv_of_curl`
* `KhovanovB.WeightedCube.planarEquiv_of_bigon`
* `KhovanovB.WeightedCube.planarEquiv_of_triangle`
-/

namespace KhovanovB

namespace WeightedCube

open CircleWeight CubeDegree Cancellation Diagram Diagram.PD Function CubeFace KhovanovR3
open ReidemeisterII (Gen)

universe u

/-- The weighted codes `(D, w)` and `(D', w')`, with their first two gradings shifted by the
given integers, have equivalent annular homologies with their three operators. -/
def PlanarEquiv (R : Type u) [CommRing R] (D : PD) (w : D.Edge → ℤ) (a b : ℤ) (D' : PD)
    (w' : D'.Edge → ℤ) (a' b' : ℤ) : Prop :=
  HomologyEquivOver (annularPart R D.circleOf w (planarLeeCube D) 0).vecMulLinear
    (triDeg D.circleOf w a b)
    (fun j => (weightOps R D.circleOf w (planarLeeCube D) j).vecMulLinear)
    (annularPart R D'.circleOf w' (planarLeeCube D') 0).vecMulLinear
    (triDeg D'.circleOf w' a' b')
    (fun j => (weightOps R D'.circleOf w' (planarLeeCube D') j).vecMulLinear)

/-- The matching of no generators. -/
def trivialMatching (G : Type*) : Empty ⊕ Empty ⊕ G ≃ G :=
  (Equiv.emptySum Empty _).trans (Equiv.emptySum Empty G)

/-- The matching of no generators respects all weights. -/
theorem respects_trivialMatching {ι : Type*} {Circ : (ι → Bool) → Type*} [∀ s, Fintype (Circ s)]
    (ε : ∀ s, Circ s → ℤ) : Respects ε (trivialMatching (Gen Circ)) where
  sum_pair := fun _ _ k => k.elim
  lower_pair := fun k => k.elim
  inl_mid := fun k => k.elim
  mid_inl := fun k => k.elim
  inl_rest := fun k => k.elim
  rest_inl := fun _ k => k.elim
  mid_rest := fun k => k.elim
  rest_mid := fun _ k => k.elim

variable {R : Type u} [CommRing R] {D D' : PD} {w : D.Edge → ℤ} {w' : D'.Edge → ℤ}

/-- Cancelling a matching of the second code down to the generators of the first, with reduced
matrix the matrix of the first up to signs of the states. -/
theorem planarEquiv_of_matching (hw : ∀ s C, |circleWeight (D.circleOf s) w C| ≤ 1)
    (hw' : ∀ s C, |circleWeight (D'.circleOf s) w' C| ≤ 1) {K : Type*} [Fintype K]
    [DecidableEq K] (e : K ⊕ K ⊕ Gen D.Circle ≃ Gen D'.Circle) (u : K → ℤ)
    (hu : ∀ k, u k * u k = 1)
    (hmatch : ∀ k k', CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
      (fun c => D'.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff (e (Sum.inl k))
      (e (Sum.inr (Sum.inl k'))) = if k = k' then u k else 0)
    (hR : Respects (fun s => circleWeight (D'.circleOf s) w') e)
    (η : D.State → ℤ) (hη : ∀ s, η s * η s = 1)
    (hred : ∀ x y, CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
      (fun c => D'.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
      (e (Sum.inr (Sum.inr x))) (e (Sum.inr (Sum.inr y))) =
        η x.1 * CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
          (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff x y * η y.1)
    (hcross : ∀ x y k, CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
      (fun c => D'.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
      (e (Sum.inr (Sum.inr x))) (e (Sum.inr (Sum.inl k))) *
        CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
          (fun c => D'.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
          (e (Sum.inl k)) (e (Sum.inr (Sum.inr y))) = 0)
    (hS : SameWeights (fun s => circleWeight (D.circleOf s) w)
      (fun s => circleWeight (D'.circleOf s) w') (fun x : Gen D.Circle => x)
      fun x => e (Sum.inr (Sum.inr x)))
    (a b a' b' : ℤ)
    (hdeg : ∀ x, height (e (Sum.inr (Sum.inr x))) + a' = height x + a ∧
      qDegree (e (Sum.inr (Sum.inr x))) + b' = qDegree x + b) :
    PlanarEquiv R D' w' a' b' D w a b := by
  refine homologyEquivOver_of_matchings R (isLeeCube_planar D w hw)
    (isLeeCube_planar D' w' hw') (trivialMatching _) e (fun k => k.elim) u (fun k => k.elim) hu
    (fun k => k.elim) hmatch (respects_trivialMatching _) hR
    (Matrix.of fun x y => CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
      (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff x y)
    (Matrix.of fun x y => CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
      (fun c => D'.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
      (e (Sum.inr (Sum.inr x))) (e (Sum.inr (Sum.inr y))))
    (fun x y => ?_) (fun x y => ?_) (Equiv.refl _) (fun x => η x.1) (fun x => hη x.1)
    (fun x y h => congrArg η h) (fun x y => ?_) (fun x y => Or.inl rfl) hS a b a' b' hdeg
  · rw [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    rfl
  · rw [Finset.sum_eq_zero fun k _ => ?_, sub_zero, Matrix.of_apply]
    rw [mul_right_comm, hcross x y k, zero_mul]
  · rw [Matrix.of_apply, Matrix.of_apply, Equiv.refl_apply, Equiv.refl_apply, hred]
    ring

/-- **Renaming crossings and arcs.**  A bijection of the crossings and a map of arcs onto the
arcs of a second code that identify the circles of every state, carry marked arcs to marked arcs
and keep the weight of every circle, give equivalent annular homologies. -/
theorem planarEquiv_of_relabel (hw : ∀ s C, |circleWeight (D.circleOf s) w C| ≤ 1)
    (hw' : ∀ s C, |circleWeight (D'.circleOf s) w' C| ≤ 1) (π : D.Crossing ≃ D'.Crossing)
    (ξ : D.Edge → D'.Edge) (hξ : Surjective ξ)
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
          D'.circleOf (CubeRelabel.relabelState π s) (ξ (D.edgeOf (c, 0)))))
    (hwξ : ∀ s z, circleWeight (D'.circleOf (CubeRelabel.relabelState π s)) w'
        (D'.circleOf (CubeRelabel.relabelState π s) (ξ z)) =
      circleWeight (D.circleOf s) w (D.circleOf s z))
    (a b : ℤ) :
    PlanarEquiv R D' w' a b D w a b := by
  let β := CubeRelabel.enhancedEquiv D.circleOf D'.circleOf π ξ D.circleOf_surjective
    D'.circleOf_surjective hξ hker
  refine planarEquiv_of_matching hw hw' ((trivialMatching _).trans β) (fun k => k.elim)
    (fun k => k.elim) (fun k => k.elim) ?_ (fun s => CubeRelabel.reorderSign π s)
    (fun s => CubeRelabel.reorderSign_mul_self π s) (fun x y => ?_) (fun _ _ k => k.elim) ?_
    a b a b fun x => ?_
  · exact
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
  · refine sameWeights_of_genMatches (φ := id) (φ' := ξ) D.circleOf_surjective
      D'.circleOf_surjective (fun x => ⟨⟨fun z => ⟨z, rfl⟩, fun z' => ?_, fun z₁ z₂ => hker _ _ _⟩,
        fun z => CubeRelabel.enhancedEquiv_snd D.circleOf_surjective D'.circleOf_surjective hξ
          hker x z⟩) (fun x y => ?_) fun x z => hwξ x.1 z
    · obtain ⟨z, rfl⟩ := hξ z'
      exact ⟨z, rfl⟩
    · show CubeRelabel.relabelState π y.1 = CubeRelabel.relabelState π x.1 ↔ _
      exact (CubeRelabel.relabelState π).injective.eq_iff
  · show height (β x) + a = _ ∧ qDegree (β x) + b = _
    rw [CubeRelabel.height_enhancedEquiv, CubeRelabel.qDegree_enhancedEquiv]
    exact ⟨rfl, rfl⟩

variable {f : D.Crossing → D'.Crossing} {W : Set D'.Edge} {φ : D.Edge → D'.Edge}
  {ψ : D'.Edge → D.Edge}

/-- **A curl.**  The weights inside the curl vanish, `ψ` keeps every weighted arc on its circle,
and the circles of the smaller code weigh what the pushed forward weights give. -/
theorem planarEquiv_of_curl {κ : D'.Crossing} {ext : Bool → D.State → D'.State} {Z : D'.Edge}
    {β : Bool}
    (hC : IsCurl D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) D'.circleOf
      (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) f κ ext φ W Z β)
    (hW : ∀ z ∈ W, w' z = 0)
    (hψ : ∀ s z, w' z ≠ 0 → D'.circleOf (ext (!β) s) z = D'.circleOf (ext (!β) s) (φ (ψ z)))
    (heq : ∀ s C, circleWeight (D.circleOf s) w C =
      circleWeight (D.circleOf s) (circleWeight ψ w') C)
    (hw' : ∀ s C, |circleWeight (D'.circleOf s) w' C| ≤ 1) (a b : ℤ) :
    PlanarEquiv R D' w' (a - if β then 1 else 0) (b + if β then -2 else 1) D w a b := by
  classical
  have hMS := isMergeSplit_of_isPlanar D.isPlanar
  have hMS' := isMergeSplit_of_isPlanar D'.isPlanar
  have hw : ∀ s C, |circleWeight (D.circleOf s) w C| ≤ 1 := by
    intro s C
    obtain ⟨x, rfl⟩ := D.circleOf_surjective s C
    rw [heq, ← circleWeight_curl hMS' hC hW hψ (!β) s x]
    exact hw' _ _
  have hε : (fun s => circleWeight (D.circleOf s) w) =
      fun s => circleWeight (D.circleOf s) (circleWeight ψ w') :=
    funext fun s => funext (heq s)
  obtain ⟨η, hη, hgauge⟩ := CubeGauge.exists_gauge_face f hC.face.inj (ext β)
    (fun s c v => hC.ext_update β s c v) (hC.ext_j β)
  have hI' := isCubeIncidence_cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
    (fun c => D'.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
  have hI := (isCubeIncidence_cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff).gauge η
  cases β
  · obtain ⟨e, h₁, h₂, h₃, hdiag, hoff, hinc, hcross⟩ := hC.exists_matching_false hMS' hMS hI hI'
      CubeRelabel.mulCoeff_comm CubeRelabel.comulCoeff_comm ReidemeisterII.isUnital_mulCoeff_comulCoeff hgauge
    refine planarEquiv_of_matching hw hw' e (fun k => CubeCommutes.edgeSign (ext false k.1) κ)
      (fun k => CubeRelabel.edgeSign_mul_self _ _) (fun k k' => ?_)
      (respects_of_curl_points_false hMS' hC hW hψ e h₁ h₂ h₃) η hη hinc
      (fun x y k => by rw [hcross k y, mul_zero]) ?_ a b _ _ fun x => ?_
    · by_cases hk : k = k'
      · subst hk
        rw [if_pos rfl]
        exact hdiag k
      · rw [if_neg hk]
        exact hoff k k' hk
    · rw [hε]
      exact sameWeights_of_curl_points hMS' hC hW hψ h₃
    · obtain ⟨g1, g2⟩ := hC.degree_lift hMS' (h₃ x)
      simp only [if_true, Bool.false_eq_true, if_false] at g1 g2 ⊢
      rw [g1, g2]
      constructor <;> ring
  · obtain ⟨e, h₁, h₂, h₃, hdiag, hoff, hinc, hcross⟩ := hC.exists_matching_true hMS' hMS hI hI'
      CubeRelabel.mulCoeff_comm CubeRelabel.comulCoeff_comm ReidemeisterII.isUnital_mulCoeff_comulCoeff hgauge
    refine planarEquiv_of_matching hw hw' e (fun k => CubeCommutes.edgeSign (ext false k.1) κ)
      (fun k => CubeRelabel.edgeSign_mul_self _ _) (fun k k' => ?_)
      (respects_of_curl_points_true hMS' hC hW hψ e h₁ h₂ h₃) η hη hinc
      (fun x y k => by rw [hcross x k, zero_mul]) ?_ a b _ _ fun x => ?_
    · by_cases hk : k = k'
      · subst hk
        rw [if_pos rfl]
        exact hdiag k
      · rw [if_neg hk]
        exact hoff k k' hk
    · rw [hε]
      exact sameWeights_of_curl_points hMS' hC hW hψ h₃
    · obtain ⟨g1, g2⟩ := hC.degree_lift hMS' (h₃ x)
      simp only [if_true, Bool.false_eq_true, if_false] at g1 g2 ⊢
      rw [g1, g2]
      constructor <;> ring

/-- **A bigon.**  The weights inside the bigon vanish, `ψ` keeps every weighted arc on its
circle, and the circles of the smaller code weigh what the pushed forward weights give. -/
theorem planarEquiv_of_bigon {κa κb : D'.Crossing} {A B : D'.Edge} {ext : D.State → D'.State}
    (hB : ReidemeisterII.IsBigon D'.circleOf (fun c => D'.edgeOf (c, 0))
      (fun c => D'.edgeOf (c, 2)) κa κb W A B)
    (hF : IsFace D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) D'.circleOf
      (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) f ext φ ∅)
    (hFa : ∀ s, ext s κa = false) (hFb : ∀ s, ext s κb = true)
    (hcases : ∀ c', c' = κa ∨ c' = κb ∨ ∃ c, f c = c')
    (hW : ∀ z ∈ W, w' z = 0)
    (hψ : ∀ s z, w' z ≠ 0 → D'.circleOf (ext s) z = D'.circleOf (ext s) (φ (ψ z)))
    (heq : ∀ s C, circleWeight (D.circleOf s) w C =
      circleWeight (D.circleOf s) (circleWeight ψ w') C)
    (hw' : ∀ s C, |circleWeight (D'.circleOf s) w' C| ≤ 1) (a b : ℤ) :
    PlanarEquiv R D' w' (a - 1) (b - 1) D w a b := by
  classical
  have hMS := isMergeSplit_of_isPlanar D.isPlanar
  have hMS' := isMergeSplit_of_isPlanar D'.isPlanar
  have hw : ∀ s C, |circleWeight (D.circleOf s) w C| ≤ 1 := by
    intro s C
    obtain ⟨x, rfl⟩ := D.circleOf_surjective s C
    rw [heq, ← circleWeight_face φ ψ (hF.iff s) (hψ s) x]
    exact hw' _ _
  have hε : (fun s => circleWeight (D.circleOf s) w) =
      fun s => circleWeight (D.circleOf s) (circleWeight ψ w') :=
    funext fun s => funext (heq s)
  obtain ⟨η, hη, hgauge⟩ := CubeGauge.exists_gauge_face f hF.inj ext hF.ext_update hF.ext_apply
  have hI' := isCubeIncidence_cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
    (fun c => D'.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
  have hI := (isCubeIncidence_cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff).gauge η
  obtain ⟨e, h₀, hU, hK, h₁, hR, hdiag₀, hdiag₁, hoff, hinc, hcross₀, hcross₁⟩ :=
    exists_matching_of_isBigon hB hF hFa hFb hcases hMS hMS' hI hI' CubeRelabel.mulCoeff_comm
      CubeRelabel.comulCoeff_comm ReidemeisterII.isUnital_mulCoeff_comulCoeff hgauge
  have hb : ∀ c, f c ≠ κb := by
    intro c hc
    have h1 := hF.ext_apply (fun _ => false) c
    rw [hc, hFb] at h1
    exact Bool.noConfusion h1
  refine planarEquiv_of_matching hw hw' e
    (Sum.elim (fun T => CubeCommutes.edgeSign T.1.1 κa)
      fun T => CubeCommutes.edgeSign (e (Sum.inl (Sum.inr T))).1 κb)
    (fun k => by rcases k with T | T <;> exact CubeRelabel.edgeSign_mul_self _ _)
    (fun k k' => ?_) (respects_of_bigon_points hB hW hFa hFb e h₀ hU hK h₁ hR) η hη hinc
    (fun x y k => ?_) ?_ a b _ _ fun x => ?_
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
  · rw [hε]
    exact sameWeights_of_bigon_points hF hψ hR
  have hcard : ((Finset.univ.filter fun c' => (∀ c, f c ≠ c') ∧ ext x.1 c' = true).card : ℤ) =
      1 := by
    have : (Finset.univ.filter fun c' => (∀ c, f c ≠ c') ∧ ext x.1 c' = true) = {κb} := by
      ext c'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        rcases hcases c' with rfl | rfl | ⟨c, rfl⟩
        · rw [hFa] at h2
          exact Bool.noConfusion h2
        · rfl
        · exact absurd rfl (h1 c)
      · rintro rfl
        exact ⟨hb, hFb x.1⟩
    rw [this, Finset.card_singleton]
    rfl
  rw [(hR x).height hF, (hR x).qDegree hF, hcard, if_neg Set.not_nonempty_empty]
  constructor <;> ring

variable {p₁ p₂ p₃ : D.Dart} {π : D.Crossing ≃ D'.Crossing} {Φ : D.Dart ≃ D'.Dart}

open scoped Classical in
/-- The weighted relabelling operator of a cube read through a bijection of crossings. -/
theorem lowerEntry_push {ι ι' : Type*} {Circ' : (ι' → Bool) → Type*} [∀ s, Fintype (Circ' s)]
    (e : ι ≃ ι') (ε : ∀ s, Circ' s → ℤ) (x y : Gen (pullCirc e Circ')) :
    lowerEntry ε (push e Circ' x) (push e Circ' y) =
      lowerEntry (fun s => ε (s ∘ e.symm)) x y := by
  unfold lowerEntry
  refine Finset.sum_congr rfl fun C _ => ?_
  have h := (push e Circ').apply_eq_iff_eq (x := y) (y := ⟨x.1, update x.2 C true⟩)
  exact if_congr (and_congr Iff.rfl h) rfl rfl

/-- A matching that respects the weights of the relabelled cube respects those of the original
cube. -/
theorem Respects.push {K W₀ : Type*} {e : K ⊕ K ⊕ W₀ ≃ Gen (pullCirc π D'.Circle)}
    (h : Respects (fun s => circleWeight (pullCircle π D'.circleOf s) w') e) :
    Respects (fun s => circleWeight (D'.circleOf s) w')
      (e.trans (KhovanovR3.push π D'.Circle)) where
  sum_pair := h.sum_pair
  lower_pair := fun k k' =>
    (lowerEntry_push π (fun s => circleWeight (D'.circleOf s) w') _ _).trans ((h.lower_pair k k').trans (lowerEntry_push π (fun s => circleWeight (D'.circleOf s) w') _ _).symm)
  inl_mid := fun k k' => (lowerEntry_push π (fun s => circleWeight (D'.circleOf s) w') _ _).trans (h.inl_mid k k')
  mid_inl := fun k k' => (lowerEntry_push π (fun s => circleWeight (D'.circleOf s) w') _ _).trans (h.mid_inl k k')
  inl_rest := fun k r => (lowerEntry_push π (fun s => circleWeight (D'.circleOf s) w') _ _).trans (h.inl_rest k r)
  rest_inl := fun r k => (lowerEntry_push π (fun s => circleWeight (D'.circleOf s) w') _ _).trans (h.rest_inl r k)
  mid_rest := fun k r => (lowerEntry_push π (fun s => circleWeight (D'.circleOf s) w') _ _).trans (h.mid_rest k r)
  rest_mid := fun r k => (lowerEntry_push π (fun s => circleWeight (D'.circleOf s) w') _ _).trans (h.rest_mid r k)

/-- **A triangle.**  The weights on the sides of both triangles vanish and the common points
have the same weights in both codes. -/
theorem planarEquiv_of_triangle (h : IsTriangle D p₁ p₂ p₃) (hF : IsFlipVia D D' p₁ p₂ p₃ π Φ)
    (hl : D.loops = D'.loops)
    (hov : ¬ (D.isOver p₁ = D.isOver p₂ ∧ D.isOver p₂ = D.isOver p₃))
    (hfib : ∀ y₁ y₂, outerEdge D p₁ p₂ p₃ y₁ = outerEdge D p₁ p₂ p₃ y₂ ↔
      flipOuterEdge (a := p₁) (b := p₂) (c := p₃) Φ hl y₁ = flipOuterEdge Φ hl y₂)
    (hV : ∀ z ∈ innerEdges D p₁ p₂ p₃, w z = 0)
    (hW : ∀ z ∈ innerEdges D' (Φ (D.opp p₁)) (Φ (D.opp p₂)) (Φ (D.opp p₃)), w' z = 0)
    (heq : ∀ y, w' (flipOuterEdge Φ hl y) = w (outerEdge D p₁ p₂ p₃ y))
    (hw : ∀ s C, |circleWeight (D.circleOf s) w C| ≤ 1)
    (hw' : ∀ s C, |circleWeight (D'.circleOf s) w' C| ≤ 1) (a b : ℤ) :
    PlanarEquiv R D' w' a b D w a b := by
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
  have hS := sameWeights_of_triangle_points hP hfib hV hW heq hβ hβst
  have hh : ∀ r, height (β r).1 = height r.1 := by
    intro r
    by_cases h3 : r.1.1 (corner p₁ p₂ p₃ x₃).1 = D.isOver (corner p₁ p₂ p₃ x₃)
    · have := hβst r
      rw [if_pos h3] at this
      unfold height
      rw [this]
    · have := hβst r
      rw [if_neg h3] at this
      exact height_eq_of_comp_swap _ _ this
  have hpi := hP.tri.surj
  refine homologyEquivOver_of_matchings R (isLeeCube_planar D w hw)
    (isLeeCube_planar D' w' hw') e₀ (e₀'.trans (push π D'.Circle))
    (matchSign CubeCommutes.edgeSign _ _ _ _) (matchSign (pullSign π) _ _ _ _)
    (fun k => by rcases k with T | T <;> exact CubeRelabel.edgeSign_mul_self _ _)
    (fun k => by rcases k with T | T <;> exact pullSign_mul_self π _ _) (fun k k' => ?_)
    (fun k k' => ?_) (respects_of_triangle_points hP.tri hV hM)
    (respects_of_triangle_points hP.tri' hW hM').push
    (Matrix.of fun x y => KhovanovR3.redMatrix (CubeCommutes.cubeIncidence D.circleOf
      (fun k => D.edgeOf (k, 0)) (fun k => D.edgeOf (k, 2)) CubeCommutes.mulCoeff
      CubeCommutes.comulCoeff) e₀ x.1 y.1)
    (Matrix.of fun x y => KhovanovR3.redMatrix (fun u u' => CubeCommutes.cubeIncidence D'.circleOf
      (fun k => D'.edgeOf (k, 0)) (fun k => D'.edgeOf (k, 2)) CubeCommutes.mulCoeff
      CubeCommutes.comulCoeff (push π D'.Circle u) (push π D'.Circle u')) e₀' x.1 y.1)
    (fun x y => ?_) (fun x y => ?_) β v hv (fun x y hxy => ?_) (fun x y => hred x y)
    (fun x y => ?_) ?_ a b a b fun x => ?_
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
  · -- each reduced entry is an incidence number of one of the two cubes
    rw [Matrix.of_apply, Matrix.of_apply, hM.rest x, hM.rest y]
    simp only [Equiv.trans_apply]
    rw [hM'.rest (β x), hM'.rest (β y)]
    by_cases hz : zig (CubeCommutes.cubeIncidence D.circleOf (fun k => D.edgeOf (k, 0))
        (fun k => D.edgeOf (k, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff) e₀ x.1 y.1 = 0
    · left
      rw [KhovanovR3.redMatrix, hz, sub_zero]
    · right
      rw [KhovanovR3.redMatrix, sub_eq_self]
      by_contra hz'
      have n13 := hP.tri.ne₁₃
      have n12 := hP.tri.ne₁₂
      rcases zig_ne_zero hP.tri hI hM x.2 y.2 hz with ⟨hb, -, -, hx3, hy⟩ | ⟨hb, -, -, hy3, hx⟩
      · rcases zig_ne_zero hP.tri' hI' hM' (β x).2 (β y).2 hz' with
          ⟨-, -, -, -, hy'⟩ | ⟨hb', -⟩
        · have hy3 : y.1.1 (corner p₁ p₂ p₃ x₃).1 = true := by rw [hy, update_self]
          have hy1 : y.1.1 (corner p₁ p₂ p₃ x₁).1 = true := by
            rw [hy, update_of_ne n13, update_of_ne n12, update_self]
          have hy2 : y.1.1 (corner p₁ p₂ p₃ x₂).1 = false := by
            rw [hy, update_of_ne hP.tri.ne₂₃, update_self]
          have hxs := hβst x
          rw [if_pos (hx3.trans hb.symm)] at hxs
          have hys := hβst y
          rw [if_neg (by rw [hy3, hb]; exact Bool.noConfusion)] at hys
          have h2 := congrFun hy' (corner p₁ p₂ p₃ x₁).1
          rw [hys, comp_swap_left, hy2, update_of_ne n13, update_of_ne n12, update_self] at h2
          exact Bool.noConfusion h2
        · rw [hb] at hb'
          exact Bool.noConfusion hb'
      · rcases zig_ne_zero hP.tri' hI' hM' (β x).2 (β y).2 hz' with
          ⟨hb', -⟩ | ⟨-, -, -, -, hx'⟩
        · rw [hb] at hb'
          exact Bool.noConfusion hb'
        · have hx3 : x.1.1 (corner p₁ p₂ p₃ x₃).1 = false := by rw [hx, update_self]
          have hx1 : x.1.1 (corner p₁ p₂ p₃ x₁).1 = true := by
            rw [hx, update_of_ne n13, update_self]
          have hx2 : x.1.1 (corner p₁ p₂ p₃ x₂).1 = false := by
            rw [hx, update_of_ne hP.tri.ne₂₃, update_of_ne n12.symm, update_self]
          have hxs := hβst x
          rw [if_neg (by rw [hx3, hb]; exact Bool.noConfusion)] at hxs
          have h2 := congrFun hx' (corner p₁ p₂ p₃ x₁).1
          rw [hxs, comp_swap_left, hx2, update_of_ne n13, update_self] at h2
          exact Bool.noConfusion h2
  · refine ⟨fun g hg x => ?_, fun x y => ?_⟩
    · refine Eq.trans ?_ ((hS.sum g hg x).trans (congrArg (fun z : Gen D.Circle =>
        ∑ C, g (circleWeight (D.circleOf z.1) w C) (z.2 C)) (hM.rest x).symm))
      exact congrArg (fun z : Gen (pullCirc π D'.Circle) =>
        ∑ C, g (circleWeight (pullCircle π D'.circleOf z.1) w' C) (z.2 C)) (hM'.rest (β x))
    · simp only [Equiv.trans_apply]
      rw [lowerEntry_push, hM'.rest (β x), hM'.rest (β y), hM.rest x, hM.rest y]
      exact hS.lower x y
  · simp only [Equiv.trans_apply]
    rw [hM.rest x, hM'.rest (β x), height_push, qDegree_push, hh x,
      (hβ x).qDegree_eq hP.tri.surj hP.tri'.surj (hh x)]
    exact ⟨rfl, rfl⟩

end WeightedCube

end KhovanovB
