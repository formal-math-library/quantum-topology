/-
The two-form on connections of low regularity through a splitting of the directions.
-/
import Canon.Lemmas.Analysis.SobolevCircle.ValuedRegularity
import Canon.Lemmas.Geometry.Manifold.LoopGroup.LieValues
import Canon.Lemmas.Geometry.Manifold.LoopGroup.PathForm
import Canon.Lemmas.Geometry.Manifold.LoopGroup.SliceForm

/-!
# The two-form through a splitting

At a connection `a` of class `H^(s-1)` let every direction be, in exactly one way, the sum of a
based gauge direction of some `η` of class `H^s` and of `Ψ X`, for a linear family `Ψ` of
functions of class `H^s`.  The pairings of the gauge directions and the form of the transport on
the family make sense there, depend smoothly on the connection and the transport, and give the
two-form of the transport when the connection and the directions are of class `H^s`.

## Main definitions

* `LoopGauge.splitMap`: the sum.
* `LoopGauge.splitForm`: the form on pairs `(η, X)`.
* `LoopGauge.formAt`: the form on directions.

## Main results

* `LoopGauge.contDiffAt_formAt`: smoothness.
* `LoopGauge.formAt_incl`: agreement with the form of the transport.
-/

open Function Set MeasureTheory SobolevCircle QuasiHamiltonian
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace LoopGauge

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A] {s : ℝ} {𝔤 : Submodule ℝ A}

/-- The quotient map from the interval to the circle. -/
def circlePath : C(Icc (0 : ℝ) 1, AddCircle (1 : ℝ)) :=
  ⟨fun t => ((t : ℝ) : AddCircle (1 : ℝ)),
    (AddCircle.continuous_mk' 1).comp continuous_subtype_val⟩

/-- The values over one period, as a path. -/
def pathVals (hs : 1 / 2 < s) : Vec A s →L[ℝ] C(Icc (0 : ℝ) 1, A) :=
  (ContinuousMap.compCLM ℝ A circlePath).comp (Vec.vals hs)

/-- The values of the path. -/
@[simp] theorem pathVals_apply (hs : 1 / 2 < s) (v : Vec A s) (t : Icc (0 : ℝ) 1) :
    pathVals hs v t = Vec.vals hs v ((t : ℝ) : AddCircle (1 : ℝ)) := rfl

/-- Exchanging the arguments keeps smoothness. -/
theorem _root_.ContDiffAt.bilinFlip {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : Z → X →L[ℝ] Y →L[ℝ] ℝ} {z : Z} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (fun z => (f z).flip) z :=
  ContDiffAt.comp (g := fun L : X →L[ℝ] Y →L[ℝ] ℝ => L.flip) z
    (ContinuousLinearMap.flipₗᵢ ℝ X Y ℝ).toContinuousLinearEquiv.contDiff.contDiffAt hf

/-- The pairing of functions of class `H^s` with connections. -/
def pairing (B : A →L[ℝ] A →L[ℝ] ℝ) (hs : 1 / 2 < s) :
    Vec A s →L[ℝ] Vec A (s - 1) →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ (Vec A (s - 1)) (Vec ℝ (s - 1)) ℝ Vec.mean).comp
    (Vec.bilin B hs (abs_sub_one_le hs))

/-- The values of the pairing. -/
@[simp] theorem pairing_apply (B : A →L[ℝ] A →L[ℝ] ℝ) (hs : 1 / 2 < s) (v : Vec A s)
    (w : Vec A (s - 1)) : pairing B hs v w = Vec.mean (Vec.bilin B hs (abs_sub_one_le hs) v w) :=
  rfl

/-- The infinitesimal action depends smoothly on the connection. -/
theorem contDiff_infAct {T : ℝ} [Fact (0 < T)] (hs : 1 / 2 < s) :
    ContDiff ℝ ∞ fun a : Vec A (s - 1) => infAct T hs a := by
  have h : ∀ a : Vec A (s - 1), infAct T hs a =
      (((Vec.bilin (mulMap A).flip hs (abs_sub_one_le hs)).comp (Vec.map (starMap A))).flip +
        (Vec.bilin (mulMap A) hs (abs_sub_one_le hs)).flip) a - Vec.deriv T := fun a =>
    ContinuousLinearMap.ext fun v => by
      simp only [infAct_apply, _root_.add_apply, _root_.sub_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.comp_apply]
  simp only [h]
  exact (ContinuousLinearMap.contDiff _).sub contDiff_const

/-- The sum of a gauge direction and of a member of the family, with the value at zero. -/
def splitMap (hs : 1 / 2 < s) (a : Vec 𝔤 (s - 1)) (Ψ : 𝔤 →L[ℝ] Vec 𝔤 s) :
    (Vec 𝔤 s × 𝔤) →L[ℝ] (Vec 𝔤 (s - 1) × 𝔤) :=
  ((Vec.map (WittenVolume.proj 𝔤)).comp
      ((infAct 1 hs (Vec.map 𝔤.subtypeL a)).comp
          ((Vec.map 𝔤.subtypeL).comp (ContinuousLinearMap.fst ℝ (Vec 𝔤 s) 𝔤)) +
        ((Vec.map 𝔤.subtypeL).comp (Vec.incl (sub_le_self s zero_le_one))).comp
          (Ψ.comp (ContinuousLinearMap.snd ℝ (Vec 𝔤 s) 𝔤)))).prod
    (((ContinuousMap.evalCLM ℝ (0 : AddCircle (1 : ℝ))).comp (Vec.vals hs)).comp
      (ContinuousLinearMap.fst ℝ (Vec 𝔤 s) 𝔤))

/-- The values of the sum. -/
theorem splitMap_apply (hs : 1 / 2 < s) (a : Vec 𝔤 (s - 1)) (Ψ : 𝔤 →L[ℝ] Vec 𝔤 s)
    (p : Vec 𝔤 s × 𝔤) : splitMap hs a Ψ p =
      (Vec.map (WittenVolume.proj 𝔤)
          (infAct 1 hs (Vec.map 𝔤.subtypeL a) (Vec.map 𝔤.subtypeL p.1) +
            Vec.map 𝔤.subtypeL (Vec.incl (sub_le_self s zero_le_one) (Ψ p.2))),
        Vec.vals hs p.1 (0 : AddCircle (1 : ℝ))) := rfl

/-- The sum depends smoothly on the connection. -/
theorem contDiff_splitMap (hs : 1 / 2 < s) (Ψ : 𝔤 →L[ℝ] Vec 𝔤 s) :
    ContDiff ℝ ∞ fun a : Vec 𝔤 (s - 1) => splitMap hs a Ψ := by
  set p₁ := (Vec.map 𝔤.subtypeL).comp (ContinuousLinearMap.fst ℝ (Vec 𝔤 s) 𝔤)
  set p₂ : (Vec 𝔤 s × 𝔤) →L[ℝ] Vec A (s - 1) :=
    ((Vec.map 𝔤.subtypeL).comp (Vec.incl (sub_le_self s zero_le_one))).comp
      (Ψ.comp (ContinuousLinearMap.snd ℝ (Vec 𝔤 s) 𝔤))
  set q := ((ContinuousMap.evalCLM ℝ (0 : AddCircle (1 : ℝ))).comp (Vec.vals hs)).comp
      (ContinuousLinearMap.fst ℝ (Vec 𝔤 s) 𝔤)
  have e : (fun a => splitMap hs a Ψ) = fun a =>
      ((ContinuousLinearMap.inl ℝ (Vec 𝔤 (s - 1)) 𝔤).comp (Vec.map (WittenVolume.proj 𝔤))).comp
          ((infAct 1 hs (Vec.map 𝔤.subtypeL a)).comp p₁ + p₂) +
        (ContinuousLinearMap.inr ℝ (Vec 𝔤 (s - 1)) 𝔤).comp q := funext fun a =>
    ContinuousLinearMap.ext fun p => by
      simp [splitMap_apply, p₁, p₂, q]
  rw [e]
  exact (contDiff_const.clm_comp ((((contDiff_infAct hs).comp
    (Vec.map 𝔤.subtypeL).contDiff).clm_comp contDiff_const).add contDiff_const)).add contDiff_const

/-- The gauge direction part of the sum. -/
def gaugePart (B : A →L[ℝ] A →L[ℝ] ℝ) (hs : 1 / 2 < s) (D : (Vec 𝔤 s × 𝔤) →L[ℝ] Vec A (s - 1)) :
    (Vec 𝔤 s × 𝔤) →L[ℝ] (Vec 𝔤 s × 𝔤) →L[ℝ] ℝ :=
  (((pairing B hs).comp ((Vec.map 𝔤.subtypeL).comp
    (ContinuousLinearMap.fst ℝ (Vec 𝔤 s) 𝔤))).flip.comp D).flip

/-- The family as connections. -/
def familyDir (hs : 1 / 2 < s) (Ψ : 𝔤 →L[ℝ] Vec 𝔤 s) : (Vec 𝔤 s × 𝔤) →L[ℝ] C(Icc (0 : ℝ) 1, A) :=
  (pathVals hs).comp ((Vec.map 𝔤.subtypeL).comp (Ψ.comp (ContinuousLinearMap.snd ℝ (Vec 𝔤 s) 𝔤)))

/-- The family as directions of connections. -/
def familyConn (Ψ : 𝔤 →L[ℝ] Vec 𝔤 s) :
    (Vec 𝔤 s × 𝔤) →L[ℝ] Vec A (s - 1) :=
  ((Vec.map 𝔤.subtypeL).comp (Vec.incl (sub_le_self s zero_le_one))).comp
    (Ψ.comp (ContinuousLinearMap.snd ℝ (Vec 𝔤 s) 𝔤))

/-- **The form on pairs.** -/
def splitForm (B : A →L[ℝ] A →L[ℝ] ℝ) (hs : 1 / 2 < s) (a : Vec 𝔤 (s - 1))
    (Ψ : 𝔤 →L[ℝ] Vec 𝔤 s) (h : C(Icc (0 : ℝ) 1, A)) :
    (Vec 𝔤 s × 𝔤) →L[ℝ] (Vec 𝔤 s × 𝔤) →L[ℝ] ℝ :=
  -gaugePart B hs ((infAct 1 hs (Vec.map 𝔤.subtypeL a)).comp
      ((Vec.map 𝔤.subtypeL).comp (ContinuousLinearMap.fst ℝ (Vec 𝔤 s) 𝔤))) -
    gaugePart B hs (familyConn Ψ) + (gaugePart B hs (familyConn Ψ)).flip +
    (((pathForm B h).comp (familyDir hs Ψ)).flip.comp (familyDir hs Ψ)).flip

/-- The form on pairs consists of the pairings and the form of the transport. -/
theorem splitForm_apply (B : A →L[ℝ] A →L[ℝ] ℝ) (hs : 1 / 2 < s) (a : Vec 𝔤 (s - 1))
    (Ψ : 𝔤 →L[ℝ] Vec 𝔤 s) (h : C(Icc (0 : ℝ) 1, A)) (p q : Vec 𝔤 s × 𝔤) :
    splitForm B hs a Ψ h p q =
      slicePairing 1 B hs (Vec.map 𝔤.subtypeL a) (Vec.map 𝔤.subtypeL p.1)
          (Vec.map 𝔤.subtypeL (Vec.incl (sub_le_self s zero_le_one) (Ψ p.2)))
          (Vec.map 𝔤.subtypeL q.1)
          (Vec.map 𝔤.subtypeL (Vec.incl (sub_le_self s zero_le_one) (Ψ q.2))) +
        pathForm B h (pathVals hs (Vec.map 𝔤.subtypeL (Ψ p.2)))
          (pathVals hs (Vec.map 𝔤.subtypeL (Ψ q.2))) := rfl

/-- The form on pairs depends smoothly on the connection and the transport. -/
theorem contDiff_splitForm (B : A →L[ℝ] A →L[ℝ] ℝ) (hs : 1 / 2 < s) (Ψ : 𝔤 →L[ℝ] Vec 𝔤 s) :
    ContDiff ℝ ∞ fun x : Vec 𝔤 (s - 1) × C(Icc (0 : ℝ) 1, A) => splitForm B hs x.1 Ψ x.2 := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  have hD : ContDiffAt ℝ ∞ (fun x : Vec 𝔤 (s - 1) × C(Icc (0 : ℝ) 1, A) =>
      (infAct 1 hs (Vec.map 𝔤.subtypeL x.1)).comp
        ((Vec.map 𝔤.subtypeL).comp (ContinuousLinearMap.fst ℝ (Vec 𝔤 s) 𝔤))) x :=
    (((contDiff_infAct hs).comp ((Vec.map 𝔤.subtypeL).contDiff.comp contDiff_fst)).clm_comp
      contDiff_const).contDiffAt
  refine ((((contDiffAt_const.clm_comp hD).bilinFlip).neg.sub contDiffAt_const).add
    contDiffAt_const).add ?_
  exact (((((contDiff_pathForm B).comp contDiff_snd).contDiffAt).clm_comp
    contDiffAt_const).bilinFlip.clm_comp contDiffAt_const).bilinFlip

/-- **The form on directions**, through the inverse of the sum. -/
def formAt (B : A →L[ℝ] A →L[ℝ] ℝ) (hs : 1 / 2 < s) (a : Vec 𝔤 (s - 1))
    (Ψ : 𝔤 →L[ℝ] Vec 𝔤 s) (h : C(Icc (0 : ℝ) 1, A)) :
    Vec 𝔤 (s - 1) →L[ℝ] Vec 𝔤 (s - 1) →L[ℝ] ℝ :=
  let P := (splitMap hs a Ψ).inverse.comp (ContinuousLinearMap.inl ℝ (Vec 𝔤 (s - 1)) 𝔤)
  (((splitForm B hs a Ψ h).comp P).flip.comp P).flip

/-- The values of the form on directions. -/
theorem formAt_apply (B : A →L[ℝ] A →L[ℝ] ℝ) (hs : 1 / 2 < s) (a : Vec 𝔤 (s - 1))
    (Ψ : 𝔤 →L[ℝ] Vec 𝔤 s) (h : C(Icc (0 : ℝ) 1, A)) (α β : Vec 𝔤 (s - 1)) :
    formAt B hs a Ψ h α β = splitForm B hs a Ψ h ((splitMap hs a Ψ).inverse (α, 0))
      ((splitMap hs a Ψ).inverse (β, 0)) := rfl

/-- **The form on directions is smooth** where the sum is an isomorphism. -/
theorem contDiffAt_formAt (B : A →L[ℝ] A →L[ℝ] ℝ) (hs : 1 / 2 < s) (Ψ : 𝔤 →L[ℝ] Vec 𝔤 s)
    {h : Vec 𝔤 (s - 1) → C(Icc (0 : ℝ) 1, A)} {a : Vec 𝔤 (s - 1)} (hh : ContDiffAt ℝ ∞ h a)
    (ha : (splitMap hs a Ψ).IsInvertible) :
    ContDiffAt ℝ ∞ (fun a => formAt B hs a Ψ (h a)) a := by
  have hinv : ContDiffAt ℝ ∞ (fun a => (splitMap hs a Ψ).inverse.comp
      (ContinuousLinearMap.inl ℝ (Vec 𝔤 (s - 1)) 𝔤)) a := by
    obtain ⟨e, he⟩ := ha
    have h := contDiffAt_map_inverse (n := ∞) e
    rw [he] at h
    exact (ContDiffAt.comp (f := fun a => splitMap hs a Ψ) a h
      (contDiff_splitMap hs Ψ).contDiffAt).clm_comp contDiffAt_const
  have hF : ContDiffAt ℝ ∞ (fun a => splitForm B hs a Ψ (h a)) a :=
    ContDiffAt.comp
      (g := fun x : Vec 𝔤 (s - 1) × C(Icc (0 : ℝ) 1, A) => splitForm B hs x.1 Ψ x.2)
      (f := fun a => (a, h a)) a (contDiff_splitForm B hs Ψ).contDiffAt (contDiffAt_id.prodMk hh)
  exact ((hF.clm_comp hinv).bilinFlip.clm_comp hinv).bilinFlip

variable {G : Type*} [Group G] {ι : G →* A}

/-- The infinitesimal action of functions with values in the Lie algebra keeps the values there. -/
theorem map_proj_infAct (hu : ∀ g, ι g ∈ unitary A)
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι)) (hs : 1 / 2 < s)
    (a : Vec 𝔤 (s - 1)) (v : Vec 𝔤 s) :
    Vec.map 𝔤.subtypeL (Vec.map (WittenVolume.proj 𝔤)
        (infAct 1 hs (Vec.map 𝔤.subtypeL a) (Vec.map 𝔤.subtypeL v))) =
      infAct 1 hs (Vec.map 𝔤.subtypeL a) (Vec.map 𝔤.subtypeL v) := by
  have h1 := abs_sub_one_le hs
  have hts : s - 1 ≤ s := sub_le_self s zero_le_one
  rw [infAct_apply, map_sub, map_sub, ← Vec.deriv_map, ← Vec.deriv_map, Vec.map_map
    (L' := WittenVolume.proj 𝔤), Vec.map_eq_self (fun Y => WittenVolume.proj_apply 𝔤 Y),
    sub_left_inj, Vec.map_map]
  refine congrFun (Vec.eq_of_forall_incl
    (F := fun a : Vec 𝔤 (s - 1) => Vec.map (𝔤.subtypeL.comp (WittenVolume.proj 𝔤))
      (Vec.bilin (mulMap A).flip hs h1 (Vec.map (starMap A) (Vec.map 𝔤.subtypeL v))
          (Vec.map 𝔤.subtypeL a) +
        Vec.bilin (mulMap A) hs h1 (Vec.map 𝔤.subtypeL v) (Vec.map 𝔤.subtypeL a)))
    (G := fun a : Vec 𝔤 (s - 1) =>
      Vec.bilin (mulMap A).flip hs h1 (Vec.map (starMap A) (Vec.map 𝔤.subtypeL v))
          (Vec.map 𝔤.subtypeL a) +
        Vec.bilin (mulMap A) hs h1 (Vec.map 𝔤.subtypeL v) (Vec.map 𝔤.subtypeL a))
    ?_ ?_ hts fun a => ?_) a
  · exact (Vec.map _).continuous.comp (((Vec.bilin _ hs h1 _).continuous.comp
      (Vec.map _).continuous).add ((Vec.bilin _ hs h1 _).continuous.comp (Vec.map _).continuous))
  · exact ((Vec.bilin _ hs h1 _).continuous.comp (Vec.map _).continuous).add
      ((Vec.bilin _ hs h1 _).continuous.comp (Vec.map _).continuous)
  rw [← Vec.incl_map, ← Vec.incl_bilin (mulMap A).flip hs h1 (abs_self_le hs) hts,
    ← Vec.incl_bilin (mulMap A) hs h1 (abs_self_le hs) hts, ← map_add, ← Vec.incl_map]
  refine congrArg _ (Vec.ext_vals (T := 1) hs fun x => ?_)
  simp only [Vec.vals_map, Vec.vals_bilin, map_add, ContinuousMap.add_apply, starMap_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', Submodule.subtypeL_apply,
    star_eq_neg_of_mem hu h𝔤 (Vec.vals (T := 1) hs v x).2, ContinuousLinearMap.comp_apply]
  have hmem : (Vec.vals (T := 1) hs a x : A) * -(Vec.vals (T := 1) hs v x : A) +
      (Vec.vals (T := 1) hs v x : A) * (Vec.vals (T := 1) hs a x : A) ∈ 𝔤 := by
    rw [mul_neg, neg_add_eq_sub]
    exact commutator_mem hu h𝔤 (Subtype.prop _) (Subtype.prop _)
  rw [← Submodule.coe_add, ← map_add]
  exact congrArg Subtype.val (WittenVolume.proj_apply 𝔤 ⟨_, hmem⟩)

/-- **The form on directions of class `H^s` at a connection of class `H^s`** is the form of the
transport. -/
theorem formAt_incl (hu : ∀ g, ι g ∈ unitary A)
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι)) {B : A →L[ℝ] A →L[ℝ] ℝ}
    (hBs : ∀ c d, B c d = B d c)
    (hBinf : ∀ X ∈ 𝔤, ∀ c d, B (commutatorMap A X c) d + B c (commutatorMap A X d) = 0)
    (hBinv : ∀ g c d, B (ι g * c * star (ι g)) (ι g * d * star (ι g)) = B c d) (hs : 1 / 2 < s)
    (Ψ : 𝔤 →L[ℝ] Vec 𝔤 s) (b : Vec 𝔤 s) {h : ℝ → A} (hh : ∀ t, h t ∈ Set.range ι)
    (hd : ∀ t, HasDerivAt h (h t * Vec.vals hs b (t : AddCircle (1 : ℝ))) t)
    {hp : C(Icc (0 : ℝ) 1, A)} (ehp : ∀ t, hp t = h t)
    (hM : (splitMap hs (Vec.incl (sub_le_self s zero_le_one) b) Ψ).IsInvertible)
    (α β : Vec 𝔤 s) :
    formAt B hs (Vec.incl (sub_le_self s zero_le_one) b) Ψ hp
        (Vec.incl (sub_le_self s zero_le_one) α) (Vec.incl (sub_le_self s zero_le_one) β) =
      pathForm B hp (pathVals hs (Vec.map 𝔤.subtypeL α))
        (pathVals hs (Vec.map 𝔤.subtypeL β)) := by
  have h1 := abs_sub_one_le hs
  have hts : s - 1 ≤ s := sub_le_self s zero_le_one
  have hr : 1 / 2 < s + 1 := by linarith
  have hr1 : 1 / 2 < s + 1 - 1 := by linarith
  have hsr : s ≤ s + 1 := le_add_of_nonneg_right zero_le_one
  have hcast : s + 1 - 1 ≤ s := le_of_eq (by ring)
  set bA := Vec.map 𝔤.subtypeL b
  set a' := Vec.incl hcast bA with ha'
  have hskew : ∀ v : Vec 𝔤 s, ∀ x : AddCircle (1 : ℝ),
      star (Vec.vals hs (Vec.map 𝔤.subtypeL v) x) = -Vec.vals hs (Vec.map 𝔤.subtypeL v) x :=
    fun v x => by simpa using star_eq_neg_of_mem hu h𝔤 (Vec.vals (T := 1) hs v x).2
  have ha : ∀ t : ℝ, star (Vec.vals (T := 1) hs bA t) = -Vec.vals (T := 1) hs bA t := fun t =>
    hskew b _
  have hhu : ∀ t, h t ∈ unitary A := fun t => by
    obtain ⟨g, hg⟩ := hh t
    exact hg ▸ hu g
  have hB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c d,
      B (h t * c * star (h t)) (h t * d * star (h t)) = B c d := fun t _ c d => by
    obtain ⟨g, hg⟩ := hh t
    exact hg ▸ hBinv g c d
  have hv : ∀ {ρ : ℝ} (hρ : 1 / 2 < ρ) (v : Vec A ρ),
      Continuous fun t : ℝ => Vec.vals (T := 1) hρ v t := fun hρ v =>
    (map_continuous _).comp (AddCircle.continuous_mk' 1)
  have key : ∀ γ : Vec 𝔤 s, ∃ η : Vec A (s + 1), ∃ p : Vec 𝔤 s × 𝔤,
      (splitMap hs (Vec.incl hts b) Ψ).inverse (Vec.incl hts γ, 0) = p ∧
      Vec.incl hsr η = Vec.map 𝔤.subtypeL p.1 ∧ Vec.map (starMap A) η = -η ∧
      Vec.vals (T := 1) hr η 0 = 0 ∧
      (fun t : ℝ => Vec.vals (T := 1) hr1 (infAct 1 hr a' η +
          Vec.incl hcast (Vec.map 𝔤.subtypeL (Ψ p.2))) t) =
        fun t : ℝ => Vec.vals (T := 1) hs (Vec.map 𝔤.subtypeL γ) t := by
    intro γ
    set p := (splitMap hs (Vec.incl hts b) Ψ).inverse (Vec.incl hts γ, 0) with hp'
    have hp2 := congrArg (fun q => q) (hM.self_apply_inverse ((Vec.incl hts γ, 0) :
      Vec 𝔤 (s - 1) × 𝔤))
    simp only [← hp', splitMap_apply, Prod.mk.injEq] at hp2
    set vA := Vec.map 𝔤.subtypeL p.1
    have he := congrArg (Vec.map 𝔤.subtypeL) hp2.1
    rw [map_add, map_add, map_proj_infAct hu h𝔤, Vec.map_map (L' := WittenVolume.proj 𝔤),
      Vec.map_eq_self (fun Y => WittenVolume.proj_apply 𝔤 Y), ← Vec.incl_map, ← Vec.incl_map,
      ← Vec.incl_map, infAct_apply, ← Vec.incl_bilin _ hs h1 (abs_self_le hs) hts,
      ← Vec.incl_bilin _ hs h1 (abs_self_le hs) hts, ← map_add, sub_add_eq_add_sub, ← map_add,
      sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', ← map_sub] at he
    set c := Vec.bilin (mulMap A).flip hs (abs_self_le hs) (Vec.map (starMap A) vA) bA +
      Vec.bilin (mulMap A) hs (abs_self_le hs) vA bA + Vec.map 𝔤.subtypeL (Ψ p.2) -
      Vec.map 𝔤.subtypeL γ
    obtain ⟨η, hη⟩ := Vec.exists_incl_eq 1 hsr vA (Vec.incl hcast c)
      (by rw [Vec.incl_incl, ← he])
    have hηd : Vec.deriv 1 η = Vec.incl hcast c := Vec.incl_injective (sub_le_sub_right hsr 1)
      (by rw [← Vec.deriv_incl 1 hsr, hη, Vec.incl_incl, ← he])
    have hη' : Vec.map (starMap A) η = -η := Vec.incl_injective hsr (by
      rw [map_neg, Vec.incl_map, hη]
      exact map_star_subtype hu h𝔤 p.1)
    refine ⟨η, p, rfl, hη, hη', ?_, funext fun t => ?_⟩
    · rw [← Vec.vals_incl hs hr hsr, hη]
      simp [vA, hp2.2]
    have hvA : ∀ x, Vec.vals (T := 1) hr η x = Vec.vals hs vA x := fun x => by
      rw [← hη, Vec.vals_incl hs hr]
    simp only [map_add, ContinuousMap.add_apply, vals_infAct hr hr1 hη', hηd, ha',
      Vec.vals_incl hr1 hs, hvA, c, map_sub, ContinuousMap.sub_apply, Vec.vals_bilin _ _ _ hs,
      Vec.vals_map, starMap_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
    simp only [commutatorMap, vA, bA, Vec.vals_map, Submodule.subtypeL_apply,
      _root_.sub_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
      star_eq_neg_of_mem hu h𝔤 (Subtype.prop _), mul_neg]
    abel
  obtain ⟨η, p, hp1, hη, hηs, hη0, hηγ⟩ := key α
  obtain ⟨θ, q, hq1, hθ, hθs, hθ0, hθγ⟩ := key β
  set αA := Vec.incl hcast (Vec.map 𝔤.subtypeL (Ψ p.2))
  set βA := Vec.incl hcast (Vec.map 𝔤.subtypeL (Ψ q.2))
  have hvar : ∀ γ : Vec A (s + 1 - 1), IsVariation (commutatorMap A)
      (fun t => Vec.vals (T := 1) hr1 a' t) (fun t => Vec.vals (T := 1) hr1 γ t)
      fun t => star (h t) * (∫ u in (0 : ℝ)..t,
        h u * Vec.vals (T := 1) hr1 γ (u : AddCircle (1 : ℝ)) * star (h u)) * h t := fun γ =>
    isVariation_integral (fun t => by rw [ha', Vec.vals_incl hr1 hs]; exact ha t) hhu
      (fun t => by rw [ha', Vec.vals_incl hr1 hs]; simpa [bA] using hd t) (hv hr1 γ)
  have hinf : ∀ (x : AddCircle (1 : ℝ)) c d,
      B (commutatorMap A (Vec.vals hr1 a' x) c) d +
        B c (commutatorMap A (Vec.vals hr1 a' x) d) = 0 := fun x c d => by
    rw [ha', Vec.vals_incl hr1 hs]
    exact hBinf _ (by simp [bA]) c d
  have hmain := loopTwoForm_eq_slicePairing B hBs hr hr1 a' αA βA hinf hηs hθs hη0 hθ0
    (hvar αA) (hvar βA)
  have hgauge : ∀ (v : Vec A (s + 1)), Vec.map (starMap A) v = -v →
      Vec.vals (T := 1) hr v 0 = 0 →
      IsVariation (commutatorMap A) (fun t => Vec.vals (T := 1) hr1 a' t)
        (fun t => Vec.vals (T := 1) hr1 (infAct 1 hr a' v) t)
        (fun t => -Vec.vals (T := 1) hr v t) := fun v hv' hv0 => by
    have h := IsVariation.gaugeDirection (br := commutatorMap A)
      (A := fun t => Vec.vals (T := 1) hr1 a' t) (fun c d => by simp [commutatorMap])
      (ξ := fun t => Vec.vals (T := 1) hr v t) (hv hr v).continuousOn
      (fun u _ => Vec.hasDerivAt_vals hr1 hr v u) (c := 0) (by simpa using hv0.symm)
      continuousOn_const fun u _ => by simp
    convert h using 1
    · exact funext fun t => by rw [vals_infAct hr hr1 hv']; rfl
    · exact funext fun t => (zero_sub _).symm
  have hsum : ∀ (v : Vec A (s + 1)) (γ : Vec A (s + 1 - 1)) (z : ℝ → A),
      IsVariation (commutatorMap A) (fun t => Vec.vals (T := 1) hr1 a' t)
        (fun t => Vec.vals (T := 1) hr1 (infAct 1 hr a' v) t) (fun t => -Vec.vals (T := 1) hr v t) →
      IsVariation (commutatorMap A) (fun t => Vec.vals (T := 1) hr1 a' t)
        (fun t => Vec.vals (T := 1) hr1 γ t) z →
      IsVariation (commutatorMap A) (fun t => Vec.vals (T := 1) hr1 a' t)
        (fun t => Vec.vals (T := 1) hr1 (infAct 1 hr a' v + γ) t)
        (fun t => -Vec.vals (T := 1) hr v t + z t) := fun v γ z h₁ h₂ => by
    convert h₁.add h₂ using 1
    all_goals exact funext fun t => by simp
  have ha'd : ∀ t : ℝ, HasDerivAt h (h t * Vec.vals (T := 1) hr1 a' t) t := fun t => by
    rw [ha', Vec.vals_incl hr1 hs]
    simpa [bA] using hd t
  have ha's : ∀ t : ℝ, star (Vec.vals (T := 1) hr1 a' t) = -Vec.vals (T := 1) hr1 a' t :=
    fun t => by rw [ha', Vec.vals_incl hr1 hs]; exact ha t
  rw [loopTwoForm_eq_pathForm ha's ha'd (hv hr1 _) (hv hr1 _) hB
      (hsum η αA _ (hgauge η hηs hη0) (hvar αA)) (hsum θ βA _ (hgauge θ hθs hθ0) (hvar βA)) ehp
      (αp := pathVals hs (Vec.map 𝔤.subtypeL α)) (βp := pathVals hs (Vec.map 𝔤.subtypeL β))
      (fun t => (congrFun hηγ t).symm) (fun t => (congrFun hθγ t).symm),
    loopTwoForm_eq_pathForm ha's ha'd (hv hr1 _) (hv hr1 _) hB (hvar αA) (hvar βA) ehp
      (αp := pathVals hs (Vec.map 𝔤.subtypeL (Ψ p.2)))
      (βp := pathVals hs (Vec.map 𝔤.subtypeL (Ψ q.2)))
      (fun t => by simp [αA, Vec.vals_incl hr1 hs]) (fun t => by simp [βA, Vec.vals_incl hr1 hs])]
    at hmain
  rw [formAt_apply, hp1, hq1, splitForm_apply, hmain, ← slicePairing_incl B hs hr hsr a' η θ αA βA,
    hη, hθ, ha', Vec.incl_incl, Vec.incl_incl, Vec.incl_incl, ← Vec.incl_map, ← Vec.incl_map,
    ← Vec.incl_map]

end LoopGauge
