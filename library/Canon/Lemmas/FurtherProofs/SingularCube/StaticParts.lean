/-
The official families of a cube of resolutions where nothing moves.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ChangedMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.RegaugePieces
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.TermValues
import Canon.Lemmas.FurtherProofs.SingularCube.FamilyBetween
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialTimes
import Canon.Lemmas.FurtherProofs.SingularCube.VertexTerms
import Canon.Lemmas.FurtherProofs.SingularSigns.StaticTerms

/-!
# The static parts of the official families

The equations of a cube of resolutions between two vertices have perturbations only where the slices
are those of a vertex in between.  There the orbifold is a cylinder over this slice, and the
perturbations are gradients of functions of the connections on it.

## Main results

* `FurtherProofs.SingularCube.eventually_eq_zero`: the times without perturbations.
* `FurtherProofs.SingularCube.exists_isStaticTerm`: **the other times**.
-/

open Set SingularInstanton TranslationFamily Manifold Filter
open scoped ContDiff Manifold Quaternion Topology
open Metric (sphere)
open FurtherProofs.InstantonKnot
  (formMap formMap_formMap formMap_one_apply headForm timeSlice)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace

/-- Between two pieces the slices are those of the vertex between them. -/
private theorem eventually_isStatic {n : ℕ} {v s u : Fin n → Fin 2}
    {τ : parameterSpace (differing v u)} {t₀ : ℝ} (hus : u ≤ s) (hsv : s ≤ v)
    (hb : ∀ i ∈ differing v s, τ.1 i + 1 < t₀) (ha : ∀ i ∈ differing s u, t₀ < τ.1 i) :
    ∀ᶠ z : parameterSpace (differing v u) × ℝ in 𝓝 (τ, t₀),
      IsStatic (differing v u) z.1 z.2 ∧ sliceVertex v u z.1 z.2 = s := by
  have h1 (i) : Continuous fun z : parameterSpace (differing v u) × ℝ => z.1.1 i :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  filter_upwards [(differing v s).eventually_all.2 fun i hi =>
    ((h1 i).add continuous_const).continuousAt.eventually_lt continuous_snd.continuousAt (hb i hi),
    (differing s u).eventually_all.2 fun i hi =>
      continuous_snd.continuousAt.eventually_lt (h1 i).continuousAt (ha i hi)] with z h2 h3
  refine ⟨fun i hi => ?_, ?_⟩
  · rcases (mem_differing_iff hsv hus).1 hi with hi | hi
    exacts [.inr (h2 i hi).le, .inl (h3 i hi).le]
  · rw [sliceVertex_eq_left fun j hj => (h3 j hj).le,
      sliceVertex_of_lt fun i hi => (lt_add_one _).trans (h2 i hi)]

variable {P : Diagram.PD} {o : P.Orientation} {X : ResolutionCubeData P o}
  {v u : P.Crossing → Fin 2}

/-- The perturbations of a vertex depend differentiably on their coefficients and on the
connection. -/
private theorem differentiableAt_toFun {K : FloerSlice} {s : P.Crossing → Fin 2}
    (S : VertexSlice X K s) {V : TermSpace K.datum} {Y : ℝ → SumSpace → SliceTerm S.bundle}
    (hY : ∀ a x A, S.bundle.IsConnection A → ∀ y, V.value a x (S.isTurn.carry A) y =
      formMap 1 ((S.turn y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ((Y a x).toFun A y)) {n : ℕ}
    {A : (Fin n → ℝ) → K.Space → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : S.bundle.forms.IsSmoothFamily univ A) (hA' : ∀ c, S.bundle.IsConnection (A c))
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {a : G → ℝ} {x : G → SumSpace} {z : G}
    (ha : DifferentiableAt ℝ a z) (hx : DifferentiableAt ℝ x z) (y : K.Space) :
    DifferentiableAt ℝ (fun q : (Fin n → ℝ) × G => (Y (a q.2) (x q.2)).toFun (A q.1) y) (0, z) := by
  have := S.compactSpace
  have : CompactSpace K.datum.Slice :=
    Function.Surjective.compactSpace continuous_proj fun x => ⟨lift (I := 𝓡 3) x, proj_lift x⟩
  have h1 : K.bundle.forms.IsSmooth S.form :=
    MetricBundle.isSmooth_iff.2 fun _ => S.isTurn.isBundleMap.isSmoothAt_shift trivial
  have h2 := V.differentiableAt_value
    ((S.isTurn.isBundleMap.isFibreMap_forms.isSmoothFamily rfl hA).add h1.isSmoothFamily)
    (fun c => S.isTurn.isConnection_carry.2 (hA' c)) ha hx y
  let L := formMap (n := 3) 1 (S.turn y : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
  refine (L.differentiableAt.comp _ h2).congr_of_eventuallyEq
    (.of_forall fun q => Eq.trans ?_ (congrArg L (hY _ _ _ (hA' q.1) y).symm))
  rw [formMap_formMap]
  simp

variable (h : u < v) {τ : parameterSpace (differing v u)} {t₀ : ℝ} {R R' : ℝ}
  {Φ : (P.Crossing → Fin 2) → ℕ → Form → ℝ} {C : (P.Crossing → Fin 2) → ℕ → ℝ}
  {d : (P.Crossing → Fin 2) → (P.Crossing → Fin 2) → PairTerm P.numCrossings}
  -- the official orbifold
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  [MeasurableSpace (ConeManifold D)] [BorelSpace (ConeManifold D)]
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}
  {Q : Family F (Times (changes (embed (raise _ v)) (embed (raise _ u))))}
  -- the isometric orbifold
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T' : MetricFrame I M 4} {F' : QuaternionBundle T'}
  {Q' : Family F' (Times (changes (embed (raise _ v)) (embed (raise _ u))))}
  {j : M ≃ₜ ConeManifold D} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : M → Matrix (Fin 4) (Fin 4) ℝ}
  {b : M → FormSpace} (hj : F'.IsBundleMap F j.toOpenPartialHomeomorph U B b)
  (hQ : ∀ l A, F.IsConnection A → ∀ x, Q'.term l (fun y =>
      formMap (B y) ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A (j y)) + b y) x =
    formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (Q.term l A (j x)))
  {θ : Times (changes (embed (raise _ v)) (embed (raise _ u))) → M → ℝ}
include hj hQ

/-- **Where there are no terms** the official equation has no perturbation. -/
theorem eventually_eq_zero
    (hθ : ∀ x, θ (pieceTimes h.le τ) x = (j x : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1)
    (h₀ : ∀ᶠ z : Times (changes (embed (raise _ v)) (embed (raise _ u))) × ℝ in
      𝓝 (pieceTimes h.le τ, t₀), ∀ s, u ≤ s → s ≤ v →
        vertexFactor R v s u (lastPieces z.1.1, z.2) = 0 ∧
          collarSum R (collarTerm d s) v s u (lastPieces z.1.1, z.2) = 0)
    (hQ' : ∀ᶠ z : Times (changes (embed (raise _ v)) (embed (raise _ u))) × ℝ in
      𝓝 (pieceTimes h.le τ, t₀), ∀ A, F'.IsConnection A → ∀ x, θ (pieceTimes h.le τ) x = z.2 →
        Q'.term z.1 A x = 0) :
    (∀ᶠ z : parameterSpace (differing v u) × ℝ in 𝓝 (τ, t₀), ∀ B k, ∀ x ∈ pairSlices X h z.1 z.2,
      staticPerturbation (fun s => (X.ball s).arcLink.complement) (fun s => (X.aux s).metric) v u
        (familyFunction R (fun s => (X.aux s).perturbation) Φ C (collarTerm d) v u) z.1 z.2 B k x =
          0) ∧
      ∀ᶠ z : Times (changes (embed (raise _ v)) (embed (raise _ u))) × ℝ in
        𝓝 (pieceTimes h.le τ, t₀), ∀ a, F.IsConnection a → ∀ x : ConeManifold D,
          (x : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1 = z.2 → Q.term z.1 a x = 0 := by
  constructor
  · have h1 : Tendsto (fun z : parameterSpace (differing v u) × ℝ => (pieceTimes h.le z.1, z.2))
        (𝓝 (τ, t₀)) (𝓝 (pieceTimes h.le τ, t₀)) :=
      (((pieceTimes h.le).continuous.comp continuous_fst).prodMk continuous_snd).tendsto _
    filter_upwards [h1.eventually h₀] with z hz B k x _
    rw [staticPerturbation]
    split_ifs
    · obtain ⟨h2, h3⟩ := Finset.mem_Icc.1 (sliceVertex_mem_Icc h.le (τ := z.1.1) (t := z.2))
      obtain ⟨h4, h5⟩ := hz _ h2 h3
      have h6 : familyFunction R (fun s => (X.aux s).perturbation) Φ C (collarTerm d) v u z.1 z.2 =
          fun _ => 0 := funext fun B => by
        change vertexFactor R v _ u (z.1.1, z.2) = 0 at h4
        change collarSum R _ v _ u (z.1.1, z.2) = 0 at h5
        simp [familyFunction, h4, h5]
      rw [h6, variation_zero (X.ball _).arcLink.isClosed_singularSet.isOpen_compl
        (X.ball _).arcLink.complement_eq_inter, starTwo_zero]
      rfl
    · rfl
  · filter_upwards [hQ'] with z hz a ha x hx
    have h1 := (hQ z.1 a ha (j.symm x)).symm.trans
      (hz _ (hj.isConnection rfl ha) (j.symm x) (by rw [hθ, j.apply_symm_apply, hx]))
    rw [j.apply_symm_apply] at h1
    rw [← norm_eq_zero, ← InstantonKnot.norm_formMap_one (U (j.symm x)).symm, h1, norm_zero]

/-- **The static parts of an official family**: there the orbifold is the cylinder over the link
`s`, and the perturbations are those of this link. -/
theorem exists_isStaticTerm (hd : ∀ s w, IsCollarTerm R' s w (collarTerm d s w))
    {s : P.Crossing → Fin 2} (hus : u ≤ s) (hsv : s ≤ v)
    (hb : ∀ i ∈ differing v s, τ.1 i + 1 < t₀) (ha : ∀ i ∈ differing s u, t₀ < τ.1 i)
    {K : FloerSlice} (S : VertexSlice X K s) {V : TermSpace K.datum} (hV : S.HasTerms V (Φ s) (C s))
    {e : OpenPartialHomeomorph (ℝ × K.Space) M}
    (he : K.bundle.cylinder.toMetricBundle.IsIdentification F'.toMetricBundle e)
    (hes : ∀ᶠ t in 𝓝 t₀, ∀ y, (t, y) ∈ e.source) (heB : ∀ p ∈ e.source, B (e p) = 1)
    (hej : ∀ p ∈ e.source, ((j (e p) : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1,
      toQuaternion (j (e p) : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).2) = (p.1, S.point p.2))
    {w : ℝ × K.Space → ℍ[ℝ]}
    (hwc : ContinuousOn w {p ∈ e.source | S.point p.2 ∈ (X.ball s).arcLink.complement})
    (hw : ∀ p ∈ e.source, S.point p.2 ∈ (X.ball s).arcLink.complement → ‖w p‖ = 1 ∧ ∀ q,
      U (e p) ((S.turn p.2).symm q) = w p * q * (w p)⁻¹)
    (hQ' : ∀ᶠ z : Times (changes (embed (raise _ v)) (embed (raise _ u))) × ℝ in
      𝓝 (pieceTimes h.le τ, t₀), ∃ t, (∀ y, θ z.1 (e (z.2, y)) = t) ∧
        ∀ A, F'.IsConnection A → ∀ y, Q'.term z.1 A (e (z.2, y)) = headForm 3 ℍ[ℝ]
          (V.value (vertexFactor R v s u (lastPieces z.1.1, t))
            (collarSum R (collarTerm d s) v s u (lastPieces z.1.1, t)) (timeSlice (A ∘ e) z.2) y)) :
    ∃ (N : SliceDatum (𝓡 3)) (V : Set ℍ[ℝ]) (g : Gram) (A₀ : Form) (m : Gram) (ρ : N.Slice → ℍ[ℝ])
      (c : OpenPartialHomeomorph (ℝ × N.Slice) (ConeManifold D)) (u₁ : ℝ × N.Slice → ℍ[ℝ])
      (U₁ : ℝ × N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b₁ : ℝ × N.Slice → FormSpace)
      (f : parameterSpace (differing v u) × ℝ → Form → ℝ)
      (Y : parameterSpace (differing v u) × ℝ → SliceTerm N.bundle),
      IsStaticSlab F (fun q : ConeManifold D => (q.1, toQuaternion q.2)) t₀ N V g A₀ m ρ c u₁ U₁
          b₁ ∧
        IsStaticTerm (pairSlices X h)
          (staticPerturbation (fun s => (X.ball s).arcLink.complement) (fun s => (X.aux s).metric)
            v u (familyFunction R (fun s => (X.aux s).perturbation) Φ C (collarTerm d) v u))
          τ (pieceTimes h.le) Q (fun l q => θ l (j.symm q)) t₀ V g A₀ m ρ c U₁ b₁ f Y := by
  have := S.compactSpace
  have hS := S.isCarriedFrom.isSphere
  have hU := (X.ball s).arcLink.isClosed_singularSet.isOpen_compl
  have hUV := (X.ball s).arcLink.complement_eq_inter
  choose Y hYs hYf hYv using hV.exists_function_eq
  let c : OpenPartialHomeomorph (ℝ × S.datum.Slice) (ConeManifold D) :=
    e.trans j.toOpenPartialHomeomorph
  have hc : c.source = e.source := by simp [c]
  let O : Set (ℝ × S.datum.Slice) := {p ∈ e.source | S.point p.2 ∈ (X.ball s).arcLink.complement}
  classical
  let u₁ : ℝ × S.datum.Slice → ℍ[ℝ] := O.piecewise w 1
  have hu₁ : EqOn u₁ w O := O.piecewise_eqOn w 1
  let U₁ (p : ℝ × S.datum.Slice) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := (S.turn p.2).symm.trans (U (e p))
  let b₁ (p : ℝ × S.datum.Slice) : FormSpace :=
    headForm 3 ℍ[ℝ] (-formMap 1 (S.turn p.2 : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (S.form p.2)) +
      formMap 1 (S.turn p.2 : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (b (e p))
  have hmap : S.bundle.cylinder.IsBundleMap F c U₁ (fun _ => 1) b₁ := by
    have h1 := S.isTurn.symm.cylinder.isBundleMap.trans (hj.comp_isIdentification he)
    rw [OpenPartialHomeomorph.refl_trans] at h1
    refine h1.congr (fun p hp => ⟨rfl, ?_⟩) h1.map_mul
    rw [one_mul]
    exact (heB p hp.1).symm
  have hslab {t₁ : ℝ} (ht₁ : ∀ᶠ t in 𝓝 t₁, ∀ y, (t, y) ∈ e.source) :
      IsStaticSlab F (fun q : ConeManifold D => (q.1, toQuaternion q.2)) t₁ S.datum
        (X.ball s).arcLink.complement (X.aux s).metric (X.model s) S.matrix S.point c u₁ U₁ b₁ := by
    refine ⟨S.compactSpace, hS, hmap, ?_, ?_, fun p => ?_, ?_, fun {p} hp hp' q => ?_⟩
    · rwa [hc]
    · rw [hc]
      exact fun hp => hej _ hp
    · by_cases hp : p ∈ O
      · exact (congrArg norm (hu₁ hp)).trans (hw p hp.1 hp.2).1
      · exact (congrArg norm (O.piecewise_eq_of_notMem w 1 hp)).trans norm_one
    · rw [hc]
      exact hwc.congr hu₁
    · rw [hc] at hp
      rw [hu₁ ⟨hp, hp'⟩]
      exact (hw p hp hp').2 q
  have hz := eventually_isStatic hus hsv hb ha
  refine ⟨S.datum, _, (X.aux s).metric, X.model s, S.matrix, S.point, c, u₁, U₁, b₁, fun z B =>
    vertexFactor R v s u (z.1.1, z.2) * (X.aux s).perturbation B +
      ∑' k, collarSum R (collarTerm d s) v s u (z.1.1, z.2) k / C s k * Φ s k B, fun z =>
    Y (vertexFactor R v s u (z.1.1, z.2)) (collarSum R (collarTerm d s) v s u (z.1.1, z.2)),
    hslab hes,
    { slice_eq := hz.mono fun z hz => by rw [pairSlices, sliceComplement_moved X h hz.1, hz.2]
      isTermOf := .of_forall fun z => hS.isTermOf (hYf _ _)
      exists_isVariation := .of_forall fun z B hB => ⟨_, hS.isVariation (hYf _ _) hB⟩
      gaugeTransform_eq := .of_forall fun z B _ g hg => ?_
      term_eq := hz.mono fun z hz B _ g _ k x _ => ?_
      differentiableAt := fun hA hA' => ?_
      time_eq := ?_
      familyTerm_eq := ?_ }⟩
  · refine congrArg₂ (· + ·) (congrArg _
      ((X.aux s).isAdmissible.2.2.2.1.gaugeTransform_eq hU hUV hg B)) (tsum_congr fun k => ?_)
    obtain ⟨l, q, h, μ, hcyl, h1⟩ := hV.isPerturbationSpace.2.1 k
    rw [h1, cylinderFunctional_gaugeTransform hU hUV hcyl hg B]
  · obtain ⟨h1, rfl⟩ := hz
    rw [staticPerturbation, if_pos h1]
    rfl
  · have h1 : ContDiff ℝ ∞ fun z : parameterSpace (differing v u) × ℝ => (z.1.1, z.2) :=
      ((parameterSpace (differing v u)).subtypeL.contDiff.comp contDiff_fst).prodMk contDiff_snd
    have h2 := contDiff_vertexFactor (T := R) (v := v) (s := s) (u := u)
    have h3 := contDiff_collarSum (T := R) (v := v) (u := u) (hd s)
    exact differentiableAt_toFun S hYv hA hA' ((h2.comp h1).differentiable (by simp) (τ, t₀))
      ((h3.comp h1).differentiable (by simp) (τ, t₀))
  · filter_upwards [hQ'] with z ⟨t, ht, _⟩ y y'
    exact (congrArg _ (j.symm_apply_apply _)).trans ((ht y).trans ((ht y').symm.trans
      (congrArg _ (j.symm_apply_apply _).symm)))
  · have h1 := (continuous_snd.tendsto (pieceTimes h.le τ, t₀)).eventually hes.eventually_nhds
    filter_upwards [hQ', h1] with z ⟨t, ht, h2⟩ h1 a ha y
    have h3 : θ z.1 (j.symm (c (z.2, y))) = t := (congrArg _ (j.symm_apply_apply _)).trans (ht y)
    rw [h3]
    -- the slices of the connections
    set A := timeSlice (fun p => formMap 1 (U₁ p).symm (a (c p)) + b₁ p) z.2 with hA
    have h4 : S.bundle.IsConnection A := by
      obtain ⟨A', hA', h4⟩ := (hslab h1).exists_isConnection ha
      have h5 : A = timeSlice A' z.2 := funext fun y => by
        rw [hA, timeSlice, timeSlice, h4.self_of_nhds y]
      exact h5 ▸ hA'.isConnectionPath_timeSlice.isConnection z.2
    have h5 : S.isTurn.carry A = timeSlice
        ((fun y => formMap (B y) ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a (j y)) + b y) ∘ e) z.2 :=
      funext fun y => PiLp.ext fun i => by
        have h6 : B (e (z.2, y)) = 1 := heB _ (h1.self_of_nhds y)
        have h7 : (-headForm 3 ℍ[ℝ] (formMap 1 (S.turn y : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (S.form y))) i.succ =
            -S.turn y (S.form y i) := congrArg Neg.neg (formMap_one_apply _ _ _)
        have h8 (q) : (U₁ (z.2, y)).symm q = S.turn y ((U (e (z.2, y))).symm q) := rfl
        rw [S.isTurn.carry_apply, PiLp.add_apply, formMap_one_apply]
        simp only [hA, timeSlice, b₁, Function.comp_apply, h6, PiLp.add_apply, formMap_one_apply,
          h7, h8, map_add, map_neg, LinearIsometryEquiv.symm_apply_apply]
        rw [add_assoc, neg_add_cancel_comm]
        rfl
    have h6 := hYv (vertexFactor R v s u (lastPieces z.1.1, t))
      (collarSum R (collarTerm d s) v s u (lastPieces z.1.1, t)) A h4 y
    rw [h5] at h6
    have h7 := (hQ z.1 a ha (e (z.2, y))).symm.trans (h2 _ (hj.isConnection rfl ha) y)
    refine PiLp.ext fun i => ?_
    have h8 := congrArg (fun v : FormSpace => v i) h7
    simp only [formMap_one_apply, LinearIsometryEquiv.symm_apply_eq] at h8
    refine h8.trans (Eq.trans ?_ (formMap_one_apply _ _ _).symm)
    refine congrArg (U (e (z.2, y))) ?_
    clear h8
    induction i using Fin.cases with
    | zero => exact (map_zero (S.turn y).symm).symm
    | succ i =>
      refine (congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i) h6).trans ?_
      exact formMap_one_apply (S.turn y).symm _ i

end FurtherProofs.SingularCube
