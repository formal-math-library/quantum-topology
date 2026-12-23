/-
Cylinders over links in two orthogonal great circles.
-/
import Canon.Lemmas.Lasagna.DiagramReindex
import Canon.Lemmas.Lasagna.SupportedIsotopy
import Canon.Lemmas.Lasagna.Twist.Base.Cylinder
import Canon.Lemmas.Lasagna.Twist.Base.PlaneTurn
import Canon.Lemmas.Lasagna.Twist.Turn
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Cylinders over links in two orthogonal great circles

Over such a link the tangent planes of a cylinder are the two coordinate planes, so a framing has
a code: at each point its part in the other plane.  Two framings whose codes differ by the
exponential of a function vanishing at both ends are isotopic rel boundary, and a diffeomorphism
of the shell fixed on both spheres that keeps the cylinder moves a radial cylinder to one that
also acts by the identity.

## Main results

* `Lasagna.SphereLink.exists_cone_log`: the logarithm of a function on a cone.
* `Lasagna.Diagram.isIsotopicRel_of_flatCode`: framings with homotopic codes.
* `Lasagna.Theory.exists_pushed_cylinder`: the moved radial cylinder acts by the identity.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Metric Set Bundle Filter Module

noncomputable section

namespace Lasagna

universe v w

open TurnedPlane

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The points of a surface of `ℝ⁴` are a closed set that contains its boundary. -/
theorem Surface.isClosed_carrier_and_boundary_subset (S : Surface (𝓡 4) E4) :
    IsClosed S.carrier ∧ S.boundary ⊆ S.carrier := by
  obtain ⟨X, _, _, _, _, _, oX, i, ν, hi, -, -, -, -, -, hc, hb, -, -⟩ := S.exists_parametrization'
  rw [hc, hb]
  exact ⟨(isCompact_range hi.continuous).isClosed, image_subset_range _ _⟩

namespace SphereLink

variable {K : SphereLink} {r : ℝ}

/-- **The logarithm on a cone.**  A continuous function without zeros on the segments over a link
which is `1` at both ends has a continuous logarithm which is `0` at the outer ends and a
continuous multiple of `2πi` at the inner ends. -/
theorem exists_cone_log (h0 : 0 < r) (h1 : r < 1) {q : E4 → ℂ} (hq : ContinuousOn q (K.cone r))
    (hne : ∀ x ∈ K.cone r, q x ≠ 0) (hout : ∀ p ∈ K.carrier, q (p : E4) = 1)
    (hin : ∀ p ∈ K.carrier, q (r • (p : E4)) = 1) :
    ∃ (n : K.carrier → ℤ) (ℓ : E4 → ℂ), Continuous n ∧ ContinuousOn ℓ (K.cone r) ∧
      (∀ x ∈ K.cone r, Complex.exp (ℓ x) = q x) ∧
      ∀ p : K.carrier, ℓ ((p : sphere (0 : E4) 1) : E4) = 0 ∧
        ℓ (r • ((p : sphere (0 : E4) 1) : E4)) = n p * (2 * Real.pi * Complex.I) := by
  obtain ⟨θ, hθc, hθ0, hθ⟩ := K.exists_angle_cone h0 h1 hq hne hout
  let ℓ : E4 → ℂ := fun x => (Real.log ‖q x‖ : ℂ) + (θ x : ℂ) * Complex.I
  have hℓexp : ∀ x ∈ K.cone r, Complex.exp (ℓ x) = q x := fun x hx => by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 (hne x hx))]
    apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hθ x hx]
  have hmem : ∀ p ∈ K.carrier, r • (p : E4) ∈ K.cone r := fun p hp =>
    ⟨p, hp, r, ⟨le_rfl, h1.le⟩, rfl⟩
  have hℓin : ∀ p : K.carrier, ℓ (r • ((p : sphere (0 : E4) 1) : E4)) =
      θ (r • ((p : sphere (0 : E4) 1) : E4)) * Complex.I := fun p => by simp [ℓ, hin p.1 p.2]
  have hint : ∀ p : K.carrier, ∃ n : ℤ,
      θ (r • ((p : sphere (0 : E4) 1) : E4)) = n * (2 * Real.pi) := fun p => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1
      ((hℓexp _ (hmem p.1 p.2)).trans (hin p.1 p.2))
    exact ⟨n, by simpa [hℓin] using congrArg Complex.im hn⟩
  choose n hn using hint
  refine ⟨n, ℓ, ?_, ?_, hℓexp, fun p => ⟨by simp [ℓ, hθ0 p.1 p.2, hout p.1 p.2], ?_⟩⟩
  · rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff,
      show ((Int.cast : ℤ → ℝ) ∘ n) = fun p : K.carrier =>
        θ (r • ((p : sphere (0 : E4) 1) : E4)) / (2 * Real.pi) from
          funext fun p => by simp [hn p]]
    exact (hθc.comp_continuous (f := fun p : K.carrier => r • ((p : sphere (0 : E4) 1) : E4))
      (by fun_prop) fun p => hmem p.1 p.2).div_const _
  · exact (Complex.continuous_ofReal.comp_continuousOn
      (hq.norm.log fun x hx => norm_ne_zero_iff.2 (hne x hx))).add
        ((Complex.continuous_ofReal.comp_continuousOn hθc).mul continuousOn_const)
  · rw [hℓin p, hn]
    push_cast
    ring

/-- A link in the two great circles. -/
def IsFlat (K : SphereLink) : Prop :=
  ∀ p ∈ K.carrier, ((p : E4) 2 = 0 ∧ (p : E4) 3 = 0) ∨ ((p : E4) 0 = 0 ∧ (p : E4) 1 = 0)

theorem IsFlat.mem_cone (hK : K.IsFlat) (h0 : 0 < r) {x : E4} (hx : x ∈ K.cone r) :
    x ≠ 0 ∧ r ≤ ‖x‖ ∧ ((x 2 = 0 ∧ x 3 = 0) ∨ (x 0 = 0 ∧ x 1 = 0)) := by
  obtain ⟨p, hp, t, ht, rfl⟩ := hx
  have hn : ‖t • (p : E4)‖ = t := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (h0.le.trans ht.1)]
  refine ⟨norm_ne_zero_iff.1 (by rw [hn]; exact (h0.trans_le ht.1).ne'), by rw [hn]; exact ht.1,
    ?_⟩
  rcases hK p hp with h | h
  · exact .inl ⟨by simp [h.1], by simp [h.2]⟩
  · exact .inr ⟨by simp [h.1], by simp [h.2]⟩

/-- A point of the sphere is not in both planes. -/
theorem not_both_planes {p : E4} (hp : p ≠ 0) (h : p 2 = 0 ∧ p 3 = 0) :
    ¬(p 0 = 0 ∧ p 1 = 0) := fun h' => hp <| by
  ext i
  fin_cases i <;> simp [h.1, h.2, h'.1, h'.2]

/-- The directions of a flat link lie in the plane of their circle. -/
theorem IsFlat.sphereVec_mem (hK : K.IsFlat)
    {v : TangentBundle (𝓡 3) (sphere (0 : E4) 1)} (hv : v ∈ K.tangents) :
    (((v.proj : E4) 2 = 0 ∧ (v.proj : E4) 3 = 0) → sphereVec v 2 = 0 ∧ sphereVec v 3 = 0) ∧
      (((v.proj : E4) 0 = 0 ∧ (v.proj : E4) 1 = 0) → sphereVec v 0 = 0 ∧ sphereVec v 1 = 0) := by
  obtain ⟨c, θ, hc, hd, hmem, -, -⟩ := SphereLink.exists_curve_of_mem_tangents hv
  have hne : (v.proj : E4) ≠ 0 := ne_zero_of_mem_unit_sphere _
  have hcoord : ∀ i : Fin 4, (∀ᶠ s in 𝓝 θ, c s i = 0) → sphereVec v i = 0 := fun i hi => by
    have h : HasDerivAt (fun s => c s i) (sphereVec v i) θ :=
      ((EuclideanSpace.proj i : E4 →L[ℝ] ℝ).hasFDerivAt (x := c θ)).comp_hasDerivAt θ hd
    exact (h.congr_of_eventuallyEq (hi.mono fun s hs => hs.symm)).unique (hasDerivAt_const θ 0)
  have hnear : ∀ i j k l : Fin 4, ¬((v.proj : E4) i = 0 ∧ (v.proj : E4) j = 0) →
      (∀ p ∈ K.carrier, ((p : E4) k = 0 ∧ (p : E4) l = 0) ∨ ((p : E4) i = 0 ∧ (p : E4) j = 0)) →
      sphereVec v k = 0 ∧ sphereVec v l = 0 := by
    intro i j k l hij hflat
    have hcl : IsClosed {x : E4 | x i = 0 ∧ x j = 0} :=
      (isClosed_eq (PiLp.continuous_apply 2 _ i) continuous_const).inter
        (isClosed_eq (PiLp.continuous_apply 2 _ j) continuous_const)
    have hev : ∀ᶠ s in 𝓝 θ, c s k = 0 ∧ c s l = 0 := by
      filter_upwards [hd.continuousAt.preimage_mem_nhds
        (hcl.isOpen_compl.mem_nhds (by rw [hc]; exact hij))] with s hs
      obtain ⟨p, hp, e⟩ := hmem s
      rw [← e]
      exact (hflat p hp).resolve_right fun h => hs (by rw [← e]; exact h)
    exact ⟨hcoord k (hev.mono fun s h => h.1), hcoord l (hev.mono fun s h => h.2)⟩
  exact ⟨fun h => hnear 0 1 2 3 (not_both_planes hne h) hK,
    fun h => hnear 2 3 0 1 (fun h' => not_both_planes hne h' h) fun p hp => (hK p hp).symm⟩

/-- The vectors of a plane of a unit vector and an orthogonal nonzero vector of it. -/
theorem exists_combination {P U Z : E4} (hP : ‖P‖ = 1) (hPU : ⟪P, U⟫ = 0) (hU : U ≠ 0)
    (hP2 : P 2 = 0 ∧ P 3 = 0) (hU2 : U 2 = 0 ∧ U 3 = 0) (hZ : Z 2 = 0 ∧ Z 3 = 0) :
    ∃ a b : ℝ, a • P + b • U = Z := by
  have hP' : P 0 ^ 2 + P 1 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq P
    rw [Fin.sum_univ_four, hP] at h
    simpa [hP2.1, hP2.2] using h.symm
  have hPU' : P 0 * U 0 + P 1 * U 1 = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_four, hP2.1, hP2.2, mul_comm] using hPU
  have hD : P 0 * U 1 - P 1 * U 0 ≠ 0 := fun h => by
    have hsq : U 0 ^ 2 + U 1 ^ 2 = 0 := by
      linear_combination (-(U 0 ^ 2 + U 1 ^ 2)) * hP' + (P 0 * U 0 + P 1 * U 1) * hPU' +
        (P 0 * U 1 - P 1 * U 0) * h
    refine hU ?_
    ext i
    fin_cases i <;> simp [hU2.1, hU2.2] <;> nlinarith [sq_nonneg (U 0), sq_nonneg (U 1)]
  refine ⟨(Z 0 * U 1 - Z 1 * U 0) / (P 0 * U 1 - P 1 * U 0),
    (P 0 * Z 1 - P 1 * Z 0) / (P 0 * U 1 - P 1 * U 0), smul_right_injective E4 hD ?_⟩
  simp only [smul_add, smul_smul, mul_div_cancel₀ _ hD]
  ext i
  fin_cases i <;> simp [hP2.1, hP2.2, hU2.1, hU2.2, hZ.1, hZ.2] <;> ring

/-- The tangent planes of a cylinder over a flat link are the planes of the circles, so a
transverse field has a code without zeros. -/
theorem IsFlat.flatCode_ne_zero (hK : K.IsFlat) (h0 : 0 < r) {S : Surface (𝓡 4) E4}
    (hS : S.frames = K.coneFrames r) {n : E4 → E4}
    (hn : ∀ q ∈ S.frames, n q.1.proj ∉ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4))
    {x : E4} (hx : x ∈ K.cone r) : flatCode x (n x) ≠ 0 := by
  intro hz
  obtain ⟨p, hp, t, ht, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := id hp
  have hq : ((⟨t • (v.proj : E4), (v.proj : E4)⟩ : TangentBundle (𝓡 4) E4),
      (⟨t • (v.proj : E4), sphereVec v⟩ : TangentBundle (𝓡 4) E4)) ∈ S.frames :=
    hS ▸ ⟨v, hv, t, ht, 1, 0, 0, 1, by norm_num, by simp⟩
  refine hn _ hq (Submodule.mem_span_pair.2 ?_)
  obtain ⟨c, θ, -, -, -, hPU, hU⟩ := SphereLink.exists_curve_of_mem_tangents hv
  have hP : ‖(v.proj : E4)‖ = 1 := norm_eq_of_mem_sphere _
  have ht0 : t ≠ 0 := (h0.trans_le ht.1).ne'
  have hzero : ∀ w : E4, code w = 0 → w 2 = 0 ∧ w 3 = 0 := fun w h =>
    ⟨congrArg Complex.re h, congrArg Complex.im h⟩
  rcases hK _ hp with h | h
  · rw [flatCode, if_pos ⟨by simp [h.1], by simp [h.2]⟩] at hz
    exact exists_combination hP hPU hU h ((hK.sphereVec_mem hv).1 h) (hzero _ hz)
  · rw [flatCode, if_neg fun h' => not_both_planes (ne_zero_of_mem_unit_sphere v.proj)
      ⟨by simpa [ht0] using h'.1, by simpa [ht0] using h'.2⟩ h] at hz
    obtain ⟨hU0, hU1⟩ := (hK.sphereVec_mem hv).2 h
    obtain ⟨a, b, e⟩ := exists_combination (P := swap (v.proj : E4)) (U := swap (sphereVec v))
      (by rw [norm_swap, hP]) (by rw [inner_swap, hPU])
      (fun e => hU (by rw [← swap_swap (sphereVec v), e, map_zero]))
      ⟨(swap_apply _).2.2.1.trans h.1, (swap_apply _).2.2.2.trans h.2⟩
      ⟨(swap_apply _).2.2.1.trans hU0, (swap_apply _).2.2.2.trans hU1⟩ (hzero _ hz)
    refine ⟨a, b, ?_⟩
    have e' := congrArg swap e
    rw [map_add, map_smul, map_smul, swap_swap, swap_swap, swap_swap] at e'
    exact e'

/-- A function of the point and of its part in one of the planes is continuous on a cone over a
flat link. -/
theorem IsFlat.continuousOn_ite (hK : K.IsFlat) (h0 : 0 < r)
    {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y] {f g : X → Y}
    {pr : X → E4} {s : Set X} (hpr : Continuous pr) (hs : IsClosed s) (hsub : MapsTo pr s (K.cone r))
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (open scoped Classical in
      fun z => if pr z 2 = 0 ∧ pr z 3 = 0 then f z else g z) s := by
  classical
  have hpl : ∀ i j : Fin 4, IsClosed {z | pr z i = 0 ∧ pr z j = 0} := fun i j =>
    (isClosed_eq ((PiLp.continuous_apply 2 _ i).comp hpr) continuous_const).inter
      (isClosed_eq ((PiLp.continuous_apply 2 _ j).comp hpr) continuous_const)
  have hunion : s = s ∩ {z | pr z 2 = 0 ∧ pr z 3 = 0} ∪ s ∩ {z | pr z 0 = 0 ∧ pr z 1 = 0} := by
    rw [← inter_union_distrib_left]
    exact (inter_eq_left.2 fun z hz => (hK.mem_cone h0 (hsub hz)).2.2).symm
  rw [hunion]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (hs.inter (hpl 2 3)) (hs.inter (hpl 0 1))
  · exact (hf.mono inter_subset_left).congr fun z hz => if_pos hz.2
  · exact (hg.mono inter_subset_left).congr fun z hz => if_neg fun h =>
      not_both_planes (hK.mem_cone h0 (hsub hz.1)).1 h hz.2

end SphereLink

namespace Diagram

variable {K : SphereLink} {r : ℝ}

/-- **Framings with homotopic codes.**  Two cylinders of one radius over a flat link whose codes
differ by the exponential of a function vanishing at both ends are isotopic rel boundary. -/
theorem isIsotopicRel_of_flatCode (hK : K.IsFlat) (h0 : 0 < r)
    (E E' : Diagram (fun _ : Unit => K) K)
    (hball : ∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = r • p)
    (hball' : ∀ p ∈ closedBall (0 : E4) 1, (E'.ball ()).toFun p = r • p)
    (hc : E.surface.carrier = K.cone r) (hc' : E'.surface.carrier = K.cone r)
    (hf : E.surface.frames = K.coneFrames r) (hf' : E'.surface.frames = K.coneFrames r)
    {n n' : E4 → E4} (hnc : ContinuousOn n (K.cone r)) (hn'c : ContinuousOn n' (K.cone r))
    (hn : E.surface.normal =
      (fun x => (⟨x, n x⟩ : TangentBundle (𝓡 4) E4)) '' E.surface.carrier)
    (hn' : E'.surface.normal =
      (fun x => (⟨x, n' x⟩ : TangentBundle (𝓡 4) E4)) '' E'.surface.carrier)
    (hn't : ∀ q ∈ E'.surface.frames,
      n' q.1.proj ∉ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4))
    {ℓ : E4 → ℂ} (hℓc : ContinuousOn ℓ (K.cone r))
    (hℓ : ∀ x ∈ K.cone r, flatCode x (n x) = flatCode x (n' x) * Complex.exp (ℓ x))
    (hℓb : ∀ p ∈ K.carrier, ℓ (p : E4) = 0 ∧ ℓ (r • (p : E4)) = 0) : E.IsIsotopicRel E' := by
  classical
  have hcl : IsClosed (K.cone r) := hc ▸ E.surface.isClosed_carrier_and_boundary_subset.1
  have hne := fun x hx => hK.flatCode_ne_zero (n := n') (S := E'.surface) h0 hf' hn't (x := x) hx
  let W : ℝ → E4 → ℂ := fun s x => flatCode x (n' x) * Complex.exp ((1 - s : ℝ) * ℓ x)
  let U : ℝ → E4 → E4 := fun s x => (1 - s) • n x + s • n' x
  let V : ℝ → E4 → E4 := fun s x =>
    U s x - flatDecode x (flatCode x (U s x)) + flatDecode x (W s x)
  have hV0 : ∀ x ∈ K.cone r, V 0 x = n x := fun x hx => by
    simp [V, U, W, ← hℓ x hx]
  have hV1 : ∀ x, V 1 x = n' x := fun x => by simp [V, U, W]
  refine E.isIsotopicRel_of_fields E'
    (fun _ p hp => (hball p hp).trans (hball' p hp).symm) (hc.trans hc'.symm)
    (hf.trans hf'.symm) V ?_ ?_ ?_ ?_ ?_
  · rw [hc]
    have hlift : ∀ {X : Type} [TopologicalSpace X] {u : E4 → X}, ContinuousOn u (K.cone r) →
        ContinuousOn (fun sx : ℝ × E4 => u sx.2) (Icc (0 : ℝ) 1 ×ˢ K.cone r) := fun hu =>
      hu.comp continuous_snd.continuousOn fun sx hsx => hsx.2
    have hfst : ContinuousOn (fun sx : ℝ × E4 => sx.1) (Icc (0 : ℝ) 1 ×ˢ K.cone r) :=
      continuous_fst.continuousOn
    have hsc : IsClosed (Icc (0 : ℝ) 1 ×ˢ K.cone r) := isClosed_Icc.prod hcl
    have hite : ∀ {Y : Type} [TopologicalSpace Y] {f g : ℝ × E4 → Y},
        ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ K.cone r) → ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ K.cone r) →
        ContinuousOn (fun sx : ℝ × E4 => if sx.2 2 = 0 ∧ sx.2 3 = 0 then f sx else g sx)
          (Icc (0 : ℝ) 1 ×ˢ K.cone r) := fun hf hg =>
      hK.continuousOn_ite h0 continuous_snd hsc (fun sx hsx => hsx.2) hf hg
    have hcode : ∀ {u : ℝ × E4 → E4}, ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ K.cone r) →
        ContinuousOn (fun sx => flatCode sx.2 (u sx)) (Icc (0 : ℝ) 1 ×ˢ K.cone r) := fun hu =>
      hite (continuous_code.comp_continuousOn hu)
        ((continuous_code.comp swap.continuous).comp_continuousOn hu)
    have hdec : ∀ {u : ℝ × E4 → ℂ}, ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ K.cone r) →
        ContinuousOn (fun sx => flatDecode sx.2 (u sx)) (Icc (0 : ℝ) 1 ×ˢ K.cone r) := fun hu =>
      hite (continuous_decode.comp_continuousOn hu)
        ((swap.continuous.comp continuous_decode).comp_continuousOn hu)
    have hU : ContinuousOn (fun sx : ℝ × E4 => U sx.1 sx.2) (Icc (0 : ℝ) 1 ×ˢ K.cone r) :=
      ((continuousOn_const.sub hfst).smul (hlift hnc)).add (hfst.smul (hlift hn'c))
    have hW : ContinuousOn (fun sx : ℝ × E4 => W sx.1 sx.2) (Icc (0 : ℝ) 1 ×ˢ K.cone r) :=
      (hcode (hlift hn'c)).mul (Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub hfst)).mul
          (hlift hℓc)))
    exact (hU.sub (hdec (hcode hU))).add (hdec hW)
  · rw [hn, hc]
    exact image_congr fun x hx => by rw [hV0 x hx]
  · rw [hn']
    exact image_congr fun x _ => by rw [hV1 x]
  · intro s _ q hq hmem
    have hx : q.1.proj ∈ K.cone r := hc ▸ (E.surface.proj_mem_carrier_of_mem_frames hq).1
    refine mul_ne_zero (hne _ hx) (Complex.exp_ne_zero ((1 - s : ℝ) * ℓ q.1.proj)) ?_
    refine (flatCode_sub_flatDecode q.1.proj (U s q.1.proj) (W s q.1.proj)).symm.trans ?_
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hmem
    rw [hf] at hq
    obtain ⟨v, hv, t, ht, α, β, γ, δ, -, rfl⟩ := hq
    refine (congrArg (flatCode (t • (v.proj : E4))) hab.symm).trans ?_
    show flatCode (t • (v.proj : E4)) (a • (α • (v.proj : E4) + β • sphereVec v) +
      b • (γ • (v.proj : E4) + δ • sphereVec v)) = 0
    have ht0 : t ≠ 0 := (h0.trans_le ht.1).ne'
    have hp : v.proj ∈ K.carrier := mem_image_of_mem _ hv
    rcases hK _ hp with h | h
    · obtain ⟨u2, u3⟩ := (hK.sphereVec_mem hv).1 h
      rw [flatCode, if_pos ⟨by simp [h.1], by simp [h.2]⟩]
      apply Complex.ext <;> simp [code, h.1, h.2, u2, u3]
    · obtain ⟨u0, u1⟩ := (hK.sphereVec_mem hv).2 h
      rw [flatCode, if_neg fun h' => SphereLink.not_both_planes (ne_zero_of_mem_unit_sphere v.proj)
        ⟨by simpa [ht0] using h'.1, by simpa [ht0] using h'.2⟩ h]
      apply Complex.ext <;> simp [code, swap_apply, h.1, h.2, u0, u1]
  · intro s _ x hx
    have hsph : (E.ball ()).sphereMap = (E'.ball ()).sphereMap := funext fun p =>
      (hball _ (sphere_subset_closedBall p.2)).trans (hball' _ (sphere_subset_closedBall p.2)).symm
    have e := E.vectorField_eq_of_mem_boundary E' hsph hn hn' hx
    have hℓx : ℓ x = 0 := by
      rw [E.boundary_eq'] at hx
      rcases hx with ⟨p, hp, rfl⟩ | hx
      · exact (hℓb p hp).1
      · obtain ⟨⟨⟩, p, hp, rfl⟩ := mem_iUnion.1 hx
        rw [show (E.ball ()).sphereMap p = r • (p : E4) from hball _ (sphere_subset_closedBall p.2)]
        exact (hℓb p hp).2
    simp [V, U, W, e, hℓx, ← add_smul]

end Diagram

namespace Theory

variable {R : Type w} [CommRing R] {N : ℕ} {K : SphereLink} {r : ℝ}

/-- **The moved radial cylinder.**  A positive diffeomorphism that fixes both spheres and what
lies beyond them and keeps the cone carries the radial cylinder to one that acts by the
identity. -/
theorem exists_pushed_cylinder (A : Theory.{v} R N) (h0 : 0 < r) (h1 : r < 1)
    {E0 : Diagram (fun _ : Unit => K) K} (hE0 : E0.IsRadial)
    (hb0 : ∀ p ∈ closedBall (0 : E4) 1, (E0.ball ()).toFun p = r • p)
    (hc0 : E0.surface.carrier = K.cone r) (f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4)
    (hf : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f)
    (hfix : ∀ x, ‖x‖ ≤ r ∨ 1 ≤ ‖x‖ → f x = x) (hcone : f '' K.cone r = K.cone r) :
    ∃ E1 : Diagram (fun _ : Unit => K) K,
      (∀ p ∈ closedBall (0 : E4) 1, (E1.ball ()).toFun p = r • p) ∧
      E1.surface.carrier = K.cone r ∧
      E1.surface.normal = tangentMap (𝓡 4) (𝓡 4) f '' E0.surface.normal ∧
      ∀ (p : ℤ × ℤ) (x : A.space K p),
        DirectSum.of (fun q => A.space K q) (E1.surface.degree N fun _ => p)
            (A.evaluate E1 (fun _ => p) fun _ => x) =
          DirectSum.of (fun q => A.space K q) p x := by
  have hd : ∀ x, ‖x‖ ≤ r ∨ 1 ≤ ‖x‖ → ∀ u, fderiv ℝ f x u = u := by
    intro x hx u
    have hdiff := (mdifferentiableAt_iff_differentiableAt.1
      (f.mdifferentiable (by simp) x)).hasFDerivAt
    suffices h : ∃ s : Set E4, (∀ y ∈ s, f y = y) ∧ x ∈ s ∧ UniqueDiffWithinAt ℝ s x by
      obtain ⟨s, hs, hxs, hu⟩ := h
      have e := hu.eq hdiff.hasFDerivWithinAt
        ((hasFDerivWithinAt_id x s).congr hs (hs x hxs))
      rw [e]
      rfl
    rcases hx with hx | hx
    · exact ⟨closedBall 0 r, fun y hy => hfix y (.inl (mem_closedBall_zero_iff.1 hy)),
        mem_closedBall_zero_iff.2 hx, uniqueDiffOn_convex (convex_closedBall _ _)
          ⟨0, ball_subset_interior_closedBall (mem_ball_self h0)⟩ x
            (mem_closedBall_zero_iff.2 hx)⟩
    · refine ⟨{y | 1 ≤ ‖y‖}, fun y hy => hfix y (.inr hy), hx, ?_⟩
      refine (uniqueDiffOn_convex (s := {y : E4 | 1 * ‖x‖ ≤ ⟪x, y⟫}) ?_ ⟨(2 : ℝ) • x, ?_⟩ x ?_).mono
        fun y hy => ?_
      · exact convex_halfSpace_ge ⟨fun a b => inner_add_right x a b,
          fun c a => real_inner_smul_right x a c⟩ _
      · have ho : IsOpen {y : E4 | 1 * ‖x‖ < ⟪x, y⟫} :=
          isOpen_lt continuous_const (continuous_const.inner continuous_id)
        refine interior_maximal (t := {y : E4 | 1 * ‖x‖ < ⟪x, y⟫})
          (ofPred_subset_ofPred.2 fun _ hy => hy.le) ho ?_
        show 1 * ‖x‖ < ⟪x, (2 : ℝ) • x⟫
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        nlinarith
      · show 1 * ‖x‖ ≤ ⟪x, x⟫
        rw [real_inner_self_eq_norm_sq]
        nlinarith
      · show 1 ≤ ‖y‖
        have h := real_inner_le_norm x y
        have hy' : 1 * ‖x‖ ≤ ⟪x, y⟫ := hy
        nlinarith
  have htm : ∀ (x : E4), ‖x‖ ≤ r ∨ 1 ≤ ‖x‖ → ∀ u : E4,
      tangentMap (𝓡 4) (𝓡 4) f ⟨x, u⟩ = ⟨x, u⟩ := fun x hx u => by
    rw [tangentMap_euclidean_apply]
    exact TotalSpace.ext (hfix x hx) (heq_of_eq (hd x hx u))
  have hbs : (E0.ball ()).sphereMap = fun q : sphere (0 : E4) 1 => r • (q : E4) :=
    funext fun q => hb0 q (sphere_subset_closedBall q.2)
  have hrn : ∀ q : sphere (0 : E4) 1, ‖r • (q : E4)‖ ≤ r := fun q => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg h0.le]
  have hsf : ∀ (φ : Ball (Manifold.Orientation.euclidean 4)) (L : SphereLink),
      (∀ q : sphere (0 : E4) 1, ‖φ.sphereMap q‖ ≤ r ∨ 1 ≤ ‖φ.sphereMap q‖) →
      E0.surface.Crosses φ L → (E0.surface.push f).Crosses φ L := by
    intro φ L hφ h
    refine ⟨?_, fun v hv => ?_, ?_⟩
    · show f '' E0.surface.carrier ∩ _ = _
      rw [hc0, hcone, ← hc0]
      exact h.1
    · obtain ⟨a, ha, hq⟩ := h.2.1 v hv
      refine ⟨a, ha, _, hq, Prod.ext (htm _ ?_ _) (htm _ ?_ _)⟩
      · exact hφ v.proj
      · exact hφ v.proj
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨_, h.2.2 (mem_image_of_mem _ hv), htm _ (hφ v.proj) _⟩
  have hbd : f '' E0.surface.boundary = E0.surface.boundary := by
    refine (image_congr fun x hx => ?_).trans (image_id _)
    rw [E0.boundary_eq'] at hx
    rcases hx with ⟨p, -, rfl⟩ | hx
    · exact hfix _ (.inr (norm_eq_of_mem_sphere p).ge)
    · obtain ⟨⟨⟩, p, -, rfl⟩ := mem_iUnion.1 hx
      rw [hbs]
      exact hfix _ (.inl (hrn p))
  let E1 : Diagram (fun _ : Unit => K) K :=
    { ball := E0.ball
      surface := E0.surface.push f
      disjoint' := E0.disjoint'
      inter_image' := fun i => by
        show f '' E0.surface.carrier ∩ _ = _
        rw [hc0, hcone, ← hc0]
        exact E0.inter_image' i
      crosses' := fun i => hsf _ _ (fun q => .inl (by
        show ‖(E0.ball ()).sphereMap q‖ ≤ r
        rw [hbs]
        exact hrn q)) (E0.crosses' i)
      image_subset' := E0.image_subset'
      carrier_subset' := by
        show f '' E0.surface.carrier ⊆ _
        rw [hc0, hcone, ← hc0]
        exact E0.carrier_subset'
      crosses_standard' := hsf _ _ (fun q => .inr (norm_eq_of_mem_sphere q).ge)
        E0.crosses_standard'
      boundary_eq' := hbd.trans E0.boundary_eq' }
  have hfball : ∀ x ∈ (E0.ball ()).image, f x = x := by
    rintro _ ⟨p, hp, rfl⟩
    refine hfix _ (.inl ?_)
    rw [hb0 p hp, norm_smul, Real.norm_of_nonneg h0.le]
    exact mul_le_of_le_one_right h0.le (mem_closedBall_zero_iff.1 hp)
  have hball : f '' closedBall 0 1 = closedBall 0 1 := by
    refine Subset.antisymm (image_subset_iff.2 fun x hx => ?_) fun x hx => ?_
    · rw [mem_preimage, mem_closedBall_zero_iff]
      by_contra! h
      have e : f x = x := f.injective (hfix _ (.inr h.le))
      rw [e] at h
      exact not_lt.2 (mem_closedBall_zero_iff.1 hx) h
    · refine ⟨f.symm x, ?_, f.apply_symm_apply x⟩
      rw [mem_closedBall_zero_iff]
      by_contra! h
      have e := hfix _ (.inr h.le)
      rw [f.apply_symm_apply] at e
      rw [← e] at h
      exact not_lt.2 (mem_closedBall_zero_iff.1 hx) h
  have hG : IsCarriedTo f (Equiv.refl Unit) (fun _ => Diffeomorph.refl (𝓡 3) _ ∞) E0.ball
      (fun _ : Unit => K) E0.surface E1.ball (fun _ : Unit => K) E1.surface :=
    ⟨rfl, rfl, rfl, fun i => (image_congr hfball).trans (image_id _),
      fun i p => hfball _ ⟨p, sphere_subset_closedBall p.2, rfl⟩,
      fun _ => Manifold.Orientation.preserves_diffeomorph_refl _, fun _ => K.isMappedTo_refl⟩
  refine ⟨E1, hb0, (congrArg (f '' ·) hc0).trans hcone, rfl, fun d z => ?_⟩
  have hnat := A.of_evaluate_eq_of_isCarriedTo E0 E1 hG hf hball
    (fun p hp => hfix p (.inr (mem_sphere_zero_iff_norm.1 hp).ge))
    (d := fun _ => d) (d' := fun _ => d) (v := fun _ => z) (v' := fun _ => z)
    fun _ => congrArg _ (A.transport_refl' _ _ _ _ _).symm
  rwa [koszulSign_of_subsingleton, Units.val_one, one_smul, A.evaluate_radial' E0 hE0 d z] at hnat

end Theory

end Lasagna

end
