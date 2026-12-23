import Canon.Lemmas.Analysis.FaceExtension
import Canon.Lemmas.Analysis.ParametricInverse
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.ProperFamilies
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.RegionMaps
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.RegionShape
import Canon.Lemmas.HigherFusion.Ribbon.Links.Families
import Mathlib.Topology.Instances.Sign

/-!
# Coordinates for link maps

Near a point at which a link map of regions is a fibre bundle over the wall, the surface that
decides on which side of the wall the image lies, and the first two coordinates of the image, are
coordinates of the source, smoothly over the open faces of the cube.  The points over the wall are
then given by the sign of the first of them, and the fibres are curves or points.

## Main results

* `HigherFusion.FramedFamily.exists_isProductAt`: families of curves that are given by their
  coordinates are products near every point.
* `HigherFusion.Region.exists_coordinates_of_isClean`: the coordinates near a point.
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)

/-- Near each of its points a set of real numbers that is given by their signs is all of the line,
a half-line or zero. -/
theorem exists_eventually_sign_mem_iff {S : Set SignType} {t : ℝ} (h : SignType.sign t ∈ S) :
    ∃ s ∈ ({univ, Ici 0, Iic 0, {0}} : Set (Set ℝ)), ∀ᶠ r in 𝓝 t, SignType.sign r ∈ S ↔ r ∈ s := by
  by_cases ht : t = 0
  · rw [ht, sign_zero] at h
    have key {s : Set ℝ} (h0 : (0 : ℝ) ∈ s) (hp : ∀ r > 0, 1 ∈ S ↔ r ∈ s)
        (hn : ∀ r < 0, -1 ∈ S ↔ r ∈ s) (r : ℝ) : SignType.sign r ∈ S ↔ r ∈ s := by
      rcases lt_trichotomy r 0 with hr | rfl | hr
      · rw [sign_neg hr, hn r hr]
      · exact iff_of_true (sign_zero (α := ℝ) ▸ h) h0
      · rw [sign_pos hr, hp r hr]
    by_cases hp : 1 ∈ S <;> by_cases hn : -1 ∈ S
    · exact ⟨univ, by simp, .of_forall (key trivial (by simp [hp]) (by simp [hn]))⟩
    · exact ⟨Ici 0, by simp, .of_forall (key self_mem_Ici (fun r hr => by simp [hp, hr.le])
        fun r hr => by simp [hn, hr])⟩
    · exact ⟨Iic 0, by simp, .of_forall (key self_mem_Iic (fun r hr => by simp [hp, hr])
        fun r hr => by simp [hn, hr.le])⟩
    · exact ⟨{0}, by simp, .of_forall (key rfl (fun r hr => by simp [hp, hr.ne'])
        fun r hr => by simp [hn, hr.ne])⟩
  · refine ⟨univ, by simp, ?_⟩
    filter_upwards [(continuousAt_sign_of_ne_zero ht).eventually
      ((isOpen_discrete S).mem_nhds h)] with r hr
    exact iff_of_true hr (mem_univ _)

variable {P : ParameterSpace} {i j : ℕ}

/-- Near a point at which the derivative of `Φ` in the position is invertible, the points with given
first two coordinates are a curve, and the third coordinate is a coordinate of it. -/
theorem FramedFamily.exists_isProductAt {M T : Set (((cube 3).prod (P.prod (cube j))).Points 3)}
    {F : ((cube 3).prod (P.prod (cube j))).Points 3 → Matrix (Fin 3) (Fin 3) ℝ}
    {B : Set ((cube 3).prod (P.prod (cube j))).Point}
    {w : ((cube 3).prod (P.prod (cube j))).Points 3} (hw : w ∈ M) (hwB : w.2 ∈ B)
    {Φ : (Fin 3 → ℝ) × (Fin j → ℝ) → Fin 3 → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hb : Function.Bijective fun a => fderiv ℝ Φ (w.1, w.2.2.2) (a, 0)) (r : (Fin 3 → ℝ) →L[ℝ] ℝ)
    {S : Set SignType} {m : Set ℝ} (hm : m ⊆ {0})
    (hM : ∀ᶠ z in 𝓝 w, z.2 ∈ B → (z ∈ M ↔ (Φ (z.1, z.2.2.2) 0 = z.2.1 0 ∧
      Φ (z.1, z.2.2.2) 1 = z.2.1 1) ∧ SignType.sign (Φ (z.1, z.2.2.2) 2 - r z.2.1) ∈ S))
    (hT : ∀ᶠ z in 𝓝 w, z.2 ∈ B → z ∈ M → (z ∈ T ↔ Φ (z.1, z.2.2.2) 2 - r z.2.1 ∈ m)) :
    ∃ s s' φ κ, LineFamily.IsProductAt (vectors ⟨3, M, T, F⟩ B) (wallVectors ⟨3, M, T, F⟩ B)
      (((cube 3).prod (P.prod (cube j))).vec '' B) (.id ℝ ℝ)
        (((cube 3).prod (P.prod (cube j))).toVec w) s s' φ κ := by
  obtain ⟨κ, h1, h2, h3⟩ := exists_contDiffAt_inverse_fst (x := (w.1, w.2.2.2))
    (.of_forall fun v => hΦ.contDiffAt) hb
  have hwM := hM.self_of_nhds hwB |>.1 hw
  obtain ⟨s, hs, hsS⟩ := exists_eventually_sign_mem_iff hwM.2
  let φ : (Fin 3 → ℝ) × (Fin 3 → ℝ) × P.Vec × (Fin j → ℝ) → ℝ :=
    fun v => Φ (v.1, v.2.2.2) 2 - r v.2.1
  let u : ℝ × (Fin 3 → ℝ) × P.Vec × (Fin j → ℝ) → (Fin 3 → ℝ) × (Fin j → ℝ) := fun v =>
    (![v.2.1 0, v.2.1 1, v.1 + r v.2.1], v.2.2.2)
  have hu : ContDiff ℝ ∞ u := by
    refine ContDiff.prodMk (contDiff_pi.2 fun k => ?_) (by fun_prop)
    fin_cases k <;> simp <;> fun_prop
  have hφ : ContDiff ℝ ∞ φ := (contDiff_pi.1 (hΦ.comp (f := fun v : (Fin 3 → ℝ) × (Fin 3 → ℝ) ×
    P.Vec × (Fin j → ℝ) => (v.1, v.2.2.2)) (by fun_prop)) 2).sub (by fun_prop)
  let v₀ := ((cube 3).prod (P.prod (cube j))).toVec w
  have huw : u (φ v₀, v₀.2) = (Φ (w.1, w.2.2.2), w.2.2.2) := by
    refine Prod.ext (funext fun k => ?_) rfl
    fin_cases k
    exacts [hwM.1.1.symm, hwM.1.2.symm, sub_add_cancel _ _]
  have hut : Tendsto u (𝓝 (φ v₀, v₀.2)) (𝓝 (Φ (w.1, w.2.2.2), w.2.2.2)) :=
    huw ▸ hu.continuous.tendsto _
  have hv : Tendsto (fun z => φ (((cube 3).prod (P.prod (cube j))).toVec z)) (𝓝 w) (𝓝 (φ v₀)) :=
    (hφ.continuous.comp ParameterSpace.continuous_toVec).tendsto w
  have hφu := hut.comp (hv.prodMk_nhds
    (((cube 3).prod (P.prod (cube j))).continuous_vec.comp continuous_snd).continuousAt)
  have hc : Tendsto (fun z : ((cube 3).prod (P.prod (cube j))).Points 3 => (z.1, z.2.2.2)) (𝓝 w)
    (𝓝 (w.1, w.2.2.2)) := Continuous.tendsto (by fun_prop) w
  refine ⟨s, m, φ, κ ∘ u, isProductAt_vectors hs hm (.of_forall fun v => hφ.contDiffAt)
    ((hut.eventually h1).mono fun y hy => hy.comp y hu.contDiffAt) ?_ ?_ hT⟩
  · filter_upwards [hut.eventually h2] with y hy
    exact (congrArg (· - r y.2.1) (congrFun hy 2)).trans (add_sub_cancel_right y.1 _)
  · filter_upwards [hM, hφu.eventually h2, hc.eventually h3, hv.eventually hsS]
      with z h4 h5 h6 h7 hz
    refine (h4 hz).trans (and_comm.trans (and_congr h7 ⟨fun h8 => ?_, fun h8 => ?_⟩))
    · have h9 : ![z.2.1 0, z.2.1 1, φ (((cube 3).prod (P.prod (cube j))).toVec z) + r z.2.1] =
          Φ (z.1, z.2.2.2) := funext fun k => by
        fin_cases k
        exacts [h8.1.symm, h8.2.symm, sub_add_cancel _ _]
      exact (congrArg (fun y => κ (y, z.2.2.2)) h9).trans h6
    · have h9 := (congrArg (fun y => Φ (y, z.2.2.2)) h8).symm.trans h5
      exact ⟨congrFun h9 0, congrFun h9 1⟩

namespace Region

/-- A smooth map to `ℝ³` whose derivative in the first variable is onto has a bijective derivative
in this variable. -/
theorem bijective_fderiv_vecCons {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : (Fin 3 → ℝ) × V → Fin 3 → ℝ} {H : (Fin 3 → ℝ) × V → ℝ} (hG : ContDiff ℝ ∞ G)
    (hH : ContDiff ℝ ∞ H) {x : (Fin 3 → ℝ) × V} (hs : ∀ u : Fin 3 → ℝ, ∃ a : Fin 3 → ℝ,
      fderiv ℝ G x (a, 0) 0 = u 0 ∧ fderiv ℝ G x (a, 0) 1 = u 1 ∧ fderiv ℝ H x (a, 0) = u 2) :
    ContDiff ℝ ∞ (fun w => ![G w 0, G w 1, H w]) ∧
      Function.Bijective fun a => fderiv ℝ (fun w => ![G w 0, G w 1, H w]) x (a, 0) := by
  have hc : ContDiff ℝ ∞ fun w => ![G w 0, G w 1, H w] := contDiff_pi.2 fun k => by
    fin_cases k
    exacts [contDiff_pi.1 hG 0, contDiff_pi.1 hG 1, hH]
  refine ⟨hc, ?_⟩
  have hd {g : (Fin 3 → ℝ) × V → ℝ} {k : Fin 3} (h : ∀ w, ![G w 0, G w 1, H w] k = g w)
      (a : Fin 3 → ℝ) : fderiv ℝ (fun w => ![G w 0, G w 1, H w]) x (a, 0) k =
        fderiv ℝ g x (a, 0) := by
    rw [← funext h, fderiv_apply (hc.differentiable (by simp) x)]
    rfl
  have hG' (k : Fin 3) (a : Fin 3 → ℝ) : fderiv ℝ (fun w => G w k) x (a, 0) =
      fderiv ℝ G x (a, 0) k := by
    rw [fderiv_apply (hG.differentiable (by simp) x)]
    rfl
  let L : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ :=
    (fderiv ℝ (fun w => ![G w 0, G w 1, H w]) x).toLinearMap ∘ₗ .inl ℝ (Fin 3 → ℝ) V
  have hL : Function.Surjective L := fun u => by
    obtain ⟨a, h0, h1, h2⟩ := hs u
    refine ⟨a, funext fun k => ?_⟩
    fin_cases k
    exacts [(hd (k := 0) (fun _ => rfl) a).trans ((hG' 0 a).trans h0),
      (hd (k := 1) (fun _ => rfl) a).trans ((hG' 1 a).trans h1),
      (hd (k := 2) (fun _ => rfl) a).trans h2]
  exact ⟨LinearMap.injective_iff_surjective.2 hL, hL⟩

variable {D E : Region P} {U : Set (P.prod (cube j)).Space} {x : (P.prod (cube j)).Space}

/-- The points over the face towards the stratum `i` with the parameter of `x`, over the same open
face of the cube. -/
def nearFace (U : Set (P.prod (cube j)).Space) (i : ℕ) (x : (P.prod (cube j)).Space) :
    Set (P.prod (cube j)).Space :=
  {y ∈ U ∩ {y | y.2.2 ∈ face i j} | SameFace y.2 x.2}

/-- The shape of a region near a point. -/
theorem IsBoundedManifold.exists_space (hD : D.IsBoundedManifold) {x : P.Space}
    (hx : x ∈ D.space) : ∃ m ∈ ({univ, Ici 0, Iic 0, {0}} : Set (Set ℝ)),
      ∀ᶠ y in 𝓝 x.1, (y, x.2) ∈ D.space ↔ y 2 - x.1 2 ∈ m := by
  by_cases h : x ∈ D.wall
  · obtain ⟨m, hm, h⟩ := hD.exists_shape ⟨hx, h⟩
    refine ⟨m, ?_, h.mono fun y hy => hy.1⟩
    simp only [wallModels, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hm ⊢
    rcases hm with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  · exact ⟨univ, by simp, (hD.eventually_mem_space hx h).mono fun y hy =>
      iff_of_true hy.1 (mem_univ _)⟩

/-- Near `x` these are the points of the region over the face of the cube through `x`. -/
theorem eventually_mem_nearFace_iff (hU : IsOpenPart D U) (hx : x ∈ U) (hi : x.2.2 ∈ face i j) :
    ∀ᶠ w in 𝓝 (x.1, x.2.2), (w.1, x.2.1, w.2) ∈ nearFace U i x ↔
      (w.1, x.2.1) ∈ D.space ∧ (∀ k, w.2 k ∈ Icc 0 1) ∧ ∀ k, x.2.2 k = 0 → w.2 k = 0 := by
  have hc : Continuous fun w : (Fin 3 → ℝ) × (Fin j → ℝ) => (w.1, x.2.1, w.2) := by fun_prop
  have h0 : ∀ᶠ w in 𝓝 (x.1, x.2.2), ∀ k, x.2.2 k ≠ 0 → w.2 k ≠ 0 := by
    refine eventually_all.2 fun k => ?_
    by_cases hk : x.2.2 k = 0
    · exact .of_forall fun w h => absurd hk h
    · have hck : Continuous fun w : (Fin 3 → ℝ) × (Fin j → ℝ) => w.2 k := by fun_prop
      exact (hck.continuousAt.eventually_ne hk).mono fun w h _ => h
  filter_upwards [(hc.tendsto _).eventually (hU.eventually hx), h0] with w hw hw0
  refine ⟨fun h => ⟨(hw.1 h.1.1).1, h.1.2.1, fun k => (h.2.2 k).2⟩, fun h => ?_⟩
  exact ⟨⟨hw.2 ⟨h.1, h.2.1⟩, h.2.1, fun hij => h.2.2 _ (hi.2 hij)⟩, rfl, fun k =>
    ⟨fun hk => not_not.1 fun hk' => hw0 k hk' hk, h.2.2 k⟩⟩

/-- Smooth functions on a region, over an open face of the cube, extend near every point. -/
theorem exists_extension (hD : D.IsBoundedManifold) (hU : IsOpenPart D U) (hx : x ∈ U)
    (hi : x.2.2 ∈ face i j) {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
    [CompleteSpace N] {g : (P.prod (cube j)).Space → N} {g' : (Fin 3 → ℝ) →L[ℝ] N}
    {O : Set (P.prod (cube j)).Space} (hO : O ∈ 𝓝 x)
    (hg : ContDiffOn ℝ ∞ (fun v => g ((P.prod (cube j)).point v))
      ((P.prod (cube j)).point ⁻¹' (nearFace U i x ∩ O)))
    (hg' : HasFDerivWithinAt (fun z => g (z, x.2)) g' {z | (z, x.2) ∈ nearFace U i x} x.1) :
    ∃ G : (Fin 3 → ℝ) × (Fin j → ℝ) → N, ContDiff ℝ ∞ G ∧
      (∀ᶠ w in 𝓝 (x.1, x.2.2), (w.1, x.2.1, w.2) ∈ nearFace U i x → G w = g (w.1, x.2.1, w.2)) ∧
        ∀ a, (∀ᶠ t in 𝓝 (0 : ℝ), (x.1 + t • a, x.2.1) ∈ D.space) →
          fderiv ℝ G (x.1, x.2.2) (a, 0) = g' a := by
  have hxD := ((hU.eventually hx).self_of_nhds.1 hx).1
  obtain ⟨m, hm, hDm⟩ := hD.exists_space hxD
  have hc : Continuous fun w : (Fin 3 → ℝ) × (Fin j → ℝ) => (w.1, x.2.1, w.2) := by fun_prop
  have hX := eventually_mem_nearFace_iff (i := i) hU hx hi
  have hDm' : ∀ᶠ w in 𝓝 (x.1, x.2.2), (w.1, x.2.1) ∈ D.space ↔ w.1 2 - x.1 2 ∈ m :=
    (continuous_fst.tendsto (x.1, x.2.2)).eventually hDm
  obtain ⟨G, hG, hGg⟩ := exists_contDiff_extension_face
    (f := fun w : (Fin 3 → ℝ) × (Fin j → ℝ) => g (w.1, x.2.1, w.2))
    (S := {w | (w.1, x.2.1, w.2) ∈ nearFace U i x ∩ O})
    (by
      refine (hg.comp (f := fun w : (Fin 3 → ℝ) × (Fin j → ℝ) => (w.1, P.vec x.2.1, w.2))
        (by fun_prop) fun w hw => ?_).congr fun w _ => ?_
      · exact (congrArg (· ∈ nearFace U i x ∩ O)
          ((P.prod (cube j)).point_vec (w.1, x.2.1, w.2))).mpr hw
      · exact congrArg g ((P.prod (cube j)).point_vec (w.1, x.2.1, w.2)).symm)
    (.proj 2) (c := Pi.single 2 1) (by simp) hm {k | x.2.2 k = 0} (z := (x.1, x.2.2)) (by
      filter_upwards [hX, hDm', (hc.tendsto _).eventually hO] with w h1 h2 h3 h4 h5 h6
      exact ⟨h1.2 ⟨h2.2 h4, h5, h6⟩, h3⟩) fun k hk => hk
  have hGg' : ∀ᶠ w in 𝓝 (x.1, x.2.2), (w.1, x.2.1, w.2) ∈ nearFace U i x →
      G w = g (w.1, x.2.1, w.2) := by
    filter_upwards [hGg, hX, hDm'] with w h1 h2 h3 h4
    have h5 := h2.1 h4
    exact h1 (h3.1 h5.1) h5.2.1 h5.2.2
  refine ⟨G, hG, hGg', fun a ha => ?_⟩
  have hl : HasDerivAt (fun t : ℝ => x.1 + t • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add x.1
  have hl0 : x.1 + (0 : ℝ) • a = x.1 := by simp
  have ht : Tendsto (fun t : ℝ => (x.1 + t • a, x.2.2)) (𝓝 0) (𝓝 (x.1, x.2.2)) := by
    refine Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), (x.1 + t • a, x.2) ∈ nearFace U i x := by
    filter_upwards [ha, ht.eventually hX] with t h1 h2
    exact h2.2 ⟨h1, hi.1, fun k hk => hk⟩
  have h1 : HasDerivAt (fun t : ℝ => G (x.1 + t • a, x.2.2)) (fderiv ℝ G (x.1, x.2.2) (a, 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := G) 0 (f := fun t : ℝ => (x.1 + t • a, x.2.2))
      (hl0.symm ▸ (hG.differentiable (by simp) _).hasFDerivAt) (hl.prodMk (hasDerivAt_const _ _))
  have h2 : HasDerivAt (fun t : ℝ => g (x.1 + t • a, x.2)) (g' a) 0 := by
    have := HasFDerivWithinAt.comp_hasDerivWithinAt (l := fun z => g (z, x.2)) 0
      (s := {t : ℝ | (x.1 + t • a, x.2) ∈ nearFace U i x}) (hl0.symm ▸ hg') hl.hasDerivWithinAt
      fun t ht => ht
    exact this.hasDerivAt hmem
  refine (h1.congr_of_eventuallyEq ?_).unique h2 |>.symm ▸ rfl
  filter_upwards [hmem, ht.eventually hGg'] with t h3 h4
  exact (h4 h3).symm

variable {V : Set (P.prod (cube i)).Space} {h : i ≤ j} {f : (P.prod (cube j)).Space → Fin 3 → ℝ}
  {F : (P.prod (cube j)).Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}

/-- Link maps extend, with their derivatives in the position. -/
theorem exists_extension_link (hD : D.IsBoundedManifold) (hU : IsOpenPart D U)
    (hf : IsFramedMap (resolved D {x | x.2.2 ∈ face i j})
      ((resolved E V).pull (Prod.map id (lower h))) (U ∩ {x | x.2.2 ∈ face i j}) f F)
    (hx : x ∈ U) (hi : x.2.2 ∈ face i j) :
    ∃ G : (Fin 3 → ℝ) × (Fin j → ℝ) → Fin 3 → ℝ, ContDiff ℝ ∞ G ∧
      (∀ᶠ w in 𝓝 (x.1, x.2.2), (w.1, x.2.1, w.2) ∈ nearFace U i x → G w = f (w.1, x.2.1, w.2)) ∧
        ∀ a, (∀ᶠ t in 𝓝 (0 : ℝ), (x.1 + t • a, x.2.1) ∈ D.space) →
          fderiv ℝ G (x.1, x.2.2) (a, 0) = F x 0 *ᵥ a := by
  have h := exists_extension hD hU hx hi univ_mem
    (hf.contDiffOn.mono fun v hv => hv.1.1) ((hf.hasFDerivWithinAt x ⟨hx, hi⟩).mono fun y hy =>
      ⟨((hU.eventually hy.1.1).self_of_nhds.1 hy.1.1).1, hy.1.2⟩)
  simpa using h

/-- Near a point at which a link map is a fibre bundle over the wall there are coordinates, of which
the first two are those of the image, and the sign of the last one determines the region, its walls
and the side of the wall on which the image lies. -/
theorem exists_coordinates_of_isClean (hD : D.IsBoundedManifold) (hU : IsOpenPart D U)
    (hf : IsFramedMap (resolved D {x | x.2.2 ∈ face i j})
      ((resolved E V).pull (Prod.map id (lower h))) (U ∩ {x | x.2.2 ∈ face i j}) f F)
    (hx : x ∈ U) (hi : x.2.2 ∈ face i j)
    (hc : IsClean (nearFace U i x) (D.pull Prod.fst).wall f (F x 0) x) :
    ∃ (Φ : (Fin 3 → ℝ) × (Fin j → ℝ) → Fin 3 → ℝ) (S : Set SignType) (m : Set ℝ)
      (e : SignType → SignType), ContDiff ℝ ∞ Φ ∧
        (Function.Bijective fun a => fderiv ℝ Φ (x.1, x.2.2) (a, 0)) ∧ m ⊆ {0} ∧
        ∀ᶠ w in 𝓝 (x.1, x.2.2), (∀ k, w.2 k ∈ Icc 0 1) → (∀ k, x.2.2 k = 0 → w.2 k = 0) →
          ((w.1, x.2.1) ∈ D.space ↔ SignType.sign (Φ w 2) ∈ S) ∧
          ((w.1, x.2.1) ∈ D.space → Φ w 0 = f (w.1, x.2.1, w.2) 0 ∧
            Φ w 1 = f (w.1, x.2.1, w.2) 1 ∧
            SignType.sign (f (w.1, x.2.1, w.2) 2 - f x 2) = e (SignType.sign (Φ w 2)) ∧
            ((w.1, x.2.1) ∈ D.wall ↔ Φ w 2 ∈ m)) := by
  have hxD := ((hU.eventually hx).self_of_nhds.1 hx).1
  obtain ⟨G, hG, hGf, hG'⟩ := exists_extension_link hD hU hf hx hi
  obtain ⟨k, e, hs, hk⟩ := hc
  have hX := eventually_mem_nearFace_iff (i := i) hU hx hi
  have hs' : ∀ᶠ w in 𝓝 (x.1, x.2.2), (w.1, x.2.1, w.2) ∈ nearFace U i x →
      SignType.sign (f (w.1, x.2.1, w.2) 2 - f x 2) = e (SignType.sign (k (w.1, x.2.1, w.2))) := by
    have ht : Tendsto (fun w : (Fin 3 → ℝ) × (Fin j → ℝ) => (w.1, x.2.1, w.2)) (𝓝 (x.1, x.2.2))
        (𝓝 x) := Continuous.tendsto (by fun_prop) _
    exact ht.eventually (eventually_nhdsWithin_iff.1 hs)
  rcases hk with ⟨hxW, hk⟩ | ⟨hxW, k', hk, v, hv0, hv1, hv⟩
  · obtain ⟨m, hm, hDm⟩ := hD.exists_shape (x := (x.1, x.2.1)) ⟨hxD, hxW⟩
    have hline {a : Fin 3 → ℝ} (ha : a 2 = 0) :
        ∀ᶠ t in 𝓝 (0 : ℝ), (x.1 + t • a, x.2.1) ∈ D.space :=
      (Continuous.tendsto' (f := fun t : ℝ => x.1 + t • a) (by fun_prop) _ _
        (by simp)).eventually hDm |>.mono fun t ht => (ht.2.2 (by simp [ha])).1
    let π : (Fin 3 → ℝ) × (Fin j → ℝ) →L[ℝ] ℝ := .comp (.proj 2) (.fst ℝ _ _)
    have hH : HasFDerivAt (fun w : (Fin 3 → ℝ) × (Fin j → ℝ) => w.1 2 - x.1 2) π (x.1, x.2.2) :=
      HasFDerivAt.sub_const (x.1 2) (f := π) π.hasFDerivAt
    obtain ⟨hΦ, hΦ'⟩ := bijective_fderiv_vecCons (x := (x.1, x.2.2)) hG
      (H := fun w => w.1 2 - x.1 2) (by fun_prop) fun u => by
        obtain ⟨a, ha, h0, h1⟩ := (hf.cut x ⟨hx, hi⟩ hxW).2.2
          (u - fderiv ℝ G (x.1, x.2.2) (u 2 • Pi.single 2 1, 0))
        refine ⟨a + u 2 • Pi.single 2 1, ?_⟩
        have : ((a + u 2 • Pi.single 2 1 : Fin 3 → ℝ), (0 : Fin j → ℝ)) =
          (a, 0) + (u 2 • Pi.single 2 1, 0) := by simp
        rw [this, map_add, hG' _ (hline ha), hH.fderiv]
        simp [h0, h1, π, ha]
    refine ⟨_, SignType.sign '' m, {0}, e, hΦ, hΦ', subset_rfl, ?_⟩
    have hD' := (continuous_fst.tendsto (x.1, x.2.2)).eventually hDm
    filter_upwards [hGf, hs', hX, hD'] with w h1 h3 h4 h5 h6 h7
    refine ⟨h5.1.trans ⟨mem_image_of_mem _, fun ⟨t, ht, h⟩ => (mem_wallModels_iff hm h).1 ht⟩,
      fun h8 => ?_⟩
    have hw := h4.2 ⟨h8, h6, h7⟩
    refine ⟨congrFun (h1 hw) 0, congrFun (h1 hw) 1, ?_, ?_⟩
    · rw [h3 hw, hk]
      rfl
    · exact (and_iff_right h8).symm.trans (h5.2.trans sub_eq_zero.symm)
  · have hDx := hD.eventually_mem_space hxD hxW
    obtain ⟨⟨O, hO, hkO⟩, hk'⟩ := hk
    obtain ⟨H, hH, hHk, hH'⟩ := exists_extension hD hU hx hi hO hkO hk'
    have hline (a : Fin 3 → ℝ) : ∀ᶠ t in 𝓝 (0 : ℝ), (x.1 + t • a, x.2.1) ∈ D.space :=
      (Continuous.tendsto' (f := fun t : ℝ => x.1 + t • a) (by fun_prop) _ _
        (by simp)).eventually (hDx.mono fun y hy => hy.1)
    obtain ⟨hΦ, hΦ'⟩ := bijective_fderiv_vecCons (x := (x.1, x.2.2)) hG hH fun u => by
      obtain ⟨a, h0, h1⟩ := hf.submersion x ⟨hx, hi⟩ u
      refine ⟨a + ((u 2 - k' a) / k' v) • v, ?_⟩
      rw [hG' _ (hline _), hH' _ (hline _), Matrix.mulVec_add, Matrix.mulVec_smul, map_add,
        map_smul]
      simp [h0, h1, hv0, hv1, hv]
    refine ⟨_, univ, ∅, e, hΦ, hΦ', empty_subset _, ?_⟩
    have hD' : ∀ᶠ w in 𝓝 (x.1, x.2.2), (w.1, x.2.1) ∈ D.space ∧ (w.1, x.2.1) ∉ D.family.wall :=
      (continuous_fst.tendsto (x.1, x.2.2)).eventually hDx
    filter_upwards [hGf, hHk, hs', hX, hD'] with w h1 h2 h3 h4 h5 h6 h7
    have hw := h4.2 ⟨h5.1, h6, h7⟩
    refine ⟨iff_of_true h5.1 (mem_univ _), fun _ => ⟨congrFun (h1 hw) 0, congrFun (h1 hw) 1, ?_,
      iff_of_false (fun h => h5.2 ⟨h5.1, h⟩) (notMem_empty _)⟩⟩
    rw [h3 hw, ← h2 hw]
    rfl

end Region

end HigherFusion

end
