/-
Cylinders in a manifold and in its covering by square roots.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Cover
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.ProductTube

/-!
# Cylinders in coverings by square roots

Let an open part of a manifold `W` be a half cylinder over `N`, and let functions on `W` and on `N`
without zeros be given which differ by squares on it.  Then the part of the covering of `W` over it
is a half cylinder over the covering of `N`.

## Main definitions

* `FurtherProofs.PropertyP.RootData.liftTube`: the coordinates on the covering.

## Main results

* `FurtherProofs.PropertyP.RootData.isProductTube_liftTube`
* `FurtherProofs.PropertyP.RootData.image_liftTube`
-/

open scoped Manifold ContDiff Topology
open Set Function
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP.RootData

variable {ι W N : Type*} [TopologicalSpace W] [TopologicalSpace N] {a : RootData ι W}
  {b : RootData ι N} {Φ : ℝ × N → W} {s : ι → ℝ × N → ℂ}

/-- The coordinates on the covering over coordinates `Φ` with positive time; the functions differ by
the squares of the functions `s`. -/
def liftTube (h : ∀ i p, 0 < p.1 → a.toFun i (Φ p) = s i p ^ 2 * b.toFun i p.2) (p : ℝ × b.Cover) :
    a.Cover :=
  have hp : (0 : ℝ) < if 0 < p.1 then p.1 else 1 := by
    split_ifs with hp
    exacts [hp, one_pos]
  ⟨(Φ (if 0 < p.1 then p.1 else 1, b.proj p.2),
    fun i => s i (if 0 < p.1 then p.1 else 1, b.proj p.2) * b.root i p.2), fun i => by
      rw [mul_pow, root_sq]
      exact (h i (_, _) hp).symm⟩

variable (h : ∀ i p, 0 < p.1 → a.toFun i (Φ p) = s i p ^ 2 * b.toFun i p.2)

theorem proj_liftTube {p : ℝ × b.Cover} (hp : 0 < p.1) :
    a.proj (liftTube h p) = Φ (p.1, b.proj p.2) := by
  show Φ (if 0 < p.1 then p.1 else 1, b.proj p.2) = _
  rw [if_pos hp]

theorem root_liftTube {p : ℝ × b.Cover} (hp : 0 < p.1) (i : ι) :
    a.root i (liftTube h p) = s i (p.1, b.proj p.2) * b.root i p.2 := by
  show s i (if 0 < p.1 then p.1 else 1, b.proj p.2) * _ = _
  rw [if_pos hp]

include h in
theorem scale_ne_zero {p : ℝ × N} (hp : 0 < p.1) (i : ι) : s i p ≠ 0 := fun h0 =>
  a.ne_zero i (Φ p) (by rw [h i p hp, h0]; simp)

/-- The part of the covering over a set of points of the cylinder. -/
theorem image_liftTube {S : Set ℝ} (hS : S ⊆ Ioi 0) :
    liftTube h '' {p | p.1 ∈ S} = a.proj ⁻¹' (Φ '' {p | p.1 ∈ S}) := by
  ext m
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, b.proj p.2), hp, (proj_liftTube h (hS hp)).symm⟩
  · rintro ⟨p, hp, hpm⟩
    have hp0 : 0 < p.1 := hS hp
    refine ⟨(p.1, ⟨(p.2, fun i => a.root i m / s i p), fun i => ?_⟩), hp, ?_⟩
    · rw [div_pow, root_sq, ← hpm, h i p hp0]
      exact mul_div_cancel_left₀ _ (pow_ne_zero 2 (scale_ne_zero h hp0 i))
    · refine Cover.ext ((proj_liftTube h hp0).trans hpm) fun i => (root_liftTube h hp0 i).trans ?_
      exact mul_div_cancel₀ _ (scale_ne_zero h hp0 i)

variable [Finite ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H W]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [ChartedSpace H' N]
  [IsManifold I ∞ W] [IsManifold J ∞ N]

/-- **The covering of a half cylinder.** -/
theorem isProductTube_liftTube (hs : ∀ i, ContinuousOn (s i) {p | 0 < p.1})
    (h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod J) I ∞ Φ {p | 0 < p.1})
    (h2 : ∀ p : ℝ × N, 0 < p.1 → Bijective (mfderiv (𝓘(ℝ, ℝ).prod J) I Φ p))
    (h3 : InjOn Φ {p | 0 < p.1}) (h4 : ∀ a : ℝ, 0 < a → IsClosed (Φ '' {p | a ≤ p.1})) :
    IsProductTube I J (ι → ℤˣ) (liftTube h) := by
  let K := 𝓘(ℝ, ℝ).prod J
  have hU : IsOpen {p : ℝ × b.Cover | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have hU' : IsOpen {p : ℝ × N | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have hid : ContMDiff K K ∞ (Prod.map id b.proj : ℝ × b.Cover → ℝ × N) :=
    contMDiff_id.prodMap contMDiff_proj
  have hc : ∀ p : ℝ × b.Cover, 0 < p.1 → ContinuousAt (liftTube h) p := fun p hp => by
    refine isClosedEmbedding_val.isInducing.continuousAt_iff.2 ?_
    have h5 : ContinuousAt (fun p : ℝ × b.Cover => ((Φ (Prod.map id b.proj p),
        fun i => s i (Prod.map id b.proj p) * b.root i p.2) : W × (ι → ℂ))) p := by
      refine ContinuousAt.prodMk ?_ (continuousAt_pi.2 fun i => ContinuousAt.mul ?_ ?_)
      · exact ((h1.contMDiffAt (hU'.mem_nhds hp)).continuousAt (x := Prod.map id b.proj p)).comp
          hid.continuous.continuousAt
      · exact ((hs i).continuousAt (x := Prod.map id b.proj p) (hU'.mem_nhds hp)).comp
          hid.continuous.continuousAt
      · exact (continuous_root i).continuousAt.comp continuousAt_snd
    refine h5.congr ?_
    filter_upwards [hU.mem_nhds hp] with r hr
    exact Prod.ext (proj_liftTube h hr).symm (funext fun i => (root_liftTube h hr i).symm)
  have hd : ∀ p : ℝ × b.Cover, 0 < p.1 → ContMDiffAt K I ∞ (Φ ∘ Prod.map id b.proj) p :=
    fun p hp => (h1.contMDiffAt (x := Prod.map id b.proj p) (hU'.mem_nhds hp)).comp p (hid p)
  have heq : ∀ p : ℝ × b.Cover, 0 < p.1 →
      a.proj ∘ liftTube h =ᶠ[𝓝 p] Φ ∘ Prod.map id b.proj := fun p hp => by
    filter_upwards [hU.mem_nhds hp] with r hr using proj_liftTube h hr
  have hsm : ∀ p : ℝ × b.Cover, 0 < p.1 → ContMDiffAt K I ∞ (liftTube h) p := fun p hp => by
    have hl := isLocalDiffeomorph_proj I ∞ (liftTube h p)
    have h5 : ContMDiffAt K I ∞ (hl.localInverse ∘ a.proj ∘ liftTube h) p :=
      ContMDiffAt.comp p hl.localInverse_contMDiffAt ((hd p hp).congr_of_eventuallyEq (heq p hp))
    refine h5.congr_of_eventuallyEq ?_
    filter_upwards [(hc p hp).eventually hl.localInverse_eventuallyEq_left] with r hr
    exact hr.symm
  refine ⟨⟨fun p hp => (hsm p hp).contMDiffWithinAt, fun p hp => ?_, fun p hp p' hp' hpp' => ?_,
    fun g t y ht => ?_⟩, fun c hc0 => ?_⟩
  · have h5 : HasMFDerivAt K K (Prod.map id b.proj : ℝ × b.Cover → ℝ × N) p _ :=
      (hasMFDerivAt_id p.1).prodMap
        ((contMDiff_proj (I := J) (n := ∞) p.2).mdifferentiableAt (by simp)).hasMFDerivAt
    have h6 := ((h1.contMDiffAt (x := Prod.map id b.proj p) (hU'.mem_nhds hp)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp p h5
    have h7 := ((contMDiff_proj (I := I) (n := ∞) (liftTube h p)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp p ((hsm p hp).mdifferentiableAt (by simp)).hasMFDerivAt
    have h8 := hasMFDerivAt_unique (h7.congr_of_eventuallyEq (heq p hp).symm) h6
    have h9 : Bijective (mfderiv J J b.proj p.2) := (isInvertible_mfderiv_proj p.2).bijective
    have h10 : Bijective (mfderiv I I a.proj (liftTube h p)) :=
      (isInvertible_mfderiv_proj _).bijective
    have h11 : Bijective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id p.1 : ℝ →L[ℝ] ℝ) := by
      rw [mfderiv_id]
      exact bijective_id
    exact (Bijective.of_comp_iff' h10 _).1 ((congrArg Bijective
      (congrArg (fun L : ℝ × E' →L[ℝ] E => (L : ℝ × E' → E)) h8)).mpr
        ((h2 (Prod.map id b.proj p) hp).comp (h11.prodMap h9)))
  · have h5 : ((p.1, b.proj p.2) : ℝ × N) = (p'.1, b.proj p'.2) :=
      h3 hp hp' (by rw [← proj_liftTube h hp, hpp', proj_liftTube h hp'])
    have h6 := (Prod.ext_iff.1 h5).2
    refine Prod.ext (Prod.ext_iff.1 h5).1 (Cover.ext h6 fun i => ?_)
    have h7 := congrArg (a.root i) hpp'
    rw [root_liftTube h hp, root_liftTube h hp', h5] at h7
    exact mul_left_cancel₀ (scale_ne_zero h (p := (p'.1, b.proj p'.2)) hp' i) h7
  · replace ht : 0 < t := ht
    refine Cover.ext ?_ fun i => ?_
    · rw [proj_liftTube h ht, proj_smul, proj_smul, proj_liftTube h ht]
    · rw [root_liftTube h ht, root_smul, root_smul, root_liftTube h ht, proj_smul]
      ring
  · have h5 := image_liftTube h (S := Ici c) fun t ht => hc0.trans_le ht
    rw [show {p : ℝ × b.Cover | c ≤ p.1} = {p | p.1 ∈ Ici c} from rfl, h5]
    exact (h4 c hc0).preimage continuous_proj

instance [Nonempty N] : Nonempty b.Cover := by
  obtain ⟨y⟩ := ‹Nonempty N›
  choose r hr using fun i => IsAlgClosed.exists_pow_nat_eq (b.toFun i y) two_pos
  exact ⟨⟨(y, r), hr⟩⟩

/-- The coefficients of a vector of the covering in the lifted frame. -/
theorem coeff_liftFrame [CompleteSpace E] {κ : Type*} [Fintype κ]
    {e : κ → (w : W) → TangentSpace I w} (he : IsLocalFrameOn I E ∞ e univ) (k : κ) (p : a.Cover)
    (v : TangentSpace I p) : (isLocalFrameOn_liftFrame he).coeff k p v =
      he.coeff k (a.proj p) (mfderiv I I a.proj p v) := by
  have h1 := (isLocalFrameOn_liftFrame (a := a) he).coeff_sum_eq (fun _ => v) (mem_univ p)
  have h2 : mfderiv I I a.proj p v = ∑ k, (isLocalFrameOn_liftFrame (a := a) he).coeff k p v •
      e k (a.proj p) := by
    conv_lhs => rw [h1]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, mfderiv_proj_liftFrame]
  rw [h2]
  exact (he.coeff_sum_smul (mem_univ (a.proj p))
    (fun k => (isLocalFrameOn_liftFrame (a := a) he).coeff k p v) k).symm

/-- The differential of the coordinates on the covering. -/
theorem mfderiv_proj_liftTube (h' : IsProductTube I J (ι → ℤˣ) (liftTube h))
    (h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod J) I ∞ Φ {p | 0 < p.1}) {p : ℝ × b.Cover} (hp : 0 < p.1)
    (v : ℝ × E') :
    mfderiv I I a.proj (liftTube h p) (mfderiv (𝓘(ℝ, ℝ).prod J) I (liftTube h) p v) =
      (mfderiv (𝓘(ℝ, ℝ).prod J) I Φ (p.1, b.proj p.2) (v.1, mfderiv J J b.proj p.2 v.2) : E) := by
  let K := 𝓘(ℝ, ℝ).prod J
  have hU : IsOpen {p : ℝ × b.Cover | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have hU' : IsOpen {p : ℝ × N | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have h2 : HasMFDerivAt K K (Prod.map id b.proj : ℝ × b.Cover → ℝ × N) p _ :=
    (hasMFDerivAt_id p.1).prodMap
      ((contMDiff_proj (I := J) (n := ∞) p.2).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := ((h1.contMDiffAt (x := Prod.map id b.proj p) (hU'.mem_nhds hp)).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp p h2
  have h4 := ((contMDiff_proj (I := I) (n := ∞) (liftTube h p)).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp p
      ((h'.contMDiffAt isOpen_Ioi hp).mdifferentiableAt (by simp)).hasMFDerivAt
  have h5 : a.proj ∘ liftTube h =ᶠ[𝓝 p] Φ ∘ Prod.map id b.proj := by
    filter_upwards [hU.mem_nhds hp] with r hr using proj_liftTube h hr
  have h6 := hasMFDerivAt_unique (h4.congr_of_eventuallyEq h5.symm) h3
  have h7 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id p.1 : ℝ →L[ℝ] ℝ) v.1 = v.1 := by
    rw [mfderiv_id]
    rfl
  exact (congrArg (fun L : ℝ × E' →L[ℝ] E => L v) h6).trans
    (congrArg (mfderiv K I Φ (p.1, b.proj p.2)) (Prod.ext h7 rfl))

omit [Finite ι] in
/-- **The covering of a product end.**  If the coordinates `Φ` of an end of `W` are positively
oriented, the lifted frame may be changed far out so that the end of the covering becomes a product
end. -/
theorem exists_isProductEnd_liftTube [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [J.Boundaryless] [Nonempty N] {a : RootData (Fin 2) W} {b : RootData (Fin 2) N}
    {s : Fin 2 → ℝ × N → ℂ} (h : ∀ i p, 0 < p.1 → a.toFun i (Φ p) = s i p ^ 2 * b.toFun i p.2)
    (hs : ∀ i, ContinuousOn (s i) {p | 0 < p.1})
    (h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod J) I ∞ Φ {p | 0 < p.1})
    (h2 : ∀ p : ℝ × N, 0 < p.1 → Bijective (mfderiv (𝓘(ℝ, ℝ).prod J) I Φ p))
    (h3 : InjOn Φ {p | 0 < p.1}) (h4 : ∀ a : ℝ, 0 < a → IsClosed (Φ '' {p | a ≤ p.1}))
    {e : Fin 4 → (w : W) → TangentSpace I w} (he : IsLocalFrameOn I E ∞ e univ)
    {f : Fin 3 → (y : N) → TangentSpace J y} (hf : IsLocalFrameOn J E' ∞ f univ)
    (hpos : ∀ p : ℝ × N, 0 < p.1 → 0 < (Matrix.of fun i k =>
      he.coeff k (Φ p) (mfderiv (𝓘(ℝ, ℝ).prod J) I Φ p (cylinderFrame f i p))).det)
    {τ : W → ℝ} (hτ : ∀ p : ℝ × N, 0 < p.1 → τ (Φ p) = p.1)
    (hτ' : ∀ w, 0 < τ w → w ∈ Φ '' {p | 0 < p.1}) :
    ∃ e' : Fin 4 → (x : a.Cover) → TangentSpace I x, IsLocalFrameOn I E ∞ e' univ ∧
      IsTwist e' pairTwist ∧
      (∀ x, a.proj x ∉ Φ '' {p | 1 ≤ p.1} → ∀ i, e' i x = a.liftFrame e i x) ∧
      ∃ (R : b.Cover → Matrix (Fin 4) (Fin 4) ℝ) (j : OpenPartialHomeomorph (ℝ × b.Cover) a.Cover),
        IsProductEnd (Fin 2 → ℤˣ) (b.liftFrame f) e' (fun x => τ (a.proj x) - 2) R j ∧
          ∀ p, j p = liftTube h (p.1 + 2, p.2) := by
  have h' := isProductTube_liftTube h hs h1 h2 h3 h4
  have hS : ∀ c : ℝ, 0 < c → liftTube h '' {p | c ≤ p.1} = a.proj ⁻¹' (Φ '' {p | c ≤ p.1}) :=
    fun c hc => image_liftTube h (S := Ici c) fun t ht => hc.trans_le ht
  have h5 : ∀ p : ℝ × b.Cover, 0 < p.1 → ∀ i k,
      (isLocalFrameOn_liftFrame he).coeff k (liftTube h p)
        (mfderiv (𝓘(ℝ, ℝ).prod J) I (liftTube h) p (cylinderFrame (b.liftFrame f) i p)) =
      he.coeff k (Φ (p.1, b.proj p.2)) (mfderiv (𝓘(ℝ, ℝ).prod J) I Φ (p.1, b.proj p.2)
        (cylinderFrame f i (p.1, b.proj p.2))) := fun p hp i k => by
    rw [coeff_liftFrame he]
    have h6 : mfderiv I I a.proj (liftTube h p) (mfderiv (𝓘(ℝ, ℝ).prod J) I (liftTube h) p
        (cylinderFrame (b.liftFrame f) i p)) = (mfderiv (𝓘(ℝ, ℝ).prod J) I Φ (p.1, b.proj p.2)
          (cylinderFrame f i (p.1, b.proj p.2)) : E) := by
      refine (mfderiv_proj_liftTube h h' h1 hp _).trans
        (congrArg (mfderiv (𝓘(ℝ, ℝ).prod J) I Φ (p.1, b.proj p.2)) ?_)
      refine Fin.cases ?_ (fun i => ?_) i
      · exact Prod.ext rfl (map_zero (mfderiv J J b.proj p.2))
      · exact Prod.ext rfl (mfderiv_proj_liftFrame i p.2)
    have h7 : ∀ w w' : W, w = w' → ∀ v v' : E, v = v' → he.coeff k w v = he.coeff k w' v' := by
      rintro w _ rfl v _ rfl
      rfl
    exact h7 _ _ (proj_liftTube h hp) _ _ h6
  obtain ⟨e', h6, h7, -, h8, R, j, h9, h10⟩ := h'.exists_isProductEnd (isLocalFrameOn_liftFrame he)
    (a.isTwist e) (isLocalFrameOn_liftFrame hf) (b.isTwist f) (τ := fun x => τ (a.proj x))
    (fun p hp => (hpos (p.1, b.proj p.2) hp).trans_eq (congrArg Matrix.det
      (Matrix.ext fun i k => (h5 p hp i k).symm)))
    (fun p hp => (congrArg τ (proj_liftTube h hp)).trans (hτ _ hp)) fun x hx =>
      (image_liftTube h (S := Ioi 0) le_rfl).ge (hτ' _ hx)
  refine ⟨e', h6, h7, fun x hx => h8 x ?_, R, j, h9, h10⟩
  rwa [hS 1 one_pos]

end FurtherProofs.PropertyP.RootData
