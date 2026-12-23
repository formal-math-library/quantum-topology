/-
Every tube is carried to a model tube.
-/
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Braid.UprightTwist
import Canon.Lemmas.Diagram.VerticalSelfLinking
import Canon.Lemmas.Export.CGP.SphereGluing.TubeIsotopy
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.FramedTwistLinking
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Lasagna.CableBraid.Model.SpaceTube
import Canon.Lemmas.Lasagna.CableBraid.Model.Transfer
import Canon.Lemmas.Lasagna.CableBraid.Slide.Parallels

/-!
# Every tube is carried to a model tube

By Alexander's theorem a link with prescribed framing numbers is isotopic to the closure of a
braid with the vertical field, a winding link with positive turns.  The components of a tube whose
solid tori preserve orientation are run backwards, which makes their turns negative.  So every
tube is carried, on the closed solid tori, by the end of an isotopy of the sphere to a model tube
of any small width of one winding link in general position; and the braid actions of all tubes
factor through the symmetric groups once those of narrow model tubes do.

## Main results

* `Lasagna.CableBraid.exists_winding_framed`: winding links with prescribed framing numbers.
* `Lasagna.CableBraid.exists_isModelTube_carried`: every tube is carried to a model tube.
* `Lasagna.Theory.factorsThroughSymmetricGroups_of_modelTubes`: the reduction.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter Braid.ClosedBraid

noncomputable section

namespace Lasagna.CableBraid

variable {m : ℕ}

namespace Winding

/-- The height of the vertical push-off in a model tube tends to zero with the width. -/
theorem tendsto_mul_arctan_inv :
    Tendsto (fun ε : ℝ => ε * Real.arctan (1 / ε)) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · refine squeeze_zero_norm' (a := fun ε : ℝ => |ε| * (Real.pi / 2))
      (Eventually.of_forall fun ε => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le,
        (Real.arctan_lt_pi_div_two _).le⟩) (abs_nonneg ε)
    · exact ((continuous_abs.mul continuous_const).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact mul_pos hε (Real.arctan_pos.2 (one_div_pos.2 hε))

/-- The winding link of a closed braid. -/
theorem exists_of_isClosedBraidFrom {n : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
    {C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : Braid.IsClosedBraidFrom w f C) :
    ∃ (W : Winding m) (he : W.IsEmbedded),
      W.IsGeneric ∧ (∀ i, 0 < W.turns i) ∧ W.link he = C := by
  let d : Fin m → ℕ := fun i => Function.minimalPeriod (Braid.strandPerm w) (f i)
  let p : Fin m → ℝ → ℝ × ℝ := fun i t => strandPos w (f i) ((d i : ℕ) * t)
  have hC : ∀ i t, C i t = cyl (p i t) ((d i : ℕ) * t) := h.2
  have hd : ∀ i, 0 < d i := fun i => by exact_mod_cast h.period_pos i
  have hrad : ∀ i t, (p i t).1 =
      C i t 0 * Real.cos ((d i : ℕ) * t) + C i t 1 * Real.sin ((d i : ℕ) * t) := fun i t => by
    rw [hC, cyl_apply_zero, cyl_apply_one]
    linear_combination -(p i t).1 * Real.cos_sq_add_sin_sq ((d i : ℕ) * t)
  have hhgt : ∀ i t, (p i t).2 = C i t 2 := fun i t => by rw [hC]; rfl
  have hper : ∀ i t, p i (t + 2 * Real.pi) = p i t := fun i t => by
    refine Prod.ext ?_ (by rw [hhgt, hhgt, C.periodic i t])
    rw [hrad, hrad, C.periodic i t, show ((d i : ℕ) : ℝ) * (t + 2 * Real.pi) =
      (d i : ℕ) * t + (d i : ℕ) * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have hlin : ∀ i, ContDiff ℝ ∞ fun t : ℝ => ((d i : ℕ) : ℝ) * t := fun i =>
    contDiff_const.mul contDiff_id
  let W : Winding m :=
    { turns := fun i => d i
      radius := fun i t => (p i t).1
      height := fun i t => (p i t).2
      turns_ne := fun i => by exact_mod_cast (hd i).ne'
      radius_pos := fun i t => zero_lt_one.trans_le (one_le_strandPos_fst _ _ _)
      contDiff_radius := fun i => by
        simp only [hrad]
        exact (((contDiff_euclidean.1 (C.contDiff i)) 0).mul (hlin i).cos).add
          (((contDiff_euclidean.1 (C.contDiff i)) 1).mul (hlin i).sin)
      contDiff_height := fun i => by
        simp only [hhgt]
        exact (contDiff_euclidean.1 (C.contDiff i)) 2
      periodic_radius := fun i t => congrArg Prod.fst (hper i t)
      periodic_height := fun i t => congrArg Prod.snd (hper i t) }
  have hcurve : ∀ i t, W.curve i t = C i t := fun i t => by
    rw [hC]
    simp [W, curve]
  have he : W.IsEmbedded := fun i j s t hm e => by
    obtain ⟨⟨k, hk⟩, hr, hne⟩ := hm
    refine hne (C.injective ?_)
    rw [← hcurve, ← hcurve, curve, curve, hr, e,
      show (W.turns i : ℝ) * s = W.turns j * t + k * (2 * Real.pi) by linarith,
      cyl_add_int_mul_two_pi]
  have hlink : W.link he = C := Knot.Link.ext fun i t => hcurve i t
  refine ⟨W, he, (W.exists_isProjectionOf_link_iff he).1
    ⟨h.planeDiagram, by rw [hlink]; exact h.isProjectionOf_planeDiagram⟩,
    fun i => Int.natCast_pos.2 (hd i), hlink⟩

end Winding

/-- **A winding link with prescribed framing numbers.** -/
theorem exists_winding_framed (M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (a : Fin m → ℤ) :
    ∃ (W : Winding m) (he : W.IsEmbedded), W.IsGeneric ∧ (∀ i, 0 < W.turns i) ∧
      M.IsotopicB (W.link he) ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i,
        Knot.linkingIntegral (W.curve i)
          (fun t => W.curve i t + δ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
            4 * Real.pi * a i := by
  obtain ⟨L₁, h01, hbr⟩ := M.exists_isotopic_braided
  have hbr₁ : Braid.IsBraided L₁ := hbr
  obtain ⟨N₁, w₁, C₁, hC₁, ⟨f₁, hf₁⟩, hiso₁⟩ := hbr₁.exists_isClosedBraid_upright_isotopic
  have hP₁ := hf₁.isProjectionOf_planeDiagram
  choose u hu hself using fun i => hP₁.exists_pos_linkingIntegral_self_add_vertical i
  set b : Fin m → ℤ := fun i =>
    ∑ᶠ p ∈ hf₁.planeDiagram.overCrossings i i, hf₁.planeDiagram.localWrithe p with hb
  obtain ⟨K₂, h₂, hiso₂⟩ := hC₁.exists_upright_isotopic_twist (a - b)
  obtain ⟨N, w, C, hC, ⟨f, hf⟩, hiso⟩ := h₂.exists_isClosedBraid_upright_isotopic
  obtain ⟨W, he, hgen, hpos, hlink⟩ := Winding.exists_of_isClosedBraidFrom hf
  refine ⟨W, he, hgen, hpos, ?_, ?_⟩
  · rw [hlink]
    exact h01.trans (hiso₁.toLink.trans (hiso₂.toLink.symm.trans hiso.toLink))
  obtain ⟨e₁, he₁, q₁⟩ :=
    (hiso.symm.trans hiso₂).exists_pos_forall_linkingIntegral_pushoff_eq
  obtain ⟨e₂, he₂, q₂⟩ :=
    (Braid.upright C₁ hC₁).exists_pos_forall_linkingIntegral_pushoff_twist (a - b)
  filter_upwards [Ioc_mem_nhdsGT he₁, Ioc_mem_nhdsGT he₂,
    eventually_all.2 fun i => Ioo_mem_nhdsGT (hu i)] with δ hδ₁ hδ₂ hδ i
  have hCi : W.curve i = C i := funext fun t => by rw [← W.link_apply he, hlink]
  rw [hCi]
  refine (q₁ δ hδ₁.1 hδ₁.2 i).trans ((q₂ δ hδ₂.1 hδ₂.2 i).trans ?_)
  have e : Knot.linkingIntegral ((Braid.upright C₁ hC₁).toFun i)
      ((Braid.upright C₁ hC₁).pushoff i δ) = 4 * Real.pi * (b i : ℝ) :=
    hself i δ (hδ i).1 (hδ i).2
  rw [e, Pi.sub_apply]
  push_cast
  ring

/-- The sign of a component that is run backwards. -/
def flipSign (b : Bool) : ℤˣ := bif b then -1 else 1

/-- The components of a winding link, some of them run backwards. -/
def Winding.flipped (W : Winding m) (f : Fin m → Bool) : Parallels W m where
  comp := id
  dir i := flipSign (f i)
  offset _ _ := 0
  contDiff_offset _ := contDiff_const
  periodic_offset _ _ := rfl
  radius_pos i t := by simpa using W.radius_pos i t

theorem Winding.sign_flipped_mul (W : Winding m) (f : Fin m → Bool) (i : Fin m) (t : ℝ) :
    (W.flipped f).sign i * t = Knot.Link.flip (f i) t := by
  cases h : f i <;> simp [Winding.flipped, Parallels.sign, flipSign, Knot.Link.flip, h]

theorem Winding.flipped_isEmbedded {W : Winding m} (hW : W.IsGeneric) (h : W.IsEmbedded)
    (f : Fin m → Bool) :
    (W.flipped f).winding.IsEmbedded ∧ (W.flipped f).winding.IsGeneric := by
  obtain ⟨η, σ, γ, -, hw⟩ := exists_isWindows hW h one_pos
  have hc : (W.flipped f).IsSmall η σ γ :=
    { norm_lt := fun a τ => by simpa [flipped] using half_pos hw.gap_pos
      norm_lt_height := fun a τ => by simpa [flipped] using half_pos hw.bound_pos
      deriv_lt := fun a j s₀ t₀ _ τ _ l => by simpa [flipped] using half_pos hw.bound_pos }
  refine ⟨Parallels.isEmbedded hc.toIsClose hw fun a b _ e ne => absurd e ne,
    (Parallels.isGeneric_iff hc hw).2 ⟨fun a b _ e ne => absurd e ne,
      fun a b c _ e _ _ _ => Or.inl e,
      fun a b c _ _ e ne => absurd e ne⟩⟩

theorem Winding.curve_flipped (W : Winding m) (f : Fin m → Bool) (i : Fin m) (t : ℝ) :
    (W.flipped f).winding.curve i t = W.curve i (Knot.Link.flip (f i) t) := by
  rw [← W.sign_flipped_mul f i t]
  simp [Winding.curve, Parallels.winding, Winding.flipped, Parallels.sign]
  ring_nf

theorem Winding.tubePoint_flipped (W : Winding m) (f : Fin m → Bool) (ε : ℝ) (i : Fin m)
    (t : ℝ) (z : ℂ) :
    (W.flipped f).winding.tubePoint ε i (t, z) =
      W.tubePoint ε i (Knot.Link.flip (f i) t, z) := by
  rw [← W.sign_flipped_mul f i t]
  simp [Winding.tubePoint, Parallels.winding, Winding.flipped, Parallels.sign]
  ring_nf

/-- Conjugating the discs of a tube keeps its components and their parallels. -/
private theorem corePair_conjOn
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
    (c : Fin m → Bool) (i : Fin m) : (T.conjOn c).corePair i = T.corePair i :=
  Knot.Link.ext fun a t => by
    have h : ∀ b, Knot.Tube.discConjIf b (t, ((a : ℕ) : ℂ)) = (t, ((a : ℕ) : ℂ)) := fun b => by
      cases b <;> simp [Knot.Tube.discConjIf]
    exact congrArg (T i) (h (c i))

private theorem flip_cases (b : Bool) :
    (∀ t, Knot.Link.flip b t = t) ∨ ∀ t, Knot.Link.flip b t = -t := by
  cases b
  · exact Or.inl fun t => by simp [Knot.Link.flip]
  · exact Or.inr fun t => by simp [Knot.Link.flip]

private theorem contDiff_flip (b : Bool) : ContDiff ℝ ∞ fun t : ℝ => Knot.Link.flip b t := by
  rcases flip_cases b with h | h
  · simp only [h]
    exact contDiff_id
  · simp only [h]
    exact contDiff_id.neg

private theorem contMDiff_flip_prod (b : Bool) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞
      fun p : ℝ × ℂ => (Knot.Link.flip b p.1, p.2) :=
  ((contDiff_flip b).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd

private theorem contMDiff_flip_self (b : Bool) :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ fun p : ℝ × ℂ => (Knot.Link.flip b p.1, p.2) :=
  (((contDiff_flip b).comp contDiff_fst).prodMk contDiff_snd).contMDiff

private theorem flip_flip_point (b : Bool) (p : ℝ × ℂ) :
    (fun p : ℝ × ℂ => (Knot.Link.flip b p.1, p.2))
      ((fun p : ℝ × ℂ => (Knot.Link.flip b p.1, p.2)) p) = p :=
  Prod.ext (Knot.Link.flip_flip b p.1) rfl

/-- A map with injective differentials keeps them after a smooth involution of its source. -/
private theorem injective_mfderiv_comp {E H P E' H' M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace P]
    [ChartedSpace H P] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    [TopologicalSpace M] [ChartedSpace H' M] {J : ModelWithCorners ℝ E H}
    {I : ModelWithCorners ℝ E' H'} {g : P → P} (hg : ContMDiff J J ∞ g) (hgg : ∀ x, g (g x) = x)
    {F : P → M} (hF : ContMDiff J I ∞ F) (h : ∀ p, Function.Injective (mfderiv J I F p)) (p : P) :
    Function.Injective (mfderiv J I (F ∘ g) p) := by
  let G : P ≃ₘ^∞⟮J, J⟯ P :=
    { toFun := g
      invFun := g
      left_inv := hgg
      right_inv := hgg
      contMDiff_toFun := hg
      contMDiff_invFun := hg }
  have hd : Function.Injective (mfderiv J J g p) :=
    ((G.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv (by simp)).injective
  have hc := (((hF (g p)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    ((hg p).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have hv : ∀ v, mfderiv J I (F ∘ g) p v = mfderiv J I F (g p) (mfderiv J J g p v) :=
    fun v => DFunLike.congr_fun hc v
  intro v w hvw
  exact hd (h (g p) ((hv v).symm.trans (hvw.trans (hv w))))

private theorem tube_core {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (T : Knot.Tube L)
    (i : Fin m) (t : ℝ) : T i (t, 0) = L i t := by
  exact T.core i t

private theorem tube_periodic_flip {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (T : Knot.Tube L) (b : Bool) (i : Fin m) (t : ℝ) (w : ℂ) :
    T i (Knot.Link.flip b (t + 2 * Real.pi), w) = T i (Knot.Link.flip b t, w) := by
  rcases flip_cases b with h | h
  · rw [h, h]
    exact T.periodic i t w
  · rw [h, h]
    have h1 := T.periodic i (-(t + 2 * Real.pi)) w
    rw [show -(t + 2 * Real.pi) + 2 * Real.pi = -t by ring] at h1
    exact h1.symm

/-- A tube with some of its solid tori run backwards. -/
private def flipTube {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (T : Knot.Tube L)
    (f : Fin m → Bool) (hL : ∀ i t, L' i t = L i (Knot.Link.flip (f i) t)) : Knot.Tube L' := by
  fconstructor
  case toFun => exact fun i p => T i (Knot.Link.flip (f i) p.1, p.2)
  all_goals first
    | (intro i
       have h := (T.contMDiff i).comp (contMDiff_flip_prod (f i))
       exact h)
    | (intro i p
       have h := injective_mfderiv_comp (contMDiff_flip_prod (f i)) (flip_flip_point (f i))
         (T.contMDiff i) (T.mfderiv_injective i) p
       exact h)
    | exact fun i t w => tube_periodic_flip T (f i) i t w
    | exact fun i t => (tube_core T i _).trans (hL i t).symm
    | (intros
       rename_i hab
       obtain ⟨h1, h2, h3⟩ := T.injective hab
       subst h1
       refine ⟨rfl, h2, ?_⟩
       obtain ⟨k, hk⟩ := h3
       rename Fin m => i
       rcases flip_cases (f i) with h | h
       · simp only [h] at hk
         exact ⟨k, by linarith⟩
       · simp only [h] at hk
         exact ⟨-k, by push_cast; linarith⟩)

/-- Reversing the line and conjugating the plane is linear with positive determinant: it is the
square of a linear map. -/
private theorem exists_turn : ∃ A : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ),
    0 < LinearMap.det (A.toLinearEquiv : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) ∧
      ∀ t z, A (t, z) = (-t, (starRingEnd ℂ) z) := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ, ∀ t z, S (S (t, z)) = (-t, (starRingEnd ℂ) z) := by
    refine ⟨{ toFun := fun p => (-p.2.im, ⟨p.2.re, p.1⟩)
              map_add' := fun p q => Prod.ext (by simp [add_comm])
                (Complex.ext (by simp) (by simp))
              map_smul' := fun r p => Prod.ext (by simp)
                (Complex.ext (by simp) (by simp)) }, fun t z => ?_⟩
    exact Prod.ext (by simp) (Complex.ext (by simp) (by simp))
  have hinv : (S ∘ₗ S) ∘ₗ (S ∘ₗ S) = LinearMap.id := LinearMap.ext fun ⟨t, z⟩ => by
    show S (S (S (S (t, z)))) = (t, z)
    rw [hS, hS]
    simp
  obtain ⟨e, he⟩ : ∃ e : (ℝ × ℂ) ≃ₗ[ℝ] (ℝ × ℂ), ∀ p, e p = S (S p) :=
    ⟨LinearEquiv.ofLinear (S ∘ₗ S) (S ∘ₗ S) hinv hinv, fun _ => rfl⟩
  refine ⟨e.toContinuousLinearEquiv, ?_, fun t z => (he (t, z)).trans (hS t z)⟩
  change 0 < LinearMap.det (e : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ)
  have h : (e : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) = S * S := LinearMap.ext he
  have h0 := e.isUnit_det'.ne_zero
  rw [h, map_mul] at h0 ⊢
  exact lt_of_le_of_ne (mul_self_nonneg _) h0.symm

/-- Running both components of a link backwards keeps their linking number. -/
private theorem sphereLinkingNumber_reorient_both
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) (b : Bool) :
    (L.reorient fun _ => b).sphereLinkingNumber 0 1 = L.sphereLinkingNumber 0 1 := by
  cases b
  · exact congrArg (fun K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 =>
      K.sphereLinkingNumber 0 1) (Knot.Link.ext fun a t =>
        congrArg (L a) (show Knot.Link.flip false t = t by simp [Knot.Link.flip]))
  · rw [Knot.Link.sphereLinkingNumber_reorient] <;> simp

/-- A model tube of a winding link with some components run backwards, from a model tube of the
link: its orientation and framing. -/
theorem exists_flippedTube {W : Winding m} {h : W.IsEmbedded} {ε : ℝ} (hε : 0 < ε)
    {T : Knot.Tube (W.link h)} (hT : ∀ i p, T i p = W.tubePoint ε i p)
    (hpos : ∀ i, 0 < W.turns i) (c : Fin m → Bool)
    (hf : (W.flipped fun i => !c i).winding.IsEmbedded) :
    ∃ T' : Knot.Tube ((W.flipped fun i => !c i).winding.link hf).toSphere,
      (W.flipped fun i => !c i).winding.IsModelTube ε T' ∧
        (T'.conjOn c).PreservesOrientation (Manifold.sphereOrientation 3) ∧
          ∀ i, (T'.corePair i).sphereLinkingNumber 0 1 =
            (T.toSphere.corePair i).sphereLinkingNumber 0 1 := by
  let T' : Knot.Tube ((W.flipped fun i => !c i).winding.link hf).toSphere :=
    (flipTube (L' := (W.flipped fun i => !c i).winding.link hf) T (fun i => !c i) fun i t => by
      rw [Winding.link_apply, Winding.link_apply, Winding.curve_flipped]).toSphere
  refine ⟨T', ⟨hε, ?_⟩, fun i x => ?_, fun i => ?_⟩
  · rintro i ⟨t, z⟩
    exact congrArg Knot.stereoInv
      ((hT i _).trans (W.tubePoint_flipped (fun i => !c i) ε i t z).symm)
  · cases hci : c i
    · obtain ⟨A, hdet, hA⟩ := exists_turn
      have e : (T'.conjOn c) i = (T.conjOn fun _ => true).toSphere i ∘ A := funext fun p => by
        obtain ⟨t, z⟩ := p
        show Knot.stereoInv (T i (Knot.Link.flip (!c i) (Knot.Tube.discConjIf (c i) (t, z)).1,
          (Knot.Tube.discConjIf (c i) (t, z)).2)) =
            Knot.stereoInv (T i (Knot.Tube.discConjIf true (A (t, z))))
        rw [hA]
        simp [hci, Knot.Tube.discConjIf, Knot.Link.flip]
      rw [e]
      have hg := ((T.conjOn fun _ => true).toSphere.contMDiff_self i (A x)).mdifferentiableAt
        (by simp)
      have hm := (hg.hasMFDerivAt.comp x A.hasMFDerivAt).mfderiv
      refine Manifold.CarriesOrientation.of_conj (E := ℝ × ℂ) (E' := EuclideanSpace ℝ (Fin 3))
        A.toLinearEquiv (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
        ?_ ?_ (Winding.preservesOrientation_conjOn hε hT hpos i (A x)) fun v => ?_
      · exact (_root_.Orientation.map_eq_iff_det_pos _ _ (Fintype.card_fin _)).2 hdet
      · exact (_root_.Orientation.map_eq_iff_det_pos _ _ (Fintype.card_fin _)).2 (by simp)
      · exact (DFunLike.congr_fun hm v).symm
    · have e : (T'.conjOn c) i = (T.conjOn fun _ => true).toSphere i := funext fun p => by
        obtain ⟨t, z⟩ := p
        show Knot.stereoInv (T i (Knot.Link.flip (!c i) (Knot.Tube.discConjIf (c i) (t, z)).1,
          (Knot.Tube.discConjIf (c i) (t, z)).2)) =
            Knot.stereoInv (T i (Knot.Tube.discConjIf true (t, z)))
        simp [hci, Knot.Tube.discConjIf, Knot.Link.flip]
      rw [e]
      exact Winding.preservesOrientation_conjOn hε hT hpos i x
  · have h2 : T'.corePair i = (T.toSphere.corePair i).reorient fun _ => !c i :=
      Knot.Link.ext fun a t => rfl
    rw [h2, sphereLinkingNumber_reorient_both]

/-- Tubes of links joined by an isotopy, positive after the same conjugations and with equally
linked parallels, are carried to each other by the end of an isotopy. -/
theorem exists_carried_of_family
    {L L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
    (T' : Knot.Tube L') (c : Fin m → Bool)
    (hc : (T.conjOn c).PreservesOrientation (Manifold.sphereOrientation 3))
    (hc' : (T'.conjOn c).PreservesOrientation (Manifold.sphereOrientation 3))
    (hlk : ∀ i, (T'.corePair i).sphereLinkingNumber 0 1 = (T.corePair i).sphereLinkingNumber 0 1)
    {ψ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ψ p.1 p.2)
    (hψ0 : ψ 0 = Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
    (hL : ∀ i t, L' i t = ψ 1 (L i t)) :
    ∃ Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Manifold.IsSmoothlyIsotopicRefl Ξ ∧
        ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (T i (t, w)) = T' i (t, w) := by
  have hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) (ψ 1) x) := fun x =>
    (((ψ 1).isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
  let T₁ : Knot.Tube L' :=
    ((T.conjOn c).map (ψ 1) (ψ 1).contMDiff (ψ 1).injective hd).copy L' hL
  have hT₁o : T₁.PreservesOrientation (Manifold.sphereOrientation 3) := fun i x =>
    Manifold.Orientation.PreservesAt.comp (f := T.conjOn c i) (g := ψ 1)
      (Manifold.Orientation.preserves_of_diffeomorph_family _ ψ hψ hψ0 1 _) (hc i x)
      ((ψ 1).mdifferentiable (by simp) _)
      (((T.conjOn c).contMDiff_self i x).mdifferentiableAt (by simp))
  have hlk₁ : ∀ i, (T₁.corePair i).sphereLinkingNumber 0 1 =
      ((T'.conjOn c).corePair i).sphereLinkingNumber 0 1 := fun i => by
    have h1 : ((T.conjOn c).corePair i).IsotopicB (T₁.corePair i) :=
      Knot.Link.isotopic_of_smoothAmbientIsotopic ⟨inferInstance, inferInstance, ψ, hψ, hψ0, rfl⟩
    rw [← h1.sphereLinkingNumber_eq 0 1, corePair_conjOn, corePair_conjOn, hlk]
  obtain ⟨Ξ, hΞi, hΞ⟩ :=
    Export.SphereGluing.exists_isotopicRefl_tube T₁ (T'.conjOn c) hT₁o hc' hlk₁
  have hψi : Manifold.IsSmoothlyIsotopicRefl (ψ 1) :=
    .of_family (Ψ := ψ) hψ (fun x => by rw [hψ0]; rfl) fun _ => rfl
  refine ⟨(ψ 1).trans Ξ, hψi.trans hΞi, fun i t w hw => ?_⟩
  have h3 := hΞ i t (Knot.Tube.discConjIf (c i) (t, w)).2 (by
    cases c i <;> simpa [Knot.Tube.discConjIf] using hw)
  have e : (t, (Knot.Tube.discConjIf (c i) (t, w)).2) = Knot.Tube.discConjIf (c i) (t, w) :=
    Prod.ext (Knot.Tube.discConjIf_fst (c i) (t, w)).symm rfl
  rw [e] at h3
  have e₁ : T₁ i (Knot.Tube.discConjIf (c i) (t, w)) = ψ 1 (T i (t, w)) := by
    show ψ 1 (T i (Knot.Tube.discConjIf (c i) (Knot.Tube.discConjIf (c i) (t, w)))) = _
    rw [Knot.Tube.discConjIf_discConjIf]
  rw [e₁, Knot.Tube.conjOn_apply, Knot.Tube.discConjIf_discConjIf] at h3
  exact h3

/-- **Every tube is carried to a model tube** of every small width of one winding link. -/
theorem exists_isModelTube_carried
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L) :
    ∃ W : Winding m, W.IsEmbedded ∧ W.IsGeneric ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∃ (L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (T' : Knot.Tube L')
        (Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold.IsSmoothlyIsotopicRefl Ξ ∧ W.IsModelTube ε T' ∧
          ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (T i (t, w)) = T' i (t, w) := by
  obtain ⟨c, hc⟩ := T.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  obtain ⟨M, hM⟩ := (L.reorient fun i => !c i).exists_isotopic_toSphere
  obtain ⟨W₀, h₀, hgen₀, hpos₀, hiso₀, hframe⟩ :=
    exists_winding_framed M fun i => (T.corePair i).sphereLinkingNumber 0 1
  obtain ⟨h, hgen⟩ := W₀.flipped_isEmbedded hgen₀ h₀ fun i => !c i
  refine ⟨(W₀.flipped fun i => !c i).winding, h, hgen, ?_⟩
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := (hM.trans hiso₀.toSphere).exists_diffeomorph_family_sphere
  have hψL : ∀ i t, ((W₀.flipped fun i => !c i).winding.link h).toSphere i t = ψ 1 (L i t) :=
    fun i t => by
    have e : L i t = L.reorient (fun i => !c i) i (Knot.Link.flip (!c i) t) :=
      (congrArg (L i) (Knot.Link.flip_flip (!c i) t)).symm
    rw [e, hψ1, Knot.Link.toSphere_apply, Knot.Link.toSphere_apply, Winding.link_apply,
      Winding.link_apply, Winding.curve_flipped]
  filter_upwards [Winding.eventually_exists_spaceTube hgen₀ h₀,
    Winding.tendsto_mul_arctan_inv.eventually hframe, self_mem_nhdsWithin] with ε hT₀ hfr hε
  obtain ⟨T₀, hT₀⟩ := hT₀
  obtain ⟨T', hmod, hor, hlk⟩ := exists_flippedTube hε hT₀ hpos₀ c h
  obtain ⟨Ξ, hi, hΞ⟩ := exists_carried_of_family T T' c hc hor
    (fun i => (hlk i).trans (Winding.sphereLinkingNumber_corePair_eq hT₀ i (hfr i))) hψ hψ0 hψL
  exact ⟨_, T', Ξ, hi, hmod, hΞ⟩

end Lasagna.CableBraid

namespace Lasagna.Theory

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)

/-- **Narrow model tubes decide factorisation.**  If for every winding link in general position
the cables of all narrow model tubes factor through the symmetric groups, so do those of every
tube. -/
theorem factorsThroughSymmetricGroups_of_modelTubes {m : ℕ}
    {k : (Fin m → ℕ) × (Fin m → ℕ)}
    (hA : ∀ W : CableBraid.Winding m, W.IsEmbedded → W.IsGeneric →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∀ (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (T : Knot.Tube L),
          W.IsModelTube ε T → A.FactorsThroughSymmetricGroups T k)
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L) :
    A.FactorsThroughSymmetricGroups T k := by
  obtain ⟨W, hW, hgen, hev⟩ := CableBraid.exists_isModelTube_carried T
  obtain ⟨ε, h1, L', T', Ξ, hi, hm, hT⟩ := ((hA W hW hgen).and hev).exists
  exact (A.factorsThroughSymmetricGroups_iff_of_isotopic hi hT).2 (h1 L' T' hm)

end Lasagna.Theory

end
