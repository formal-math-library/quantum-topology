/-
Dual tori of the proofs are dual tori.
-/
import Canon.Lemmas.DiscEmbedding.Good.DualSystem
import Canon.Lemmas.DiscEmbedding.Main.CrossingSign
import Canon.Lemmas.Links3.Proofs.FourManifold.TubeTorus
import Canon.Published3.FourManifold.DualTorus
import Canon.TopologicalFour.Immersion.ClosedDisc

/-!
# Dual tori

The proof of the disc embedding theorem works with families of framed tori dual to discs, or to
surfaces made from them: one torus for each disc and each fibre coordinate, whose real part is the
level. The tori at a fixed level below `0` are dual tori in the official sense. Conversely, a thin
family of framed tori is one of the proof when its tori are official dual tori at all levels up
to `0`. The proof is given the union `X` of the surfaces to which the discs are attached, where the
official notion is given the surfaces; every set is the union of such a family.

## Main results

* `Published3.Links.DualTori.isDualTori_slice`, `Published3.Links.DualTori.isDualTori`: the tori of
  a level are dual tori of the pieces.
* `Published3.Links.DualTori.nonempty_dualToriOf_iff`,
  `Published3.Links.DualTori.nonempty_dualTori_iff`: the families of the proof and dual tori.
-/

open Set Complex Function DiscEmbedding Filter
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Published3.Links.DualTori

open TubeTorus

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM} {M : Type*}
  [TopologicalSpace M] [ChartedSpace HM M] {R : ℂ × ℂ → M} {w : ℂ}
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type*} [TopologicalSpace HA]
  {IA : ModelWithCorners ℝ EA HA}

section Tangent

variable {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] {f : A → M} {a : A}

/-- A surface that stays in the fibre over the point `0` of a tube is tangent to this fibre. -/
theorem exists_mfderiv_eq [CompleteSpace EM] [IsManifold J ∞ M] (hR : IsTube J gaussLattice R)
    (hf : MDifferentiableAt IA J f a) (hinj : Injective (mfderiv IA J f a))
    (hdim : Module.finrank ℝ EA = 2) (ha : f a = R (0, w))
    (hmem : ∀ᶠ w' in 𝓝 w, ∀ z, R (z, w') ∈ range f → z ∈ gaussLattice) :
    ∃ L : EA →L[ℝ] ℂ, Surjective L ∧ ∀ u : EA, (show EM from mfderiv IA J f a u) =
      (show ℂ × ℂ →L[ℝ] EM from mfderiv 𝓘(ℝ, ℂ × ℂ) J R (0, w)) (0, L u) := by
  have hloc := hR.isLocalDiffeomorphAt (0, w)
  set Φ := hloc.localInverse
  have hΦa : Φ (f a) = (0, w) := by
    rw [ha]
    exact hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hΦ : MDifferentiableAt J 𝓘(ℝ, ℂ × ℂ) Φ (f a) := by
    rw [ha]
    exact hloc.localInverse_mdifferentiableAt (by simp)
  have hg : MDifferentiableAt IA 𝓘(ℝ, ℂ × ℂ) (Φ ∘ f) a := hΦ.comp a hf
  have hRg : R ∘ Φ ∘ f =ᶠ[𝓝 a] f := by
    have : f a ∈ Φ.source := by
      rw [ha]
      exact hloc.localInverse_mem_source
    filter_upwards [hf.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds this)] with b hb
    exact hloc.localInverse_right_inv hb
  have hg0 : (fun b => (Φ (f b)).1) =ᶠ[𝓝 a] fun _ => 0 := by
    have h1 : Tendsto (Φ ∘ f) (𝓝 a) (𝓝 (0, w)) := by
      have := hg.continuousAt.tendsto
      rwa [comp_apply, hΦa] at this
    filter_upwards [hRg, (continuous_snd.tendsto _).comp h1 |>.eventually hmem,
      ((continuous_fst.norm.tendsto _).comp h1).eventually_lt_const
        (show ‖(0 : ℂ)‖ < 1 by simp)] with b hb h2 h3
    by_contra h0
    exact (one_le_norm_of_mem_gaussLattice (h2 _ ⟨b, hb.symm⟩) h0).not_gt h3
  let G : EA →L[ℝ] ℂ × ℂ := mfderiv IA 𝓘(ℝ, ℂ × ℂ) (Φ ∘ f) a
  have hG (u : EA) : (G u).1 = 0 := by
    have h1 : mfderiv IA 𝓘(ℝ, ℂ) (fun b => (Φ (f b)).1) a = 0 := hg0.mfderiv_eq.trans mfderiv_const
    have h2 := ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasMFDerivAt.comp a hg.hasMFDerivAt).mfderiv
    exact congrArg (fun B : EA →L[ℝ] ℂ => B u) (h2.symm.trans h1)
  let D : ℂ × ℂ →L[ℝ] EM := mfderiv 𝓘(ℝ, ℂ × ℂ) J R (0, w)
  have hD (u : EA) : (show EM from mfderiv IA J f a u) = D (G u) := by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) J R ((Φ ∘ f) a) D := by
      rw [comp_apply, hΦa]
      exact (hloc.mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := (h1.comp a hg.hasMFDerivAt).mfderiv
    exact congrArg (fun B : EA →L[ℝ] EM => B u) (hRg.mfderiv_eq.symm.trans h2)
  let L : EA →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp G
  have hL (u : EA) : (show EM from mfderiv IA J f a u) = D (0, L u) := by
    rw [hD, ← hG u]
    rfl
  have : FiniteDimensional ℝ EA := .of_finrank_pos (by rw [hdim]; exact two_pos)
  refine ⟨L, ?_, hL⟩
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
    (hdim.trans finrank_real_complex.symm)).1 ((injective_iff_map_eq_zero L).2 fun u hu => ?_)
  have h1 : (show EM from mfderiv IA J f a u) = 0 := by
    rw [hL, show L u = 0 from hu]
    exact map_zero D
  exact hinj (h1.trans (map_zero (mfderiv IA J f a)).symm)

/-- The torus over the fibre coordinate `w` is tangent to the level of the tube. -/
theorem exists_mfderiv_slice_eq [CompleteSpace EM] [IsManifold J ∞ M]
    (hR : IsTube J gaussLattice R) (w : ℂ) (x : ℂ) :
    ∃ v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      (show EM from mfderiv ((𝓡 1).prod (𝓡 1)) J (slice R w) 1 v) =
        (show ℂ × ℂ →L[ℝ] EM from mfderiv 𝓘(ℝ, ℂ × ℂ) J R (0, w)) (x, 0) := by
  let e (z : ℂ) : Circle × Circle := (Circle.exp (2 * π * z.re), Circle.exp (2 * π * z.im))
  have he : MDifferentiableAt 𝓘(ℝ, ℂ) ((𝓡 1).prod (𝓡 1)) e 0 := by
    have h (l : ℂ →L[ℝ] ℝ) : ContMDiff 𝓘(ℝ, ℂ) (𝓡 1) ∞ fun z => Circle.exp (2 * π * l z) :=
      contMDiff_circleExp.comp (contDiff_const.mul l.contDiff).contMDiff
    exact ((h reCLM).prodMk (h imCLM)).mdifferentiableAt (by simp)
  have he0 : e 0 = 1 := by simp [e]
  have hs : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) J (slice R w) (e 0) :=
    (isImmersionAtOfComplement_slice hR w _).contMDiffAt.mdifferentiableAt (by simp)
  have h1 : slice R w ∘ e = R ∘ fun z => (z, w) := funext fun z => slice_exp_two_pi hR z w
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) J R ((fun z : ℂ => (z, w)) 0)
      (mfderiv 𝓘(ℝ, ℂ × ℂ) J R (0, w)) :=
    (hR.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := h2.comp 0 (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℂ) w).hasMFDerivAt
  have h4 := hs.hasMFDerivAt.comp 0 he.hasMFDerivAt
  rw [h1] at h4
  rw [he0] at h4
  exact ⟨_, congrArg (fun B : ℂ →L[ℝ] EM => B x) (hasMFDerivAt_unique h4 h3)⟩

end Tangent

/-- A curve of a tube that is null-homotopic at one place is null-homotopic everywhere. -/
theorem nullhomotopic_of_isNullIn (hR : IsTube J gaussLattice R) {X : Set M} (hX : ∀ p, R p ∉ X)
    {c₀ d w₀ : ℂ} (h : IsNullIn (J.interior M \ X) R c₀ d w₀) (hd : d ∈ gaussLattice)
    (c : C(Circle, (Xᶜ : Set M))) (hc : ∀ z, (c z : M) = R ((arg z / (2 * π) : ℝ) * d, w)) :
    c.Nullhomotopic := by
  obtain ⟨γ, hγ, hnull⟩ := IsNullIn.translate hR
    (fun p => (⟨hR.mem_interior p, hX p⟩ : R p ∈ J.interior M \ X)) h hd 0 w
  let inc : C(↥(J.interior M \ X), (Xᶜ : Set M)) := ContinuousMap.inclusion fun m hm => hm.2
  have hci : c = inc.comp γ := ContinuousMap.ext fun z => Subtype.ext <| by
    have h1 := hγ (arg z / (2 * π))
    rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg, zero_add] at h1
    exact (hc z).trans h1.symm
  rw [hci]
  exact hnull.comp_right inc

section General

variable {κ : Type*} {B : κ → Type*} {s : ∀ j, B j → M} {X : Set M} {ι : Type*} {A : ι → Type*}
  [∀ i, TopologicalSpace (A i)] [∀ i, ChartedSpace HA (A i)] {f : ∀ i, A i → M} {S : ι → Set M}

/-- **Dual tori.** Let the pieces be immersed surfaces that cross themselves transversely, attached
to surfaces with union `X`. In a family of tori dual to the pieces, the tori at a fixed level below
`0` are dual tori. -/
theorem isDualTori_slice [CompleteSpace EM] [IsManifold J ∞ M] [T2Space M]
    (hX : ⋃ j, range (s j) = X)
    (hf : ∀ i a, MDifferentiableAt IA J (f i) a) (hinj : ∀ i a, Injective (mfderiv IA J (f i) a))
    (hdim : Module.finrank ℝ EA = 2) (hself : ∀ i a b, a ≠ b → f i a = f i b →
      Surjective (Manifold.sumDeriv IA IA J (f i) (f i) a b))
    (hS : ∀ i, range (f i) = S i) (R : DualToriOf J X S) (hw : w.re < 0) :
    IsDualTori IA J s f fun i => slice (R.torus i) w := by
  subst hX
  obtain rfl : (fun i => range (f i)) = S := funext hS
  have hmem (i j : ι) (a : A j) (p : Circle × Circle) (h : f j a = slice (R.torus i) w p) :
      i = j ∧ p = 1 ∧ f j a = R.torus i (0, w) := by
    have h1 := (R.isTube i).apply_add (R.mem_support i _ w hw.le (mem_iUnion.2 ⟨j, a, h⟩)) 0 w
    rw [zero_add] at h1
    have h2 : f j a = R.torus i (0, w) := h.trans h1
    exact ⟨R.disc_eq i j w hw.le ⟨a, h2⟩,
      ((slice_eq_iff (R.isTube i)).1 (h.symm.trans (h2.trans (slice_one _ w).symm))).2, h2⟩
  have hlevel (i : ι) : ∀ᶠ w' in 𝓝 w, ∀ z, R.torus i (z, w') ∈ range (f i) → z ∈ gaussLattice := by
    filter_upwards [(continuous_re.tendsto w).eventually_lt_const hw] with w' hw' z hz
    exact R.mem_support i z w' hw'.le (mem_iUnion.2 ⟨i, hz⟩)
  have htan (i : ι) (a : A i) (h : f i a = R.torus i (0, w)) :=
    exists_mfderiv_eq (R.isTube i) (hf i a) (hinj i a) hdim h (hlevel i)
  refine ⟨fun i => exists_framing_slice (R.isTube i) w, fun i k hik => ?_,
    fun i p => R.notMem i _, fun i => ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact R.disjoint i k hik (_, w) (_, w) hw.le hq.symm
  · intro a p h m
    obtain ⟨-, rfl, h1⟩ := hmem i i a p h
    obtain ⟨L, hL, hLf⟩ := htan i a h1
    obtain ⟨⟨x, y⟩, rfl⟩ := ((R.isTube i).bijective_mfderiv (0, w)).2 m
    obtain ⟨u, rfl⟩ := hL y
    obtain ⟨v, hv⟩ := exists_mfderiv_slice_eq (R.isTube i) w x
    refine ⟨(u, v), ?_⟩
    let D : ℂ × ℂ →L[ℝ] EM := mfderiv 𝓘(ℝ, ℂ × ℂ) J (R.torus i) (0, w)
    have h2 : D (0, L u) + D (x, 0) = D (x, L u) := by
      rw [← map_add, Prod.mk_add_mk, zero_add, add_zero]
    exact (congrArg₂ (· + ·) (hLf u) hv).trans h2
  · obtain ⟨a, ha⟩ := R.mem_disc i w hw.le
    refine ⟨(a, 1), ha.trans (slice_one _ w).symm, fun q hq => ?_⟩
    obtain ⟨-, h1, h2⟩ := hmem i i q.1 q.2 hq
    refine Prod.ext ?_ h1
    by_contra hne
    let D : ℂ × ℂ →L[ℝ] EM := mfderiv 𝓘(ℝ, ℂ × ℂ) J (R.torus i) (0, w)
    obtain ⟨L, -, hL⟩ := htan i q.1 h2
    obtain ⟨L', -, hL'⟩ := htan i a ha
    obtain ⟨⟨u, v⟩, huv⟩ := hself i q.1 a hne (h2.trans ha.symm) (D (1, 0))
    have h3 : D (0, L u + L' v) = D (1, 0) := by
      rw [← huv, ← zero_add (0 : ℂ), ← Prod.mk_add_mk, map_add]
      exact (congrArg₂ (· + ·) (hL u) (hL' v)).symm
    exact zero_ne_one (congrArg Prod.fst (((R.isTube i).bijective_mfderiv (0, w)).1 h3))
  · exact fun j hj a p h => hj (hmem i j a p h).1.symm
  · intro i c hc
    rcases hc with hc | hc
    · refine nullhomotopic_of_isNullIn (w := w) (R.isTube i) (R.notMem i) (R.null_fst i)
        (mem_gaussLattice.2 ⟨⟨1, by simp⟩, 0, by simp⟩) c fun z => (hc z).trans ?_
      refine congrArg (R.torus i) (Prod.ext (Complex.ext ?_ ?_) rfl) <;>
        simp only [re_ofReal_mul, im_ofReal_mul] <;> simp
    · refine nullhomotopic_of_isNullIn (w := w) (R.isTube i) (R.notMem i) (R.null_snd i)
        (mem_gaussLattice.2 ⟨⟨0, by simp⟩, 1, by simp⟩) c fun z => (hc z).trans ?_
      refine congrArg (R.torus i) (Prod.ext (Complex.ext ?_ ?_) rfl) <;>
        simp only [re_ofReal_mul, im_ofReal_mul] <;> simp

/-- The conditions of the proof on a family of dual tori that do not mention the pieces: the tori
are framed and miss `X`, low tori are close to `X`, and tori of different levels or of different
families are disjoint. -/
structure IsThinFamily (J : ModelWithCorners ℝ EM HM) (X : Set M) (T : ι → ℂ × ℂ → M) : Prop where
  /-- Each is a family of framed tori. -/
  isTube : ∀ i, IsTube J gaussLattice (T i)
  /-- They miss `X`. -/
  notMem : ∀ i p, T i p ∉ X
  /-- Low tori avoid every compact set off `X`. -/
  thin : ∀ K ⊆ J.interior M \ X, IsCompact K → ∃ N : ℝ, ∀ i z w, w.re < N → T i (z, w) ∉ K
  /-- A point determines the level. -/
  level : ∀ i k z z' w w', w.re ≤ 0 → T i (z, w) = T k (z', w') → w.re = w'.re
  /-- At levels up to `0` different tori are disjoint. -/
  disjoint : ∀ i k, i ≠ k → ∀ p q : ℂ × ℂ, p.2.re ≤ 0 → T i p ≠ T k q

/-- A generating curve of a torus that is null-homotopic off `X` is so in the sense of tubes. -/
theorem isNullIn_of_nullhomotopic [BoundarylessManifold J M] (hR : IsTube J gaussLattice R)
    {X : Set M} (hX : ∀ p, R p ∉ X) {d : ℂ} (hd : d ∈ gaussLattice) (c : C(Circle, (Xᶜ : Set M)))
    (hc : ∀ s : ℝ, (c (Circle.exp (2 * π * s)) : M) = R (s * d, w)) (h : c.Nullhomotopic)
    (c₀ w₀ : ℂ) : IsNullIn (J.interior M \ X) R c₀ d w₀ := by
  have hXc : Xᶜ ⊆ J.interior M \ X := fun m hm => ⟨BoundarylessManifold.isInteriorPoint, hm⟩
  refine IsNullIn.translate hR (c := 0) (w := w)
    (fun p => (hXc (hX p) : R p ∈ J.interior M \ X)) ?_ hd c₀ w₀
  exact ⟨(ContinuousMap.inclusion hXc).comp c, fun s => by rw [zero_add]; exact hc s,
    h.comp_right _⟩

/-- **Families of dual tori.** In a manifold without boundary, a family of tori dual to immersed
surfaces that cross themselves transversely is a thin family of framed tori all of whose tori at
levels up to `0` are dual tori, with the common point over the point `0`. -/
theorem nonempty_dualToriOf_iff [CompleteSpace EM] [IsManifold J ∞ M] [T2Space M]
    [BoundarylessManifold J M] (hX : ⋃ j, range (s j) = X)
    (hf : ∀ i a, MDifferentiableAt IA J (f i) a) (hinj : ∀ i a, Injective (mfderiv IA J (f i) a))
    (hdim : Module.finrank ℝ EA = 2) (hself : ∀ i a b, a ≠ b → f i a = f i b →
      Surjective (Manifold.sumDeriv IA IA J (f i) (f i) a b))
    (hS : ∀ i, range (f i) = S i) :
    Nonempty (DualToriOf J X S) ↔ ∃ T : ι → ℂ × ℂ → M, IsThinFamily J X T ∧
      ∀ w : ℂ, w.re ≤ 0 → IsDualTori IA J s f (fun i => slice (T i) w) ∧ ∀ i, T i (0, w) ∈ S i := by
  subst hX
  constructor
  · rintro ⟨R⟩
    refine ⟨fun i p => R.torus i (p.1, -1 + p.2), ⟨fun i => (R.isTube i).translate_snd _,
      fun i p => R.notMem i _, fun K hK hKc => ?_, fun i k z z' w w' hw h => ?_,
      fun i k hik p q hp => R.disjoint i k hik _ _ ?_⟩, fun w hw => ⟨?_, fun i => ?_⟩⟩
    · obtain ⟨N, hN⟩ := R.thin K hK hKc
      exact ⟨N + 1, fun i z w hw => hN i z _ (by simp; linarith)⟩
    · have := R.level i k z z' _ _ (by simp; linarith) h
      simpa using this
    · simp
      linarith
    · exact isDualTori_slice rfl hf hinj hdim hself hS R (w := -1 + w) (by simp; linarith)
    · exact R.mem_disc i _ (by simp; linarith)
  · rintro ⟨T, hT, h⟩
    let X : Set M := ⋃ j, range (s j)
    obtain rfl : (fun i => range (f i)) = S := funext hS
    have key (i j : ι) (z w : ℂ) (hw : w.re ≤ 0) (hz : T i (z, w) ∈ range (f j)) :
        i = j ∧ z ∈ gaussLattice := by
      obtain ⟨a, ha⟩ := hz
      obtain ⟨h1, h2⟩ := h w hw
      rw [← slice_exp_two_pi (hT.isTube i)] at ha
      obtain rfl : i = j := by
        by_contra hne
        exact (h1.isGeometricDual i).ne_of_ne j (Ne.symm hne) a _ ha
      obtain ⟨b, hb⟩ := h2 i
      have h3 := (h1.isGeometricDual i).existsUnique.unique (y₁ := (a, _)) (y₂ := (b, 1)) ha
        (hb.trans (slice_one _ w).symm)
      have h4 := congrArg (fun p : A i × (Circle × Circle) => slice (T i) w p.2) h3
      dsimp only at h4
      rw [slice_exp_two_pi (hT.isTube i), slice_one, eq_comm, (hT.isTube i).eq_iff] at h4
      exact ⟨rfl, by simpa using h4.2⟩
    have hc (i : ι) : Continuous (slice (T i) 0) :=
      (isSmoothEmbedding_slice (hT.isTube i) 0).isEmbedding.continuous
    have hfst (i : ι) (c₀ : ℂ) : IsNullIn (J.interior M \ X) (T i) c₀ 1 0 := by
      let c : C(Circle, (Xᶜ : Set M)) := ⟨fun z => ⟨slice (T i) 0 (z, 1), hT.notMem i _⟩,
        ((hc i).comp (by fun_prop)).subtype_mk _⟩
      refine isNullIn_of_nullhomotopic (w := 0) (hT.isTube i) (hT.notMem i)
        (mem_gaussLattice.2 ⟨⟨1, by simp⟩, 0, by simp⟩) c (fun s => ?_)
        ((h 0 le_rfl).1.nullhomotopic i c (.inl fun z => rfl)) c₀ 0
      change slice (T i) 0 (Circle.exp (2 * π * s), 1) = _
      simpa using slice_exp_two_pi (hT.isTube i) (s * 1) 0
    have hsnd (i : ι) (c₀ : ℂ) : IsNullIn (J.interior M \ X) (T i) c₀ I 0 := by
      let c : C(Circle, (Xᶜ : Set M)) := ⟨fun z => ⟨slice (T i) 0 (1, z), hT.notMem i _⟩,
        ((hc i).comp (by fun_prop)).subtype_mk _⟩
      refine isNullIn_of_nullhomotopic (w := 0) (hT.isTube i) (hT.notMem i)
        (mem_gaussLattice.2 ⟨⟨0, by simp⟩, 1, by simp⟩) c (fun s => ?_)
        ((h 0 le_rfl).1.nullhomotopic i c (.inr fun z => rfl)) c₀ 0
      change slice (T i) 0 (1, Circle.exp (2 * π * s)) = _
      simpa using slice_exp_two_pi (hT.isTube i) (s * I) 0
    exact ⟨{
      torus := T
      isTube := hT.isTube
      notMem := hT.notMem
      thin := hT.thin
      mem_support := fun i z w hw hz => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 hz
        exact (key i j z w hw hj).2
      mem_disc := fun i w hw => (h w hw).2 i
      disc_eq := fun i j w hw hj => (key i j 0 w hw hj).1
      level := hT.level
      disjoint := hT.disjoint
      null_fst := fun i => hfst i _
      null_snd := fun i => hsnd i _ }⟩

end General

section Discs

open TopologicalFour

variable {ι : Type*} {D : PlumbedDiscs J M ι}

/-- A disc lies in the domain of its thickening. -/
theorem mem_domain (D : PlumbedDiscs J M ι) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    (x, (0 : ℂ)) ∈ Metric.ball (0 : ℂ) 2 ×ˢ Metric.ball (0 : ℂ) D.radius :=
  ⟨mem_ball_zero_iff.2 (hx.trans_lt one_lt_two), Metric.mem_ball_self D.radius_pos⟩

/-- The differential of a thickened disc at a point of the disc. -/
def discDeriv (D : PlumbedDiscs J M ι) (i : ι) (x : ℂ) : ℂ × ℂ →L[ℝ] EM :=
  mfderiv 𝓘(ℝ, ℂ × ℂ) J (D.toFun i) (x, 0)

/-- A thickened disc is differentiable at the points of the disc. -/
theorem hasMFDerivAt_toFun (D : PlumbedDiscs J M ι) (i : ι) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) J (D.toFun i) (x, 0) (discDeriv D i x :) := by
  have h : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) J (D.toFun i) (x, 0) :=
    ((D.contMDiffOn i).contMDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
      (mem_domain D hx))).mdifferentiableAt (by simp)
  exact h.hasMFDerivAt

/-- The differential of a disc of a family of plumbed discs. -/
theorem exists_hasMFDerivAt_disc (D : PlumbedDiscs J M ι) (i : ι) (z : ClosedDisc) :
    ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ, Bijective L ∧
      HasMFDerivAt (𝓡∂ 2) J (fun z : ClosedDisc => D.toFun i (z.val, 0)) z
        ((discDeriv D i z.val).comp ((ContinuousLinearMap.inl ℝ ℂ ℂ).comp L)) := by
  refine ⟨mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ClosedDisc.val z, ClosedDisc.bijective_mfderiv_val z, ?_⟩
  have h1 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ClosedDisc.val z _ :=
    (ClosedDisc.contMDiff_val.mdifferentiableAt (by simp)).hasMFDerivAt
  exact (hasMFDerivAt_toFun D i z.norm_val_le).comp z
    ((ContinuousLinearMap.inl ℝ ℂ ℂ).hasMFDerivAt.comp z h1)

/-- At a double point the fibre of one sheet is tangent to the other sheet. -/
theorem discDeriv_pair {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ D.pairs) (t : ℂ) :
    discDeriv D pq.1.1 pq.1.2 (0, t) =
      discDeriv D pq.2.1 pq.2.2 (sheetFlip (D.sign pq) t, 0) := by
  let F : ℂ →L[ℝ] ℂ := (sheetFlipEquiv (D.sign pq)).toContinuousLinearEquiv.toContinuousLinearMap
  have hF (z : ℂ) : F z = sheetFlip (D.sign pq) z := sheetFlipEquiv_apply _ z
  have hn := D.norm_pairs pq h
  have hr := D.radius_pos
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) J (fun b : ℂ => D.toFun pq.1.1 (pq.1.2, b)) 0
      ((discDeriv D pq.1.1 pq.1.2).comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) :=
    (hasMFDerivAt_toFun D pq.1.1 (by linarith)).comp 0
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) pq.1.2 (0 : ℂ)).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) J (fun b : ℂ => D.toFun pq.2.1 (pq.2.2 + F b, 0)) 0
      ((discDeriv D pq.2.1 pq.2.2).comp ((ContinuousLinearMap.inl ℝ ℂ ℂ).comp F)) := by
    have h3 : HasFDerivAt (fun b : ℂ => (pq.2.2 + F b, (0 : ℂ)))
        ((ContinuousLinearMap.inl ℝ ℂ ℂ).comp F) 0 :=
      (F.hasFDerivAt.const_add pq.2.2).prodMk (hasFDerivAt_const 0 0)
    have h4 : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) J (D.toFun pq.2.1) (pq.2.2 + F 0, 0)
        (discDeriv D pq.2.1 pq.2.2 :) := by
      rw [map_zero, add_zero]
      exact hasMFDerivAt_toFun D pq.2.1 (by linarith)
    exact HasMFDerivAt.comp (f := fun b : ℂ => (pq.2.2 + F b, (0 : ℂ))) 0 h4 h3.hasMFDerivAt
  have h3 : (fun b : ℂ => D.toFun pq.1.1 (pq.1.2, b)) =ᶠ[𝓝 0]
      fun b : ℂ => D.toFun pq.2.1 (pq.2.2 + F b, 0) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with b hb
    have := D.plumbed pq h 0 b (by simpa using hr) (mem_ball_zero_iff.1 hb)
    rwa [add_zero, ← hF, ← hF, map_zero] at this
  have h4 := congrArg (fun B : ℂ →L[ℝ] EM => B t)
    (hasMFDerivAt_unique h1 (h2.congr_of_eventuallyEq h3))
  rw [← hF]
  exact h4

/-- Plumbed discs cross themselves transversely. -/
theorem surjective_sumDeriv_disc (D : PlumbedDiscs J M ι) (i : ι) {a b : ClosedDisc} (hab : a ≠ b)
    (h : D.toFun i (a.val, 0) = D.toFun i (b.val, 0)) :
    Surjective (Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 2) J (fun z : ClosedDisc => D.toFun i (z.val, 0))
      (fun z : ClosedDisc => D.toFun i (z.val, 0)) a b) := by
  obtain ⟨L, hL, ha⟩ := exists_hasMFDerivAt_disc D i a
  obtain ⟨L', hL', hb⟩ := exists_hasMFDerivAt_disc D i b
  have hsum (u v : EuclideanSpace ℝ (Fin 2)) :
      Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 2) J (fun z : ClosedDisc => D.toFun i (z.val, 0))
        (fun z : ClosedDisc => D.toFun i (z.val, 0)) a b (u, v) =
        discDeriv D i a.val (L u, 0) + discDeriv D i b.val (L' v, 0) := by
    rw [Manifold.sumDeriv, ha.mfderiv, hb.mfderiv]
    rfl
  have hsplit (x : ℂ) (y z : ℂ) : discDeriv D i x (y, z) =
      discDeriv D i x (y, 0) + discDeriv D i x (0, z) := by
    rw [← map_add, Prod.mk_add_mk, zero_add, add_zero]
  intro m
  rcases D.eq_cases (mem_closedBall_zero_iff.2 a.norm_val_le)
    (mem_closedBall_zero_iff.2 b.norm_val_le) (by simpa using D.radius_pos)
    (by simpa using D.radius_pos) h with h1 | ⟨pq, hpq, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩
  · exact absurd (ClosedDisc.ext h1.2.1) hab
  all_goals
    rw [sheetFlip_zero, add_zero] at h3 h4
    have hd (t : ℂ) := discDeriv_pair hpq t
    rw [h1, h2, ← h3, ← h4] at hd
  · obtain ⟨⟨x, y⟩, rfl⟩ := (D.bijective_mfderiv i _ (mem_domain D a.norm_val_le)).2 m
    obtain ⟨u, rfl⟩ := hL.2 x
    obtain ⟨v, hv⟩ := hL'.2 (sheetFlip (D.sign pq) y)
    exact ⟨(u, v), by rw [hsum, hv, ← hd, ← hsplit]; rfl⟩
  · obtain ⟨⟨x, y⟩, rfl⟩ := (D.bijective_mfderiv i _ (mem_domain D b.norm_val_le)).2 m
    obtain ⟨v, rfl⟩ := hL'.2 x
    obtain ⟨u, hu⟩ := hL.2 (sheetFlip (D.sign pq) y)
    exact ⟨(u, v), by rw [hsum, hu, ← hd, add_comm, ← hsplit]; rfl⟩

/-- The discs of a family of plumbed discs are immersed. -/
theorem injective_mfderiv_disc (D : PlumbedDiscs J M ι) (i : ι) (a : ClosedDisc) :
    Injective (mfderiv (𝓡∂ 2) J (fun z : ClosedDisc => D.toFun i (z.val, 0)) a) := by
  obtain ⟨L, hL, h⟩ := exists_hasMFDerivAt_disc D i a
  rw [h.mfderiv]
  exact (D.bijective_mfderiv i _ (mem_domain D a.norm_val_le)).1.comp
    ((LinearMap.inl_injective (R := ℝ)).comp hL.1)

/-- The discs of a family of plumbed discs are the images of the closed disc. -/
theorem range_disc (D : PlumbedDiscs J M ι) (i : ι) :
    range (fun z : ClosedDisc => D.toFun i (z.val, 0)) = D.disc i := by
  ext m
  exact ⟨fun ⟨z, hz⟩ => ⟨z.val, mem_closedBall_zero_iff.2 z.norm_val_le, hz⟩,
    fun ⟨x, hx, hm⟩ => ⟨.mk x (mem_closedBall_zero_iff.1 hx), hm⟩⟩

variable [CompleteSpace EM] [IsManifold J ∞ M] [T2Space M] {κ : Type*} {B : κ → Type*}
  {s : ∀ j, B j → M} {X : Set M}

/-- **Dual tori of plumbed discs.** Let plumbed discs be attached to surfaces with union `X`. In a
family of tori dual to the discs, the tori at a fixed level below `0` are dual tori of the discs. -/
theorem isDualTori (hX : ⋃ j, range (s j) = X) (R : DiscEmbedding.DualTori J X D) (hw : w.re < 0) :
    IsDualTori (𝓡∂ 2) J s (fun i (z : ClosedDisc) => D.toFun i (z.val, 0))
      fun i => slice (R.torus i) w :=
  isDualTori_slice hX
    (fun i a => (exists_hasMFDerivAt_disc D i a).choose_spec.2.mdifferentiableAt)
    (injective_mfderiv_disc D) (by simp) (fun i _ _ hab h => surjective_sumDeriv_disc D i hab h)
    (range_disc D) R hw

/-- In a manifold without boundary, a family of tori dual to plumbed discs is a thin family of
framed tori all of whose tori at levels up to `0` are dual tori of the discs, with the common point
over the point `0`. -/
theorem nonempty_dualTori_iff [BoundarylessManifold J M] (hX : ⋃ j, range (s j) = X) :
    Nonempty (DiscEmbedding.DualTori J X D) ↔ ∃ T : ι → ℂ × ℂ → M, IsThinFamily J X T ∧
      ∀ w : ℂ, w.re ≤ 0 →
        IsDualTori (𝓡∂ 2) J s (fun i (z : ClosedDisc) => D.toFun i (z.val, 0))
          (fun i => slice (T i) w) ∧ ∀ i, T i (0, w) ∈ D.disc i :=
  nonempty_dualToriOf_iff hX
    (fun i a => (exists_hasMFDerivAt_disc D i a).choose_spec.2.mdifferentiableAt)
    (injective_mfderiv_disc D) (by simp) (fun i _ _ hab h => surjective_sumDeriv_disc D i hab h)
    (range_disc D)

end Discs

end Published3.Links.DualTori
