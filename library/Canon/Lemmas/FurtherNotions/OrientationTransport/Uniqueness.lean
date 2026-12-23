/-
The orientation transport of a path of self-adjoint Fredholm operators exists and is unique.
-/
import Canon.Lemmas.FurtherNotions.OrientationTransport.Enlarge

/-!
# Existence and uniqueness of the orientation transport

Every continuous path of self-adjoint Fredholm operators has exactly one orientation transport: it
does not depend on the trivialisation of the line bundle of the determinant lines.  Two
trivialisations are compared by the canonical values of their frames.  For one stabiliser the frames
differ by a continuous family of invertible matrices, and both stabilisers are compared with their
sum.

## Main results

* `FurtherNotions.OrientationTransport.exists_isOrientationTransport`: existence.
* `FurtherNotions.OrientationTransport.IsOrientationTransport.unique`: uniqueness.
-/

open Module Set Filter Topology

noncomputable section

namespace FurtherNotions.OrientationTransport

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}
  {V W : Submodule ℝ 𝓗} {n k : ℕ} {v : Basis (Fin n) ℝ V} {F : ℝ → X →L[ℝ] 𝓗} {I : Set ℝ} {t₀ : ℝ}

omit [CompleteSpace 𝓗] in
/-- Vectors of the kernel with invertible coordinates in a frame are a frame. -/
theorem IsFrame.of_det_ne_zero {w a : Fin n → X × V} (hw : IsFrame T V w)
    {l : X × V →L[ℝ] (Fin n → ℝ)} (hl : ∀ i, l (w i) = Pi.single i 1)
    (ha : ∀ i, a i ∈ stabilisedKer T V) (hdet : (Matrix.of fun i k => l (a k) i).det ≠ 0) :
    IsFrame T V a := by
  obtain ⟨b, hb⟩ := hw
  have h1 : b.toMatrix (fun k => (⟨a k, ha k⟩ : stabilisedKer T V)) =
      Matrix.of fun i k => l (a k) i := by
    ext i k
    have h2 := congrArg (fun c => l ((stabilisedKer T V).subtype c) i)
      (b.sum_repr ⟨a k, ha k⟩)
    simp only [map_sum, map_smul, Submodule.subtype_apply, hb, hl, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at h2
    rw [Basis.toMatrix_apply, Matrix.of_apply, ← h2]
  obtain ⟨h2, h3⟩ := (b.is_basis_iff_det).2 (by
    rw [b.det_apply, h1]
    exact hdet.isUnit : IsUnit (b.det fun k => (⟨a k, ha k⟩ : stabilisedKer T V)))
  exact ⟨Basis.mk h2 h3.ge, fun i => by rw [Basis.mk_apply]⟩

variable [CompleteSpace X]

/-- The canonical values of two continuous families of frames for one stabiliser have a ratio of
constant sign. -/
theorem eventually_pos_of_frames (ht₀ : t₀ ∈ I) (hF : ContinuousWithinAt F I t₀)
    (hreg : ∀ t ∈ I, IsSelfAdjointFredholm j (F t))
    (hV : ∀ t ∈ I, Function.Surjective (stabilised (F t) V)) {G G' : ℝ → Fin n → X × V}
    (hG : ContinuousWithinAt G I t₀) (hG' : ContinuousWithinAt G' I t₀) {r r' : ℝ → ℝ}
    (hr : ∀ᶠ t in 𝓝[I] t₀, r t ≠ 0 ∧ HasFrameValue j (F t) v (G t) (r t))
    (hr' : ∀ᶠ t in 𝓝[I] t₀, r' t ≠ 0 ∧ HasFrameValue j (F t) v (G' t) (r' t)) :
    ∀ᶠ t in 𝓝[I] t₀, 0 < r t * r' t * (r t₀ * r' t₀) := by
  have hfin : FiniteDimensional ℝ V := Module.Finite.of_basis v
  obtain ⟨hr0, e, -, he, -, -⟩ := hr.self_of_nhdsWithin ht₀
  obtain ⟨hr0', -⟩ := hr'.self_of_nhdsWithin ht₀
  obtain ⟨E, l, -, hE⟩ := exists_isFrame (hV t₀ ht₀) e
  set d : (Fin n → X × V) → ℝ := fun w => (Matrix.of fun i k => l (w k) i).det
  have hd : Continuous d := Continuous.matrix_det (continuous_matrix fun i k =>
    (continuous_apply i).comp (l.continuous.comp (continuous_apply k)))
  have key : ∀ᶠ t in 𝓝[I] t₀, ∃ ρ, ρ ≠ 0 ∧ r t = d (G t) * ρ ∧ r' t = d (G' t) * ρ := by
    filter_upwards [hF.eventually hE, hr, hr', self_mem_nhdsWithin] with t h1 h2 h3 ht
    obtain ⟨ρ, hρ0, hρ⟩ := h1.2.2.1.exists_hasFrameValue (hreg t ht) (hV t ht) v
    obtain ⟨b, -, hb, -, -⟩ := id h2.2
    obtain ⟨b', -, hb', -, -⟩ := id h3.2
    exact ⟨ρ, hρ0, h2.2.unique (hρ.change ⟨b, hb⟩ h1.2.2.2) (hV t ht),
      h3.2.unique (hρ.change ⟨b', hb'⟩ h1.2.2.2) (hV t ht)⟩
  obtain ⟨ρ₀, hρ₀, h1, h2⟩ := key.self_of_nhdsWithin ht₀
  have hpos : 0 < d (G t₀) * d (G' t₀) * (d (G t₀) * d (G' t₀)) := by
    refine mul_self_pos.2 (mul_ne_zero ?_ ?_)
    · exact fun h => hr0 (by rw [h1, h, zero_mul])
    · exact fun h => hr0' (by rw [h2, h, zero_mul])
  have hc : Tendsto (fun t => d (G t) * d (G' t) * (d (G t₀) * d (G' t₀))) (𝓝[I] t₀)
      (𝓝 (d (G t₀) * d (G' t₀) * (d (G t₀) * d (G' t₀)))) :=
    (((hd.tendsto _).comp hG.tendsto).mul ((hd.tendsto _).comp hG'.tendsto)).mul_const _
  filter_upwards [key, hc.eventually (lt_mem_nhds hpos)] with t ⟨ρ, hρ, h3, h4⟩ h5
  rw [h1, h2, h3, h4]
  have h6 : 0 < ρ ^ 2 * ρ₀ ^ 2 := by positivity
  linear_combination mul_pos h5 h6

/-- The canonical values of continuous families of frames for a stabiliser and for a larger one have
a ratio of constant sign. -/
theorem eventually_pos_of_le (hVW : V ≤ W) {w : Basis (Fin (n + k)) ℝ W}
    {y : Basis (Fin k) ℝ (W ⧸ V.submoduleOf W)}
    (hwv : ∀ i, w (Fin.castAdd k i) = Submodule.inclusion hVW (v i))
    (hwy : ∀ l, (V.submoduleOf W).mkQ (w (Fin.natAdd n l)) = y l) (ht₀ : t₀ ∈ I)
    (hF : ContinuousWithinAt F I t₀) (hreg : ∀ t ∈ I, IsSelfAdjointFredholm j (F t))
    (hV : ∀ t ∈ I, Function.Surjective (stabilised (F t) V)) {G : ℝ → Fin n → X × V}
    {H : ℝ → Fin (n + k) → X × W} (hG : ContinuousWithinAt G I t₀)
    (hH : ContinuousWithinAt H I t₀) {r R : ℝ → ℝ}
    (hr : ∀ᶠ t in 𝓝[I] t₀, r t ≠ 0 ∧ HasFrameValue j (F t) v (G t) (r t))
    (hR : ∀ᶠ t in 𝓝[I] t₀, R t ≠ 0 ∧ HasFrameValue j (F t) w (H t) (R t)) :
    ∀ᶠ t in 𝓝[I] t₀, 0 < r t * R t * (r t₀ * R t₀) := by
  have hfin : FiniteDimensional ℝ V := Module.Finite.of_basis v
  have hfin' : FiniteDimensional ℝ W := Module.Finite.of_basis w
  have hW : ∀ t ∈ I, Function.Surjective (stabilised (F t) W) := fun t ht =>
    surjective_stabilised_mono hVW (hV t ht)
  obtain ⟨hr0, e, -, he, -, -⟩ := hr.self_of_nhdsWithin ht₀
  obtain ⟨e', he1, he2⟩ := exists_extend_frame hVW (hV t₀ ht₀) e y
  obtain ⟨E, l, hET, hE⟩ := exists_isFrame (hW t₀ ht₀) e'
  -- the extension of the frames for `V`
  set c : ℝ → Fin k → X × W := fun t i => E (F t) (Fin.natAdd n i)
  set K : ℝ → Fin (n + k) → X × W := fun t => Fin.append (fun i => inclPair hVW (G t i)) (c t)
  have hincl : Continuous (inclPair hVW : X × V → X × W) :=
    continuous_fst.prodMk ((LinearMap.continuous_of_finiteDimensional
      (Submodule.inclusion hVW)).comp continuous_snd)
  have hEc : Tendsto (fun t => E (F t)) (𝓝[I] t₀) (𝓝 (E (F t₀))) :=
    hE.self_of_nhds.1.tendsto.comp hF.tendsto
  have hKc : ContinuousWithinAt K I t₀ := by
    refine tendsto_pi_nhds.2 (Fin.addCases (fun i => ?_) fun i => ?_)
    · simp only [K, Fin.append_left]
      exact (hincl.tendsto _).comp ((tendsto_pi_nhds.1 hG.tendsto) i)
    · simp only [K, Fin.append_right]
      exact (tendsto_pi_nhds.1 hEc) _
  have hK0 : ∀ i, K t₀ i = e' i := Fin.addCases (fun i => by
    simp only [K, Fin.append_left, he1, he]) fun i => by simp only [K, c, Fin.append_right, hET]
  have hlK : ∀ᶠ t in 𝓝[I] t₀, (Matrix.of fun i m => l (K t m) i).det ≠ 0 := by
    have h1 : Continuous fun w : Fin (n + k) → X × W => (Matrix.of fun i m => l (w m) i).det :=
      Continuous.matrix_det (continuous_matrix fun i m =>
        (continuous_apply i).comp (l.continuous.comp (continuous_apply m)))
    refine ((h1.tendsto _).comp hKc.tendsto).eventually_ne ?_
    have h2 : (Matrix.of fun i m => l (K t₀ m) i) = (1 : Matrix (Fin (n + k)) (Fin (n + k)) ℝ) := by
      ext i m
      rw [Matrix.of_apply, hK0, ← hET, hE.self_of_nhds.2.2.2, Pi.single_apply, Matrix.one_apply]
    rw [h2, Matrix.det_one]
    exact one_ne_zero
  have hKf : ∀ᶠ t in 𝓝[I] t₀, ∃ ρ, ρ ≠ 0 ∧ HasFrameValue j (F t) w (K t) ρ := by
    filter_upwards [hlK, hF.eventually hE, hr, self_mem_nhdsWithin] with t h1 h2 h3 ht
    obtain ⟨f, -, hf, -, -⟩ := h3.2
    obtain ⟨f', hf'⟩ := id h2.2.2.1
    refine (h2.2.2.1.of_det_ne_zero h2.2.2.2 (Fin.addCases (fun i => ?_) fun i => ?_)
      h1).exists_hasFrameValue (hreg t ht) (hW t ht) w
    · simp only [K, Fin.append_left, ← hf]
      exact inclPair_mem (f i).2
    · simp only [K, c, Fin.append_right, ← hf']
      exact (f' _).2
  have := nhdsWithin_neBot_of_mem ht₀
  obtain ⟨ρ, hρ⟩ := hKf.choice
  -- the determinant of the new vectors
  set D : ℝ → ℝ := fun t => y.det fun i => (V.submoduleOf W).mkQ (c t i).2
  have hD0 : D t₀ = 1 := by
    have h1 : (fun i => (V.submoduleOf W).mkQ (c t₀ i).2) = y := funext fun i => by
      rw [← he2, ← hET]
    simp only [D, h1, y.det_self]
  have hD : ∀ᶠ t in 𝓝[I] t₀, 0 < D t := by
    have h1 : Tendsto D (𝓝[I] t₀) (𝓝 (D t₀)) := ((continuous_det_mkQ (X := X) y).tendsto _).comp
      (tendsto_pi_nhds.2 fun i => (tendsto_pi_nhds.1 hEc) _)
    exact h1.eventually (lt_mem_nhds (by rw [hD0]; exact one_pos))
  set σ : ℝ := (-1) ^ (n * (n + 1) / 2)
  set σ' : ℝ := (-1) ^ ((n + k) * (n + k + 1) / 2)
  have hσ : σ * σ = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hσ' : σ' * σ' = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hval : ∀ᶠ t in 𝓝[I] t₀, ρ t = σ' * σ * r t * D t := by
    filter_upwards [hr, hρ, self_mem_nhdsWithin] with t h1 h2 ht
    have h3 := h1.2.eq_of_append hVW (hV t ht) hwv hwy h2.2
    linear_combination σ' * h3 - ρ t * hσ'
  filter_upwards [eventually_pos_of_frames ht₀ hF hreg hW hH hKc hR hρ, hval, hD] with t h1 h2 h3
  have h6 := hval.self_of_nhdsWithin ht₀
  rw [hD0, mul_one] at h6
  rw [h2, h6] at h1
  refine (mul_pos_iff_of_pos_left h3).1 ?_
  linear_combination h1 + D t * (r t * R t * (r t₀ * R t₀)) * (hσ + σ * σ * hσ')

variable {α β : ℝ} {ε ε' : ℤ}

/-- The ratio of the canonical values of frames for a stabiliser and for a larger one has the same
sign at both ends of a path. -/
theorem pos_of_le (hαβ : α ≤ β) (hF : ContinuousOn F (Icc α β))
    (hreg : ∀ t ∈ Icc α β, IsSelfAdjointFredholm j (F t)) (hVW : V ≤ W)
    (hV : ∀ t ∈ Icc α β, Function.Surjective (stabilised (F t) V)) {N : ℕ} {u : Basis (Fin N) ℝ W}
    {G : ℝ → Fin n → X × V} {H : ℝ → Fin N → X × W} (hG : ContinuousOn G (Icc α β))
    (hH : ContinuousOn H (Icc α β)) {r R : ℝ → ℝ}
    (hr : ∀ t ∈ Icc α β, r t ≠ 0 ∧ HasFrameValue j (F t) v (G t) (r t))
    (hR : ∀ t ∈ Icc α β, R t ≠ 0 ∧ HasFrameValue j (F t) u (H t) (R t)) :
    0 < r α * R α * (r β * R β) := by
  have hfin : FiniteDimensional ℝ W := Module.Finite.of_basis u
  obtain ⟨k, w, y, hwv, hwy⟩ := exists_extend_basis hVW v
  obtain rfl : N = n + k := (finrank_eq_of_basis u).symm.trans (finrank_eq_of_basis w)
  set d := w.det u
  have hd : d ≠ 0 := (w.isUnit_det u).ne_zero
  have hR' : ∀ t ∈ Icc α β, d * R t ≠ 0 ∧ HasFrameValue j (F t) w (H t) (d * R t) := fun t ht =>
    ⟨mul_ne_zero hd (hR t ht).1, (hR t ht).2.change_basis w⟩
  have key : 0 < r α * (d * R α) * (r β * (d * R β)) := by
    refine isPreconnected_Icc.induction₂ (fun x y => 0 < r x * (d * R x) * (r y * (d * R y)))
      (fun t₀ ht₀ => ?_) (fun x y z _ hy _ hxy hyz => ?_) (fun x y _ _ hxy => by rwa [mul_comm])
      (left_mem_Icc.2 hαβ) (right_mem_Icc.2 hαβ)
    · refine (eventually_pos_of_le hVW hwv hwy ht₀ (hF t₀ ht₀) hreg hV (hG t₀ ht₀) (hH t₀ ht₀)
        (eventually_nhdsWithin_of_forall hr) (eventually_nhdsWithin_of_forall hR')).mono
        fun t ht => ?_
      rwa [mul_comm]
    · have h1 := mul_pos hxy hyz
      have h2 : 0 < (r y * (d * R y)) * (r y * (d * R y)) :=
        mul_self_pos.2 (mul_ne_zero (hr y hy).1 (hR' y hy).1)
      refine (mul_pos_iff_of_pos_right h2).1 ?_
      linarith
  have h1 : 0 < d * d := mul_self_pos.2 hd
  refine (mul_pos_iff_of_pos_left h1).1 ?_
  linarith

/-- The orientation transport by a continuous family of frames: the sign of the ratio of their
canonical values at the ends. -/
theorem HasFrameValue.isOrientationTransport (hαβ : α ≤ β) (hF : ContinuousOn F (Icc α β))
    (hreg : ∀ t ∈ Icc α β, IsSelfAdjointFredholm j (F t))
    (hV : ∀ t ∈ Icc α β, Function.Surjective (stabilised (F t) V)) {G : ℝ → Fin n → X × V}
    (hG : ContinuousOn G (Icc α β)) (hGf : ∀ t ∈ Icc α β, IsFrame (F t) V (G t)) {r₀ r₁ : ℝ}
    (h₀ : HasFrameValue j (F α) v (G α) r₀) (h₁ : HasFrameValue j (F β) v (G β) r₁) :
    IsOrientationTransport j F hαβ (SignType.sign (r₁ / r₀)) := by
  have hα := left_mem_Icc.2 hαβ
  have hβ := right_mem_Icc.2 hαβ
  choose b hb using fun t : Icc α β => hGf t t.2
  choose s r hr0 hs hr using fun t : Icc α β =>
    exists_hasCanonicalValue (hreg t t.2) (hV t t.2) (b t) v
  rw [h₀.unique ⟨b ⟨α, hα⟩, _, hb ⟨α, hα⟩, hs ⟨α, hα⟩, hr ⟨α, hα⟩⟩ (hV α hα),
    h₁.unique ⟨b ⟨β, hβ⟩, _, hb ⟨β, hβ⟩, hs ⟨β, hβ⟩, hr ⟨β, hβ⟩⟩ (hV β hβ)]
  refine ⟨hF, hreg, s, _, _, ⟨V, _, _, v, b, fun _ => 1, fun t => hV t t.2, fun i => ?_,
    continuous_const, fun _ => one_ne_zero, fun t => by rw [one_smul]; exact hs t⟩, hr ⟨α, hα⟩,
    hr ⟨β, hβ⟩, rfl⟩
  simp only [hb]
  exact (continuous_apply i).comp (continuousOn_iff_continuous_domRestrict.1 hG)

omit [CompleteSpace X] in
/-- **Existence**: a continuous path of self-adjoint Fredholm operators has an orientation
transport. -/
theorem exists_isOrientationTransport (hαβ : α ≤ β) (hF : ContinuousOn F (Icc α β))
    (hreg : ∀ t ∈ Icc α β, IsSelfAdjointFredholm j (F t)) :
    ∃ ε, IsOrientationTransport j F hαβ ε := by
  have hα := left_mem_Icc.2 hαβ
  have hβ := right_mem_Icc.2 hαβ
  have := (hreg α hα).completeSpace
  obtain ⟨V, hfin, hV⟩ := exists_stabiliser hF hreg
  obtain ⟨G, hG, hGf⟩ := exists_continuousOn_isFrame hαβ hF hreg hV rfl
  obtain ⟨r₀, -, h₀⟩ := (hGf α hα).exists_hasFrameValue (hreg α hα) (hV α hα) (finBasis ℝ V)
  obtain ⟨r₁, -, h₁⟩ := (hGf β hβ).exists_hasFrameValue (hreg β hβ) (hV β hβ) (finBasis ℝ V)
  exact ⟨_, h₀.isOrientationTransport hαβ hF hreg hV hG hGf h₁⟩

omit [CompleteSpace X] in
/-- The orientation transport in terms of a frame. -/
theorem IsOrientationTransport.exists_frame {hαβ : α ≤ β} (h : IsOrientationTransport j F hαβ ε) :
    ∃ (V : Submodule ℝ 𝓗) (n : ℕ) (v : Basis (Fin n) ℝ V) (G : ℝ → Fin n → X × V) (r : ℝ → ℝ),
      (∀ t ∈ Icc α β, Function.Surjective (stabilised (F t) V)) ∧ ContinuousOn G (Icc α β) ∧
        (∀ t ∈ Icc α β, r t ≠ 0 ∧ HasFrameValue j (F t) v (G t) (r t)) ∧
        ε = SignType.sign (r α * r β) := by
  obtain ⟨hF, hreg, s, r₀, r₁, ⟨V, m, n, v, e, c, hV, he, hc, hc0, hs⟩, h₀, h₁, rfl⟩ := h
  have hα := left_mem_Icc.2 hαβ
  have hβ := right_mem_Icc.2 hαβ
  have := (hreg α hα).completeSpace
  have hfin : FiniteDimensional ℝ V := Module.Finite.of_basis v
  obtain rfl : m = n := by
    obtain ⟨p, q, -, -, b, v', -⟩ := exists_isAdapted (hreg α hα) (hV ⟨α, hα⟩)
    rw [← finrank_eq_of_basis (e ⟨α, hα⟩), finrank_eq_of_basis b, Nat.add_comm,
      ← finrank_eq_of_basis v', finrank_eq_of_basis v]
  set G : ℝ → Fin m → X × V := IccExtend hαβ fun t i => (e t i : X × V)
  have hG : ∀ t (ht : t ∈ Icc α β) i, (e ⟨t, ht⟩ i : X × V) = G t i := fun t ht i =>
    (congrFun (IccExtend_of_mem hαβ (fun t i => (e t i : X × V)) ht) i).symm
  choose! r hr using fun t (ht : t ∈ Icc α β) => IsFrame.exists_hasFrameValue
    ⟨e ⟨t, ht⟩, hG t ht⟩ (hreg t ht) (hV ⟨t, ht⟩) v
  have hval : ∀ t (ht : t ∈ Icc α β) (ρ : ℝ), HasCanonicalValue j (F t) (s ⟨t, ht⟩) ρ →
      ρ = c ⟨t, ht⟩ * r t := fun t ht ρ hρ => by
    have h2 := (hs ⟨t, ht⟩).smul (c ⟨t, ht⟩)⁻¹
    rw [smul_smul, inv_mul_cancel₀ (hc0 _), one_smul] at h2
    rw [← HasFrameValue.unique ⟨e ⟨t, ht⟩, _, hG t ht, h2, hρ.smul _⟩ (hr t ht).2 (hV ⟨t, ht⟩),
      mul_inv_cancel_left₀ (hc0 _)]
  have hpos : 0 < c ⟨α, hα⟩ * c ⟨β, hβ⟩ := by
    have := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_Icc (a := α) (b := β))
    by_contra h
    have h2 : (0 : ℝ) ∈ range c := by
      rcases mul_nonpos_iff.1 (not_lt.1 h) with h2 | h2
      · exact mem_range_of_exists_le_of_exists_ge hc ⟨_, h2.2⟩ ⟨_, h2.1⟩
      · exact mem_range_of_exists_le_of_exists_ge hc ⟨_, h2.1⟩ ⟨_, h2.2⟩
    obtain ⟨t, ht⟩ := h2
    exact hc0 t ht
  refine ⟨V, m, v, G, r, fun t ht => hV ⟨t, ht⟩, (continuous_pi he).Icc_extend'.continuousOn, hr,
    ?_⟩
  have h2 : r₁ / r₀ = r α * r β * (c ⟨α, hα⟩ * c ⟨β, hβ⟩ / (c ⟨α, hα⟩ * r α) ^ 2) := by
    have h3 := (hr α hα).1
    have h4 := hc0 ⟨α, hα⟩
    rw [hval α hα r₀ h₀, hval β hβ r₁ h₁]
    field_simp
  have h3 : 0 < (c ⟨α, hα⟩ * r α) ^ 2 := by
    have h3 := (hr α hα).1
    have h4 := hc0 ⟨α, hα⟩
    positivity
  rw [h2, sign_mul, sign_pos (div_pos hpos h3), mul_one]

omit [CompleteSpace X] in
/-- **Uniqueness**: the orientation transport does not depend on the trivialisation. -/
theorem IsOrientationTransport.unique {hαβ : α ≤ β} (h : IsOrientationTransport j F hαβ ε)
    (h' : IsOrientationTransport j F hαβ ε') : ε = ε' := by
  have hreg := h.2.1
  have hF := h.1
  have := (hreg α (left_mem_Icc.2 hαβ)).completeSpace
  obtain ⟨V, n, v, G, r, hV, hG, hr, rfl⟩ := h.exists_frame
  obtain ⟨V', n', v', G', r', hV', hG', hr', rfl⟩ := h'.exists_frame
  have hfin : FiniteDimensional ℝ V := Module.Finite.of_basis v
  have hfin' : FiniteDimensional ℝ V' := Module.Finite.of_basis v'
  have hW : ∀ t ∈ Icc α β, Function.Surjective (stabilised (F t) (V ⊔ V')) := fun t ht =>
    surjective_stabilised_mono le_sup_left (hV t ht)
  obtain ⟨H, hH, hHf⟩ := exists_continuousOn_isFrame hαβ hF hreg hW rfl
  choose! R hR using fun t (ht : t ∈ Icc α β) =>
    (hHf t ht).exists_hasFrameValue (hreg t ht) (hW t ht) (finBasis ℝ (V ⊔ V' : Submodule ℝ 𝓗))
  have h1 := pos_of_le hαβ hF hreg le_sup_left hV hG hH hr hR
  have h2 := pos_of_le hαβ hF hreg le_sup_right hV' hG' hH hr' hR
  have h3 : ∀ x y : ℝ, 0 < x * y → SignType.sign x = SignType.sign y := fun x y hxy => by
    rcases mul_pos_iff.1 hxy with h3 | h3
    · rw [sign_pos h3.1, sign_pos h3.2]
    · rw [sign_neg h3.1, sign_neg h3.2]
  rw [h3 (r α * r β) (R α * R β) (by linarith), h3 (r' α * r' β) (R α * R β) (by linarith)]

end FurtherNotions.OrientationTransport
