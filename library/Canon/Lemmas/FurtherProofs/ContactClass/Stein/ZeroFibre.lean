/-
The zero fibre of a function on a Stein domain has a product structure.
-/
import Canon.Lemmas.Manifold.NormalisedField
import Canon.Lemmas.Manifold.RegularLevelTube.Tube
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.FieldGluing
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.LefschetzFlow

/-!
# Tubes of zero fibres

Let `F` be a smooth complex function on a real four-manifold that has no critical points on its
zero fibre in the compact domain `{ρ ≤ c}`, and let the fibre meet the boundary transversally.
Then the zero fibre has a product structure `FurtherProofs.ContactClass.ZeroFibreTube`.

The discs are swept out by the flows of two fields with compact support, which move `F` in the
directions `1` and `I`.  Near the boundary of the fibre they keep `ρ - ‖F‖² / 2`.

## Main results

* `FurtherProofs.ContactClass.exists_dualFields`: the two fields.
* `FurtherProofs.ContactClass.exists_discMap`: the maps that their flows give.
* `FurtherProofs.ContactClass.nonempty_zeroFibreTube`: the product structure.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace FurtherProofs.ContactClass

section Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Where the field moves a function at a constant rate, the function is affine along the integral
curves. -/
theorem apply_eq_add_mul_of_isMIntegralCurve {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {X : (x : M) → TangentSpace I x} {γ : ℝ → M} (hγ : IsMIntegralCurve γ X) {k t : ℝ}
    (h : ∀ s ∈ uIcc 0 t, (mfderiv I 𝓘(ℝ, ℝ) f (γ s) (X (γ s)) : ℝ) = k) :
    f (γ t) = f (γ 0) + t * k := by
  have h1 : ∀ s ∈ uIcc 0 t,
      HasDerivWithinAt (fun s => f (γ s) - s * k) (k - 1 * k) (uIcc 0 t) s := by
    intro s hs
    have h2 : HasDerivAt (fun t => f (γ t)) (mfderiv I 𝓘(ℝ, ℝ) f (γ s) (X (γ s)) : ℝ) s :=
      Manifold.hasDerivAt_comp_of_hasMFDerivAt ((hf _).mdifferentiableAt (by simp)) (hγ s)
    rw [h s hs] at h2
    exact (h2.sub ((hasDerivAt_id s).mul_const k)).hasDerivWithinAt
  have h2 := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le h1 (C := 0)
    (fun _ _ => by simp) left_mem_uIcc right_mem_uIcc
  simp only [zero_mul, norm_le_zero_iff] at h2
  linarith

/-- **Dual fields.**  Let the differentials of two functions be independent on the compact set `Z`,
and those of three on the compact subset `K`.  Then there are fields with compact support that move
one of the first two functions at unit speed near `Z` and keep the third near `K`. -/
theorem exists_dualFields [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    [LocallyCompactSpace M] {f : Fin 3 → M → ℝ} (hf : ∀ l, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f l))
    {Z K : Set M} (hZ : IsCompact Z) (hK : IsCompact K) (hKZ : K ⊆ Z)
    (h2 : ∀ x ∈ Z, ∀ w : Fin 2 → ℝ, ∃ v : TangentSpace I x,
      ∀ l : Fin 2, mfderiv I 𝓘(ℝ, ℝ) (f l.castSucc) x v = w l)
    (h3 : ∀ x ∈ K, ∀ w : Fin 3 → ℝ, ∃ v : TangentSpace I x,
      ∀ l, mfderiv I 𝓘(ℝ, ℝ) (f l) x v = w l) :
    ∃ N W : Set M, IsOpen N ∧ IsOpen W ∧ K ⊆ N ∧ Z ⊆ W ∧
      ∀ i : Fin 2, ∃ X : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)) ∧
        (∃ K', IsCompact K' ∧ ∀ x ∉ K', X x = 0) ∧
        (∀ x ∈ W, ∀ l : Fin 2, (mfderiv I 𝓘(ℝ, ℝ) (f l.castSucc) x (X x) : ℝ) =
          (Pi.single i 1 : Fin 2 → ℝ) l) ∧
        ∀ x ∈ N, (mfderiv I 𝓘(ℝ, ℝ) (f (Fin.last 2)) x (X x) : ℝ) = 0 := by
  obtain ⟨L₂, hL₂, hZL, hL₂'⟩ := exists_compact_between hZ
    (Manifold.isOpen_setOf_surjective_mfderiv (I := I) fun l : Fin 2 => hf l.castSucc) h2
  obtain ⟨L₃, hL₃, hKL, hL₃'⟩ := exists_compact_between hK
    (Manifold.isOpen_setOf_surjective_mfderiv (I := I) hf) h3
  refine ⟨interior L₂ ∩ interior L₃, interior L₂, isOpen_interior.inter isOpen_interior,
    isOpen_interior, fun x hx => ⟨hZL (hKZ hx), hKL hx⟩, hZL, fun i => ?_⟩
  let t : (x : M) → Set (TangentSpace I x) := fun x =>
    {v | (∀ l : Fin 2, (mfderiv I 𝓘(ℝ, ℝ) (f l.castSucc) x v : ℝ) =
      (Pi.single i 1 : Fin 2 → ℝ) l) ∧
        (x ∈ L₃ → (mfderiv I 𝓘(ℝ, ℝ) (f (Fin.last 2)) x v : ℝ) = 0)}
  have ht : ∀ x ∈ L₂, Convex ℝ (t x) := by
    intro x _ v hv u hu a b _ _ hab
    refine ⟨fun l => ?_, fun hx => ?_⟩
    · rw [map_add, map_smul, map_smul, hv.1 l, hu.1 l]
      exact Convex.combo_self hab _
    · rw [map_add, map_smul, map_smul, hv.2 hx, hu.2 hx]
      exact Convex.combo_self hab _
  obtain ⟨X, hX, hX', hXt⟩ := exists_field_of_isCompact hL₂ ht fun x₀ hx₀ => by
    by_cases hx : x₀ ∈ L₃
    · obtain ⟨U, hU, h⟩ := Manifold.exists_local_fields_mfderiv_eq_single hf (hL₃' hx)
      obtain ⟨s, hs, hs'⟩ := h i.castSucc
      have h1 : ∀ l : Fin 2, (Pi.single i.castSucc 1 : Fin 3 → ℝ) l.castSucc =
          (Pi.single i 1 : Fin 2 → ℝ) l := fun l => by simp [Pi.single_apply]
      exact ⟨U, hU, s, hs, fun y hy => ⟨fun l => (hs' y hy.1 l.castSucc).trans (h1 l), fun _ =>
        (hs' y hy.1 (Fin.last 2)).trans (Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne' _)⟩⟩
    · obtain ⟨U, hU, h⟩ := Manifold.exists_local_fields_mfderiv_eq_single
        (fun l : Fin 2 => hf l.castSucc) (hL₂' hx₀)
      obtain ⟨s, hs, hs'⟩ := h i
      exact ⟨U ∩ L₃ᶜ, Filter.inter_mem hU (hL₃.isClosed.isOpen_compl.mem_nhds hx), s,
        hs.mono inter_subset_left, fun y hy => ⟨hs' y hy.1.1, fun h => (hy.1.2 h).elim⟩⟩
  exact ⟨X, hX, hX', fun x hx => (hXt x (interior_subset hx)).1,
    fun x hx => (hXt x (interior_subset hx.1)).2 (interior_subset hx.2)⟩

end Fields

/-- A property that holds on a compact set for the parameter zero holds near the set for small
parameters. -/
theorem exists_forall_norm_lt {V : Type*} [TopologicalSpace V] {Z : Set V} (hZ : IsCompact Z)
    {S : Set (V × ℂ)} (hS : IsOpen S) (h : ∀ z ∈ Z, (z, 0) ∈ S) :
    ∃ δ > 0, ∃ U, IsOpen U ∧ Z ⊆ U ∧ ∀ z ∈ U, ∀ w : ℂ, ‖w‖ < δ → (z, w) ∈ S := by
  obtain ⟨U, u, hU, hu, hZU, h0, hS'⟩ := generalized_tube_lemma hZ (t := {(0 : ℂ)})
    isCompact_singleton hS (by rintro ⟨z, w⟩ ⟨hz, rfl⟩; exact h z hz)
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hu 0 (h0 rfl)
  exact ⟨δ, hδ, U, hU, hZU, fun z hz w hw => hS' ⟨hz, hb (mem_ball_zero_iff.2 hw)⟩⟩

/-- The modulus of a complex number grows with those of its parts. -/
theorem norm_mk_le {a b a' b' : ℝ} (ha : |a| ≤ |a'|) (hb : |b| ≤ |b'|) :
    ‖(⟨a, b⟩ : ℂ)‖ ≤ ‖(⟨a', b'⟩ : ℂ)‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  simp only [Complex.normSq_mk, ← sq]
  exact add_le_add (sq_le_sq.2 ha) (sq_le_sq.2 hb)

section DiscMap

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] {F : V → ℂ}

/-- The differential of a real linear function of `F`. -/
theorem mfderiv_clm_comp (hF : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ F) (L : ℂ →L[ℝ] ℝ) (x : V)
    (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :
    (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) (fun x => L (F x)) x v : ℝ) =
      L (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F x v : ℂ) := by
  have h := HasMFDerivAt.comp x (L.hasMFDerivAt (x := F x))
    ((hF x).mdifferentiableAt (by simp)).hasMFDerivAt
  exact congrArg (fun A : ℂ × ℂ →L[ℝ] ℝ => A v) h.mfderiv

variable [T2Space V] [IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ V] {ρ : V → ℝ} {c : ℝ}

/-- **The discs and their centres.**  Near the zero fibre the map `P` moves the function by the
parameter, and `Q` moves the point back.  Near the boundary of the fibre `P` keeps
`ρ - ‖F‖² / 2`. -/
theorem exists_discMap (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ) (hK : IsCompact {x | ρ x ≤ c})
    (hF : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ F)
    (hsurj : ∀ x, F x = 0 → ρ x ≤ c →
      Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F x))
    (hout : ∀ x, F x = 0 → ρ x = c → ∃ v : TangentSpace 𝓘(ℝ, ℂ × ℂ) x,
      mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F x v = 0 ∧
        0 < (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ x v)) :
    ∃ P Q : V × ℂ → V, ContMDiff (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞ P ∧
      ContMDiff (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞ Q ∧
      (∀ z, P (z, 0) = z) ∧ (∀ z, Q (z, 0) = z) ∧
      (∀ x w, P (Q (x, w), w) = x) ∧ (∀ z w, Q (P (z, w), w) = z) ∧
      ∃ δ > 0, ∃ U N : Set V, IsOpen U ∧ IsOpen N ∧ (∀ x, F x = 0 → ρ x ≤ c → x ∈ U) ∧
        (∀ x, F x = 0 → ρ x = c → x ∈ N) ∧
        (∀ z ∈ U, ∀ w : ℂ, ‖w‖ < δ → F (P (z, w)) = F z + w ∧ F (Q (z, w)) = F z - w) ∧
        ∀ z ∈ N, ∀ w : ℂ, ‖w‖ < δ →
          ρ (P (z, w)) - ‖F (P (z, w))‖ ^ 2 / 2 = ρ z - ‖F z‖ ^ 2 / 2 := by
  have : LocallyCompactSpace V := ChartedSpace.locallyCompactSpace (ℂ × ℂ) V
  let f : Fin 3 → V → ℝ := ![fun x => Complex.reCLM (F x), fun x => Complex.imCLM (F x),
    fun x => ρ x - ‖F x‖ ^ 2 / 2]
  have hsq : ContDiff ℝ ∞ fun z : ℂ => ‖z‖ ^ 2 / 2 := (contDiff_norm_sq ℝ).div_const 2
  have hf : ∀ l, ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ (f l) := by
    intro l
    fin_cases l
    · exact Complex.reCLM.contMDiff.comp hF
    · exact Complex.imCLM.contMDiff.comp hF
    · exact hρ.sub (hsq.contMDiff.comp hF)
  have hZ : IsCompact {x | F x = 0 ∧ ρ x ≤ c} :=
    hK.inter_left (isClosed_eq hF.continuous continuous_const)
  have hK' : IsCompact {x | F x = 0 ∧ ρ x = c} := by
    refine hK.of_isClosed_subset ((isClosed_eq hF.continuous continuous_const).inter
      (isClosed_eq hρ.continuous continuous_const)) fun x hx => hx.2.le
  have h2 : ∀ x ∈ {x | F x = 0 ∧ ρ x ≤ c}, ∀ w : Fin 2 → ℝ,
      ∃ v : TangentSpace 𝓘(ℝ, ℂ × ℂ) x,
        ∀ l : Fin 2, mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) (f l.castSucc) x v = w l := by
    intro x hx w
    obtain ⟨v, hv⟩ := hsurj x hx.1 hx.2 (⟨w 0, w 1⟩ : ℂ)
    refine ⟨v, fun l => ?_⟩
    fin_cases l
    · refine (mfderiv_clm_comp hF Complex.reCLM x v).trans ?_
      rw [hv]
      rfl
    · refine (mfderiv_clm_comp hF Complex.imCLM x v).trans ?_
      rw [hv]
      rfl
  have h3 : ∀ x ∈ {x | F x = 0 ∧ ρ x = c}, ∀ w : Fin 3 → ℝ,
      ∃ v : TangentSpace 𝓘(ℝ, ℂ × ℂ) x,
        ∀ l, mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) (f l) x v = w l := by
    intro x hx w
    obtain ⟨v, hv⟩ := h2 x ⟨hx.1, hx.2.le⟩ fun l => w l.castSucc
    obtain ⟨u, hu, hu'⟩ := hout x hx.1 hx.2
    have hsq0 : fderiv ℝ (fun z : ℂ => ‖z‖ ^ 2 / 2) (F x) = 0 := by
      rw [hx.1]
      exact IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun z => by simp; positivity)
    have hd := HasMFDerivAt.sub ((hρ x).mdifferentiableAt (by simp)).hasMFDerivAt
      (HasMFDerivAt.comp x (hsq.differentiable (by simp) (F x)).hasFDerivAt.hasMFDerivAt
        ((hF x).mdifferentiableAt (by simp)).hasMFDerivAt)
    rw [hsq0] at hd
    let D : Fin 3 → (ℂ × ℂ →L[ℝ] ℝ) := fun l => mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) (f l) x
    let R : ℂ × ℂ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ x
    have hDR : D (Fin.last 2) = R :=
      hd.mfderiv.trans (ContinuousLinearMap.ext fun v => sub_zero (R v))
    have hDu : ∀ l : Fin 2, D l.castSucc u = 0 := fun l => by
      fin_cases l
      · refine (mfderiv_clm_comp hF Complex.reCLM x u).trans ?_
        rw [hu]
        exact map_zero Complex.reCLM
      · refine (mfderiv_clm_comp hF Complex.imCLM x u).trans ?_
        rw [hu]
        exact map_zero Complex.imCLM
    have hu0 : 0 < R u := hu'
    have hadd : ∀ (A : ℂ × ℂ →L[ℝ] ℝ) (a b : ℂ × ℂ) (r : ℝ), A (a + r • b) = A a + r * A b :=
      fun A a b r => by rw [map_add, map_smul, smul_eq_mul]
    refine ⟨(v + ((w (Fin.last 2) - R v) / R u) • u : ℂ × ℂ), fun l => (hadd (D l) v u _).trans ?_⟩
    refine Fin.lastCases ?_ (fun l => ?_) l
    · rw [hDR, div_mul_cancel₀ _ hu0.ne']
      ring
    · rw [hDu, mul_zero, add_zero]
      exact hv l
  obtain ⟨N, W, hN, hW, hKN, hZW, hX⟩ := exists_dualFields hf hZ hK' (fun x hx => ⟨hx.1, hx.2.le⟩)
    h2 h3
  choose X hXs hXc hXW hXN using hX
  choose L hL hXL using hXc
  choose Θ hΘs hΘ0 hΘc hΘadd _ _ _ using fun i => Manifold.exists_contMDiff_flow (hXs i) (hL i)
    (fun x _ => BoundarylessManifold.isInteriorPoint) (hXL i)
  -- the flows move the function, and keep the third one
  have hmove : ∀ i x a, (∀ s ∈ uIcc 0 a, Θ i s x ∈ W) → ∀ l : Fin 2,
      f l.castSucc (Θ i a x) = f l.castSucc x + a * (Pi.single i 1 : Fin 2 → ℝ) l :=
    fun i x a h l => by
      have h1 := apply_eq_add_mul_of_isMIntegralCurve (hf l.castSucc) (hΘc i x) (t := a)
        fun s hs => hXW i _ (h s hs) l
      rwa [hΘ0] at h1
  have hkeep : ∀ i x a, (∀ s ∈ uIcc 0 a, Θ i s x ∈ N) →
      f (Fin.last 2) (Θ i a x) = f (Fin.last 2) x := fun i x a h => by
    have h1 := apply_eq_add_mul_of_isMIntegralCurve (hf (Fin.last 2)) (hΘc i x) (t := a)
      (k := (0 : ℝ)) fun s hs => hXN i _ (h s hs)
    rwa [hΘ0, mul_zero, add_zero] at h1
  have h0 : ∀ x a, (∀ s ∈ uIcc 0 a, Θ 0 s x ∈ W) → F (Θ 0 a x) = F x + (⟨a, 0⟩ : ℂ) :=
    fun x a h => Complex.ext (by simpa [f] using hmove 0 x a h 0)
      (by simpa [f] using hmove 0 x a h 1)
  have h1 : ∀ x a, (∀ s ∈ uIcc 0 a, Θ 1 s x ∈ W) → F (Θ 1 a x) = F x + (⟨0, a⟩ : ℂ) :=
    fun x a h => Complex.ext (by simpa [f] using hmove 1 x a h 0)
      (by simpa [f] using hmove 1 x a h 1)
  let P : V × ℂ → V := fun q => Θ 0 q.2.re (Θ 1 q.2.im q.1)
  let Q : V × ℂ → V := fun q => Θ 1 (-q.2.im) (Θ 0 (-q.2.re) q.1)
  have hP : ContMDiff (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞ P :=
    (hΘs 0).comp ((Complex.reCLM.contMDiff.comp contMDiff_snd).prodMk
      ((hΘs 1).comp ((Complex.imCLM.contMDiff.comp contMDiff_snd).prodMk contMDiff_fst)))
  have hQ : ContMDiff (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞ Q :=
    (hΘs 1).comp (((-Complex.imCLM).contMDiff.comp contMDiff_snd).prodMk
      ((hΘs 0).comp (((-Complex.reCLM).contMDiff.comp contMDiff_snd).prodMk contMDiff_fst)))
  have hP0 : ∀ z, P (z, 0) = z := fun z => by simp [P, hΘ0]
  have hQ0 : ∀ z, Q (z, 0) = z := fun z => by simp [Q, hΘ0]
  refine ⟨P, Q, hP, hQ, hP0, hQ0, fun x w => ?_, fun z w => ?_, ?_⟩
  · simp only [P, Q, ← hΘadd, add_neg_cancel, hΘ0]
  · simp only [P, Q, ← hΘadd, neg_add_cancel, hΘ0]
  obtain ⟨δ₁, hδ₁, U, hU, hZU, hUW⟩ := exists_forall_norm_lt hZ
    ((hW.preimage hP.continuous).inter (hW.preimage hQ.continuous))
    fun z hz => ⟨by simpa [hP0] using hZW hz, by simpa [hQ0] using hZW hz⟩
  obtain ⟨δ₂, hδ₂, N', hN', hKN', hNN⟩ := exists_forall_norm_lt hK' (hN.preimage hP.continuous)
    fun z hz => by simpa [hP0] using hKN hz
  -- the numbers on the way to `w` are not larger than `w`
  have hway : ∀ {a b s : ℝ}, s ∈ uIcc 0 a → |a| ≤ |b| → |s| ≤ |b| := fun hs h =>
    (by simpa using abs_sub_left_of_mem_uIcc hs : |_| ≤ |_|).trans h
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, U, N', hU, hN', fun x h h' => hZU ⟨h, h'⟩,
    fun x h h' => hKN' ⟨h, h'⟩, fun z hz w hw => ⟨?_, ?_⟩, fun z hz w hw => ?_⟩
  · have hw' : ∀ a b, |a| ≤ |w.re| → |b| ≤ |w.im| → P (z, ⟨a, b⟩) ∈ W := fun a b ha hb =>
      (hUW z hz _ ((norm_mk_le ha hb).trans_lt (hw.trans_le (min_le_left _ _)))).1
    refine (h0 _ _ fun s hs => hw' s w.im (hway hs le_rfl) le_rfl).trans ?_
    rw [h1 _ _ fun s hs => by simpa [P, hΘ0] using hw' 0 s (by simp) (hway hs le_rfl), add_assoc]
    exact congrArg _ (Complex.ext (by simp) (by simp))
  · have hw' : ∀ a b, |a| ≤ |w.re| → |b| ≤ |w.im| → Q (z, ⟨a, b⟩) ∈ W := fun a b ha hb =>
      (hUW z hz _ ((norm_mk_le ha hb).trans_lt (hw.trans_le (min_le_left _ _)))).2
    refine (h1 _ _ fun s hs => by
      simpa [Q] using hw' w.re (-s) le_rfl (by simpa using hway hs (abs_neg _).le)).trans ?_
    rw [h0 _ _ fun s hs => by
      simpa [Q, hΘ0] using hw' (-s) 0 (by simpa using hway hs (abs_neg _).le) (by simp), add_assoc,
      sub_eq_add_neg]
    exact congrArg _ (Complex.ext (by simp) (by simp))
  · have hw' : ∀ a b, |a| ≤ |w.re| → |b| ≤ |w.im| → P (z, ⟨a, b⟩) ∈ N := fun a b ha hb =>
      hNN z hz _ ((norm_mk_le ha hb).trans_lt (hw.trans_le (min_le_right _ _)))
    refine (hkeep 0 _ _ fun s hs => hw' s w.im (hway hs le_rfl) le_rfl).trans ?_
    exact hkeep 1 _ _ fun s hs => by simpa [P, hΘ0] using hw' 0 s (by simp) (hway hs le_rfl)

/-- **The zero fibre has a tube.**  If `F` has no critical points on its zero fibre in the compact
domain `{ρ ≤ c}` and `ρ` grows along the fibre at the boundary, the fibre has a product
structure. -/
theorem nonempty_zeroFibreTube (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ)
    (hK : IsCompact {x | ρ x ≤ c}) (hF : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ F)
    (hsurj : ∀ x, F x = 0 → ρ x ≤ c →
      Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F x))
    (hout : ∀ x, F x = 0 → ρ x = c → ∃ v : TangentSpace 𝓘(ℝ, ℂ × ℂ) x,
      mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F x v = 0 ∧
        0 < (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ x v)) :
    Nonempty (ZeroFibreTube ρ c F) := by
  obtain ⟨P, Q, hP, hQ, hP0, hQ0, hPQ, hQP, δ₁, hδ₁, U, N, hU, hN, hZU, hKN, hUF, hNρ⟩ :=
    exists_discMap hρ hK hF hsurj hout
  have hZ : IsCompact {x | F x = 0 ∧ ρ x ≤ c} :=
    hK.inter_left (isClosed_eq hF.continuous continuous_const)
  -- the zeros away from the boundary are deep in the domain
  obtain ⟨d, hd, hdZ⟩ : ∃ d > 0, ∀ x, F x = 0 → ρ x ≤ c → x ∉ N → ρ x < c - d := by
    obtain ⟨d, hd, h⟩ := (hZ.diff hN).exists_forall_le' (f := fun x => c - ρ x) (a := 0)
      (continuous_const.sub hρ.continuous).continuousOn fun x hx =>
        sub_pos.2 (hx.1.2.lt_of_ne fun h => hx.2 (hKN x hx.1.1 h))
    exact ⟨d / 2, half_pos hd, fun x h1 h2 h3 => by linarith [h x ⟨⟨h1, h2⟩, h3⟩]⟩
  obtain ⟨δ₂, hδ₂, U', hU', hZU', hUP⟩ := exists_forall_norm_lt hZ
    (S := P ⁻¹' U ∩ {q | ρ (P q) < ρ q.1 + d})
    ((hU.preimage hP.continuous).inter (isOpen_lt (hρ.continuous.comp hP.continuous)
      ((hρ.continuous.comp continuous_fst).add continuous_const)))
    fun z hz => ⟨by simpa [hP0] using hZU z hz.1 hz.2, by simpa [hP0] using hd⟩
  set O : Set V := U ∩ U' ∩ (N ∪ {x | ρ x < c - d}) with hO
  have hOo : IsOpen O :=
    (hU.inter hU').inter (hN.union (isOpen_lt hρ.continuous continuous_const))
  have hcentre : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ fun x => Q (x, F x) :=
    hQ.comp (contMDiff_id.prodMk hF)
  have h1 : ∀ {w : ℂ}, ‖w‖ < min δ₁ δ₂ → ‖w‖ < δ₁ := fun h => h.trans_le (min_le_left _ _)
  have h2 : ∀ {w : ℂ}, ‖w‖ < min δ₁ δ₂ → ‖w‖ < δ₂ := fun h => h.trans_le (min_le_right _ _)
  have hFQ : ∀ x ∈ {x | x ∈ U ∧ ‖F x‖ < min δ₁ δ₂ ∧ Q (x, F x) ∈ O}, F (Q (x, F x)) = 0 :=
    fun x hx => ((hUF x hx.1 _ (h1 hx.2.1)).2).trans (sub_self _)
  have hzO : ∀ z ∈ {x | x ∈ U ∧ ‖F x‖ < min δ₁ δ₂ ∧ Q (x, F x) ∈ O}, F z = 0 → z ∈ O :=
    fun z hz h => by simpa [h, hQ0] using hz.2.2
  have hFP : ∀ z ∈ {x | x ∈ U ∧ ‖F x‖ < min δ₁ δ₂ ∧ Q (x, F x) ∈ O}, F z = 0 →
      ∀ w : ℂ, ‖w‖ < min δ₁ δ₂ → F (P (z, w)) = w := fun z hz h w hw =>
    ((hUF z hz.1 w (h1 hw)).1).trans (by rw [h, zero_add])
  exact ⟨{
    toFun := P
    centre := fun x => Q (x, F x)
    domain := {x | x ∈ U ∧ ‖F x‖ < min δ₁ δ₂ ∧ Q (x, F x) ∈ O}
    radius := min δ₁ δ₂
    depth := d
    contMDiff_toFun := hP
    contMDiff_centre := hcentre
    isOpen_domain := hU.inter ((isOpen_lt hF.continuous.norm continuous_const).inter
      (hOo.preimage hcentre.continuous))
    radius_pos := lt_min hδ₁ hδ₂
    depth_pos := hd
    mem_domain := fun z hz hz' => by
      refine ⟨hZU z hz hz', by simpa [hz] using ⟨hδ₁, hδ₂⟩, ?_⟩
      rw [hz, hQ0]
      exact ⟨⟨hZU z hz hz', hZU' ⟨hz, hz'⟩⟩, or_iff_not_imp_left.2 (hdZ z hz hz')⟩
    norm_lt := fun x hx => hx.2.1
    centre_mem := fun x hx => by
      refine ⟨hx.2.2.1.1, by simpa [hFQ x hx] using ⟨hδ₁, hδ₂⟩, ?_⟩
      rw [hFQ x hx, hQ0]
      exact hx.2.2
    apply_centre := hFQ
    toFun_centre := fun x _ => hPQ x (F x)
    toFun_mem := fun z hz h w hw => by
      refine ⟨(hUP z (hzO z hz h).1.2 w (h2 hw)).1, by rwa [hFP z hz h w hw], ?_⟩
      rw [hFP z hz h w hw, hQP]
      exact hzO z hz h
    apply_toFun := hFP
    centre_toFun := fun z hz h w hw => by rw [hFP z hz h w hw, hQP]
    level_toFun := fun z hz h hzd w hw => by
      have h3 := hNρ z ((hzO z hz h).2.resolve_right (not_lt.2 hzd.le)) w (h1 hw)
      rw [hFP z hz h w hw, h, norm_zero] at h3
      linarith
    level_toFun_lt := fun z hz h hzd w hw => by
      have h3 : ρ (P (z, w)) < ρ z + d := (hUP z (hzO z hz h).1.2 w (h2 hw)).2
      linarith }⟩

end DiscMap

end FurtherProofs.ContactClass
