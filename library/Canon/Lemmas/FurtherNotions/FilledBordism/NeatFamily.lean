import Canon.Lemmas.Bordism.Higher.ClosedVertices
import Canon.Lemmas.Bordism.Higher.ShiftEmbedding
import Canon.Lemmas.FurtherNotions.FilledBordism.NeatExtension

/-!
# Families of embeddings of a closed manifold that contains a manifold with boundary

## Main definitions and results

* `FurtherNotions.withBlock`: a map with a second one in further coordinates.
* `FurtherNotions.exists_neatFamily`: two embeddings of a manifold with boundary in a half-space are
  joined by a family of embeddings of a closed manifold that contains the manifold with boundary
  as the part in the half-space.
-/

open Set Function Topology Filter HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

section Block

variable {k r q : ℕ} {X : Type*} {A : X → (Fin r → ℝ) × (Fin k → ℝ)} {c : X → ℝ}
  {e : X → EuclideanSpace ℝ (Fin q)}

/-- The map `A` with the map `e` in further coordinates, switched on by the factor `c`. -/
def withBlock (A : X → (Fin r → ℝ) × (Fin k → ℝ)) (c : X → ℝ) (e : X → EuclideanSpace ℝ (Fin q))
    (x : X) : (Fin (r + (q + 1)) → ℝ) × (Fin k → ℝ) :=
  padProd r (r + (q + 1)) k (A x) + lastBlockProd r (q + 1) k (c x • Fin.cons 1 (e x))

/-- The further coordinates. -/
def block (r q k : ℕ) : (Fin (r + (q + 1)) → ℝ) × (Fin k → ℝ) →L[ℝ] (Fin (q + 1) → ℝ) :=
  (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd r i)).comp
    (ContinuousLinearMap.fst ℝ _ _)

theorem block_withBlock (x : X) :
    block r q k (withBlock A c e x) = c x • (Fin.cons 1 (e x) : Fin (q + 1) → ℝ) :=
  funext fun i => by
    have h := mix_natAdd (n := k) le_rfl 1 1 (A x) (c x • (Fin.cons 1 (e x) : Fin (q + 1) → ℝ)) i
    rwa [one_smul, one_smul, one_mul] at h

theorem withBlock_castAdd (x : X) (i : Fin r) :
    (withBlock A c e x).1 (Fin.castAdd (q + 1) i) = (A x).1 i := by
  have h : (padProd r (r + (q + 1)) k (A x)).1 (Fin.castAdd (q + 1) i) = (A x).1 i := by
    simp [padProd, padCLM]
  simp [withBlock, h, lastBlockProd, lastBlock]

/-- Where it is switched on, an injective map in further coordinates separates the points. -/
theorem eq_of_withBlock_eq (he : Injective e) {x y : X} (hx : c x ≠ 0)
    (h : withBlock A c e x = withBlock A c e y) : x = y := by
  have h₁ := congrArg (block r q k) h
  rw [block_withBlock, block_withBlock] at h₁
  have h₂ : c x = c y := by simpa using congrFun h₁ 0
  rw [← h₂] at h₁
  have h₃ := smul_right_injective _ hx h₁
  exact he (PiLp.ext fun i => by simpa using congrFun h₃ i.succ)

variable {H E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace X] [ChartedSpace H X] {I : ModelWithCorners ℝ E H}

theorem contMDiff_withBlock (hA : ContMDiff I 𝓘(ℝ, (Fin r → ℝ) × (Fin k → ℝ)) ∞ A)
    (hc : ContMDiff I 𝓘(ℝ, ℝ) ∞ c) (he : ContMDiff I (𝓡 q) ∞ e) :
    ContMDiff I 𝓘(ℝ, (Fin (r + (q + 1)) → ℝ) × (Fin k → ℝ)) ∞ (withBlock A c e) := by
  refine ((padProd r (r + (q + 1)) k).contMDiff.comp hA).add
    ((lastBlockProd r (q + 1) k).contMDiff.comp (hc.smul (contMDiff_pi_space.2
      (Fin.cases ?_ fun i => ?_))))
  · exact contMDiff_const
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.comp he

theorem mfderiv_withBlock_castAdd (hA : ContMDiff I 𝓘(ℝ, (Fin r → ℝ) × (Fin k → ℝ)) ∞ A)
    (hc : ContMDiff I 𝓘(ℝ, ℝ) ∞ c) (he : ContMDiff I (𝓡 q) ∞ e) (x : X) (v : TangentSpace I x)
    (i : Fin r) : (mfderiv I 𝓘(ℝ, (Fin (r + (q + 1)) → ℝ) × (Fin k → ℝ)) (withBlock A c e) x v).1
      (Fin.castAdd (q + 1) i) = (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin k → ℝ)) A x v).1 i := by
  let p : (Fin (r + (q + 1)) → ℝ) × (Fin k → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (Fin.castAdd (q + 1) i)).comp (ContinuousLinearMap.fst ℝ _ _)
  let p' : (Fin r → ℝ) × (Fin k → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  have h₁ := p.hasMFDerivAt.comp x
    ((contMDiff_withBlock hA hc he).mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  have h₂ := p'.hasMFDerivAt.comp x (hA.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  rw [show p ∘ withBlock A c e = p' ∘ A from funext fun y => withBlock_castAdd y i] at h₁
  exact DFunLike.congr_fun (hasMFDerivAt_unique h₁ h₂) v

/-- Where it is switched on, an immersion in further coordinates makes the map an immersion. -/
theorem injective_mfderiv_withBlock (hA : ContMDiff I 𝓘(ℝ, (Fin r → ℝ) × (Fin k → ℝ)) ∞ A)
    (hc : ContMDiff I 𝓘(ℝ, ℝ) ∞ c) (he : ContMDiff I (𝓡 q) ∞ e) {x : X}
    (hde : Injective (mfderiv I (𝓡 q) e x)) (hx : c x ≠ 0) :
    Injective (mfderiv I 𝓘(ℝ, (Fin (r + (q + 1)) → ℝ) × (Fin k → ℝ)) (withBlock A c e) x) := by
  let φ : (Fin (r + (q + 1)) → ℝ) × (Fin k → ℝ) → EuclideanSpace ℝ (Fin q) := fun v =>
    (block r q k v 0)⁻¹ • WithLp.toLp 2 fun i => block r q k v i.succ
  have hφ : DifferentiableAt ℝ φ (withBlock A c e x) := by
    refine DifferentiableAt.fun_smul (DifferentiableAt.fun_inv ?_ ?_) ?_
    · fun_prop
    · simpa [block_withBlock] using hx
    · exact differentiableAt_euclidean.2 fun i => by fun_prop
  have h : φ ∘ withBlock A c e =ᶠ[𝓝 x] e := by
    filter_upwards [hc.continuous.continuousAt.eventually_ne hx] with y hy
    ext i
    simp [φ, block_withBlock, hy]
  rw [← h.mfderiv_eq, mfderiv_comp x hφ.mdifferentiableAt
    ((contMDiff_withBlock hA hc he).mdifferentiableAt (by simp))] at hde
  exact Injective.of_comp hde

end Block

variable {n k r : ℕ} [NeZero n] {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace n) W]

/-- **A family of embeddings of a closed manifold.**  Let the manifold with boundary `W` lie in the
compact manifold `N`, by `i`, as the set where `h` is not negative.  Two embeddings of `W` in a
half-space are the parts in the half-space of the ends of a family of embeddings of `N`, in further
coordinates, and `W` is the part in the half-space of all its members.  The last coordinates are
between values in the convex sets `O` and `O'`. -/
theorem exists_neatFamily [IsManifold (𝓡∂ n) ∞ W] [CompactSpace W] {N : Type} [TopologicalSpace N]
    [T2Space N] [CompactSpace N] [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]
    {i : W → N} (hi : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ i)
    (hinj : Injective i) (hbij : ∀ w, Bijective (mfderiv (𝓡∂ n) (𝓡∂ n) i w)) {h : N → ℝ}
    (hh : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ h) (hrange : range i = {x | 0 ≤ h x})
    {j j' : W → (Fin (r + 1) → ℝ) × (Fin k → ℝ)} (hj : IsNeat (n := n) j)
    (hj' : IsNeat (n := n) j') {O O' : Set (Fin k → ℝ)} (hO : IsOpen O) (hO' : IsOpen O')
    (hOc : Convex ℝ O) (hOc' : Convex ℝ O') (hOn : O.Nonempty) (hOn' : O'.Nonempty)
    (hjO : ∀ w, (j w).2 ∈ O) (hjO' : ∀ w, (j' w).2 ∈ O') :
    ∃ (q : ℕ) (G : ℝ → N → (Fin (r + 1 + q) → ℝ) × (Fin k → ℝ)),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) 𝓘(ℝ, (Fin (r + 1 + q) → ℝ) × (Fin k → ℝ)) ∞
        (fun z : ℝ × N => G z.1 z.2) ∧
      (∀ s, Injective (G s)) ∧
      (∀ s x, Injective
        (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin (r + 1 + q) → ℝ) × (Fin k → ℝ)) (G s) x)) ∧
      Bornology.IsBounded (range fun z : ℝ × N => (G z.1 z.2).1) ∧
      (∀ w, G 0 (i w) = padProd (r + 1) (r + 1 + q) k (j w)) ∧
      (∀ w, G 1 (i w) = padProd (r + 1) (r + 1 + q) k (j' w)) ∧
      (∀ s x, 0 ≤ (G s x).1 (Fin.castAdd q 0) ↔ 0 ≤ h x) ∧
      (∀ s x, (G s x).1 (Fin.castAdd q 0) = 0 → ∃ v,
        (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin (r + 1 + q) → ℝ) × (Fin k → ℝ)) (G s) x v).1
          (Fin.castAdd q 0) ≠ 0) ∧
      ∀ s x, ∃ y ∈ O, ∃ y' ∈ O', (G s x).2 =
        (1 - Real.smoothTransition s) • y + Real.smoothTransition s • y' := by
  obtain ⟨J, hJ, hJi, hJ0, hJO⟩ := hj.exists_extension hi hinj hbij hO hOc hOn hjO
  obtain ⟨J', hJ', hJi', hJ0', hJO'⟩ := hj'.exists_extension hi hinj hbij hO' hOc' hOn' hjO'
  obtain ⟨q, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ n) (M := N)
  let A : ℝ → N → (Fin (r + 1) → ℝ) × (Fin k → ℝ) := fun a x => (1 - a) • J x + a • J' x
  let c : ℝ → N → ℝ := fun a x => a * (1 - a) + expNegInvGlue (-h x)
  have hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin k → ℝ)) ∞
      (fun z : ℝ × N => A z.1 z.2) :=
    ((contMDiff_const.sub contMDiff_fst).smul (hJ.comp contMDiff_snd)).add
      (contMDiff_fst.smul (hJ'.comp contMDiff_snd))
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × N => c z.1 z.2) :=
    (contMDiff_fst.mul (contMDiff_const.sub contMDiff_fst)).add
      (expNegInvGlue.contDiff.contMDiff.comp (hh.comp contMDiff_snd).neg)
  have hG := contMDiff_withBlock hA hc (he.comp contMDiff_snd)
  have hAa (a : ℝ) : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin k → ℝ)) ∞ (A a) :=
    hA.comp (contMDiff_const.prodMk contMDiff_id)
  have hca (a : ℝ) : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ (c a) :=
    hc.comp (contMDiff_const.prodMk contMDiff_id)
  -- the factor vanishes on `W` only, and there at the ends only
  have hc0 {a : ℝ} (ha : a ∈ Icc 0 1) {x : N} (hx : c a x = 0) :
      (∃ w, i w = x) ∧ (a = 0 ∨ a = 1) := by
    have h₁ := mul_nonneg ha.1 (sub_nonneg.2 ha.2)
    have h₂ := expNegInvGlue.nonneg (-h x)
    obtain ⟨h₃, h₄⟩ := (add_eq_zero_iff_of_nonneg h₁ h₂).1 hx
    refine ⟨hrange.superset ?_, (mul_eq_zero.1 h₃).imp_right fun h => (sub_eq_zero.1 h).symm⟩
    exact neg_nonpos.1 (expNegInvGlue.zero_iff_nonpos.1 h₄)
  have hci (a : ℝ) (w : W) : c a (i w) = a * (1 - a) := by
    have : 0 ≤ h (i w) := hrange.subset (mem_range_self w)
    simp [c, this]
  have hG0 (w : W) : withBlock (A 0) (c 0) e (i w) =
      padProd (r + 1) (r + 1 + (q + 1)) k (j w) := by simp [withBlock, A, hci, hJi]
  have hG1 (w : W) : withBlock (A 1) (c 1) e (i w) =
      padProd (r + 1) (r + 1 + (q + 1)) k (j' w) := by simp [withBlock, A, hci, hJi']
  have hpad := padProd_injective (Nat.le_add_right (r + 1) (q + 1)) k
  have hinjG {a : ℝ} (ha : a ∈ Icc 0 1) : Injective (withBlock (A a) (c a) e) := fun x y hxy => by
    by_cases hx : c a x = 0
    · by_cases hy : c a y = 0
      · obtain ⟨⟨w, rfl⟩, rfl | rfl⟩ := hc0 ha hx <;> obtain ⟨⟨w', rfl⟩, -⟩ := hc0 ha hy
        · rw [hj.injective (hpad ((hG0 w).symm.trans (hxy.trans (hG0 w'))))]
        · rw [hj'.injective (hpad ((hG1 w).symm.trans (hxy.trans (hG1 w'))))]
      · exact (eq_of_withBlock_eq hemb.injective hy hxy.symm).symm
    · exact eq_of_withBlock_eq hemb.injective hx hxy
  have hGd (a : ℝ) (x : N) : MDifferentiableAt (𝓡∂ n)
      𝓘(ℝ, (Fin (r + 1 + (q + 1)) → ℝ) × (Fin k → ℝ)) (withBlock (A a) (c a) e) x :=
    (contMDiff_withBlock (hAa a) (hca a) he).mdifferentiableAt (by simp)
  have hdG {a : ℝ} (ha : a ∈ Icc 0 1) (x : N) : Injective (mfderiv (𝓡∂ n)
      𝓘(ℝ, (Fin (r + 1 + (q + 1)) → ℝ) × (Fin k → ℝ)) (withBlock (A a) (c a) e) x) := by
    by_cases hx : c a x = 0
    · obtain ⟨⟨w, rfl⟩, ha'⟩ := hc0 ha hx
      refine Injective.of_comp_right ?_ (hbij w).2
      obtain ⟨j₁, hj₁, hG₁⟩ : ∃ j₁, IsNeat (n := n) j₁ ∧ withBlock (A a) (c a) e ∘ i =
          padProd (r + 1) (r + 1 + (q + 1)) k ∘ j₁ := by
        obtain rfl | rfl := ha'
        exacts [⟨j, hj, funext hG0⟩, ⟨j', hj', funext hG1⟩]
      have h₁ := mfderiv_comp w (hGd a (i w)) (hi.mdifferentiableAt (by simp))
      intro u v huv
      have h₂ (v : TangentSpace (𝓡∂ n) w) := mfderiv_clm_comp (padProd (r + 1) (r + 1 + (q + 1)) k)
        (hj₁.contMDiff.mdifferentiableAt (x := w) (by simp)) v
      rw [← hG₁, h₁] at h₂
      exact hj₁.injective_mfderiv w (hpad ((h₂ u).symm.trans (huv.trans (h₂ v))))
    · exact injective_mfderiv_withBlock (hAa a) (hca a) he (hde x) hx
  -- the first coordinate
  have hs {a : ℝ} (ha : a ∈ Icc 0 1) (x : N) : 0 ≤ (A a x).1 0 ↔ 0 ≤ h x := by
    have ha' := sub_nonneg.2 ha.2
    change 0 ≤ (1 - a) * (J x).1 0 + a * (J' x).1 0 ↔ x ∈ {x | 0 ≤ h x}
    rw [← hrange]
    refine ⟨fun h₀ => by_contra fun hx => h₀.not_gt ?_, ?_⟩
    · exact (convex_Iio (0 : ℝ)) (hJ0 x hx) (hJ0' x hx) ha' ha.1 (sub_add_cancel 1 a)
    · rintro ⟨w, rfl⟩
      rw [hJi, hJi']
      exact add_nonneg (mul_nonneg ha' (hj.nonneg w)) (mul_nonneg ha.1 (hj'.nonneg w))
  have hds {a : ℝ} (ha : a ∈ Icc 0 1) (x : N) (hx : (A a x).1 0 = 0) : ∃ v, (mfderiv (𝓡∂ n)
      𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin k → ℝ)) (A a) x v).1 0 ≠ 0 := by
    have ha' := sub_nonneg.2 ha.2
    obtain ⟨w, rfl⟩ := hrange.superset ((hs ha x).1 hx.ge)
    have hw : (𝓡∂ n).IsBoundaryPoint w := by
      change (1 - a) * (J (i w)).1 0 + a * (J' (i w)).1 0 = 0 at hx
      rw [hJi, hJi', add_eq_zero_iff_of_nonneg (mul_nonneg ha' (hj.nonneg w))
        (mul_nonneg ha.1 (hj'.nonneg w)), mul_eq_zero, mul_eq_zero, ← hj.isBoundaryPoint_iff,
        ← hj'.isBoundaryPoint_iff] at hx
      obtain ⟨h₁ | h₁, h₂ | h₂⟩ := hx
      · linarith
      all_goals assumption
    let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
    have hv : 0 < v 0 := by simp [v]
    have h₁ := (hj.contMDiff.mdifferentiableAt (x := w) (by simp)).hasMFDerivAt
    have h₂ := (hj'.contMDiff.mdifferentiableAt (x := w) (by simp)).hasMFDerivAt
    have h₃ : A a ∘ i = (1 - a) • j + a • j' := funext fun w => by simp [A, hJi, hJi']
    have h₄ := mfderiv_comp w ((hAa a).mdifferentiableAt (x := i w) (by simp))
      (hi.mdifferentiableAt (by simp))
    rw [h₃, ((h₁.const_smul (1 - a)).add (h₂.const_smul a)).mfderiv] at h₄
    have h₅ := (convex_Ioi (0 : ℝ)) (hj.mfderiv_pos hw hv) (hj'.mfderiv_pos hw hv) ha' ha.1
      (sub_add_cancel 1 a)
    exact ⟨mfderiv (𝓡∂ n) (𝓡∂ n) i w v, ((congrArg (fun y : (Fin (r + 1) → ℝ) × (Fin k → ℝ) =>
      y.1 0) (DFunLike.congr_fun h₄ v)).symm.trans_ne h₅.ne')⟩
  have hI (s : ℝ) : Real.smoothTransition s ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  refine ⟨q + 1, fun s => withBlock (A (Real.smoothTransition s)) (c (Real.smoothTransition s)) e,
    ?_, fun s => hinjG (hI s), fun s => hdG (hI s), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) (𝓘(ℝ, ℝ).prod (𝓡∂ n)) ∞
        (fun z : ℝ × N => (Real.smoothTransition z.1, z.2)) :=
      (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact contMDiff_withBlock (hA.comp hφ) (hc.comp hφ) (he.comp contMDiff_snd)
  · refine (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod isCompact_univ).image
      (continuous_fst.comp hG.continuous)).isBounded.subset ?_
    rintro _ ⟨⟨s, x⟩, rfl⟩
    exact ⟨(Real.smoothTransition s, x), ⟨hI s, mem_univ x⟩, rfl⟩
  · simpa using hG0
  · simpa using hG1
  · intro s x
    beta_reduce
    rw [withBlock_castAdd]
    exact hs (hI s) x
  · intro s x hx
    obtain ⟨v, hv⟩ := hds (hI s) x ((withBlock_castAdd x 0).symm.trans hx)
    exact ⟨v, (mfderiv_withBlock_castAdd (hAa _) (hca _) he x v 0).trans_ne hv⟩
  · exact fun s x => ⟨(J x).2, hJO x, (J' x).2, hJO' x, by
      simp [withBlock, A, lastBlockProd, padProd]⟩

end FurtherNotions
