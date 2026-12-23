/-
Families of embeddings of a compact manifold extending a family given near a compact part.
-/
import Canon.Lemmas.Bordism.Higher.CircleBordism
import Canon.Lemmas.Bordism.Higher.ClosedVertices
import Canon.Lemmas.Bordism.Higher.ShiftEmbedding
import Canon.Lemmas.Manifold.EmbeddingExtension
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Extending families of embeddings

Two embeddings of a compact manifold in `ℝ^r × ℝ^n` and a family of embeddings of an open part
between their restrictions extend to a family of embeddings of the whole manifold: off a compact
part the family mixes with the linear interpolation of the two embeddings, and an embedding in
further coordinates, switched off at the ends and on the compact part, separates the points.

## Main results

* `FusionFieldTheory.exists_family_extension`: the family.
-/

open Set Function Topology Filter HigherBord Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

variable {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M]
  [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- **A family of embeddings extending one given near a compact part.** Off the compact part `K`
of the open set `V` the family is the mixture by a cutoff `χ` of the given family `JB` and the
interpolation of `j` and `j'` by `μ`, in further coordinates; near `K` it is `JB`, and where `μ`
is `0` or `1` it is `j` or `j'`. -/
theorem exists_family_extension {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r r' rb : ℕ} {j : M → (Fin r → ℝ) × (Fin n → ℝ)}
    (hj : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j) (hjinj : Injective j)
    (hjd : ∀ m, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m))
    {j' : M → (Fin r' → ℝ) × (Fin n → ℝ)}
    (hj' : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) ∞ j') (hj'inj : Injective j')
    (hj'd : ∀ m, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) j' m))
    {μ : F → ℝ} (hμ : ContDiff ℝ ∞ μ) (hμI : ∀ t, μ t ∈ Icc 0 1)
    {V K : Set M} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    {JB : F → M → (Fin rb → ℝ) × (Fin n → ℝ)}
    (hB : ContMDiffOn (𝓘(ℝ, F).prod (𝓡∂ n)) 𝓘(ℝ, (Fin rb → ℝ) × (Fin n → ℝ)) ∞
      (fun q : F × M => JB q.1 q.2) (univ ×ˢ V))
    (hBinj : ∀ t, InjOn (JB t) V)
    (hBd : ∀ t, ∀ m ∈ V, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin rb → ℝ) × (Fin n → ℝ)) (JB t) m))
    (hBbdd : Bornology.IsBounded ((fun q : F × M => (JB q.1 q.2).1) '' (univ ×ˢ V)))
    (hB₀ : ∀ t, μ t = 0 → ∀ m ∈ V, extendZeroProd rb n (JB t m) = extendZeroProd r n (j m))
    (hB₁ : ∀ t, μ t = 1 → ∀ m ∈ V, extendZeroProd rb n (JB t m) = extendZeroProd r' n (j' m)) :
    ∃ (R : ℕ) (J : F → M → (Fin R → ℝ) × (Fin n → ℝ)) (χ : M → ℝ) (U : Set M),
      rb ≤ R ∧ r ≤ R ∧ r' ≤ R ∧
      ContMDiff (𝓘(ℝ, F).prod (𝓡∂ n)) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) ∞
        (fun q : F × M => J q.1 q.2) ∧
      (∀ t, Injective (J t)) ∧
      (∀ t m, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) (J t) m)) ∧
      Bornology.IsBounded (range fun q : F × M => (J q.1 q.2).1) ∧
      (∀ t, μ t = 0 → J t = fun m => padProd r R n (j m)) ∧
      (∀ t, μ t = 1 → J t = fun m => padProd r' R n (j' m)) ∧
      (∀ m, χ m ∈ Icc 0 1) ∧ (∀ m, m ∉ V → χ m = 0) ∧
      (∀ t m, (J t m).2 = χ m • (JB t m).2 +
        (1 - χ m) • ((1 - μ t) • (j m).2 + μ t • (j' m).2)) ∧
      IsOpen U ∧ K ⊆ U ∧ U ⊆ V ∧
      ∀ t, ∀ m ∈ U, χ m = 1 ∧ J t m = padProd rb R n (JB t m) := by
  obtain ⟨T, hT, hKT, hTV⟩ := exists_compact_between hK hV hKV
  obtain ⟨ρ, hρK, hρ0, hρ01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ n) (n := ⊤)
    hK.isClosed hKT
  obtain ⟨O, hOo, hKO, hO⟩ := mem_nhdsSet_iff_exists.1 hρK
  obtain ⟨q, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ n) (M := M)
  let eq := EuclideanSpace.equiv (Fin q) ℝ
  let B : M → Fin q → ℝ := eq ∘ e
  have hBm : ContMDiff (𝓡∂ n) 𝓘(ℝ, Fin q → ℝ) ∞ B := eq.toContinuousLinearMap.contMDiff.comp he
  have hBd' : ∀ x, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, Fin q → ℝ) B x) := fun x => by
    rw [mfderiv_comp x eq.differentiableAt.mdifferentiableAt (he.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, eq.fderiv]
    exact eq.injective.comp (hde x)
  let R₀ := max rb (max r r')
  let R := R₀ + (q + 1)
  have hb₀ : rb ≤ R₀ := le_max_left _ _
  have hr₀ : r ≤ R₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hr₀' : r' ≤ R₀ := (le_max_right _ _).trans (le_max_right _ _)
  let V' := (Fin R → ℝ) × (Fin n → ℝ)
  -- the coordinates that separate
  let a : M → ℝ := fun m => 1 - ρ m
  let w : M → Fin (q + 1) → ℝ := fun m => Fin.cons (a m) (a m • B m)
  have ha : ContMDiff (𝓡∂ n) 𝓘(ℝ) ∞ a := contMDiff_const.sub ρ.contMDiff
  have hw : ContMDiff (𝓡∂ n) 𝓘(ℝ, Fin (q + 1) → ℝ) ∞ w := by
    refine contMDiff_pi_space.2 (Fin.cases ?_ fun i => ?_)
    · simpa [w] using ha
    · simp only [w, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
      exact ha.mul (contMDiff_pi_space.1 hBm i)
  let P : F → M → V' := fun t m => padProd rb R n (JB t m)
  let Qi : F → M → V' := fun t m =>
    (1 - μ t) • padProd r R n (j m) + μ t • padProd r' R n (j' m)
  let Bk : M → V' := fun m => lastBlockProd R₀ (q + 1) n (w m)
  let J : F → M → V' := fun t m =>
    ρ m • P t m + a m • Qi t m + (μ t * (1 - μ t)) • Bk m
  have hT0 : ∀ m, m ∉ T → ρ m = 0 := hρ0
  have hV0 : ∀ m, m ∉ V → ρ m = 0 := fun m hm => hρ0 m fun h => hm (hTV h)
  have hρm : ∀ m, ρ m ≠ 0 → m ∈ V := fun m hm => not_not.1 fun h => hm (hV0 m h)
  -- the block
  let π : V' →L[ℝ] (Fin (q + 1) → ℝ) :=
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd R₀ i)).comp
      (ContinuousLinearMap.fst ℝ _ _)
  have hπpad : ∀ {s : ℕ}, s ≤ R₀ → ∀ v : (Fin s → ℝ) × (Fin n → ℝ),
      π (padProd s R n v) = 0 := fun h v => funext fun i => by
    have := mix_natAdd (n := n) h 1 0 v (0 : Fin (q + 1) → ℝ) i
    change (padProd _ (R₀ + (q + 1)) n v).1 (Fin.natAdd R₀ i) = 0
    simpa using this
  have hπB : ∀ v, π (lastBlockProd R₀ (q + 1) n v) = v := fun v => funext fun i => by
    change (lastBlockProd R₀ (q + 1) n v).1 (Fin.natAdd R₀ i) = v i
    simp [lastBlockProd, lastBlock]
  have hπJ : ∀ t m, π (J t m) = (μ t * (1 - μ t)) • w m := fun t m => by
    simp [J, P, Qi, Bk, hπpad hb₀, hπpad hr₀, hπpad hr₀', hπB]
  -- smoothness
  have hP : ∀ t, ∀ m ∈ V, MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, V') (P t) m := fun t m hm => by
    refine ((padProd rb R n).contMDiff.contMDiffAt.comp m ?_).mdifferentiableAt
      (WithTop.coe_ne_zero.2 WithTop.top_ne_zero)
    exact (hB.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun x hx => ⟨mem_univ t, hx⟩)).contMDiffAt (hV.mem_nhds hm)
  have hμc : ContMDiff (𝓘(ℝ, F).prod (𝓡∂ n)) 𝓘(ℝ) ∞ fun z : F × M => μ z.1 :=
    hμ.contMDiff.comp contMDiff_fst
  have hJ : ContMDiff (𝓘(ℝ, F).prod (𝓡∂ n)) 𝓘(ℝ, V') ∞ (fun z : F × M => J z.1 z.2) := by
    refine (ContMDiff.add ?_ ((ha.comp contMDiff_snd).smul
      (((contMDiff_const.sub hμc).smul ((padProd r R n).contMDiff.comp
        (hj.comp contMDiff_snd))).add (hμc.smul ((padProd r' R n).contMDiff.comp
          (hj'.comp contMDiff_snd)))))).add ((hμc.mul (contMDiff_const.sub hμc)).smul
            ((lastBlockProd R₀ (q + 1) n).contMDiff.comp (hw.comp contMDiff_snd)))
    refine contMDiff_of_tsupport fun z hz => ?_
    have hzT : z.2 ∈ T := by
      refine closure_minimal (fun y hy => ?_) (hT.isClosed.preimage continuous_snd) hz
      exact not_not.1 fun h => hy (by simp [hT0 y.2 h])
    exact (((ρ.contMDiff.comp contMDiff_snd).contMDiffOn.smul
      ((padProd rb R n).contMDiff.comp_contMDiffOn hB)) z ⟨mem_univ _, hTV hzT⟩).contMDiffAt
        ((isOpen_univ.prod hV).mem_nhds ⟨mem_univ _, hTV hzT⟩)
  -- the ends
  have hend : ∀ {s : ℕ} (h : s ≤ R₀) (i : M → (Fin s → ℝ) × (Fin n → ℝ)) t,
      μ t * (1 - μ t) = 0 → (∀ m, Qi t m = padProd s R n (i m)) →
      (∀ m ∈ V, extendZeroProd rb n (JB t m) = extendZeroProd s n (i m)) →
      J t = fun m => padProd s R n (i m) := fun h i t hc hQ hB' => funext fun m => by
    simp only [J, hc, zero_smul, add_zero, hQ]
    by_cases hm : ρ m = 0
    · simp [a, hm]
    have e' : P t m = padProd _ R n (i m) := extendZeroProd_injective _ _ (by
      rw [extendZeroProd_padProd (hb₀.trans (Nat.le_add_right _ _)),
        extendZeroProd_padProd (h.trans (Nat.le_add_right _ _))]
      exact hB' m (hρm m hm))
    rw [e', ← add_smul]
    simp [a]
  have hJ₀ : ∀ t, μ t = 0 → J t = fun m => padProd r R n (j m) := fun t ht =>
    hend hr₀ j t (by simp [ht]) (fun m => by simp [Qi, ht]) (hB₀ t ht)
  have hJ₁ : ∀ t, μ t = 1 → J t = fun m => padProd r' R n (j' m) := fun t ht =>
    hend hr₀' j' t (by simp [ht]) (fun m => by simp [Qi, ht]) (hB₁ t ht)
  have hcase : ∀ t, μ t * (1 - μ t) = 0 → μ t = 0 ∨ μ t = 1 := fun t h =>
    (mul_eq_zero.1 h).imp id fun h => (sub_eq_zero.1 h).symm
  have hJone : ∀ t m, ρ m = 1 → J t m = P t m := fun t m hm => by
    have hw0 : w m = 0 := funext (Fin.cases (by simp [w, a, hm]) fun i => by simp [w, a, hm])
    simp [J, Bk, hw0, a, hm]
  -- injectivity
  have hinj : ∀ t, Injective (J t) := by
    intro t x y h
    by_cases hc : μ t * (1 - μ t) = 0
    · rcases hcase t hc with h0 | h1
      · rw [hJ₀ t h0] at h
        exact hjinj (padProd_injective (hr₀.trans (Nat.le_add_right _ _)) n h)
      · rw [hJ₁ t h1] at h
        exact hj'inj (padProd_injective (hr₀'.trans (Nat.le_add_right _ _)) n h)
    have hwe : w x = w y := smul_right_injective _ hc (by
      simpa [hπJ] using congrArg π h)
    have ha0 : a x = a y := by simpa [w] using congrFun hwe 0
    by_cases hx : a x = 0
    · have hx1 : ρ x = 1 := (sub_eq_zero.1 hx).symm
      have hy1 : ρ y = 1 := (sub_eq_zero.1 (ha0.symm.trans hx)).symm
      rw [hJone t x hx1, hJone t y hy1] at h
      exact hBinj t (hρm x (by simp [hx1])) (hρm y (by simp [hy1]))
        (padProd_injective (hb₀.trans (Nat.le_add_right _ _)) n h)
    · refine hemb.injective (eq.injective (funext fun i => mul_left_cancel₀ hx ?_))
      have := congrFun hwe i.succ
      simp only [w, Fin.cons_succ, Pi.smul_apply, smul_eq_mul] at this
      rw [← ha0] at this
      exact this
  -- immersion
  have hdinj : ∀ t m, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, V') (J t) m) := by
    intro t m
    have hJt : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, V') (J t) m :=
      ((hJ.comp (contMDiff_const.prodMk contMDiff_id) :) : ContMDiff (𝓡∂ n) 𝓘(ℝ, V') ∞ (J t))
        |>.mdifferentiableAt (by simp)
    by_cases hc : μ t * (1 - μ t) = 0
    · rcases hcase t hc with h0 | h1
      · rw [hJ₀ t h0, show (fun y => padProd r R n (j y)) = padProd r R n ∘ j from rfl]
        intro u v huv
        rw [mfderiv_padProd_comp _ (hj.mdifferentiableAt (by simp)),
          mfderiv_padProd_comp _ (hj.mdifferentiableAt (by simp))] at huv
        exact hjd m (padProd_injective (hr₀.trans (Nat.le_add_right _ _)) n huv)
      · rw [hJ₁ t h1, show (fun y => padProd r' R n (j' y)) = padProd r' R n ∘ j' from rfl]
        intro u v huv
        rw [mfderiv_padProd_comp _ (hj'.mdifferentiableAt (by simp)),
          mfderiv_padProd_comp _ (hj'.mdifferentiableAt (by simp))] at huv
        exact hj'd m (padProd_injective (hr₀'.trans (Nat.le_add_right _ _)) n huv)
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    let wd : TangentSpace (𝓡∂ n) m →L[ℝ] (Fin (q + 1) → ℝ) :=
      mfderiv (𝓡∂ n) 𝓘(ℝ, Fin (q + 1) → ℝ) w m
    have hwu : wd u = 0 := by
      have h1 := mfderiv_clm_comp π hJt u
      have h2 : (mfderiv (𝓡∂ n) 𝓘(ℝ, Fin (q + 1) → ℝ) (π ∘ J t) m u : Fin (q + 1) → ℝ) =
          (μ t * (1 - μ t)) • wd u := by
        rw [show π ∘ J t = ⇑((μ t * (1 - μ t)) • ContinuousLinearMap.id ℝ (Fin (q + 1) → ℝ)) ∘ w
          from funext (hπJ t)]
        exact mfderiv_clm_comp _ (hw.mdifferentiableAt (by simp)) u
      exact (smul_eq_zero.1 ((h2.symm.trans h1).trans ((congrArg π hu).trans (map_zero π)))
        ).resolve_left hc
    have hau : mfderiv (𝓡∂ n) 𝓘(ℝ) a m u = 0 := by
      rw [show a = ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (q + 1) => ℝ) 0) ∘ w
        from funext fun y => by simp [w]]
      exact (mfderiv_clm_comp _ (hw.mdifferentiableAt (by simp)) u).trans
        ((congrArg _ hwu).trans (map_zero _))
    by_cases hm : a m = 0
    · have hm1 : ρ m = 1 := (sub_eq_zero.1 hm).symm
      have hmV : m ∈ V := hρm m (by simp [hm1])
      have hρu : mfderiv (𝓡∂ n) 𝓘(ℝ) ρ m u = 0 := by
        have e1 : (ρ : M → ℝ) = (fun _ => (1 : ℝ)) - a := funext fun y => by simp [a]
        rw [e1, mfderiv_sub mdifferentiableAt_const (ha.mdifferentiableAt (by simp)),
          mfderiv_const]
        exact (zero_sub (mfderiv (𝓡∂ n) 𝓘(ℝ) a m u : ℝ)).trans (by rw [hau]; exact neg_zero)
      have hd1 : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, V') (fun y => ρ y • P t y) m :=
        MDifferentiableAt.fun_smul (ρ.contMDiff.mdifferentiableAt (by simp)) (hP t m hmV)
      have hQm : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, V') (Qi t) m :=
        (((contMDiff_const (I := 𝓡∂ n) (I' := 𝓘(ℝ)) (c := 1 - μ t)).smul
          ((padProd r R n).contMDiff.comp hj)).add
          ((contMDiff_const (I := 𝓡∂ n) (I' := 𝓘(ℝ)) (c := μ t)).smul
            ((padProd r' R n).contMDiff.comp hj'))).mdifferentiableAt (by simp)
      have hBkm : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, V') Bk m :=
        ((lastBlockProd R₀ (q + 1) n).contMDiff.comp hw).mdifferentiableAt (by simp)
      have hd2 : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, V') (fun y => a y • Qi t y) m :=
        MDifferentiableAt.fun_smul (ha.mdifferentiableAt (by simp)) hQm
      have e := ((hd1.hasMFDerivAt.add hd2.hasMFDerivAt).add
        (hBkm.hasMFDerivAt.const_smul (μ t * (1 - μ t)))).mfderiv
      have h0 : (mfderiv (𝓡∂ n) 𝓘(ℝ, V') (P t) m u : V') = 0 := by
        have e' := DFunLike.congr_fun e u
        have e₁ := mfderiv_smul_apply_of_eq_zero (ρ.contMDiff.mdifferentiableAt (by simp))
          (hP t m hmV) hρu
        have e₂ := mfderiv_smul_apply_of_eq_zero (ha.mdifferentiableAt (by simp)) hQm hau
        have e₃ : (mfderiv (𝓡∂ n) 𝓘(ℝ, V') Bk m u : V') = 0 :=
          (mfderiv_clm_comp _ (hw.mdifferentiableAt (by simp)) u).trans
            ((congrArg _ hwu).trans (map_zero _))
        let d₁ : V' := mfderiv (𝓡∂ n) 𝓘(ℝ, V') (fun y => ρ y • P t y) m u
        let d₂ : V' := mfderiv (𝓡∂ n) 𝓘(ℝ, V') (fun y => a y • Qi t y) m u
        let d₃ : V' := mfderiv (𝓡∂ n) 𝓘(ℝ, V') Bk m u
        change (mfderiv (𝓡∂ n) 𝓘(ℝ, V') (J t) m u : V') =
          d₁ + d₂ + (μ t * (1 - μ t)) • d₃ at e'
        change d₁ = _ at e₁
        change d₂ = _ at e₂
        change d₃ = _ at e₃
        let dP : V' := mfderiv (𝓡∂ n) 𝓘(ℝ, V') (P t) m u
        rw [show d₁ = dP from e₁.trans (by rw [hm1]; exact one_smul ℝ dP),
          show d₂ = 0 from e₂.trans (by rw [hm]; exact zero_smul ℝ (_ : V')),
          show d₃ = 0 from e₃, smul_zero, add_zero, add_zero] at e'
        exact e'.symm.trans hu
      have hJBm : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, (Fin rb → ℝ) × (Fin n → ℝ)) (JB t) m :=
        ((hB.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
          (fun x hx => ⟨mem_univ t, hx⟩)).contMDiffAt (hV.mem_nhds hmV)).mdifferentiableAt
            (WithTop.coe_ne_zero.2 WithTop.top_ne_zero)
      exact (injective_iff_map_eq_zero _).1 (hBd t m hmV) u
        (padProd_injective (hb₀.trans (Nat.le_add_right _ _)) n
          (((mfderiv_padProd_comp _ hJBm u).symm.trans h0).trans (map_zero _).symm))
    · refine (injective_iff_map_eq_zero _).1 (hBd' m) u
        ((smul_eq_zero.1 ?_).resolve_left hm)
      refine (mfderiv_smul_apply_of_eq_zero (ha.mdifferentiableAt (by simp))
        (hBm.mdifferentiableAt (by simp)) hau).symm.trans ?_
      let tl : (Fin (q + 1) → ℝ) →L[ℝ] (Fin q → ℝ) :=
        ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ
      rw [show (fun y => a y • B y) = ⇑tl ∘ w from funext fun y => funext fun i => by
        simp [tl, w]]
      exact (mfderiv_clm_comp _ (hw.mdifferentiableAt (by simp)) u).trans
        ((congrArg _ hwu).trans (map_zero _))
  -- bounded
  obtain ⟨CB, hCB⟩ := hBbdd.exists_norm_le
  obtain ⟨C₁, hC₁⟩ := (isCompact_range ((continuous_fst.comp
    ((padProd r R n).continuous.comp hj.continuous)))).isBounded.exists_norm_le
  obtain ⟨C₂, hC₂⟩ := (isCompact_range ((continuous_fst.comp
    ((padProd r' R n).continuous.comp hj'.continuous)))).isBounded.exists_norm_le
  obtain ⟨C₃, hC₃⟩ := (isCompact_range ((continuous_fst.comp
    ((lastBlockProd R₀ (q + 1) n).continuous.comp hw.continuous)))).isBounded.exists_norm_le
  have hbdd : Bornology.IsBounded (range fun z : F × M => (J z.1 z.2).1) := by
    let C₀ := ‖padCLM rb R‖ * max CB 0
    refine (Metric.isBounded_closedBall (x := (0 : Fin R → ℝ))
      (r := C₀ + (max C₁ 0 + max C₂ 0) + max C₃ 0)).subset ?_
    rintro _ ⟨⟨t, m⟩, rfl⟩
    rw [mem_closedBall_zero_iff]
    obtain ⟨hρl, hρu⟩ := hρ01 m
    obtain ⟨hμl, hμu⟩ := hμI t
    have hsm : ∀ (c C : ℝ) (v : Fin R → ℝ), 0 ≤ c → c ≤ 1 → ‖v‖ ≤ C → ‖c • v‖ ≤ C := by
      intro c C v h0 h1 hv
      rw [norm_smul, Real.norm_of_nonneg h0]
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans hv
    have b1 : ‖ρ m • (P t m).1‖ ≤ C₀ := by
      by_cases hm : ρ m = 0
      · simp only [hm, zero_smul, norm_zero, C₀]
        positivity
      refine hsm _ _ _ hρl hρu (((padCLM rb R).le_opNorm _).trans ?_)
      exact mul_le_mul_of_nonneg_left
        ((hCB _ ⟨(t, m), ⟨mem_univ _, hρm m hm⟩, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _)
    have b2 : ‖a m • (Qi t m).1‖ ≤ max C₁ 0 + max C₂ 0 := by
      refine hsm _ _ _ (sub_nonneg.2 hρu) (sub_le_self _ hρl) ((norm_add_le _ _).trans ?_)
      exact add_le_add
        (hsm _ _ _ (sub_nonneg.2 hμu) (sub_le_self _ hμl)
          ((hC₁ _ (mem_range_self m)).trans (le_max_left _ _)))
        (hsm _ _ _ hμl hμu ((hC₂ _ (mem_range_self m)).trans (le_max_left _ _)))
    have b3 : ‖(μ t * (1 - μ t)) • (Bk m).1‖ ≤ max C₃ 0 :=
      hsm _ _ _ (mul_nonneg hμl (sub_nonneg.2 hμu))
        (mul_le_one₀ hμu (sub_nonneg.2 hμu) (sub_le_self _ hμl))
        ((hC₃ _ (mem_range_self m)).trans (le_max_left _ _))
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) b3)
  refine ⟨R, J, ρ, O ∩ V, hb₀.trans (Nat.le_add_right _ _), hr₀.trans (Nat.le_add_right _ _),
    hr₀'.trans (Nat.le_add_right _ _), hJ, hinj, hdinj, hbdd, hJ₀, hJ₁, hρ01, hV0, fun t m => ?_,
    hOo.inter hV, subset_inter hKO hKV, inter_subset_right,
    fun t m hm => ⟨hO hm.1, hJone t m (hO hm.1)⟩⟩
  change ρ m • (JB t m).2 + a m • ((1 - μ t) • (j m).2 + μ t • (j' m).2) +
    (μ t * (1 - μ t)) • (0 : Fin n → ℝ) = _
  simp [a]

end FusionFieldTheory
