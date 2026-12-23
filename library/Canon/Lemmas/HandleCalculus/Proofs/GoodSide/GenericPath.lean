/-
Generic paths of functions fixed near a closed set.
-/
import Canon.Lemmas.Manifold.CubicPerturbation
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.GenericPath

/-!
# Generic paths relative to a closed set

Two Morse functions which agree near a closed set are joined by a family which stays equal to
them near the set and is Morse but for finitely many times of one birth or death each. The cubic
perturbations are cut off near the set; where the cut-off interferes the two functions agree, so
small parameters leave the members Morse there, and small parameters without bad points exist
since the bad ones have small dimension.

## Main results

* `HandleCalculus.exists_path_isBirthPoint_rel`: births and deaths only;
* `HandleCalculus.exists_generic_path_rel`: one at a time.
-/

noncomputable section

open Set Filter Function Module Canon.BirthJet
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- Small parameters free finitely many pieces of bad points at once. -/
theorem exists_small_forall_not_isBadJet_of_span {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {ι : Type*} [Finite ι] {b : ℝ → ℝ}
    {V : ι → Set (ℝ × E)} {B : ι → ℝ × E → ℝ} {Λ : ι → P →ₗ[ℝ] ℝ × E → ℝ}
    (hV : ∀ i, IsOpen (V i)) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) (V i))
    (hΛ : ∀ i p, ContDiffOn ℝ ∞ (Λ i p) (V i)) (hb : ContDiff ℝ ∞ b)
    (hb0 : ∀ i, ∀ z ∈ V i, b z.1 ≠ 0)
    (hspan : ∀ i, ∀ z ∈ V i, ∀ q q' : Cubic E, ∃ p : P,
      Λ i p =ᶠ[𝓝 z] fun y => b y.1 * (q.eval y.2 + y.1 * q'.eval y.2))
    (hP : Nonempty ι → 0 < finrank ℝ P) {S : Set P} (hS : S ∈ 𝓝 0) :
    ∃ p ∈ S, ∀ i, ∀ z ∈ V i, ¬IsBadJet (B i + Λ i p) z := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, mem_of_mem_nhds hS, fun i => isEmptyElim i⟩
  set bad : ι → Set P := fun i => {p | ∃ z ∈ V i, IsBadJet (B i + Λ i p) z}
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => dimH (bad i))
  have hd : Dense (⋃ i, bad i)ᶜ := dense_compl_of_dimH_lt_finrank <| by
    rw [dimH_iUnion, ← hi]
    exact dimH_setOf_exists_isBadJet_lt (hV i) (hB i) (hΛ i) hb (hb0 i) (hspan i) (hP hι)
  obtain ⟨p, hpS, hp⟩ := mem_closure_iff_nhds.1 (hd 0) S hS
  exact ⟨p, hpS, fun i z hz h => hp (mem_iUnion.2 ⟨i, z, hz, h⟩)⟩

variable [CompactSpace M] [T2Space M] [NeZero n] {f₀ f₁ : M → ℝ} {N : Set M}

/-- Two Morse functions which agree near a closed set are joined by a family equal to them near it
whose degenerate critical points are births and deaths inside the interval. -/
theorem exists_path_isBirthPoint_rel (h₀ : IsMorseFunction (𝓡 n) f₀)
    (h₁ : IsMorseFunction (𝓡 n) f₁) (hN : IsClosed N) (heq : ∀ x ∈ N, f₁ =ᶠ[𝓝 x] f₀) :
    ∃ (F : ℝ → M → ℝ) (O : Set M),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => F q.1 q.2) ∧
      F 0 = f₀ ∧ F 1 = f₁ ∧ IsOpen O ∧ N ⊆ O ∧ (∀ t, EqOn (F t) f₀ O) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, IsCriticalPoint (𝓡 n) (F t) x →
        ¬IsNondegenerateCriticalPoint (𝓡 n) (F t) x →
          t ∈ Ioo (0 : ℝ) 1 ∧ IsBirthPoint n F t x := by
  classical
  set E := EuclideanSpace ℝ (Fin n)
  set W₀ : Set M := interior {x | f₁ x = f₀ x}
  have hNW : N ⊆ W₀ := fun x hx => mem_interior_iff_mem_nhds.2 (heq x hx)
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 n) (n := (⊤ : ℕ∞))
    hN (isOpen_interior (s := {x | f₁ x = f₀ x})).isClosed_compl
    (disjoint_left.2 fun x hx h => h (hNW hx))
  set O : Set M := interior {x | χ x = 0}
  have hNO : N ⊆ O := fun x hx =>
    mem_interior_iff_mem_nhds.2 (eventually_nhdsSet_iff_forall.1 hχ0 x hx)
  set O₁ : Set M := interior {x | χ x = 1}
  have hO₁ : ∀ x ∉ W₀, x ∈ O₁ := fun x hx =>
    mem_interior_iff_mem_nhds.2 (eventually_nhdsSet_iff_forall.1 hχ1 x hx)
  obtain ⟨ι, fs, -⟩ := SmoothBumpCovering.exists_isSubordinate (𝓡 n) (isClosed_univ (X := M))
    (U := fun _ => univ) fun _ _ => univ_mem
  have := fs.fintype
  set e : ι → OpenPartialHomeomorph M E := fun i => chartAt E (fs.c i)
  set ψ : ι → M → E := fun i x => (χ x * fs i x) • e i x
  have hψ : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, E) ∞ (ψ i) := fun i =>
    (χ.contMDiff.smul ((fs i).contMDiff_smul contMDiffOn_chart)).congr fun x =>
      mul_smul (χ x) (fs i x) (e i x)
  set B : ℝ → M → ℝ := fun t x => (1 - t) * f₀ x + t * f₁ x
  have : Nontrivial E := ⟨EuclideanSpace.single 0 1, 0, fun h => by
    simpa using congrArg (fun v : E => v 0) h⟩
  obtain ⟨κ, _, L, hκ, hL2, hL0, hL1, hLψ, hspan⟩ := exists_cubicPerturbation hψ
  have hBs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => B q.1 q.2 :=
    ((contMDiff_const.sub contMDiff_fst).mul (h₀.1.comp contMDiff_snd)).add
      (contMDiff_fst.mul (h₁.1.comp contMDiff_snd))
  -- small parameters leave nondegenerate what lies where the cut-off is not one
  have hK : IsCompact O₁ᶜ := (isOpen_interior.isClosed_compl).isCompact
  have hsmall : ∀ᶠ p in 𝓝 (0 : κ → ℝ), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ O₁ᶜ,
      IsCriticalPoint (𝓡 n) (fun x => B q.1 x + L p q.1 x) q.2 →
        IsNondegenerateCriticalPoint (𝓡 n) (fun x => B q.1 x + L p q.1 x) q.2 := by
    refine (isCompact_Icc.prod hK).eventually_forall_of_forall_eventually fun q hq => ?_
    have hH : ContMDiff (𝓘(ℝ, (κ → ℝ) × ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        fun r : ((κ → ℝ) × ℝ) × M => B r.1.2 r.2 + L r.1.1 r.1.2 r.2 :=
      (hBs.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).add hL2
    have h0 : IsCriticalPoint (𝓡 n) (fun x => B q.1 x + L 0 q.1 x) q.2 →
        IsNondegenerateCriticalPoint (𝓡 n) (fun x => B q.1 x + L 0 q.1 x) q.2 := by
      have e : (fun x => B q.1 x + L 0 q.1 x) =ᶠ[𝓝 q.2] f₀ := by
        filter_upwards [isOpen_interior.mem_nhds
          (by_contra fun h => hq.2 (hO₁ q.2 h) : q.2 ∈ W₀)] with x hx
        have hx' : f₁ x = f₀ x := (interior_subset hx : x ∈ {x | f₁ x = f₀ x})
        simp [B, hx']
        ring
      exact fun hc => (h₀.2 q.2
        ((isCriticalPoint_iff_of_eventuallyEq e).1 hc)).congr_of_eventuallyEq e
    have := (isOpen_setOf_critical_imp_nondegenerate
      (K := fun r : (κ → ℝ) × ℝ => fun x => B r.2 x + L r.1 r.2 x) hH).mem_nhds
        (x := ((0, q.1), q.2)) h0
    exact (((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)).tendsto
        ((0 : κ → ℝ), q)).eventually this
  set W : ι → Set M := fun i => interior {x | fs i x = 1} ∩ O₁
  have hWs : ∀ i, W i ⊆ (e i).source := fun i x hx =>
    fs.mem_chartAt_source_of_eq_one (interior_subset hx.1 : x ∈ {x | fs i x = 1})
  set U : ι → Set (ℝ × E) := fun i => Ioo (0 : ℝ) 1 ×ˢ (e i '' W i)
  have hU : ∀ i, IsOpen (U i) := fun i => isOpen_Ioo.prod
    ((e i).isOpen_image_of_subset_source (isOpen_interior.inter isOpen_interior) (hWs i))
  have hsub : ∀ i, U i ⊆ univ ×ˢ (e i).target := fun i q hq => by
    obtain ⟨x, hx, hxq⟩ := hq.2
    exact ⟨trivial, hxq ▸ (e i).map_source (hWs i hx)⟩
  let Λ : ι → (κ → ℝ) →ₗ[ℝ] ℝ × E → ℝ := fun i =>
    LinearMap.pi fun y => (LinearMap.proj ((e i).symm y.2)).comp ((LinearMap.proj y.1).comp L)
  have hat : ∀ i, e i ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M := fun i =>
    IsManifold.chart_mem_maximalAtlas _
  obtain ⟨p, hpS, hp⟩ := exists_small_forall_not_isBadJet_of_span (Λ := Λ)
    (b := fun t => t * (1 - t)) (B := fun i q => B q.1 ((e i).symm q.2)) hU
    (fun i => (contDiffOn_familyInChart hBs (hat i)).mono (hsub i))
    (fun i p => (contDiffOn_familyInChart (K := L p) (hL2.comp
      (((contDiff_const.prodMk contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
        (hat i)).mono (hsub i)) (by fun_prop)
    (fun i z hz => mul_ne_zero hz.1.1.ne' (sub_pos.2 hz.1.2).ne')
    (fun i z hz q q' => by
      obtain ⟨p, hp⟩ := hspan i q q'
      refine ⟨p, ((hU i).eventually_mem hz).mono ?_⟩
      rintro ⟨t, y⟩ ⟨-, x, hx, rfl⟩
      have h1 : fs i x = 1 := (interior_subset hx.1 : x ∈ {x | fs i x = 1})
      have h2 : χ x = 1 := (interior_subset hx.2 : x ∈ {x | χ x = 1})
      have hx' : ψ i x = e i x := by simp [ψ, h1, h2]
      show L p t ((e i).symm (e i x)) = _
      rw [(e i).left_inv (hWs i hx), hp, hx']
      rfl) (fun h => have := hκ h; finrank_pos) hsmall
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => B q.1 q.2 + L p q.1 q.2 :=
    hBs.add (hL2.comp ((((contDiff_const (c := p)).prodMk contDiff_id).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd))
  refine ⟨fun t x => B t x + L p t x, O ∩ W₀, hF, funext fun x => by simp [B, hL0],
    funext fun x => by simp [B, hL1], isOpen_interior.inter isOpen_interior,
    subset_inter hNO hNW, fun t x hx => ?_, fun t ht x hc hnd => ?_⟩
  · have h0 : χ x = 0 := (interior_subset hx.1 : x ∈ {x | χ x = 0})
    have h1 : f₁ x = f₀ x := (interior_subset hx.2 : x ∈ {x | f₁ x = f₀ x})
    simp [B, hLψ p t x fun i => by simp [ψ, h0], h1]
    ring
  have htI : t ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨ht.1.lt_of_ne fun h => hnd ?_, ht.2.lt_of_ne fun h => hnd ?_⟩ <;> subst h
    · have e0 : (fun x => B 0 x + L p 0 x) = f₀ := funext fun x => by simp [B, hL0]
      simp only [e0] at hc ⊢
      exact h₀.2 x hc
    · have e1 : (fun x => B 1 x + L p 1 x) = f₁ := funext fun x => by simp [B, hL1]
      simp only [e1] at hc ⊢
      exact h₁.2 x hc
  refine ⟨htI, ?_⟩
  have hxO : x ∈ O₁ := by_contra fun h => hnd (hpS (t, x) ⟨ht, h⟩ hc)
  have hx : x ∈ W (fs.ind x (mem_univ x)) :=
    ⟨mem_interior_iff_mem_nhds.2 (fs.eventuallyEq_one x (mem_univ x)), hxO⟩
  generalize fs.ind x (mem_univ x) = i at hx
  exact ⟨e i, hat i, hWs i hx, (exists_isDegenerateJet_iff (F := fun t x => B t x + L p t x) hF
    (hat i) (hWs i hx)).2 ⟨hc, hnd⟩, hp i _ ⟨htI, mem_image_of_mem _ hx⟩⟩

/-- Two Morse functions which agree near a closed set are joined by a family equal to them near it
which is Morse except at finitely many times of one birth or death each. -/
theorem exists_generic_path_rel (h₀ : IsMorseFunction (𝓡 n) f₀) (h₁ : IsMorseFunction (𝓡 n) f₁)
    (hN : IsClosed N) (heq : ∀ x ∈ N, f₁ =ᶠ[𝓝 x] f₀) :
    ∃ F : ℝ → M → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => F q.1 q.2) ∧
      F 0 = f₀ ∧ F 1 = f₁ ∧ (∀ t, ∀ x ∈ N, F t =ᶠ[𝓝 x] f₀) ∧
      ∃ T : Finset ℝ, (T : Set ℝ) ⊆ Ioo 0 1 ∧
        (∀ t ∈ Icc (0 : ℝ) 1, t ∉ T → IsMorseFunction (𝓡 n) (F t)) ∧
        ∀ t ∈ T, ∃ z, IsBirthPoint n F t z ∧ ∀ x, x ≠ z → IsCriticalPoint (𝓡 n) (F t) x →
          IsNondegenerateCriticalPoint (𝓡 n) (F t) x := by
  classical
  obtain ⟨F, O', hF, hF0, hF1, hO', hNO', hFO, hdeg⟩ := exists_path_isBirthPoint_rel h₀ h₁ hN heq
  have hbad : IsClosed {q : ℝ × M | IsCriticalPoint (𝓡 n) (F q.1) q.2 ∧
      ¬IsNondegenerateCriticalPoint (𝓡 n) (F q.1) q.2} := by
    rw [← isOpen_compl_iff]
    convert isOpen_setOf_critical_imp_nondegenerate hF using 1
    ext q
    simp [imp_iff_not_or]
  set D : Set (ℝ × M) := Icc (0 : ℝ) 1 ×ˢ univ ∩ {q : ℝ × M | IsCriticalPoint (𝓡 n) (F q.1) q.2 ∧
      ¬IsNondegenerateCriticalPoint (𝓡 n) (F q.1) q.2}
  have hD : ∀ q ∈ D, q.1 ∈ Ioo (0 : ℝ) 1 ∧ IsBirthPoint n F q.1 q.2 := fun q hq =>
    hdeg q.1 hq.1.1 q.2 hq.2.1 hq.2.2
  have hfin : D.Finite := by
    refine ((isCompact_Icc.prod isCompact_univ).inter_right hbad).finite
      (isDiscrete_iff_forall_mem_exists_isOpen.2 fun q hq => ?_)
    obtain ⟨e, he, hqe, hb⟩ := (hD q hq).2
    have hev := hb.eventually_eq (isOpen_univ.prod e.open_target)
      (contDiffOn_familyInChart hF he) ⟨trivial, e.map_source hqe⟩
    have hmap : Tendsto (fun r : ℝ × M => (r.1, e r.2)) (𝓝 q) (𝓝 (q.1, e q.2)) :=
      continuousAt_fst.prodMk ((e.continuousAt hqe).comp continuousAt_snd)
    obtain ⟨O, hO, hOo, hqO⟩ := eventually_nhds_iff.1 ((hmap.eventually hev).and
      (continuousAt_snd.eventually (e.open_source.mem_nhds hqe)))
    refine ⟨O, hOo, Subset.antisymm (fun r hr => ?_) (singleton_subset_iff.2 ⟨hqO, hq⟩)⟩
    obtain ⟨v, hv⟩ := (exists_isDegenerateJet_iff hF he (hO r hr.1).2).2 hr.2.2
    have h := (hO r hr.1).1 v hv
    exact Prod.ext (congrArg Prod.fst h :) (e.injOn (hO r hr.1).2 hqe (congrArg Prod.snd h :))
  set Z : Finset M := (hfin.image Prod.snd).toFinset
  have hZ : ∀ q ∈ D, q.2 ∈ Z := fun q hq => (Set.Finite.mem_toFinset _).2 (mem_image_of_mem _ hq)
  obtain ⟨V, hV, hVd⟩ := Z.finite_toSet.t2_separation
  choose b hb using fun z : M =>
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) (c := z)).mem_iff.1
      ((hV z).2.mem_nhds (hV z).1)
  set c : Z → ℝ := fun z => ((Fintype.equivFin Z z : ℕ) : ℝ)
  set ψ : M → ℝ := fun x => ∑ z : Z, c z * b z.1 x
  have hψs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ :=
    ContMDiff.sum fun z _ => contMDiff_const.mul (b z.1).contMDiff
  have hψ : ∀ z : Z, ψ =ᶠ[𝓝 (z : M)] fun _ => c z := fun z => by
    filter_upwards [(hV z.1).2.mem_nhds (hV z.1).1, (b z.1).eventuallyEq_one] with x hx hx1
    show ∑ w : Z, c w * b w.1 x = c z
    rw [Finset.sum_eq_single z (fun w _ hw => ?_) (by simp), hx1, Pi.one_apply, mul_one]
    rw [image_eq_zero_of_notMem_tsupport (fun h => disjoint_left.1
      (hVd w.2 z.2 fun e => hw (Subtype.ext e)) ((hb w.1).2 h) hx), mul_zero]
  obtain ⟨r, hr, hrD⟩ : ∃ r > (0 : ℝ), ∀ q ∈ D, 2 * r < q.1 ∧ q.1 + 2 * r < 1 := by
    have : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ q ∈ D, 2 * r < q.1 ∧ q.1 + 2 * r < 1 :=
      hfin.eventually_all.2 fun q hq => by
        refine (IsOpen.eventually_mem (isOpen_Ioo.preimage (continuous_const.mul continuous_id)
          |>.inter (isOpen_Iio.preimage
            (continuous_const.add (continuous_const.mul continuous_id))))
          (x := (0 : ℝ)) (s := (fun r : ℝ => 2 * r) ⁻¹' Ioo (-1) q.1 ∩
            (fun r : ℝ => q.1 + 2 * r) ⁻¹' Iio 1) ?_).mono fun r hr => ⟨hr.1.2, hr.2⟩
        have := (hD q hq).1
        simp [this.1, this.2]; linarith
    obtain ⟨r, hr, hr0⟩ := ((this.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨r, hr0, hr⟩
  set γ : ℝ → ℝ := fun t => Real.smoothTransition (t / r) * Real.smoothTransition ((1 - t) / r)
  have hγ : ContDiff ℝ ∞ γ := by
    have := Real.smoothTransition.contDiff (n := ⊤)
    fun_prop
  have hγ1 : ∀ t ∈ Icc r (1 - r), γ t = 1 := fun t ht => by
    simp only [γ]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hr).2 ht.1),
      Real.smoothTransition.one_of_one_le ((one_le_div hr).2 (by linarith [ht.2])), one_mul]
  set H : ℝ × ℝ → M → ℝ := fun q x => F (q.2 + q.1 * γ q.2 * ψ x) x
  have hH : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      fun q : (ℝ × ℝ) × M => H q.1 q.2 := by
    refine hF.comp (ContMDiff.prodMk ?_ contMDiff_snd)
    have h1 := (contDiff_fst (E := ℝ) (F := ℝ) (𝕜 := ℝ) (n := ∞)).mul (hγ.comp contDiff_snd)
    exact ((contDiff_snd (E := ℝ) (F := ℝ) (𝕜 := ℝ)).contMDiff.comp contMDiff_fst).add
      ((h1.contMDiff.comp contMDiff_fst).mul (hψs.comp contMDiff_snd))
  set O : Set (ℝ × M) := Ioo r (1 - r) ×ˢ ⋃ z : Z, interior (V z.1 ∩ {x | ψ x = c z})
  have hO : IsOpen O := isOpen_Ioo.prod (isOpen_iUnion fun _ => isOpen_interior)
  have hDO : D ⊆ O := fun q hq => ⟨⟨by linarith [hrD q hq], by linarith [hrD q hq]⟩,
    mem_iUnion.2 ⟨⟨q.2, hZ q hq⟩, mem_interior_iff_mem_nhds.2 (Filter.inter_mem
      ((hV q.2).2.mem_nhds (hV q.2).1) (hψ ⟨q.2, hZ q hq⟩))⟩⟩
  have hout : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) \ O,
      IsCriticalPoint (𝓡 n) (H (ε, q.1)) q.2 →
        IsNondegenerateCriticalPoint (𝓡 n) (H (ε, q.1)) q.2 := by
    refine ((isCompact_Icc.prod isCompact_univ).diff hO).eventually_forall_of_forall_eventually
      fun q hq => ?_
    have h0 : H (0, q.1) = F q.1 := funext fun x => by simp [H]
    have := (isOpen_setOf_critical_imp_nondegenerate hH).mem_nhds (x := ((0, q.1), q.2)) (by
      show IsCriticalPoint (𝓡 n) (H (0, q.1)) q.2 → _
      rw [h0]
      exact fun hc => by_contra fun hn => hq.2 (hDO ⟨hq.1, hc, hn⟩))
    exact (((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)).tendsto ((0 : ℝ), q)).eventually this
  have hsmallε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ z : Z, |ε * c z| < r) ∧
      ∀ q ∈ D, ∀ q' ∈ D, q ≠ q' → ∀ z z' : Z, (z : M) = q.2 → (z' : M) = q'.2 →
        q.1 - ε * c z ≠ q'.1 - ε * c z' := by
    refine ((eventually_all.2 fun z => ?_).filter_mono nhdsWithin_le_nhds).and
      (hfin.eventually_all.2 fun q hq => hfin.eventually_all.2 fun q' hq' => ?_)
    · exact (continuous_abs.comp (continuous_id.mul continuous_const)).continuousAt.eventually
        (eventually_lt_nhds (by simpa using hr))
    · by_cases hqq : q = q'
      · exact Eventually.of_forall fun _ h => absurd hqq h
      by_cases ht : q.1 = q'.1
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) _ z z' hz hz' heq
        have : c z = c z' := by
          rw [ht] at heq
          exact mul_left_cancel₀ hε.ne' (by linarith)
        simp only [c, Nat.cast_inj, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq] at this
        exact hqq (Prod.ext ht (by rw [← hz, ← hz', this]))
      · refine Eventually.filter_mono nhdsWithin_le_nhds ?_
        refine (eventually_all.2 fun z => eventually_all.2 fun z' => ?_).mono
          fun ε hε _ z z' _ _ => hε z z'
        have hcont : Continuous fun ε : ℝ => (q.1 - ε * c z) - (q'.1 - ε * c z') := by fun_prop
        refine (hcont.continuousAt.eventually_ne (x := 0) (y := 0)
          (by simpa [sub_eq_zero] using ht)).mono fun ε h e => h (sub_eq_zero.2 e)
  obtain ⟨ε, ⟨hε1, hε2⟩, hε3⟩ := (hsmallε.and (hout.filter_mono nhdsWithin_le_nhds)).exists
  set G : ℝ → M → ℝ := fun t => H (ε, t)
  set T : Finset ℝ := (hfin.image fun q : ℝ × M => q.1 - ε * ψ q.2).toFinset
  have hGs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => G q.1 q.2 :=
    hH.comp (((contDiff_const (c := ε)).prodMk contDiff_id).contMDiff.comp contMDiff_fst
      |>.prodMk contMDiff_snd)
  have hψz : ∀ z : Z, ψ z = c z := fun z => (hψ z).self_of_nhds
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, IsCriticalPoint (𝓡 n) (G t) x →
      ¬IsNondegenerateCriticalPoint (𝓡 n) (G t) x →
        ∃ z : Z, x = z ∧ (t + ε * c z, x) ∈ D ∧ t ∈ T := by
    intro t ht x hc hn
    have hxO : (t, x) ∈ O := by_contra fun h => hn (hε3 (t, x) ⟨⟨ht, trivial⟩, h⟩ hc)
    obtain ⟨htr, hxU⟩ := hxO
    obtain ⟨z, hxz⟩ := mem_iUnion.1 hxU
    have hex : G t =ᶠ[𝓝 x] F (t + ε * c z) := by
      filter_upwards [isOpen_interior.mem_nhds hxz] with y hy
      simp only [G, H, hγ1 t ⟨htr.1.le, htr.2.le⟩, show ψ y = c z from (interior_subset hy).2,
        mul_one]
    have hmem : (t + ε * c z, x) ∈ D := by
      have := abs_lt.1 (hε1 z)
      refine ⟨⟨⟨by linarith [htr.1], by linarith [htr.2]⟩, trivial⟩, ?_, fun h => hn ?_⟩
      · exact ((isCriticalPoint_iff_of_eventuallyEq hex).1 hc)
      · exact IsNondegenerateCriticalPoint.congr_of_eventuallyEq h hex
    have hxz' : x = z := by_contra fun hne => disjoint_left.1 (hVd (hZ _ hmem) z.2 hne) (hV x).1
      (interior_subset hxz).1
    refine ⟨z, hxz', hmem, (Set.Finite.mem_toFinset _).2 ⟨_, hmem, ?_⟩⟩
    show t + ε * c z - ε * ψ x = t
    rw [hxz', hψz, add_sub_cancel_right]
  refine ⟨G, hGs, funext fun x => by simp [G, H, γ, hF0],
    funext fun x => by simp [G, H, γ, hF1],
    fun t x hx => eventually_of_mem (hO'.mem_nhds (hNO' hx)) fun y hy => hFO _ hy,
    T, fun t ht => ?_, fun t ht hT =>
      ⟨contMDiff_familyMember hGs t, fun x hc => by_contra fun hn => hT ?_⟩, fun t ht => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := (Set.Finite.mem_toFinset _).1 (Finset.mem_coe.1 ht)
    have := abs_lt.1 (hε1 ⟨q.2, hZ q hq⟩)
    simp only [show ψ q.2 = _ from hψz ⟨q.2, hZ q hq⟩]
    exact ⟨by linarith [hrD q hq], by linarith [hrD q hq]⟩
  · exact (key t ht x hc hn).choose_spec.2.2
  obtain ⟨q, hq, rfl⟩ := (Set.Finite.mem_toFinset _).1 ht
  set z : Z := ⟨q.2, hZ q hq⟩
  have hb' := abs_lt.1 (hε1 z)
  have hI : q.1 - ε * c z ∈ Ioo r (1 - r) :=
    ⟨by linarith [hrD q hq], by linarith [hrD q hq]⟩
  simp only [show ψ q.2 = c z from hψz z]
  refine ⟨q.2, ?_, fun x hx hc => by_contra fun hn => ?_⟩
  · obtain ⟨e, he, hqe, hbj⟩ := (hD q hq).2
    refine ⟨e, he, hqe, isBirthJet_congr ?_ (IsBirthJet.comp_add (ε * c z)
      (by rwa [sub_add_cancel]))⟩
    have hsym : Tendsto (fun w : ℝ × EuclideanSpace ℝ (Fin n) => (w.1, e.symm w.2))
        (𝓝 (q.1 - ε * c z, e q.2)) (𝓝 (q.1 - ε * c z, q.2)) := by
      have := continuousAt_fst.prodMk ((e.continuousAt_symm (e.map_source hqe)).comp
        (x := (q.1 - ε * c z, e q.2)) (f := Prod.snd) continuousAt_snd)
      simpa [ContinuousAt, e.left_inv hqe] using this
    filter_upwards [hsym.eventually (prod_mem_nhds (isOpen_Ioo.mem_nhds hI) (hψ z))] with w hw
    simp only [G, H, hγ1 w.1 ⟨hw.1.1.le, hw.1.2.le⟩, show ψ (e.symm w.2) = c z from hw.2, mul_one]
  · have hI' : q.1 - ε * c z ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hrD q hq], by linarith [hrD q hq]⟩
    obtain ⟨z', hz', hmem, -⟩ := key _ hI' x hc hn
    refine hε2 q hq _ hmem (fun h => hx (congrArg Prod.snd h).symm) z z' rfl hz'.symm ?_
    show q.1 - ε * c z = q.1 - ε * c z + ε * c z' - ε * c z'
    ring

end HandleCalculus

end
