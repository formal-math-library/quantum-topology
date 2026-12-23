/-
Every factorisation comes from a framed cover.
-/
import Canon.Lemmas.GromovWitten.Hurwitz.Cover.Covering
import Canon.Lemmas.GromovWitten.Hurwitz.Cover.Isomorphism
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Count
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Curve

/-!
# The framed cover of a factorisation

The transpositions of a factorisation define a covering of the plane less the critical values.  It
is completed to a compact surface, with one simple critical point over each critical value and one
pole for each cycle of the product.

## Main results

* `GromovWitten.FramedCover.exists_factorisation_eq`: the cover of a factorisation.
* `GromovWitten.FramedCover.exists_monodromy`: framed covers correspond to factorisations.
-/

open Set Function Metric Topology Filter Manifold
open StableMappingClass.Moduli
open scoped Manifold ContDiff Real

noncomputable section

namespace GromovWitten

variable {r n : ℕ} {b : Fin r → ℂ} {w : Fin n → ℕ}

/-- Small discs round the critical values. -/
theorem Anchor.exists_discs (B : Anchor b w) (hb : Injective b) :
    ∃ ρ > (0 : ℝ), Pairwise (Disjoint on fun j => ball (b j) ρ) ∧ ∀ j, ‖b j‖ + ρ ≤ B.radius := by
  have h : ∀ᶠ ρ : ℝ in 𝓝[>] 0, (∀ j, ρ ≤ B.radius - ‖b j‖) ∧
      ∀ j l, j ≠ l → ρ ≤ dist (b j) (b l) / 2 := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Filter.Eventually.and (eventually_all.2 fun j => ?_) (eventually_all.2 fun j =>
        eventually_all.2 fun l => eventually_imp_distrib_left.2 fun hjl => ?_))
    · exact Iic_mem_nhds (sub_pos.2 (B.norm_lt j))
    · exact Iic_mem_nhds (half_pos (dist_pos.2 (hb.ne hjl)))
  obtain ⟨ρ, ⟨h1, h2⟩, hρ : 0 < ρ⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨ρ, hρ, fun j l hjl => ball_disjoint_ball (by linarith [h2 j l hjl]), fun j => by
    linarith [h1 j]⟩

/-- The parameter of an end leads into it. -/
theorem endValue_mem_endSet {ι : Type*} (p : ι → ℂ) {ρ : ι → ℝ} (hρ : ∀ i, 0 < ρ i) {R : ℝ}
    (hR : 0 < R) (e : Option ι) {v : ℂ} (hv : v ∈ ring 0 1) :
    endValue p ρ R e v ∈ endSet p ρ R e := by
  obtain ⟨g, hg, hgS, -⟩ := exists_equiv_endSet p hρ hR e
  rw [← hgS] at hv
  obtain ⟨z, hz, rfl⟩ := hv
  rwa [← hg, g.symm_apply_apply]

/-- One exponent is two and the others are one. -/
theorem exists_eq_two {ι : Type*} [Fintype ι] {k : ι → ℕ} (hk : ∀ a, 0 < k a)
    (h : ∑ a with k a ≠ 1, k a = 2) : ∃ a₀, k a₀ = 2 ∧ ∀ a, a ≠ a₀ → k a = 1 := by
  classical
  have h2 : (Finset.univ.filter fun a => k a ≠ 1).card * 2 ≤ 2 :=
    (Finset.card_nsmul_le_sum _ k 2 fun a ha => by
      have := hk a
      have := (Finset.mem_filter.1 ha).2
      omega).trans h.le
  have h1 : (Finset.univ.filter fun a => k a ≠ 1).card ≠ 0 := fun h0 => by
    rw [Finset.card_eq_zero.1 h0, Finset.sum_empty] at h
    omega
  obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.1 
    (show (Finset.univ.filter fun a => k a ≠ 1).card = 1 by omega)
  rw [ha₀, Finset.sum_singleton] at h
  refine ⟨a₀, h, fun a ha => by_contra fun hka => ha ?_⟩
  exact Finset.mem_singleton.1 (ha₀ ▸ Finset.mem_filter.2 ⟨Finset.mem_univ a, hka⟩)

/-- The homomorphism of a factorisation. -/
theorem Anchor.exists_hom (B : Anchor b w) {τ : Fin r → Equiv.Perm (Σ i, Fin (w i))}
    (hτ : τ ∈ factorisations w r) :
    ∃ φ : FundamentalGroup ↥(range b)ᶜ B.base →* Equiv.Perm (Σ i, Fin (w i)),
      (∀ k, φ (B.loop (B.order k)) = τ k) ∧ ∀ s t, ∃ γ, φ γ s = t := by
  let Λ := MulEquiv.ofBijective (FreeGroup.lift B.loop) B.bijective_lift
  let φ : FundamentalGroup ↥(range b)ᶜ B.base →* Equiv.Perm (Σ i, Fin (w i)) :=
    (FreeGroup.lift fun j => τ (B.order.symm j)).comp Λ.symm.toMonoidHom
  have hΛ : ∀ j, Λ.symm (B.loop j) = .of j := fun j => by
    rw [Λ.symm_apply_eq]
    simp [Λ]
  have hφ : ∀ k, φ (B.loop (B.order k)) = τ k := fun k => by
    simp [φ, hΛ]
  refine ⟨φ, hφ, fun s t => ?_⟩
  obtain ⟨⟨g, hg⟩, hgs⟩ := hτ.2.2.exists_smul_eq s t
  have h : Subgroup.closure (range τ) ≤ φ.range := (Subgroup.closure_le _).2 <| by
    rintro _ ⟨k, rfl⟩
    exact ⟨_, hφ k⟩
  obtain ⟨γ, rfl⟩ := h hg
  exact ⟨γ, hgs⟩

/-- The fibres of a covering have equally many points. -/
theorem encard_preimage_eq {Y V : Type*} [TopologicalSpace Y] [TopologicalSpace V]
    [PathConnectedSpace V] {q : Y → V} (cov : IsCoveringMap q) {z₀ : V} {S : Type*} [Fintype S]
    (ε : S ≃ q ⁻¹' {z₀}) (z : V) : (q ⁻¹' {z}).encard = Fintype.card S := by
  have e := ε.trans (Equiv.ofBijective _
    (cov.monodromy_bijective (.mk (PathConnectedSpace.somePath z₀ z))))
  rw [encard, ← ENat.card_congr e, ENat.card_eq_coe_fintype_card]

namespace FramedCover

/-- **The framed cover of a factorisation.** -/
theorem exists_factorisation_eq (B : Anchor b w) (hb : Injective b) (hw : ∀ i, 0 < w i) (hn : 0 < n)
    {τ : Fin r → Equiv.Perm (Σ i, Fin (w i))} (hτ : τ ∈ factorisations w r) :
    ∃ C : FramedCover b w, C.factorisation B = τ := by
  classical
  obtain ⟨φ, hφ, htrans⟩ := B.exists_hom hτ
  obtain ⟨ρ, hρ, hdisj, hin⟩ := B.exists_discs hb
  have hS : Nonempty (Σ i, Fin (w i)) := ⟨⟨⟨0, hn⟩, ⟨0, hw _⟩⟩⟩
  obtain ⟨Y, _, _, _, _, q, cov, ε, hqd, hε⟩ := exists_riemannSurface_covering B.base φ htrans
  have hYne : Nonempty Y := PathConnectedSpace.nonempty
  obtain ⟨X, tX, cX, rX, hX, j, m, o, k, c, hj, hjd, hk, hc, hcs, hc0, hcov, hcq, hcend, -⟩ :=
    exists_compactCover hqd b (fun z ⟨y, hy⟩ => hy ▸ (q y).2)
      (IsCoveringMapOn.of_isCoveringMap_subtype (finite_range b).isClosed.isOpen_compl
        (fun y => (q y).2) cov) (d := Fintype.card (Σ i, Fin (w i)))
      (fun z hz => by
        rw [← encard_preimage_eq cov ε ⟨z, hz⟩]
        congr 1
        ext y
        simp [Subtype.ext_iff]) (ρ := fun _ => ρ) (fun _ => hρ) hdisj
      B.radius_pos hin
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hball : ∀ {u : ℂ}, u ∈ ring 0 1 → u ∈ ball (0 : ℂ) 1 := fun hu => mem_ball_zero_iff.2 hu.2
  have ht : ∀ a, ∀ u ∈ ball (0 : ℂ) 1, u ∈ (c a).target := fun a u hu => (hc a).2 ▸ hu
  have hsrc : ∀ a, ∀ u ∈ ball (0 : ℂ) 1, (c a).symm u ∈ (c a).source := fun a u hu =>
    (c a).map_target (ht a u hu)
  have hcinj : Injective fun a => (c a).symm 0 := fun a a' h => by
    by_contra hne
    exact disjoint_left.1 (hcs hne) (hsrc a 0 h0) ((congrArg (· ∈ (c a').source) h).mpr
      (hsrc a' 0 h0))
  -- the function
  set f : X → ℂ := extend j (fun y => (q y : ℂ)) (extend (fun a => (c a).symm 0)
    (fun a => endValue b (fun _ => ρ) B.radius (o a) 0) 0)
  have hfj : ∀ y, f (j y) = q y := fun y => hj.injective.extend_apply _ _ y
  have hf : ∀ a, ∀ u ∈ ball (0 : ℂ) 1,
      f ((c a).symm u) = endValue b (fun _ => ρ) B.radius (o a) (u ^ k a) := fun a u hu => by
    rcases eq_or_ne u 0 with rfl | hu0
    · rw [zero_pow (hk a).ne']
      exact (extend_apply' _ _ _ fun ⟨y, hy⟩ => hc0 a ⟨y, hy⟩).trans (hcinj.extend_apply _ _ a)
    · obtain ⟨y, hy, hqy⟩ := hcq a u ⟨norm_pos_iff.2 hu0, mem_ball_zero_iff.1 hu⟩
      rw [← hy, hfj, hqy]
  have hfd : ∀ y, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω f (j y) := fun y =>
    isLocalDiffeomorphAt_of_comp_right (hjd y) ((funext hfj : f ∘ j = fun y => (q y : ℂ)) ▸ hqd y)
  have hd : ∀ a, ∀ u ∈ ball (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (c a).symm u :=
    fun a u hu => isLocalDiffeomorphAt_coord_symm (hc a).1 (ht a u hu)
  -- the ends
  choose! A hAj hqA using hcq
  have hP : ∀ e, IsPowerEnds q (endValue b (fun _ => ρ) B.radius e)
      (fun a : {a // o a = e} => k a) fun a => A a := fun e => by
    refine ⟨fun a => hk a, fun a u hu => ?_, fun a => ?_, fun a u hu v hv h => ?_,
      fun a a' haa => ?_, fun y hy => ?_⟩
    · rw [hqA a u hu, a.2]
    · refine hj.isInducing.continuousOn_iff.2 (ContinuousOn.congr (f := (c a).symm) (fun u hu => ?_)
        (hAj a))
      exact (hd a u (hball hu)).contMDiffAt.continuousAt.continuousWithinAt
    · exact (c a).symm.injOn (ht a u (hball hu)) (ht a v (hball hv))
        (by rw [← hAj a u hu, ← hAj a v hv, h])
    · refine disjoint_left.2 ?_
      rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, h⟩
      refine disjoint_left.1 (hcs fun h' => haa (Subtype.ext h')) (hsrc a u (hball hu)) ?_
      rw [← hAj a u hu, ← h, hAj a' v hv]
      exact hsrc a' v (hball hv)
    · obtain ⟨v, hv, hvy⟩ := hy
      obtain ⟨a, ha, hya⟩ := hcend e y
        (hvy ▸ endValue_mem_endSet b (fun _ => hρ) B.radius_pos e hv)
      have hu : c a (j y) ∈ ring 0 1 := by
        have h1 := (hc a).2 ▸ (c a).map_source hya
        refine ⟨norm_pos_iff.2 fun h2 => hc0 a ⟨y, ?_⟩, mem_ball_zero_iff.1 h1⟩
        rw [← h2, (c a).left_inv hya]
      exact ⟨⟨a, ha⟩, _, hu, hj.injective ((hAj a _ hu).trans ((c a).left_inv hya))⟩
  have hcrit : ∀ l, ∃ a₀ : {a // o a = some l}, k a₀ = 2 ∧
      ∀ a : {a // o a = some l}, a ≠ a₀ → k a = 1 := fun l => by
    refine exists_eq_two (fun a => hk a) (Eq.trans ?_
      (Equiv.Perm.card_support_eq_two.2 (hτ.1 (B.order.symm l))))
    rw [← hφ, B.order.apply_symm_apply]
    exact ((hP (some l)).card_support_loop cov hρ (fun l' hl' => by_contra fun hne =>
      disjoint_left.1 (hdisj hne) (mem_ball_self hρ) hl') ε fun s => hε _ s).symm
  choose κ hκ hκ1 using hcrit
  obtain ⟨γ, hγ⟩ := B.exists_path
  have hrot : φ (FundamentalGroup.fromPath (.mk γ)) = rotation w := by
    rw [← B.prod_loop γ hγ, map_list_prod, List.map_ofFn, ← hτ.2.1]
    exact congrArg (fun l => (List.ofFn l).prod) (funext hφ)
  obtain ⟨e, u, hke, hu, hεA⟩ := (hP none).exists_equiv_of_rotation cov hw (ε := ε) hγ
    fun s => (hε _ s).trans (by rw [hrot])
  have hsome : ∀ {a l}, o a = some l → ∀ v ∈ ball (0 : ℂ) 1,
      f ((c a).symm v) = b l + ρ * v ^ k a := fun {a l} ha v hv => by
    rw [hf a v hv, ha]
    rfl
  have hnone : ∀ i, ∀ v ∈ ball (0 : ℂ) 1, f ((c (e i)).symm v) = B.radius / v ^ w i := by
    intro i v hv
    rw [hf _ v hv, (e i).2, hke]
    rfl
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hRC : (B.radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 B.radius_pos.ne'
  have hord : ∀ {a l}, o a = some l → RiemannSurface.order (fun y => f y - f ((c a).symm 0))
      ((c a).symm 0) = ((k a : ℤ) : WithTop ℤ) := fun {a l} ha => by
    refine StableMappingClass.Moduli.order_eq_of_zpow (hc a).1 (ht a 0 h0) hρC ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h0)] with v hv
    rw [hsome ha v hv, hsome ha 0 h0, zero_pow (hk a).ne', mul_zero, add_zero, add_sub_cancel_left,
      zpow_natCast]
  have hpole : ∀ a, (∀ i, (c (e i)).symm 0 ≠ (c a).symm 0) → ∃ l, o a = some l := fun a ha => by
    rcases ho : o a with - | l
    · obtain ⟨i, hi⟩ := e.surjective ⟨a, ho⟩
      exact absurd (by rw [hi]) (ha i)
    · exact ⟨l, rfl⟩
  have hpts : ∀ x, x ∈ range j ∨ ∃ a, (c a).symm 0 = x := fun x => eq_univ_iff_forall.1 hcov x
  have hdense : Dense (range j) := fun x => by
    rcases hpts x with h | ⟨a, rfl⟩
    · exact subset_closure h
    · refine mem_closure_of_tendsto (f := (c a).symm) (b := 𝓝[≠] 0)
        ((hd a 0 h0).contMDiffAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [ring_mem_nhdsNE] with v hv using ⟨A a v, hAj a v hv⟩
  have hXp : PreconnectedSpace X :=
    ⟨hdense.closure_eq ▸ (isPreconnected_range hj.continuous).closure⟩
  have hXc : ConnectedSpace X := { toNonempty := hYne.map j }
  have hbase := ne_zero_of_mem_ring le_rfl B.radius_div_base_mem_ring
  have hscale : ∀ i, B.scale i * (B.start i / u i) ≠ 0 ∧
      B.radius * (B.scale i * (B.start i / u i)) ^ w i = 1 := fun i => by
    have h : B.radius * (B.scale i * (B.start i / u i)) ^ w i = 1 := by
      rw [mul_pow, div_pow, B.start_pow, hu, div_self hbase, mul_one, B.scale_pow]
    exact ⟨fun h' => by rw [h', zero_pow (hw i).ne', mul_zero] at h; exact zero_ne_one h, h⟩
  let C : FramedCover b w :=
    { carrier := X
      pole := fun i => (c (e i)).symm 0
      injective_pole := hcinj.comp (Subtype.val_injective.comp e.injective)
      toFun := f
      crit := fun l => (c (κ l)).symm 0
      isSimpleCover :=
        { pos := hw
          injective := fun l l' h => Option.some_injective _
            ((κ l).2.symm.trans ((congrArg o (hcinj h)).trans (κ l').2))
          mdifferentiableAt := fun x hx => by
            rcases hpts x with ⟨y, rfl⟩ | ⟨a, rfl⟩
            · exact (hfd y).mdifferentiableAt (by simp)
            · obtain ⟨l, hl⟩ := hpole a hx
              refine mdifferentiableAt_of_comp (hd a 0 h0) (DifferentiableAt.mdifferentiableAt
                (DifferentiableAt.congr_of_eventuallyEq (f := fun v => b l + ρ * v ^ k a)
                  (by fun_prop) ?_))
              exact eventually_of_mem (isOpen_ball.mem_nhds h0) (hsome hl)
          order_mark := fun i => by
            refine StableMappingClass.Moduli.order_eq_of_zpow (hc _).1 (ht _ 0 h0) hRC ?_
            filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h0)] with v hv
            rw [hnone i v hv, zpow_neg, zpow_natCast, div_eq_mul_inv]
          order_crit := fun l => by
            rw [hord (κ l).2, hκ]
            rfl
          order_eq_one := fun x hx hx' => by
            rcases hpts x with ⟨y, rfl⟩ | ⟨a, rfl⟩
            · exact order_sub_eq_one_of_isLocalDiffeomorphAt (hfd y)
            · obtain ⟨l, hl⟩ := hpole a hx
              rw [hord hl, hκ1 l ⟨a, hl⟩ fun h => hx' l (by rw [← h])]
              rfl }
      apply_crit := fun l => by
        rw [hsome (κ l).2 0 h0, zero_pow (hk _).ne', mul_zero, add_zero]
      coord := fun i x => B.scale i * (B.start i / u i) * c (e i) x
      order_coord := fun i => by
        refine StableMappingClass.Moduli.order_eq_of_zpow (m := 1) (hc _).1 (ht _ 0 h0)
          (hscale i).1 ?_
        filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h0)] with v hv
        rw [(c (e i)).right_inv (ht _ v hv), zpow_one]
      tendsto_coord := fun i => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [mem_nhdsWithin_of_mem_nhds ((c (e i)).open_source.mem_nhds (hsrc _ 0 h0)),
          self_mem_nhdsWithin] with x hx hx0
        have hv : c (e i) x ≠ 0 := fun h => hx0 (by rw [← h, (c (e i)).left_inv hx]; rfl)
        have h1 := hnone i (c (e i) x) ((hc _).2 ▸ (c (e i)).map_source hx)
        rw [(c (e i)).left_inv hx] at h1
        rw [h1, mul_pow, ← (hscale i).2]
        field_simp }
  have hJb : ∀ y, j y ∈ C.body := fun y => by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      exact hc0 (e i) ⟨y, hi.symm⟩
    · show f (j y) ∉ range b
      rw [hfj]
      exact (q y).2
  let J : Y → C.body := fun y => ⟨j y, hJb y⟩
  have hJ : Continuous J := hj.continuous.subtype_mk _
  have hJq : ∀ y, C.proj (J y) = q y := fun y => Subtype.ext (hfj y)
  have hlabel : ∀ s, (C.label B s : C.body) = J (ε s) := by
    rintro ⟨i, m⟩
    have hs0 : B.start i ≠ 0 := fun h => hbase (by rw [← B.start_pow i, h, zero_pow (hw i).ne'])
    have hu0 : u i ≠ 0 := fun h => hbase (by rw [← hu i, h, zero_pow (hw i).ne'])
    have hζ : (u i / B.start i) ^ w i = 1 := by rw [div_pow, hu, B.start_pow, div_self hbase]
    have hζr : ∀ {v : ℂ}, v ∈ ring 0 1 → u i / B.start i * v ∈ ring 0 1 := fun {v} hv => by
      rw [ring, mem_ofPred, norm_mul, Complex.norm_eq_one_of_pow_eq_one hζ (hw i).ne', one_mul]
      exact hv
    have hend : C.IsPoleEnd B.radius (B.scale i) i fun v => J (A (e i) (u i / B.start i * v)) := by
      refine ⟨hJ.comp_continuousOn (((hP none).continuousOn (e i)).comp (by fun_prop) fun _ => hζr),
        fun v hv => ?_, ?_, ?_⟩
      · show f (j (A (e i) _)) = _
        rw [hAj _ _ (hζr hv), hnone i _ (hball (hζr hv)), mul_pow, hζ, one_mul]
      · have h : Tendsto (fun v => u i / B.start i * v) (𝓝 0) (𝓝 0) :=
          Continuous.tendsto' (by fun_prop) 0 0 (mul_zero _)
        refine ((hd (e i) 0 h0).contMDiffAt.continuousAt.tendsto.comp h).mono_left
          nhdsWithin_le_nhds |>.congr' ?_
        filter_upwards [ring_mem_nhdsNE] with v hv using (hAj _ _ (hζr hv)).symm
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [ring_mem_nhdsNE] with v hv
        have hv0 := ne_zero_of_mem_ring le_rfl hv
        show _ = B.scale i * (B.start i / u i) * c (e i) (j (A (e i) _)) / v
        rw [hAj _ _ (hζr hv), (c (e i)).right_inv (ht _ _ (hball (hζr hv)))]
        field_simp
    rw [hend.label_eq m, hεA, ← mul_assoc, div_mul_cancel₀ _ hs0]
  have hhom : C.monodromyHom B = φ := MonoidHom.ext fun γ => Equiv.ext fun s => by
    refine (C.label B).injective (Subtype.ext ?_)
    rw [label_monodromyHom, hlabel, ← hε, cov.map_monodromy C.isCoveringMap_proj hJ hJq]
    exact congrArg (fun x => (C.isCoveringMap_proj.monodromy γ x : C.body)) (Subtype.ext (hlabel s))
  exact ⟨C, funext fun k => by rw [factorisation, hhom, hφ]⟩

/-- **Framed covers and factorisations.**  The isomorphism classes of framed covers correspond to
the factorisations, and a framed cover has no automorphisms but the identity. -/
theorem exists_monodromy (hb : Injective b) (hw : ∀ i, 0 < w i) (hn : 0 < n) :
    ∃ M : FramedCover b w → Fin r → Equiv.Perm (Σ i, Fin (w i)), range M = factorisations w r ∧
      ∀ C D, (M C = M D ↔ ∃ e, C.IsIso D e) ∧ ∀ e e', C.IsIso D e → C.IsIso D e' → e = e' := by
  obtain ⟨B⟩ := nonempty_anchor hb hw
  refine ⟨fun C => C.factorisation B, Subset.antisymm ?_ fun τ hτ =>
    exists_factorisation_eq B hb hw hn hτ, fun C D =>
      ⟨⟨exists_isIso hn, fun ⟨e, h⟩ => h.factorisation_eq B⟩, fun e e' h h' => h.eq B hn h'⟩⟩
  rintro _ ⟨C, rfl⟩
  exact C.factorisation_mem B hb

end FramedCover

end GromovWitten
