/-
The change of the writhe under a change of picture in the cube.
-/
import Canon.Lemmas.Homfly.Writhe.Cutting
import Canon.Lemmas.Homfly.Writhe.Match
import Canon.Lemmas.Analysis.GaussLinking.LocalFormula
import Canon.Lemmas.Skein.CubeChart

/-!
# The change of the band linking under a change of picture

Two systems of framed closed curves show pictures of two arcs in the standard cube with the same
ends and agree outside. Then their band linkings differ by the Gauss linking integrals of the
cone closures of the pushed arcs of the two pictures.

## Main definitions

* `Homfly.Writhe.edge β M a`: the arcs of a picture pushed by `a`, over the unit interval.

## Main results

* `Homfly.Writhe.eventually_bandLinking_sub`: the difference.
-/

noncomputable section

namespace Homfly.Writhe

open Set Function Filter Skein GaussLinking
open Knot (coords3 coords3_injective)
open scoped ContDiff Topology Classical

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The arcs of a picture pushed by `a` times their side vectors, over the unit interval. -/
def edge (β M : Fin 2 → ℝ → R3) (a : ℝ) (r : Fin 2) (v : ℝ) : ℝ × ℝ × ℝ :=
  coords3 (β r (-3 + 6 * v) + a • M r (-3 + 6 * v))

/-- The two closed curves of the pushes of a picture, linked. -/
def closureLinking (β M : Fin 2 → ℝ → R3) (ε : ℝ) : ℝ :=
  gaussLinking 1 (fun s => chain (GaussLinking.closure (edge β M (-ε)) 1) s)
    (fun t => chain (GaussLinking.closure (edge β M ε) (-1)) t)

variable {n n' : ℕ} {c N : Fin n → ℝ → R3} {c' N' : Fin n' → ℝ → R3}

/-- The band linking as the pairing of reparametrised arcs of a cutting. -/
theorem bandLinking_eq_pairing (h : IsFramed c N) {ε : ℝ}
    (hne : ∀ i j s t, sideCurve c N (-ε) i s ≠ sideCurve c N ε j t) {κ : Type*} [Fintype κ]
    {comp : κ → Fin n} {lo hi : κ → ℝ} (hc : IsCutting comp lo hi) {φ ψ : κ → ℝ → ℝ}
    (hφ : ∀ k, IsClamped (φ k)) (hψ : ∀ k, IsClamped (ψ k)) {Q : ℝ → κ → ℝ → ℝ × ℝ × ℝ}
    (hQ : ∀ a k, ContDiff ℝ 1 (Q a k))
    (hQne : ∀ k l, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, Q (-ε) k u ≠ Q ε l v)
    (he : ∀ a k v, piece (sideCurve c N a (comp k)) (lo k) (hi k) (φ k v) = Q a k (ψ k v)) :
    bandLinking c N ε = pairing (Q (-ε)) (Q ε) := by
  have hC : ∀ a i, ContDiff ℝ 1 (sideCurve c N a i) := fun a i =>
    (h.contDiff_sideCurve a i).of_le (by norm_cast)
  have hp : ∀ a k, ContDiff ℝ 1 (piece (sideCurve c N a (comp k)) (lo k) (hi k)) := fun a k =>
    (hC a (comp k)).comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  rw [bandLinking, ← pairing_cutting (hC _) (hC _) (fun i => h.periodic_sideCurve _ i)
      (fun i => h.periodic_sideCurve _ i) hne hc hc,
    ← pairing_comp_clamped (hp _) (hp _) (fun k l u _ v _ => hne _ _ _ _) hφ hφ,
    ← pairing_comp_clamped (hQ _) (hQ _) hQne hψ hψ]
  simp only [he]

/-- An increasing change of parameter scaled to the unit interval. -/
theorem isClamped_scaled {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hlt : θ 0 < θ 1)
    (hm : MapsTo θ (Icc 0 1) (Icc (θ 0) (θ 1))) :
    IsClamped fun v => (θ v - θ 0) / (θ 1 - θ 0) := by
  have hd : 0 < θ 1 - θ 0 := sub_pos.2 hlt
  refine ⟨((hθ.of_le (by norm_cast)).sub contDiff_const).div_const _, fun v hv => ?_,
    by simp, div_self hd.ne'⟩
  exact ⟨div_nonneg (sub_nonneg.2 (hm hv).1) hd.le,
    (div_le_one hd).2 (by linarith [(hm hv).2])⟩

/-- Scaling the unit interval back recovers the parameter. -/
theorem piece_scaled (P : ℝ → ℝ × ℝ × ℝ) {θ : ℝ → ℝ} (hlt : θ 0 < θ 1) (v : ℝ) :
    piece P (θ 0) (θ 1) ((θ v - θ 0) / (θ 1 - θ 0)) = P (θ v) := by
  rw [piece, mul_div_cancel₀ _ (sub_pos.2 hlt).ne']
  congr 1
  ring

/-- **The change of picture.** For curves showing two pictures with the same ends, agreeing
outside the cube, the band linkings differ by the linkings of the closures of the pictures, for
all small amounts for which the pushed pictures are inside pairs. -/
theorem eventually_bandLinking_sub (h : IsFramed c N) (h' : IsFramed c' N')
    {β M β' M' : Fin 2 → ℝ → R3} (hβ : IsPicture β M) (hβ' : IsPicture β' M')
    (hM : ∀ r, ContDiff ℝ ∞ (M r)) (hs : Shows β M c N) (hs' : Shows β' M' c' N')
    (hag : Agree c N c' N') (hag' : Agree c' N' c N) (π₀ π₁ : Equiv.Perm (Fin 2))
    (h1 : ∀ r, β' (π₁ r) 3 = β r 3 ∧ M' (π₁ r) 3 = M r 3)
    (h0 : ∀ r, β' (π₀ r) (-3) = β r (-3) ∧ M' (π₀ r) (-3) = M r (-3))
    (hM' : ∀ r, ContDiff ℝ ∞ (M' r)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsInsidePair (edge β M (-ε)) (edge β M ε) →
      IsInsidePair (edge β' M' (-ε)) (edge β' M' ε) →
      bandLinking c N ε - closureLinking β M ε =
        bandLinking c' N' ε - closureLinking β' M' ε := by
  obtain ⟨idx, θ, hθ, hcθ, hNθ, hsep, hmaps, hcube, hdis⟩ := hs.exists_passages h hβ
  obtain ⟨idx', θ', hθ', hcθ', hNθ', hsep', hmaps', hcube', hdis'⟩ := hs'.exists_passages h' hβ'
  obtain ⟨π, nxt, hnlt, hπidx, hπa, hgap, hcov, hcut⟩ := exists_cutting idx (fun r => θ r 0)
    (fun r => θ r 1) (fun r => (hsep r).1) (fun r => (hsep r).2) hdis
  obtain ⟨π', nxt', hnlt', hπidx', hπa', hgap', -, hcut'⟩ := exists_cutting idx'
    (fun r => θ' r 0) (fun r => θ' r 1) (fun r => (hsep' r).1) (fun r => (hsep' r).2) hdis'
  have hstart : ∀ r, c (idx r) (θ r 0) = β r (-3) ∧ N (idx r) (θ r 0) = M r (-3) := fun r => by
    rw [hcθ, hNθ, passageParam_zero]; exact ⟨rfl, rfl⟩
  have hstop : ∀ r, c (idx r) (θ r 1) = β r 3 ∧ N (idx r) (θ r 1) = M r 3 := fun r => by
    rw [hcθ, hNθ, passageParam_one]; exact ⟨rfl, rfl⟩
  have hstart' : ∀ r, c' (idx' r) (θ' r 0) = β' r (-3) ∧ N' (idx' r) (θ' r 0) = M' r (-3) :=
    fun r => by rw [hcθ', hNθ', passageParam_zero]; exact ⟨rfl, rfl⟩
  have hstop' : ∀ r, c' (idx' r) (θ' r 1) = β' r 3 ∧ N' (idx' r) (θ' r 1) = M' r 3 :=
    fun r => by rw [hcθ', hNθ', passageParam_one]; exact ⟨rfl, rfl⟩
  -- the ends of the outside arcs
  have hnxt : ∀ i, c (idx i) (nxt i) = β (π i) (-3) ∧ N (idx i) (nxt i) = M (π i) (-3) ∧
      deriv (c (idx i)) (nxt i) = deriv (c (idx (π i))) (θ (π i) 0) := by
    intro i
    obtain ⟨k, hk⟩ := hπa i
    have e : c (idx i) (nxt i) = c (idx (π i)) (θ (π i) 0) := by
      rw [hπidx i, hk]
      simpa using (h.periodic (idx i)).int_mul k (θ (π i) 0)
    obtain ⟨-, hd, hn, -⟩ := h.eq_of_eq e
    exact ⟨e.trans (hstart _).1, hn.trans (hstart _).2, hd⟩
  have hoff : ∀ i, ∀ u ∈ Ioo (θ i 1) (nxt i), c (idx i) u ∉ standardBall := fun i u hu hm => by
    obtain ⟨r, hr, k, hk⟩ := (hcube _ u).1 hm
    exact hgap i u hu r hr k hk
  -- the outside arcs on the other curves
  have hlift : ∀ i, ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ η 0 = θ' (π₁ i) 1 ∧ η 1 = nxt' (π₁ i) ∧
      η 0 < η 1 ∧ MapsTo η (Icc 0 1) (Icc (η 0) (η 1)) ∧
      ∀ v, c (idx i) (θ i 1 + (nxt i - θ i 1) * Real.smoothTransition v) = c' (idx' (π₁ i)) (η v) ∧
        N (idx i) (θ i 1 + (nxt i - θ i 1) * Real.smoothTransition v) =
          N' (idx' (π₁ i)) (η v) := by
    intro i
    obtain ⟨η, hη, hη0, hη01, hmono, hηe, hηoff⟩ := exists_outside_lift h h' hag (hnlt i) (hoff i)
      (by rw [(hstop i).1]; exact hβ.mem i 3 ⟨by norm_num, le_rfl⟩)
      (j₀ := idx' (π₁ i)) (b' := θ' (π₁ i) 1)
      ⟨by rw [(hstop i).1, (hstop' _).1, (h1 i).1], by rw [(hstop i).2, (hstop' _).2, (h1 i).2]⟩
      ⟨idx' (π₀ (π i)), θ' (π₀ (π i)) 0, by rw [(hnxt i).1, (hstart' _).1, (h0 _).1],
        by rw [(hnxt i).2.1, (hstart' _).2, (h0 _).2]⟩
    have hend : η 1 = nxt' (π₁ i) := by
      rcases lt_trichotomy (η 1) (nxt' (π₁ i)) with hlt | heq | hgt
      · exfalso
        have hm : c' (idx' (π₁ i)) (η 1) ∈ standardBall := by
          rw [← (hηe 1).1, Real.smoothTransition.one, mul_one, add_sub_cancel, (hnxt i).1]
          exact hβ.mem _ _ ⟨le_rfl, by norm_num⟩
        obtain ⟨r, hr, k, hk⟩ := (hcube' _ _).1 hm
        exact hgap' (π₁ i) (η 1) ⟨hη0 ▸ hη01, hlt⟩ r hr k hk
      · exact heq
      · exfalso
        have hlt0 : η 0 < nxt' (π₁ i) := hη0 ▸ hnlt' (π₁ i)
        obtain ⟨v, hv, hve⟩ := intermediate_value_Ioo zero_le_one hη.continuous.continuousOn
          (show nxt' (π₁ i) ∈ Ioo (η 0) (η 1) from ⟨hlt0, hgt⟩)
        apply hηoff v hv
        rw [hve]
        obtain ⟨k, hk⟩ := hπa' (π₁ i)
        refine (hcube' _ _).2 ⟨π' (π₁ i), hπidx' _, -k, ?_⟩
        rw [show nxt' (π₁ i) + ((-k : ℤ) : ℝ) = θ' (π' (π₁ i)) 0 by push_cast; linarith]
        exact ⟨le_rfl, (hsep' _).1.le⟩
    exact ⟨η, hη, hη0, hend, hη01, fun v hv => ⟨hmono hv.1, hmono hv.2⟩, hηe⟩
  choose η hη hη0 hη1 hη01 hηm hηe using hlift
  -- the curves missing the cube
  obtain ⟨τ, ζ, hζ⟩ := exists_closed_equiv h h' hag hag' fun i ⟨u₀, hu₀⟩ u hu => by
    obtain ⟨r, hr, -⟩ := (hcube i u₀).1 hu₀
    obtain ⟨r', hr', k, hk⟩ := hcov r u
    rw [hr] at hr'
    have hnot : θ r' 1 < u + k := by
      by_contra hc
      exact hu ((hcube i u).2 ⟨r', hr', k, hk.1, not_lt.1 hc⟩)
    obtain ⟨w, -, hw⟩ := intermediate_value_Icc zero_le_one
      (f := fun v => θ r' 1 + (nxt r' - θ r' 1) * Real.smoothTransition v)
      (continuous_const.add (continuous_const.mul
        Real.smoothTransition.continuous)).continuousOn
      (show u + k ∈ Icc _ _ by
        simp only [Real.smoothTransition.zero, Real.smoothTransition.one]
        exact ⟨by linarith, by linarith [hk.2]⟩)
    refine ⟨idx' (π₁ r'), η r' w, ?_, θ' (π₁ r') 0,
      (hcube' _ _).2 ⟨π₁ r', rfl, 0, by simp [(hsep' (π₁ r')).1.le]⟩⟩
    simp only at hw
    rw [← (hηe r' w).1, hw, hr']
    simpa using ((h.periodic i).int_mul k u).symm
  have hclosed : ∀ i, (∀ r, idx r ≠ i) ↔ ∀ u, c i u ∉ standardBall := fun i =>
    ⟨fun hi u hu => by
      obtain ⟨r, hr, -⟩ := (hcube i u).1 hu
      exact hi r hr,
      fun hi r hr => hi (θ r 0) ((hcube i _).2 ⟨r, hr, 0, by simp [(hsep r).1.le]⟩)⟩
  have hclosed' : ∀ i, (∀ r, idx' r ≠ i) ↔ ∀ u, c' i u ∉ standardBall := fun i =>
    ⟨fun hi u hu => by
      obtain ⟨r, hr, -⟩ := (hcube' i u).1 hu
      exact hi r hr,
      fun hi r hr => hi (θ' r 0) ((hcube' i _).2 ⟨r, hr, 0, by simp [(hsep' r).1.le]⟩)⟩
  let ι := {i // ∀ r, idx r ≠ i}
  let e₁ : ι ≃ {i // ∀ u, c i u ∉ standardBall} := Equiv.subtypeEquivRight hclosed
  let e₂ : {j // ∀ t, c' j t ∉ standardBall} ≃ {j // ∀ r, idx' r ≠ j} :=
    Equiv.subtypeEquivRight fun j => (hclosed' j).symm
  let eτ : ι ≃ {j // ∀ r, idx' r ≠ j} := (e₁.trans τ).trans e₂
  have hζ' : ∀ k : ι, ContDiff ℝ ∞ (ζ (e₁ k)) ∧ StrictMono (ζ (e₁ k)) ∧
      (∀ t, ζ (e₁ k) (t + 1) = ζ (e₁ k) t + 1) ∧
      ∀ t, c k.1 t = c' (eτ k).1 (ζ (e₁ k) t) ∧ N k.1 t = N' (eτ k).1 (ζ (e₁ k) t) :=
    fun k => hζ (e₁ k)
  -- the small amounts
  obtain ⟨ε₁, hε₁, hne⟩ := h.exists_pos_sideCurve_ne
  obtain ⟨ε₂, hε₂, hne'⟩ := h'.exists_pos_sideCurve_ne
  have hcl : IsClosed standardBall := by
    simp only [standardBall, ofPred_forall]
    exact isClosed_iInter fun k =>
      isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).abs continuous_const
  have hout : ∀ᶠ a : ℝ in 𝓝 0, ∀ i, ∀ u ∈ Ioo (θ i 1) (nxt i),
      c (idx i) u + a • N (idx i) u ∉ standardBall := by
    refine eventually_all.2 fun i => ?_
    obtain ⟨ℓ, hℓ, hℓ0, hℓ1, hℓ2⟩ := hβ.exit i
    obtain ⟨ℓ', hℓ', hℓ0', hℓ1', hℓ2'⟩ := hβ.entry (π i)
    obtain ⟨j, u, e, ⟨p, hp, hd⟩, -⟩ := hs.exists_eq i 3 ⟨by norm_num, le_rfl⟩
    obtain ⟨j', u', e', ⟨p', hp', hd'⟩, -⟩ := hs.exists_eq (π i) (-3) ⟨le_rfl, by norm_num⟩
    refine eventually_forall_notMem ((h.contDiff _).of_le (by norm_cast))
      ((h.contDiff_field _).of_le (by norm_cast)) (hoff i) hℓ (by rw [(hstop i).1, hℓ0]) ?_
      (by rw [(hstop i).2, hℓ2]) hℓ' (by rw [(hnxt i).1, hℓ0']) ?_
      (by rw [(hnxt i).2.1, hℓ2'])
    · rw [(h.eq_of_eq ((hstop i).1.trans e.symm)).2.1, hd, map_smul, smul_eq_mul]
      positivity
    · rw [(h.eq_of_eq ((hnxt i).1.trans e'.symm)).2.1, hd', map_smul, smul_eq_mul]
      exact mul_neg_of_pos_of_neg hp' hℓ1'
  have houtz : ∀ᶠ a : ℝ in 𝓝 0, ∀ k : ι, ∀ u ∈ Icc (0 : ℝ) 1,
      c k.1 u + a • N k.1 u ∉ standardBall := by
    refine eventually_all.2 fun k =>
      isCompact_Icc.eventually_forall_of_forall_eventually fun u _ => ?_
    have hc : Continuous fun q : ℝ × ℝ => c k.1 q.2 + q.1 • N k.1 q.2 :=
      ((h.contDiff _).continuous.comp continuous_snd).add
        (continuous_fst.smul ((h.contDiff_field _).continuous.comp continuous_snd))
    exact (hc.tendsto (0, u)).eventually
      (hcl.isOpen_compl.mem_nhds (by simpa using (hclosed k.1).1 k.2 u))
  have hneg : Tendsto (fun a : ℝ => -a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (continuous_neg (G := ℝ)).tendsto 0)
  filter_upwards [Ioc_mem_nhdsGT hε₁, Ioc_mem_nhdsGT hε₂, hout.filter_mono nhdsWithin_le_nhds,
    hneg.eventually hout, houtz.filter_mono nhdsWithin_le_nhds, hneg.eventually houtz]
    with ε hm₁ hm₂ ho ho' hz hz' hJ hJ'
  have hne0 : ∀ i j s t, sideCurve c N (-ε) i s ≠ sideCurve c N ε j t :=
    hne _ _ (by rw [abs_neg, abs_of_pos hm₁.1]; exact hm₁.2)
      (by rw [abs_of_pos hm₁.1]; exact hm₁.2) (by linarith [hm₁.1])
  have hne0' : ∀ i j s t, sideCurve c' N' (-ε) i s ≠ sideCurve c' N' ε j t :=
    hne' _ _ (by rw [abs_neg, abs_of_pos hm₂.1]; exact hm₂.2)
      (by rw [abs_of_pos hm₂.1]; exact hm₂.2) (by linarith [hm₂.1])
  -- the outside arcs
  set z : ℝ → ι → ℝ → ℝ × ℝ × ℝ := fun a k v => sideCurve c N a k.1 v with hzdef
  set x : ℝ → Fin 2 → ℝ → ℝ × ℝ × ℝ := fun a i v =>
    sideCurve c N a (idx i) (θ i 1 + (nxt i - θ i 1) * Real.smoothTransition v) with hxdef
  have hzc : ∀ a k, ContDiff ℝ 2 (z a k) := fun a k =>
    (h.contDiff_sideCurve a _).of_le (by norm_cast)
  have hxc : ∀ a i, ContDiff ℝ 2 (x a i) := fun a i =>
    ((h.contDiff_sideCurve a _).comp (contDiff_const.add
      (contDiff_const.mul Real.smoothTransition.contDiff))).of_le (by norm_cast)
  have hedge : ∀ (β M : Fin 2 → ℝ → R3), (∀ r, ContDiff ℝ ∞ (β r)) → (∀ r, ContDiff ℝ ∞ (M r)) →
      ∀ a r, ContDiff ℝ 1 (edge β M a r) := fun β M hb hm a r =>
    (coords3.contDiff.comp ((((hb r).comp (contDiff_const.add
      (contDiff_const.mul contDiff_id))).add (((hm r).comp (contDiff_const.add
        (contDiff_const.mul contDiff_id))).const_smul a)))).of_le (by norm_cast)
  have hedge0 : ∀ a r v, edge β M a r (Real.smoothTransition v) =
      sideCurve c N a (idx r) (θ r v) := fun a r v => by
    simp only [edge, sideCurve, hcθ, hNθ, passageParam]
  have hedge0' : ∀ a r v, edge β' M' a r (Real.smoothTransition v) =
      sideCurve c' N' a (idx' r) (θ' r v) := fun a r v => by
    simp only [edge, sideCurve, hcθ', hNθ', passageParam]
  have hxη : ∀ a i v, x a i v = sideCurve c' N' a (idx' (π₁ i)) (η i v) := fun a i v => by
    simp only [hxdef, sideCurve, (hηe i v).1, (hηe i v).2]
  have hzζ : ∀ a k v, z a k v = sideCurve c' N' a (eτ k).1 (ζ (e₁ k) v) := fun a k v => by
    simp only [hzdef, sideCurve, ((hζ' k).2.2.2 v).1, ((hζ' k).2.2.2 v).2]
  -- the points of the inside arcs lie on the bands
  have hjmem : ∀ a r, ∀ v ∈ Icc (0 : ℝ) 1, ∃ i s, edge β M a r v = sideCurve c N a i s := by
    intro a r v hv
    obtain ⟨w, -, hw⟩ := exists_passageParam_eq (x := -3 + 6 * v)
      ⟨by linarith [hv.1], by linarith [hv.2]⟩
    exact ⟨idx r, θ r w, by simp only [edge, sideCurve, hcθ, hNθ, hw]⟩
  have hjmem' : ∀ a r, ∀ v ∈ Icc (0 : ℝ) 1, ∃ i s, edge β' M' a r v = sideCurve c' N' a i s := by
    intro a r v hv
    obtain ⟨w, -, hw⟩ := exists_passageParam_eq (x := -3 + 6 * v)
      ⟨by linarith [hv.1], by linarith [hv.2]⟩
    exact ⟨idx' r, θ' r w, by simp only [edge, sideCurve, hcθ', hNθ', hw]⟩
  -- the band linking of the first curves
  set Q : ℝ → ι ⊕ (Fin 2 ⊕ Fin 2) → ℝ → ℝ × ℝ × ℝ :=
    fun a => Sum.elim (z a) (Sum.elim (x a) (edge β M a)) with hQdef
  set Q' : ℝ → ι ⊕ (Fin 2 ⊕ Fin 2) → ℝ → ℝ × ℝ × ℝ :=
    fun a => Sum.elim (z a) (Sum.elim (x a) (edge β' M' a)) with hQ'def
  have hA : bandLinking c N ε = pairing (Q (-ε)) (Q ε) := by
    refine bandLinking_eq_pairing h hne0 (hcut fun _ => 0)
      (φ := Sum.elim (fun _ v => v) (Sum.elim (fun _ => Real.smoothTransition)
        fun r v => (θ r v - θ r 0) / (θ r 1 - θ r 0)))
      (ψ := Sum.elim (fun _ v => v) (Sum.elim (fun _ v => v) fun _ => Real.smoothTransition))
      ?_ ?_ ?_ ?_ ?_
    · rintro (k | i | r)
      exacts [isClamped_id, isClamped_smoothTransition,
        isClamped_scaled (hθ r) (hsep r).1 (hmaps r)]
    · rintro (k | i | r)
      exacts [isClamped_id, isClamped_id, isClamped_smoothTransition]
    · rintro a (k | i | r)
      exacts [(hzc a k).of_le (by norm_num), (hxc a i).of_le (by norm_num),
        hedge β M hβ.contDiff hM a r]
    · have key : ∀ a k, ∀ v ∈ Icc (0 : ℝ) 1, ∃ i s, Q a k v = sideCurve c N a i s := by
        rintro a (k | i | r) v hv
        exacts [⟨_, _, rfl⟩, ⟨_, _, rfl⟩, hjmem a r v hv]
      intro k l u hu v hv e
      obtain ⟨i, s, hi⟩ := key (-ε) k u hu
      obtain ⟨j, t, hj⟩ := key ε l v hv
      exact hne0 i j s t (hi.symm.trans (e.trans hj))
    · rintro a (k | i | r) v
      · simp [hQdef, hzdef, piece]
      · simp [hQdef, hxdef, piece]
      · simp only [hQdef, Sum.elim_inr, hedge0]
        exact piece_scaled _ (hsep r).1 v
  -- the band linking of the second curves
  have hB : bandLinking c' N' ε = pairing (Q' (-ε)) (Q' ε) := by
    let E : ι ⊕ (Fin 2 ⊕ Fin 2) ≃ {j // ∀ r, idx' r ≠ j} ⊕ (Fin 2 ⊕ Fin 2) :=
      Equiv.sumCongr eτ (Equiv.sumCongr π₁ (Equiv.refl _))
    refine bandLinking_eq_pairing h' hne0'
      ((hcut' fun j => ζ (e₁ (eτ.symm j)) 0).comp_equiv E)
      (φ := Sum.elim (fun k v => ζ (e₁ k) v - ζ (e₁ k) 0)
        (Sum.elim (fun i v => (η i v - η i 0) / (η i 1 - η i 0))
          fun r v => (θ' r v - θ' r 0) / (θ' r 1 - θ' r 0)))
      (ψ := Sum.elim (fun _ v => v) (Sum.elim (fun _ v => v) fun _ => Real.smoothTransition))
      ?_ ?_ ?_ ?_ ?_
    · rintro (k | i | r)
      · refine ⟨((hζ' k).1.of_le (by norm_cast)).sub contDiff_const, fun v hv => ?_, sub_self _, ?_⟩
        · have h₁ := (hζ' k).2.2.1 0
          have h₂ := (hζ' k).2.1.monotone hv.1
          have h₃ := (hζ' k).2.1.monotone hv.2
          rw [zero_add] at h₁
          simp only [Sum.elim_inl, mem_Icc]
          constructor <;> linarith
        · have := (hζ' k).2.2.1 0
          rw [zero_add] at this
          simp [this]
      · exact isClamped_scaled (hη i) (hη01 i) (hηm i)
      · exact isClamped_scaled (hθ' r) (hsep' r).1 (hmaps' r)
    · rintro (k | i | r)
      exacts [isClamped_id, isClamped_id, isClamped_smoothTransition]
    · rintro a (k | i | r)
      exacts [(hzc a k).of_le (by norm_num), (hxc a i).of_le (by norm_num),
        hedge β' M' hβ'.contDiff hM' a r]
    · have key : ∀ a k, ∀ v ∈ Icc (0 : ℝ) 1, ∃ i s, Q' a k v = sideCurve c' N' a i s := by
        rintro a (k | i | r) v hv
        exacts [⟨_, _, hzζ a k v⟩, ⟨_, _, hxη a i v⟩, hjmem' a r v hv]
      intro k l u hu v hv e
      obtain ⟨i, s, hi⟩ := key (-ε) k u hu
      obtain ⟨j, t, hj⟩ := key ε l v hv
      exact hne0' i j s t (hi.symm.trans (e.trans hj))
    · rintro a (k | i | r) v
      · simp [E, hQ'def, hzζ, piece]
      · simp only [hQ'def, E, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, Sum.elim_inr,
          Sum.elim_inl, hxη]
        rw [← hη0 i, ← hη1 i]
        exact piece_scaled _ (hη01 i) v
      · simp only [hQ'def, E, Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr, hedge0',
          Equiv.refl_apply]
        exact piece_scaled _ (hsep' r).1 v
  -- the local formula for both pictures
  have hcube0 : ∀ p : R3, p ∉ standardBall → coords3 p ∉ id '' cube := fun p hp => by
    rwa [image_id, coords3_mem_cube]
  have hzcube : ∀ a, (∀ k : ι, ∀ u ∈ Icc (0 : ℝ) 1, c k.1 u + a • N k.1 u ∉ standardBall) →
      ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, z a k u ∉ id '' cube := fun a ha k u hu =>
    hcube0 _ (ha k u hu)
  have hxcube : ∀ a, (∀ i, ∀ u ∈ Ioo (θ i 1) (nxt i),
      c (idx i) u + a • N (idx i) u ∉ standardBall) →
      ∀ i, ∀ v ∈ Ioo (0 : ℝ) 1, x a i v ∉ id '' cube := fun a ha i v hv =>
    hcube0 _ (ha i _ ⟨by nlinarith [(smoothTransition_mem_Ioo hv).1, hnlt i],
      by nlinarith [(smoothTransition_mem_Ioo hv).2, hnlt i]⟩)
  have hz1 : ∀ a k, z a k 1 = z a k 0 := fun a k => by
    simpa using h.periodic_sideCurve a k.1 0
  have hx0 : ∀ a i, x a i 0 = id (edge β M a i 1) := fun a i => by
    simp only [hxdef, Real.smoothTransition.zero, mul_zero, add_zero, id_eq, sideCurve, edge,
      (hstop i).1, (hstop i).2]
    norm_num
  have hx1 : ∀ a i, x a i 1 = id (edge β M a (π i) 0) := fun a i => by
    simp only [hxdef, Real.smoothTransition.one, mul_one, add_sub_cancel, id_eq, sideCurve, edge,
      (hnxt i).1, (hnxt i).2.1, mul_zero, add_zero]
  have he1 : ∀ a r, edge β' M' a r 1 = edge β M a (π₁.symm r) 1 := fun a r => by
    have := h1 (π₁.symm r)
    rw [Equiv.apply_symm_apply] at this
    simp only [edge]
    norm_num [this.1, this.2]
  have he0 : ∀ a r, edge β' M' a r 0 = edge β M a (π₀.symm r) 0 := fun a r => by
    have := h0 (π₀.symm r)
    rw [Equiv.apply_symm_apply] at this
    simp only [edge]
    norm_num [this.1, this.2]
  have LA := pairing_eq_closure_add_outsideTerm (Φ := id) contDiff_id (injOn_id _)
    (zP := z (-ε)) (zN := z ε) (xP := x (-ε)) (xN := x ε)
    (pP := fun i => edge β M (-ε) i 1) (qP := fun i => edge β M (-ε) (π i) 0)
    (pN := fun i => edge β M ε i 1) (qN := fun i => edge β M ε (π i) 0)
    π.symm (Equiv.refl _) (hzc _) (hzc _) (hz1 _) (hz1 _) (hzcube _ hz') (hzcube _ hz)
    (hxc _) (hxc _) (hx0 _) (hx1 _) (hx0 _) (hx1 _) (hxcube _ ho') (hxcube _ ho) hJ
    (fun r => by simp) (fun r => rfl) (fun r => by simp) (fun r => rfl)
  have LB := pairing_eq_closure_add_outsideTerm (Φ := id) contDiff_id (injOn_id _)
    (zP := z (-ε)) (zN := z ε) (xP := x (-ε)) (xN := x ε)
    (pP := fun i => edge β M (-ε) i 1) (qP := fun i => edge β M (-ε) (π i) 0)
    (pN := fun i => edge β M ε i 1) (qN := fun i => edge β M ε (π i) 0)
    (π₀.symm.trans π.symm) π₁.symm (hzc _) (hzc _) (hz1 _) (hz1 _) (hzcube _ hz') (hzcube _ hz)
    (hxc _) (hxc _) (hx0 _) (hx1 _) (hx0 _) (hx1 _) (hxcube _ ho') (hxcube _ ho) hJ'
    (fun r => by simp [he0]) (fun r => he1 _ r) (fun r => by simp [he0]) (fun r => he1 _ r)
  simp only [id_eq] at LA LB
  rw [hA, hB, hQdef, hQ'def]
  simp only [closureLinking]
  linarith

end Homfly.Writhe
