/-
Surfaces which stand still outside a neck act by combinations of its maps.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Between
import Canon.Lemmas.FurtherProofs.SkeinTriangle.NeckProduct

/-!
# Surfaces which stand still outside a neck

The slice `J` is the boundary of a region in the cylinder over a link, and its generators have even
degree.  Each generator of `J` gives a map, which counts the solutions outside the region.  A
surface may move inside the region only.  Then its map of homology is a combination of these maps.
The coefficients are the numbers of solutions on the part inside.

## Main definitions

* `FurtherProofs.Orbifold.Bordism.IsCore L F U g c n`: the part inside a neck.
* `FurtherProofs.Orbifold.Bordism.GivesMap L c n f β m`: combinations of the maps of a neck.

## Main results

* `FurtherProofs.SkeinTriangle.IsInnerNeck.exists_isCore`: the map of the surface and the part
  inside.
* `FurtherProofs.SkeinTriangle.IsInnerNeck.exists_eq_homologyMap`: the map of the surface.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.SkeinTriangle

open Orbifold OrbifoldSpace SliceType

section

/-- The times at the end of the inside of a neck. -/
theorem mem_lateHalf {t : ℝ} (ht : 1 < t) : 1 / 2 + -(1 + t)⁻¹ / 8 ∈ Ioo (-1 : ℝ) 1 := by
  have h1 := inv_lt_one_of_one_lt₀ (show 1 < 1 + t by linarith)
  have h2 := inv_pos.2 (show 0 < 1 + t by linarith)
  constructor <;> linarith

variable {N J : FloerSlice} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4}

/-- The bordism `L` is the part `U` of a four-orbifold with the bundle `F`.  The outside of the neck
`c`, from the height `1 / 2` on, lies in the four-orbifold by the map `g`, and `U` is the rest. -/
def _root_.FurtherProofs.Orbifold.Bordism.IsCore
    (L : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => J))
    (F : QuaternionBundle T) (U : Set M) (g : ℝ × N.Space → M)
    (c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × N.Space))
    (n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop :=
  ∃ a S, L.IsPart F U (Sum.rec (fun k => k.elim) fun k => k.elim)
    (Sum.rec (fun k => k.elim) fun _ p => g (c (1 / 2 + -(1 + p.1)⁻¹ / 8, p.2)))
    (Sum.rec (fun k => k.elim) fun k => k.elim)
    (Sum.rec (fun k => k.elim) fun _ p => n (1 / 2 + -(1 + p.1)⁻¹ / 8, p.2)) a S

/-- The map `m` is the combination of the maps of the neck `c` whose coefficients are the numbers of
the bordism `L`, up to the sign. -/
def _root_.FurtherProofs.Orbifold.Bordism.GivesMap
    (L : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => J))
    (c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × N.Space)) (n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (f : ℝ × N.Space → ℝ) (β : ℝ) (m : N.homology →+ N.homology) : Prop :=
  ∀ {R : Bordism (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
      (Sum.elim (fun _ : Unit => N) noSlice)} {r r' e}, R.IsOuter c n f β → R.IsCount r r' e →
    ∀ {q q' u}, L.IsCount q q' u → ∃ s : ℤˣ, m = (s : ℤ) • FloerSlice.homologyMap
      (∑ θ, u (Sum.rec isEmptyElim isEmptyElim) (Sum.rec isEmptyElim fun _ => θ) •
        outsideMatrix e θ)

private theorem differential_mul_sum (hJ : J.IsEven)
    {R : Bordism (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
      (Sum.elim (fun _ : Unit => N) noSlice)} {r r' e} (he : R.IsCount r r' e)
    (x : J.Generator → ℤ) : N.differential * ∑ θ, x θ • outsideMatrix e θ =
      (∑ θ, x θ • outsideMatrix e θ) * N.differential := by
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun θ _ => by
    rw [mul_smul_comm, smul_mul_assoc, differential_mul_outsideMatrix hJ he]

/-- The sign of the coefficients. -/
theorem homologyMap_sum_smul (hJ : J.IsEven)
    {R : Bordism (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
      (Sum.elim (fun _ : Unit => N) noSlice)} {r r' e} (he : R.IsCount r r' e) (s : ℤˣ)
    (x : J.Generator → ℤ) : FloerSlice.homologyMap (∑ θ, ((s : ℤ) * x θ) • outsideMatrix e θ) =
      (s : ℤ) • FloerSlice.homologyMap (∑ θ, x θ • outsideMatrix e θ) := by
  refine FloerSlice.homologyMap_eq_smul (differential_mul_sum hJ he x)
    (differential_mul_sum hJ he _) (b := 0) ?_
  rw [mul_zero, zero_mul, add_zero, add_zero, Finset.smul_sum]
  exact Finset.sum_congr rfl fun θ _ => mul_smul _ _ _

variable {c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × N.Space)}
  {n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {f : ℝ × N.Space → ℝ} {β δ a b : ℝ}
  {X : Bordism (fun _ : Unit => N) fun _ : Unit => N}

/-- The coefficients are the numbers of any bordism which is this part. -/
theorem _root_.FurtherProofs.Orbifold.Bordism.GivesMap.of_isCore
    {L L' : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => J)} {m}
    (h : L.GivesMap c n f β m) (hJ : J.IsEven) {F : QuaternionBundle T} {U : Set M}
    {g : ℝ × N.Space → M} (hL : L.IsCore F U g c n) (hL' : L'.IsCore F U g c n) :
    L'.GivesMap c n f β m := by
  intro R r r' e hR he q q' u hu
  obtain ⟨u', hu'⟩ := L.exists_isCount hu.1 hu.2.1
  obtain ⟨a, S, hL⟩ := hL
  obtain ⟨a', S', hL'⟩ := hL'
  obtain ⟨s, rfl⟩ := ((hL'.isIsomorphism hL).choose_spec.isHomotopic hu hu').exists_eq_smul
    (Sum.rec (fun k => k.elim) fun k => k.elim) (Sum.rec (fun k => k.elim) fun _ => hJ)
  obtain ⟨s', rfl⟩ := h hR he hu'
  refine ⟨s' * s, ?_⟩
  rw [Units.val_mul, mul_smul]
  exact congrArg _ (homologyMap_sum_smul hJ he s _)

/-- A bordism which is a product outside a neck acts by a combination of the maps of the neck.  The
coefficients are the numbers inside. -/
private theorem IsInnerNeck.exists_isCore_of_agreesAlong (h : IsInnerNeck N J c n f β δ)
    (hJ : J.IsEven) (ha : a ≤ -β) (hb : β ≤ b)
    {ψ : OpenPartialHomeomorph (ℝ × N.Space) X.Space}
    (hψ : N.bundle.cylinder.AgreesAlong X.bundle.toMetricBundle ψ)
    (hs : ψ.source = {p | 0 < f p ∧ p.1 ∈ Ioo (a - 1) (b + 1)}) {φ : X.Space → ℝ}
    (hφ : Continuous φ) (hφψ : ∀ p ∈ ψ.source, φ (ψ p) = f p) (ht : ψ.target = {x | 0 < φ x})
    (hin : ∀ p : ℝ × N.Space, p.1 < 0 → X.incoming () p = ψ (a - 1 + 1 / 2 * (1 - p.1)⁻¹, p.2))
    (hout : ∀ p : ℝ × N.Space, 0 < p.1 → X.outgoing () p = ψ (b + 1 + 1 / 2 * -(1 + p.1)⁻¹, p.2))
    {m} (hm : X.IsMap m) :
    ∃ L : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => J),
      L.IsCore X.bundle {x | φ x < 1 / 2} ψ c n ∧ L.GivesMap c n f β m := by
  have hβ := h.pos_left
  have h1 : X.IsExactPart X.bundle univ (fun i => X.incoming i) (fun k => X.outgoing k)
      (fun _ _ => .refl ℝ ℍ[ℝ]) (fun _ _ => .refl ℝ ℍ[ℝ]) (.refl X.Space) fun _ => .refl ℝ ℍ[ℝ] :=
    ⟨X.isEmbedded_refl.isPart_refl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  obtain ⟨Q, i₀, S₀, hQ⟩ := h1.exists_reindex (P := Sum.elim noSlice fun _ : Unit => N)
    (P' := Sum.elim noSlice fun _ : Unit => N)
    (g := Sum.rec (fun k => k.elim) fun _ => X.incoming ())
    (g' := Sum.rec (fun k => k.elim) fun _ => X.outgoing ()) (l := fun _ _ => .refl ℝ ℍ[ℝ])
    (l' := fun _ _ => .refl ℝ ℍ[ℝ]) (.emptySum _ _) (.emptySum _ _)
    (Sum.rec (fun k => k.elim) fun _ => rfl)
    (Sum.rec (fun k => k.elim) fun _ => rfl) (Sum.rec (fun k => k.elim) fun _ => .rfl)
    (Sum.rec (fun k => k.elim) fun _ => .rfl) (Sum.rec (fun k => k.elim) fun _ => .rfl)
    (Sum.rec (fun k => k.elim) fun _ => .rfl)
  obtain ⟨d, hds, hd, hdm⟩ := h.exists_neck (x₀ := 1 / 2) (by norm_num [abs_div]) (g := id)
    contDiff_id fun t => by simp
  have hhalf {t : ℝ} (ht : t ∈ Ioo (-1) 1) : 1 / 2 + t / 8 ∈ Ioo (-1 : ℝ) 1 := by
    constructor <;> linarith [ht.1, ht.2]
  have hfd {t : ℝ} (ht : t ∈ Ioo (-1) 1) (y : J.Space) : f (d (t, y)) = 1 / 2 + 1 / 8 * t := by
    rw [hd]
    exact (h.apply_neck _ y (hhalf ht)).trans (by ring)
  have hdψ {t : ℝ} (ht : t ∈ Ioo (-1) 1) (y : J.Space) : d (t, y) ∈ ψ.source := by
    have h2 := abs_lt.1 (h.abs_fst_neck (hhalf ht) y)
    rw [hs]
    refine ⟨by rw [hfd ht y]; linarith [ht.1], ?_⟩
    rw [hd]
    constructor <;> simp only [id] <;> linarith
  have hfar {t : ℝ} (ht : β ≤ |t|) (ht' : t ∈ Ioo (a - 1) (b + 1)) (z : N.Space) :
      1 / 2 + 1 / 8 ≤ φ (ψ (t, z)) := by
    have h2 := h.one_le ht z
    exact (hφψ _ (hs.ge ⟨one_pos.trans_le h2, ht'⟩)).symm ▸ le_trans (by norm_num) h2
  have hinv {s : ℝ} (hs : 1 < s) : s⁻¹ ∈ Ioo (0 : ℝ) 1 :=
    ⟨inv_pos.2 (one_pos.trans hs), inv_lt_one_of_one_lt₀ hs⟩
  have : Nonempty (datum J).Slice := inferInstanceAs (Nonempty J.Space)
  obtain ⟨X', L, R', left, right, i, i', a₀, a₁, a₂, S, S₁, S₂, hX, hXp, hL, hR'⟩ :=
    hQ.exists_isComposite_of_level (K := J) (φ := φ) (hdm.trans hψ.isPositive (fun _ _ _ => rfl)
      hψ.isCovered) ((OpenPartialHomeomorph.trans_source _ _).trans (subset_antisymm
        (inter_subset_left.trans hds.le) fun p hp => ⟨hds.ge hp, hdψ hp.1 p.2⟩)) (subset_univ _) hφ
      (r := 1 / 2) (ε := 1 / 8) (by norm_num)
      (fun t ht y => (hφψ _ (hdψ ht y)).trans (hfd ht y))
      (fun x hx => by
        have h2 : x ∈ ψ.target := ht.ge (one_half_pos.trans_eq hx.symm)
        have h3 : f (ψ.symm x) = 1 / 2 := by rw [← hφψ _ (ψ.map_target h2), ψ.right_inv h2, hx]
        have h4 := h.mem_target (ψ.symm x) (by rw [h3]; norm_num)
        have h5 := h.apply_neck _ (c.symm (ψ.symm x)).2 (h.source_eq.le (c.map_target h4)).1
        rw [Prod.mk.eta, c.right_inv h4, h3] at h5
        have h6 : d (0, (c.symm (ψ.symm x)).2) = ψ.symm x := by
          rw [hd, zero_div, add_zero, h5, Prod.mk.eta, c.right_inv h4]
          rfl
        have h7 : ψ.symm x ∈ d.target := h6 ▸ d.map_source (hds.ge ⟨by norm_num, trivial⟩)
        exact ⟨h2, h7⟩)
      (fun k => k.elim) (fun _ p hp => by
        have h2 := hinv (show 1 < 1 - p.1 by linarith)
        exact (hfar (le_abs'.2 (.inl (by linarith [h2.2]))) ⟨by linarith [h2.1], by
          linarith [h2.2]⟩ p.2).trans_eq (congrArg φ (hin p hp).symm))
      (fun k => k.elim) fun _ p hp => by
        have h2 := hinv (show 1 < 1 + p.1 by linarith)
        exact (hfar (le_abs'.2 (.inr (by linarith [h2.2]))) ⟨by linarith [h2.2], by
          linarith [h2.1]⟩ p.2).trans_eq (congrArg φ (hout p hp).symm)
  refine ⟨L, ⟨a₁, S₁, (univ_inter {x | φ x < 1 / 2} ▸ hL).of_eqOn
    (Sum.rec (fun k => k.elim) fun k => k.elim)
    (Sum.rec (fun k => k.elim) fun _ p _ => congrArg ψ (hd (-(1 + p.1)⁻¹, p.2)))
    (Sum.rec (fun k => k.elim) fun k => k.elim) (Sum.rec (fun k => k.elim) fun _ _ _ _ => rfl)⟩,
    fun {R r r' e} hR he {q q' u} hu => ?_⟩
  obtain ⟨g, hg, hg', hgr, hg₁, hg₂, hg₃⟩ := exists_slabTime hβ.le ha hb
  have hcβ {t : ℝ} (ht : t < -1) (y : J.Space) : |(c (1 / 2 + (1 - t)⁻¹ / 8, y)).1| ≤ β := by
    have h2 := hinv (show 1 < 1 - t by linarith)
    exact (h.abs_fst_neck (hhalf ⟨by linarith [h2.1], h2.2⟩) y).le
  obtain ⟨i₁, S₃, hRo⟩ := (h.isOutside hR (x₀ := 1 / 2) (by norm_num [abs_div]) hg hg').congr rfl
    (i' := fun p => (a - 1 + 1 / 2 * (1 - p.1)⁻¹, p.2))
    (o' := fun p => (b + 1 + 1 / 2 * -(1 + p.1)⁻¹, p.2)) (e' := fun p => d ((1 - p.1)⁻¹, p.2))
    (fun p hp => Prod.ext ((hg₁ _ (by linarith)).trans (by rw [sub_add_cancel])) rfl)
    (fun p hp => Prod.ext ((hg₃ _ (by linarith)).trans (by rw [add_sub_cancel_right])) rfl)
    (fun p hp => (congrArg (·, _) (hg₂ _ (hcβ hp p.2))).trans (hd ((1 - p.1)⁻¹, p.2)).symm)
    fun _ _ => rfl
  have hgf (t : ℝ) (z : N.Space) : 1 / 2 < f (g t, z) ↔ 1 / 2 < f (t, z) := by
    have h2 := h.lt_apply_iff (strictMono_of_deriv_pos hg') (τ := 0)
      (fun t ht => (hg₂ t ht).trans (add_zero t).symm) one_half_lt_one t z
    rwa [sub_zero] at h2
  have hU : (fun x => (g x.1, x.2)) '' {x | 1 / 2 < f x} ⊆ ψ.source := image_subset_iff.2
    fun x hx => hs.ge ⟨one_half_pos.trans ((hgf x.1 x.2).2 hx), hgr.le ⟨x.1, rfl⟩⟩
  have h2 : ψ '' ((fun x => (g x.1, x.2)) '' {x | 1 / 2 < f x}) = univ ∩ {x | 1 / 2 < φ x} := by
    rw [univ_inter]
    refine subset_antisymm (image_subset_iff.2 fun p hp => ?_) fun x hx => ?_
    · rw [mem_preimage, mem_ofPred, hφψ _ (hU hp)]
      obtain ⟨q, hq, rfl⟩ := hp
      exact (hgf _ _).2 hq
    · have h3 : x ∈ ψ.target := ht.ge (one_half_pos.trans (show 1 / 2 < φ x from hx))
      obtain ⟨t, ht⟩ := hgr.ge (hs.le (ψ.map_target h3)).2
      refine ⟨ψ.symm x, ⟨(t, (ψ.symm x).2), (hgf _ _).1 ?_, Prod.ext ht rfl⟩, ψ.right_inv h3⟩
      rw [ht, Prod.mk.eta, ← hφψ _ (ψ.map_target h3), ψ.right_inv h3]
      exact hx
  obtain ⟨S₄, hS₄⟩ := (h2 ▸ hRo.trans hψ.isPositive (fun _ _ _ => rfl) hψ.isCovered
    hU).isIsomorphism_of_eqOn hR' le_rfl
    (Sum.rec (fun _ p (hp : p.1 < -1) => (hin p (by linarith)).symm) fun _ _ _ => rfl)
    (Sum.rec (fun _ p (hp : 1 < p.1) => (hout p (by linarith)).symm) fun k => k.elim)
    (Sum.rec (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl) (Sum.rec (fun _ _ _ _ => rfl) fun k => k.elim)
  obtain ⟨v, s, hv, rfl⟩ := hm
  obtain ⟨s', k, hk⟩ := exists_sum_outsideMatrix hJ hX hu hS₄ he hXp h1.toIsPart hv
  exact ⟨s * s', by rw [FloerSlice.homologyMap_eq_smul (differential_mul_sum hJ he _)
    hv.matrix_mul hk, smul_smul, ← Units.val_mul]⟩

end

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {G : Ground Y}

/-- A surface which is that of a link on an open set has equations which are those of the link on a
given part of this set. -/
private theorem exists_coneStructure {𝒮 : Type*} [SliceType 𝒮] (K : G.LinkSlice 𝒮)
    {E : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}
    (hE : univ ×ˢ closure G.region ⊆ G.link.stillSet E) {A O : Set (ℝ × Y)} (hA : IsClosed A)
    (hO : IsOpen O) (hAO : A ⊆ O) (hOE : ∀ p ∈ O, p ∈ E.zeros ↔ p.2 ∈ K.link.zeros)
    (hAc : IsCompact (interior A)ᶜ) :
    ∃ E' : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y), E'.zeros = E.zeros ∧
      univ ×ˢ closure G.region ⊆ G.link.stillSet E' ∧ A ⊆ K.link.stillSet E' := by
  let S (C : ConeStructure (𝓡 3) Y) : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y) :=
    C.comap contMDiff_snd surjective_mfderiv_snd
  have hS {C C' : ConeStructure (𝓡 3) Y} {p : ℝ × Y} (h : p.2 ∈ C.agreeSet C') :
      p ∈ (S C).agreeSet (S C') := by
    obtain ⟨k, l, hk, hl, h⟩ := h
    exact ⟨k, l, hk, hl, h.comp (φ := (Prod.snd : ℝ × Y → Y)) contMDiff_snd⟩
  obtain ⟨E', hE', h1⟩ := ConeStructure.exists_agreeSet E.isSubmanifoldAt (κ := Bool)
    (C := fun b => cond b (S K.link) (S G.link))
    (A := fun b => cond b A (univ ×ˢ closure G.region))
    (O := fun b => cond b O (G.link.stillSet E ∩ Prod.snd ⁻¹' G.link.agreeSet K.link))
    (Bool.rec (isClosed_univ.prod isClosed_closure) hA)
    (Bool.rec ((G.link.isOpen_stillSet E).inter
      ((G.link.isOpen_agreeSet K.link).preimage continuous_snd)) hO)
    (Bool.rec (fun p hp => ⟨hE hp, K.subset_agreeSet hp.2⟩) hAO)
    (Bool.rec (fun p hp => ConeStructure.mem_zeros_iff_of_mem_stillSet hp.1) hOE)
    (by
      rintro (_ | _) (_ | _) h p hp
      exacts [(h rfl).elim, hS hp.1.2, hS (ConeStructure.agreeSet_comm.le hp.2.2), (h rfl).elim])
    (hAc.of_isClosed_subset isOpen_interior.isClosed_compl
      (compl_subset_compl.2 (interior_mono (subset_iUnion_of_subset true subset_rfl))))
  exact ⟨E', hE', h1 false, h1 true⟩

variable [ConnectedSpace Y]
  {K : G.LinkSlice FloerSlice} {J : FloerSlice}
  {c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × K.slice.Space)}
  {n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {f : ℝ × K.slice.Space → ℝ} {β δ a b : ℝ}
  {D : Set (ℝ × Y)} {m : K.slice.homology →+ K.slice.homology}

namespace IsInnerNeck

omit [ConnectedSpace Y] in
/-- **Equations of a surface which stands still outside a neck.** -/
theorem exists_coneStructure (h : IsInnerNeck K.slice J c n f β δ) (hm : K.IsMap K D a b m)
    (hD : ∀ t ∈ Icc a b, ∀ y, -(1 / 2) < f (t, y) →
      ((t, K.point y) ∈ D ↔ K.point y ∈ K.link.zeros)) :
    ∃ E : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y),
      (∀ p, p.1 ∈ Icc a b → (p ∈ E.zeros ↔ p ∈ D)) ∧
        univ ×ˢ closure G.region ⊆ G.link.stillSet E ∧
          {p | -(1 / 4) ≤ f (p.1, K.point.symm p.2)} ⊆ K.link.stillSet E := by
  obtain ⟨X, ⟨hab, E, hE, hEJ, hED, hX⟩, hm⟩ := hm
  let w (p : ℝ × Y) : ℝ := f (p.1, K.point.symm p.2)
  have hw : Continuous w :=
    h.continuous.comp (continuous_fst.prodMk (K.point.symm.continuous.comp continuous_snd))
  have h1 (p : ℝ × Y) (hp : -(1 / 2) < w p) : p ∈ E.zeros ↔ p.2 ∈ K.link.zeros := by
    rcases lt_or_ge p.1 a with hp1 | hp1
    · exact ConeStructure.mem_zeros_iff_of_mem_stillSet (hE.early ⟨hp1.le, trivial⟩)
    rcases lt_or_ge b p.1 with hp2 | hp2
    · exact ConeStructure.mem_zeros_iff_of_mem_stillSet (hE.late ⟨hp2.le, trivial⟩)
    have h2 := hD p.1 ⟨hp1, hp2⟩ (K.point.symm p.2) hp
    rw [K.point.apply_symm_apply] at h2
    exact (hED p ⟨hp1, hp2⟩).trans h2
  obtain ⟨E', hEE', hE', hKE⟩ := SkeinTriangle.exists_coneStructure K hE.region
    (A := {p | -(1 / 4) ≤ w p}) (O := {p | -(1 / 2) < w p}) (isClosed_le continuous_const hw)
    (isOpen_lt continuous_const hw)
    (fun p (hp : -(1 / 4) ≤ w p) => show -(1 / 2) < w p by linarith) h1
    ((isCompact_Icc (a := -β) (b := β)).prod isCompact_univ
      |>.of_isClosed_subset isOpen_interior.isClosed_compl fun p hp =>
        ⟨abs_le.1 (h.abs_fst_lt (p.1, K.point.symm p.2) ((not_lt.1 fun h2 : 0 < w p => hp
          (interior_maximal (fun q (hq : 0 < w q) => show -(1 / 4) ≤ w q by linarith)
            (isOpen_lt continuous_const hw) h2)).trans_lt one_pos)).le, trivial⟩)
  exact ⟨E', fun p hp => hEE' ▸ hED p hp, hE', hKE⟩

/-- **A surface which stands still outside a neck** acts by a combination of the maps of the neck.
The coefficients are the numbers of the part inside, for any equations and any bundle of the surface
which are outside those of the link. -/
theorem exists_isCore (h : IsInnerNeck K.slice J c n f β δ) (hJ : J.IsEven)
    (hm : K.IsMap K D a b m) (ha : a ≤ -β) (hb : β ≤ b)
    {E' : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}
    (hED' : ∀ p, p.1 ∈ Icc a b → (p ∈ E'.zeros ↔ p ∈ D))
    (hE' : univ ×ˢ closure G.region ⊆ G.link.stillSet E')
    (hKE : {p | 0 ≤ f (p.1, K.point.symm p.2)} ⊆ K.link.stillSet E')
    {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold E') 4}
    {F : QuaternionBundle T} (hF : G.IsTotal F)
    (h2 : ∀ p, 0 ≤ f p → K.slice.frame.cylinder.AgreesAt T (Prod.map id K.point) p ∧
      K.slice.bundle.cylinder.AgreesAt F.toMetricBundle (Prod.map id K.point) p) :
    ∃ L : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => J),
      L.IsCore F ({p | f (p.1, K.point.symm p.2) < 1 / 2} : Set (ℝ × Y)) (Prod.map id K.point)
        c n ∧ L.GivesMap c n f β m := by
  let w (p : ℝ × Y) : ℝ := f (p.1, K.point.symm p.2)
  have hw : Continuous w :=
    h.continuous.comp (continuous_fst.prodMk (K.point.symm.continuous.comp continuous_snd))
  have h1 {t : ℝ} (ht : t < a ∨ b < t) (y : K.slice.Space) : 0 ≤ f (t, y) := zero_le_one.trans
    (h.one_le (le_abs'.2 (ht.imp (fun ht => ht.le.trans ha) fun ht => hb.trans ht.le)) y)
  obtain ⟨X₁, a₁, hX₁, hm⟩ := hm.exists_isEmbedded_of_isTotal hE' hED'
    (fun p hp => hKE (h1 hp _)) hF fun p hp => h2 p (h1 hp p.2)
  let φ : OpenPartialHomeomorph (ℝ × K.slice.Space) (ConeManifold E') :=
    ((Homeomorph.refl ℝ).prodCongr K.point).toOpenPartialHomeomorph.restrOpen {p | 0 < f p}
      (isOpen_lt continuous_const h.continuous)
  have hφ : K.slice.bundle.cylinder.AgreesAlong F.toMetricBundle φ :=
    .of_forall fun p hp => (h2 p hp.2.le).2
  have hu (x : X₁.Space) : x ∈ a₁.source := hX₁.source_eq.ge trivial
  have hwφ (p : ℝ × K.slice.Space) : w (φ p) = f p :=
    congrArg (fun z => f (p.1, z)) (K.point.symm_apply_apply p.2)
  have hs : (φ.trans a₁.symm).source = {p | 0 < f p ∧ p.1 ∈ Ioo (a - 1) (b + 1)} := by
    ext p
    refine ⟨fun hp => ⟨hp.1.2, (hX₁.target_eq.le hp.2).1⟩, fun hp => ⟨⟨trivial, hp.1⟩, ?_⟩⟩
    exact hX₁.target_eq.ge ⟨hp.2, trivial⟩
  have ha₁ : Continuous a₁ := by
    have := a₁.continuousOn
    rwa [hX₁.source_eq, continuousOn_univ] at this
  have h4 {p : ℝ × Y} (hp : p.1 ∈ Ioo (a - 1) (b + 1)) : a₁ (a₁.symm p) = p :=
    a₁.right_inv (hX₁.target_eq.ge ⟨hp, trivial⟩)
  obtain ⟨L, ⟨a₂, S, hL⟩, hLm⟩ := h.exists_isCore_of_agreesAlong hJ ha hb
    (hφ.trans hX₁.agreesAlong.symm) hs (φ := fun x => w (a₁ x)) (hw.comp ha₁)
    (fun p hp => (congrArg w (a₁.right_inv hp.2)).trans (hwφ p))
    (ext fun x => ⟨fun h => h.2.2, fun h => ⟨hu x, trivial, h⟩⟩)
    (fun p hp => (a₁.left_inv (hu _)).symm.trans (congrArg a₁.symm (hX₁.incoming () p hp)))
    (fun p hp => (a₁.left_inv (hu _)).symm.trans (congrArg a₁.symm (hX₁.outgoing () p hp)))
    hm
  have hlt {p : ℝ × Y} (hp : |p.1| < β) : p.1 ∈ Ioo (a - 1) (b + 1) := by
    have h5 := abs_lt.1 hp
    constructor <;> linarith
  have h5 : a₁ '' {x | w (a₁ x) < 1 / 2} = {p | w p < 1 / 2} := by
    refine subset_antisymm (image_subset_iff.2 fun _ => id) fun p (hp : w p < 1 / 2) => ?_
    have h5 := h4 (hlt (h.abs_fst_lt _ (hp.trans one_half_lt_one)))
    exact ⟨a₁.symm p, (congrArg w h5).trans_lt hp, h5⟩
  refine ⟨L, ⟨_, _, (h5 ▸ hL.trans hX₁.agreesAlong.isPositive (fun _ _ _ => rfl)
    hX₁.agreesAlong.isCovered fun x _ => hu x).of_eqOn (Sum.rec (fun k => k.elim) fun k => k.elim)
    (Sum.rec (fun k => k.elim) fun _ _ hp => h4 (hlt (h.abs_fst_neck (mem_lateHalf hp) _)))
    (Sum.rec (fun k => k.elim) fun k => k.elim) (Sum.rec (fun k => k.elim) fun _ _ _ _ => rfl)⟩,
    hLm⟩

/-- **A surface which stands still outside a neck** acts by a combination of the maps of the
neck. -/
theorem exists_eq_homologyMap (h : IsInnerNeck K.slice J c n f β δ) (hJ : J.IsEven)
    (hm : K.IsMap K D a b m) (ha : a ≤ -β) (hb : β ≤ b)
    (hD : ∀ t ∈ Icc a b, ∀ y, -(1 / 2) < f (t, y) → ((t, K.point y) ∈ D ↔ K.point y ∈ K.link.zeros))
    {R : Bordism (Sum.elim (fun _ : Unit => K.slice) fun _ : Unit => J)
      (Sum.elim (fun _ : Unit => K.slice) noSlice)} (hR : R.IsOuter c n f β) {r r' e}
    (he : R.IsCount r r' e) :
    ∃ x : J.Generator → ℤ, m = FloerSlice.homologyMap (∑ θ, x θ • outsideMatrix e θ) := by
  obtain ⟨E, hED, hE, hKE⟩ := h.exists_coneStructure hm hD
  have hw : Continuous fun p : ℝ × Y => f (p.1, K.point.symm p.2) :=
    h.continuous.comp (continuous_fst.prodMk (K.point.symm.continuous.comp continuous_snd))
  have hKE : {p : ℝ × Y | 0 ≤ f (p.1, K.point.symm p.2)} ⊆ K.link.stillSet E :=
    fun p (hp : 0 ≤ f (p.1, K.point.symm p.2)) =>
      hKE (show -(1 / 4) ≤ f (p.1, K.point.symm p.2) by linarith)
  obtain ⟨T, F, hF, hTF⟩ := K.exists_isTotal hE (isClosed_le continuous_const hw) hKE
  obtain ⟨L, -, hL⟩ := h.exists_isCore hJ hm ha hb hED hE hKE hF fun p hp =>
    hTF p (hp.trans_eq (congrArg (fun z => f (p.1, z)) (K.point.symm_apply_apply p.2).symm))
  obtain ⟨q, hq⟩ := Countable.exists_injective_nat (Empty ⊕ Empty)
  obtain ⟨q', hq'⟩ := Countable.exists_injective_nat (Empty ⊕ Unit)
  obtain ⟨u, hu⟩ := L.exists_isCount hq hq'
  obtain ⟨s, rfl⟩ := hL hR he hu
  exact ⟨_, (homologyMap_sum_smul hJ he s _).symm⟩

end IsInnerNeck

end FurtherProofs.SkeinTriangle
