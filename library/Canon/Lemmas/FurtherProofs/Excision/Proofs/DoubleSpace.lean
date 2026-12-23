/-
The line times a 3-manifold, slit over two tori and joined along the slits.
-/
import Canon.Lemmas.TopologicalTheories.Excision.StandardPieces
import Canon.Lemmas.FurtherProofs.Excision.Proofs.SquareLift
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Exists
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Slice

/-!
# The manifold of the composite of two excision cobordisms

## Main result

* `FarTopology.Excision.TorusExcision.nonempty_doubleSpace`: the manifold exists.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Topology FurtherProofs.InstantonKnot.Join

noncomputable section

namespace FarTopology.Excision.TorusExcision

variable {X X' : TwistedLink} (D : TorusExcision X X')

/-- The two collars as one map. -/
def bothCollars (p : ((Circle × Circle) ⊕ (Circle × Circle)) × ℝ) : X.Y :=
  Sum.elim (D.collar 0) (D.collar 1) (Homeomorph.sumProdDistrib p)

/-- The two collars are embedded. -/
theorem isOpenEmbedding_bothCollars : IsOpenEmbedding D.bothCollars := by
  refine (IsOpenEmbedding.sumElim (D.isCollarPair.1 0).1 (D.isCollarPair.1 1).1 ?_).comp
    Homeomorph.sumProdDistrib.isOpenEmbedding
  exact (D.isCollarPair.1 0).1.injective.sumElim (D.isCollarPair.1 1).1.injective
    fun a b h => disjoint_left.1 D.isCollarPair.2 ⟨a, rfl⟩ ⟨b, h.symm⟩

/-- The slits. -/
theorem slits_bothCollars : slits (collarTube D.bothCollars) = D.unslitᶜ := by
  ext ⟨t, y⟩
  constructor
  · rintro ⟨⟨p, z⟩, ⟨hz, hz'⟩, h⟩ hy
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    refine (hy ?_).not_ge hz'
    show D.bothCollars (p, z.re) ∈ D.tori
    rw [show z.re = 0 from hz]
    rcases p with θ | θ
    · exact mem_iUnion.2 ⟨0, θ, rfl⟩
    · exact mem_iUnion.2 ⟨1, θ, rfl⟩
  · intro hy
    obtain ⟨hy, ht⟩ := Classical.not_imp.1 hy
    obtain ⟨k, θ, rfl⟩ := mem_iUnion.1 hy
    fin_cases k
    · exact ⟨(.inl θ, ⟨0, t⟩), ⟨rfl, not_lt.1 ht⟩, rfl⟩
    · exact ⟨(.inr θ, ⟨0, t⟩), ⟨rfl, not_lt.1 ht⟩, rfl⟩

/-- The two collars are disjoint. -/
theorem collar_eq_collar {j k : Fin 2} {p q : TorusLine} (h : D.collar j p = D.collar k q) :
    j = k ∧ p = q := by
  by_cases hjk : j = k
  · subst hjk
    exact ⟨rfl, (D.isCollarPair.1 j).1.injective h⟩
  · fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · exact absurd ⟨q, h.symm⟩ (disjoint_left.1 D.isCollarPair.2 ⟨p, rfl⟩)
    · exact absurd ⟨p, h⟩ (disjoint_left.1 D.isCollarPair.2 ⟨q, rfl⟩)
    · exact absurd rfl hjk

/-- A function on a space that two parts cover. -/
theorem exists_desc {A B V Z : Type*} {b : A → V} {r : B → V} {U : Set A} {U' : Set B}
    (hb : InjOn b U) (hr : InjOn r U') (hc : b '' U ∪ r '' U' = univ) (f : A → Z) (g : B → Z)
    (h : ∀ x ∈ U, ∀ y ∈ U', b x = r y → f x = g y) :
    ∃ F : V → Z, (∀ x ∈ U, F (b x) = f x) ∧ ∀ y ∈ U', F (r y) = g y := by
  have h1 : ∀ v, ∃ z, (∀ x ∈ U, b x = v → z = f x) ∧ ∀ y ∈ U', r y = v → z = g y := by
    intro v
    rcases hc.superset (mem_univ v) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact ⟨f x, fun x' hx' e => by rw [hb hx' hx e], fun y hy e => h x hx y hy e.symm⟩
    · exact ⟨g y, fun x hx e => (h x hx y hy e).symm, fun y' hy' e => by rw [hr hy' hy e]⟩
  choose F hF hF' using h1
  exact ⟨F, fun x hx => hF _ x hx rfl, fun y hy => hF' _ y hy rfl⟩

/-- The slits are closed. -/
theorem isOpen_unslit : IsOpen D.unslit := by
  have h : IsClosed D.tori := isClosed_iUnion_of_finite fun i => (isCompact_range
    ((D.isCollarPair.1 i).1.continuous.comp (by fun_prop))).isClosed
  have h1 : D.unslit = {p | p.2 ∉ D.tori} ∪ {p | 1 < |p.1|} := by
    ext p
    exact imp_iff_not_or
  rw [h1]
  exact (h.isOpen_compl.preimage continuous_snd).union
    (isOpen_lt continuous_const continuous_fst.abs)

/-- The unit circle covers the times from `-1` to `1`. -/
theorem norm_eq_one_iff {u : ℂ} (hu : u ≠ 0) :
    ‖u‖ = 1 ↔ (doublePlane u).im = 0 ∧ |(doublePlane u).re| ≤ 1 := by
  have h1 := fold_mem_slit_iff (mul_ne_zero Complex.I_ne_zero hu)
  rw [norm_mul, Complex.norm_I, one_mul, fold_I_mul] at h1
  rw [← h1]
  simp [slit]

/-- A time and a height on a collar off the slits. -/
theorem mem_unslit_iff {t s : ℝ} (k : Fin 2) (θ : Circle × Circle) :
    (t, D.collar k (θ, s)) ∈ D.unslit ↔ ¬(s = 0 ∧ |t| ≤ 1) := by
  rw [not_and, not_le]
  refine imp_congr_left ⟨fun h => ?_, fun h => h ▸ mem_iUnion.2 ⟨k, θ, rfl⟩⟩
  by_contra h1
  exact D.isCollarPair.notMem_coreTori k θ h1 h

/-- A point off the slits is covered on both sides of the unit circle. -/
theorem exists_doublePlane_eq {w : ℂ} (hw : ¬(w.im = 0 ∧ |w.re| ≤ 1)) (k : Fin 2) :
    ∃ u ≠ 0, ‖u‖ ≠ 1 ∧ doublePlane u = w ∧ (if 1 < ‖u‖ then 0 else 1) = k := by
  obtain ⟨v, hv, h⟩ := exists_fold_eq (Complex.I * w)
  have hv0 : v ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hv)
  have h1 : Complex.I * (-Complex.I * v) = v := by
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have h2 : doublePlane (-Complex.I * v) = w := by
    have h3 := fold_I_mul (-Complex.I * v)
    rw [h1, h] at h3
    exact (mul_left_cancel₀ Complex.I_ne_zero h3).symm
  have hu0 : -Complex.I * v ≠ 0 := mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hv0
  have hu1 : ‖-Complex.I * v‖ ≠ 1 := fun h3 => hw (h2 ▸ (norm_eq_one_iff hu0).1 h3)
  have hu2 : 1 < ‖-Complex.I * v‖ := lt_of_le_of_ne
    (by rwa [norm_mul, norm_neg, Complex.norm_I, one_mul]) hu1.symm
  fin_cases k
  · exact ⟨_, hu0, hu1, h2, if_pos hu2⟩
  · have h3 : ‖(-Complex.I * v)⁻¹‖ < 1 := by
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ hu2
    exact ⟨_, inv_ne_zero hu0, h3.ne, ((doublePlane_eq_iff (inv_ne_zero hu0) hu0).2
      (.inr rfl)).trans h2, if_neg h3.not_gt⟩

/-- The covering is proper. -/
theorem norm_le_of_doublePlane (u : ℂ) : ‖u‖ ≤ 2 * ‖doublePlane u‖ + 1 := by
  rcases le_total ‖u‖ 1 with h | h
  · linarith [norm_nonneg (doublePlane u)]
  · have h1 : u = 2 * doublePlane u - u⁻¹ := by
      rw [doublePlane]
      ring
    have h2 := norm_sub_le (2 * doublePlane u) u⁻¹
    rw [← h1, norm_mul, Complex.norm_ofNat, norm_inv] at h2
    linarith [inv_le_one_of_one_le₀ h]

/-- The manifold without its time. -/
theorem exists_doublePieces :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : T2Space V)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) V) (_ : IsManifold (𝓡 4) ∞ V)
      (body : ℝ × X.Y → V) (ring : (Circle × Circle) × ℂ → V),
      InjOn body D.unslit ∧
      IsLocalDiffeomorphOn (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) (𝓡 4) ∞ body D.unslit ∧
      InjOn ring {p | p.2 ≠ 0} ∧
      IsLocalDiffeomorphOn (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ ring {p | p.2 ≠ 0} ∧
      body '' D.unslit ∪ ring '' {p | p.2 ≠ 0} = univ ∧
      (∀ θ u, u ≠ 0 → ‖u‖ ≠ 1 →
        ring (θ, u) = body ((doublePlane u).re,
          D.collar (if 1 < ‖u‖ then 0 else 1) (θ, (doublePlane u).im))) ∧
      ∀ θ u, ‖u‖ = 1 → ring (θ, u) ∉ body '' D.unslit := by
  have : SecondCountableTopology X.Y :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) X.Y
  obtain ⟨Z, _, _, _, _, -, i, r, h⟩ := exists_isJoin (isTubePair_collarTube
    D.isOpenEmbedding_bothCollars (D.isCollarPair.isLocalDiffeomorph 0)
    (D.isCollarPair.isLocalDiffeomorph 1))
  obtain ⟨V, _, _, _, _, ⟨e⟩⟩ := exists_diffeomorph_euclidean (m := 4)
    (I := ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) (Homeomorph.refl _) (fun _ => rfl) (by simp) Z
  have hs : ∀ p, p ∉ slits (collarTube D.bothCollars) ↔ p ∈ D.unslit := fun p => by
    rw [slits_bothCollars, mem_compl_iff, not_not]
  have hs' : (slits (collarTube D.bothCollars))ᶜ = D.unslit := ext hs
  -- the covering of joins in terms of times and heights
  have hf (w : ℂ) : fold (Complex.I * conj w) = ⟨(doublePlane w).im, (doublePlane w).re⟩ := by
    rw [fold_I_mul, doublePlane_conj]
    apply Complex.ext <;> simp
  have hn (w : ℂ) : ‖Complex.I * conj w‖ = ‖w‖ := by
    rw [norm_mul, Complex.norm_I, one_mul, RCLike.norm_conj]
  have h0 {w : ℂ} (hw : w ≠ 0) : Complex.I * conj w ≠ 0 := by
    rwa [← norm_ne_zero_iff, hn, norm_ne_zero_iff]
  have hinj : Function.Injective fun w : ℂ => Complex.I * conj w := fun a b hab =>
    star_injective (mul_left_cancel₀ Complex.I_ne_zero hab)
  refine ⟨V, _, ‹_›, _, ‹_›, fun p => e (i p), fun p => e (r (p.1, Complex.I * conj p.2)),
    ?_, ?_, ?_, ?_, ?_, fun θ u hu hu1 => congrArg e ?_, fun θ u hu hm => ?_⟩
  · exact fun p hp q hq hpq => h.injOn_left (hs' ▸ hp) (hs' ▸ hq) (e.injective hpq)
  · exact fun p => (h.isLocalDiffeomorphAt_left p ((hs p).2 p.2)).comp _ _
      (e.isLocalDiffeomorph _)
  · intro p hp q hq hpq
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (h.injOn_right (h0 hp) (h0 hq) (e.injective hpq))
    exact Prod.ext h1 (hinj h2)
  · intro p
    have h1 := IsLocalDiffeomorphAt.prodMap
      ((Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∞).isLocalDiffeomorph p.1.1)
      (isLocalDiffeomorph_mul_conj Complex.I_ne_zero p.1.2)
    exact (h1.comp _ _ (h.isLocalDiffeomorphAt_right _ (h0 p.2))).comp _ _
      (e.isLocalDiffeomorph _)
  · refine eq_univ_of_forall fun v => ?_
    obtain ⟨z, rfl⟩ := e.surjective v
    rcases h.cover z with ⟨p, hp, rfl⟩ | ⟨θ, u, hu, rfl⟩
    · exact .inl ⟨p, hs' ▸ hp, rfl⟩
    · refine .inr ⟨(θ, Complex.I * conj u), h0 (norm_ne_zero_iff.1 (by rw [hu]; norm_num)), ?_⟩
      have h1 : Complex.I * conj (Complex.I * conj u) = u := by
        rw [map_mul, Complex.conj_conj, Complex.conj_I, ← mul_assoc, mul_neg, Complex.I_mul_I,
          neg_neg, one_mul]
      exact congrArg (fun v => e (r (θ, v))) h1
  · split_ifs with h1
    · rw [h.apply_eq_inl θ _ (by rwa [hn]), hf]
      rfl
    · rw [h.apply_eq_inr θ _ (h0 hu) (by
        rw [hn]
        exact lt_of_le_of_ne (not_lt.1 h1) hu1), hf]
      rfl
  · obtain ⟨p, hp, h1⟩ := hm
    exact h.notMem θ (Complex.I * conj u) (by rw [hn, hu]) ⟨p, hs'.symm ▸ hp, e.injective h1⟩

/-- **The manifold of the composite exists.** -/
theorem nonempty_doubleSpace : Nonempty D.DoubleSpace := by
  obtain ⟨V, _, _, _, _, body, ring, hb, hbd, hr, hrd, hc, he, hn⟩ := D.exists_doublePieces
  have hglue : ∀ p ∈ D.unslit, ∀ q ∈ {q : (Circle × Circle) × ℂ | q.2 ≠ 0}, body p = ring q →
      ‖q.2‖ ≠ 1 ∧ p = ((doublePlane q.2).re,
        D.collar (if 1 < ‖q.2‖ then 0 else 1) (q.1, (doublePlane q.2).im)) := by
    intro p hp q hq h
    have h1 : ‖q.2‖ ≠ 1 := fun h1 => hn q.1 q.2 h1 ⟨p, hp, h⟩
    rw [he q.1 q.2 hq h1] at h
    exact ⟨h1, hb hp ((D.mem_unslit_iff _ _).2 fun h2 => h1 ((norm_eq_one_iff hq).2 h2)) h⟩
  obtain ⟨time, ht, ht'⟩ := exists_desc hb hr hc Prod.fst (fun q => (doublePlane q.2).re)
    fun p hp q hq h => congrArg Prod.fst (hglue p hp q hq h).2
  have hsm : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ time := by
    intro v
    rcases hc.superset (mem_univ v) with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
    · refine (hbd ⟨p, hp⟩).contMDiffAt_comp_iff.1 (contMDiffAt_fst.congr_of_eventuallyEq ?_)
      filter_upwards [D.isOpen_unslit.mem_nhds hp] with p' hp' using ht p' hp'
    · have h1 : ContDiffAt ℝ ∞ (fun u => (doublePlane u).re) q.2 :=
        Complex.reCLM.contDiff.contDiffAt.comp q.2
          ((analyticAt_doublePlane hq).contDiffAt.restrict_scalars ℝ)
      refine (hrd ⟨q, hq⟩).contMDiffAt_comp_iff.1
        ((h1.contMDiffAt.comp q contMDiffAt_snd).congr_of_eventuallyEq ?_)
      filter_upwards [continuousAt_snd.eventually_ne hq] with q' hq' using ht' q' hq'
  refine ⟨⟨V, body, ring, time, hb, hbd, hr, hrd, hc, he, hn, hsm, ht, fun θ u hu => ht' (θ, u) hu,
    fun a b => ?_⟩⟩
  let Q : Set X.Y := (⋃ k, D.collar k '' (univ ×ˢ Ioo (-1) 1))ᶜ
  have hQ : IsClosed Q := IsOpen.isClosed_compl (isOpen_iUnion fun k =>
    (D.isCollarPair.1 k).1.isOpenMap _ (isOpen_univ.prod isOpen_Ioo))
  have hQt : Icc a b ×ˢ Q ⊆ D.unslit := fun p hp hT => by
    obtain ⟨k, θ, h⟩ := mem_iUnion.1 hT
    exact (hp.2 (mem_iUnion.2 ⟨k, (θ, 0), ⟨trivial, by norm_num⟩, h⟩)).elim
  set R : ℝ := 2 * (|a| + |b| + 1) + 1 with hRdef
  have hR : 0 < R := by positivity
  have hA : IsCompact {u : ℂ | ‖u‖ ≤ R ∧ R⁻¹ ≤ ‖u‖} :=
    Metric.isCompact_of_isClosed_isBounded ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const continuous_norm)) ((Metric.isBounded_closedBall (x := (0 : ℂ))
        (r := R)).subset fun u hu => by simpa using hu.1)
  have hA0 : univ ×ˢ {u : ℂ | ‖u‖ ≤ R ∧ R⁻¹ ≤ ‖u‖} ⊆ {q : (Circle × Circle) × ℂ | q.2 ≠ 0} :=
    fun q hq => norm_pos_iff.1 ((inv_pos.2 hR).trans_le hq.2.2)
  refine IsCompact.of_isClosed_subset (((isCompact_Icc.prod hQ.isCompact).image_of_continuousOn
    (hbd.contMDiffOn.continuousOn.mono hQt)).union ((isCompact_univ.prod hA).image_of_continuousOn
      (hrd.contMDiffOn.continuousOn.mono hA0))) (isClosed_Icc.preimage hsm.continuous)
        fun v hv => ?_
  -- the part of the ring
  have hring {q : (Circle × Circle) × ℂ} (hq : q.2 ≠ 0) (h : (doublePlane q.2).re ∈ Icc a b)
      (h' : |(doublePlane q.2).im| ≤ 1) :
      ring q ∈ ring '' univ ×ˢ {u : ℂ | ‖u‖ ≤ R ∧ R⁻¹ ≤ ‖u‖} := by
    have h1 : ‖doublePlane q.2‖ ≤ |a| + |b| + 1 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ h')
      exact (abs_le_max_abs_abs h.1 h.2).trans (max_le_add_of_nonneg (abs_nonneg a) (abs_nonneg b))
    have h2 := norm_le_of_doublePlane q.2⁻¹
    rw [(doublePlane_eq_iff (inv_ne_zero hq) hq).2 (.inr rfl), norm_inv] at h2
    exact ⟨q, ⟨trivial, (norm_le_of_doublePlane q.2).trans (by linarith),
      inv_le_of_inv_le₀ (norm_pos_iff.2 hq) (h2.trans (by linarith))⟩, rfl⟩
  rcases hc.superset (mem_univ v) with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
  · have h1 : p.1 ∈ Icc a b := ht p hp ▸ hv
    by_cases h2 : p.2 ∈ Q
    · exact .inl ⟨p, ⟨h1, h2⟩, rfl⟩
    · obtain ⟨t, y⟩ := p
      obtain ⟨k, ⟨θ, s⟩, ⟨-, hs⟩, rfl⟩ := mem_iUnion.1 (not_not.1 h2)
      obtain ⟨u, hu, hu1, hut, huk⟩ := exists_doublePlane_eq (w := ⟨t, s⟩)
        ((D.mem_unslit_iff k θ).1 hp) k
      have h3 := he θ u hu hu1
      rw [hut, huk] at h3
      exact .inr (h3 ▸ hring (q := (θ, u)) hu (by rwa [hut]) (by rw [hut]; exact (abs_lt.2 hs).le))
  · have h1 : (doublePlane q.2).re ∈ Icc a b := ht' q hq ▸ hv
    by_cases h2 : |(doublePlane q.2).im| ≤ 1
    · exact .inr (hring hq h1 h2)
    · have h3 : ‖q.2‖ ≠ 1 := fun h3 => h2 (by
        rw [((norm_eq_one_iff hq).1 h3).1, abs_zero]
        exact zero_le_one)
      refine .inl ⟨_, ⟨h1, fun h4 => h2 ?_⟩, (he q.1 q.2 hq h3).symm⟩
      obtain ⟨k, p, ⟨-, hp⟩, h5⟩ := mem_iUnion.1 h4
      obtain ⟨-, rfl⟩ := D.collar_eq_collar h5
      exact (abs_lt.2 hp).le

end FarTopology.Excision.TorusExcision
