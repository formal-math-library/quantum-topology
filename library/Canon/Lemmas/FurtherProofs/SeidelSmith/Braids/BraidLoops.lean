import Canon.Lemmas.Braid.ConfigBraidGroup
import Canon.Lemmas.ConfigurationSpace.GeometricBraidLoops
import Canon.Lemmas.FurtherProofs.SeidelSmith.Motions
import Canon.Lemmas.FurtherProofs.SeidelSmith.Traces

/-!
# Smooth loops of centred configurations and braids

Every loop of configurations of the plane is homotopic to the trace of a smooth centred motion,
homotopic traces of such motions are joined by a smooth family of them, and at increasing real
points the motions represent the braids, each exactly one.

## Main results

* `SeidelSmith.exists_isCentredLoop_homotopic`, `SeidelSmith.exists_smooth_family`.
* `SeidelSmith.exists_isBraidLoop`, `SeidelSmith.existsUnique_isBraidLoop`.
* `SeidelSmith.homotopic_of_isBraidLoop`, `SeidelSmith.homotopic_trans_of_isBraidLoop`.
-/

open Set Function SymplecticKhovanov Braid UnorderedConfigurationSpace MulOpposite
open scoped ContDiff unitInterval

namespace SeidelSmith

variable {m : ℕ} {μ μ' : Fin m → ℂ} {γ γ' : ℝ → Fin m → ℂ}
  {a b : UnorderedConfigurationSpace (Fin m) ℂ}

/-- A configuration is determined by its tuple. -/
theorem eq_of_isConfigurationOf (ha : IsConfigurationOf μ a) (hb : IsConfigurationOf μ b) :
    a = b := by
  obtain ⟨_, rfl⟩ := ha
  obtain ⟨_, rfl⟩ := hb
  rfl

/-- The trace of a motion is determined by it. -/
theorem eq_of_hasTrace {p q : Path a b} (hp : HasTrace γ p) (hq : HasTrace γ q) : p = q :=
  Path.ext (funext fun s => eq_of_isConfigurationOf (hp s) (hq s))

/-- Tuples with the same values have the same configuration. -/
theorem isConfigurationOf_of_range_eq (ha : IsConfigurationOf μ a) (h' : Injective μ')
    (h : range μ' = range μ) : IsConfigurationOf μ' a := by
  obtain ⟨_, rfl⟩ := ha
  exact ⟨h', points_injective h.symm⟩

/-- Tuples with the same values have the same sum. -/
theorem sum_eq_of_range_eq (hμ : Injective μ) (hμ' : Injective μ') (h : range μ' = range μ) :
    ∑ k, μ' k = ∑ k, μ k := by
  have e : Finset.univ.image μ' = Finset.univ.image μ := by
    apply Finset.coe_injective
    simpa using h
  have := congrArg (fun S : Finset ℂ => ∑ x ∈ S, x) e
  simpa [Finset.sum_image hμ.injOn, Finset.sum_image hμ'.injOn] using this

/-- A motion of distinct points as a path of ordered tuples. -/
def tuplePath (hμ : Injective μ) (hμ' : Injective μ') (hc : Continuous γ)
    (hi : ∀ s ∈ Icc (0 : ℝ) 1, Injective (γ s)) (h0 : γ 0 = μ) (h1 : γ 1 = μ') :
    Path (⟨μ, hμ⟩ : TopCat.configurationSpace (Fin m) ℂ) ⟨μ', hμ'⟩ where
  toFun s := ⟨γ s, hi s s.2⟩
  continuous_toFun := continuous_tuple fun k =>
    (continuous_apply k).comp (hc.comp continuous_subtype_val)
  source' := Subtype.ext (by simp [h0])
  target' := Subtype.ext (by simp [h1])

/-- Every motion between two configurations has a trace. -/
theorem exists_hasTrace (hc : Continuous γ) (hi : ∀ s ∈ Icc (0 : ℝ) 1, Injective (γ s))
    (ha : IsConfigurationOf (γ 0) a) (hb : IsConfigurationOf (γ 1) b) :
    ∃ p : Path a b, HasTrace γ p := by
  obtain ⟨h0, rfl⟩ := ha
  obtain ⟨h1, rfl⟩ := hb
  exact ⟨(tuplePath h0 h1 hc hi rfl rfl).map continuous_mk, fun s => ⟨hi s s.2, rfl⟩⟩

/-- A centred loop comes back to its configuration. -/
theorem isConfigurationOf_one (h : IsCentredLoop μ γ) (ha : IsConfigurationOf μ a) :
    IsConfigurationOf (γ 1) a :=
  isConfigurationOf_of_range_eq ha (h.2.2.2 1 ⟨zero_le_one, le_rfl⟩).1 h.2.2.1

/-- Every centred loop has a trace. -/
theorem exists_hasTrace_loop (h : IsCentredLoop μ γ) (ha : IsConfigurationOf μ a) :
    ∃ p : Path a a, HasTrace γ p :=
  exists_hasTrace h.1.continuous (fun s hs => (h.2.2.2 s hs).1) (h.2.1.symm ▸ ha)
    (isConfigurationOf_one h ha)

/-- Motions that are joined by a deformation with fixed ends have homotopic traces. -/
theorem homotopic_of_deformation {p q : Path a b} (hp : HasTrace γ p) (hq : HasTrace γ' q)
    {H : ℝ × ℝ → Fin m → ℂ} (hH : Continuous H)
    (hi : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, Injective (H (r, s)))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, H (0, s) = γ s) (h1 : ∀ s ∈ Icc (0 : ℝ) 1, H (1, s) = γ' s)
    (h2 : ∀ r ∈ Icc (0 : ℝ) 1, H (r, 0) = γ 0) (h3 : ∀ r ∈ Icc (0 : ℝ) 1, H (r, 1) = γ 1) :
    p.Homotopic q := by
  have key : ∀ (r s : I) (c : UnorderedConfigurationSpace (Fin m) ℂ) (v : Fin m → ℂ),
      H (r, s) = v → IsConfigurationOf v c → mk ⟨H (r, s), hi r r.2 s s.2⟩ = c := by
    rintro r s c v rfl ⟨h, rfl⟩
    rfl
  refine ⟨{
    toFun := fun x => mk ⟨H (x.1, x.2), hi _ x.1.2 _ x.2.2⟩
    continuous_toFun := continuous_mk.comp (continuous_tuple fun k => (continuous_apply k).comp
      (hH.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))))
    map_zero_left := fun s => key 0 s _ _ (h0 s s.2) (hp s)
    map_one_left := fun s => key 1 s _ _ (h1 s s.2) (hq s)
    prop' := ?_ }⟩
  rintro r s (rfl | rfl)
  · exact key r 0 _ _ (h2 r r.2) (by simpa using hp 0)
  · exact key r 1 _ _ (h3 r r.2) (by simpa using hp 1)

/-- Every loop of configurations is homotopic to the trace of a smooth centred loop. -/
theorem exists_isCentredLoop_homotopic (h0 : ∑ k, μ k = 0) (ha : IsConfigurationOf μ a)
    (p : Path a a) :
    ∃ (γ : ℝ → Fin m → ℂ) (q : Path a a), IsCentredLoop μ γ ∧ HasTrace γ q ∧ q.Homotopic p := by
  have ha' := ha
  obtain ⟨hμ, rfl⟩ := ha
  obtain ⟨f, hf, hf0, -, hp⟩ := exists_strands p (w₀ := ⟨μ, hμ⟩) rfl
  let F : ℝ → Fin m → ℂ := fun s i => f i (projIcc 0 1 zero_le_one s)
  have hF : Continuous F := continuous_pi fun i => (f i).continuous.comp continuous_projIcc
  have hFi : ∀ s ∈ Icc (0 : ℝ) 1, Injective (F s) := fun s _ => hf _
  have hF0 : F 0 = μ := funext fun i => by
    simp only [F, projIcc_left]
    exact hf0 i
  have hF1 : range (F 1) = range μ := by
    have h := hp 1
    rw [p.target] at h
    simp only [F, projIcc_right]
    exact h.symm
  have hFp : HasTrace F p := fun s => ⟨hFi s s.2, points_injective ((hp s).trans (by
    simp only [F, projIcc_val]
    rfl))⟩
  obtain ⟨γ, hγ, g0, g1, hs, hd⟩ := exists_smooth_motion hF hFi (by rw [hF0, h0])
    (by rw [sum_eq_of_range_eq hμ (hFi 1 ⟨zero_le_one, le_rfl⟩) hF1, h0])
  have hγl : IsCentredLoop μ γ := ⟨hγ, g0.trans hF0, by rw [g1, hF1], fun s hs' =>
    ⟨by simpa using hd 1 ⟨zero_le_one, le_rfl⟩ s hs', hs s⟩⟩
  obtain ⟨q, hq⟩ := exists_hasTrace_loop hγl ha'
  refine ⟨γ, q, hγl, hq, Path.Homotopic.symm (homotopic_of_deformation hFp hq
    (H := fun x => (1 - x.1) • F x.2 + x.1 • γ x.2) ?_ hd ?_ ?_ ?_ ?_)⟩
  · exact ((continuous_const.sub continuous_fst).smul (hF.comp continuous_snd)).add
      (continuous_fst.smul (hγ.continuous.comp continuous_snd))
  · simp
  · simp
  · intro r _
    simp only [g0]
    module
  · intro r _
    simp only [g1]
    module

/-- Smooth centred loops with homotopic traces end at the same tuple. -/
theorem eq_of_homotopic_traces (h : IsCentredLoop μ γ) (h' : IsCentredLoop μ γ') {p p' : Path a a}
    (hp : HasTrace γ p) (hp' : HasTrace γ' p') (H : p.Homotopic p') : γ' 1 = γ 1 := by
  have cov := isCoveringMap_mk (ι := Fin m) (M := ℂ)
  have hμ : Injective μ := h.2.1 ▸ (h.2.2.2 0 ⟨le_rfl, zero_le_one⟩).1
  have key : ∀ (g : ℝ → Fin m → ℂ) (hg : IsCentredLoop μ g) (q : Path a a) (hq : HasTrace g q)
      (e : q.toContinuousMap 0 = mk ⟨μ, hμ⟩), (cov.liftPath q.toContinuousMap ⟨μ, hμ⟩ e 1).1 =
        g 1 := by
    intro g hg q hq e
    have hi : ∀ s ∈ Icc (0 : ℝ) 1, Injective (g s) := fun s hs => (hg.2.2.2 s hs).1
    have := (cov.eq_liftPath_iff' (γ := q.toContinuousMap) (e := ⟨μ, hμ⟩) e
      (Γ := (tuplePath hμ (hi 1 ⟨zero_le_one, le_rfl⟩) hg.1.continuous hi hg.2.1
        rfl).toContinuousMap)).2 ⟨funext fun s => ?_, Path.source _⟩
    · rw [← this]
      exact congrArg Subtype.val (Path.target _)
    · obtain ⟨_, h1⟩ := hq s
      exact h1.symm
  have h0 : ∀ (g : ℝ → Fin m → ℂ) (hg : IsCentredLoop μ g) (q : Path a a) (hq : HasTrace g q),
      q.toContinuousMap 0 = mk ⟨μ, hμ⟩ := by
    intro g hg q hq
    obtain ⟨_, h1⟩ := hq 0
    refine h1.trans (congrArg mk (Subtype.ext ?_))
    simp [hg.2.1]
  rw [← key γ h p hp (h0 γ h p hp), ← key γ' h' p' hp' (h0 γ' h' p' hp')]
  exact congrArg Subtype.val (cov.liftPath_apply_one_eq_of_homotopicRel H ⟨μ, hμ⟩ _ _).symm

/-- Smooth centred loops with homotopic traces are joined by a smooth family of centred loops
with fixed ends. -/
theorem exists_smooth_family (h : IsCentredLoop μ γ) (h' : IsCentredLoop μ γ') {p p' : Path a a}
    (hp : HasTrace γ p) (hp' : HasTrace γ' p') (H : p.Homotopic p') :
    ∃ Γ : ℝ → ℝ → Fin m → ℂ, ContDiff ℝ ∞ (uncurry Γ) ∧ Γ 0 = γ ∧ Γ 1 = γ' ∧
      (∀ r, Γ r 1 = γ 1) ∧ ∀ r ∈ Icc (0 : ℝ) 1, IsCentredLoop μ (Γ r) := by
  have hμ : Injective μ := h.2.1 ▸ (h.2.2.2 0 ⟨le_rfl, zero_le_one⟩).1
  have e1 := eq_of_homotopic_traces h h' hp hp' H
  have hi : ∀ s ∈ Icc (0 : ℝ) 1, Injective (γ s) := fun s hs => (h.2.2.2 s hs).1
  have hi' : ∀ s ∈ Icc (0 : ℝ) 1, Injective (γ' s) := fun s hs => (h'.2.2.2 s hs).1
  have h1 := hi 1 ⟨zero_le_one, le_rfl⟩
  let P := tuplePath hμ h1 h.1.continuous hi h.2.1 rfl
  let P' := tuplePath hμ h1 h'.1.continuous hi' h'.2.1 e1
  have cov := isCoveringMap_mk (ι := Fin m) (M := ℂ)
  have hP : ∀ (g : ℝ → Fin m → ℂ) (q : Path a a) (Q : Path (⟨μ, hμ⟩ :
      TopCat.configurationSpace (Fin m) ℂ) ⟨γ 1, h1⟩), HasTrace g q → (∀ s, (Q s).1 = g s) →
      ContinuousMap.comp ⟨mk, cov.continuous⟩ Q.toContinuousMap = q.toContinuousMap := by
    intro g q Q hq hQ
    ext s
    obtain ⟨_, e⟩ := hq s
    exact Eq.trans (congrArg mk (Subtype.ext (hQ s))) e.symm
  obtain ⟨K⟩ : P.Homotopic P' := by
    refine (cov.homotopicRel_iff_comp ⟨0, .inl rfl, P.source.trans P'.source.symm⟩).2 ?_
    rw [hP γ p P hp fun _ => rfl, hP γ' p' P' hp' fun _ => rfl]
    exact H
  let π : ℝ → I := projIcc 0 1 zero_le_one
  have hπ : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), π s = ⟨s, hs⟩ := fun s hs => projIcc_of_mem _ hs
  obtain ⟨Γ, hΓ, g0, g1, ge, hc⟩ := exists_smooth_square h.1 h'.1 contDiff_const contDiff_const
    (fun s hs => (h.2.2.2 s hs).2) (fun s hs => (h'.2.2.2 s hs).2)
    (fun _ _ => (h.2.2.2 0 ⟨le_rfl, zero_le_one⟩).2)
    (fun _ _ => (h.2.2.2 1 ⟨zero_le_one, le_rfl⟩).2) (H := fun x => (K (π x.1, π x.2)).1)
    ((continuous_induced_dom.comp K.continuous).comp
      ((continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)))
    (fun r _ s _ => (K _).2)
    (fun s hs => by
      rw [show π (0, s).1 = 0 from projIcc_left _, hπ _ hs, K.apply_zero]
      rfl)
    (fun s hs => by
      rw [show π (1, s).1 = 1 from projIcc_right _, hπ _ hs, K.apply_one]
      rfl)
    (fun r _ => by
      rw [show π (r, 0).2 = 0 from projIcc_left _, K.source, h.2.1])
    (fun r _ => by
      rw [show π (r, 1).2 = 1 from projIcc_right _, K.target])
  exact ⟨Γ, hΓ, g0, g1, fun r => (ge r).2, fun r hr =>
    ⟨hΓ.comp (f := fun s => (r, s)) (contDiff_const.prodMk contDiff_id),
      (ge r).1.trans h.2.1, by rw [(ge r).2, h.2.2.1], fun s hs => hc r hr s hs⟩⟩

/-- The class of a loop in the fundamental group, the left factor of a product running first. -/
noncomputable def loopClass (p : Path (planeBase m) (planeBase m)) : ConfigBraidGroup m :=
  op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))

theorem loopClass_trans (p q : Path (planeBase m) (planeBase m)) :
    loopClass (p.trans q) = loopClass p * loopClass q :=
  rfl

theorem loopClass_symm (p : Path (planeBase m) (planeBase m)) :
    loopClass p.symm = (loopClass p)⁻¹ :=
  rfl

theorem loopClass_eq_iff {p q : Path (planeBase m) (planeBase m)} :
    loopClass p = loopClass q ↔ p.Homotopic q :=
  op_injective.eq_iff.trans Path.Homotopic.Quotient.eq

/-- The loop of a word is the inverse of its braid under Artin's isomorphism. -/
theorem loopClass_wordLoop {e : BraidGroup m ≃* ConfigBraidGroup m}
    (he : ∀ j : Fin (m - 1), e (BraidGroup.σ j) = halfTwistClass j)
    (w : List (Fin (m - 1) × Bool)) :
    loopClass (wordLoop w) = (e (BraidGroup.mk m (FreeGroup.mk w)))⁻¹ := by
  induction w with
  | nil =>
    have : BraidGroup.mk m (FreeGroup.mk []) = 1 := map_one _
    rw [this, map_one, inv_one]
    rfl
  | cons x w ih =>
    obtain ⟨j, b⟩ := x
    have h1 : FreeGroup.mk ((j, b) :: w) = FreeGroup.mk [(j, b)] * FreeGroup.mk w :=
      (FreeGroup.mul_mk (L₁ := [(j, b)]) (L₂ := w)).symm
    have h2 : loopClass (if b then (halfTwistLoop j).symm else halfTwistLoop j) =
        (e (BraidGroup.mk m (FreeGroup.mk [(j, b)])))⁻¹ := by
      cases b
      · have : FreeGroup.mk [(j, false)] = (FreeGroup.of j)⁻¹ := rfl
        rw [this, map_inv, map_inv, inv_inv]
        exact (he j).symm
      · have : FreeGroup.mk [(j, true)] = FreeGroup.of j := rfl
        rw [this]
        exact congrArg Inv.inv (he j).symm
    rw [h1, map_mul, map_mul, mul_inv_rev, ← ih, ← h2]
    rfl

/-- Words with homotopic loops have the same braid. -/
theorem homotopic_wordLoop_iff {w w' : List (Fin (m - 1) × Bool)} :
    (wordLoop w).Homotopic (wordLoop w') ↔
      BraidGroup.mk m (FreeGroup.mk w) = BraidGroup.mk m (FreeGroup.mk w') := by
  obtain ⟨e, he, -⟩ := exists_mulEquiv_configBraidGroup m
  rw [← loopClass_eq_iff, loopClass_wordLoop he, loopClass_wordLoop he, inv_inj, e.injective.eq_iff]

/-- Every loop of configurations is homotopic to that of a word. -/
theorem exists_homotopic_wordLoop (p : Path (planeBase m) (planeBase m)) :
    ∃ w, p.Homotopic (wordLoop w) := by
  obtain ⟨e, he, -⟩ := exists_mulEquiv_configBraidGroup m
  obtain ⟨g, hg⟩ := BraidGroup.mk_surjective m (e.symm (loopClass p)⁻¹)
  exact ⟨g.toWord, loopClass_eq_iff.1 (by
    rw [loopClass_wordLoop he, FreeGroup.mk_toWord, hg, MulEquiv.apply_symm_apply, inv_inv])⟩

/-- The loop of a product of words runs the right factor first. -/
theorem homotopic_wordLoop_append (w w' : List (Fin (m - 1) × Bool)) :
    (wordLoop (w ++ w')).Homotopic ((wordLoop w').trans (wordLoop w)) := by
  obtain ⟨e, he, -⟩ := exists_mulEquiv_configBraidGroup m
  rw [← loopClass_eq_iff, loopClass_trans, loopClass_wordLoop he, loopClass_wordLoop he,
    loopClass_wordLoop he, ← FreeGroup.mul_mk, map_mul, map_mul, mul_inv_rev]

/-- The straight motion of increasing real points to `1, …, m`. -/
theorem exists_segment {t : Fin m → ℝ} (ht : StrictMono t)
    (ha : IsConfigurationOf (fun k => (t k : ℂ)) a) :
    ∃ seg : Path a (planeBase m),
      HasTrace (fun s k => (1 - (s : ℂ)) * t k + (s : ℂ) * (k.val + 1)) seg := by
  refine exists_hasTrace (γ := fun s k => (1 - (s : ℂ)) * t k + (s : ℂ) * (k.val + 1))
    (by fun_prop) (fun s hs => ?_) (by simpa using ha) ?_
  · have hmono : StrictMono fun k : Fin m => (1 - s) * t k + s * ((k.val : ℝ) + 1) := by
      intro i j hij
      have h1 := ht hij
      have h2 : ((i.val : ℝ)) < j.val := by exact_mod_cast hij
      rcases hs.1.eq_or_lt with rfl | h0
      · simpa using h1
      · have : (1 - s) * t i ≤ (1 - s) * t j :=
          mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 hs.2)
        have : s * ((i.val : ℝ) + 1) < s * ((j.val : ℝ) + 1) :=
          mul_lt_mul_of_pos_left (by linarith) h0
        simp only
        linarith
    intro i j hij
    refine hmono.injective (Complex.ofReal_injective ?_)
    push_cast
    exact hij
  · refine ⟨fun i j hij => ?_, congrArg mk (Subtype.ext (funext fun k => ?_))⟩
    · have : (i.val : ℂ) = j.val := by simpa using hij
      exact Fin.ext (by exact_mod_cast this)
    · simp [orderedBase, slot]

open CategoryTheory in
/-- Conjugation of a loop by a path, moved to the other side. -/
theorem homotopic_conj_iff {X : Type*} [TopologicalSpace X] {x y : X} (s : Path x y)
    (p : Path x x) (q : Path y y) :
    p.Homotopic ((s.trans q).trans s.symm) ↔ (s.symm.trans (p.trans s)).Homotopic q := by
  let S : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := Path.Homotopic.Quotient.mk s
  let P : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x := Path.Homotopic.Quotient.mk p
  let Q : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk y := Path.Homotopic.Quotient.mk q
  have key : P = (S ≫ Q) ≫ Groupoid.inv S ↔ Groupoid.inv S ≫ P ≫ S = Q := by
    constructor
    · intro h
      simp [h]
    · rintro h
      simp [← h]
  exact Path.Homotopic.Quotient.eq.symm.trans (key.trans Path.Homotopic.Quotient.eq)

open CategoryTheory in
/-- Conjugation by a path is multiplicative. -/
theorem homotopic_conj_trans {X : Type*} [TopologicalSpace X] {x y : X} (s : Path x y)
    (p q : Path x x) :
    (s.symm.trans ((p.trans q).trans s)).Homotopic
      ((s.symm.trans (p.trans s)).trans (s.symm.trans (q.trans s))) := by
  let S : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := Path.Homotopic.Quotient.mk s
  let P : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x := Path.Homotopic.Quotient.mk p
  let Q : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x := Path.Homotopic.Quotient.mk q
  have key : Groupoid.inv S ≫ (P ≫ Q) ≫ S =
      (Groupoid.inv S ≫ P ≫ S) ≫ Groupoid.inv S ≫ Q ≫ S := by simp
  exact Path.Homotopic.Quotient.eq.1 key

section Braids

variable {t : Fin m → ℝ} {β β' : BraidGroup m}

/-- Increasing points are a configuration. -/
theorem isConfigurationOf_real (ht : StrictMono t) :
    IsConfigurationOf (fun k => (t k : ℂ)) (mk ⟨fun k => (t k : ℂ),
      fun _ _ h => ht.injective (Complex.ofReal_injective h)⟩) :=
  ⟨_, rfl⟩

/-- A loop of a braid in terms of one trace and one segment. -/
theorem isBraidLoop_iff (hγ : IsCentredLoop (fun k => (t k : ℂ)) γ) {p : Path a a}
    (hp : HasTrace γ p) {seg : Path a (planeBase m)}
    (hs : HasTrace (fun s k => (1 - (s : ℂ)) * t k + (s : ℂ) * (k.val + 1)) seg)
    (w : List (Fin (m - 1) × Bool)) :
    IsBraidLoop t (BraidGroup.mk m (FreeGroup.mk w)) γ ↔
      (seg.symm.trans (p.trans seg)).Homotopic (wordLoop w) := by
  constructor
  · rintro ⟨-, a', p', seg', w', hp', hs', hw, H⟩
    obtain rfl : a' = a := by
      have h1 := hp 0
      have h2 := hp'.hasTrace 0
      rw [p.source] at h1
      rw [p'.source] at h2
      exact eq_of_isConfigurationOf h2 h1
    obtain rfl := eq_of_hasTrace hp'.hasTrace hp
    obtain rfl := eq_of_hasTrace hs'.hasTrace hs
    exact ((homotopic_conj_iff _ _ _).1 H).trans (homotopic_wordLoop_iff.2 hw)
  · intro H
    exact ⟨hγ, a, p, seg, w, hp.isTraceOf hγ.1.continuous.continuousOn,
      hs.isTraceOf (by fun_prop), rfl, (homotopic_conj_iff _ _ _).2 H⟩

/-- Every braid has a smooth loop of centred configurations. -/
theorem exists_isBraidLoop (ht : StrictMono t) (h0 : ∑ k, t k = 0) (β : BraidGroup m) :
    ∃ γ, IsBraidLoop t β γ := by
  have ha := isConfigurationOf_real ht
  obtain ⟨seg, hs⟩ := exists_segment ht ha
  obtain ⟨g, rfl⟩ := BraidGroup.mk_surjective m β
  obtain ⟨γ, q, hγ, hq, H⟩ := exists_isCentredLoop_homotopic (by exact_mod_cast h0) ha
    ((seg.trans (wordLoop g.toWord)).trans seg.symm)
  exact ⟨γ, hγ, _, q, seg, g.toWord, hq.isTraceOf hγ.1.continuous.continuousOn,
    hs.isTraceOf (by fun_prop), by rw [FreeGroup.mk_toWord], H⟩

/-- Every centred loop at increasing real points represents exactly one braid. -/
theorem existsUnique_isBraidLoop (ht : StrictMono t)
    (hγ : IsCentredLoop (fun k => (t k : ℂ)) γ) : ∃! β, IsBraidLoop t β γ := by
  have ha := isConfigurationOf_real ht
  obtain ⟨seg, hs⟩ := exists_segment ht ha
  obtain ⟨p, hp⟩ := exists_hasTrace_loop hγ ha
  obtain ⟨w, hw⟩ := exists_homotopic_wordLoop (seg.symm.trans (p.trans seg))
  refine ⟨_, (isBraidLoop_iff hγ hp hs w).2 hw, fun β hβ => ?_⟩
  obtain ⟨g, rfl⟩ := BraidGroup.mk_surjective m β
  rw [← FreeGroup.mk_toWord (x := g), isBraidLoop_iff hγ hp hs] at hβ
  rw [← FreeGroup.mk_toWord (x := g)]
  exact homotopic_wordLoop_iff.1 (hβ.symm.trans hw)

/-- Loops of one braid have homotopic traces. -/
theorem homotopic_of_isBraidLoop (ht : StrictMono t) (h : IsBraidLoop t β γ)
    (h' : IsBraidLoop t β γ') {p p' : Path a a} (hp : HasTrace γ p) (hp' : HasTrace γ' p') :
    p.Homotopic p' := by
  have ha : IsConfigurationOf (fun k => (t k : ℂ)) a := by
    have := hp 0
    rwa [p.source, Icc.coe_zero, h.1.2.1] at this
  obtain ⟨seg, hs⟩ := exists_segment ht ha
  obtain ⟨g, rfl⟩ := BraidGroup.mk_surjective m β
  rw [← FreeGroup.mk_toWord (x := g)] at h h'
  have H := (isBraidLoop_iff h.1 hp hs _).1 h
  have H' := (isBraidLoop_iff h'.1 hp' hs _).1 h'
  exact ((homotopic_conj_iff _ _ _).2 H).trans ((homotopic_conj_iff _ _ _).2 H').symm

/-- The loop of a product of braids runs the right factor first. -/
theorem homotopic_trans_of_isBraidLoop (ht : StrictMono t) {γ'' : ℝ → Fin m → ℂ}
    (h : IsBraidLoop t β γ) (h' : IsBraidLoop t β' γ') (h'' : IsBraidLoop t (β * β') γ'')
    {p p' p'' : Path a a} (hp : HasTrace γ p) (hp' : HasTrace γ' p') (hp'' : HasTrace γ'' p'') :
    p''.Homotopic (p'.trans p) := by
  have ha : IsConfigurationOf (fun k => (t k : ℂ)) a := by
    have := hp 0
    rwa [p.source, Icc.coe_zero, h.1.2.1] at this
  obtain ⟨seg, hs⟩ := exists_segment ht ha
  obtain ⟨g, rfl⟩ := BraidGroup.mk_surjective m β
  obtain ⟨g', rfl⟩ := BraidGroup.mk_surjective m β'
  rw [← FreeGroup.mk_toWord (x := g)] at h h''
  rw [← FreeGroup.mk_toWord (x := g')] at h' h''
  rw [← map_mul, FreeGroup.mul_mk] at h''
  have H := (isBraidLoop_iff h.1 hp hs _).1 h
  have H' := (isBraidLoop_iff h'.1 hp' hs _).1 h'
  have H'' := (isBraidLoop_iff h''.1 hp'' hs _).1 h''
  refine ((homotopic_conj_iff _ _ _).2 (H''.trans ((homotopic_wordLoop_append _ _).trans
    (H'.symm.hcomp H.symm)))).trans
      ((homotopic_conj_iff _ _ _).2 (homotopic_conj_trans seg p' p)).symm

end Braids

end SeidelSmith
