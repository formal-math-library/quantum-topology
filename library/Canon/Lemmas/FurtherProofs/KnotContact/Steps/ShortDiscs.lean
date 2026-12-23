/-
Short discs of sequences of data that converge.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.NearCobordisms
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.ShortStrips

/-!
# Short discs

Let knots, points and structures converge, and with them their chords.  The discs that the
differential counts then go from a chord to chords with shorter limits, but for strips between two
chords with one limit, which are near the cylinder over it.  If this limit is nondegenerate, such a
strip has dimension zero.

## Main results

* `KnotContact.StructureTendsto.exists_isNearTrivial`: structures that converge, as cobordisms.
* `KnotContact.ChordsTendsto.eventually_short`: **short discs.**
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

open Compactness (relDist isOpen_punctured)

variable {K : ℕ → SpaceKnot} {K₀ : SpaceKnot} {p : ℕ → Space} {p₀ : Space}
  {J : ℕ → Phase → Phase →L[ℝ] Phase} {J₀ : Phase → Phase →L[ℝ] Phase} {R : ℝ}

/-- Cylindrical structures that converge are cobordisms near the trivial one. -/
theorem StructureTendsto.exists_isNearTrivial (h : StructureTendsto R J J₀)
    (hJ : ∀ n, IsCylindrical (J n)) (hJ₀ : IsAdmissible J₀) :
    ∃ (R' : ℝ) (C : ∀ n, Cobordism (K n) (p n) (J n) (K n) (p n) (J n)), IsNearTrivial C R' J₀ ∧
      ∀ n, (C n).map = Diffeomorph.refl 𝓘(ℝ, Space) Space ∞ ∧ (C n).acs = J n := by
  obtain ⟨R₀, hR₀⟩ := hJ₀.2
  have hfar : ∀ n, ∀ x : Phase, x.2 ≠ 0 → max R R₀ ≤ ‖x.1‖ → ∀ v : Phase,
      J n x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1)) := fun n x hx hxR v => by
    rw [h.far n x hx ((le_max_left _ _).trans hxR)]
    exact hR₀ x hx ((le_max_right _ _).trans hxR) v
  let C : ∀ n, Cobordism (K n) (p n) (J n) (K n) (p n) (J n) := fun n =>
    { Cobordism.refl (hJ n) ⟨_, hfar n⟩ with
      ratio := 4
      lift_lt := fun x hx =>
        ((Cobordism.refl (K := K n) (p := p n) (hJ n) ⟨_, hfar n⟩).lift_lt x hx).trans
          (by norm_num [Cobordism.refl])
      upper := fun x hx => by
        change J n x = pullBack (cotangentLift id) (J n) x
        rw [cotangentLift_id, pullBack_id] }
  refine ⟨max R R₀, C, ⟨(IsSmoothLimit.const isOpen_univ contDiff_id.contDiffOn).tendsto,
    fun s hs => h.tendstoSmoothlyOn.congr isOpen_punctured fun n x hx => ?_, fun _ _ _ _ => rfl,
    fun n x _ => ?_, fun _ => rfl, fun n x hx hxR => ⟨rfl, hfar n x hx hxR⟩⟩, fun n => ⟨rfl, rfl⟩⟩
  · beta_reduce
    change _ = ContinuousLinearMap.comp _ ((J n (scaleFibre (s n) x)).comp _)
    rw [(hJ n).comp_fibreScaling (hs n) hx]
    refine ContinuousLinearMap.ext fun v => ?_
    simp [Compactness.fibreScaling_apply, scaleFibre, smul_smul, (hs n).ne']
  · change J n x = pullBack (cotangentLift id) (J n) x
    rw [cotangentLift_id, pullBack_id]

/-- A disc that the differential counts is one of the trivial cobordism. -/
theorem LinkDisc.isDisc_cobordism {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
    (D : LinkDisc K p J) (hD : D.IsDifferentialShape) {C : Cobordism K p J K p J}
    (hC : C.map = Diffeomorph.refl 𝓘(ℝ, Space) Space ∞) (hCJ : C.acs = J) :
    IsDisc (conormalCone K ∪ fibreCone p) C.acs D.puncture D.toFun (C.upperCylinder D.top false)
      fun i => C.endCylinder (.inl (D.chord i)) := by
  have h1 : C.upperCylinder D.top false = D.top.cylinder false := by
    funext w
    change cotangentLift C.map.symm _ = _
    rw [hC]
    change cotangentLift id _ = _
    rw [cotangentLift_id, id]
  have h2 := D.isDisc
  rw [h1, hCJ]
  convert h2 using 2 with i
  rw [hD]
  rfl

/-- **Short discs.**  For data that converge, with chords that do so by name, a disc that the
differential counts either goes from one chord to chords with shorter limits, or it is a strip
between two chords with one limit, near the cylinder over it. -/
theorem ChordsTendsto.eventually_short {X : Type*} [Finite X] {c : X → LinkChord K₀ p₀}
    {e : ∀ n, X ≃ LinkChord (K n) (p n)} (he : ChordsTendsto c e) (hK : KnotTendsto K K₀)
    (hp : Tendsto p atTop (𝓝 p₀)) (h₀ : ∀ s, K₀ 0 s ≠ p₀) (hfin : Finite (LinkChord K₀ p₀))
    (hJ : ∀ n, IsCylindrical (J n)) (hJ₀ : IsAdmissible J₀) (h : StructureTendsto R J J₀) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ D : LinkDisc (K n) (p n) (J n), D.IsDifferentialShape →
      (∀ i, (c ((e n).symm (D.chord i))).length < (c ((e n).symm D.top)).length) ∨
        D.arity = 1 ∧ ∃ b, c ((e n).symm D.top) = b ∧ (∀ i, c ((e n).symm (D.chord i)) = b) ∧
          (b.IsNondegenerate → D.dimension = 0) ∧
          ∀ z ∈ puncturedHalf D.puncture, ∃ t ∈ Icc 0 b.length, ∃ s : ℝ, 0 < s ∧
            relDist (D.toFun z) (scaleFibre s (reebFlow t b.start)) < η := by
  -- finitely many chords are separated
  obtain ⟨ε, hε, hsep⟩ : ∃ ε > 0, ∀ a b : LinkChord K₀ p₀, ‖a.start - b.start‖ < ε →
      |a.length - b.length| < ε → a = b := by
    have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ a b : LinkChord K₀ p₀, ‖a.start - b.start‖ < ε →
        |a.length - b.length| < ε → a = b := by
      refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
      by_cases hab : a = b
      · exact .of_forall fun _ _ _ => hab
      · have h2 : 0 < max ‖a.start - b.start‖ |a.length - b.length| := by
          rw [lt_max_iff, norm_pos_iff, abs_pos, sub_ne_zero, sub_ne_zero]
          by_contra! h3
          exact hab (LinkChord.ext h3.1 h3.2)
        filter_upwards [Ioo_mem_nhdsGT h2] with ε hε h3 h4
        exact absurd hε.2 (not_lt.2 (max_lt h3 h4).le)
    exact (h1.and self_mem_nhdsWithin).exists.imp fun ε hε => ⟨hε.2, hε.1⟩
  obtain ⟨R', C, hC, hCm⟩ := h.exists_isNearTrivial (K := K) (p := p) hJ hJ₀
  obtain ⟨δ, hδ, hstrip⟩ := hC.exists_eventually_strip hK hK hp hp h₀ hfin hJ hJ hJ₀.1
    (lt_min hη (half_pos hε))
  have hst : ∀ᶠ n in atTop, ∀ a, ‖(e n a).start - (c a).start‖ < ε / 2 :=
    eventually_all.2 fun a => by
      simpa [dist_eq_norm] using Metric.tendsto_nhds.1 (he.start a) _ (half_pos hε)
  have hlen : ∀ᶠ n in atTop, ∀ a, |(e n a).length - (c a).length| < min (ε / 2) (δ / 2) :=
    eventually_all.2 fun a => by
      simpa [Real.dist_eq] using
        Metric.tendsto_nhds.1 (he.length a) _ (lt_min (half_pos hε) (half_pos hδ))
  filter_upwards [hstrip, hst, hlen] with n hn hst hlen D hD
  refine or_iff_not_imp_left.2 fun hnot => ?_
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  have hnear : ∀ (x : LinkChord (K n) (p n)) (b : LinkChord K₀ p₀), ‖x.start - b.start‖ < ε / 2 →
      |x.length - b.length| < ε / 2 → c ((e n).symm x) = b := fun x b h1 h2 => by
    have h3 := hst ((e n).symm x)
    have h4 := (hlen ((e n).symm x)).trans_le (min_le_left _ _)
    rw [Equiv.apply_symm_apply] at h3 h4
    refine hsep _ _ ?_ ?_
    · rw [norm_sub_rev] at h3
      linarith [norm_sub_le_norm_sub_add_norm_sub (c ((e n).symm x)).start x.start b.start]
    · rw [abs_sub_comm] at h4
      linarith [abs_sub_le (c ((e n).symm x)).length x.length b.length]
  have h1 := (abs_lt.1 (hlen ((e n).symm D.top))).2
  have h2 := (abs_lt.1 (hlen ((e n).symm (D.chord i)))).1
  rw [Equiv.apply_symm_apply] at h1 h2
  have h3 := min_le_right (ε / 2) (δ / 2)
  obtain ⟨har, b, hb1, hb2, hb3, hb4, hb5⟩ := hn ⟨D.arity, D.puncture, D.toFun, D.top,
    fun i => .inl (D.chord i), D.isDisc_cobordism hD (hCm n).1 (hCm n).2⟩ D.chord (fun _ => rfl) i
      (by dsimp only; linarith)
  dsimp only at har hb1 hb2 hb5
  have h4 := min_le_right η (ε / 2)
  have h5 : ∀ j, D.chord j = D.chord i := fun j => congrArg _ (Fin.ext (by omega))
  have h6 := hnear D.top b (hb1.trans_le h4) (hb2.trans_le h4)
  have h7 := hnear (D.chord i) b (hb3.trans_le h4) (hb4.trans_le h4)
  refine ⟨har, b, h6, fun j => by rw [h5, h7], fun hnd => ?_, fun z hz => ?_⟩
  · have h8 := he.degree_eq n ((e n).symm D.top) (by rwa [h6])
    have h9 := he.degree_eq n ((e n).symm (D.chord i)) (by rwa [h7])
    rw [Equiv.apply_symm_apply] at h8 h9
    simp [LinkDisc.dimension, hD _, h5, har, h8, h9, h6, h7]
  · obtain ⟨s, hs, t, ht, hst⟩ := hb5 z hz
    exact ⟨t, ht, s, hs, hst.trans_le (min_le_left _ _)⟩

end KnotContact
