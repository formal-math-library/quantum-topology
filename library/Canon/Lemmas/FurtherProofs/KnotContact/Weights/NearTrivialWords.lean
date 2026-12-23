/-
The chords of discs of cobordisms near the trivial one.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CobordismDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CurveEnergy
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscOfEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LinkChords
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.PulledBackDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.LimitCylinders
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.LimitTargets
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.NearbyChords
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.ClusterWords

/-!
# Chords of discs of cobordisms near the trivial one

Cobordisms tend to the trivial one of data with nondegenerate chords.  Then the chords at the
punctures of their discs are, for large indices, the letters of a building of discs for the limit.

## Main results

* `KnotContact.IsNearTrivial.eventually_isBuildingWord`
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

open Compactness

/-- A subsequence of converging cylinders. -/
theorem Compactness.TendstoCylinder.comp {ι : Type*} {ι' : ℕ → Type*} {V' : ∀ n, Cylinders (ι' n)}
    {i' : ∀ n, ι' n} {V : Cylinders ι} {i : ι} (h : TendstoCylinder V' i' V i) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) : TendstoCylinder (fun n => V' (ψ n)) (fun n => i' (ψ n)) V i where
  near Λ hΛ η hη := (h.near Λ hΛ η hη).imp fun _ h => ⟨h.1, hψ.tendsto_atTop.eventually h.2⟩
  action := h.action.comp hψ.tendsto_atTop

variable {K K' : ℕ → SpaceKnot} {K₀ : SpaceKnot} {p p' : ℕ → Space} {p₀ : Space}
  {J J' : ℕ → Phase → Phase →L[ℝ] Phase} {J₀ : Phase → Phase →L[ℝ] Phase}
  {C : ∀ n, Cobordism (K n) (p n) (J n) (K' n) (p' n) (J' n)} {R : ℝ}
  {φ : ℕ → Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space} {f : ℕ → Phase → ℝ} {κ : ℕ → ℝ}
  {𝒯 : Set Target} {c₀ : LinkChord K₀ p₀}

/-- On the cone of the limit the discs of cobordisms near the trivial one have cylinders at their
ends. -/
theorem IsLimitFamily.hasCylinderEnds (hC : IsLimitFamily C K₀ p₀ J₀ φ f κ 𝒯) {n : ℕ}
    (hJ : IsCylindrical (J n)) (hJ' : IsCylindrical (J' n))
    (hn : HasMorseLinkChords (K n) (p n)) (hn' : HasMorseLinkChords (K' n) (p' n))
    {m : ℕ} {x : Fin m → ℝ} {u : ℂ → Phase} {c : LinkChord (K' n) (p' n)}
    {b : Fin m → LinkChord (K n) (p n)}
    (hu : IsDisc (conormalCone (K n) ∪ fibreCone (p n)) (C n).acs x u ((C n).upperCylinder c false)
      fun i => (b i).cylinder false)
    (hR : IsBoundedCurve (limitTarget C φ f n) (conormalCone K₀ ∪ fibreCone p₀) R upperHalf
        {z | ∀ i, z ≠ x i} fun z => cotangentLift (φ n).symm (u z)) :
    ∃ e : ℝ → _, (∀ i, e (x i) = .inl (.ofLinkChord (b i), false)) ∧
      HasCylinderEnds (limitTarget C φ f n) (conormalCone K₀ ∪ fibreCone p₀) R
        ((cobordismCylinders (C n) (κ n)).pullBack (φ n).symm 1) (Finset.univ.image x)
        (.inr (.ofLinkChord c, false)) e fun z => cotangentLift (φ n).symm (u z) := by
  obtain ⟨Rφ, hRφ⟩ := hC.far
  obtain ⟨A₀, A₁, hf⟩ := hC.isTwoEnded n
  obtain ⟨R₀, hR₀⟩ := exists_isDisc_iff_isEndDisc (C n) hJ hJ' hn hn' hf
  obtain ⟨-, Z, e, hZ, he, hw⟩ := (hR₀ (max R₀ Rφ) (le_max_left _ _) x u c (fun i => .inl (b i))
    hu.strictMono).1 hu
  obtain rfl : Z = Finset.univ.image x := Finset.coe_injective (hZ.symm.trans (by simp))
  have hL : cotangentLift (φ n) ⁻¹' (conormalCone (K n) ∪ fibreCone (p n)) =
      conormalCone K₀ ∪ fibreCone p₀ := by
    rw [preimage_union, preimage_cotangentLift_conormalCone _ (hC.map_knot n),
      preimage_cotangentLift_fibreCone _ (hC.map_point n)]
  have h1 := (hasCylinderEnds_pullBack_iff (φ n) (κ := 1) (R := max R₀ Rφ) one_ne_zero
    (fun q => by
      rw [← norm_symm_le_iff (φ := φ n) fun q hq => hRφ n q ((le_max_right _ _).trans hq.le),
        (φ n).symm_apply_apply])
    (w := fun z => cotangentLift (φ n).symm (u z))).2 (by
      simpa only [Function.comp_def, cotangentLift_apply_symm] using hw)
  rw [hL] at h1
  exact ⟨e, he, { h1 with norm_le := fun z hz => hR.norm_le z (by simpa using hz) }⟩

/-- A disc of the setting of a cylindrical structure whose ends have positive actions is a disc over
chords of the link. -/
theorem Compactness.HasCylinderEnds.isDisc_cylinder {T : Target} {Z : Finset ℝ}
    {c : Chord (conormalCone K₀ ∪ fibreCone p₀) × Bool}
    {e : ℝ → Chord (conormalCone K₀ ∪ fibreCone p₀) × Bool} {w : ℂ → Phase}
    (hw : HasCylinderEnds T (conormalCone K₀ ∪ fibreCone p₀) R (chordCylinders _) Z c e w)
    (hJ₀ : IsCylindrical J₀) (hnd : HasMorseLinkChords K₀ p₀)
    (hT : T ∈ cylindricalTargets J₀) (hc : 0 < (chordCylinders _).action c)
    (he : ∀ a ∈ Z, 0 < (chordCylinders _).action (e a)) :
    IsDisc (conormalCone K₀ ∪ fibreCone p₀) J₀ (Z.orderEmbOfFin rfl) w
      ((Chord.linkEquiv.symm c.1).cylinder false)
      fun i => (Chord.linkEquiv.symm (e (Z.orderEmbOfFin rfl i)).1).cylinder false := by
  have h (i : Chord (conormalCone K₀ ∪ fibreCone p₀) × Bool)
      (hi : 0 < (chordCylinders _).action i) :
      stripCylinder i = (Chord.linkEquiv.symm i.1).cylinder false := by
    obtain ⟨i, _ | _⟩ := i
    · rfl
    · exact absurd hi (neg_neg_of_pos i.length_pos).not_gt
  simp only [← h c hc, ← h _ (he _ (Z.orderEmbOfFin_mem rfl _))]
  exact HasCylinderEnds.isDisc hJ₀ (isLagrangianCone_union hnd.notMem)
    (Chord.isNondegenerate_union hnd) hT (Z.orderEmbOfFin rfl).strictMono
    (by rwa [Finset.image_orderEmbOfFin_univ])

/-- If chords converge and, again and again, are those of a disc, their limits are those of a
building. -/
theorem IsLimitFamily.isBuildingWord (hC : IsLimitFamily C K₀ p₀ J₀ φ f κ 𝒯)
    (h : IsNearTrivial C R J₀) (hJ : ∀ n, IsCylindrical (J n)) (hJ' : ∀ n, IsCylindrical (J' n))
    (hJ₀ : IsCylindrical J₀) (hnd : HasMorseLinkChords K₀ p₀)
    (hn : ∀ᶠ n in atTop, HasMorseLinkChords (K n) (p n) ∧
      HasMorseLinkChords (K' n) (p' n))
    {c : ∀ n, LinkChord (K' n) (p' n)} (hc : Tendsto (fun n => (c n).start) atTop (𝓝 c₀.start))
    (hc' : Tendsto (fun n => (c n).length) atTop (𝓝 c₀.length)) {m : ℕ}
    {b₀ : Fin m → LinkChord K₀ p₀} {b : ∀ n, Fin m → LinkChord (K n) (p n)}
    (hb : ∀ i, Tendsto (fun n => (b n i).start) atTop (𝓝 (b₀ i).start))
    (hb' : ∀ i, Tendsto (fun n => (b n i).length) atTop (𝓝 (b₀ i).length))
    (hu : ∃ᶠ n in atTop, ∃ (x : Fin m → ℝ) (u : ℂ → Phase),
      IsDisc (conormalCone (K n) ∪ fibreCone (p n)) (C n).acs x u ((C n).upperCylinder (c n) false)
        fun i => (b n i).cylinder false) :
    IsBuildingWord 1 FreeMonoid.of (fun c k b _ => ∃ (x : Fin k → ℝ) (u : ℂ → Phase),
      IsDisc (conormalCone K₀ ∪ fibreCone p₀) J₀ x u (c.cylinder false)
        fun i => (b i).cylinder false) c₀ (FreeMonoid.ofList (List.ofFn b₀)) := by
  obtain ⟨ψ, hψ, hu⟩ := extraction_of_frequently_atTop (hu.and_eventually hn)
  choose hu hn using hu
  choose x u hu using hu
  obtain ⟨R₁, hR₁⟩ := h.exists_isBoundedCurve hC
  obtain ⟨R₂, hR₂⟩ := exists_norm_fst_le K₀ p₀
  have hL := isLagrangianCone_union hnd.notMem
  have hset := isSetting_cylindricalTargets hJ₀ hL
    (fun x hx => (hR₂ x hx).trans (le_max_right R₁ R₂)) (finite_chord_union hnd)
    (Chord.isNondegenerate_union hnd)
  have hlim := hset.isLimitSetting_of_tendsto hC.isFamily hC.mem
    (T₀ := ⟨J₀, fun x => ‖x.2‖⁻¹⟩) (fun S hS => hS) hC.tendsto
  choose e he hends using fun n => hC.hasCylinderEnds (hJ (ψ n)) (hJ' (ψ n)) (hn n).1 (hn n).2
    (R := max R₁ R₂) (hu n) (by
      have h1 := hR₁ (ψ n) ⟨m, x n, u n, c (ψ n), fun i => .inl (b (ψ n) i), hu n⟩
      exact { h1 with norm_le := fun z hz => (h1.norm_le z hz).trans (le_max_left _ _) })
  obtain ⟨ρ, r, hcl, -⟩ := IsCluster.of_tendstoCylinder (fun n => hC.mem (ψ n))
    (fun n => (hu n).strictMono) ((hC.tendstoCylinder_inr h hc hc').comp hψ)
    (e := fun i => (.ofLinkChord (b₀ i), false)) (fun i => by
      simpa only [he] using (hC.tendstoCylinder_inl (hb i) (hb' i)).comp hψ) hends
    (N := fun n => n + 1) fun _ => le_rfl
  rw [List.ofFn_eq_map]
  refine hcl.isBuildingWord (g := fun i => Chord.linkEquiv.symm i.1) ?_ (hlim.comp hψ)
    (.of_forall fun n => (hu n).strictMono) c₀.length_pos (fun i => (b₀ i).length_pos)
    (List.pairwise_lt_finRange m) List.mem_finRange
  exact fun T hT Z c e w hw hc he => ⟨0, _, w, hw.isDisc_cylinder hJ₀ hnd hT hc he⟩

/-- The letters of a disc are together at most as long as the chord at infinity times the factor of
the upper end. -/
theorem IsLimitFamily.sum_length_le (hC : IsLimitFamily C K₀ p₀ J₀ φ f κ 𝒯)
    (h : IsNearTrivial C R J₀) (hnd : HasMorseLinkChords K₀ p₀) {n : ℕ}
    (hJ : IsCylindrical (J n)) (hJ' : IsCylindrical (J' n))
    (hn : HasMorseLinkChords (K n) (p n)) (hn' : HasMorseLinkChords (K' n) (p' n))
    (D : (C n).Disc) {b : Fin D.arity → LinkChord (K n) (p n)} (hb : ∀ i, D.chord i = .inl (b i)) :
    ∑ i, (b i).length ≤ κ n * D.top.length := by
  obtain ⟨R', hR'⟩ := h.exists_isBoundedCurve hC
  have hD := D.isDisc
  simp only [hb] at hD
  obtain ⟨e, he, hw⟩ := hC.hasCylinderEnds hJ hJ' hn hn' hD (hR' n D)
  have h1 := (hC.isFamily.energy_eq_of_tendsto (isLagrangianCone_union hnd.notMem) (hC.mem n)
    D.isDisc.strictMono.injective (hR' n D).toIsCurve hw.top_action fun i =>
      hw.ends_action _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).1
  simpa [he, Cylinders.pullBack, cobordismCylinders, Cylinders.sum, chordCylinders,
    Chord.ofLinkChord] using h1

/-- **Discs of cobordisms near the trivial one have the chords of buildings.** -/
theorem IsNearTrivial.eventually_isBuildingWord (h : IsNearTrivial C R J₀) (hK : KnotTendsto K K₀)
    (hK' : KnotTendsto K' K₀) (hp : Tendsto p atTop (𝓝 p₀)) (hp' : Tendsto p' atTop (𝓝 p₀))
    (hJ : ∀ n, IsCylindrical (J n)) (hJ' : ∀ n, IsCylindrical (J' n)) (hJ₀ : IsCylindrical J₀)
    (hnd : HasMorseLinkChords K₀ p₀) {X X' : Type*} [Finite X] [Finite X']
    {a : X → LinkChord K₀ p₀} {a' : X' → LinkChord K₀ p₀} {e : ∀ n, X ≃ LinkChord (K n) (p n)}
    {e' : ∀ n, X' ≃ LinkChord (K' n) (p' n)} (he : ChordsTendsto a e) (he' : ChordsTendsto a' e') :
    ∀ᶠ n in atTop, ∀ (D : (C n).Disc) (c : X') (b : Fin D.arity → X), D.top = e' n c →
      (∀ i, D.chord i = .inl (e n (b i))) →
        IsBuildingWord 1 FreeMonoid.of (fun c k b _ => ∃ (x : Fin k → ℝ) (u : ℂ → Phase),
          IsDisc (conormalCone K₀ ∪ fibreCone p₀) J₀ x u (c.cylinder false)
            fun i => (b i).cylinder false) (a' c)
              (FreeMonoid.ofList (List.ofFn fun i => a (b i))) := by
  obtain ⟨N, φ, f, κ, 𝒯, hC⟩ := h.exists_isLimitFamily hK hp hnd.notMem hJ hJ' hJ₀
  have hN := tendsto_add_atTop_nat N
  have hn : ∀ᶠ n in atTop, HasMorseLinkChords (K (n + N)) (p (n + N)) ∧
      HasMorseLinkChords (K' (n + N)) (p' (n + N)) :=
    hN.eventually (((hnd.eventually_exists_equiv hK hp one_pos).mono fun n h => h.1).and
      ((hnd.eventually_exists_equiv hK' hp' one_pos).mono fun n h => h.1))
  -- the number of letters is bounded
  obtain ⟨ℓ, hℓ, hℓ0⟩ : ∃ ℓ : ℝ, (∀ x, ℓ < (a x).length) ∧ 0 < ℓ :=
    ((eventually_all.2 fun x => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (a x).length_pos)).and
      (self_mem_nhdsWithin (s := Ioi 0))).exists
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x, (a' x).length < M :=
    (eventually_all.2 fun x => eventually_gt_atTop (a' x).length).exists
  rw [← map_add_atTop_eq_nat N, eventually_map]
  have key : ∀ m ∈ Finset.range (⌊M / ℓ⌋₊ + 1), ∀ᶠ n in atTop, ∀ (b : Fin m → X) (c : X'),
      (∃ (x : Fin m → ℝ) (u : ℂ → Phase), IsDisc (conormalCone (K (n + N)) ∪ fibreCone (p (n + N)))
        (C (n + N)).acs x u ((C (n + N)).upperCylinder (e' (n + N) c) false)
          fun i => (e (n + N) (b i)).cylinder false) →
        IsBuildingWord 1 FreeMonoid.of (fun c k b _ => ∃ (x : Fin k → ℝ) (u : ℂ → Phase),
          IsDisc (conormalCone K₀ ∪ fibreCone p₀) J₀ x u (c.cylinder false)
            fun i => (b i).cylinder false) (a' c)
              (FreeMonoid.ofList (List.ofFn fun i => a (b i))) :=
    fun m _ => eventually_all.2 fun b => eventually_all.2 fun c => by
      by_contra hcon
      obtain ⟨n, hn'⟩ := (not_eventually.1 hcon).exists
      refine hn' fun _ => hC.isBuildingWord (h.comp_add N) (fun n => hJ _) (fun n => hJ' _) hJ₀ hnd
        hn ((he'.start c).comp hN) ((he'.length c).comp hN) (fun i => (he.start (b i)).comp hN)
        (fun i => (he.length (b i)).comp hN) ((not_eventually.1 hcon).mono fun n hn => ?_)
      by_contra hcon'
      exact hn fun h => absurd h hcon'
  filter_upwards [(Filter.eventually_all_finset _).2 key, hn,
    eventually_all.2 fun x => ((he.length x).comp hN).eventually_const_lt (hℓ x),
    eventually_all.2 fun x => (hC.tendsto_factor.mul ((he'.length x).comp hN)).eventually_lt_const
      ((one_mul _).trans_lt (hM x))] with n key hn h1 h2 D c b hc hb
  have hD := D.isDisc
  simp only [hc, hb] at hD
  refine key D.arity (Finset.mem_range_succ_iff.2 (Nat.le_floor ?_)) b c ⟨_, _, hD⟩
  have h3 := hC.sum_length_le (h.comp_add N) hnd (hJ _) (hJ' _) hn.1 hn.2 D hb
  have h4 := Finset.card_nsmul_le_sum Finset.univ (fun i => (e (n + N) (b i)).length) ℓ
    fun i _ => (h1 (b i)).le
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  rw [le_div_iff₀ hℓ0]
  rw [hc] at h3
  exact h4.trans (h3.trans (h2 c).le)

end KnotContact

end
