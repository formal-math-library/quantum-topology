/-
Inclusions that are onto on fundamental groupoids: smaller sets, meets and chosen ends.
-/
import Canon.Lemmas.FloerApplications.FibredDetection.InjectiveOnto
import Canon.Lemmas.FloerApplications.FibredDetection.Slide

/-!
# Meets of sets that are onto on fundamental groupoids

A path in the union of two open sets `A` and `M` that is homotopic to a path in each of them is
homotopic to a path in the meet.  Otherwise two copies of the universal cover of `A ∪ M` could be
crossed along `M`, over the sheets that paths of `A ∩ M` reach, without `A` noticing it.  So a set
`A` that is onto in `A ∪ M` meets `M` in a set that is onto in `M`, when `M` is injective on
fundamental groups, and in a set that is onto in `A ∪ M`, when `M` is onto there.

## Main results

* `FurtherTheorems.ZeroSurgery.isGroupoidOnto_of_isGroupoidEquiv`
* `FurtherTheorems.ZeroSurgery.isGroupoidOnto_of_ends`
* `FurtherTheorems.ZeroSurgery.exists_homotopicIn_inter`
* `FurtherTheorems.ZeroSurgery.isGroupoidOnto_inter_of_injective`
* `FurtherTheorems.ZeroSurgery.isGroupoidOnto_inter`
-/

open Set Topology unitInterval VanKampen FarFloer.FibredDetection

namespace FurtherTheorems.ZeroSurgery

/-- A set that is onto in `C` is onto in every set between that is an equivalence into `C`. -/
theorem isGroupoidOnto_of_isGroupoidEquiv {X : Type} [TopologicalSpace X] {A B C : Set X}
    (h : IsGroupoidOnto A C) (h' : IsGroupoidEquiv B C) (hAB : A ⊆ B) : IsGroupoidOnto A B where
  subset := hAB
  joined b hb := by
    obtain ⟨a, ha, η, hη⟩ := h.joined b (h'.subset hb)
    obtain ⟨ξ, hξ, -⟩ := h'.onto hb (hAB ha) η hη
    exact ⟨a, ha, ξ, hξ⟩
  onto ha ha' p hp := by
    obtain ⟨q, hq, hpq⟩ := h.onto ha ha' p fun t => h'.subset (hp t)
    exact ⟨q, hq, h'.homotopicIn hp (fun t => hAB (hq t)) hpq⟩

variable {X : Type*} [TopologicalSpace X] {A B M : Set X}

/-- A flow joins the ends of an orbit in every set that contains it. -/
theorem joinedIn_flow {Φ : ℝ → X → X} (hΦ : Continuous fun p : ℝ × X => Φ p.1 p.2)
    (h0 : ∀ x, Φ 0 x = x) {x : X} {r : ℝ} (hr : 0 ≤ r) (h : ∀ q ∈ Icc 0 r, Φ q x ∈ A) :
    JoinedIn A x (Φ r x) := by
  have := ((JoinedIn.of_segment_subset (segment_eq_Icc hr).le).map
    (f := fun q => Φ q x) (by fun_prop)).mono (image_subset_iff.2 h)
  rwa [h0] at this

/-- **Chosen ends.**  It is enough to move the paths into `A` whose ends lie in a set to which every
point of `A` is joined in `A`. -/
theorem isGroupoidOnto_of_ends {E : Set X} (hAB : A ⊆ B) (hE : ∀ x ∈ A, ∃ y ∈ E, JoinedIn A x y)
    (hj : ∀ x ∈ B, ∃ a ∈ A, JoinedIn B x a)
    (h : ∀ {x y : X}, x ∈ E → y ∈ E → ∀ p : Path x y, (∀ t, p t ∈ B) →
      ∃ q : Path x y, (∀ t, q t ∈ A) ∧ p.HomotopicIn B q) : IsGroupoidOnto A B where
  subset := hAB
  joined x hx := by
    obtain ⟨a, ha, η⟩ := hj x hx
    exact ⟨a, ha, η.somePath, η.somePath_mem⟩
  onto {a a'} ha ha' p hp := by
    obtain ⟨x, hx, η, hη⟩ := hE a ha
    obtain ⟨y, hy, ξ, hξ⟩ := hE a' ha'
    have hη' := fun t => hAB (hη t)
    have hξ' := fun t => hAB (hξ t)
    obtain ⟨q, hq, h1, h2, hpq⟩ := h hx hy (η.symm.trans (p.trans ξ))
      (Path.trans_mem (Path.symm_mem hη') (Path.trans_mem hp hξ'))
    refine ⟨η.trans (q.trans ξ.symm), Path.trans_mem hη (Path.trans_mem hq (Path.symm_mem hξ)), hp,
      Path.trans_mem hη' (Path.trans_mem h2 (Path.symm_mem hξ')), ?_⟩
    rw [Path.subtypeMk_trans _ _ (Path.symm_mem hη') (Path.trans_mem hp hξ'),
      Path.subtypeMk_trans p ξ hp hξ', Path.subtypeMk_symm η hη',
      ← Path.Homotopic.Quotient.eq] at hpq
    rw [Path.subtypeMk_trans η _ hη' (Path.trans_mem h2 (Path.symm_mem hξ')),
      Path.subtypeMk_trans q _ h2 (Path.symm_mem hξ'), Path.subtypeMk_symm ξ hξ',
      ← Path.Homotopic.Quotient.eq]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at hpq ⊢
    rw [← hpq]
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]

/-- **Paths in a meet.**  In a path connected union of two open sets a path with ends in both that
is homotopic to a path in each of them is homotopic to a path in the meet. -/
theorem exists_homotopicIn_inter (hA : IsOpen A) (hM : IsOpen M) (hX : IsPathConnected (A ∪ M))
    {a a' : X} (ha : a ∈ A ∩ M) {p r v : Path a a'} (hr : ∀ t, r t ∈ A)
    (hpr : p.HomotopicIn (A ∪ M) r) (hv : ∀ t, v t ∈ M) (hpv : p.HomotopicIn (A ∪ M) v) :
    ∃ q : Path a a', (∀ t, q t ∈ A ∩ M) ∧ p.HomotopicIn (A ∪ M) q := by
  classical
  -- the universal cocycle of the union
  let G := FundamentalGroup ↥(A ∪ M) ⟨a, .inl ha.1⟩
  obtain ⟨u, hu, hul⟩ := exists_isCocycleOn_of_hom hX (.inl ha.1) (MonoidHom.id G)
  have hAY : A ∩ M ⊆ A ∪ M := fun x hx => .inl hx.1
  have hsymm : ∀ {x y : X} (s : Path x y), (∀ t, s t ∈ A ∪ M) → u _ _ s.symm = (u _ _ s)⁻¹ :=
    fun s hs => eq_inv_of_mul_eq_one_left <| by
      rw [← hu.1 _ _ (Path.symm_mem hs) hs, (Path.HomotopicIn.symm_trans' hs).cocycle_eq hu]
      exact hu.refl (by simpa using hs 1)
  -- the sheets that paths of the meet reach
  let T : X → Set G := fun x => {g | ∃ r : Path x a, (∀ t, r t ∈ A ∩ M) ∧ u _ _ r = g}
  have hT : ∀ {x y : X} (s : Path x y), (∀ t, s t ∈ A ∩ M) → ∀ g ∈ T y, u _ _ s * g ∈ T x := by
    rintro x y s hs _ ⟨r, hr, rfl⟩
    exact ⟨s.trans r, Path.trans_mem hs hr, hu.1 _ _ (fun t => hAY (hs t)) fun t => hAY (hr t)⟩
  -- the two copies of the universal cover, crossed over these sheets
  let L : G → Equiv.Perm (G × Bool) := fun g => (Equiv.mulLeft g).prodShear fun _ => Equiv.refl _
  let θ : X → Equiv.Perm (G × Bool) := fun x =>
    (Equiv.refl G).prodShear fun g => if g ∈ T x then Equiv.swap true false else Equiv.refl _
  have hθ : ∀ {x y : X} (g : G), (θ x)⁻¹ * L g * θ y = L g ↔ ∀ g', g' ∈ T y ↔ g * g' ∈ T x := by
    intro x y g
    rw [mul_assoc, inv_mul_eq_iff_eq_mul, Equiv.ext_iff, Prod.forall]
    refine forall_congr' fun g' => ?_
    simp only [Equiv.Perm.mul_apply, L, θ, Equiv.prodShear_apply, Equiv.refl_apply,
      Equiv.coe_mulLeft, Prod.mk.injEq, true_and]
    by_cases h1 : g' ∈ T y <;> by_cases h2 : g * g' ∈ T x <;> simp [h1, h2]
  have hL : ∀ g g' : G, L (g * g') = L g * L g' := fun g g' => Equiv.ext fun z => by
    simp [L]
  have hΦ : IsCocycleOn (A ∪ M) fun x y p => L (u x y p) :=
    ⟨fun p q hp hq => (congrArg L (hu.1 p q hp hq)).trans (hL _ _),
      fun p q hp hq hpq => congrArg L (hu.2 p q hp hq hpq)⟩
  obtain ⟨Ψ, hΨ, hΨA, hΨM⟩ := exists_isCocycleOn_union_of_eq hA hM (hΦ.mono subset_union_left)
    ((hΦ.mono subset_union_right).gauge θ) fun p hpA hpM => ((hθ _).2 fun g => ⟨hT p
      (fun t => ⟨hpA t, hpM t⟩) g, fun hg => by
        have := hT p.symm (Path.symm_mem fun t => ⟨hpA t, hpM t⟩) _ hg
        rwa [hsymm p fun t => .inl (hpA t), inv_mul_cancel_left] at this⟩).symm
  have h1 := ((hpv.cocycle_eq hΨ).trans (hΨM v hv)).symm.trans
    ((hpr.cocycle_eq hΨ).trans (hΨA r hr))
  rw [← hpr.cocycle_eq hu, ← hpv.cocycle_eq hu] at h1
  obtain ⟨s, hs, hsp⟩ : (u _ _ p)⁻¹ ∈ T a' := by
    rw [(hθ _).1 h1]
    exact ⟨Path.refl a, fun _ => ha, by rw [mul_inv_cancel]; exact hu.refl (hAY ha)⟩
  obtain ⟨hpY, -, -⟩ := id hpr
  have hsY : ∀ t, s t ∈ A ∪ M := fun t => hAY (hs t)
  have hsY' := Path.symm_mem hsY
  have hnull : (p.trans s).HomotopicIn (A ∪ M) (Path.refl a) := by
    have h2 := hul (p.trans s) (Path.trans_mem hpY hsY)
    rw [hu.1 _ _ hpY hsY, hsp, mul_inv_cancel, MonoidHom.id_apply, eq_comm, inv_eq_one] at h2
    exact ⟨Path.trans_mem hpY hsY, fun _ => hAY ha, Path.Homotopic.Quotient.exact h2⟩
  exact ⟨s.symm, Path.symm_mem hs, (Path.HomotopicIn.trans_refl' hpY).symm.trans
    (((Path.HomotopicIn.refl hpY).hcomp (Path.HomotopicIn.trans_symm' hsY).symm).trans
      ((Path.HomotopicIn.assoc hpY hsY hsY').symm.trans
        ((hnull.hcomp (.refl hsY')).trans (Path.HomotopicIn.refl_trans' hsY'))))⟩

/-- **Meets.**  Let an open set `A` be onto in the path connected union `A ∪ M` with an open set `M`
that is injective on fundamental groups, and let every point of `M` be joined in `M` to `A`.  Then
`A ∩ M` is onto in `M`. -/
theorem isGroupoidOnto_inter_of_injective (hA : IsOpen A) (hM : IsOpen M)
    (hX : IsPathConnected (A ∪ M)) (h : IsGroupoidOnto A (A ∪ M))
    (hinj : ∀ x : M, Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion (subset_union_right : M ⊆ A ∪ M)) x))
    (hj : ∀ x ∈ M, ∃ a ∈ A ∩ M, ∃ η : Path x a, ∀ t, η t ∈ M) : IsGroupoidOnto (A ∩ M) M where
  subset := inter_subset_right
  joined := hj
  onto {a a'} ha ha' p hp := by
    have hpY : ∀ t, p t ∈ A ∪ M := fun t => .inr (hp t)
    obtain ⟨r, hr, hpr⟩ := h.onto ha.1 ha'.1 p hpY
    obtain ⟨q, hq, hpq⟩ := exists_homotopicIn_inter hA hM hX ha hr hpr hp (.refl hpY)
    exact ⟨q, hq, homotopicIn_of_injective_map subset_union_right hinj hp (fun t => (hq t).2) hpq⟩

/-- Two open sets that are both onto in their path connected union meet in a set that is onto
there. -/
theorem isGroupoidOnto_inter (hA : IsOpen A) (hM : IsOpen M) (hX : IsPathConnected (A ∪ M))
    (h : IsGroupoidOnto A (A ∪ M)) (h' : IsGroupoidOnto M (A ∪ M)) :
    IsGroupoidOnto (A ∩ M) (A ∪ M) where
  subset := fun x hx => .inl hx.1
  joined x hx := by
    obtain ⟨a, ha, p, hp⟩ := h.joined x hx
    obtain ⟨b, hb, q, hq⟩ := h'.joined a (.inl ha)
    obtain ⟨t, -, ht⟩ := isPreconnected_univ (q ⁻¹' A) (q ⁻¹' M) (hA.preimage q.continuous)
      (hM.preimage q.continuous) (fun t _ => hq t) ⟨0, trivial, by simpa using ha⟩
      ⟨1, trivial, by simpa using hb⟩
    exact ⟨q t, ht, p.trans ((q.subpath 0 t).cast q.source.symm rfl),
      Path.trans_mem hp fun s => hq _⟩
  onto {a a'} ha ha' p hp := by
    obtain ⟨r, hr, hpr⟩ := h.onto ha.1 ha'.1 p hp
    obtain ⟨v, hv, hpv⟩ := h'.onto ha.2 ha'.2 p hp
    exact exists_homotopicIn_inter hA hM hX ha hr hpr hv hpv

end FurtherTheorems.ZeroSurgery
