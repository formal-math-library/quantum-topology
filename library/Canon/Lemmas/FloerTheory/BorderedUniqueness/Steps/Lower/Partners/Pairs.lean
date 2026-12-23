/-
The generators of a band sum: the old ones and pairs with a point on the copy.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.Generators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Partners.Strands

/-!
# The pairs of a band sum

The slid circle of a band sum meets the fixed curves in the crossings of the old circle and in
copies of those of the kept one.  So the generators with the band sum are those with the cores
and pairs: two crossings on the kept circle, one replaced by its copy, the first of a pair at the
one of greater angle.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.IsBandSum.exists_pairs`: the generators.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerAnalysis.HS
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {K : Set S} {G : Fin d → ℝ × ℝ → S} {s j : Fin d} {ψ : ℝ × ℝ → S} {u₀ w₀ δ ε η : ℝ}
  {a b b' c : Fin d → Circle → S} {T : S → S} {U : S → Set S}

open scoped Classical in
/-- **The generators of a band sum.**  They are those with the cores and pairs; both ends of a
pair have at every place the position or its copy. -/
theorem IsBandSum.exists_pairs (hc : IsBandSum G s j ψ u₀ w₀ ε η c)
    (h : IsBandPath G (circleSet a) s j ψ u₀ w₀ δ) (hG : Isotopy.IsBandFamily K G)
    (hε : ε ≤ δ) (hη : η ≤ δ) (hb : ∀ k, range (b k) = range fun u => G k (u, 0))
    (hb'c : IsCurveFamily b') (hb' : ∀ k u, b' k (Circle.exp u) = G k (u, η))
    (ha : IsCurveFamily a) (hbf : IsCurveFamily b) (hcf : IsCurveFamily c)
    (hab : Crosses a b) (hT : BijOn T (circleSet a ∩ circleSet b) (circleSet a ∩ circleSet b'))
    (hTidx : ∀ p ∈ circleSet a ∩ circleSet b, T p ∈ U p ∧ ∀ k,
      (p ∈ range (a k) → T p ∈ range (a k)) ∧ (p ∈ range (b k) → T p ∈ range (b' k))) :
    ∃ (E : Type) (_ : Finite E)
      (pos : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) ⊕ E → Fin d → S)
      (e : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) ⊕ (E ⊕ E) ≃
        ↥(torus (range ∘ a) ∩ torus (range ∘ c))),
      Injective pos ∧ (∀ i l, pos i l ∈ range (a l) ∩ circleSet b) ∧
      (∀ x, SymmetricProductSpace.mk (pos (.inl x)) = x.1 ∧ (e (.inl x)).1 = x.1) ∧
      (∀ m, ∀ b₀ ∈ [Sum.inl m, Sum.inr m], ∃ y : Fin d → S,
        (∀ l, y l = pos (.inr m) l ∨ y l = T (pos (.inr m) l)) ∧
        (e (.inr b₀)).1 = SymmetricProductSpace.mk y) ∧
      ∀ m, ∃ (w w' u u' : ℝ) (p : Fin d → S),
        w₀ < w ∧ w < w' ∧ w' < w₀ + 2 * π ∧
        u ∈ Ioo w₀ (w₀ + 2 * π) ∧ u' ∈ Ioo w₀ (w₀ + 2 * π) ∧
        (∀ l, G j (w, 0) ∈ range (a l) → G j (u, η) ∈ range (a l)) ∧
        (∀ l, G j (w', 0) ∈ range (a l) → G j (u', η) ∈ range (a l)) ∧
        G j (w, 0) ∈ circleSet a ∧ G j (w', 0) ∈ circleSet a ∧
        G j (u, η) ∈ U (G j (w, 0)) ∧ G j (u', η) ∈ U (G j (w', 0)) ∧
        (∀ k, k ≠ s → k ≠ j → p k ∈ range (b k) ∩ circleSet a) ∧
        (e (.inr (.inl m))).1 =
          SymmetricProductSpace.mk (update (update p s (G j (u', η))) j (G j (w, 0))) ∧
        (e (.inr (.inr m))).1 =
          SymmetricProductSpace.mk (update (update p s (G j (u, η))) j (G j (w', 0))) := by
  obtain ⟨hε0, hη0⟩ := hc.pos
  have hδ := h.pos
  have hδ' := h.lt
  have hsubA : ∀ l, range (a l) ⊆ circleSet a := subset_iUnion fun l => range (a l)
  have hsubB : ∀ l, range (b l) ⊆ circleSet b := subset_iUnion fun l => range (b l)
  have hb'r : ∀ k, range (b' k) = range fun u => G k (u, η) := fun k => by
    rw [← Circle.exp_surjective.range_comp (b' k)]
    exact congrArg range (funext fun u => hb' k u)
  have hcb : ∀ k, k ≠ s → range (c k) = range (b k) := fun k hk => by
    rw [hc.range_other k hk, hb k]
  have hmem : ∀ {x : S}, x ∈ circleSet a →
      (x ∈ range (c s) ↔ x ∈ range (b s) ∨ x ∈ range (b' j)) := fun {x} hx => by
    rw [hb, hb'r]
    exact hc.mem_range_iff h hG hε hη hx
  have hTj : ∀ l, ∀ p ∈ range (a l) ∩ range (b j), T p ∈ range (a l) ∩ range (b' j) :=
    fun l p hp => ⟨((hTidx p ⟨hsubA l hp.1, hsubB j hp.2⟩).2 l).1 hp.1,
      ((hTidx p ⟨hsubA l hp.1, hsubB j hp.2⟩).2 j).2 hp.2⟩
  have hcross : FarFloer.Signs.IsSlideCrossing (range ∘ a) (range ∘ b) (range ∘ c) j s id T :=
    { disjoint_lower := ha.disjoint
      disjoint_old := hbf.disjoint
      disjoint_new := hcf.disjoint
      ne := h.ne.symm
      bijOn := fun i hi l => by
        show BijOn id (range (a l) ∩ range (b i)) (range (a l) ∩ range (c i))
        rw [hcb i hi]
        exact bijOn_id _
      slid_eq := fun l => by
        show range (a l) ∩ range (c s) =
          id '' (range (a l) ∩ range (b s)) ∪ T '' (range (a l) ∩ range (b j))
        rw [image_id]
        ext x
        constructor
        · rintro ⟨hxa, hxc⟩
          rcases (hmem (hsubA l hxa)).1 hxc with hx | hx
          · exact Or.inl ⟨hxa, hx⟩
          · obtain ⟨p, ⟨hpa, hpb⟩, rfl⟩ := hT.surjOn ⟨hsubA l hxa, mem_iUnion.2 ⟨j, hx⟩⟩
            obtain ⟨l', hl'⟩ := mem_iUnion.1 hpa
            obtain ⟨i, hi⟩ := mem_iUnion.1 hpb
            have h' := (hTidx p ⟨hpa, hpb⟩).2
            obtain rfl : l' = l := by_contra fun hne =>
              disjoint_left.1 (ha.disjoint hne) ((h' l').1 hl') hxa
            obtain rfl : i = j := by_contra fun hne =>
              disjoint_left.1 (hb'c.disjoint hne) ((h' i).2 hi) hx
            exact Or.inr ⟨p, ⟨hl', hi⟩, rfl⟩
        · rintro (⟨hxa, hxb⟩ | ⟨p, hp, rfl⟩)
          · exact ⟨hxa, (hmem (hsubA l hxa)).2 (Or.inl hxb)⟩
          · obtain ⟨h1, h2⟩ := hTj l p hp
            exact ⟨h1, (hmem (hsubA l h1)).2 (Or.inr h2)⟩
      injOn := fun l => injOn_id _
      injOn_copy := fun l =>
        hT.injOn.mono (inter_subset_inter (hsubA l) (hsubB j))
      disjoint_copy := fun l => by
        show Disjoint (id '' (range (a l) ∩ range (b s))) (T '' (range (a l) ∩ range (b j)))
        rw [image_id, disjoint_left]
        rintro _ hx ⟨p, hp, rfl⟩
        have h2 := (hTj l p hp).2
        have h1 := hx.2
        rw [hb] at h1
        rw [hb'r] at h2
        obtain ⟨v, hv⟩ := h1
        obtain ⟨v', hv'⟩ := h2
        refine h.ne (hG.eq_of_apply_eq s j (v, 0) (v', η) (by simp) ?_ (hv.trans hv'.symm))
        show |η| < 1
        rw [abs_of_pos hη0]
        linarith }
  -- the order of the crossings on the kept circle
  let ang : S → ℝ := fun p =>
    if hp : ∃ v, v ∈ Ioo w₀ (w₀ + 2 * π) ∧ p = G j (v, 0) then hp.choose else 0
  have hang : ∀ p ∈ circleSet a ∩ range (b j),
      ang p ∈ Ioo w₀ (w₀ + 2 * π) ∧ p = G j (ang p, 0) := by
    intro p hp
    have hp2 := hp.2
    rw [hb] at hp2
    obtain ⟨v, rfl⟩ := hp2
    obtain ⟨v', hv', he⟩ := h.exists_angle_end hG ⟨le_rfl, hδ.le⟩ hp.1
    have hex : ∃ x, x ∈ Ioo w₀ (w₀ + 2 * π) ∧ G j (v, 0) = G j (x, 0) :=
      ⟨v', ⟨by linarith [hv'.1], by linarith [hv'.2]⟩, he⟩
    simp only [ang, dif_pos hex]
    exact hex.choose_spec
  have hfin : ((⋃ l, range (a l)) ∩ ⋃ i, range (b i)).Finite := finite_curves_inter ha hbf hab
  obtain ⟨E, hE, pos, j₀, j₁, e, -, hinj, hpos, hposx, hpair, hel, her₀, her₁⟩ :=
    FarFloer.Signs.exists_slideGeneratorEquiv hcross hfin (fun p q => ang q < ang p) (by
      intro p hp q hq hne
      refine ⟨fun hlt => not_lt.2 hlt.le,
        fun hnlt => lt_of_le_of_ne (not_lt.1 hnlt) fun he => hne ?_⟩
      rw [(hang p hp).2, (hang q hq).2, he])
  simp only [id_comp] at hel her₀ her₁
  refine ⟨E, hE, pos, e, hinj, hpos, fun x => ⟨hposx x, (hel x).trans (hposx x)⟩,
    fun m b₀ hb₀ => ?_, fun m => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb₀
    rcases hb₀ with rfl | rfl
    · refine ⟨_, fun l => ?_, her₀ m⟩
      rcases eq_or_ne l (j₀ m) with rfl | hl
      · exact Or.inr (update_self ..)
      · exact Or.inl (update_of_ne hl ..)
    · refine ⟨_, fun l => ?_, her₁ m⟩
      rcases eq_or_ne l (j₁ m) with rfl | hl
      · exact Or.inr (update_self ..)
      · exact Or.inl (update_of_ne hl ..)
  obtain ⟨hj01, hk₀, hk₁, hlt, honly⟩ := hpair m
  set P := pos (.inr m) with hP
  have hA : ∀ l, P l ∈ circleSet a := fun l => hsubA l (hpos _ l).1
  have hcopy : ∀ l, P l ∈ range (b j) → ∃ u ∈ Ioo w₀ (w₀ + 2 * π),
      T (P l) = G j (u, η) ∧ T (P l) ∈ circleSet a := by
    intro l hl
    obtain ⟨h1, h2⟩ := hTj l (P l) ⟨(hpos _ l).1, hl⟩
    rw [hb'r] at h2
    obtain ⟨v, hv⟩ := h2
    obtain ⟨u, hu, he⟩ := h.exists_angle_end hG (u := v) ⟨hη0.le, hη⟩
      ((show T (P l) = G j (v, η) from hv.symm) ▸ hsubA l h1)
    exact ⟨u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, hv.symm.trans he, hsubA l h1⟩
  obtain ⟨u', hu', hTu', hu'A⟩ := hcopy _ hk₀
  obtain ⟨u, hu, hTu, huA⟩ := hcopy _ hk₁
  obtain ⟨hw', hw'e⟩ := hang (P (j₀ m)) ⟨hA _, hk₀⟩
  obtain ⟨hw, hwe⟩ := hang (P (j₁ m)) ⟨hA _, hk₁⟩
  -- the tuple of the first on the circles of `c`
  set f := update P (j₀ m) (T (P (j₀ m))) with hf
  obtain ⟨p, hp, hpf⟩ := (e (.inr (.inl m))).2.2
  obtain ⟨π', hπ'⟩ := (SymmetricProductSpace.mk_eq_mk_iff f p).1
    ((her₀ m).symm.trans hpf.symm)
  have hpk : ∀ k, f (π' k) ∈ range (c k) := fun k => by
    have := hp k
    rw [hπ'] at this
    exact this
  have hloc : ∀ l k, f l ∈ range (c k) → π' k = l := fun l k hl => by
    have h' := hpk (π'.symm l)
    rw [π'.apply_symm_apply] at h'
    have : π'.symm l = k := by_contra fun hne => disjoint_left.1 (hcf.disjoint hne) h' hl
    rw [← this, π'.apply_symm_apply]
  have hπj : π' j = j₁ m := hloc _ j (by
    rw [hf, update_of_ne hj01.symm, hcb j h.ne.symm]
    exact hk₁)
  have hπs : π' s = j₀ m := hloc _ s (by
    rw [hf, update_self, hmem hu'A]
    exact Or.inr (hTj _ _ ⟨(hpos _ _).1, hk₀⟩).2)
  refine ⟨ang (P (j₁ m)), ang (P (j₀ m)), u, u', p, hw.1, hlt, hw'.2, hu, hu',
    fun l hl => ?_, fun l hl => ?_, hwe ▸ hA _, hw'e ▸ hA _, ?_, ?_, fun k hks hkj => ?_, ?_, ?_⟩
  · rw [← hwe] at hl
    rw [← hTu]
    exact (hTj l _ ⟨hl, hk₁⟩).1
  · rw [← hw'e] at hl
    rw [← hTu']
    exact (hTj l _ ⟨hl, hk₀⟩).1
  · rw [← hwe, ← hTu]
    exact (hTidx _ ⟨hA _, hsubB j hk₁⟩).1
  · rw [← hw'e, ← hTu']
    exact (hTidx _ ⟨hA _, hsubB j hk₀⟩).1
  · have hne₀ : π' k ≠ j₀ m := fun e' => hks (π'.injective (e'.trans hπs.symm))
    have h' := hpk k
    rw [hcb k hks, hf, update_of_ne hne₀] at h'
    rw [hπ', comp_apply, hf, update_of_ne hne₀]
    exact ⟨h', hA _⟩
  · rw [← hpf]
    refine congrArg SymmetricProductSpace.mk (funext fun k => ?_)
    rw [hπ']
    rcases eq_or_ne k j with rfl | hkj
    · rw [update_self, comp_apply, hπj, hf, update_of_ne hj01.symm, ← hwe]
    rcases eq_or_ne k s with rfl | hks
    · rw [update_of_ne hkj, update_self, comp_apply, hπs, hf, update_self, hTu']
    · rw [update_of_ne hkj, update_of_ne hks, comp_apply]
  · rw [her₁ m]
    refine (SymmetricProductSpace.mk_eq_mk_iff _ _).2
      ⟨(Equiv.swap s j).trans π', funext fun k => ?_⟩
    rw [comp_apply, Equiv.trans_apply]
    rcases eq_or_ne k j with rfl | hkj
    · rw [update_self, Equiv.swap_apply_right, hπs, update_of_ne hj01, ← hw'e]
    rcases eq_or_ne k s with rfl | hks
    · rw [update_of_ne hkj, update_self, Equiv.swap_apply_left, hπj, update_self, hTu]
    · have hne₀ : π' k ≠ j₀ m := fun e' => hks (π'.injective (e'.trans hπs.symm))
      have hne₁ : π' k ≠ j₁ m := fun e' => hkj (π'.injective (e'.trans hπj.symm))
      rw [update_of_ne hkj, update_of_ne hks, Equiv.swap_apply_of_ne_of_ne hks hkj, hπ',
        comp_apply, hf, update_of_ne hne₀, update_of_ne hne₁]

end FloerTheory.BorderedUniqueness.Lower

end
