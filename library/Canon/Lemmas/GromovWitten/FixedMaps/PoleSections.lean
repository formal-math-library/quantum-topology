/-
Differentials with simple poles at two marks, chosen for all stable curves.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.PoleMap
import Canon.Lemmas.GromovWitten.Hodge.JoinTotal
import Canon.Lemmas.GromovWitten.Hodge.Relabel

/-!
# Differentials with simple poles at two marks

For two marks there are regular differentials of the stable curves with the residues `1` and `-1` at
these, which isomorphisms of curves carry to each other and which converge when the curves do.

## Main results

* `GromovWitten.tendsToForm_section`: the differentials of a section converge on converging curves.
* `GromovWitten.exists_poleSection`: the choice of the differentials.
* `GromovWitten.sum_residue_marks`: the residue theorem.
-/

open Filter Function Set Topology StableMappingClass.Moduli RiemannSurface
open scoped Manifold ContDiff

noncomputable section

namespace RiemannSurface

variable {X κ κ' : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Finite κ]
  [Finite κ'] {node : κ → X × X} {node' : κ' → X × X} {S : Set X}

/-- A regular differential for more nodes, with branches in `S`, is a differential with poles in
`S` when it is set to `0` there. -/
theorem indicator_mem_poleForms (hS : S.Finite) (h : branches node' ⊆ branches node ∪ S)
    (hn : ∀ k, ∃ l, node' l = node k) {θ : atlas ℂ X → ℂ → ℂ} (hθ : θ ∈ regularOneForms node') :
    (fun e => (e.1.symm ⁻¹' (branches node ∪ S)ᶜ).indicator (θ e)) ∈ poleForms node S := by
  have hfin : (branches node ∪ S).Finite := ((finite_range _).union (finite_range _)).union hS
  have hr : ∀ {x r}, HasSimpleResidue θ x r → HasSimpleResidue
      (fun e => (e.1.symm ⁻¹' (branches node ∪ S)ᶜ).indicator (θ e)) x r := fun hr =>
    hasSimpleResidue_congr hfin (fun e z _ hzS => indicator_of_mem (by exact hzS) _) hr
  refine ⟨indicator_mem_formsOn hθ.1 (compl_subset_compl.2 h), fun k => ?_, fun x _ =>
    (exists_hasSimpleResidue hθ x).imp fun r h => hr h⟩
  obtain ⟨l, hl⟩ := hn k
  exact hl ▸ (hθ.2 l).imp fun r h => ⟨hr h.1, hr h.2⟩

end RiemannSurface

namespace GromovWitten

variable {g n : ℕ}

/-- Two marks can get the last two labels. -/
theorem exists_perm_marks {m : ℕ} {i j : Fin (m + 2)} (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin (m + 2)), σ (Fin.last m).castSucc = i ∧ σ (Fin.last (m + 1)) = j := by
  have h : (Fin.last m).castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last _).ne
  set τ := Equiv.swap (Fin.last (m + 1)) j
  have h1 : τ (Fin.last (m + 1)) = j := Equiv.swap_apply_left _ _
  refine ⟨τ.trans (Equiv.swap (τ (Fin.last m).castSucc) i), Equiv.swap_apply_left _ _, ?_⟩
  rw [Equiv.trans_apply, h1]
  exact Equiv.swap_apply_of_ne_of_ne (fun h2 => h (τ.injective (h2.symm.trans h1.symm))) hij.symm

/-- Points that tend to a point which is not special are not special in the end. -/
theorem IsNearLimit.eventually_notMem_special {C : StableNodalCurve g n}
    {D : ℕ → StableNodalCurve g n} {h : ∀ k, C.carrier → (D k).carrier} (H : IsNearLimit C D h)
    {x : C.carrier} (hx : x ∉ range (specialPoint C)) {y : ∀ k, (D k).carrier}
    (hy : ∀ V ∈ 𝓝 x, ∀ᶠ k in atTop, y k ∈ h k '' V) :
    ∀ᶠ k in atTop, y k ∉ range (specialPoint (D k)) := by
  have := C.compactSpace
  obtain ⟨z, hz, hev⟩ := H
  obtain ⟨N, hN, hr⟩ := hz.exists_nhds_subset_core fun s hs => hx ⟨s, hs⟩
  obtain ⟨r, hrN, hr⟩ := ((hr.filter_mono nhdsWithin_le_nhds).and
    (Ioc_mem_nhdsGT one_pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioc (0 : ℝ) 1)).exists
  filter_upwards [hev r hr 1 one_pos, hy N hN] with k ⟨_, _, _, _, _, _, _, _, hd, _⟩ hk
  rw [range_specialPoint]
  exact disjoint_left.1 hd (image_mono hrN hk)

/-- **The differentials of a section converge** on converging curves. -/
theorem tendsToForm_section {s : ∀ C : StableNodalCurve g (n + 2),
      regularOneForms (joinMarks C).node} (hs : (joinBundle g n).IsSectionOn univ s)
    {C : StableNodalCurve g (n + 2)} {D : ℕ → StableNodalCurve g (n + 2)}
    {h : ∀ k, C.carrier → (D k).carrier} (H : IsNearLimit C D h) :
    TendsToForm atTop h (range (specialPoint (joinMarks C)))
      (fun k => (s (D k) : atlas ℂ (D k).carrier → ℂ → ℂ)) (s C) := by
  intro x hx z r φ hxz hz y hy
  have hg : 2 < 2 * g + (n + 2) := by
    by_contra hg
    exact (isEmpty_moduli_of_le_two (not_lt.1 hg)).false (StableNodalCurve.Moduli.mk C)
  obtain ⟨c, hc, -, -, -, ⟨X⟩⟩ := exists_curveChart hg C
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ψ, hψ, hnψ⟩ := strictMono_subseq_of_tendsto_atTop hns
  have H₁ := H.comp hnψ
  obtain ⟨φ₀, q, e, hφ₀, hq, hqc, he⟩ := X.exists_subseq_of_tendsto c.zero_mem (hc ▸ H₁.tendsto_mk)
  obtain ⟨h', H'⟩ := X.exists_isModelLimit c.zero_mem hq
  obtain ⟨φ₁, hφ₁, γ, hγ, hl⟩ := (H₁.comp hφ₀).exists_subseq H'.isNearLimit e he
  obtain ⟨φ₂, hφ₂, hl'⟩ := ((H₁.comp hφ₀).comp hφ₁).exists_subseq_symm
    (H'.comp hφ₁).isNearLimit (fun k => he _) hγ hl
  have hm : StrictMono fun k => φ₁ (φ₂ k) := hφ₁.comp hφ₂
  have hσ : StrictMono fun k => ns (ψ (φ₀ (φ₁ (φ₂ k)))) := hnψ.comp (hφ₀.comp hm)
  have ha : X.param 0 ∈ frameDomain X.discs X.normalises := by
    rw [X.param_zero]
    exact zero_mem_frameDomain
  have h0 : Tendsto (fun k => joinFrame X.discs X.normalises (X.param (q (φ₁ (φ₂ k))))
      (s (X.curve (q (φ₁ (φ₂ k)))))) atTop (𝓝 (joinFrame X.discs X.normalises (X.param 0)
        (s (X.curve 0)))) :=
    (hs.continuousAt X.discs X.normalises _ ⟨ha, ha.1⟩ (mem_univ _)).tendsto.comp
      (H'.comp hm).tendsto
  have h1 := tendsToForm_joinFrame (H'.comp hm) ha h0
  simp only [LinearEquiv.symm_apply_apply] at h1
  have h2 := ((H₁.comp hφ₀).comp hm).joinMarks.tendsToForm_regularMap
    (fun k => (he (φ₁ (φ₂ k))).symm.joinMarks) hγ.symm.joinMarks hl'.joinMarks
      (hl.comp_strictMono hφ₂).joinMarks h1
  have h3 : ∀ k, regularMap _ (he (φ₁ (φ₂ k))).symm.joinMarks
      (s (X.curve (q (φ₁ (φ₂ k))))) = s (D (ns (ψ (φ₀ (φ₁ (φ₂ k)))))) := fun k =>
    hs.map_eq _ (he (φ₁ (φ₂ k))).symm (mem_univ _)
  have h4 : regularMap _ hγ.symm.joinMarks (s (X.curve 0)) = s C :=
    hs.map_eq _ hγ.symm (mem_univ _)
  refine ⟨fun k => ψ (φ₀ (φ₁ (φ₂ k))), ?_⟩
  have h5 := h2 x hx z r (fun k => φ (ns (ψ (φ₀ (φ₁ (φ₂ k)))))) hxz
    (hz.comp_tendsto hσ.tendsto_atTop) (fun k => y (ns (ψ (φ₀ (φ₁ (φ₂ k))))))
    fun V hV => hσ.tendsto_atTop.eventually (hy V hV)
  simp only [h3] at h5
  rwa [h4] at h5

/-- Converging differentials converge also when they are set to `0` at special points. -/
theorem IsNearLimit.tendsToForm_indicator {C : StableNodalCurve g n}
    {D : ℕ → StableNodalCurve g n} {h : ∀ k, C.carrier → (D k).carrier} (H : IsNearLimit C D h)
    {θ : ∀ k, atlas ℂ (D k).carrier → ℂ → ℂ} {θ₀ : atlas ℂ C.carrier → ℂ → ℂ}
    (hθ : TendsToForm atTop h (range (specialPoint C)) θ θ₀) {U : ∀ k, Set (D k).carrier}
    {U₀ : Set C.carrier} (hU : ∀ k, (U k)ᶜ ⊆ range (specialPoint (D k)))
    (hU₀ : U₀ᶜ ⊆ range (specialPoint C)) :
    TendsToForm atTop h (range (specialPoint C))
      (fun k e => (e.1.symm ⁻¹' U k).indicator (θ k e))
      fun e => (e.1.symm ⁻¹' U₀).indicator (θ₀ e) := fun x hx z r φ hxz hz y hy => by
  rw [coefficient_indicator _ (not_not.1 fun h => hx (hU₀ h))]
  refine (hθ x hx z r φ hxz hz y hy).congr' ?_
  filter_upwards [H.eventually_notMem_special hx hy] with k hk
  exact (coefficient_indicator _ (not_not.1 fun h => hk (hU k h)) _).symm

/-- **Differentials with the residues `1` and `-1` at two marks** can be chosen continuously for all
stable curves. -/
theorem exists_poleSection {S : Set (Fin n)} {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    ∃ σ : ∀ C : StableNodalCurve g n, poleForms C.node (C.mark '' S),
      (∀ C, HasSimpleResidue (σ C : atlas ℂ C.carrier → ℂ → ℂ) (C.mark i) 1 ∧ ∀ k, k ≠ i → k ≠ j →
        HasSimpleResidue (σ C : atlas ℂ C.carrier → ℂ → ℂ) (C.mark k) 0) ∧
      (∀ {C D : StableNodalCurve g n} (e : Biholomorph C.carrier D.carrier)
        (he : IsNodalIso C D e), poleMap S e he (σ C) = σ D) ∧
      ∀ {C : StableNodalCurve g n} {D : ℕ → StableNodalCurve g n}
        {h : ∀ k, C.carrier → (D k).carrier}, IsNearLimit C D h →
          TendsToForm atTop h (range (specialPoint C))
            (fun k => (σ (D k) : atlas ℂ (D k).carrier → ℂ → ℂ)) (σ C) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by
    have := i.2
    have := j.2
    have := Fin.val_ne_iff.2 hij
    omega⟩
  obtain ⟨τ, hτi, hτj⟩ := exists_perm_marks hij
  obtain ⟨s, hs, hs1⟩ := exists_joinSection g m
  -- the curve with the two marks last
  let R : StableNodalCurve g (m + 2) → StableNodalCurve g (m + 2) := relabelMarks τ.symm
  have hRi : ∀ C, (R C).mark (Fin.last m).castSucc = C.mark i := fun C => congrArg C.mark hτi
  have hRj : ∀ C, (R C).mark (Fin.last (m + 1)) = C.mark j := fun C => congrArg C.mark hτj
  have hb' : ∀ C, branches (joinMarks (R C)).node = branches C.node ∪ {C.mark i, C.mark j} :=
    fun C => by
      ext x
      have h : ∀ f : C.carrier × C.carrier → C.carrier, (∃ k, f (joinNode (R C) k) = x) ↔
          f (C.mark i, C.mark j) = x ∨ ∃ k, f (C.node k) = x := fun f => by
        rw [Fin.exists_fin_succ, ← hRi, ← hRj]
        rfl
      have h1 := h Prod.fst
      have h2 := h Prod.snd
      simp only [branches, mem_union, mem_range, mem_insert_iff, mem_singleton_iff,
        eq_comm (a := x)]
      tauto
  have hb : ∀ C, branches (joinMarks (R C)).node ⊆ branches C.node ∪ C.mark '' S := fun C =>
    (hb' C).trans_subset (union_subset_union_right _ (pair_subset ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩))
  let U : ∀ C : StableNodalCurve g (m + 2), Set C.carrier := fun C =>
    (branches C.node ∪ C.mark '' S)ᶜ
  have hr : ∀ C {x r}, HasSimpleResidue (s (R C)).1 x r → HasSimpleResidue
      (fun e => (e.1.symm ⁻¹' U C).indicator ((s (R C)).1 e)) x r := fun C {x r} h =>
    hasSimpleResidue_congr (((finite_range _).union (finite_range _)).union ((toFinite S).image _) :
      (branches C.node ∪ C.mark '' S).Finite) (fun e z _ hz => indicator_of_mem (by exact hz) _) h
  refine ⟨fun C => ⟨fun e => (e.1.symm ⁻¹' U C).indicator ((s (R C)).1 e),
    indicator_mem_poleForms ((toFinite S).image _) (hb C) (fun k => ⟨k.succ, rfl⟩) (s (R C)).2⟩,
    fun C => ⟨?_, fun k hki hkj => ?_⟩, fun {C D} e he => Subtype.ext ?_, fun {C D h} H => ?_⟩
  · exact hr C (hRi C ▸ hs1 (R C) ▸ hasSimpleResidue_joinResidue (s (R C)))
  · refine hr C (hasSimpleResidue_of_notMem (s (R C)).2 fun h => ?_)
    rw [hb'] at h
    obtain h | h | h := h
    · exact mark_notMem_branchSet C k h
    · exact hki (C.injective_mark h)
    · exact hkj (C.injective_mark h)
  · have he' : IsNodalIso (R C) (R D) e := he.relabelMarks
    have h1 : joinMap (C := R C) (D := R D) e he' (s (R C)) = s (R D) :=
      hs.map_eq (C := R C) (C' := R D) e he' (mem_univ _)
    have h2 := coe_regularMap (C := joinMarks (R C)) (D := joinMarks (R D)) he'.joinMarks (s (R C))
    have h3 : e.toEquiv.symm ⁻¹' U C = U D := he.symm.preimage_poles
    rw [coe_poleMap, pullForm_indicator, h3, ← h2]
    exact congrArg (fun θ : regularOneForms (joinMarks (R D)).node =>
      fun f => (f.1.symm ⁻¹' U D).indicator (θ.1 f)) h1
  · have hU : ∀ C, (U C)ᶜ ⊆ range (specialPoint C) := fun C => by
      rw [compl_compl, range_specialPoint]
      exact union_subset_union_right _ (image_subset_range _ _)
    refine H.tendsToForm_indicator ?_ (fun k => hU _) (hU C)
    have h1 := tendsToForm_section hs (H.relabelMarks (σ := τ.symm))
    rwa [range_specialPoint_joinMarks, range_specialPoint_relabelMarks] at h1

/-- **The residue theorem**: the residues at the marks add up to zero. -/
theorem sum_residue_marks {S : Finset (Fin n)} {C : StableNodalCurve g n}
    {θ : atlas ℂ C.carrier → ℂ → ℂ} (hθ : θ ∈ poleForms C.node (C.mark '' S)) {r : Fin n → ℂ}
    (hr : ∀ i ∈ S, HasSimpleResidue θ (C.mark i) (r i)) : ∑ i ∈ S, r i = 0 := by
  classical
  have := C.compactSpace
  choose s hs using hθ.2.1
  have hrange : range (specialPoint C ∘ Sum.map id (Subtype.val : S → Fin n)) =
      branches C.node ∪ C.mark '' S := by
    ext x
    simp only [mem_range, comp_apply, Sum.exists, Sum.map_inl, Sum.map_inr, id_eq, Prod.exists,
      Bool.exists_bool, exists_or, Subtype.exists, exists_prop, branches, mem_union, mem_image,
      SetLike.mem_coe]
    rfl
  have h := sum_residue_eq_zero (b := specialPoint C ∘ Sum.map id (Subtype.val : S → Fin n))
    ((specialPoint_injective C).comp (injective_id.sumMap Subtype.val_injective)) isClopen_univ
    (θ := θ) (r := Sum.elim (fun p => if p.2 then -s p.1 else s p.1) fun i => r i)
    (fun e z hz hb => ?_) (fun e e' z hz _ => (hθ.1 e e').2.2 z hz) ?_
  · rw [← Finset.sum_attach]
    simpa [Fintype.sum_prod_type] using h
  · rw [hrange] at hb
    exact (hθ.1 e e).1.differentiableAt ((e.1.isOpen_inter_preimage_symm
      (((finite_range _).union (finite_range _)).union (S.finite_toSet.image _) :
        (branches C.node ∪ C.mark '' S).Finite).isClosed.isOpen_compl).mem_nhds ⟨hz, hb⟩)
  · rintro (⟨k, b⟩ | i)
    · cases b
      exacts [(hs k).1, (hs k).2]
    · exact hr i i.2

end GromovWitten
