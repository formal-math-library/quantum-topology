/-
Stable maps marked by two fibres and one further point.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.Automorphisms
import Canon.Lemmas.GromovWitten.VirtualClass.Hausdorff

/-!
# Two fibres and a further point

The domain of a stable map of degree `d` to the sphere, marked by the fibres over three points, is a
stable curve.  It still is one when only the two first fibres and the first point of the third one
are marked.  In genus zero these `2 * d + 1` marked points determine the others, for all stable maps
near a given one.

## Main results

* `GromovWitten.FixedMaps.StableMap.IsFibreCurve.exists_keepsMarks_castLE`: the stable curve with
  fewer marked points.
* `GromovWitten.FixedMaps.StableMap.IsFibreCurve.exists_nhds_mk_eq`: it determines the other marked
  points.
* `StableMappingClass.Moduli.KeepsMarks.eq_one`: isomorphisms do not renumber the other points.
-/

open Function Set Topology StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Moduli

/-- In genus zero an isomorphism of a curve with a renumbered one does not renumber anything, if it
fixes enough marked points for a stable curve. -/
theorem KeepsMarks.eq_one {m n : ℕ} {C : StableNodalCurve 0 n} {D : StableNodalCurve 0 m}
    {ι : Fin m → Fin n} (hD : KeepsMarks C ι D) {σ : Equiv.Perm (Fin n)} (hσ : KeepsMarks C σ C)
    (hfix : ∀ k, σ (ι k) = ι k) : σ = 1 := by
  obtain ⟨e, he, hem⟩ := hσ
  obtain ⟨ε, hε, hm⟩ := hD
  let E := biholTrans ε (biholTrans e (biholSymm ε))
  have hE (x) : ε.toEquiv (E.toEquiv x) = e.toEquiv (ε.toEquiv x) := ε.toEquiv.apply_symm_apply _
  have hiso : IsNodalIso D D E := by
    refine ⟨(Sym2.map.injective ε.toEquiv.injective).image_injective ?_, fun k =>
      ε.toEquiv.injective (by rw [hE, hm, hem, hfix])⟩
    rw [← image_comp, hε, ← he, ← hε, ← image_comp]
    refine congrArg (· '' _) (funext fun z => ?_)
    rw [comp_apply, comp_apply, Sym2.map_map, Sym2.map_map]
    exact congrArg (Sym2.map · z) (funext hE)
  have h1 : E.toEquiv = 1 := Subgroup.mem_bot.1
    (automorphisms_eq_bot_of_genus_zero D ▸ mem_automorphisms.2 ⟨E, hiso, rfl⟩)
  refine Equiv.ext fun i => C.injective_mark ((hem i).symm.trans ?_)
  obtain ⟨x, hx⟩ := ε.toEquiv.surjective (C.mark i)
  rw [← hx, ← hE, h1]
  exact hx

end StableMappingClass.Moduli

namespace GromovWitten.FixedMaps.StableMap

/-- The marked points over the first two points, and the first one over the third, are the first
`2 * d + 1` ones. -/
theorem exists_castLE_eq {d : ℕ} (h : 2 * d + 1 ≤ 0 + 3 * d) {i : Fin 3} {j : Fin d}
    (hij : i = 2 → (j : ℕ) = 0) : ∃ k, Fin.castLE h k = Fin.natAdd 0 (finProdFinEquiv (i, j)) := by
  refine ⟨⟨finProdFinEquiv (i, j), ?_⟩, Fin.ext (by simp)⟩
  fin_cases i <;> simp at hij ⊢ <;> omega

variable {g d : ℕ} {f : StableMap g 0 d} {q : Fin 3 → OnePoint ℂ}
  {C : StableNodalCurve g (0 + 3 * d)}

/-- **The domain of a stable map is stable with fewer marked points**: the fibres over two points
and one point over a third one are enough. -/
theorem IsFibreCurve.exists_keepsMarks_castLE (hd : 0 < d) (hq : Injective q)
    (hC : IsFibreCurve f q C) : ∃ D : StableNodalCurve g (2 * d + 1),
      KeepsMarks C (Fin.castLE (by omega : 2 * d + 1 ≤ 0 + 3 * d)) D := by
  obtain ⟨e, -, -, h⟩ := hC.exists_isFibreMap
  generalize f.toFun ∘ e.toEquiv = φ at h
  have hle : 2 * d + 1 ≤ 0 + 3 * d := by omega
  refine ⟨{ C with
      mark := C.mark ∘ Fin.castLE hle
      injective_mark := C.injective_mark.comp (Fin.castLE_injective hle)
      mark_ne_branch := fun i => C.mark_ne_branch _
      stable := fun x hx => ?_ }, biholRefl _, by simp [biholRefl, StableNodalCurve.nodePairs],
    fun _ => rfl⟩
  by_cases hx' : ∀ y ∈ connectedComponent x, φ y = φ x
  · -- a component where the map is constant has no marked point
    have hempty : IsEmpty {i // C.mark i ∈ connectedComponent x} := by
      refine ⟨fun ⟨i, hi⟩ => ?_⟩
      obtain ⟨⟨a, j⟩, hj⟩ := finProdFinEquiv.surjective (Fin.cast (zero_add _) i)
      obtain rfl : Fin.natAdd 0 (finProdFinEquiv (a, j)) = i := by rw [hj]; ext; simp
      have ha : φ (C.mark (Fin.natAdd 0 (finProdFinEquiv (a, j)))) = q a :=
        (h.preimage_eq a).ge (mem_range_self j)
      exact infinite_of_isOpen_mem (isClopen_component C x).isOpen mem_connectedComponent
        ((finite_range _).subset fun y hy =>
          (h.preimage_eq a).le ((hx' y hy).trans ((hx' _ hi).symm.trans ha)))
    have h3 := C.stable x hx
    rw [Nat.card_of_isEmpty] at h3
    exact h3.trans (by omega)
  · -- elsewhere there are a point over each of the first two points, and a branch or all the others
    push Not at hx'
    have := C.compactSpace
    have hk (i : Fin 3) (hi : i ≠ 2) : ∃ k, C.mark (Fin.castLE hle k) ∈ connectedComponent x ∧
        φ (C.mark (Fin.castLE hle k)) = q i := by
      obtain ⟨y, hy, hyq⟩ := exists_mem_connectedComponent_eq h.mdifferentiable hx' (q i)
      obtain ⟨j, rfl⟩ := (h.preimage_eq i).le hyq
      obtain ⟨k, hk⟩ := exists_castLE_eq hle (j := j) fun h => (hi h).elim
      exact ⟨k, by rwa [hk], by rwa [hk]⟩
    obtain ⟨k₀, hk₀, hq₀⟩ := hk 0 (by decide)
    obtain ⟨k₁, hk₁, hq₁⟩ := hk 1 (by decide)
    have hne : k₀ ≠ k₁ := by
      rintro rfl
      exact absurd (hq (hq₀.symm.trans hq₁)) (by decide)
    have h2 : 1 < Nat.card {i // C.mark (Fin.castLE hle i) ∈ connectedComponent x} :=
      Finite.one_lt_card_iff_nontrivial.2
        ⟨⟨k₀, hk₀⟩, ⟨k₁, hk₁⟩, fun h => hne (congrArg Subtype.val h)⟩
    by_cases hb : Nonempty {p : Fin C.nodes × Bool //
      (if p.2 then (C.node p.1).2 else (C.node p.1).1) ∈ connectedComponent x}
    · have h3 := Finite.card_pos_iff.2 hb
      exact (Nat.sub_le _ _).trans (Nat.add_le_add (a := 2) (c := 1) h2 h3)
    · have hu := eq_univ_of_nodePairs_subset C (isClopen_component C x) connectedComponent_nonempty
        fun z hz y hy hyx => by
          obtain ⟨p, rfl⟩ := (range_branch_eq C).ge (mem_branchSet_iff.2 ⟨z, hz, hy⟩)
          exact (hb ⟨p, hyx⟩).elim
      refine (Nat.sub_le _ _).trans (le_add_right (le_of_le_of_eq ?_ (Nat.card_congr
        (Equiv.subtypeUnivEquiv fun i => hu ▸ mem_univ _)).symm))
      rw [Nat.card_fin]
      omega

/-- Two fibre curves with the same first `2 * d + 1` marked points differ by a permutation of the
others. -/
theorem IsFibreCurve.exists_keepsMarks_of_keepsMarks (hd : 0 < d) (hq : Injective q)
    {f' : StableMap g 0 d} {C' : StableNodalCurve g (0 + 3 * d)} (hC : IsFibreCurve f q C)
    (hC' : IsFibreCurve f' q C') {D : StableNodalCurve g (2 * d + 1)}
    (hD : KeepsMarks C (Fin.castLE (by omega : 2 * d + 1 ≤ 0 + 3 * d)) D)
    (hD' : KeepsMarks C' (Fin.castLE (by omega : 2 * d + 1 ≤ 0 + 3 * d)) D) :
    ∃ σ : Equiv.Perm (Fin (0 + 3 * d)), KeepsMarks C σ C' ∧
      ∀ k, σ (Fin.castLE (by omega : 2 * d + 1 ≤ 0 + 3 * d) k) = Fin.castLE (by omega) k := by
  obtain ⟨a, -, -, h⟩ := hC.exists_isFibreMap
  obtain ⟨a', -, -, h'⟩ := hC'.exists_isFibreMap
  generalize f.toFun ∘ a.toEquiv = φ at h
  generalize f'.toFun ∘ a'.toEquiv = φ' at h'
  have hle : 2 * d + 1 ≤ 0 + 3 * d := by omega
  obtain ⟨ε, hε, hm⟩ := hD
  obtain ⟨ε', hε', hm'⟩ := hD'
  let E := biholTrans (biholSymm ε') ε
  have hE (x) : E.toEquiv (ε'.toEquiv x) = ε.toEquiv x :=
    congrArg ε.toEquiv (ε'.toEquiv.symm_apply_apply x)
  have hEm (k) : E.toEquiv (C'.mark (Fin.castLE hle k)) = C.mark (Fin.castLE hle k) := by
    rw [← hm, ← hm', hE]
  have hEn : Sym2.map E.toEquiv '' C'.nodePairs = C.nodePairs := by
    rw [← hε, ← hε', ← image_comp]
    refine congrArg (· '' _) (funext fun z => ?_)
    rw [comp_apply, Sym2.map_map]
    exact congrArg (Sym2.map · z) (funext hE)
  have hfib (i : Fin 3) (hi : i ≠ 2) (x) : φ' x = q i ↔ φ (E.toEquiv x) = q i := by
    have hj (j) : E.toEquiv (C'.mark (Fin.natAdd 0 (finProdFinEquiv (i, j)))) =
        C.mark (Fin.natAdd 0 (finProdFinEquiv (i, j))) := by
      obtain ⟨k, hk⟩ := exists_castLE_eq hle (j := j) fun h => (hi h).elim
      rw [← hk, hEm]
    change x ∈ φ' ⁻¹' {q i} ↔ E.toEquiv x ∈ φ ⁻¹' {q i}
    rw [h.preimage_eq, h'.preimage_eq]
    exact exists_congr fun j => by
      beta_reduce
      rw [← hj, E.toEquiv.apply_eq_iff_eq]
  obtain ⟨k, hk⟩ := exists_castLE_eq hle (i := 2) (j := ⟨0, hd⟩) fun _ => rfl
  have heq := h'.eq_comp hq h hEn (hfib 0 (by decide)) (hfib 1 (by decide))
    (x₀ := C'.mark (Fin.castLE hle k)) ((h'.preimage_eq 2).ge ⟨_, congrArg C'.mark hk.symm⟩)
    ((h.preimage_eq 2).ge ⟨_, (congrArg C.mark hk.symm).trans (hEm k).symm⟩)
  obtain ⟨σ, -, hσ⟩ := exists_renumbersFibres (C := C) (D := C') (E := E.toEquiv)
    (fun i => i.elim0) fun i => (range_comp E.toEquiv fun j =>
      C'.mark (Fin.natAdd 0 (finProdFinEquiv (i, j)))).trans (by
        rw [← h.preimage_eq, ← h'.preimage_eq, heq, preimage_comp, E.toEquiv.image_preimage])
  exact ⟨σ, ⟨E, hEn, hσ⟩, fun k => C.injective_mark ((hσ _).symm.trans (hEm k))⟩

/-- **Near a fibre curve of genus zero the first `2 * d + 1` marked points determine the others**:
two fibre curves that are the same with these points only have the same class. -/
theorem IsFibreCurve.exists_nhds_mk_eq {f : StableMap 0 0 d} {C : StableNodalCurve 0 (0 + 3 * d)}
    (hd : 0 < d) (hq : Injective q) (hC : IsFibreCurve f q C) :
    ∃ O ∈ 𝓝 (StableNodalCurve.Moduli.mk C), ∀ {f₁ f₂ C₁ C₂ D}, IsFibreCurve f₁ q C₁ →
      IsFibreCurve f₂ q C₂ → .mk C₁ ∈ O → .mk C₂ ∈ O →
      KeepsMarks C₁ (Fin.castLE (by omega : 2 * d + 1 ≤ 0 + 3 * d)) D →
      KeepsMarks C₂ (Fin.castLE (by omega : 2 * d + 1 ≤ 0 + 3 * d)) D →
        StableNodalCurve.Moduli.mk C₁ = .mk C₂ := by
  have hle : 2 * d + 1 ≤ 0 + 3 * d := by omega
  obtain ⟨D₀, hD₀⟩ := hC.exists_keepsMarks_castLE hd hq
  have := t2Space 0 (0 + 3 * d)
  choose U V hU hV hCU hCV hUV using fun σ : {σ : Equiv.Perm (Fin (0 + 3 * d)) //
      (∀ k, σ (Fin.castLE hle k) = Fin.castLE hle k) ∧ σ ≠ 1} =>
    t2_separation fun h : relabelMap 0 σ.1.symm (.mk C) = .mk C =>
      σ.2.2 (hD₀.eq_one (keepsMarks_iff.2 h) σ.2.1)
  have hO : IsOpen (⋂ σ, relabelMap 0 σ.1.symm ⁻¹' U σ ∩ V σ) := isOpen_iInter_of_finite fun σ =>
    ((hU σ).preimage (relabelMap 0 σ.1.symm).continuous).inter (hV σ)
  refine ⟨_, hO.mem_nhds (mem_iInter.2 fun σ => ⟨hCU σ, hCV σ⟩),
    fun {f₁ f₂ C₁ C₂ D} h₁ h₂ hO₁ hO₂ hD₁ hD₂ => ?_⟩
  obtain ⟨σ, hσ, hfix⟩ := h₁.exists_keepsMarks_of_keepsMarks hd hq h₂ hD₁ hD₂
  by_cases h : σ = 1
  · obtain ⟨e, he, hem⟩ := hσ
    exact (mk_eq_mk_iff.2 ⟨e, he, fun i => by rw [hem, h, Equiv.Perm.one_apply]⟩).symm
  · exact (disjoint_left.1 (hUV ⟨σ, hfix, h⟩) (keepsMarks_iff.1 hσ ▸ (mem_iInter.1 hO₁ _).1)
      (mem_iInter.1 hO₂ _).2).elim

end GromovWitten.FixedMaps.StableMap
