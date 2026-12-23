/-
Nearby stable maps have nearby fibres, over all triples of points.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.AddFibres
import Canon.Lemmas.GromovWitten.VirtualClass.OtherFibres

/-!
# Nearby stable maps over other points

When the domains of stable maps, marked by the fibres over three points, are near each other, they
are so over any three points.  For the fibres over other points can be added as marked points, and
the old fibres are forgotten.

## Main results

* `GromovWitten.FixedMaps.StableMap.followsFibres`
-/

open Filter Function Set Topology StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.FixedMaps.StableMap

variable {g n d : ℕ} {q q' : Fin 3 → OnePoint ℂ}

/-- The case of triples without common points. -/
theorem followsFibres_of_disjoint_range (hd : 0 < d) (f : StableMap g n d) (hq : Injective q)
    (hq' : Injective q') (hdisj : Disjoint (range q) (range q')) : FollowsFibres f q q' := by
  intro C C' hC hC' O' hO' hCO'
  obtain ⟨φ₀, x, hx, hxs, hφ₀, hφx, hCC'⟩ := hC.exists_addMarks hC' hdisj
  -- stable maps and triples that converge
  let α := {a : StableMap g n d × StableNodalCurve g (n + 3 * d) × (Fin 3 → OnePoint ℂ) //
    IsFibreCurve a.1 q a.2.1}
  let l : Filter α := comap (fun a => (StableNodalCurve.Moduli.mk a.1.2.1, a.1.2.2))
    (𝓝 (StableNodalCurve.Moduli.mk C) ×ˢ 𝓝 q')
  have hl := tendsto_prod_iff'.1 (tendsto_comap : Tendsto
    (fun a : α => (StableNodalCurve.Moduli.mk a.1.2.1, a.1.2.2)) l _)
  suffices key : ∀ᶠ a in l, ∃ C₁', IsFibreCurve a.1.1 a.1.2.2 C₁' ∧
      StableNodalCurve.Moduli.mk C₁' ∈ O' by
    obtain ⟨S, hS, T, hT, hST⟩ := mem_prod_iff.1 (eventually_comap.1 key)
    obtain ⟨O, hOS, hO, hCO⟩ := mem_nhds_iff.1 hS
    exact ⟨O, hO, hCO, mem_of_superset hT fun p hp f₁ C₁ h₁ hC₁ =>
      hST (mk_mem_prod (hOS hC₁) hp) ⟨(f₁, C₁, p), h₁⟩ rfl⟩
  choose φ hφ hφD using fun a : α => a.2.exists_otherFibres
  obtain ⟨y, E, hyE, hE⟩ :=
    hφ₀.exists_tendsto_addMarks hq hd hx hxs hφx (.of_forall hφ) hl.1 hl.2
  have hinj : ∀ᶠ a in l, Injective a.1.2.2 := by
    have h (i j : Fin 3) : ∀ᶠ a in l, a.1.2.2 i = a.1.2.2 j → i = j := by
      by_cases hij : i = j
      · exact .of_forall fun _ _ => hij
      · exact (((tendsto_pi_nhds.1 hl.2 i).prodMk_nhds (tendsto_pi_nhds.1 hl.2 j)).eventually
          (isClosed_diagonal.isOpen_compl.mem_nhds fun h => hij (hq' h))).mono fun a ha h =>
            absurd h ha
    exact eventually_all.2 fun i => eventually_all.2 (h i)
  -- the curves with the new fibres as marked points, without the old ones
  have hD : ∀ᶠ a in l, ∃ D, KeepsMarks (E a) (otherFibres n d) D ∧
      IsFibreCurve a.1.1 a.1.2.2 D := by
    filter_upwards [hinj, hyE] with a h1 ⟨⟨hy, hs, hEa⟩, h2⟩
    obtain ⟨D, hD, hD'⟩ := hφD a a.1.2.2 _ hy hs h1 h2
    exact ⟨D, hEa ▸ hD', hD⟩
  have : Nonempty (StableNodalCurve g (n + 3 * d)) := ⟨C⟩
  obtain ⟨D, hD⟩ := Filter.skolem.1 hD
  filter_upwards [hD, tendsto_mk_of_keepsMarks injective_otherFibres (hD.mono fun a h => h.1) hCC'
    hE (hO'.mem_nhds hCO')] with a h h'
  exact ⟨_, h.2, h'⟩

/-- **Nearby stable maps are near each other over all triples of points.** -/
theorem followsFibres (hd : 0 < d) (f : StableMap g n d) (hq : Injective q) (hq' : Injective q') :
    FollowsFibres f q q' :=
  followsFibres_of_disjoint hd (fun f _ _ => followsFibres_of_disjoint_range hd f) hq hq'

end GromovWitten.FixedMaps.StableMap
