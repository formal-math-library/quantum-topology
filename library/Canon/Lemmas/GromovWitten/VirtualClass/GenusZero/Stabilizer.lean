/-
The automorphisms of a stable map and the renumberings of its marked fibres.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.Examples.GenericFibre
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.Automorphisms
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionCharts

/-!
# Automorphisms as renumberings

An automorphism of a stable map to the sphere permutes the points of each fibre.  So it renumbers
the marks of the domain that is marked by three fibres.  A renumbering that keeps the class of this
marked domain comes from as many automorphisms of the map as the marked domain has, so from exactly
one if the genus is zero.

## Main results

* `GromovWitten.FixedMaps.StableMap.IsFibreCurve.card_stabilizer_mul`,
  `GromovWitten.FixedMaps.StableMap.IsFibreCurve.card_stabilizer`: the number of automorphisms.
-/

open Function Set RiemannSurface StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.FixedMaps.StableMap

variable {g n d : ℕ} {f f' : StableMap g n d} {q : Fin 3 → OnePoint ℂ}
  {C D : StableNodalCurve g (n + 3 * d)}

/-- A curve isomorphic to the domain of a stable map, marked by fibres, is such a domain. -/
theorem IsFibreIso.comp {e : Biholomorph D.carrier f.curve.carrier} (he : f.IsFibreIso D q e)
    {a : Biholomorph C.carrier D.carrier} (ha : IsNodalIso C D a) :
    f.IsFibreIso C q (biholTrans a e) := by
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · rw [← he.nodePairs, ← ha.1, ← image_comp]
    exact congrArg (· '' _) (funext fun z => by rw [comp_apply, Sym2.map_map]; rfl)
  · rw [← he.mark, ha.2]
    rfl
  · simp only [he.fibre, ha.2]
    rfl

/-- Two stable maps with the same domain, marked by three fibres, are isomorphic by the identity of
this domain. -/
theorem IsFibreIso.isIso (hq : Injective q) (hd : 0 < d)
    {e : Biholomorph C.carrier f.curve.carrier} (he : f.IsFibreIso C q e)
    {e' : Biholomorph C.carrier f'.curve.carrier} (he' : f'.IsFibreIso C q e') :
    f.IsIso f' (biholTrans (biholSymm e) e') := by
  have hE (x : C.carrier) : (biholTrans (biholSymm e) e').toEquiv (e.toEquiv x) = e'.toEquiv x :=
    congrArg e'.toEquiv (e.toEquiv.symm_apply_apply x)
  refine ⟨?_, fun i => ?_, fun x => ?_⟩
  · rw [← he.nodePairs, ← he'.nodePairs, ← image_comp]
    refine congrArg (· '' _) (funext fun z => ?_)
    rw [comp_apply, Sym2.map_map]
    exact congrArg (Sym2.map · z) (funext hE)
  · rw [← he.mark, ← he'.mark, hE]
  · obtain ⟨x, rfl⟩ := e.toEquiv.surjective x
    rw [hE]
    exact congrFun ((isFibreMap_comp he'.nodePairs he'.fibre).eq hq hd
      (isFibreMap_comp he.nodePairs he.fibre)) x

/-- A renumbering keeps the class of a marked domain exactly when the renumbered domain is
isomorphic to it. -/
theorem mem_stabilizer_iff {c : fibreClasses g n d q} (hc : .mk C = c.1) {σ : renumberings n d} :
    σ ∈ MulAction.stabilizer (renumberings n d) c ↔ ∃ a, IsNodalIso (relabelMarks σ.1 C) C a := by
  refine MulAction.mem_stabilizer_iff.trans (Subtype.ext_iff.trans ?_)
  change relabelMap g σ.1 c.1 = c.1 ↔ _
  rw [← hc, relabelMap_mk, mk_eq_mk_iff]
  rfl

/-- **The automorphisms of a stable map** are as many as the renumberings of three fibres that keep
the class of the marked domain, times the automorphisms of the marked domain. -/
theorem IsFibreCurve.card_stabilizer_mul (hd : 0 < d) (hq : Injective q)
    (hC : IsFibreCurve f q C) :
    Nat.card (MulAction.stabilizer (renumberings n d)
      (⟨.mk C, f, C, hC, rfl⟩ : fibreClasses g n d q)) * Nat.card (automorphisms C) =
        f.toModuli.cardAut := by
  obtain ⟨e, he⟩ := isFibreCurve_iff.1 hC
  choose a ha using fun σ : MulAction.stabilizer (renumberings n d)
    (⟨.mk C, f, C, hC, rfl⟩ : fibreClasses g n d q) => (mem_stabilizer_iff rfl).1 σ.2
  choose b hb hb' using fun τ : automorphisms C => τ.2
  rw [← Nat.card_prod]
  refine Nat.card_congr (Equiv.ofBijective (fun x => ⟨_, (he.relabel x.1.1).isIso hq hd
    (he.comp ((ha x.1).trans (hb x.2)))⟩) ⟨?_, ?_⟩)
  · rintro ⟨σ, τ⟩ ⟨σ', τ'⟩ h
    have h1 (y : C.carrier) :
        (b τ).toEquiv ((a σ).toEquiv y) = (b τ').toEquiv ((a σ').toEquiv y) := by
      have h2 := congrArg (fun E => E.1.toEquiv (e.toEquiv y)) h
      simpa [biholTrans, biholSymm] using h2
    obtain rfl : σ = σ' := Subtype.ext (Subtype.ext (Equiv.symm_bijective.1 (Equiv.ext fun i => by
      refine C.injective_mark ((a σ').toEquiv.injective ((b τ').toEquiv.injective ?_))
      exact (h1 _).symm.trans ((((ha σ).trans (hb τ)).2 i).symm.trans
        (((ha σ').trans (hb τ')).2 i)))))
    refine Prod.ext rfl (Subtype.ext ?_)
    rw [← hb' τ, ← hb' τ']
    refine Equiv.ext fun y => ?_
    rw [← (a σ).toEquiv.apply_symm_apply y]
    exact h1 _
  · rintro ⟨ε, hε⟩
    obtain ⟨σ, hσ⟩ := (he.trans hε).exists_renumbering he
    let s : MulAction.stabilizer (renumberings n d)
      (⟨.mk C, f, C, hC, rfl⟩ : fibreClasses g n d q) := ⟨σ, (mem_stabilizer_iff rfl).2 ⟨_, hσ⟩⟩
    let τ : automorphisms C := ⟨_, _, (ha s).symm.trans hσ, rfl⟩
    refine ⟨(s, τ), Subtype.ext (biholomorph_toEquiv_injective (Equiv.ext fun x => ?_))⟩
    change e.toEquiv ((b τ).toEquiv ((a s).toEquiv (e.toEquiv.symm x))) = ε.toEquiv x
    rw [hb' τ]
    simp [τ, biholTrans, biholSymm]

/-- **The automorphisms of a stable map of genus zero** are as many as the renumberings of three
fibres that keep the class of the marked domain. -/
theorem IsFibreCurve.card_stabilizer {f : StableMap 0 n d} {C : StableNodalCurve 0 (n + 3 * d)}
    (hd : 0 < d) (hq : Injective q) (hC : IsFibreCurve f q C) :
    Nat.card (MulAction.stabilizer (renumberings n d)
      (⟨.mk C, f, C, hC, rfl⟩ : fibreClasses 0 n d q)) = f.toModuli.cardAut := by
  rw [← hC.card_stabilizer_mul hd hq, automorphisms_eq_bot_of_genus_zero, Subgroup.card_bot,
    mul_one]

end GromovWitten.FixedMaps.StableMap
