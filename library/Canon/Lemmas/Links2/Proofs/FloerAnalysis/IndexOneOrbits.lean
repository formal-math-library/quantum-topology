/-
The orbits of index one of a doubly pointed diagram are the rigid disks of Heegaard Floer homology.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.Correspondence
import Canon.Published2.IndexOneDisks

/-!
# Orbits of holomorphic disks of index one

For a diagram with one basepoint the proofs use the set of the orbits of holomorphic disks in the
classes of Maslov index one with a given multiplicity at the basepoint.  The official rigid disks
with this multiplicity are the same orbits, each together with its class, which the orbit
determines.

## Main result

* `Published2.Links.IndexOneOrbits.exists_equiv`: the orbits are the rigid disks.
-/

open Set HeegaardFloer FloerAnalysis

namespace Published2.Links.IndexOneOrbits

/-- The official unparametrised disks of Maslov index one with multiplicity `n` at the basepoint of
a doubly pointed diagram correspond to the orbits of the proofs: each disk is sent to its orbit. -/
theorem exists_equiv (P : DoublyPointed) (J : P.Path) (x y : P.D.Generator) (n : ℕ) :
    ∃ e : IndexOneDisks.DisksOver (range ∘ P.D.lower) (range ∘ P.D.upper) J
        (fun _ : Fin 1 => P.D.w P.m) x.1 y.1 (fun _ => n) ≃ P.indexOneOrbits J x y n,
      ∀ p, (e p).1 = Subtype.val p.2 := by
  refine ⟨Equiv.ofBijective (fun p => ⟨Subtype.val p.2, p.1.1, (p.1.2.1 1).2 rfl,
    (p.1.2.2 0 n).2 rfl, Subtype.property p.2⟩) ⟨?_, ?_⟩, fun _ => rfl⟩
  · rintro ⟨⟨φ, hφ⟩, O, hO⟩ ⟨⟨ψ, hψ⟩, O', hO'⟩ h
    obtain rfl : O = O' := congrArg Subtype.val h
    obtain rfl : φ = ψ := Stab.eq_of_mem_unparametrizedModuli hO hO'
    rfl
  · rintro ⟨O, φ, hμ, hn, hO⟩
    obtain ⟨hwa, hwb⟩ := notMem_of_mem_offCurves P.w_mem_offCurves
    have hμ' := (DiagramClasses.existsUnique_hasClassMaslovIndex P.D.isCurveFamily_lower
      P.D.isCurveFamily_upper P.D.crosses φ)
    exact ⟨⟨⟨φ, fun μ => ⟨fun h => hμ'.unique h hμ, fun h => h ▸ hμ⟩, fun _ m =>
      ⟨fun h => DiagramClasses.hasClassMultiplicity_unique hwa hwb h hn, fun h => h ▸ hn⟩⟩, O, hO⟩,
      rfl⟩

end Published2.Links.IndexOneOrbits
