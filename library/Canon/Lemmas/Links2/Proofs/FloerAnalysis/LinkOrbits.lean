import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.StabilisationModels
import Canon.Published2.IndexOneDisks

/-!
# Orbits of index one of a multiply pointed link diagram

The proofs on link Floer homology use the set of the orbits of holomorphic disks in the classes of
Maslov index one with given multiplicities at the numbered basepoints. The official rigid disks with
these multiplicities are the same orbits, each together with its class, which the orbit determines.
-/

open Set HeegaardFloer FloerAnalysis

namespace Published2.Links.IndexOneOrbits

/-- **The orbits of index one of a link diagram.** The official unparametrised disks of Maslov index
one with multiplicities `n` at the numbered basepoints correspond to the orbits of the proofs: each
disk is sent to its orbit. -/
theorem exists_equiv_linkPointed {k : ℕ} (P : FloerAnalysis.Link.LinkPointed k) (J : P.Path)
    (x y : P.D.Generator) (n : Fin k →₀ ℕ) :
    ∃ e : IndexOneDisks.DisksOver (range ∘ P.D.lower) (range ∘ P.D.upper) J P.w x.1 y.1 n ≃
        P.indexOneOrbits J x y n, ∀ p, (e p).1 = Subtype.val p.2 := by
  refine ⟨Equiv.ofBijective (fun p => ⟨Subtype.val p.2, p.1.1, (p.1.2.1 1).2 rfl,
    fun i => (p.1.2.2 i _).2 rfl, Subtype.property p.2⟩) ⟨?_, ?_⟩, fun _ => rfl⟩
  · rintro ⟨⟨φ, hφ⟩, O, hO⟩ ⟨⟨ψ, hψ⟩, O', hO'⟩ h
    obtain rfl : O = O' := congrArg Subtype.val h
    obtain rfl : φ = ψ := Stab.eq_of_mem_unparametrizedModuli hO hO'
    rfl
  · rintro ⟨O, φ, hμ, hn, hO⟩
    have hμ' := DiagramClasses.existsUnique_hasClassMaslovIndex P.D.isCurveFamily_lower
      P.D.isCurveFamily_upper P.D.crosses φ
    refine ⟨⟨⟨φ, fun μ => ⟨fun h => hμ'.unique h hμ, fun h => h ▸ hμ⟩, fun i m =>
      ⟨fun h => ?_, fun h => h ▸ hn i⟩⟩, O, hO⟩, rfl⟩
    obtain ⟨hwa, hwb⟩ := notMem_of_mem_offCurves (P.w_mem_offCurves i)
    exact DiagramClasses.hasClassMultiplicity_unique hwa hwb h (hn i)

end Published2.Links.IndexOneOrbits
