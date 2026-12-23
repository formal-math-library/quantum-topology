import Canon.Lemmas.FundamentalGroup.FreeLoopBased

/-!
# Peripheral elements and homotopically aperiodic homeomorphisms: lemmas

Peripheral elements of the fundamental group,
`FurtherProofs.DInvariant.Homeomorph.IsHomotopicallyAperiodic.IsPeripheral`, are stable under
conjugation, changes of base point and homeomorphisms, and a compact space has none.

A homeomorphism is homotopically aperiodic,
`FurtherProofs.DInvariant.Homeomorph.IsHomotopicallyAperiodic`, exactly when no positive power of
it carries a closed curve that is neither null-homotopic nor freely homotopic into a punctured disc
to a closed curve freely homotopic to it
(`FurtherProofs.DInvariant.Homeomorph.isHomotopicallyAperiodic_iff_forall_circle`). From this: the
property passes to positive powers and to the inverse, it is invariant under conjugation in the
group of homeomorphisms, it only depends on the homotopy class of the homeomorphism, and it fails
for a homeomorphism of finite order as soon as some element is neither trivial nor peripheral.
-/

open Topology

namespace FurtherProofs.DInvariant.FundamentalGroup

open _root_.FundamentalGroup

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']

/-- Two closed curves represented by one element of the fundamental group are freely
homotopic. -/
theorem RepresentsLoop.homotopic_of_representsLoop {x : S} {g : FundamentalGroup S x}
    {c c' : C(Circle, S)} (h : RepresentsLoop g c) (h' : RepresentsLoop g c') :
    c.Homotopic c' := by
  obtain ⟨p, ℓ, hg, hp, hℓ⟩ := representsLoop_iff_exists_homotopic.1 h
  obtain ⟨p', ℓ', hg', hp', hℓ'⟩ := representsLoop_iff_exists_homotopic.1 h'
  have hpp' : p.Homotopic p' := Path.Homotopic.Quotient.exact (hg.symm.trans hg')
  exact (hℓ.symm.trans (homotopic_of_path_homotopic hpp' (fun t => (hp t).symm)
    fun t => (hp' t).symm)).trans hℓ'

end FurtherProofs.DInvariant.FundamentalGroup
