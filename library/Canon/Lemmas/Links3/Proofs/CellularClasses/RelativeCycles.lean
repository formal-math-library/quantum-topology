import Canon.Lemmas.Links3.Proofs.CellularClasses.Deformation
import Canon.Lemmas.Links3.Proofs.CellularClasses.OddCycles

/-!
# The class of a realisation on relative cycles

A cocycle modulo two of the chains of a realisation modulo those at the base point gives a class of
the complex of the cube functor. This class is represented by the values on relative cycles of the
elements of every cochain that differs from the cocycle by a coboundary.
-/

noncomputable section

open Set
open Canon Canon.LinkHomology Canon.LinkHomology.RealizationCohomology Canon.ElementComplex

namespace Published3.Links.CellularClasses

variable {n k : ℕ} {F : BurnsideCubeFunctor n} (r : Canon.LinkHomology.SpatialRefinement F k)

/-- A generator modulo two of the chains of the part over an element modulo those of the part over
the lower vertices. -/
structure IsRelativeCycle {d : ℕ} (z : VertexIndex F k d) (c : singularChains r.Realization d) :
    Prop where
  mem : c ∈ chainsWithin (part r _ (isLower_insert z.1) : Set r.Realization) d
  boundary_mem : (singularChainComplex r.Realization).d d (d - 1) c ∈
    chainsWithin (part r _ (isLower_below z.1) : Set r.Realization) (d - 1)
  exists_functional : ∃ φ : singularChains r.Realization d →+ ZMod 2,
    (∀ b ∈ chainsWithin (skeleton r d) d, φ b = 0) ∧
    (∀ b ∈ chainsWithin (skeleton r (d + 1)) (d + 1),
      φ (singularBoundary r.Realization d b) = 0) ∧ φ c = 1

/-- **The class of a realisation on relative cycles.** A class of the chains modulo those at the
base point is represented by the values on relative cycles, up to a coboundary. -/
theorem exists_relativeCycles (hk : 0 < k) {d : ℕ} (hd : 0 < d) :
    ∃ g : VertexIndex F k d → singularChains r.Realization d, (∀ z, IsRelativeCycle r z (g z)) ∧
      ∀ (ζ : (offBaseComplex (base r)).cocycles (ZMod 2) d) (c : VertexIndex F k d → ZMod 2)
        (η : singularChains r.Realization (d - 1) →+ ZMod 2),
        (∀ b ∈ chainsWithin {base r} (d - 1), η b = 0) →
        (∀ z, ζ.1 (offBasePart (base r) d (g z)) =
          c z + η ((singularChainComplex r.Realization).d d (d - 1) (g z))) →
        ∃ h : ofValues c ∈
            (vertexComplex (cubicalBoundary_cubicalBoundary r hk)).cocycles (ZMod 2) d,
          realizationClassesEquiv r hk (ZMod 2) d (QuotientAddGroup.mk ζ) =
            QuotientAddGroup.mk ⟨ofValues c, h⟩ := by
  obtain ⟨q, rfl⟩ : ∃ q, d = q + 1 := ⟨d - 1, by omega⟩
  obtain ⟨T, hT⟩ := exists_isDeformation (r := r) hk q
  obtain ⟨G, U, -, hGU, hG⟩ := hT.exists_next
  have hdG : ∀ y, offBasePart (base r) q (singularBoundary r.Realization q (G y)) =
      realizationChain r hk q (vertexBoundary F k q y) -
        offBaseBoundary (base r) q (T (vertexBoundary F k q y)) := fun y => by
    rw [← offBaseBoundary_part, ← offBaseBoundary_realizationChain, hGU, map_add, map_add,
      offBaseBoundary_offBaseBoundary]
    abel
  refine ⟨fun z => G (Finsupp.single z 1), fun z => ⟨(hG z).1, ?_, ?_⟩, fun ζ c η hη hζ => ?_⟩
  · refine mem_chainsWithin_of_offBasePart_mem (base r) (base_mem_part r) ?_
    exact (hdG _).symm ▸ hT.mem_part z
  · obtain ⟨φ, h0, h1, h2⟩ := exists_functional r hk z
    exact ⟨φ, h0, h1, by rw [← h2, ← sub_eq_zero, ← map_sub, h0 _ (hG z).2]⟩
  · have hb : ∀ y, ζ.1 (offBaseBoundary (base r) (q + 1) y) = 0 := fun y => by
      rw [← ofBasis_d (hδ := offBaseBoundary_offBaseBoundary (base r))]
      exact mem_cocycles.1 ζ.2 y
    let e : (VertexIndex F k q →₀ ℤ) →+ ZMod 2 := ζ.1.comp T +
      (η.comp (offBaseLift (base r) q)).comp
        (realizationChain r hk q - (offBaseBoundary (base r) q).comp T)
    have he : ζ.1.comp (realizationChain r hk (q + 1)) =
        e.comp (vertexBoundary F k q) + ofValues c := by
      refine Finsupp.addHom_ext' fun z => AddMonoidHom.ext_int ?_
      have h := hη _ (offBaseLift_part_sub_mem (base r) (singularBoundary r.Realization q
        (G (Finsupp.single z 1))))
      rw [hdG, map_sub, sub_eq_zero] at h
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, AddMonoidHom.sub_apply,
        Finsupp.singleAddHom_apply, ofValues_single, one_smul, e]
      rw [h, hGU, map_add, map_add, hb, hζ z, add_zero, add_assoc, add_comm (c z)]
      rfl
    rw [← basedD_succ (vertexBoundary F k) q, ← sub_eq_iff_eq_add'] at he
    refine ⟨he ▸ sub_mem ((realizationHom r hk).comp_mem_cocycles ζ.2) (mem_cocycles.2 fun b => ?_),
      QuotientAddGroup.eq_iff_sub_mem.2 (mem_coboundaries.2 ⟨e, ?_⟩)⟩
    · exact (congrArg e ((vertexComplex (cubicalBoundary_cubicalBoundary r hk)).d_d
        (q + 2) (q + 1) q b)).trans (map_zero e)
    · exact sub_eq_of_eq_add (sub_eq_iff_eq_add'.1 he)

end Published3.Links.CellularClasses
