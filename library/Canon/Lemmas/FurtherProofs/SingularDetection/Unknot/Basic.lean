/-
The reduced homology of the unknot.
-/
import Canon.InstantonFloer.Natural
import Canon.Knot.Complement
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.InstantonFloer.GreatDisk
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.DifferentialSquare
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Homology
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Independence
import Canon.Lemmas.FurtherProofs.SingularDetection.ArcLinks
import Canon.Lemmas.FurtherProofs.SingularDetection.Disks
import Canon.Lemmas.FurtherProofs.SingularDetection.Hopf
import Canon.Lemmas.FurtherProofs.SingularForms.Presents
import Canon.Lemmas.FurtherProofs.SingularForms.Transport
import Canon.Lemmas.FurtherProofs.SingularSigns.Slices

/-!
# The reduced homology of the unknot

* `SingularInstanton.nonempty_reducedHomology_equiv_int`: the reduced homology of the unknot.
* `SingularInstanton.nonempty_homologyOfBoundary_equiv`: isomorphic complexes have isomorphic
  homology.
* `SingularInstanton.exists_presents_equiv_homology`: the homology of a link with an arc is that of
  a slice.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate
open Set SingularInstanton

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace SingularInstanton

open FurtherProofs.Orbifold

section

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A₀ A₀' : Form}

/-- Isomorphic complexes have isomorphic homology. -/
theorem nonempty_homologyOfBoundary_equiv {C C' : Type} [AddCommGroup C] [AddCommGroup C']
    {d : C →+ C} {d' : C' →+ C'} (e : C ≃+ C') (h : ∀ x, e (d x) = d' (e x)) :
    Nonempty (homologyOfBoundary d ≃+ homologyOfBoundary d') := by
  have h1 : d.ker.map (e : C →+ C') = d'.ker := by
    ext y
    simp only [AddSubgroup.mem_map, AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (h x).symm.trans ((congrArg e hx).trans (map_zero e))
    · exact fun hy => ⟨e.symm y, e.injective (by simp [h, hy]), by simp⟩
  let f : d.ker ≃+ d'.ker := (e.addSubgroupMap d.ker).trans (AddEquiv.addSubgroupCongr h1)
  refine ⟨QuotientAddGroup.congr _ _ f ?_⟩
  ext ⟨y, hy⟩
  simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨z, hz⟩, h2⟩
    have h3 : e x = y := congrArg Subtype.val h2
    exact ⟨e z, by rw [← h, hz, h3]⟩
  · rintro ⟨z, hz⟩
    have h3 : e (d (e.symm z)) = y := by rw [h, e.apply_symm_apply, hz]
    exact ⟨⟨d (e.symm z), e.injective (by rw [h, h3, map_zero]; exact hy)⟩, ⟨_, rfl⟩,
      Subtype.ext h3⟩

/-- The homology of a link with an arc is that of a slice. -/
theorem exists_presents_equiv_homology (a : AuxData Γ A₀) (J : TangentField Γ.link) :
    ∃ N : FloerSlice, N.bundle.Presents Γ ∧
      Nonempty (homologyOfBoundary (floerDifferential a J) ≃+ N.homology) := by
  obtain ⟨N, hN, e, he⟩ := exists_presents a J
  exact ⟨N, hN, nonempty_homologyOfBoundary_equiv e he⟩

end

/-- **The reduced homology of the unknot** is infinite cyclic. -/
theorem nonempty_reducedHomology_equiv_int
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.unknot.toSphere) {t : ℝ} {v : TangentSpace (𝓡 3) (K 0 t)} {A₀ : Form}
    (D : MeridianDisk K 0 t v) (a : AuxData D.arcLink A₀) (J : TangentField D.arcLink.link) :
    Nonempty (reducedHomology D a J ≃+ ℤ) := by
  obtain ⟨Φ, hΦ, hc, hd⟩ := MeridianDisk.exists_diffeomorph_link hK D greatDisk
  obtain ⟨hl, ha⟩ := image_arcLink hc hd
  obtain ⟨N, hN, ⟨e⟩⟩ := exists_presents_equiv_homology a J
  obtain ⟨N', hN', ⟨e'⟩⟩ := exists_presents_greatDisk
  obtain ⟨f⟩ := FloerSlice.nonempty_equiv_of_presents (hN.map hΦ hl ha) hN'
  exact ⟨e.trans (f.trans e')⟩

end SingularInstanton
