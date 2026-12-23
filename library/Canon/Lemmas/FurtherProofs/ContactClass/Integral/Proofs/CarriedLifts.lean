/-
Moves that carry the generators of a diagram to those of another one lift to the integers.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.SignedPerturbation
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Proofs.DataEdges

/-!
# Diffeomorphisms and regular choices over the integers

The tautological map of a diffeomorphism isotopic to the identity and the map of a change through
regular choices send each generator to its image.  For corresponding orientations the coefficients
of the differentials over the integers are the same.  So these maps lift to the integers.

## Main results

* `FurtherProofs.ContactClass.isSignedLift_of_isTautologicalMap`: diffeomorphisms.
* `FurtherProofs.ContactClass.isSignedLift_of_sameGenerators`: changes through regular choices.
* `FurtherProofs.ContactClass.hasSignedLift_of_isTautologicalMap`,
  `FurtherProofs.ContactClass.exists_hasSignedLift_of_isImage`,
  `FurtherProofs.ContactClass.exists_hasSignedLift_of_joined`: moves of vertices.
-/

open scoped Manifold ContDiff Polynomial
open Set Function HeegaardFloer FloerAnalysis FurtherProofs.FloerNaturality StatementNotions
open FloerAnalysis.AnalyticBridge (data)

noncomputable section

namespace FurtherProofs.ContactClass

/-- The map that matches the generators by a bijection has coefficients one and zero. -/
theorem levelMap_of_equiv {R G G' : Type*} [CommRing R] (e : G ≃ G') {F : G → G' → ℤ → R}
    (h1 : ∀ x, F x (e x) 0 = 1) (h0 : ∀ x y n, ¬(n = 0 ∧ y = e x) → F x y n = 0) (L : Set ℤ) :
    levelMap F L = Finsupp.lmapDomain R R (Prod.map e id : G × L → G' × L) := by
  refine Finsupp.lhom_ext fun p c => ?_
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, levelMap,
    Finsupp.linearCombination_single, finsum_eq_single _ (e p.1, p.2)]
  · simp [h1, Prod.map]
  · rintro ⟨y, j⟩ hne
    refine Finsupp.single_eq_zero.2 (h0 _ _ _ fun ⟨hj, hy⟩ => hne (Prod.ext hy (Subtype.ext ?_)))
    exact (sub_eq_zero.1 hj).symm

/-- The inverse of an isomorphism that matches the generators matches them backwards. -/
theorem inducesOnHomology_symm {G G' : Type*} {L : Set ℤ} {c : G → G → ℤ → ZMod 2}
    {c' : G' → G' → ℤ → ZMod 2} {r : G → G' → Prop} (e : G ≃ G') (he : ∀ x y, r x y ↔ y = e x)
    {m : levelHomology c L ≃ₗ[(ZMod 2)[X]] levelHomology c' L}
    (h : InducesOnHomology (levelMap (pointCoefficient r) L) m.toLinearMap) :
    InducesOnHomology (levelMap (pointCoefficient fun y x => r x y) L) m.symm.toLinearMap := by
  rw [levelMap_pointCoefficient_equiv e he] at h
  rw [levelMap_pointCoefficient_equiv e.symm fun y x => (he x y).trans
    ⟨fun h => by simp [h], fun h => by simp [h]⟩]
  set φ := Finsupp.lmapDomain (ZMod 2) (ZMod 2) (Prod.map e id : G × L → G' × L)
  set ψ := Finsupp.lmapDomain (ZMod 2) (ZMod 2) (Prod.map e.symm id : G' × L → G × L)
  have h₁ : ψ ∘ₗ φ = LinearMap.id := Finsupp.lhom_ext fun p c => by simp [φ, ψ, Prod.map]
  have h₂ : φ ∘ₗ ψ = LinearMap.id := Finsupp.lhom_ext fun p c => by simp [φ, ψ, Prod.map]
  have hback : ∀ {u u'}, φ ∘ₗ u = u' ∘ₗ φ → ψ ∘ₗ u' = u ∘ₗ ψ := fun {u u'} hu => by
    rw [← LinearMap.id_comp (u ∘ₗ ψ), ← h₁, LinearMap.comp_assoc, ← LinearMap.comp_assoc ψ u φ, hu,
      LinearMap.comp_assoc, h₂, LinearMap.comp_id]
  obtain ⟨m', hm'⟩ := exists_inducesOnHomology (hback h.1) (hback h.2.1)
  have h₃ : m' ∘ₗ m.toLinearMap = LinearMap.id := (hm'.comp h).unique (h₁ ▸ .id)
  have h₄ : m.symm.toLinearMap = m' := LinearMap.ext fun v => by
    simpa using (LinearMap.congr_fun h₃ (m.symm v)).symm
  exact h₄ ▸ hm'

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
  {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}
  {T : Set D.Generator} {T' : Set D'.Generator}
  {m : D.homology J f (D.spinGenerators s) ≃ₗ[(ZMod 2)[X]] D'.homology J' f (D'.spinGenerators s)}

/-- **Matched generators with the same coefficients**: the map that matches them lifts. -/
theorem isSignedLift_of_equiv {r : D.spinGenerators s → D'.spinGenerators s → Prop}
    (e : D.spinGenerators s ≃ D'.spinGenerators s) (he : ∀ x y, r x y ↔ y = e x)
    {μ : D.Orientations → D'.Orientations} (hμ : KeepsDifferences s μ)
    (hc : ∀ or x y n, orientedCount (μ or) J' (e x) (e y) n = orientedCount or J x y n)
    (hm : InducesOnHomology (levelMap (pointCoefficient r) f.levels) m.toLinearMap)
    (hT : ∀ x y, r x y → x.1 ∈ T → y.1 ∈ T') : IsSignedLift T T' m := by
  classical
  let F : D.spinGenerators s → D'.spinGenerators s → ℤ → ℤ :=
    fun x y n => if n = 0 ∧ y = e x then 1 else 0
  refine ⟨μ, hμ, fun or => ?_⟩
  obtain ⟨m', hm', hb⟩ :=
    FloerTheory.NaturalityStabilisation.exists_bijective_inducesOnHomology_equiv e (hc or) f.levels
  rw [← levelMap_of_equiv e (F := F) (by simp [F]) (fun x y n h => if_neg h)] at hm'
  have hF : (fun x y n => (F x y n : ZMod 2)) = pointCoefficient r :=
    funext₂ fun x y => funext fun n => by simp [F, pointCoefficient, he]
  refine exists_lift_of_coefficients (F := F) (fun x y i _ => (finite_singleton i).subset ?_) hb hm'
    (hF ▸ hm) fun x y hx hy i _ j _ => if_neg fun h => hy (hT x y ((he x y).2 h.2) hx)
  exact fun k hk => by_contra fun h => hk.2 (if_neg fun h' => h (sub_eq_zero.1 h'.1).symm)

/-- **Diagrams that have the same signs**: the map that matches the generators and its inverse
lift. -/
theorem isSignedLift_of_haveSameSigns {hd : 0 < D.genus + 1 - 1} {hd' : 0 < D'.genus + 1 - 1}
    {r : D.spinGenerators s → D'.spinGenerators s → Prop}
    (e : D.spinGenerators s ≃ D'.spinGenerators s) (he : ∀ x y, r x y ↔ y = e x)
    (H : HaveSameSigns (placedSet D hd (D.spinGenerators s))
          (placedSet D' hd' (D'.spinGenerators s)) J J' (fun x : D.spinGenerators s => x.1)
          (fun x => (e x).1) ∧
        HaveSameSigns (placedSet D' hd' (D'.spinGenerators s))
          (placedSet D hd (D.spinGenerators s)) J' J (fun x => (e x).1)
          fun x : D.spinGenerators s => x.1)
    (hJ : (data D hd).IsPath J) (hJ' : (data D' hd').IsPath J')
    (hm : InducesOnHomology (levelMap (pointCoefficient r) f.levels) m.toLinearMap)
    (hT : ∀ x y, r x y → (x.1 ∈ T ↔ y.1 ∈ T')) :
    IsSignedLift T T' m ∧ IsSignedLift T' T m.symm := by
  obtain ⟨μ, hμ, hc⟩ := H.1.exists_orientations (a := id) (b := e) hJ hJ'
  obtain ⟨ν, hν, hc'⟩ := H.2.exists_orientations (a := e) (b := id) hJ' hJ
  refine ⟨isSignedLift_of_equiv e he (fun _ _ => hμ) hc hm fun x y hxy => (hT x y hxy).1,
    isSignedLift_of_equiv e.symm (fun y x => (he x y).trans ⟨fun h => by simp [h],
      fun h => by simp [h]⟩) (fun _ _ => hν) (fun or x y n => ?_) (inducesOnHomology_symm e he hm)
      fun y x hxy => (hT x y hxy).2⟩
  have := hc' or (e.symm x) (e.symm y) n
  simpa only [id, e.apply_symm_apply] using this

/-- **Diffeomorphisms isotopic to the identity**: the tautological map and its inverse lift. -/
theorem isSignedLift_of_isTautologicalMap {d : BasedDiffeomorphism X X} (hid : d.IsIsotopicToId)
    (hd : 0 < D.genus + 1 - 1) (hd' : 0 < D'.genus + 1 - 1) (hJ : (data D hd).IsPath J)
    (hJ' : (data D' hd').IsPath J') (hm : IsTautologicalMap d f s s D J D' J' m.toLinearMap)
    (hT : ∀ h : D.Surface → D'.Surface,
      (∀ p, D'.inclusion (h p) = d.toDiffeomorph (D.inclusion p)) →
        ∀ (x : D.Generator) (y : D'.Generator), Carries h x.1 y.1 → (x ∈ T ↔ y ∈ T')) :
    IsSignedLift T T' m ∧ IsSignedLift T' T m.symm := by
  obtain ⟨hs, h, ht, hm⟩ := hm
  obtain ⟨e, he⟩ := FurtherTheory.Naturality.exists_equiv_spinGenerators hs ht.1 ht.2.1
  have hcar : ∀ x y, Carries h x.1.1 y.1.1 ↔ y = e x := fun x y =>
    ⟨fun hxy => Subtype.ext (Subtype.ext (Carries.unique hxy (he x))), by rintro rfl; exact he x⟩
  exact isSignedLift_of_haveSameSigns e hcar (haveSameSigns_of_isTransport hid hs ht hJ hJ' he) hJ
    hJ' hm fun x y => hT h (congrFun ht.1.2.2.2.1) x.1 y.1

/-- **Changes through regular choices**: the map `[x, i] ↦ [x, i]` and its inverse lift. -/
theorem isSignedLift_of_sameGenerators (hd : 0 < D.genus + 1 - 1) (hd' : 0 < D'.genus + 1 - 1)
    (hJ : (data D hd).IsPath J) (hJ' : (data D' hd').IsPath J')
    (hp : AreJoinedByRegularChoices s D J D' J') {h : D.Surface ≃ₜ D'.Surface}
    (hI : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D D' h)
    (hm : InducesOnHomology (sameGenerators f s h) m.toLinearMap)
    (hT : ∀ h : D.Surface → D'.Surface, (∀ p, D'.inclusion (h p) = D.inclusion p) →
      ∀ (x : D.Generator) (y : D'.Generator), Carries h x.1 y.1 → (x ∈ T ↔ y ∈ T')) :
    IsSignedLift T T' m ∧ IsSignedLift T' T m.symm := by
  obtain ⟨e, he⟩ := exists_equiv_spinGenerators s hI
  exact isSignedLift_of_haveSameSigns e he
    (haveSameSigns_of_joined hp hI fun x => (he x _).2 rfl) hJ hJ' hm
    fun x y => hT h (congrFun hI.2.2.2.1) x.1 y.1

section Vertices

variable {n n' : FloerVertex X f s}

/-- **Moves by diffeomorphisms isotopic to the identity** lift with their inverses, if the
generators in the given sets correspond. -/
theorem hasSignedLift_of_isTautologicalMap {d : BasedDiffeomorphism X X} (hid : d.IsIsotopicToId)
    (hg : 0 < n.diagram.genus) {m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
    (hm : IsTautologicalMap d f s s n.diagram n.path n'.diagram n'.path m.toLinearMap)
    {T : Set n.diagram.Generator} {T' : Set n'.diagram.Generator}
    (hT : ∀ h : n.diagram.Surface → n'.diagram.Surface,
      (∀ p, n'.diagram.inclusion (h p) = d.toDiffeomorph (n.diagram.inclusion p)) →
        ∀ (x : n.diagram.Generator) (y : n'.diagram.Generator), Carries h x.1 y.1 →
          (x ∈ T ↔ y ∈ T')) :
    HasSignedLift n T n' T' m ∧ HasSignedLift n' T' n T m.symm := by
  have hg' : 0 < n'.diagram.genus := by
    obtain ⟨-, h, ht, -⟩ := hm
    exact ht.1.1 ▸ hg
  exact isSignedLift_of_isTautologicalMap hid hg hg' n.mem_generic.1 n'.mem_generic.1 hm hT

/-- **Other records of one diagram** have a map that lifts with its inverse and keeps the classes on
the generators with points in given sets. -/
theorem exists_hasSignedLift_of_isImage (hg : 0 < n.diagram.genus)
    (h : n.IsImage (BasedDiffeomorphism.id X) n') :
    ∃ m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup, IsStepMap n n' m.toLinearMap ∧
      ∀ {κ : Type*} (W : κ → Set X.carrier),
        HasSignedLift n (meeting n.diagram W) n' (meeting n'.diagram W) m ∧
          HasSignedLift n' (meeting n'.diagram W) n (meeting n.diagram W) m.symm := by
  obtain ⟨m, hm, hb⟩ := exists_isTautologicalMap_id h
  exact ⟨.ofBijective m hb, .diffeomorphism _ (BasedDiffeomorphism.isIsotopicToId_id X) m hm,
    fun W => hasSignedLift_of_isTautologicalMap (m := .ofBijective m hb)
      (BasedDiffeomorphism.isIsotopicToId_id X) hg hm fun h hh x y hxy =>
        (mem_meeting_iff_of_carries hh W hxy).symm⟩

/-- **Changes through regular choices** have a map that lifts with its inverse and keeps the classes
on the generators with points in given sets. -/
theorem exists_hasSignedLift_of_joined (hg : 0 < n.diagram.genus)
    (h : AreJoinedByRegularChoices s n.diagram n.path n'.diagram n'.path) :
    ∃ m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup, IsStepMap n n' m.toLinearMap ∧
      ∀ {κ : Type*} (W : κ → Set X.carrier),
        HasSignedLift n (meeting n.diagram W) n' (meeting n'.diagram W) m ∧
          HasSignedLift n' (meeting n'.diagram W) n (meeting n.diagram W) m.symm := by
  obtain ⟨k, hk, m, hm, hb⟩ := exists_bijective_sameGenerators f h
  exact ⟨.ofBijective m hb, .perturbation h k hk m hm, fun W => isSignedLift_of_sameGenerators
    (m := .ofBijective m hb) hg (hk.1 ▸ hg) n.mem_generic.1 n'.mem_generic.1 h hk hm
      fun h hh x y hxy => (mem_meeting_iff_of_carries hh W hxy).symm⟩

end Vertices

end FurtherProofs.ContactClass

end
