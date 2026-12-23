import Canon.HigherFusion.Condensation.Envelope.Proofs

/-!
# The functor to the identity monads

For a locally condensation complete category `C` the functor `X ↦ (X, id_X, …)` into the
condensation monads and bimodules of `C` is fully faithful, and it is an equivalence exactly when
`C` has all condensates.

## Main results

* `HigherFusion.Condensation.isFullyFaithful_identityMonads`
* `HigherFusion.Condensation.isDwyerKanEquivalence_identityMonads_iff`
-/

universe u

open CategoryTheory Simplicial Opposite Limits
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

/-- Two out of three: if `g` and `f ≫ g` are Dwyer–Kan equivalences of n-fold Segal spaces, so
is `f`. -/
theorem isDwyerKanEquivalence_of_comp {n : ℕ} {X Y Z : NUpleSimplicialSpace.{u} n} {f : X ⟶ Y}
    {g : Y ⟶ Z} (hg : IsDwyerKanEquivalence g) (hfg : IsDwyerKanEquivalence (f ≫ g))
    (hY : IsNFoldSegal Y) (hZ : IsNFoldSegal Z) : IsDwyerKanEquivalence f := by
  induction n with
  | zero => exact IsWeakEquivalence.of_comp_right hg hfg
  | succ n ih =>
    refine ⟨fun y => ?_, fun x x' => ?_⟩
    · obtain ⟨x, hx⟩ := hfg.1 (objMap g y)
      exact ⟨x, hg.isEquivalentObj_of_map_of_isNFoldSegal hY hZ hx⟩
    · have h := hfg.2 x x'
      rw [homSpaceMap_comp] at h
      exact ih (hg.2 _ _) h (hY.homSpace _ _) (hZ.homSpace _ _)

variable {n : ℕ}

/-- If `g` and `f ≫ g` are fully faithful maps of n-fold Segal spaces, so is `f`. -/
theorem isFullyFaithful_of_comp_of_isFullyFaithful {X Y Z : NUpleSimplicialSpace.{u} (n + 1)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hg : IsFullyFaithful g) (h : IsFullyFaithful (f ≫ g))
    (hY : IsNFoldSegal Y) (hZ : IsNFoldSegal Z) : IsFullyFaithful f := fun x x' => by
  have h' := h x x'
  rw [homSpaceMap_comp] at h'
  exact isDwyerKanEquivalence_of_comp (hg _ _) h' (hY.homSpace _ _) (hZ.homSpace _ _)

/-- The identity monads are compared with an extension `f` of `C`, fully faithful with values
exhausted by condensates: they are fully faithful too, and an equivalence exactly when `f` is. -/
theorem identityMonads_of_extension {C K : InftyNCat.{u} (n + 1)} (f : C ⟶ K)
    (hf : IsFullyFaithful f.hom) (he : CondensatesExhaust f.hom)
    (cK : IsCondensationComplete K.space) :
    IsFullyFaithful (identityMonads C.space) ∧
      (IsDwyerKanEquivalence (identityMonads C.space) ↔ IsDwyerKanEquivalence f.hom) := by
  have hU := restrictionEquivalence.{u} n
  have hC := C.property
  have hK := K.property
  obtain ⟨ρ, hρ⟩ := exists_postcomp_restrictObjects f.hom stringsPoints
    (𝟙 (monadsAndBimodules C.space))
  obtain ⟨v, hv, hv'⟩ := exists_identityChains f.hom ρ (hρ.trans (Category.id_comp _))
  let τ := chainsToStrings f.hom
  let σ := chainsToShapes f.hom
  let q := toCells (K := K.space) (imageComponents f.hom)
  let F := mapsFromPostcomp (representableFunctor.{u} (n + 1)) f.hom
  have hτ := isWeakEquivalence_chainsToStrings (f := f.hom) hU hK cK
  have hσ := isWeakEquivalence_chainsToShapes (f := f.hom) hK
  have hρ' := isWeakEquivalence_of_comp_ι hC hK hf ρ (hρ.trans (Category.id_comp _))
  have hraw := isNFoldSegal_monadsAndBimodules hU hC hK hf cK
  have hQ := isNFoldSegal_restrictBimoduleShape (n := n) hK (imageComponents f.hom)
  have kR {A : (Fin (n + 1) → SimplexCategory) ⥤ NUpleSimplicialSpace.{u} (n + 1)}
      (α : vertexPoints.{u} n ⟶ A) := kanComplex_restrictObjects hK α (imageComponents f.hom)
  have hT := (isNFoldSegal_iff_of_levelwise σ (kR _) (kR _) hσ).2 hQ
  have hS := (isNFoldSegal_iff_of_levelwise τ (kR _) (kR _) hτ).1 hT
  have hA := isCompleteNFoldSegal_mapsFrom_representable (N := n + 1) hK
  have hA' := isCompleteNFoldSegal_mapsFrom_representable (N := n + 1) hC
  have hB := isCompleteNFoldSegal_mapsFrom_cells hC
  have hq : IsDwyerKanEquivalence q := isDwyerKanEquivalence_toCells hK _ fun z =>
    let ⟨a, ha⟩ := he z
    ⟨objMap f.hom a, ⟨a, rfl⟩, ha⟩
  have hrB := isWeakEquivalence_precomp_cellsUnit hC
  let r := mapsFromPrecomp (pushout.inl (vertexFacesι.{u} n) (vertexFacesCollapse.{u} n) ≫
    walkingCellsUnit.{u} n) C.space
  have kC := fun L => hC.2.1 (unop L)
  have kK := fun L => hK.2.1 (unop L)
  have kM A : ∀ J, SSet.KanComplex ((mapsFrom A K.space).obj J) := kanComplex_mapsFrom A kK
  have kM' A : ∀ J, SSet.KanComplex ((mapsFrom A C.space).obj J) := kanComplex_mapsFrom A kC
  -- `f` is its action `F` on cells, preceded by the equivalence `r`
  have hrF : IsDwyerKanEquivalence f.hom ↔ IsDwyerKanEquivalence (r ≫ F) :=
    (isDwyerKanEquivalence_iff_of_levelwise (toMapsFromCells_naturality f.hom) hC.1 hK.1 hA'.1 hA.1
      (isWeakEquivalence_toMapsFromCells C.space) (isWeakEquivalence_toMapsFromCells K.space)
      kC kK (kM' _) (kM _)).trans
    (isDwyerKanEquivalence_iff_of_levelwise (a := r) (b := 𝟙 _) (Category.comp_id _) hB.1 hA.1
      hA'.1 hA.1 hrB (fun _ => isWeakEquivalence_id _) (kM' _) (kM _) (kM' _) (kM _)).symm
  have hcl := isDwyerKanEquivalence_of_forall_isWeakEquivalence (toMapsFromCells C.space) kC (kM' _)
    (isWeakEquivalence_toMapsFromCells C.space)
  have hr := isDwyerKanEquivalence_of_forall_isWeakEquivalence r (kM' _) (kM' _) hrB
  have hfF : IsFullyFaithful (r ≫ F) := isFullyFaithful_comp hA.1 hr.2
    (isFullyFaithful_of_comp _ F hcl hC.1 hA' hA (toMapsFromCells_naturality f.hom ▸
      (isFullyFaithful_comp_iff f.hom _ hC.1 hK.1 hA.1
        (isWeakEquivalence_toMapsFromCells K.space)).1 hf))
  -- the chains of identities `v` lie over both
  have hσq : IsDwyerKanEquivalence (σ ≫ q) := (isDwyerKanEquivalence_of_forall_isWeakEquivalence σ
    (kR _) (kR _) hσ).comp_of_isNFoldSegal hq hA.1
  have hτ' := isDwyerKanEquivalence_of_forall_isWeakEquivalence τ (kR _) (kR _) hτ
  have hρ'' := isDwyerKanEquivalence_of_forall_isWeakEquivalence ρ (kM' _) (kR _) hρ'
  have hvF : IsFullyFaithful v :=
    isFullyFaithful_of_comp_of_isFullyFaithful hσq.2 (hv'.symm ▸ hfF) hT hA.1
  refine ⟨isFullyFaithful_of_comp_of_isFullyFaithful hρ''.2
    (hv ▸ isFullyFaithful_comp hS hvF hτ'.2) hraw hS, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h' : IsDwyerKanEquivalence (v ≫ τ) := hv.symm ▸ h.comp_of_isNFoldSegal hρ'' hS
    exact hrF.2 (hv' ▸ (isDwyerKanEquivalence_of_comp hτ' h' hT hS).comp_of_isNFoldSegal hσq hA.1)
  · have h' : IsDwyerKanEquivalence (v ≫ σ ≫ q) := hv'.symm ▸ hrF.1 h
    exact isDwyerKanEquivalence_of_comp hρ''
      (hv ▸ (isDwyerKanEquivalence_of_comp hσq h' hT hA.1).comp_of_isNFoldSegal hτ' hS) hraw hS

variable (C : InftyNCat.{u} (n + 1))

/-- **The functor `X ↦ (X, id_X, …)` is fully faithful** for every locally condensation complete
category `C`. -/
theorem isFullyFaithful_identityMonads (hC : IsLocallyCondensationComplete C.space) :
    IsFullyFaithful (identityMonads C.space) := by
  obtain ⟨K, f, hf, he, cK⟩ := exists_extension C hC
  exact (identityMonads_of_extension f hf he cK).1

/-- **The functor `X ↦ (X, id_X, …)` is an equivalence exactly when `C` has all condensates**, for
every locally condensation complete category `C`. -/
theorem isDwyerKanEquivalence_identityMonads_iff (hC : IsLocallyCondensationComplete C.space) :
    IsDwyerKanEquivalence (identityMonads C.space) ↔ IsCondensationComplete C.space := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨K, f, hf, he, cK⟩ := exists_extension C hC
    have hw := (identityMonads_of_extension f hf he cK).2.1 h
    exact (isCondensationComplete_iff_of_levelwise f.hom C.property K.property
      (hw.isWeakEquivalence_app_of_isCompleteNFoldSegal C.property K.property)).2 cK
  · obtain ⟨hf, he⟩ := isFullyFaithful_condensatesExhaust_id C.space
    exact (identityMonads_of_extension (𝟙 C) hf he h).2.2 (isDwyerKanEquivalence_id_hom C.space)

end HigherFusion.Condensation
