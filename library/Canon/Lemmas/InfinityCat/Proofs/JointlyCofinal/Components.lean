import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.EquivalentMaps
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.Proofs.JointlyCofinal.AbsoluteColimit
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.StableFamilies

/-!
# Colimits of families in a symmetric monoidal infinity-category

Let `q` be symmetric monoidal and `d` a diagram of families `(X_j)`, whose component `X_j` factors
through a functor `Ψ j` to a category with a terminal object.  If every `Ψ j` is cofinal, `d` has a
colimit.  The functor associated to a map `φ` of pointed finite sets preserves it as soon as, for
every point `i` of the target, the `Ψ j` with `φ j = i` are jointly cofinal: the members that are
multiplied with each other have an absolute colimit.  No colimit is asked to be compatible with the
tensor product.

## Main results

* `InfinityCat.exists_isColimitCylinder_of_cofinal`
* `InfinityCat.preservesColimitOf_of_jointlyCofinal`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace SSet

variable {ι : Type} {P : ι → SSet.{u}} [∀ i, Quasicategory (P i)] {K X Y : SSet.{u}}
  [Quasicategory X] {π : ∀ i, X ⟶ P i} (hπ : IsCategoricalEquivalence_o (Pi.lift π))

include hπ

/-- A diagram in a product has a colimit if its components have one. -/
theorem exists_isColimitCylinder_of_pi {d : K ⟶ X}
    (h : ∀ i, ∃ k z, ι₀ ≫ k = d ≫ π i ∧ IsColimitCylinder k z) :
    ∃ k z, ι₀ ≫ k = d ∧ IsColimitCylinder k z := by
  choose k' z' hk₀ hk using h
  have hk₁ : ∀ i, ι₁ ≫ k' i = const (z' i) := fun i ↦ by
    obtain ⟨H, e, -⟩ := (hk i).exists_homotopy
    exact e ▸ H.h₁
  obtain ⟨k, z, hkd, hz, hg⟩ := exists_cylinder_of_pi hπ d k' z' hk₁
    (fun i ↦ Homotopy.ofCylinder (Homotopy.constant (d ≫ π i)).h
      ((Homotopy.constant (d ≫ π i)).h₀.trans (by rw [Pi.lift_π]))
      ((Homotopy.constant (d ≫ π i)).h₁.trans (hk₀ i).symm))
    fun i x ↦ isEquivalenceEdge_of_edge_eq (e := (Homotopy.constant (d ≫ π i)).track x) rfl
      (Homotopy.isInvertible_constant (d ≫ π i) x)
  refine ⟨k, z, hkd, IsColimitCylinder.of_pi hπ hz fun i ↦ ?_⟩
  have h := hg i (𝟙 _) (by rw [Category.comp_id]; exact hk i)
  rwa [Category.comp_id] at h

/-- The projections of a product preserve colimits. -/
theorem preservesColimitOf_pi (d : K ⟶ X) (i : ι) : PreservesColimitOf (π i) d :=
  fun k z _ hk ↦ by
    obtain ⟨H, e, -⟩ := id hk.exists_homotopy
    exact (isColimitCylinder_iff_pi hπ (e ▸ H.h₁)).1 hk i

/-- A map to a product preserves the colimits that its components preserve. -/
theorem preservesColimitOf_of_pi {d : K ⟶ Y} {g : Y ⟶ X}
    (h : ∀ i, PreservesColimitOf (g ≫ π i) d) : PreservesColimitOf g d := fun k z hk₀ hk ↦ by
  obtain ⟨H, e, -⟩ := id hk.exists_homotopy
  refine (isColimitCylinder_iff_pi hπ ?_).2 fun i ↦ ?_
  · rw [← Category.assoc, ← e, H.h₁, const_comp]
  · have := h i k z hk₀ hk
    rwa [← Category.assoc] at this

end SSet

namespace InfinityCat

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} [hq : IsSymmetricMonoidal q] {K : Type u}
  [Category.{0} K] {m n : ℕ} {P : Fin m → Type u} [∀ j, Category.{0} (P j)] {t : ∀ j, P j}
  (ht : ∀ j, IsTerminal (t j)) (Ψ : ∀ j, K ⥤ P j)
  (θ : ∀ j, nerve (P j) ⟶ (fibre q (NFin.pt 1) : SSet.{u}))
  {d : nerve K ⟶ (fibre q (NFin.pt m) : SSet.{u})}
  (hd : ∀ j {E}, IsAssociatedFunctor q (NFin.rho m j) E →
    AreNaturallyEquivalent (d ≫ E) (nerveMap (Ψ j) ≫ θ j))

include hq ht hd

/-- **A diagram of families whose components factor through cofinal functors** to categories with a
terminal object has a colimit. -/
theorem exists_isColimitCylinder_of_cofinal (hΨ : ∀ j, IsCofinal (nerveMap (Ψ j))) :
    ∃ k z, ι₀ ≫ k = d ∧ IsColimitCylinder k z := by
  have := hq.isCoCartesianFibration.1
  have : ∀ v, Quasicategory (fibre q v : SSet.{u}) := fun _ ↦ quasicategory_fibre _ _
  obtain ⟨E, hE, hEe⟩ := hq.segal m
  refine exists_isColimitCylinder_of_pi ((isEquivalence_iff_isCategoricalEquivalence _).1 hEe)
    fun j ↦ ?_
  exact ((hasAbsoluteColimit_nerveMap_comp (hΨ j) (ht j) (θ j)).congr
    (hd j (hE j)).symm.areEquivalentMaps).1

/-- **The functor associated to a map of pointed finite sets** preserves the colimit of a diagram of
families whose components factor through categories with a terminal object, if the functors to them
are jointly cofinal for the points that the map identifies. -/
theorem preservesColimitOf_of_jointlyCofinal (φ : FinPtd.of.{u} m ⟶ FinPtd.of n)
    (hφ : ∀ i : Fin n,
      IsCofinal (nerveMap (Functor.pi' fun j : {j // φ j = some i} ↦ Ψ j.1)))
    {G : (fibre q (NFin.pt m) : SSet.{u}) ⟶ fibre q (NFin.pt n)}
    (hG : IsAssociatedFunctor q (nerve.edgeMk φ) G) : PreservesColimitOf G d := by
  classical
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : ∀ v, Quasicategory (fibre q v : SSet.{u}) := fun _ ↦ quasicategory_fibre _ _
  obtain ⟨E, hE, hEe⟩ := hq.segal m
  obtain ⟨E', hE', hE'e⟩ := hq.segal n
  have hEc := (isEquivalence_iff_isCategoricalEquivalence _).1 hEe
  refine preservesColimitOf_of_pi ((isEquivalence_iff_isCategoricalEquivalence _).1 hE'e)
    fun i ↦ ?_
  -- the members over `i`
  let J := {j // φ j = some i}
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let σ : FinPtd.of.{u} m ⟶ FinPtd.of (Fintype.card J) := fun j ↦
    if h : φ j = some i then some (e ⟨j, h⟩) else none
  have hσ : ∀ j : J, σ j.1 = some (e j) := fun j ↦ dif_pos j.2
  have hσi : FinPtd.IsInert σ := fun z ↦ by
    obtain ⟨j, rfl⟩ := e.surjective z
    refine ⟨j.1, hσ j, fun j' h ↦ ?_⟩
    by_cases h' : φ j' = some i
    · exact congrArg Subtype.val (e.injective (Option.some.inj ((hσ ⟨j', h'⟩).symm.trans h)))
    · exact absurd ((dif_neg h').symm.trans h) nofun
  have hσρ : ∀ j : J, σ ≫ FinPtd.rho _ (e j) = FinPtd.rho m j.1 := fun j ↦
    FinPtd.IsInert.comp_rho (α := fun _ : PUnit.{u + 1} ↦ σ) (c := PUnit.unit) hσi (hσ j)
  have hσφ : σ ≫ FinPtd.fold _ = φ ≫ FinPtd.rho n i := by
    funext j
    change (σ j).bind (FinPtd.fold _) = (φ j).bind (FinPtd.rho n i)
    by_cases h : φ j = some i
    · rw [hσ ⟨j, h⟩, h]
      exact (if_pos rfl).symm
    · rw [show σ j = none from dif_neg h]
      rcases h' : φ j with _ | i'
      · rfl
      · exact (if_neg fun h₀ ↦ h (h'.trans (congrArg some h₀))).symm
  obtain ⟨S, hS⟩ : ∃ S : (fibre q (NFin.pt m) : SSet.{u}) ⟶ fibre q (NFin.pt (Fintype.card J)),
      IsAssociatedFunctor q (nerve.edgeMk σ) S := hc.exists_isAssociatedFunctor _
  obtain ⟨A, hA⟩ := hc.exists_isAssociatedFunctor (NFin.fold.{u} (Fintype.card J))
  obtain ⟨H, hH⟩ : ∃ H : (fibre q (NFin.pt m) : SSet.{u}) ⟶ fibre q (NFin.pt 1),
      IsAssociatedFunctor q (nerve.edgeMk (φ ≫ FinPtd.rho n i)) H :=
    hc.exists_isAssociatedFunctor _
  obtain ⟨F, hF, hFe⟩ := hq.segal (Fintype.card J)
  have hFc := (isEquivalence_iff_isCategoricalEquivalence _).1 hFe
  have hSF : ∀ j : J, AreNaturallyEquivalent (S ≫ F (e j)) (E j.1) := fun j ↦
    IsAssociatedFunctor.areNaturallyEquivalent_comp hc (hσρ j) hS (hF _) (hE j.1)
  have hSA : AreNaturallyEquivalent (S ≫ A) H :=
    IsAssociatedFunctor.areNaturallyEquivalent_comp hc hσφ hS hA hH
  have hGE : AreNaturallyEquivalent (G ≫ E' i) H :=
    IsAssociatedFunctor.areNaturallyEquivalent_comp hc rfl hG (hE' i) hH
  refine PreservesColimitOf.congr_map (PreservesColimitOf.comp (g := S) (h := A) ?_ ?_)
    (hSA.trans hGE.symm).areEquivalentMaps
  · refine preservesColimitOf_of_pi hFc fun z ↦ ?_
    obtain ⟨j, rfl⟩ := e.surjective z
    exact (preservesColimitOf_pi hEc d j.1).congr_map (hSF j).symm.areEquivalentMaps
  · obtain ⟨Θ, hΘ⟩ := hFc.exists_areEquivalentMaps
      (Pi.lift fun z ↦ nerveMap (Pi.eval (fun j : J ↦ P j.1) (e.symm z)) ≫ θ (e.symm z).1)
    have hJ := hasAbsoluteColimit_nerveMap_comp (hφ i)
      (t := fun j : J ↦ t j.1) (.ofUniqueHom (fun X j ↦ (ht j.1).from (X j))
        fun _ _ ↦ funext fun j ↦ (ht j.1).hom_ext _ _) Θ
    refine (hJ.congr (AreEquivalentMaps.of_postcomp hFc (.pi fun z ↦ ?_))).2 A
    obtain ⟨j, rfl⟩ := e.surjective z
    have h₁ : AreEquivalentMaps (Θ ≫ F (e j))
        (nerveMap (Pi.eval (fun j : J ↦ P j.1) j) ≫ θ j.1) := by
      have := hΘ.postcomp (Pi.π _ (e j))
      rw [Category.assoc, Pi.lift_π, Pi.lift_π] at this
      rwa [e.symm_apply_apply] at this
    have h₂ : AreEquivalentMaps (d ≫ S ≫ F (e j)) (nerveMap (Ψ j.1) ≫ θ j.1) :=
      ((hSF j).comp_left d).areEquivalentMaps.trans (hd j.1 (hE j.1)).areEquivalentMaps
    simp only [Category.assoc, Pi.lift_π]
    exact (h₁.precomp (nerveMap (Functor.pi' fun j : J ↦ Ψ j.1))).trans h₂.symm

end InfinityCat
