import Canon.Lemmas.FurtherNotions.HilbertAction.LocalIsomorphisms
import Canon.Lemmas.FurtherNotions.HilbertAction.Scheme.EssentialImage
import Canon.Lemmas.FurtherNotions.HilbertAction.Scheme.ExactSequences
import Canon.Lemmas.FurtherNotions.HilbertAction.Scheme.Twist

/-!
# The K-theory of the equivariant coherent sheaves on the spaces of flags

The vector space `KTheory q t s` is the equivariant K-theory of the scheme of flags of ideals: the
universal one with a class for each equivariant coherent sheaf, such that the class is additive on
short exact sequences and the twist of the action by a character is the product with the character.

## Main definitions and results

* `Supplements.HilbertKTheory.IsSheafAdditive`: the additive functions on the sheaves.
* `Supplements.HilbertKTheory.isSheafAdditive_sheafClass`,
  `Supplements.HilbertKTheory.IsSheafAdditive.existsUnique_linearMap`: the universal one.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry ComplementaryLemmas

namespace Supplements.HilbertKTheory

open Functions Site

variable {s : Finset ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- An **additive function** on the equivariant coherent sheaves on a space of flags: it is additive
on short exact sequences, and for a twist by the character `q ^ a * t ^ b` it is multiplied by this
number. -/
structure IsSheafAdditive (q t : K) (e : EquivariantQcSheaf torus (flagOver s) → V) : Prop where
  eq_add {E F G : EquivariantQcSheaf torus (flagOver s)} (hE : Scheme.Modules.coherent E.sheaf)
    (hF : Scheme.Modules.coherent F.sheaf) (hG : Scheme.Modules.coherent G.sheaf) (f : E ⟶ F)
    (g : F ⟶ G) (w : f.hom ≫ g.hom = 0) (h : (ShortComplex.mk f.hom g.hom w).ShortExact) :
    e F = e E + e G
  eq_smul {E F : EquivariantQcSheaf torus (flagOver s)} (hE : Scheme.Modules.coherent E.sheaf)
    (hF : Scheme.Modules.coherent F.sheaf) {w : ℤ × ℤ} (h : IsTwist w E F) :
    e F = (q ^ w.1 * t ^ w.2) • e E

variable {q t : K}

/-- The class of an equivariant sheaf is an additive function. -/
theorem isSheafAdditive_sheafClass :
    IsSheafAdditive q t fun E : EquivariantQcSheaf torus (flagOver s) =>
      sheafClass q t (siteSections E) where
  eq_add {E F G} hE hF hG f g w h :=
    (isAdditive_sheafClass s).eq_add (isCoherent_siteSections_iff.2 hE)
      (isCoherent_siteSections_iff.2 hF) (isCoherent_siteSections_iff.2 hG) _ _
      (siteMap_comp_eq_zero_iff.2 w) (shortExact_siteMap_iff.2 h)
  eq_smul {E F} hE hF {w} h := by
    obtain ⟨i⟩ := h.nonempty_iso
    exact (isAdditive_sheafClass s).eq_smul (isCoherent_siteSections_iff.2 hE)
      (isCoherent_siteSections_iff.2 hF) w i

/-- Every coherent functor comes from an equivariant coherent sheaf. -/
theorem exists_coherent_iso {F : Site s ⥤ ModuleCat.{0} ℂ} (hF : IsCoherent F) :
    ∃ E : EquivariantQcSheaf torus (flagOver s), Scheme.Modules.coherent E.sheaf ∧
      Nonempty (siteSections E ≅ F) := by
  obtain ⟨E, ⟨i⟩⟩ := exists_iso_siteSections hF.isQuasiCoherent
  exact ⟨E, isCoherent_siteSections_iff.1 (hF.of_iso i.symm), ⟨i⟩⟩

namespace IsSheafAdditive

variable {e : EquivariantQcSheaf torus (flagOver s) → V} (he : IsSheafAdditive q t e)
include he

/-- Sheaves with isomorphic sections have the same value. -/
theorem eq_of_iso {E F : EquivariantQcSheaf torus (flagOver s)}
    (hE : Scheme.Modules.coherent E.sheaf) (hF : Scheme.Modules.coherent F.sheaf)
    (i : siteSections F ≅ siteSections E) : e F = e E := by
  simpa using he.eq_smul hE hF (isTwist_zero_of_iso ((toSite s).preimageIso i))

/-- The additive function on the functors. -/
theorem exists_isAdditive : ∃ e' : (Site s ⥤ ModuleCat.{0} ℂ) → V, IsAdditive q t e' ∧
    ∀ E, Scheme.Modules.coherent E.sheaf → e' (siteSections E) = e E := by
  classical
  choose sheaf hsheaf hiso using fun F : {F : Site s ⥤ ModuleCat.{0} ℂ // IsCoherent F} =>
    exists_coherent_iso F.2
  let e' (F : Site s ⥤ ModuleCat.{0} ℂ) : V := if h : IsCoherent F then e (sheaf ⟨F, h⟩) else 0
  have he' {F} (hF : IsCoherent F) : e' F = e (sheaf ⟨F, hF⟩) := dif_pos hF
  refine ⟨e', ⟨fun {F G H} hF hG hH f g w h => ?_, fun {F G} hF hG w i => ?_⟩, fun E hE => ?_⟩
  · rw [he' hF, he' hG, he' hH]
    obtain ⟨iF⟩ := hiso ⟨F, hF⟩
    obtain ⟨iG⟩ := hiso ⟨G, hG⟩
    obtain ⟨iH⟩ := hiso ⟨H, hH⟩
    obtain ⟨f', hf⟩ := (toSite s).map_surjective (iF.hom ≫ f ≫ iG.inv)
    obtain ⟨g', hg⟩ := (toSite s).map_surjective (iG.hom ≫ g ≫ iH.inv)
    have hf : siteMap f' = iF.hom ≫ f ≫ iG.inv := hf
    have hg : siteMap g' = iG.hom ≫ g ≫ iH.inv := hg
    have w' : siteMap f' ≫ siteMap g' = 0 := by simp [hf, hg, reassoc_of% w]
    have h' : (ShortComplex.mk (siteMap f') (siteMap g') w').ShortExact :=
      ShortComplex.shortExact_of_iso
        (ShortComplex.isoMk iF.symm iG.symm iH.symm (by simp [hf]) (by simp [hg])) h
    exact he.eq_add (hsheaf _) (hsheaf _) (hsheaf _) f' g' (siteMap_comp_eq_zero_iff.1 w')
      (shortExact_siteMap_iff.1 h')
  · rw [he' hF, he' hG]
    obtain ⟨iF⟩ := hiso ⟨F, hF⟩
    obtain ⟨iG⟩ := hiso ⟨G, hG⟩
    obtain ⟨T, hT⟩ := exists_isTwist w (sheaf ⟨F, hF⟩)
    obtain ⟨iT⟩ := hT.nonempty_iso
    let j : siteSections (sheaf ⟨G, hG⟩) ≅ siteSections T :=
      iG ≪≫ i ≪≫ (Functor.isoWhiskerLeft (shift w) iF).symm ≪≫ iT.symm
    have hTc : Scheme.Modules.coherent T.sheaf :=
      isCoherent_siteSections_iff.1 (hG.of_iso (iG.symm ≪≫ j))
    rw [he.eq_of_iso hTc (hsheaf _) j, he.eq_smul (hsheaf _) hTc hT]
  · have hF := isCoherent_siteSections_iff.2 hE
    obtain ⟨i⟩ := hiso ⟨_, hF⟩
    rw [he' hF, he.eq_of_iso hE (hsheaf _) i]

/-- **The class is the universal additive function.** -/
theorem existsUnique_linearMap :
    ∃! φ : KTheory q t s →ₗ[K] V, ∀ E, Scheme.Modules.coherent E.sheaf →
      φ (sheafClass q t (siteSections E)) = e E := by
  obtain ⟨e', he', h⟩ := he.exists_isAdditive
  obtain ⟨φ, hφ⟩ := he'.exists_linearMap
  refine ⟨φ, fun E hE => (hφ _ (isCoherent_siteSections_iff.2 hE)).trans (h E hE), fun ψ hψ => ?_⟩
  refine (LinearMap.cancel_right (KTheory.mk_surjective q t)).1
    (Finsupp.lhom_ext' fun F => LinearMap.ext_ring ?_)
  obtain ⟨E, hE, ⟨i⟩⟩ := exists_coherent_iso F.2
  have hE' := isCoherent_siteSections_iff.2 hE
  have hF : KTheory.mk q t s (.single F 1) = sheafClass q t (siteSections E) :=
    (dif_pos F.2).symm.trans ((isAdditive_sheafClass s).eq_of_bijective hE' F.2 i.hom fun A =>
      (ConcreteCategory.isIso_iff_bijective (i.hom.app A)).1 inferInstance).symm
  show ψ (KTheory.mk q t s (.single F 1)) = φ (KTheory.mk q t s (.single F 1))
  rw [hF, hψ E hE, hφ _ hE', h E hE]

end IsSheafAdditive

end Supplements.HilbertKTheory

end
