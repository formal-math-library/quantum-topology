/-
Maps of cube complexes that are isomorphisms of homology.
-/
import Canon.Lemmas.FloerAnalysis.ALG.Basic
import Canon.Published2.KhovanovCube

/-!
# Chain maps of cube complexes

A map of cubically filtered complexes is given here by linear maps of the modules at the vertices
that commute with all components of the differentials.  Let these maps be injective, and let every
element of a vertex whose boundary is in the image differ by a boundary from an element of the
image.  Then the map is an isomorphism of the homologies of the vertices, which commutes with the
maps along the edges, and an isomorphism of the total homologies.

## Main definitions

* `Published2.Links.KhovanovCube.homologyEquivOfHom`: the isomorphism of the total homologies.
* `Published2.Links.KhovanovCube.vertexHomologyEquivOfHom`: that of the homologies of a vertex.

## Main statement

* `Published2.Links.KhovanovCube.hasKhovanovPage_of_hom`: the first page of one complex is that of
  the other.
-/

open FloerAnalysis HeegaardFloer

namespace Published2.Links.KhovanovCube

section Single

variable {U V : Type*} [AddCommGroup U] [Module (ZMod 2) U] [AddCommGroup V] [Module (ZMod 2) V]
  {δ : U →ₗ[ZMod 2] U} {δ' : V →ₗ[ZMod 2] V}

/-- An injective chain map is an isomorphism of homology if every element whose boundary lies in the
image differs from an element of the image by a boundary. -/
theorem bijective_homologyMap {f : U →ₗ[ZMod 2] V} (hf : f ∘ₗ δ = δ' ∘ₗ f)
    (hinj : Function.Injective f) (hd : δ' ∘ₗ δ' = 0)
    (hrel : ∀ x, δ' x ∈ LinearMap.range f → ∃ y, x - δ' y ∈ LinearMap.range f) :
    Function.Bijective (homologyMap f hf) := by
  have hcomm : ∀ u, δ' (f u) = f (δ u) := fun u => (LinearMap.congr_fun hf u).symm
  have hsq : ∀ x, δ' (δ' x) = 0 := LinearMap.congr_fun hd
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun b => ?_⟩
  · obtain ⟨⟨u, hu⟩, rfl⟩ := homologyMk_surjective _ a
    rw [homologyMap_homologyMk, homologyMk_eq_zero_iff] at ha
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, v, hv⟩ := hrel x ⟨u, hx.symm⟩
    refine homologyMk_eq_zero_iff.2 ⟨v, hinj ?_⟩
    rw [← hcomm, hv, map_sub, hsq, sub_zero, hx]
  · obtain ⟨⟨z, hz⟩, rfl⟩ := homologyMk_surjective _ b
    obtain ⟨y, u, hu⟩ := hrel z (by rw [LinearMap.mem_ker.1 hz]; exact zero_mem _)
    refine ⟨homologyMk _ ⟨u, hinj ?_⟩, ?_⟩
    · rw [← hcomm, hu, map_sub, hsq, sub_zero, LinearMap.mem_ker.1 hz, map_zero]
    · rw [homologyMap_homologyMk, homologyMk_eq_iff]
      refine ⟨-y, ?_⟩
      change δ' (-y) = f u - z
      rw [hu, map_neg]
      abel

end Single

variable {n : ℕ} {C C' : KhovanovCube.CubeComplex.{0, 0} (ZMod 2) n}

/-- The differential of a cube complex at a vertex. -/
theorem differential_apply (C : KhovanovCube.CubeComplex.{0, 0} (ZMod 2) n) (v : ∀ I, C.X I)
    (J : Fin n → Bool) : C.differential v J = ∑ I, C.d I J (v I) :=
  LinearMap.sum_apply _ _ _

/-- The differential of a cube complex squares to zero. -/
theorem differential_comp_differential (C : KhovanovCube.CubeComplex.{0, 0} (ZMod 2) n) :
    C.differential ∘ₗ C.differential = 0 := by
  refine LinearMap.ext fun v => funext fun K => ?_
  rw [LinearMap.comp_apply, differential_apply]
  simp only [differential_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun I _ => ?_
  have := LinearMap.congr_fun (C.sum_d_comp_d I K) (v I)
  rwa [LinearMap.sum_apply] at this

/-- The differential of a vertex squares to zero. -/
theorem d_comp_d_self (C : KhovanovCube.CubeComplex.{0, 0} (ZMod 2) n) (I : Fin n → Bool) :
    C.d I I ∘ₗ C.d I I = 0 := by
  rw [← C.sum_d_comp_d I I]
  refine (Finset.sum_eq_single (f := fun J => C.d J I ∘ₗ C.d I J) I (fun J _ hJ => ?_)
    fun h => absurd (Finset.mem_univ I) h).symm
  by_cases h : I ≤ J
  · rw [C.d_eq_zero J I fun h' => hJ (le_antisymm h' h), LinearMap.zero_comp]
  · rw [C.d_eq_zero I J h, LinearMap.comp_zero]

section Hom

variable {g : ∀ I, C.X I →ₗ[ZMod 2] C'.X I} (hg : ∀ I J, C'.d I J ∘ₗ g I = g J ∘ₗ C.d I J)
  (hinj : ∀ I, Function.Injective (g I))
  (hrel : ∀ I x, C'.d I I x ∈ LinearMap.range (g I) →
    ∃ y, x - C'.d I I y ∈ LinearMap.range (g I))

/-- The map of the sums of the modules of all vertices. -/
def totalMap (g : ∀ I, C.X I →ₗ[ZMod 2] C'.X I) : (∀ I, C.X I) →ₗ[ZMod 2] ∀ I, C'.X I :=
  LinearMap.pi fun I => g I ∘ₗ LinearMap.proj I

/-- An element is in the image of the total map if its components are in the images. -/
theorem mem_range_totalMap {w : ∀ I, C'.X I} :
    w ∈ LinearMap.range (totalMap g) ↔ ∀ I, w I ∈ LinearMap.range (g I) := by
  constructor
  · rintro ⟨v, rfl⟩ I
    exact ⟨v I, rfl⟩
  · intro h
    choose v hv using h
    exact ⟨v, funext hv⟩

include hg in
/-- The total map is a chain map. -/
theorem totalMap_comm : totalMap g ∘ₗ C.differential = C'.differential ∘ₗ totalMap g := by
  refine LinearMap.ext fun v => funext fun J => ?_
  have h1 : totalMap g (C.differential v) J = g J (C.differential v J) := rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, differential_apply, differential_apply,
    map_sum]
  exact Finset.sum_congr rfl fun I _ => (LinearMap.congr_fun (hg I J) (v I)).symm

include hg hrel in
/-- If the vertices of the second complex are acyclic relative to the images of the first one, so is
the whole complex. -/
theorem exists_sub_mem_range (w : ∀ I, C'.X I)
    (hw : C'.differential w ∈ LinearMap.range (totalMap g)) :
    ∃ v, w - C'.differential v ∈ LinearMap.range (totalMap g) := by
  classical
  suffices key : ∀ s : Finset (Fin n → Bool), (∀ I ∈ s, ∀ J, I ≤ J → J ∈ s) →
      ∀ w, C'.differential w ∈ LinearMap.range (totalMap g) →
        (∀ I, I ∉ s → w I ∈ LinearMap.range (g I)) →
          ∃ v, w - C'.differential v ∈ LinearMap.range (totalMap g) from
    key Finset.univ (fun _ _ _ _ => Finset.mem_univ _) w hw
      fun I hI => absurd (Finset.mem_univ I) hI
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hup w hw hws
    rcases s.eq_empty_or_nonempty with rfl | hne
    · refine ⟨0, ?_⟩
      rw [map_zero, sub_zero]
      exact mem_range_totalMap.2 fun I => hws I (Finset.notMem_empty I)
    obtain ⟨I, hI, hmin⟩ := s.exists_minimal hne
    have hdI : C'.d I I (w I) ∈ LinearMap.range (g I) := by
      have h1 := mem_range_totalMap.1 hw I
      rw [differential_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ I)] at h1
      refine (Submodule.add_mem_iff_left _ (Submodule.sum_mem _ fun J hJ => ?_)).1 h1
      by_cases hJI : J ≤ I
      · obtain ⟨v, hv⟩ := hws J fun hJs =>
          (Finset.mem_erase.1 hJ).1 (le_antisymm hJI (hmin hJs hJI))
        exact ⟨C.d J I v, by rw [← hv]; exact (LinearMap.congr_fun (hg J I) v).symm⟩
      · rw [C'.d_eq_zero J I hJI]
        exact zero_mem _
    obtain ⟨y, hy⟩ := hrel I (w I) hdI
    have hy' : ∀ J, C'.differential (Pi.single I y) J = C'.d I J y := fun J => by
      rw [differential_apply, Finset.sum_eq_single I (fun K _ hK => by
        rw [Pi.single_eq_of_ne hK, map_zero]) fun h => absurd (Finset.mem_univ I) h,
        Pi.single_eq_same]
    obtain ⟨v, hv⟩ := ih (s.erase I) (Finset.erase_ssubset hI) (fun J hJ K hJK => by
      rw [Finset.mem_erase] at hJ ⊢
      exact ⟨fun hK => hJ.1 (le_antisymm (hK ▸ hJK) (hmin hJ.2 (hK ▸ hJK))), hup J hJ.2 K hJK⟩)
      (w - C'.differential (Pi.single I y)) (by
        have h2 := LinearMap.congr_fun (differential_comp_differential C') (Pi.single I y)
        rw [LinearMap.comp_apply, LinearMap.zero_apply] at h2
        rwa [map_sub, h2, sub_zero]) fun J hJ => by
      rw [Pi.sub_apply, hy']
      by_cases hJI : J = I
      · subst hJI
        exact hy
      · have hJs : J ∉ s := fun h => hJ (Finset.mem_erase.2 ⟨hJI, h⟩)
        rw [C'.d_eq_zero I J fun h => hJs (hup I hI J h), LinearMap.zero_apply, sub_zero]
        exact hws J hJs
    refine ⟨v + Pi.single I y, ?_⟩
    rwa [map_add, add_comm, ← sub_sub]

/-- The isomorphism of the total homologies. -/
noncomputable def homologyEquivOfHom : C.Homology ≃ₗ[ZMod 2] C'.Homology :=
  LinearEquiv.ofBijective (homologyMap (totalMap g) (totalMap_comm hg))
    (bijective_homologyMap _ (fun _ _ h => funext fun I => hinj I (congrFun h I))
      (differential_comp_differential C') (exists_sub_mem_range hg hrel))

/-- The isomorphism of the homologies of a vertex. -/
noncomputable def vertexHomologyEquivOfHom (I : Fin n → Bool) :
    C.VertexHomology I ≃ₗ[ZMod 2] C'.VertexHomology I :=
  LinearEquiv.ofBijective (homologyMap (g I) (hg I I).symm)
    (bijective_homologyMap _ (hinj I) (d_comp_d_self C' I) (hrel I))

/-- The isomorphisms of the homologies of the vertices commute with the maps along the edges. -/
theorem edgeMap_vertexHomologyEquivOfHom {I J : Fin n → Bool} (h : I ⋖ J)
    (z : C.VertexHomology I) :
    C'.edgeMap h (vertexHomologyEquivOfHom hg hinj hrel I z) =
      vertexHomologyEquivOfHom hg hinj hrel J (C.edgeMap h z) := by
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
  exact congrArg (Submodule.mkQ _) (Subtype.ext (LinearMap.congr_fun (hg I J) z.1))

end Hom

/-- If a cube complex has the reduced Khovanov complex as its first page, so does every complex with
such a map to it. -/
theorem hasKhovanovPage_of_hom {D : Diagram.PD} {p : D.Edge}
    {C C' : KhovanovCube.CubeComplex.{0, 0} (ZMod 2) D.numCrossings}
    {g : ∀ I, C.X I →ₗ[ZMod 2] C'.X I} (hg : ∀ I J, C'.d I J ∘ₗ g I = g J ∘ₗ C.d I J)
    (hinj : ∀ I, Function.Injective (g I))
    (hrel : ∀ I x, C'.d I I x ∈ LinearMap.range (g I) →
      ∃ y, x - C'.d I I y ∈ LinearMap.range (g I))
    (h : KhovanovCube.HasKhovanovPage D p C') : KhovanovCube.HasKhovanovPage D p C := by
  obtain ⟨ψ, hψ⟩ := h
  refine ⟨fun I => (vertexHomologyEquivOfHom hg hinj hrel I).trans (ψ I), fun I J hIJ z => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← edgeMap_vertexHomologyEquivOfHom, hψ]

end Published2.Links.KhovanovCube
