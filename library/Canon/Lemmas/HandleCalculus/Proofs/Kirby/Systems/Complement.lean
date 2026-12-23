/-
Collared spheres in the complement of a closed set.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Step.Orbit
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Step.Separated

/-!
# Spheres relative to a closed set

The replacement of a sphere and the separation lemma for three spheres are read in the complement
of a closed set `K` whose complement is connected; a sphere `X` off `K` separates this complement
exactly when `(K ∪ X)ᶜ` is disconnected.

## Main results

* `HandleCalculus.Calculus.exists_replacement_compl`
* `HandleCalculus.Calculus.isPreconnected_compl_of_separated`
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

namespace IsSphereChart

/-- A collared sphere of an open set is one of the manifold. -/
theorem val_comp {U : TopologicalSpace.Opens M} {c : S2 × ℝ → U} (hc : IsSphereChart c) :
    IsSphereChart (Subtype.val ∘ c) ∧ core (Subtype.val ∘ c) = Subtype.val '' core c := by
  refine ⟨hc.comp Subtype.val_injective.injOn (subset_univ _)
    fun x _ => U.isLocalDiffeomorph_val x, ?_⟩
  rw [core, core, ← range_comp]
  rfl

/-- A collared sphere in an open set, read in that set. -/
theorem codRestrict {c : S2 × ℝ → M} (hc : IsSphereChart c) (U : TopologicalSpace.Opens M)
    (hcU : ∀ p, c p ∈ U) :
    IsSphereChart (fun p => (⟨c p, hcU p⟩ : U)) ∧
      core (fun p => (⟨c p, hcU p⟩ : U)) = Subtype.val ⁻¹' core c := by
  refine ⟨⟨fun p => (U.isLocalDiffeomorph_val _).of_comp
      (hc.isOpenEmbedding.continuous.subtype_mk _).continuousAt (hc.isLocalDiffeomorph p),
    fun p q h => hc.injective (congrArg Subtype.val h)⟩, ?_⟩
  ext ⟨x, hx⟩
  exact ⟨fun ⟨v, hv⟩ => ⟨v, congrArg Subtype.val hv⟩, fun ⟨v, hv⟩ => ⟨v, Subtype.ext hv⟩⟩

/-- A collared sphere whose middle lies in an open set has a collar in that set. -/
theorem exists_codRestrict {c : S2 × ℝ → M} (hc : IsSphereChart c) (U : TopologicalSpace.Opens M)
    (hcU : core c ⊆ U) :
    ∃ c' : S2 × ℝ → U, IsSphereChart c' ∧ core c' = Subtype.val ⁻¹' core c := by
  obtain ⟨d, hd, hcore, hr, -⟩ := hc.exists_squeeze_into U.isOpen hcU
  rw [← hcore]
  exact ⟨_, hd.codRestrict U fun p => (hr (mem_range_self p)).1⟩

end IsSphereChart

namespace Calculus

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The complement inside an open set, seen in the whole space. -/
theorem isPreconnected_compl_preimage {U : TopologicalSpace.Opens M} {A : Set M} :
    IsPreconnected (Subtype.val ⁻¹' A : Set U)ᶜ ↔ IsPreconnected ((U : Set M)ᶜ ∪ A)ᶜ := by
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  congr! 1
  ext x
  simp [and_comm]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- An open set with the complement of a set which does not separate. -/
theorem preconnectedSpace_compl {K : Set M} (hK : IsClosed K) (hKc : IsPreconnected Kᶜ) :
    PreconnectedSpace (⟨Kᶜ, hK.isOpen_compl⟩ : TopologicalSpace.Opens M) :=
  Subtype.preconnectedSpace hKc

/-- A sphere which separates the complement of a closed set has two sides there. -/
theorem exists_sides_compl [T2Space M] {K : Set M} (hK : IsClosed K) (hKc : IsPreconnected Kᶜ)
    {c : S2 × ℝ → M} (hc : IsSphereChart c) (hcK : Disjoint (range c) K)
    (hsep : ¬IsPreconnected (K ∪ core c)ᶜ) :
    ∃ P Q : Set M, IsOpen P ∧ IsOpen Q ∧ Disjoint P Q ∧ P ∪ Q = (K ∪ core c)ᶜ ∧
      IsPreconnected P ∧ IsPreconnected Q ∧ (∀ v t, 0 < t → c (v, t) ∈ P) ∧
      ∀ v t, t < 0 → c (v, t) ∈ Q := by
  let U : TopologicalSpace.Opens M := ⟨Kᶜ, hK.isOpen_compl⟩
  have := preconnectedSpace_compl hK hKc
  let cU : S2 × ℝ → U := fun p => ⟨c p, disjoint_left.1 hcK (mem_range_self p)⟩
  obtain ⟨hcU, hcore⟩ : IsSphereChart cU ∧ core cU = Subtype.val ⁻¹' core c :=
    hc.codRestrict U fun p => disjoint_left.1 hcK (mem_range_self p)
  obtain ⟨P, Q, hP, hQ, hd, hu, hPc, hQc, hp, hq⟩ := hcU.exists_sides fun h => by
    rw [hcore, isPreconnected_compl_preimage] at h
    exact hsep (by simpa [U] using h)
  refine ⟨Subtype.val '' P, Subtype.val '' Q, U.isOpen.isOpenMap_subtype_val _ hP,
    U.isOpen.isOpenMap_subtype_val _ hQ, disjoint_image_of_injective Subtype.val_injective hd, ?_,
    hPc.image _ continuous_subtype_val.continuousOn,
    hQc.image _ continuous_subtype_val.continuousOn,
    fun v t ht => ⟨_, hp v t ht, rfl⟩, fun v t ht => ⟨_, hq v t ht, rfl⟩⟩
  rw [← image_union, hu, hcore]
  ext x
  simp [U, and_comm]

/-- If `X` separates the complement of a sphere `S`, neither separates, and `Z` misses both and
does not separate the complement of `S`, then `Z` and `X` together do not separate. -/
theorem isPreconnected_compl_union_of_separates [T2Space M] {cS cX cZ : S2 × ℝ → M}
    (hS : IsSphereChart cS) (hX : IsSphereChart cX) (hZ : IsSphereChart cZ)
    (hXS : Disjoint (core cX) (core cS)) (hZS : Disjoint (core cZ) (core cS))
    (hZX : Disjoint (core cZ) (core cX)) (hSc : IsPreconnected (core cS)ᶜ)
    (hXc : IsPreconnected (core cX)ᶜ) (hsep : ¬IsPreconnected (core cS ∪ core cX)ᶜ)
    (hSZ : IsPreconnected (core cS ∪ core cZ)ᶜ) :
    IsPreconnected (core cZ ∪ core cX)ᶜ := by
  have : PreconnectedSpace S2 := Subtype.preconnectedSpace
    (isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) 0 1)
  obtain ⟨v⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨d, hd, hcore, hr, -⟩ := hX.exists_squeeze_into hS.isCompact_core.isClosed.isOpen_compl
    (disjoint_left.1 hXS)
  rw [← hcore] at hZX hXc hsep ⊢
  have hdS : Disjoint (range d) (core cS) := disjoint_left.2 fun x hx => (hr hx).1
  obtain ⟨P, Q, hP, hQ, hPQ, hu, hPc, hQc, hp, hq⟩ :=
    exists_sides_compl hS.isCompact_core.isClosed hSc hd hdS hsep
  have hoff : core cZ ⊆ P ∪ Q := hu.symm ▸ fun x hx hx' =>
    hx'.elim (disjoint_left.1 hZS hx) (disjoint_left.1 hZX hx)
  have hZpc : IsPreconnected (core cZ) := isPreconnected_range
    (hZ.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const))
  rcases hZpc.subset_or_subset hP hQ hPQ hoff with hside | hside
  · exact isPreconnected_compl_union hS hd hZ hdS hZS hZX hXc hP hQ hPQ hu hQc
      ⟨_, hp v 1 one_pos⟩ ⟨_, hq v (-1) (by norm_num)⟩ hp hq hside hSZ
  · let L := lineReparam (-1) 0 (neg_ne_zero.2 one_ne_zero)
    have hcoreL : core (d ∘ L) = core d := congrArg range (funext fun w => by simp [L])
    rw [← hcoreL] at hZX hXc hu ⊢
    exact isPreconnected_compl_union hS (hd.comp_reparam L) hZ
      (hdS.mono_left (range_comp_subset_range L d)) hZS hZX hXc hQ hP hPQ.symm
      (union_comm P Q ▸ hu) hPc ⟨_, hq v (-1) (by norm_num)⟩ ⟨_, hp v 1 one_pos⟩
      (fun w s hs => by simpa [L] using hq w (-s) (by linarith))
      (fun w s hs => by simpa [L] using hp w (-s) (by linarith)) hside hSZ

/-- The separation lemma for three spheres, relative to a closed set. -/
theorem isPreconnected_compl_of_separated [T2Space M] {K : Set M} (hK : IsClosed K)
    {cS cX cZ : S2 × ℝ → M} (hS : IsSphereChart cS) (hX : IsSphereChart cX)
    (hZ : IsSphereChart cZ) (hSK : Disjoint (core cS) K) (hXK : Disjoint (core cX) K)
    (hZK : Disjoint (core cZ) K) (hXS : Disjoint (core cX) (core cS))
    (hZS : Disjoint (core cZ) (core cS)) (hZX : Disjoint (core cZ) (core cX))
    (hSc : IsPreconnected (K ∪ core cS)ᶜ) (hXc : IsPreconnected (K ∪ core cX)ᶜ)
    (hsep : ¬IsPreconnected (K ∪ core cS ∪ core cX)ᶜ)
    (hSZ : IsPreconnected (K ∪ core cS ∪ core cZ)ᶜ) :
    IsPreconnected (K ∪ core cZ ∪ core cX)ᶜ := by
  let U : TopologicalSpace.Opens M := ⟨Kᶜ, hK.isOpen_compl⟩
  obtain ⟨sU, hsU, hsc⟩ := hS.exists_codRestrict U fun x hx => disjoint_left.1 hSK hx
  obtain ⟨xU, hxU, hxc⟩ := hX.exists_codRestrict U fun x hx => disjoint_left.1 hXK hx
  obtain ⟨zU, hzU, hzc⟩ := hZ.exists_codRestrict U fun x hx => disjoint_left.1 hZK hx
  have key : ∀ {A : Set M}, IsPreconnected (Subtype.val ⁻¹' A : Set U)ᶜ ↔
      IsPreconnected (K ∪ A)ᶜ := fun {A} => by
    rw [isPreconnected_compl_preimage]
    simp [U]
  rw [union_assoc] at hsep hSZ ⊢
  have := isPreconnected_compl_union_of_separates hsU hxU hzU (hxc ▸ hsc ▸ hXS.preimage _)
    (hzc ▸ hsc ▸ hZS.preimage _) (hzc ▸ hxc ▸ hZX.preimage _) (hsc ▸ key.2 hSc)
    (hxc ▸ key.2 hXc) (fun h => hsep (key.1 (by rwa [hsc, hxc] at h)))
    (hsc ▸ hzc ▸ key.2 hSZ)
  rw [hzc, hxc] at this
  exact key.1 this

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- Replacement relative to a closed set: after an isotopy which fixes `K` pointwise, a given
sphere off `K` misses some member of the family. -/
theorem exists_replacement_compl (o : Canon.ManifoldOrientation (𝓡 3) N) {K : Set N}
    (hK : IsClosed K) (hKc : IsPreconnected Kᶜ) {𝒪 : Set (Set N)}
    (hclosed : ∀ c c' : S2 × ℝ → N, IsSphereChart c → IsSphereChart c' → Disjoint (core c) K →
      Disjoint (core c') K → core c ∈ 𝒪 → Disjoint (core c) (core c') →
      IsPreconnected (K ∪ core c')ᶜ → core c' ∈ 𝒪)
    (hnonsep : ∀ c : S2 × ℝ → N, IsSphereChart c → Disjoint (core c) K → core c ∈ 𝒪 →
      IsPreconnected (K ∪ core c)ᶜ)
    {cY : S2 × ℝ → N} (hY : IsSphereChart cY) (hYK : Disjoint (core cY) K) (hY𝒪 : core cY ∈ 𝒪)
    {cX : S2 × ℝ → N} (hX : IsSphereChart cX) (hXK : Disjoint (core cX) K) :
    ∃ (h : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (c : S2 × ℝ → N), Canon.IsIsotopicToIdIn (𝓡 3) univ ⇑h ∧
      (∀ x ∈ K, h x = x) ∧ IsSphereChart c ∧ Disjoint (core c) K ∧ core c ∈ 𝒪 ∧
      Disjoint (core c) (h '' core cX) := by
  let U : TopologicalSpace.Opens N := ⟨Kᶜ, hK.isOpen_compl⟩
  have := preconnectedSpace_compl hK hKc
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have : SecondCountableTopology U := inferInstanceAs (SecondCountableTopology (U : Set N))
  have : LocallyCompactSpace U :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) U
  have : SigmaCompactSpace U := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hval : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Subtype.val : U → N) := U.isLocalDiffeomorph_val
  have hb : ∀ x : U, Bijective (Canon.differential (𝓡 3) (𝓡 3) (Subtype.val : U → N) x) :=
    fun x => Canon.bijective_differential (hval x) (by simp)
  have hd : ∀ {A : Set U}, Disjoint (Subtype.val '' A) K := fun {A} =>
    disjoint_left.2 fun x ⟨y, _, hy⟩ => hy ▸ y.2
  have key : ∀ {A : Set U}, IsPreconnected Aᶜ ↔ IsPreconnected (K ∪ Subtype.val '' A)ᶜ :=
    fun {A} => by
      conv_lhs => rw [← preimage_image_eq A Subtype.val_injective, isPreconnected_compl_preimage]
      simp [U]
  obtain ⟨d, hd', hdcore, hdr, -⟩ := hX.exists_squeeze_into hK.isOpen_compl
    (disjoint_left.1 hXK)
  let dU : S2 × ℝ → U := fun p => ⟨d p, (hdr (mem_range_self p)).1⟩
  obtain ⟨hdU, -⟩ : IsSphereChart dU ∧ _ := hd'.codRestrict U fun p =>
    (hdr (mem_range_self p)).1
  obtain ⟨yU, hyU, hyc⟩ := hY.exists_codRestrict U fun x hx => disjoint_left.1 hYK hx
  have hyimg : Subtype.val '' core yU = core cY := by
    rw [hyc, image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left]
    exact fun x hx => disjoint_left.1 hYK hx
  obtain ⟨t, zU, -, hzU, hz𝒪, hmiss⟩ := exists_replacement
    (o.comap (Subtype.val : U → N) (hval.contMDiff.of_le (by simp)) hb)
    (𝒪 := {A : Set U | Subtype.val '' A ∈ 𝒪})
    (fun a b ha hb' h hab hbc => by
      obtain ⟨ha', hae⟩ := ha.val_comp
      obtain ⟨hb'', hbe⟩ := hb'.val_comp
      show Subtype.val '' core b ∈ 𝒪
      rw [← hbe]
      exact hclosed _ _ ha' hb'' (hae ▸ hd) (hbe ▸ hd) (hae ▸ h)
        (hae ▸ hbe ▸ disjoint_image_of_injective Subtype.val_injective hab) (hbe ▸ key.1 hbc))
    (fun a ha h => by
      obtain ⟨ha', hae⟩ := ha.val_comp
      exact key.2 (hae ▸ hnonsep _ ha' (hae ▸ hd) (hae ▸ h)))
    hyU (show Subtype.val '' core yU ∈ 𝒪 from hyimg.symm ▸ hY𝒪) hdU
  obtain ⟨hz, hze⟩ := hzU.val_comp
  obtain ⟨h, hh, hhe⟩ := hd'.exists_isIsotopicToIdIn_level t
  obtain ⟨Φ, rfl⟩ := hh.exists_diffeomorph
  refine ⟨Φ, _, hh.mono (subset_univ _), fun x hx => hh.apply_of_notMem
    fun hx' => (hdr hx').1 hx, hz, hze ▸ hd, hze ▸ hz𝒪, ?_⟩
  rw [hze, ← hdcore]
  refine disjoint_left.2 ?_
  rintro _ ⟨y, hy, rfl⟩ ⟨_, ⟨v, rfl⟩, hv⟩
  rw [hhe v] at hv
  exact hmiss v ((Subtype.ext hv : dU (v, t) = y) ▸ hy)

end Calculus

end HandleCalculus

end
