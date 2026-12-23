/-
Inverses and restrictions of embeddings of pieces, and coverings over connected sets.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartOn
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Spectrum

/-!
# Inverses of embeddings and connected coverings

An embedding of pieces is inverted on every open subset of its range, and the inverse respects the
spin structures and the complex structures if the embedding does.  The covering given by two
functions is connected up to the group over every connected set, and so two lifts of one map differ
by an element of the group.

## Main results

* `FurtherProofs.PropertyP.Piece.IsPart.exists_inverse`: the inverse.
* `FurtherProofs.PropertyP.IsLabelling.isConnected`: coverings over connected sets.
* `FurtherProofs.PropertyP.IsLabelling.exists_smul_eq`: two lifts of one map.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

section Parts

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y : Piece G q} {f : X → Y} {s : X → ℍ[ℝ]}
  {s' : Y → ℍ[ℝ]}

private theorem Piece.mfderiv_codRestrict (hf : ContMDiff (𝓡 4) (𝓡 4) ∞ f) {U : Opens Y}
    (hUf : ∀ x, f x ∈ U) (x : X) (v : TangentSpace (𝓡 4) x) :
    (mfderiv (𝓡 4) (𝓡 4) (fun x => (⟨f x, hUf x⟩ : U)) x v : EuclideanSpace ℝ (Fin 4)) =
      mfderiv (𝓡 4) (𝓡 4) f x v := by
  have h1 := mfderiv_comp_apply x (I := 𝓡 4) (I' := 𝓡 4) (I'' := 𝓡 4)
    (g := (Subtype.val : U → Y)) (f := fun x => (⟨f x, hUf x⟩ : U))
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    (((ContMDiff.subtypeVal_comp_iff U _).1 hf).mdifferentiableAt (n := ∞) (by simp)) v
  rw [mfderiv_opens_subtype_val] at h1
  exact h1.symm

/-- The first part of `Piece.IsPart.codRestrict`. -/
theorem Piece.IsPart.isPart_codRestrict (hf : Piece.IsPart f) (U : Opens Y)
    (hU : ∀ (g : G), ∀ y ∈ U, g • y ∈ U) (hUf : ∀ x, f x ∈ U) :
    Piece.IsPart (Y := Y.restrict U hU) fun x => (⟨f x, hUf x⟩ : U) where
  injective _ _ h := hf.injective (congrArg Subtype.val h)
  contMDiff := (ContMDiff.subtypeVal_comp_iff U _).1 hf.contMDiff
  map_smul g x := Subtype.ext (hf.map_smul g x)
  exists_matrix x := by
    obtain ⟨A, hA, hA'⟩ := hf.exists_matrix x
    exact ⟨A, hA, fun i => (Piece.mfderiv_codRestrict hf.contMDiff hUf x _).trans (hA' i)⟩

/-- An embedding into an open subset. -/
theorem Piece.IsPart.codRestrict (hf : Piece.IsPart f) (h : Piece.CarriesField f s s')
    (U : Opens Y) (hU : ∀ (g : G), ∀ y ∈ U, g • y ∈ U) (hUf : ∀ x, f x ∈ U) :
    Piece.IsPart (Y := Y.restrict U hU) (fun x => (⟨f x, hUf x⟩ : U)) ∧
      Piece.CarriesField (Y := Y.restrict U hU) (fun x => (⟨f x, hUf x⟩ : U)) s
        (fun y : U => s' y) := by
  obtain ⟨T, hT, hT'⟩ := h
  exact ⟨hf.isPart_codRestrict U hU hUf, T, fun i x =>
    (Piece.mfderiv_codRestrict hf.contMDiff hUf x _).trans (hT i x), hT'⟩

/-- The inverse of an embedding, on an open subset of its range. -/
theorem Piece.IsPart.exists_inverse (hf : Piece.IsPart f) (h : Piece.CarriesField f s s')
    (U : Opens Y) (hU : ∀ (g : G), ∀ y ∈ U, g • y ∈ U) (hUf : (U : Set Y) ⊆ range f) :
    ∃ g : Y.restrict U hU → X, (∀ y : U, f (g y) = y) ∧ Piece.IsPart g ∧
      Piece.CarriesField (X := Y.restrict U hU) g (fun y : U => s' y) s := by
  rcases isEmpty_or_nonempty X with h0 | h0
  · have : IsEmpty (Y.restrict U hU) := ⟨fun y : U => h0.elim (hUf y.2).choose⟩
    exact ⟨isEmptyElim, fun y => isEmptyElim (α := Y.restrict U hU) y,
      ⟨fun y => isEmptyElim y, fun y => isEmptyElim y, fun _ y => isEmptyElim y, fun y =>
        isEmptyElim y⟩, SpinTurn.refl _, fun _ y => isEmptyElim y, fun y => isEmptyElim y⟩
  obtain ⟨k, hk, hkf⟩ := (Piece.isPartOn_univ.2 hf).exists_inverse
  have hkU : ∀ y ∈ U, f (k y) = y := fun y hy => by
    obtain ⟨x, rfl⟩ := hUf hy
    rw [hkf x (mem_univ x)]
  have hg : Piece.IsPart (X := Y.restrict U hU) fun y : U => k y :=
    Piece.isPartOn_iff_isPart_restrict.1 (hk.mono U.2 hU (by rwa [image_univ]))
  refine ⟨fun y : U => k y, fun y => hkU y y.2, hg, ?_⟩
  -- the embedding between the open subsets
  let V : Opens X := ⟨f ⁻¹' U, U.2.preimage hf.contMDiff.continuous⟩
  have hV : ∀ (g : G), ∀ x ∈ V, g • x ∈ V := fun g x hx => by
    show f (g • x) ∈ U
    rw [hf.map_smul]
    exact hU g _ hx
  have hv := Piece.isEmbedding_val V hV
  have hv' := hv.carriesField (s := fun x : V => s x) (s' := s) fun _ => rfl
  have h1 := (hf.comp hv.isPart).codRestrict (h.comp hv' hf hv.isPart) U hU fun x : V => x.2
  have hg' := hg.isPart_codRestrict V hV fun y : U => by
    show f (k y) ∈ U
    rw [hkU y y.2]
    exact y.2
  exact hv'.comp (h1.2.symm h1.1 hg' (fun x => Subtype.ext (hkf _ (mem_univ _))) fun y : U =>
    Subtype.ext (hkU y y.2)) hv.isPart hg'

end Parts

/-- A piece is connected up to the group if it has an open map to a connected set whose fibres are
contained in orbits. -/
private theorem Piece.isConnected_of_isOpenMap {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q}
    {W : Type*} [TopologicalSpace W] {b : X → W} (hb : IsOpenMap b)
    (h : ∀ x y, b x = b y → ∃ g : G, g • x = y) (hX : IsPreconnected (range b)) :
    X.IsConnected := fun D hD hDG ⟨x₀, hx₀⟩ => by
  have h1 : ∀ x, b x ∈ b '' D → x ∈ D := by
    rintro x ⟨y, hy, hxy⟩
    obtain ⟨g, rfl⟩ := h y x hxy
    exact hDG g y hy
  have h2 : range b ⊆ b '' D ∪ b '' Dᶜ := by rw [← image_union, union_compl_self, image_univ]
  have h3 : range b ∩ (b '' D ∩ b '' Dᶜ) = ∅ := by
    refine eq_empty_of_forall_notMem fun w hw => ?_
    obtain ⟨-, hw1, y, hy, rfl⟩ := hw
    exact hy (h1 y hw1)
  rcases isPreconnected_iff_subset_of_disjoint.1 hX (b '' D) (b '' Dᶜ) (hb _ hD.isOpen)
    (hb _ hD.compl.isOpen) h2 h3 with h4 | h4
  · exact eq_univ_of_forall fun x => h1 x (h4 (mem_range_self x))
  · obtain ⟨y, hy, hxy⟩ := h4 (mem_range_self x₀)
    exact absurd (h1 y ⟨x₀, hx₀, hxy.symm⟩) hy

/-- Two maps of a connected piece which differ by elements of the group differ by one of them. -/
theorem Piece.IsConnected.exists_smul_eq {X Y : Piece (Fin 2 → ℤˣ) pairTwist} (hX : X.IsConnected)
    {f g : X → Y} (hf : Piece.IsPart f) (hg : Piece.IsPart g)
    (h : ∀ x, ∃ k : Fin 2 → ℤˣ, f x = k • g x) : ∃ k : Fin 2 → ℤˣ, ∀ x, f x = k • g x := by
  rcases isEmpty_or_nonempty X with h0 | ⟨⟨x₀⟩⟩
  · exact ⟨1, fun x => isEmptyElim x⟩
  have hcl : ∀ k : Fin 2 → ℤˣ, IsClosed {x | f x = k • g x} := fun k =>
    isClosed_eq hf.contMDiff.continuous
      ((Y.isTwist.contMDiff_smul k).continuous.comp hg.contMDiff.continuous)
  obtain ⟨k, hk⟩ := h x₀
  have hop : IsOpen {x | f x = k • g x} := by
    rw [← isClosed_compl_iff]
    convert (Set.toFinite {k' : Fin 2 → ℤˣ | k' ≠ k}).isClosed_biUnion fun k' _ => hcl k' using 1
    ext x
    simp only [mem_compl_iff, mem_ofPred, mem_iUnion, exists_prop]
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨k', hk'⟩ := h x
      exact ⟨k', fun h0 => hx (h0 ▸ hk'), hk'⟩
    · rintro ⟨k', hne, hk'⟩ hx
      rw [hk', ← inv_smul_eq_iff, smul_smul] at hx
      exact hne (inv_mul_eq_one.1 (Y.isTwist.eq_one_of_smul_eq _ _ hx)).symm
  have := hX {x | f x = k • g x} ⟨hcl k, hop⟩ (fun a x hx => ?_) ⟨x₀, hk⟩
  · exact ⟨k, fun x => this.symm.subset (mem_univ x)⟩
  · rw [mem_ofPred] at hx ⊢
    rw [hf.map_smul, hg.map_smul, hx, smul_smul, smul_smul, mul_comm]

namespace IsLabelling

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {W : Type} [TopologicalSpace W] [T2Space W] [SigmaCompactSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] {e : Fin 4 → (w : W) → TangentSpace I w}
  {A : Fin 2 → W → ℂ} {U : Opens W} {hA : IsLabelling I A U} {hE : finrank ℝ E = 4}
  {he : IsLocalFrameOn I E ∞ e univ}

/-- The covering of a connected open set is connected up to the group. -/
theorem isConnected (hU : IsPreconnected (U : Set W)) : (hA.piece hE he).IsConnected :=
  Piece.isConnected_of_isOpenMap (IsLocalDiffeomorph.isOpenMap isLocalDiffeomorph_base)
    (fun _ _ => base_eq_iff.1) (by rwa [range_base])

/-- The part of a covering over a connected open set. -/
theorem isConnected_restrict {V : Set W} (hV : IsPreconnected V) (C : Opens (hA.piece hE he))
    (hC : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ C, g • x ∈ C) (hVU : V ⊆ U)
    (h : ∀ x, x ∈ C ↔ hA.base hE he x ∈ V) : ((hA.piece hE he).restrict C hC).IsConnected := by
  refine Piece.isConnected_of_isOpenMap (X := (hA.piece hE he).restrict C hC)
    (b := fun x : C => hA.base hE he x) ((IsLocalDiffeomorph.isOpenMap
      isLocalDiffeomorph_base).comp C.isOpen.isOpenMap_subtype_val) (fun x y hxy => ?_) ?_
  · obtain ⟨g, hg⟩ := base_eq_iff.1 hxy
    exact ⟨g, Subtype.ext hg⟩
  · convert hV
    refine Subset.antisymm (range_subset_iff.2 fun x : C => (h x).1 x.2) fun w hw => ?_
    obtain ⟨x, rfl⟩ := (range_base (hA := hA) (hE := hE) (he := he)).symm.subset (hVU hw)
    exact ⟨(⟨x, (h x).2 hw⟩ : C), rfl⟩

/-- Two lifts of one map differ by an element of the group. -/
theorem exists_smul_eq {X : Piece (Fin 2 → ℤˣ) pairTwist} (hX : X.IsConnected)
    {f g : X → hA.piece hE he} (hf : Piece.IsPart f) (hg : Piece.IsPart g)
    (h : ∀ x, hA.base hE he (f x) = hA.base hE he (g x)) :
    ∃ k : Fin 2 → ℤˣ, ∀ x, f x = k • g x :=
  hX.exists_smul_eq hf hg fun x => (base_eq_iff.1 (h x).symm).imp fun _ hk => hk.symm

end IsLabelling

end FurtherProofs.PropertyP
