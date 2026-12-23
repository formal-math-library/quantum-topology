import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.LisseParts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.TranslatedSheaves

/-!
# Open substacks over which a uniform system is constant

Let an affine algebraic group act on an affine variety. The members of a uniform system of sheaves
are locally constant over an open part of every closed subset of the variety. If the closed subset
is stable under the group, then they are so over the translates of the open part.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_openPart_isConstantOver`
-/

open CategoryTheory Opposite TensorProduct TopologicalSpace WebsterWilliamson QuotientStack

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- A nonempty locally closed subset of a noetherian space has an open part that is irreducible. -/
theorem exists_isIrreducible_inter {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    {C W : Set X} (hW : IsOpen W) (h : (C ∩ W).Nonempty) :
    ∃ O ⊆ W, IsOpen O ∧ IsIrreducible (C ∩ O) := by
  obtain ⟨x, hx⟩ := h
  have hZ := irreducibleComponent_mem_irreducibleComponents (⟨x, hx⟩ : ↥(C ∩ W))
  obtain ⟨_, ⟨O, hO, rfl⟩, hO', hOZ⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ hZ
  refine ⟨W ∩ O, Set.inter_subset_left, hW.inter hO, ?_⟩
  have h : IsIrreducible ((↑) ⁻¹' O : Set ↥(C ∩ W)) := ⟨hO',
    isIrreducible_irreducibleComponent.2.open_subset (hO.preimage continuous_subtype_val) hOZ⟩
  convert h.image _ continuous_subtype_val.continuousOn using 1
  rw [Subtype.image_preimage_coe, Set.inter_assoc]

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {R : Type} [CommRing R]

open Weil in
/-- A sheaf is constant over a subset, if it is so over one with the same closed points. -/
theorem _root_.WebsterWilliamson.IsConstantOver.mono_of_forall {p : LisseEtale S F}
    {D D' : Set (PrimeSpectrum p.ring)} {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}
    (h : IsConstantOver D K) (hD : ∀ {Q : GeometricPoint S F} (f : Q.scheme ⟶ p),
      spectrumMap f Q.prime ∈ D' → spectrumMap f Q.prime ∈ D) :
    IsConstantOver D' K := fun P f hf hP ↦ by
  obtain ⟨h₀, Q, a, σ, hσ, h₁⟩ := h P f hf (hD f hP)
  exact ⟨h₀, Q, a, σ, hσ, fun P' g hg ↦ h₁ P' g (hD _ hg)⟩

omit [Fintype k] in
/-- An ideal of the ring of functions on the space gives an open subspace. -/
theorem exists_openPart_spaceStack {T : Type} [CommRing T] [Algebra k T] {x : S.Points T}
    (hx : ∀ (B : Type) [CommRing B] [Algebra k B] (y : S.Points B),
      ∃! f : T →ₐ[k] B, mapPoint f x = y) (J : Ideal T) :
    ∃ W : OpenPart S.spaceStack, ∀ (L : Type) [Field L] [Algebra k L] (f : T →ₐ[k] L),
      (mapPoint f x : S.Points L) ∈ W.1 L ↔ J.map f = ⊤ := by
  obtain ⟨W, hW⟩ := exists_openPart_of_forall_field (S := S.spaceStack)
    (P := fun L _ _ (y : S.Points L) ↦ ∀ f : T →ₐ[k] L, mapPoint f x = y → J.map f = ⊤)
    (fun _ _ _ _ _ h ↦ h) fun A _ _ (y : S.Points A) ↦ by
      obtain ⟨f, rfl, -⟩ := hx A y
      refine ⟨J.map f, fun L _ _ g ↦ ?_⟩
      have h : mapPoint (S := S) g (mapPoint f x) = mapPoint (g.comp f) x := (mapPoint_comp ..).symm
      rw [Ideal.map_mapₐ]
      exact ⟨fun h' ↦ h' _ h.symm, fun h' f' hf' ↦ (hx L _).unique (hf'.trans h) rfl ▸ h'⟩
  refine ⟨W, fun L _ _ f ↦ (hW L _).trans ⟨fun h ↦ h f rfl, fun h f' hf' ↦ ?_⟩⟩
  rwa [(hx L _).unique hf' rfl]

omit [Fintype k] [IsAlgClosure k F] in
/-- A translate of a point lies in an open subspace, if it does so over an extension of the
algebraically closed field. -/
theorem exists_smul_mem [IsAlgClosed F] {H : Type} [CommRing H] [Algebra k H]
    [Algebra.FiniteType k H] {g : S.Group H} (hg : ∀ (B : Type) [CommRing B] [Algebra k B]
      (y : S.Group B), ∃! f : H →ₐ[k] B, mapGroup f g = y) {W : OpenPart S.spaceStack}
    {y : S.Points F} {M : Type} [Field M] [Algebra k M] {j : F →ₐ[k] M} {t : S.Group M}
    (h : (t • mapPoint j y : S.Points M) ∈ W.1 M) :
    ∃ t : S.Group F, (t • y : S.Points F) ∈ W.1 F := by
  obtain ⟨τ, rfl, -⟩ := hg M t
  let i₁ : F →ₐ[k] F ⊗[k] H := Algebra.TensorProduct.includeLeft
  let i₂ : H →ₐ[k] F ⊗[k] H := Algebra.TensorProduct.includeRight
  let u : S.Points (F ⊗[k] H) := mapGroup i₂ g • mapPoint i₁ y
  have hu {C : Type} [CommRing C] [Algebra k C] (a : F →ₐ[k] C) (b : H →ₐ[k] C) :
      mapPoint (S := S) (Algebra.TensorProduct.productMap a b) u = mapGroup b g • mapPoint a y := by
    rw [mapPoint_smul, ← mapGroup_comp, ← mapPoint_comp, Algebra.TensorProduct.productMap_left,
      Algebra.TensorProduct.productMap_right]
  obtain ⟨J, hJ⟩ := W.2 (F ⊗[k] H) u
  let φ := Algebra.TensorProduct.productMap j τ
  have h₁ : J.map φ = ⊤ := (hJ M φ).1 ((hu j τ).symm ▸ h)
  obtain ⟨z, hzJ, hz⟩ :=
    SetLike.not_le_iff_exists.1 ((map_eq_top_iff_not_le_ker φ.toRingHom J).1 h₁)
  have := RingHom.ker_isPrime φ.toRingHom
  obtain ⟨t, ht⟩ := exists_productMap_notMem (F := F) hz
  have h₂ : Algebra.TensorProduct.productMap (.id k F) t z ≠ 0 := fun h₀ ↦ ht (by
    rw [show (IsScalarTower.toAlgHom k F F).comp t = t from rfl, h₀]
    exact zero_mem _)
  refine ⟨mapGroup t g, ?_⟩
  have h₃ := (hJ F (Algebra.TensorProduct.productMap (.id k F) t)).2
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hzJ) h₂.isUnit)
  exact ((hu (.id k F) t).trans (congrArg (mapGroup t g • ·) (mapPoint_id y))) ▸ h₃

/-- Let an open subset of an affine scheme over the stack meet a closed subset. Then there is a
smaller one that also does, such that all members of a uniform system are constant over the part of
the closed subset there. -/
theorem exists_isOpen_isConstantOver {T : Type} [CommRing T] [Algebra k T] [Algebra.FiniteType k T]
    {x : S.Points T} (hx : IsSmooth x) {H : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}
    (hH : IsUniform H) {C W : Set (PrimeSpectrum T)} (hW : IsOpen W) (h : (C ∩ W).Nonempty) :
    ∃ O ⊆ W, IsOpen O ∧ (C ∩ O).Nonempty ∧ ∀ m, IsConstantOver (p := hx.scheme F)
      (PrimeSpectrum.comap (Algebra.TensorProduct.includeRight : T →ₐ[k] F ⊗[k] T).toRingHom ⁻¹'
        (C ∩ O)) (H.obj m) := by
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing k T
  let p := hx.scheme F
  have : IsNoetherianRing p.ring := Algebra.FiniteType.isNoetherianRing F (F ⊗[k] T)
  let f : T →+* p.ring := (Algebra.TensorProduct.includeRight : T →ₐ[k] F ⊗[k] T).toRingHom
  have hf : f.IsIntegral := by
    have h₁ : (algebraMap T (T ⊗[k] F)).IsIntegral := algebraMap_isIntegral_iff.2 inferInstance
    exact h₁.trans _ (Algebra.TensorProduct.comm k T F).toRingHom
      (RingHom.isIntegral_of_surjective _ (Algebra.TensorProduct.comm k T F).surjective)
  obtain ⟨O₁, hO₁W, hO₁, hO₁C⟩ := exists_isIrreducible_inter hW h
  obtain ⟨O₂, hO₂, hO₂', hc⟩ := exists_isOpen_comap hf isClosed_closure hO₁C.closure
    (q := fun D ↦ ∀ m, IsConstantOver D (H.obj m)) (fun D hD hD' ↦ hH p D hD hD')
    (fun D D' hD h m ↦ (h m).mono hD)
  refine ⟨O₁ ∩ O₂, Set.inter_subset_left.trans hO₁W, hO₁.inter hO₂, ?_, fun m ↦ ?_⟩
  · obtain ⟨z, hz, hz'⟩ := hO₂'
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hz O₂ hO₂ hz'
    exact ⟨w, hw'.1, hw'.2, hw⟩
  · refine .of_isOpen fun T hT ↦ ?_
    obtain ⟨O, hO, hTO, h⟩ := hc T ⟨subset_closure ⟨hT.1, hT.2.1⟩, hT.2.2⟩
    exact ⟨O, hO, hTO, (h m).mono fun T' hT' ↦
      ⟨⟨subset_closure ⟨hT'.1.1, hT'.1.2.1⟩, hT'.1.2.2⟩, hT'.2⟩⟩

omit [Fintype k] in
/-- The points with values in a field where an ideal becomes the whole ring. -/
theorem map_eq_top_iff_comap_bot {T L : Type} [CommRing T] [Field L] [Algebra k T] [Algebra k L]
    (e : T →ₐ[k] L) (I : Ideal T) :
    I.map e = ⊤ ↔ PrimeSpectrum.comap e.toRingHom ⊥ ∉ PrimeSpectrum.zeroLocus (I : Set T) :=
  map_eq_top_iff_not_le_ker e.toRingHom I

/-- Let an open substack `V` meet the complement of an open substack `U`. Then there is a smaller
one that also does, such that all members of a uniform system are constant over the complement of
`U` near its points. -/
theorem exists_openPart_isConstantOver [S.IsAlgebraic] {T : Type} [CommRing T] [Algebra k T]
    [Algebra.FiniteType k T] {x : S.Points T} (hx : ∀ (B : Type) [CommRing B] [Algebra k B]
      (y : S.Points B), ∃! f : T →ₐ[k] B, mapPoint f x = y) (hx' : IsSmooth x)
    {H : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} (hH : IsUniform H)
    {U V : OpenPart S} (h : ¬ V.1 ≤ U.1) :
    ∃ V' : OpenPart S, V'.1 ≤ V.1 ∧ ¬ V'.1 ≤ U.1 ∧ ∀ P : GeometricPoint S F, P.point ∈ V'.1 F →
      P.point ∉ U.1 F → ∀ D : Set (PrimeSpectrum P.scheme.ring),
        (∀ {Q : GeometricPoint S F} (f : Q.scheme ⟶ P.scheme), Weil.spectrumMap f Q.prime ∈ D →
          Q.point ∉ U.1 F) → ∃ O : Set (PrimeSpectrum P.scheme.ring), IsOpen O ∧ P.prime ∈ O ∧
            ∀ m, IsConstantOver (D ∩ O) (H.obj m) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨I, hI⟩ := U.2 T x
  obtain ⟨J, hJ⟩ := V.2 T x
  let C := PrimeSpectrum.zeroLocus (I : Set T)
  let W : Set (PrimeSpectrum T) := (PrimeSpectrum.zeroLocus (J : Set T))ᶜ
  have hW : IsOpen W := (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
  have hU {L : Type} [Field L] [Algebra k L] (e : T →ₐ[k] L) :
      mapPoint e x ∈ U.1 L ↔ PrimeSpectrum.comap e.toRingHom ⊥ ∉ C :=
    (hI L e).trans (map_eq_top_iff_comap_bot e I)
  have hV {L : Type} [Field L] [Algebra k L] (e : T →ₐ[k] L) :
      mapPoint e x ∈ V.1 L ↔ PrimeSpectrum.comap e.toRingHom ⊥ ∈ W :=
    (hJ L e).trans (map_eq_top_iff_comap_bot e J)
  have hCW : (C ∩ W).Nonempty := by
    by_contra h'
    refine h fun A _ _ y hy ↦ OpenPart.mem_of_forall_field fun L _ _ f ↦ ?_
    obtain ⟨e, he, -⟩ := hx L (mapPoint f y)
    rw [← he, hU]
    exact fun hC ↦ h' ⟨_, hC, (hV e).1 (he ▸ OpenPart.map f hy)⟩
  obtain ⟨O, hOW, hO, hCO, hc⟩ := exists_isOpen_isConstantOver (F := F) hx' hH hW hCW
  obtain ⟨K, hK⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 hO.isClosed_compl
  obtain ⟨W', hW'⟩ := exists_openPart_spaceStack hx K
  replace hW' {L : Type} [Field L] [Algebra k L] (e : T →ₐ[k] L) :
      (mapPoint e x : S.Points L) ∈ W'.1 L ↔ PrimeSpectrum.comap e.toRingHom ⊥ ∈ O :=
    (hW' L e).trans ((map_eq_top_iff_comap_bot e K).trans (by
      rw [← hK, Set.notMem_compl_iff]))
  obtain ⟨G, _, _, g, _, hg⟩ := exists_universal_group S
  obtain ⟨V', hV', hV''⟩ := exists_translates hg W'
  refine ⟨V', fun A _ _ y hy ↦ OpenPart.mem_of_forall_field fun L _ _ f ↦ ?_, fun h' ↦ ?_, ?_⟩
  · obtain ⟨M, _, _, j, t, ht⟩ := hV'' L _ (OpenPart.map f hy)
    obtain ⟨e, he, -⟩ := hx M (t • mapPoint j (mapPoint f y))
    have h₁ := (hV e).2 (hOW ((hW' e).1 (he ▸ ht)))
    rw [he] at h₁
    exact mem_of_mapPoint_mem j (((V.1 M).smul_mem_iff' t).1 h₁)
  · obtain ⟨P, hPC, hPO⟩ := hCO
    obtain ⟨L, _, _, e, he⟩ := exists_ker_eq k P.asIdeal
    have he' : PrimeSpectrum.comap e.toRingHom ⊥ = P := PrimeSpectrum.ext he
    exact (hU e).1 (h' L _ _ (hV' L _ _ ((hW' e).2 (he' ▸ hPO)))) (he' ▸ hPC)
  · intro P hP hPU D hD
    obtain ⟨M, _, _, j, t, ht⟩ := hV'' F P.point hP
    have : Algebra.FiniteType k G := inferInstance
    obtain ⟨t, ht⟩ := exists_smul_mem hg ht
    let s := mapGroup P.scheme.structureMap t
    obtain ⟨a, ha, -⟩ := hx P.scheme.ring (s • P.scheme.point)
    let b : F ⊗[k] T →ₐ[k] P.scheme.ring :=
      Algebra.TensorProduct.productMap P.scheme.structureMap a
    have hb : b.comp Algebra.TensorProduct.includeRight = a :=
      Algebra.TensorProduct.productMap_right ..
    let f : P.scheme ⟶ hx'.scheme F := .mk (q := hx'.scheme F) b
      (Algebra.TensorProduct.productMap_left ..) s
        (ha.symm.trans ((congrArg (mapPoint · x) hb.symm).trans (mapPoint_comp ..)))
    refine ⟨Weil.spectrumMap f ⁻¹' (PrimeSpectrum.comap
      (Algebra.TensorProduct.includeRight : T →ₐ[k] F ⊗[k] T).toRingHom ⁻¹' O),
        (hO.preimage (PrimeSpectrum.continuous_comap _)).preimage (Weil.spectrumMap f).continuous,
          ?_, fun m ↦ ((hc m).preimage f).mono_of_forall fun {Q} h hQ ↦ ?_⟩
    · have h₁ : mapPoint (P.value.comp a) x = t • P.point := by
        rw [mapPoint_comp, ha, mapPoint_smul, ← mapGroup_comp, P.value_comp_structureMap,
          mapGroup_id]
        rfl
      have h₂ := (hW' (P.value.comp a)).1 (h₁ ▸ ht)
      rw [← hb] at h₂
      exact h₂
    · have h₁ : mapPoint ((Q.value.comp h.algHom).comp a) x =
          (mapGroup (Q.value.comp h.algHom) s * mapGroup Q.value h.translation) • Q.point := by
        rw [mapPoint_comp, ha, mapPoint_smul, mul_smul, mapPoint_comp, ← h.translation_smul,
          mapPoint_smul]
        rfl
      have h₂ := not_not.1 (mt (hU ((Q.value.comp h.algHom).comp a)).2 fun h' ↦ hD h hQ.1
        (((U.1 F).smul_mem_iff' _).1 (h₁ ▸ h')))
      rw [← hb] at h₂
      exact ⟨h₂, hQ.2⟩

end FurtherNotions.WebsterWilliamson
