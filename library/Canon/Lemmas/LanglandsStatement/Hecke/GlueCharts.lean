import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.Rigid
import Canon.Lemmas.LanglandsStatement.Hecke.GlueTorsorHom

/-!
# Maps of torsors glue from an open and a completion

An open `U` of `Y` and a map `i : D ⟶ Y` have gluing charts when `Y` has arbitrarily small affine
open charts on which `U` is where a regular `f` is invertible and over which `D` is the spectrum
of a completion along `f`. Then two torsors on `Y` which receive one compatible pair of torsors
on `U` and on `D` are identified by a map respecting the pairs.

## Main results

* `BeilinsonDrinfeldGrassmannian.HasGlueCharts.torsor_hom_ext`
* `BeilinsonDrinfeldGrassmannian.HasGlueCharts.exists_hom`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor

namespace BeilinsonDrinfeldGrassmannian

variable {k : Type u} [Field k] {Y U D : Over (Spec (CommRingCat.of k))}

/-- `jU` and `i` have gluing charts: small affine opens on which `jU` is where a regular `f` is
invertible and over which `i` is a completion along `f`. -/
def HasGlueCharts (jU : U ⟶ Y) (i : D ⟶ Y) : Prop :=
  IsOpenImmersion jU.left ∧ ∀ (O : Y.left.Opens) (y : Y.left), y ∈ O →
    ∃ (S T : Type u) (_ : CommRing S) (_ : CommRing T) (_ : Algebra k S) (_ : Algebra k T)
      (_ : Algebra S T) (_ : IsScalarTower k S T) (f : S)
      (c : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y)
      (v : (Spec (.of (Localization.Away f))).asOver (Spec (.of k)) ⟶ U)
      (e : (Spec (.of T)).asOver (Spec (.of k)) ⟶ D),
      IsOpenImmersion c.left ∧ Set.range c.left ⊆ O ∧ y ∈ Set.range c.left ∧
        IsSMulRegular S f ∧ IsPowerCompletion f T ∧
        IsPullback v (specInclusion k S (Localization.Away f)) jU c ∧
        IsPullback e (specInclusion k S T) i c

variable {jU : U ⟶ Y} {i : D ⟶ Y}

/-- Gluing charts restrict to opens. -/
theorem HasGlueCharts.of_isPullback (h : HasGlueCharts jU i) {V U' D' : Over (Spec (.of k))}
    {c₀ : V ⟶ Y} [IsOpenImmersion c₀.left] {pU : U' ⟶ U} {jU' : U' ⟶ V} {pD : D' ⟶ D}
    {i' : D' ⟶ V} (hU : IsPullback pU jU' jU c₀) (hD : IsPullback pD i' i c₀) :
    HasGlueCharts jU' i' := by
  refine ⟨MorphismProperty.of_isPullback (hU.map (Over.forget _)) h.1, fun O y hy => ?_⟩
  obtain ⟨S, T, iS, iT, iA, iB, iC, iD, f, c, v, e, hc, hle, ⟨z, hz⟩, hf, hT, hv, he⟩ :=
    h.2 (c₀.left ''ᵁ O) (c₀.left y) ⟨y, hy, rfl⟩
  have hsub : Set.range c.left ⊆ Set.range c₀.left := fun p hp => by
    obtain ⟨q, -, hq⟩ := hle hp
    exact ⟨q, hq⟩
  let c' : (Spec (.of S)).asOver (Spec (.of k)) ⟶ V :=
    Over.homMk (IsOpenImmersion.lift c₀.left c.left hsub)
      (by rw [← Over.w c₀, IsOpenImmersion.lift_fac_assoc, Over.w])
  have hc' : c' ≫ c₀ = c := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hsub)
  have hw : ∀ p, c₀.left (c'.left p) = c.left p := fun p => congrArg (fun t => t.left p) hc'
  refine ⟨S, T, iS, iT, iA, iB, iC, iD, f, c',
    hU.lift v (specInclusion k S (Localization.Away f) ≫ c') (by rw [Category.assoc, hc', hv.w]),
    hD.lift e (specInclusion k S T ≫ c') (by rw [Category.assoc, hc', he.w]), ?_, ?_, ?_, hf, hT,
    IsPullback.of_right (by rw [hU.lift_fst, hc']; exact hv) (hU.lift_snd _ _ _) hU,
    IsPullback.of_right (by rw [hD.lift_fst, hc']; exact he) (hD.lift_snd _ _ _) hD⟩
  · have : IsOpenImmersion (c'.left ≫ c₀.left) := by rwa [← Over.comp_left, hc']
    exact IsOpenImmersion.of_comp c'.left c₀.left
  · rintro _ ⟨p, rfl⟩
    obtain ⟨q, hq, hq'⟩ := hle ⟨p, rfl⟩
    rwa [← c₀.left.isOpenEmbedding.injective (hq'.trans (hw p).symm)]
  · exact ⟨z, c₀.left.isOpenEmbedding.injective ((hw z).trans hz)⟩

/-- The open of a pair with gluing charts is flatly dense. -/
theorem HasGlueCharts.isFlatlyDense (h : HasGlueCharts jU i) :
    ∀ [IsOpenImmersion jU.left], IsFlatlyDense jU.left.opensRange := by
  intro _
  choose S T iS iT iA iB iC iD f c v e hc _ hy hf hT hv he using fun y => h.2 ⊤ y trivial
  refine @isFlatlyDense_of_cover _ _ _ (fun y => CommRingCat.of (S y)) (fun y => (c y).left) hc f
    hf (fun y p hp => ?_)
    fun y => .inr ⟨y, hy y⟩
  obtain ⟨q, hq⟩ := (PrimeSpectrum.localization_away_comap_range
    (Localization.Away (f y)) (f y)).ge hp
  refine ⟨(v y).left q, ?_⟩
  exact (congrArg (fun t => t.left q) (hv y).w).trans (congrArg (c y).left hq)

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- Maps to a torsor which agree over the open agree. -/
theorem HasGlueCharts.torsor_hom_ext (h : HasGlueCharts jU i)
    (N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y) {X : Over (Spec (.of k))}
    (π : X ⟶ Y) [Flat π.left] {f g : X ⟶ N.tot} (hf : f ≫ N.proj = π) (hg : g ≫ N.proj = π)
    (e : ∀ {T : Over (Spec (.of k))} (s : T ⟶ X) (r : T ⟶ U),
      s ≫ π = r ≫ jU → s ≫ f = s ≫ g) : f = g := by
  have := h.1
  have : IsAffine ((Spec (.of H)).asOver (Spec (.of k))).left :=
    inferInstanceAs (IsAffine (Spec (.of H)))
  let O := π.left ⁻¹ᵁ jU.left.opensRange
  have hO : Set.range (O.ι ≫ π.left) ⊆ Set.range jU.left := by
    rintro _ ⟨p, rfl⟩
    exact p.2
  let r : Over.mk (O.ι ≫ X.hom) ⟶ U := Over.homMk (IsOpenImmersion.lift jU.left _ hO) (by
    rw [← Over.w jU, IsOpenImmersion.lift_fac_assoc, Category.assoc, Over.w π]
    rfl)
  exact h.isFlatlyDense.torsor_hom_ext N π hf hg
    (e (openInclusion O) r (Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hO).symm))

/-- The punctured spectrum of a completion is the inverse image of the complement of the
divisor. -/
theorem isPullback_specInclusion_away {S T : Type u} [CommRing S] [CommRing T] [Algebra k S]
    [Algebra k T] [Algebra S T] [IsScalarTower k S T] (f : S)
    [Algebra (Localization.Away f) (Localization.Away (algebraMap S T f))]
    [IsScalarTower S (Localization.Away f) (Localization.Away (algebraMap S T f))]
    [IsScalarTower k (Localization.Away f) (Localization.Away (algebraMap S T f))] :
    IsPullback
      (specInclusion k (Localization.Away f) (Localization.Away (algebraMap S T f)))
      (specInclusion k T (Localization.Away (algebraMap S T f)))
      (specInclusion k S (Localization.Away f)) (specInclusion k S T) := by
  have : IsOpenImmersion (specInclusion k S (Localization.Away f)).left :=
    IsOpenImmersion.of_isLocalization (R := S) (S := Localization.Away f) f
  have : IsOpenImmersion (specInclusion k T (Localization.Away (algebraMap S T f))).left :=
    IsOpenImmersion.of_isLocalization (R := T) (S := Localization.Away (algebraMap S T f))
      (algebraMap S T f)
  refine (isPullback_of_preimage ?_ fun z y hy => ?_).flip
  · rw [← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
    congr 1
    exact AlgHom.ext fun s => (IsScalarTower.algebraMap_apply S T _ s).symm.trans
      (IsScalarTower.algebraMap_apply S (Localization.Away f) _ s)
  · refine (PrimeSpectrum.localization_away_comap_range
      (Localization.Away (algebraMap S T f)) (algebraMap S T f)).ge ?_
    exact ((PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).le ⟨y, hy⟩ :
      (PrimeSpectrum.comap (algebraMap S T) z) ∈ PrimeSpectrum.basicOpen f)

/-- The map between the localisations away from an element and from its image. -/
@[reducible] def awayAlgebra {S : Type u} [CommRing S] (f : S) (T : Type u) [CommRing T]
    [Algebra S T] : Algebra (Localization.Away f) (Localization.Away (algebraMap S T f)) :=
  (IsLocalization.Away.lift (S := Localization.Away f) f
    (g := algebraMap S (Localization.Away (algebraMap S T f)))
    (by rw [IsScalarTower.algebraMap_apply S T (Localization.Away (algebraMap S T f))]
        exact IsLocalization.Away.algebraMap_isUnit (algebraMap S T f))).toAlgebra

/-- The map of localisations is over the ring. -/
theorem isScalarTower_awayAlgebra {S : Type u} [CommRing S] (f : S) (T : Type u) [CommRing T]
    [Algebra S T] :
    letI := awayAlgebra f T
    IsScalarTower S (Localization.Away f) (Localization.Away (algebraMap S T f)) :=
  letI := awayAlgebra f T
  .of_algebraMap_eq fun s => (IsLocalization.Away.lift_eq f _ s).symm

/-- Restrictions of compatible maps of torsors are compatible. -/
theorem restrict_comp_eq {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y' U' D' Dp' : Over B}
    {Y₀ U₀ D₀ Dp₀ : Over B} {c : Y' ⟶ Y₀} {v : U' ⟶ U₀} {e : D' ⟶ D₀} {e' : Dp' ⟶ Dp₀}
    {j₀ : U₀ ⟶ Y₀} {i₀ : D₀ ⟶ Y₀} {u₀ : Dp₀ ⟶ U₀} {w₀ : Dp₀ ⟶ D₀} {P : SchemeTorsor G U₀}
    {Q : SchemeTorsor G D₀} {M : SchemeTorsor G Dp₀} {N : SchemeTorsor G Y₀}
    {eP : MapOver u₀ M P} {eQ : MapOver w₀ M Q} {a : MapOver j₀ P N} {b : MapOver i₀ Q N}
    (h : eP.hom ≫ a.hom = eQ.hom ≫ b.hom) {j' : U' ⟶ Y'} {i' : D' ⟶ Y'} {u' : Dp' ⟶ U'}
    {w' : Dp' ⟶ D'} (hu : u' ≫ v = e' ≫ u₀) (hw : w' ≫ e = e' ≫ w₀) (hj : j' ≫ c = v ≫ j₀)
    (hi : i' ≫ c = e ≫ i₀) (hI : u' ≫ j' = w' ≫ i') :
    (eP.restrict u' hu).hom ≫ (a.restrict j' hj).hom =
      (eQ.restrict w' hw).hom ≫ (b.restrict i' hi).hom := by
  refine (N.isPullback_pullbackFst c).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, MapOver.restrict_hom_fst, MapOver.restrict_hom_fst,
      MapOver.restrict_hom_fst_assoc, MapOver.restrict_hom_fst_assoc, h]
  · rw [Category.assoc, Category.assoc, MapOver.restrict_hom_proj, MapOver.restrict_hom_proj,
      MapOver.restrict_hom_proj_assoc, MapOver.restrict_hom_proj_assoc, hI]

variable {Dp : Over (Spec (CommRingCat.of k))} {u : Dp ⟶ U} {w : Dp ⟶ D}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) U}
  {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) D}
  {M : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Dp}
  {N₁ N₂ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}

/-- **Torsors with the same restrictions to the open and to the completion, compatibly on their
intersection, are identified.** -/
theorem HasGlueCharts.exists_hom (h : HasGlueCharts jU i) (hDp : IsPullback u w jU i)
    (eP : MapOver u M P) (eQ : MapOver w M Q) (a₁ : MapOver jU P N₁) (b₁ : MapOver i Q N₁)
    (h₁ : eP.hom ≫ a₁.hom = eQ.hom ≫ b₁.hom) (a₂ : MapOver jU P N₂) (b₂ : MapOver i Q N₂)
    (h₂ : eP.hom ≫ a₂.hom = eQ.hom ≫ b₂.hom) :
    ∃ m : N₁ ⟶ N₂, a₁.hom ≫ m.hom = a₂.hom ∧ b₁.hom ≫ m.hom = b₂.hom := by
  choose S T iS iT iA iB iC iD f c v e hc hle hy hf hT hv he using fun y => h.2 ⊤ y trivial
  have hfam : IsOpenFamily c := ⟨hc, fun y => ⟨y, hy y⟩⟩
  have hq : IsOpenFamily fun y => N₁.pullbackFst (c y) :=
    hfam.of_isPullback fun y => N₁.isPullback_pullbackFst (c y)
  have loc : ∀ y, ∃ m : N₁.pullback (c y) ⟶ N₂.pullback (c y),
      (∀ {T₀ : Over (Spec (.of k))} (s : T₀ ⟶ (N₁.pullback (c y)).tot) (z : T₀ ⟶ P.tot),
        z ≫ a₁.hom = s ≫ N₁.pullbackFst (c y) →
          s ≫ m.hom ≫ N₂.pullbackFst (c y) = z ≫ a₂.hom) ∧
      ∀ {T₀ : Over (Spec (.of k))} (s : T₀ ⟶ (N₁.pullback (c y)).tot) (z : T₀ ⟶ Q.tot),
        z ≫ b₁.hom = s ≫ N₁.pullbackFst (c y) →
          s ≫ m.hom ≫ N₂.pullbackFst (c y) = z ≫ b₂.hom := by
    intro y
    let _ := awayAlgebra (f y) (T y)
    have := isScalarTower_awayAlgebra (f y) (T y)
    have : IsScalarTower k (Localization.Away (f y))
        (Localization.Away (algebraMap (S y) (T y) (f y))) := .of_algebraMap_eq fun r => by
      rw [IsScalarTower.algebraMap_apply k (S y) (Localization.Away (f y)),
        ← IsScalarTower.algebraMap_apply (S y) (Localization.Away (f y)),
        ← IsScalarTower.algebraMap_apply k (S y)]
    have hI := isPullback_specInclusion_away (k := k) (T := T y) (f y)
    let e' := hDp.lift
      (specInclusion k (Localization.Away (f y))
        (Localization.Away (algebraMap (S y) (T y) (f y))) ≫ v y)
      (specInclusion k (T y) (Localization.Away (algebraMap (S y) (T y) (f y))) ≫ e y)
      (by rw [Category.assoc, (hv y).w, reassoc_of% hI.w, Category.assoc, (he y).w])
    let ea := eP.restrict (j := v y) (j' := e') _ (hDp.lift_fst _ _ _).symm
    let eb := eQ.restrict (j := e y) (j' := e') _ (hDp.lift_snd _ _ _).symm
    let A := fun (N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y) (a : MapOver jU P N) =>
      a.restrict (j := c y) (j' := v y) _ (hv y).w.symm
    let B := fun (N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y) (b : MapOver i Q N) =>
      b.restrict (j := c y) (j' := e y) _ (he y).w.symm
    have hA : ∀ N a, (A N a).hom ≫ N.pullbackFst (c y) = P.pullbackFst (v y) ≫ a.hom :=
      fun N a => MapOver.restrict_hom_fst _ _ _
    have hB : ∀ N b, (B N b).hom ≫ N.pullbackFst (c y) = Q.pullbackFst (e y) ≫ b.hom :=
      fun N b => MapOver.restrict_hom_fst _ _ _
    have hw : ∀ N a b, eP.hom ≫ a.hom = eQ.hom ≫ b.hom →
        ea.hom ≫ (A N a).hom = eb.hom ≫ (B N b).hom :=
      fun N a b hab => restrict_comp_eq hab _ _ _ _ hI.w
    obtain ⟨m, hm₁, hm₂⟩ := (hT y).exists_hom (hf y) ea eb (A N₁ a₁) (B N₁ b₁) (hw N₁ a₁ b₁ h₁)
      (A N₂ a₂) (B N₂ b₂) (hw N₂ a₂ b₂ h₂)
    refine ⟨m, fun {T₀} s z hz => ?_, fun {T₀} s z hz => ?_⟩
    · let t := (hv y).lift (z ≫ P.proj) (s ≫ (N₁.pullback (c y)).proj) (by
        rw [Category.assoc, ← a₁.isPullback.w, reassoc_of% hz, Category.assoc,
          (N₁.isPullback_pullbackFst (c y)).w])
      let z' := (P.isPullback_pullbackFst (v y)).lift z t ((hv y).lift_fst _ _ _).symm
      have hz' : z' ≫ P.pullbackFst (v y) = z := IsPullback.lift_fst _ _ _ _
      have hs : z' ≫ (A N₁ a₁).hom = s := by
        refine (N₁.isPullback_pullbackFst (c y)).hom_ext ?_ ?_
        · rw [Category.assoc, hA, reassoc_of% hz', hz]
        · rw [Category.assoc, (A N₁ a₁).isPullback.w, IsPullback.lift_snd_assoc,
            IsPullback.lift_snd]
      rw [← hs, Category.assoc, reassoc_of% hm₁, hA, reassoc_of% hz']
    · let t := (he y).lift (z ≫ Q.proj) (s ≫ (N₁.pullback (c y)).proj) (by
        rw [Category.assoc, ← b₁.isPullback.w, reassoc_of% hz, Category.assoc,
          (N₁.isPullback_pullbackFst (c y)).w])
      let z' := (Q.isPullback_pullbackFst (e y)).lift z t ((he y).lift_fst _ _ _).symm
      have hz' : z' ≫ Q.pullbackFst (e y) = z := IsPullback.lift_fst _ _ _ _
      have hs : z' ≫ (B N₁ b₁).hom = s := by
        refine (N₁.isPullback_pullbackFst (c y)).hom_ext ?_ ?_
        · rw [Category.assoc, hB, reassoc_of% hz', hz]
        · rw [Category.assoc, (B N₁ b₁).isPullback.w, IsPullback.lift_snd_assoc,
            IsPullback.lift_snd]
      rw [← hs, Category.assoc, reassoc_of% hm₂, hB, reassoc_of% hz']
  choose m hmP hmQ using loc
  let g := fun y => (m y).hom ≫ N₂.pullbackFst (c y)
  have hg : ∀ y, g y ≫ N₂.proj = N₁.pullbackFst (c y) ≫ N₁.proj := fun y => by
    rw [Category.assoc, (N₂.isPullback_pullbackFst (c y)).w, reassoc_of% (m y).hom_proj,
      (N₁.isPullback_pullbackFst (c y)).w]
  obtain ⟨F, hF⟩ := hq.exists_desc_overlaps g fun y y' {T₀} p q _ hpq => by
    have : Flat ((p ≫ N₁.pullbackFst (c y)) ≫ N₁.proj).left := by
      have := N₁.flat
      have := hq.isOpenImmersion y
      simp only [Over.comp_left]
      infer_instance
    refine h.torsor_hom_ext N₂ ((p ≫ N₁.pullbackFst (c y)) ≫ N₁.proj) ?_ ?_ fun s r hr => ?_
    · rw [Category.assoc, hg, Category.assoc]
    · rw [Category.assoc, hg, ← Category.assoc, hpq]
    · let z := a₁.isPullback.lift (s ≫ p ≫ N₁.pullbackFst (c y)) r (by simpa using hr)
      have hz : z ≫ a₁.hom = s ≫ p ≫ N₁.pullbackFst (c y) := IsPullback.lift_fst _ _ _ _
      exact ((Category.assoc _ _ _).symm.trans (hmP y (s ≫ p) z (by rw [hz, Category.assoc]))).trans
        ((Category.assoc _ _ _).symm.trans
          (hmP y' (s ≫ q) z (by rw [hz, Category.assoc, hpq]))).symm
  have hqG : IsOpenFamily fun y => lift (fst (N₁.pullback (c y)).tot
      ((Spec (.of H)).asOver (Spec (.of k))) ≫ N₁.pullbackFst (c y)) (snd _ _) :=
    hq.of_isPullback fun y => isPullback_map_fst _ _
  refine ⟨⟨F, hq.hom_ext fun y => ?_, hqG.hom_ext fun y => ?_⟩, ?_, ?_⟩
  · rw [reassoc_of% hF y, hg]
  · rw [← Category.assoc, ← N₁.act_pullbackFst (c y), Category.assoc, hF, ← Category.assoc,
      (m y).act_hom, Category.assoc, N₂.act_pullbackFst]
    simp only [comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc, hF, g]
  · refine (hq.of_isPullback fun y => IsPullback.of_hasPullback a₁.hom
      (N₁.pullbackFst (c y))).hom_ext fun y => ?_
    rw [reassoc_of% pullback.condition, hF]
    exact hmP y _ _ pullback.condition
  · refine (hq.of_isPullback fun y => IsPullback.of_hasPullback b₁.hom
      (N₁.pullbackFst (c y))).hom_ext fun y => ?_
    rw [reassoc_of% pullback.condition, hF]
    exact hmQ y _ _ pullback.condition

end BeilinsonDrinfeldGrassmannian
