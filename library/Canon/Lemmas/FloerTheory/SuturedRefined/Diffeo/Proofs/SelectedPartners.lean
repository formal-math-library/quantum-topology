/-
Diffeomorphic based diagrams have selected partners.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.Biholomorphism
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.Diffeomorphism
import Canon.Lemmas.FloerTheory.SuturedRefined.Diffeo.Proofs.LocalParameter

/-!
# Diffeomorphisms and selected generators

An orientation preserving diffeomorphism of based diagrams gives a deformation of the complex
structure with ends biholomorphic to the two diagrams.  Along it the closed sets of generators
with the same points are locally partners, so, as the line is connected, closed sets of the two
diagrams that correspond by the diffeomorphism have selected partners.

## Main results

* `FarFloer.Sutured.hasSelectedPartners_of_biholomorph`: biholomorphic diagrams.
* `FarFloer.Sutured.hasSelectedPartners_of_isPointedDiffeomorphism`: diffeomorphic diagrams.
-/

open Set Function Filter HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
  FloerAnalysis.Transport FarFloer.Based
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Sutured

variable {E D : BasedDiagram} {σ : E.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D.Surface}

/-- **Selected partners on a biholomorphic diagram.** -/
theorem hasSelectedPartners_of_biholomorph
    (hl : range (fun i => range (σ ∘ E.lower i)) = range (range ∘ D.lower))
    (hu : range (fun i => range (σ ∘ E.upper i)) = range (range ∘ D.upper))
    (hw : σ '' range E.w = range D.w) (hD : D.IsAdmissible) {S : Set E.Generator}
    {U : Set D.Generator} (hU : IsClassClosed U)
    (hSU : ∀ (x : E.Generator) (y : D.Generator),
      SymmetricProductSpace.points y.1 = (SymmetricProductSpace.points x.1).map σ →
        (x ∈ S ↔ y ∈ U)) :
    HasSelectedPartners E D S U := by
  have hsame := hasSelectedPartners_self hD hU
  obtain ⟨g', k', d', hd0', S', hS', lo', up', w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := D
  have hdd : d' = E.d := by
    have hi : Injective fun i => range (σ ∘ E.lower i) := fun i i' hii' =>
      injective_range_of_disjoint E.lower_disjoint ((show Injective (⇑σ) from
        σ.injective).image_injective (by simpa only [range_comp] using hii'))
    obtain ⟨τ, -⟩ := exists_equiv_of_range_eq hi (injective_range_of_disjoint hld') hl
    exact Fin.equiv_iff_eq.1 ⟨τ⟩
  subst hdd
  obtain ⟨π, ha⟩ := exists_perm_of_range_eq (show Injective (⇑σ) from σ.injective)
    E.lower_disjoint hld' hl
  obtain ⟨ρ, hb⟩ := exists_perm_of_range_eq (show Injective (⇑σ) from σ.injective)
    E.upper_disjoint hud' hu
  obtain ⟨τ, hτ⟩ := exists_equiv_of_range_eq (f := σ ∘ E.w) (f' := w')
    (σ.injective.comp E.w_injective) hwi' (by rw [range_comp]; exact hw)
  intro A A' o'
  obtain ⟨T, hm, hV, hg⟩ := _root_.Sutured.SurfaceFloerData.exists_map ha hb
    ({ A.toNearlySymmetricData with
      exists_isNearlySymmetric := A.exists_isNearlySymmetric
      exists_compact := ⟨univ, isCompact_univ, fun p ⟨_, h⟩ => absurd trivial h⟩
      disjoint_closure := A.disjoint_closure } :
      _root_.Sutured.SurfaceFloerData (range ∘ E.lower) (range ∘ E.upper))
  let A₁ : Based.AnalyticData _ :=
    { marked := T.marked
      nearDiagonal := T.nearDiagonal
      metric := T.metric
      isData := T.exists_isNearlySymmetric.choose_spec.1
      meetsEveryRegion := T.meetsEveryRegion
      disjoint_closure := T.disjoint_closure
      w_mem := fun m => hm.ge ⟨E.w (τ m), A.w_mem _, (hτ m).symm⟩ }
  obtain ⟨o₁, ho₁⟩ := hsame A₁ A' o'
  set Φ := realDiffeomorph (symMap (d := E.d) σ) with hΦ
  have hPi : ∀ J ∈ {J | A.IsPath J}, Intertwines Φ J (pullbackPath Φ.symm J) :=
    fun J _ => (intertwines_pullbackPath Φ.symm J).symm
  have hP : MapsTo (pullbackPath Φ.symm) {J | A.IsPath J} {J | A₁.IsPath J} := fun J hJ => by
    show IsNearlySymmetricPathFor SymmetricProductSpace.mk T.nearDiagonal T.metric _
    rw [hV]
    exact isNearlySymmetricPathFor_symMap hg (hPi J hJ) hJ
  have hPc : ContinuousOn (pullbackPath Φ.symm) {J | A.IsPath J} := fun J hJ =>
    (tendsto_pullbackPath Φ.symm hJ.1).mono_left (nhdsWithin_mono _ fun _ h => h.1)
  have hα := FarFloer.Sutured.image_torus_symMap (σ := σ) ha
  have hβ := FarFloer.Sutured.image_torus_symMap (σ := σ) hb
  refine ⟨FarFloer.Sutured.pullbackOrientation hα hβ hP hPc hPi o₁,
    NearlySymmetricData.HoldsForGenericPath.mono ho₁ fun J' hJ' => ?_⟩
  have hmb : A.marked = σ.symm '' T.marked := by rw [hm]; simp [image_image]
  have hVb : A.nearDiagonal = symMap σ.symm '' T.nearDiagonal := by
    rw [hV, image_image]
    exact ((image_congr fun x _ => (symMap σ).symm_apply_apply x).trans
      (image_id' A.nearDiagonal)).symm
  have hG : A.HoldsForGenericPath fun J =>
      Nonempty (hatGroupOn o' J' U ≃+ hatGroupOn o₁ (pullbackPath Φ.symm J) U) :=
    holdsForGenericPath_symMap (σ := σ.symm) (eq_symm_image ha) (eq_symm_image hb) hmb hVb
      hg.symm A₁.exists_isNearlySymmetric A.exists_isNearlySymmetric
      (fun _ J hint hJ₁ => eq_pullbackPath hint ▸ hJ₁) hJ'
  refine NearlySymmetricData.HoldsForGenericPath.mono hG.and_isPath fun J ⟨⟨e⟩, hJ⟩ => ?_
  have key := FarFloer.Sutured.nonempty_signedHomology_pullback hα hβ hP hPc hPi o₁ hJ
    (C := IsHatClass E) (C' := IsHatClass _) (fun x y φ => ?_) S
  · have hSimg : FarFloer.Sutured.intersectionImage hα hβ '' S = U := by
      ext y
      obtain ⟨x, rfl⟩ := (FarFloer.Sutured.intersectionImage hα hβ).surjective y
      rw [(Equiv.injective _).mem_set_image]
      exact hSU x _ rfl
    rw [hSimg] at key
    exact ⟨e.trans key.some.symm⟩
  refine and_congr (forall_congr' fun μ => iff_congr
    (isMaslovIndex_classMap_iff ha hb φ μ) Iff.rfl) ⟨fun h i n => ?_, fun h i n => ?_⟩
  · have hi : w' (τ.symm i) = σ (E.w i) := by rw [hτ, τ.apply_symm_apply]; rfl
    exact (isClassMultiplicity_classMap_iff ha hb (E.w i) φ n).symm.trans (hi ▸ h (τ.symm i) n)
  · have hi : w' i = σ (E.w (τ i)) := hτ i
    show IsClassMultiplicity (range ∘ lo') (range ∘ up') (w' i) _ n ↔ n = 0
    rw [hi]
    exact (isClassMultiplicity_classMap_iff ha hb (E.w (τ i)) φ n).trans (h (τ i) n)

/-- Back along a biholomorphism the families of circles correspond. -/
private theorem range_range_comp_symm {E D : BasedDiagram}
    (σ : E.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D.Surface) {n n' : ℕ} {a : Fin n → Circle → E.Surface}
    {a' : Fin n' → Circle → D.Surface}
    (h : range (fun i => range (σ ∘ a i)) = range (range ∘ a')) :
    range (fun i => range (σ.symm ∘ a' i)) = range (range ∘ a) := by
  rw [show (fun i => range (σ.symm ∘ a' i)) = (σ.symm '' ·) ∘ (range ∘ a') from
    funext fun i => range_comp _ _, range_comp, ← h, ← range_comp]
  refine congrArg range (funext fun i => ?_)
  simp only [Function.comp_apply]
  rw [← range_comp]
  exact congrArg range (funext fun u => σ.symm_apply_apply (a i u))

/-- Both directions for biholomorphic admissible diagrams. -/
theorem hasSelectedPartners_pair_of_biholomorph
    (hl : range (fun i => range (σ ∘ E.lower i)) = range (range ∘ D.lower))
    (hu : range (fun i => range (σ ∘ E.upper i)) = range (range ∘ D.upper))
    (hw : σ '' range E.w = range D.w) (hE : E.IsAdmissible) (hD : D.IsAdmissible)
    {S : Set E.Generator} {U : Set D.Generator} (hS : IsClassClosed S) (hU : IsClassClosed U)
    (hSU : ∀ (x : E.Generator) (y : D.Generator),
      SymmetricProductSpace.points y.1 = (SymmetricProductSpace.points x.1).map σ →
        (x ∈ S ↔ y ∈ U)) :
    HasSelectedPartners E D S U ∧ HasSelectedPartners D E U S := by
  refine ⟨hasSelectedPartners_of_biholomorph hl hu hw hD hU hSU,
    hasSelectedPartners_of_biholomorph (σ := σ.symm) (range_range_comp_symm σ hl)
      (range_range_comp_symm σ hu) ?_ hE hS fun y x hxy => (hSU x y ?_).symm⟩
  · rw [← hw, image_image]
    simp
  · rw [hxy, Multiset.map_map]
    exact ((Multiset.map_congr rfl fun p _ => σ.apply_symm_apply p).trans
      (Multiset.map_id' _)).symm

/-- **Diffeomorphic diagrams.**  Closed sets of generators that correspond by the points under a
pointed diffeomorphism of admissible diagrams have selected partners in both directions. -/
theorem hasSelectedPartners_of_isPointedDiffeomorphism {P Q : BasedDiagram}
    (e : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface) (hP : P.IsAdmissible) (hQ : Q.IsAdmissible)
    (he : P.IsPointedDiffeomorphism Q e) {S : Set P.Generator} {S' : Set Q.Generator}
    (hS : IsClassClosed S) (hS' : IsClassClosed S')
    (hcorr : ∀ (x : P.Generator) (y : Q.Generator),
      SymmetricProductSpace.points y.1 = (SymmetricProductSpace.points x.1).map e →
        (x ∈ S ↔ y ∈ S')) :
    HasSelectedPartners P Q S S' ∧ HasSelectedPartners Q P S' S := by
  set F := FloerAnalysis.Beltrami.Deformation.ofDiffeomorph e he.1 with hF
  obtain ⟨σ₀, hσ₀, hl₀, hu₀, hw₀⟩ :=
    Based.Beltrami.Deformation.exists_biholomorph_diagramAt_zero F (t := 0)
      Real.smoothTransition.zero
  obtain ⟨σ₁, hσ₁, hl₁, hu₁, hw₁⟩ :=
    Based.Beltrami.Deformation.exists_biholomorph_diagramAt_one e he (t := 1)
      Real.smoothTransition.one
  let at_ : ℝ → BasedDiagram := Based.Beltrami.Deformation.diagramAt F
  have hadm : ∀ t, (at_ t).IsAdmissible := fun t =>
    Based.Beltrami.Deformation.isAdmissible_diagramAt F hP t
  have hcl : ∀ t, IsClassClosed (selectedAt F t S) := fun t => hS.image_pushGenerator _ _
  let R : ℝ → ℝ → Prop := fun s t =>
    HasSelectedPartners (at_ s) (at_ t) (selectedAt F s S) (selectedAt F t S) ∧
      HasSelectedPartners (at_ t) (at_ s) (selectedAt F t S) (selectedAt F s S)
  have hrefl : ∀ t, R t t := fun t => ⟨hasSelectedPartners_self (hadm t) (hcl t),
    hasSelectedPartners_self (hadm t) (hcl t)⟩
  have htrans : ∀ {a b c}, R a b → R b c → R a c := fun h h' => ⟨h.1.trans h'.1, h'.2.trans h.2⟩
  -- the generators at a parameter have the points of those of the first diagram
  have hpts : ∀ t (z : (at_ t).Generator), ∃ x : P.Generator, (z ∈ selectedAt F t S ↔ x ∈ S) ∧
      (SymmetricProductSpace.points z.1).map (F.toBase t) = SymmetricProductSpace.points x.1 := by
    intro t z
    obtain ⟨x, rfl⟩ := (P.pushGenerator (F.toBase t).symm
      (F.isOrientationPreservingOn_fromBase t)).surjective z
    refine ⟨x, (Equiv.injective _).mem_set_image, ?_⟩
    show ((SymmetricProductSpace.points x.1).map (F.toBase t).symm).map (F.toBase t) = _
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun p _ => (F.toBase t).apply_symm_apply p).trans
      (Multiset.map_id' _)
  have hco₀ : ∀ (z : (at_ 0).Generator) (x : P.Generator),
      SymmetricProductSpace.points x.1 = (SymmetricProductSpace.points z.1).map σ₀ →
        (z ∈ selectedAt F 0 S ↔ x ∈ S) := fun z x hxz => by
    obtain ⟨x', hx', hp⟩ := hpts 0 z
    obtain rfl : x = x' := Subtype.ext (Sym.coe_injective
      ((hxz.trans (Multiset.map_congr rfl fun p _ => hσ₀ p)).trans hp))
    exact hx'
  have hco₁ : ∀ (z : (at_ 1).Generator) (y : Q.Generator),
      SymmetricProductSpace.points y.1 = (SymmetricProductSpace.points z.1).map σ₁ →
        (z ∈ selectedAt F 1 S ↔ y ∈ S') := fun z y hyz => by
    obtain ⟨x, hx, hp⟩ := hpts 1 z
    refine hx.trans (hcorr x y ?_)
    rw [← hp, Multiset.map_map]
    exact hyz.trans (Multiset.map_congr rfl fun p _ => hσ₁ p)
  obtain ⟨a₀, b₀⟩ :=
    hasSelectedPartners_pair_of_biholomorph hl₀ hu₀ hw₀ (hadm 0) hP (hcl 0) hS hco₀
  obtain ⟨a₁, b₁⟩ :=
    hasSelectedPartners_pair_of_biholomorph hl₁ hu₁ hw₁ (hadm 1) hQ (hcl 1) hS' hco₁
  have huniv : {s | R 0 s} = univ := IsClopen.eq_univ ⟨⟨?_⟩, ?_⟩ ⟨0, hrefl 0⟩
  · obtain ⟨h, h'⟩ : R 0 1 := huniv.ge (mem_univ (1 : ℝ))
    exact ⟨(b₀.trans h).trans a₁, (b₁.trans h').trans a₀⟩
  · refine isOpen_iff_mem_nhds.2 fun s hs => ?_
    filter_upwards [eventually_hasSelectedPartners F s hP hS] with t ht h
    exact hs (htrans h ⟨ht.2, ht.1⟩)
  · exact isOpen_iff_mem_nhds.2 fun s hs =>
      (eventually_hasSelectedPartners F s hP hS).mono fun t ht => htrans hs ht

end FarFloer.Sutured

end
