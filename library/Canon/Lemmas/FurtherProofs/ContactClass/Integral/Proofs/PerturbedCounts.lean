/-
The two ends of a small perturbation are identified with their systems of orientations.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HatPerturbations.Proofs.SmallChange
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.PointCounts

/-!
# Small perturbations and their systems of orientations

Two records of one embedded diagram, with different complex structures and paths, are identified
by a diffeomorphism that moves tuples near the diagonal only, if their marked surfaces are linked.
It carries every system of orientations on one side to one on the other side that has the same
signed counts.  So along a small perturbation for the hat complex the systems are carried with their
counts.

## Main definitions

* `FurtherProofs.ContactClass.HaveCarriedSystems`: systems are carried with their counts.

## Main results

* `FurtherProofs.ContactClass.SignedLink.exists_carriesSigns`: links carry systems.
* `FurtherProofs.ContactClass.exists_identification_of_markedLink`: records of one diagram.
* `FurtherProofs.ContactClass.exists_isSmallDeformation`: small perturbations.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.SymFamily
  FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality StatementNotions SingularInstanton
open FarFloer.ContactIndependence (IsImageOrientation exists_isImageOrientation_transport)
open FloerTheory.BorderedUniqueness (torus_eq_of_perm)
open FloerAnalysis.AnalyticBridge (pointed data)
open FloerAnalysis.Orientation (IsTamedPath)

noncomputable section

namespace FurtherProofs.ContactClass

section Surfaces

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {a b : Fin d → Set S} {a' b' : Fin d → Set S'} {z : S} {z' : S'}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d))}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
  {G : Set ↥(torus a ∩ torus b)} {G' : Set ↥(torus a' ∩ torus b')}
  {T : Set (SymmetricProductSpace S d)}
  {H : SymmetricProductSpace S d ≃ₜ SymmetricProductSpace S' d}
  {𝒬 : ℝ → Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))} {t t' : ℝ}

/-- **Links carry systems with their counts**, if the points of both tori stay fixed. -/
theorem SignedLink.exists_carriesSigns {h : S → S'}
    (hl : SignedLink 𝒥 𝒥' (IsHatClass a b z) (IsHatClass a' b' z') G G' J J' T H 𝒬 t t')
    (hH : ∀ x, Carries h x (H x)) (hT : torus a ∩ torus b ⊆ T) :
    ∃ (Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
        SymmetricProductSpace S' d)
      (L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)),
      IsIsotopicRel T (H.symm ∘ Φ) ∧ ContinuousOn L (Icc 0 1) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, IsFormTamed (torus a) (torus b) (L τ)) ∧ PassesThrough 𝒬 t t' L ∧
      L 0 = J ∧
      (∀ o : CoherentOrientation 𝒥 (torus a) (torus b),
        ∃ o' : CoherentOrientation 𝒥' (torus a') (torus b'),
          CarriesSigns Φ L J' o o' ∧ MatchCounts h G z z' J J' o o') ∧
      ∀ o' : CoherentOrientation 𝒥' (torus a') (torus b'),
        ∃ o : CoherentOrientation 𝒥 (torus a) (torus b),
          CarriesSigns Φ L J' o o' ∧ MatchCounts h G z z' J J' o o' := by
  obtain ⟨Φ, L, hα, hβ, hiso, hLc, hL, hLP, rfl, hi, hG, h1, h2⟩ := hl
  have hΦ : ∀ (x : ↥(torus a ∩ torus b)) (x' : ↥(torus a' ∩ torus b')), Carries h x.1 x'.1 →
      Φ x = x' := fun x x' hx =>
    (H.symm_apply_eq.1 (hiso.apply_eq (hT x.2))).trans ((hH x).unique hx)
  have key : ∀ {o : CoherentOrientation 𝒥 (torus a) (torus b)}
      {o' : CoherentOrientation 𝒥' (torus a') (torus b')},
      Correspond (IsHatClass a b z) (IsHatClass a' b' z') G J' Φ L o o' →
        CarriesSigns Φ L J' o o' ∧ MatchCounts h G z z' (L 0) J' o o' := fun {o o'} ho =>
    ⟨ho.1, fun x hx y hy x' y' hx' hy' => ho.2 x hx y hy x' y' (hΦ x x' hx') (hΦ y y' hy')⟩
  exact ⟨Φ, L, hiso, hLc, hL, hLP, rfl, fun o => (h1 o).imp fun o' => key,
    fun o' => (h2 o').imp fun o => key⟩

end Surfaces

variable {X : BasedThreeManifold} {s : X.SpinClass} {D E E' : AnalyticDiagram X.orientation}
  {h : D.Surface ≃ₜ E.Surface} {h' : D.Surface ≃ₜ E'.Surface} {F : D.SymProduct → E.SymProduct}
  {F' : D.SymProduct → E'.SymProduct} {hd : 0 < D.genus + 1 - 1}

/-- The diffeomorphism `Φ` carries the system `o`, transported along the paths `L τ`, to `o'`. -/
def IsCarriedBy (Φ : E.SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ),
      𝓘(ℝ, Fin (E'.genus + 1 - 1) → ℂ)⟯ E'.SymProduct) (L : ℝ → E.StructurePath)
    (K' : E'.StructurePath) (o : E.Orientations) (o' : E'.Orientations) : Prop :=
  ∃ O : CoherentOrientation {L 1} (torus (range ∘ E.lower)) (torus (range ∘ E.upper)),
    IsTransportAlong L o O ∧ IsImageOrientation Φ (L 1) K' O o'

/-- The generators of the marked surface that belong to a structure. -/
theorem mem_image_markedGenerator (hA : AgreeUpToStructure D E h F)
    (y : (markedDiagram (pointed D hd) (markedSurface hA)).Generator) :
    y ∈ markedGenerator (pointed D hd) (markedSurface hA) '' D.spinGenerators s ↔
      ∃ x ∈ D.spinGenerators s, Carries h x.1 y.1 := by
  refine exists_congr fun x => and_congr_right fun _ => ⟨?_, fun hxy => ?_⟩
  · rintro rfl
    obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective x.1
    exact ⟨q, Equiv.refl _, hq, (symmetricMap_mk (markedSurface hA).map q).symm.trans
      (congrArg (symmetricMap (markedSurface hA).map) hq)⟩
  · exact Subtype.ext (map_eq_of_carries hxy)

/-- **Records of one embedded diagram** whose marked surfaces are linked, through the paths of a
family of records, are identified by a diffeomorphism that carries systems of orientations with
their counts. -/
theorem exists_identification_of_markedLink (hA : AgreeUpToStructure D E h F)
    (hA' : AgreeUpToStructure D E' h' F') {K : E.StructurePath} {K' : E'.StructurePath}
    (hK : IsNearlySymmetricPathFor SymmetricProductSpace.mk E.nearDiagonal E.metric K)
    (hK' : IsNearlySymmetricPathFor SymmetricProductSpace.mk E'.nearDiagonal E'.metric K')
    {C : ℝ → AnalyticDiagram X.orientation} {k : ∀ t, D.Surface ≃ₜ (C t).Surface}
    {N : ∀ t, (C t).StructurePath} {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hN : K ∈ readPaths E.nearDiagonal (k t ∘ h.symm) (N t))
    (hN' : markedPath hA' K' ∈ readings hd k N (markedSurface hA') t')
    (hl : MarkedLink (data D hd) (D.spinGenerators s) (0 : Fin 1) (readings hd k N)
      (markedSurface hA) (markedSurface hA') (markedPath hA K) (markedPath hA' K') t t') :
    ∃ (Φ : E.SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ), 𝓘(ℝ, Fin (E'.genus + 1 - 1) → ℂ)⟯
        E'.SymProduct) (L : ℝ → E.StructurePath), IsIdentificationOver (h.symm.trans h') Φ ∧
      PassesThrough (fun r => {L | r ∈ Icc (0 : ℝ) 1 ∧
        L ∈ readPaths E.nearDiagonal (k r ∘ h.symm) (N r)}) t t' L ∧ L 0 = K ∧
      (∀ o : E.Orientations, ∃ o' : E'.Orientations, IsCarriedBy Φ L K' o o' ∧
        MatchCounts (h.symm.trans h') (E.spinGenerators s) E.basepoint E'.basepoint K K' o o') ∧
      ∀ o' : E'.Orientations, ∃ o : E.Orientations, IsCarriedBy Φ L K' o o' ∧
        MatchCounts (h.symm.trans h') (E.spinGenerators s) E.basepoint E'.basepoint K K' o o' := by
  obtain ⟨π, ρ, hπ, hρ⟩ := exists_equiv_circles hA.1
  obtain ⟨π', ρ', hπ', hρ'⟩ := exists_equiv_circles hA'.1
  have hbp : h D.basepoint = E.basepoint := hA.1.2.2.2.2.2.2
  have hbp' : h' D.basepoint = E'.basepoint := hA'.1.2.2.2.2.2.2
  have hmem := image_spinGenerators_markedSurface hA s
  have hmem' := image_spinGenerators_markedSurface hA' s
  have hmk := mem_image_markedGenerator (s := s) (hd := hd) hA
  have hmk' := mem_image_markedGenerator (s := s) (hd := hd) hA'
  have hE := extendsToTamed E
  have hE' := extendsToTamed E'
  have hV := nearDiagonal_markedData (D := pointed D hd) (markedSurface hA) (data D hd)
  have hdis := E.disjoint_closure
  obtain ⟨R, hR⟩ := FloerAnalysis.Orientation.exists_framedTori_of_analyticDiagram E
  obtain ⟨R', hR'⟩ := FloerAnalysis.Orientation.exists_framedTori_of_analyticDiagram E'
  have hT := FarFloer.Signs.hasTransports_of_tamed hR hE.1
  have hT' := FarFloer.Signs.hasTransports_of_tamed hR' (𝒥 := {J | IsTamedPath _ _ J}) fun _ h => h
  obtain ⟨g, lb, ub, S, inc, lo, up, bp, isD, sph, ma, nd, me, ex, mr, bm, dc⟩ := E
  obtain rfl : g = D.genus := hA.1.1
  obtain ⟨g, lb', ub', S', inc', lo', up', bp', isD', sph', ma', nd', me', ex', mr', bm', dc'⟩ := E'
  obtain rfl : g = D.genus := hA'.1.1
  have hα : torus (range ∘ lo) = torus (range ∘ fun i => h ∘ D.lower i) := torus_eq_of_perm hπ
  have hβ : torus (range ∘ up) = torus (range ∘ fun i => h ∘ D.upper i) := torus_eq_of_perm hρ
  have hα' : torus (range ∘ lo') = torus (range ∘ fun i => h' ∘ D.lower i) := torus_eq_of_perm hπ'
  have hβ' : torus (range ∘ up') = torus (range ∘ fun i => h' ∘ D.upper i) := torus_eq_of_perm hρ'
  have l1 := signedLink_of_perm (a := range ∘ lo) (b := range ∘ up)
    (a' := range ∘ fun i => h ∘ D.lower i) (b' := range ∘ fun i => h ∘ D.upper i) (π := π.symm)
    (ρ := ρ.symm) (J := K) (G := AnalyticDiagram.spinGenerators
      ⟨_, lb, ub, S, inc, lo, up, bp, isD, sph, ma, nd, me, ex, mr, bm, dc⟩ s)
    (G' := markedGenerator (pointed D hd) (markedSurface hA) '' D.spinGenerators s) hE
    extendsToTamed_self
    (fun k => (congrArg (fun i => range (h ∘ D.lower i)) (π.apply_symm_apply k)).symm.trans
      (hπ (π.symm k)).symm)
    (fun k => (congrArg (fun i => range (h ∘ D.upper i)) (ρ.apply_symm_apply k)).symm.trans
      (hρ (ρ.symm k)).symm) hT hK (by
        rw [← hα, ← hβ]
        exact hE.1 K hK)
    (fun x x' hx => Subtype.val_injective.mem_set_image.symm.trans ((hmem x.1).trans
      (hx ▸ (hmk x').symm))) hbp.symm (farTuples nd)
    (𝒬 := fun r => {L | r ∈ Icc (0 : ℝ) 1 ∧ L ∈ readPaths nd (k r ∘ h.symm) (N r)}) ⟨ht, hN⟩
  have l3 := signedLink_of_perm (a := range ∘ fun i => h' ∘ D.lower i)
    (b := range ∘ fun i => h' ∘ D.upper i) (a' := range ∘ lo') (b' := range ∘ up') (π := π')
    (ρ := ρ') (J := K')
    (G := markedGenerator (pointed D hd) (markedSurface hA') '' D.spinGenerators s)
    (G' := AnalyticDiagram.spinGenerators
      ⟨_, lb', ub', S', inc', lo', up', bp', isD', sph', ma', nd', me', ex', mr', bm', dc'⟩ s)
    extendsToTamed_self hE' hπ' hρ' (hα' ▸ hβ' ▸ hT') (by
      rw [← hα', ← hβ']
      exact hE'.1 K' hK') hK'
    (fun x x' hx => (hmk' x).trans (hx ▸ (hmem' x'.1).symm.trans
      Subtype.val_injective.mem_set_image)) hbp' univ hN'
  have hnd : symmetricHomeomorph (markedSurface hA).map '' D.nearDiagonal = nd := by
    have h1 : F = symmetricHomeomorph (markedSurface hA).map := funext fun x =>
      (map_eq_of_carries (hA.2.1 x)).symm
    have h2 : F ⁻¹' nd = D.nearDiagonal := hA.2.2.2.1
    exact (congrArg (image _) (h2.symm.trans (congrArg (· ⁻¹' nd) h1))).trans
      (image_preimage_eq _ (symmetricHomeomorph (markedSurface hA).map).surjective)
  let H := ((Homeomorph.refl (SymmetricProductSpace S (D.genus + 1 - 1))).trans (symmetricHomeomorph
    ((markedSurface hA).map.symm.trans (markedSurface hA').map))).trans (Homeomorph.refl _)
  have hH : ∀ x, Carries (h.symm.trans h') x (H x) := fun x => by
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    exact ⟨p, Equiv.refl _, rfl, (symmetricMap_mk ((markedSurface hA).map.symm.trans
      (markedSurface hA').map) p).symm⟩
  have hfar : MapsTo (Homeomorph.refl (SymmetricProductSpace S (D.genus + 1 - 1))) (farTuples nd)
      (farTuples (markedData (markedSurface hA) (data D hd)).nearDiagonal) :=
    fun x hx => hV ▸ hnd.symm ▸ hx
  have l2 := SignedLink.trans l1 hl hfar fun Φ hΦ r L hL =>
    ⟨hL.1, carriedPath_mem_readPaths (σ := id) (fun x => (carries_id_iff x x).2 rfl) hfar hΦ hL.2⟩
  have hfar' : MapsTo H (farTuples nd)
      (farTuples (markedData (markedSurface hA') (data D hd)).nearDiagonal) :=
    fun x hx => mapsTo_farTuples_marked (D := pointed D hd) (A := data D hd) (markedSurface hA)
      (markedSurface hA') (hfar hx)
  obtain ⟨Φ, L, ⟨G, hG, hGT, hG0, hG1⟩, hLc, hL, hLP, h0, h1, h2⟩ := SignedLink.exists_carriesSigns
    (SignedLink.trans l2 l3 (mapsTo_univ _ _) fun Φ hΦ r L hL => ⟨hL.1,
      (congrArg (fun z => carriedPath Φ.symm L ∈ readPaths nd z (N r))
        (funext fun x => congrArg (k r) (h'.symm_apply_apply (h.symm x)))).mp
        (carriedPath_mem_readPaths (S' := (markedSurface hA').Carrier) hH hfar' hΦ hL.2)⟩)
    hH fun x hx => by_contra fun hn => disjoint_left.1 hdis
      (subset_closure (compl_farTuples_subset hn)) (Or.inl hx.1)
  have hcar {o : CoherentOrientation _ _ _} {o' : CoherentOrientation _ _ _}
      (ho : CarriesSigns Φ L K' o o') : IsCarriedBy Φ L K' o o' :=
    let ⟨O, hO⟩ := exists_isImageOrientation_transport ho (hL 1 (right_mem_Icc.2 zero_le_one)).1
    ⟨O, ⟨hLc, hL, hO.1⟩, hO.2⟩
  refine ⟨Φ, L, ⟨G, hG, hGT, hG0, fun x => ?_⟩, hLP, h0,
    fun o => (h1 o).imp fun _ => .imp_left hcar, fun o' => (h2 o').imp fun _ => .imp_left hcar⟩
  have h3 := hH (G 1 x)
  rwa [show H (G 1 x) = Φ x from (congrArg H (hG1 x)).trans (H.apply_symm_apply _)] at h3

/-- Along the choices `(E t, K t)` every system of orientations at either end is carried to one at
the other end with the same signed counts. -/
def HaveCarriedSystems (s : X.SpinClass) {E : ℝ → AnalyticDiagram X.orientation}
    (K : ∀ t, (E t).StructurePath) (h : ∀ t, (E 0).Surface ≃ₜ (E t).Surface) : Prop :=
  (∀ o : (E 0).Orientations, ∃ o' : (E 1).Orientations, IsCarriedAlong K h o o' ∧
    HaveSameHatCounts s (h 1) (K 0) (K 1) o o') ∧
  ∀ o' : (E 1).Orientations, ∃ o : (E 0).Orientations, IsCarriedAlong K h o o' ∧
    HaveSameHatCounts s (h 1) (K 0) (K 1) o o'

section Family

variable {E : ℝ → AnalyticDiagram X.orientation} {h : ∀ t, D.Surface ≃ₜ (E t).Surface}
  {F : ∀ t, D.SymProduct → (E t).SymProduct} {K : ∀ t, (E t).StructurePath}

/-- **Two times of a family of records** whose marked surfaces are linked: systems of orientations
are carried along the records at the times between. -/
theorem exists_haveCarriedSystems
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, AgreeUpToStructure D (E t) (h t) (F t))
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, IsNearlySymmetricPathFor SymmetricProductSpace.mk
      (E t).nearDiagonal (E t).metric (K t)) {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (hl : MarkedLink (data D hd) (D.spinGenerators s) (0 : Fin 1)
      (readings hd h K) (markedSurface (hA t ht)) (markedSurface (hA t' ht'))
      (markedPath (hA t ht) (K t)) (markedPath (hA t' ht') (K t')) t t') :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ τ, θ τ ∈ Icc (0 : ℝ) 1) ∧ θ 0 = t ∧ θ 1 = t' ∧
      HaveCarriedSystems s (E := fun τ => E (θ τ)) (fun τ => K (θ τ))
        fun τ => (h (θ 0)).symm.trans (h (θ τ)) := by
  obtain ⟨Φ, L, hΦ, ⟨θ, hθ, h0, h1, hL⟩, hL0, hs, hs'⟩ := exists_identification_of_markedLink
    (hA t ht) (hA t' ht') (hK t ht) (hK t' ht') ht
    (mem_readPaths (fun x => (h t).apply_symm_apply x) (K t))
    ⟨ht', markedPath_mem_readPaths (hA t' ht') (K t') _⟩ hl
  obtain rfl : θ 0 = t := h0 0 le_rfl
  obtain rfl : θ 1 = t' := h1 1 le_rfl
  choose hI Ψ g hg hk hi using hL
  have hcar {o : (E (θ 0)).Orientations} {o' : (E (θ 1)).Orientations}
      (ho : IsCarriedBy Φ L (K (θ 1)) o o') : IsCarriedAlong (E := fun τ => E (θ τ))
        (fun τ => K (θ τ)) (fun τ => (h (θ 0)).symm.trans (h (θ τ))) o o' := by
    obtain ⟨O, hO, hO'⟩ := ho
    refine ⟨Function.update Ψ 1 Φ, L, O, fun τ _ => ?_, hL0, hO, ?_⟩
    · rcases eq_or_ne τ 1 with rfl | hne
      · rw [Function.update_self]
        exact ⟨hΦ, hO'.intertwines⟩
      · rw [Function.update_of_ne hne]
        obtain ⟨G, hG, hGT, hG0, hG1⟩ := hg τ
        exact ⟨⟨G, hG, hGT, hG0, fun x => hG1 x ▸ hk τ x⟩, fun r _ => hi τ r⟩
    · rw [Function.update_self]
      exact hO'
  exact ⟨θ, hθ, hI, rfl, rfl, fun o => (hs o).imp fun _ => .imp_left hcar,
    fun o' => (hs' o').imp fun _ => .imp_left hcar⟩

end Family

/-- **Small perturbations** for the hat complex of a weakly admissible diagram are deformations by
small changes, along which systems of orientations are carried with their counts. -/
theorem exists_isSmallDeformation {D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
    {J' : D'.StructurePath} (hadm : D.IsAdmissibleFor Flavour.hat s)
    (hp : IsHatPerturbation s D J D' J') :
    ∃ (E : ℝ → AnalyticDiagram X.orientation) (K : ∀ t, (E t).StructurePath)
      (h : ∀ t, (E 0).Surface ≃ₜ (E t).Surface),
      (⟨E 0, K 0⟩ : (C : AnalyticDiagram X.orientation) × C.StructurePath) = ⟨D, J⟩ ∧
      (⟨E 1, K 1⟩ : (C : AnalyticDiagram X.orientation) × C.StructurePath) = ⟨D', J'⟩ ∧
      IsSmallDeformation .hat s K h ∧ HaveCarriedSystems s K h := by
  obtain ⟨E, K, h, F, h0, h1, hall, hs, hsK⟩ := hp
  obtain ⟨θ, hθ, hI, hθ0, hθ1, hsys⟩ : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
      (∀ τ, θ τ ∈ Icc (0 : ℝ) 1) ∧ θ 0 = 0 ∧ θ 1 = 1 ∧
      HaveCarriedSystems s (E := fun τ => E (θ τ)) (fun τ => K (θ τ))
        fun τ => (h (θ 0)).symm.trans (h (θ τ)) := by
    rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
    · have key := isCarriedAlong_of_genus_eq_zero (E := fun τ => E (Real.smoothTransition τ))
        (fun τ => (hall _ (smoothTransition_mem τ)).1.1.1.trans hd)
        (fun τ => (h (Real.smoothTransition 0)).symm.trans (h (Real.smoothTransition τ)))
        (fun τ => (hall _ (smoothTransition_mem τ)).2.1)
        (AnalyticDiagram.spinGenerators _ s)
      obtain ⟨o⟩ := (E (Real.smoothTransition 0)).nonempty_orientations
      obtain ⟨o'⟩ := (E (Real.smoothTransition 1)).nonempty_orientations
      exact ⟨Real.smoothTransition, Real.smoothTransition.contDiff, smoothTransition_mem,
        Real.smoothTransition.zero, Real.smoothTransition.one, fun o => ⟨o', key o o'⟩,
        fun o' => ⟨o, key o o'⟩⟩
    · obtain ⟨θ, hθ, hI, hθ0, hθ1, hsys⟩ := exists_haveCarriedSystems (hd := hd)
        (fun t ht => (hall t ht).1) (fun t ht => (hall t ht).2.1) (smoothTransition_mem 0)
        (smoothTransition_mem 1) (markedLink_perturbed hadm (fun t ht => (hall t ht).1) K
          (fun t ht => (hall t ht).2.1) hs hsK (fun t ht => (hall t ht).2.2) 0 1)
      exact ⟨θ, hθ, hI, hθ0.trans Real.smoothTransition.zero, hθ1.trans Real.smoothTransition.one,
        hsys⟩
  have hE0 : (⟨E (θ 0), K (θ 0)⟩ : (C : AnalyticDiagram X.orientation) × C.StructurePath) =
      ⟨D, J⟩ := by rw [hθ0, h0]
  have hE1 : (⟨E (θ 1), K (θ 1)⟩ : (C : AnalyticDiagram X.orientation) × C.StructurePath) =
      ⟨D', J'⟩ := by rw [hθ1, h1]
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 hE0
  have hid : ∀ τ, (h (θ 0)).symm.trans (h (θ τ)) = h (θ τ) := fun τ => Homeomorph.ext fun x =>
    congrArg (h (θ τ)) ((h (θ 0)).symm_apply_eq.2
      ((E (θ 0)).isDiagram.complexStructure.isEmbedding.injective
        (congrFun (hall _ (hI 0)).1.1.2.2.2.1 x).symm))
  rw [funext hid] at hsys
  exact ⟨fun τ => E (θ τ), fun τ => K (θ τ), fun τ => h (θ τ), hE0, hE1,
    isSmallDeformation_of_hasRegularHatDiscs (F := fun τ => F (θ τ)) (fun τ _ => hall _ (hI τ))
      (hs.comp_param hθ fun τ _ => hI τ)
      (hsK.comp_param (φ := fun p : ℝ × ℝ => (θ p.1, p.2)) ((hθ.comp contDiff_fst).prodMk
        contDiff_snd) fun p hp => ⟨hI _, hp.2⟩), hsys⟩

end FurtherProofs.ContactClass

end
