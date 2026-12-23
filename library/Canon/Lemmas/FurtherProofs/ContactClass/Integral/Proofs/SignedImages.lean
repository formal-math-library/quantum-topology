/-
Images of diagrams under diffeomorphisms carry systems of orientations with their signed counts.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.ImageOrientation
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.MatchedCounts
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.SphereStep
import Canon.Lemmas.Sutured.PathClamp

/-!
# Images and their systems of orientations

Let a biholomorphism of surfaces carry two families of curves to two others and intertwine two paths
of almost complex structures at the times between `0` and `1`.  Then every system of orientations on
one side has an image on the other side, and the image has the same signed counts.  So it is for the
image of a diagram under a diffeomorphism.

## Main definition

* `FurtherProofs.ContactClass.MatchCounts`: the signed counts of two hat complexes agree.

## Main results

* `FurtherProofs.ContactClass.exists_isImageOrientation_of_intertwinesPaths`: biholomorphisms.
* `FurtherProofs.ContactClass.exists_isImageOrientation_of_isTransport`: images of diagrams.
-/

open scoped Manifold ContDiff
open Set Function FloerAnalysis FloerAnalysis.Orientation HeegaardFloer SingularInstanton
  HeegaardFloer.ModuliTransport HeegaardFloer.PathCoefficients
open FarFloer.ContactIndependence (IsImageOrientation isImageOrientation_of_carriesSigns
  operator_imageRep)
open FloerAnalysis.AnalyticBridge (pointed data)
open FloerAnalysis.Transport (symMap)

noncomputable section

namespace FurtherProofs.ContactClass

/-- Only the structures at the times of the unit interval matter for signed counts. -/
theorem signedCount_congr_path {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} (o : CoherentOrientation 𝒥 Tα Tβ)
    {J J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (h : EqOn J J' (Icc 0 1)) (hJ : J ∈ 𝒥)
    (hJ' : J' ∈ 𝒥) (x y : ↥(Tα ∩ Tβ)) (C : WhitneyClass Tα Tβ (x : X) y → Prop) :
    o.signedCount J' x y C = o.signedCount J x y C := by
  classical
  refine finsum_congr fun φ => if_congr Iff.rfl (finsum_mem_congr
    (FurtherTheory.unparametrizedModuli_congr h _ _ _ _ φ).symm fun O _ => ?_) rfl
  exact FarFloer.Signs.diskSign_congr_path o h hJ hJ' O

/-- Only the structures at the times of the unit interval matter for images. -/
theorem isImageOrientation_congr_path {d : ℕ} {X X' : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [TopologicalSpace X']
    [ChartedSpace (Fin d → ℂ) X'] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X']
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X')} {Tα Tβ : Set X} {Tα' Tβ' : Set X'}
    {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {K K' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'} {o : CoherentOrientation 𝒥 Tα Tβ}
    {o' : CoherentOrientation 𝒥' Tα' Tβ'} (h : IsImageOrientation Φ J K o o')
    (hK : EqOn K K' (Icc 0 1)) (hK' : K' ∈ 𝒥') : IsImageOrientation Φ J K' o o' where
  dim_eq := rfl
  image_lower := h.image_lower
  image_upper := h.image_upper
  mem := h.mem
  mem' := hK'
  intertwines s hs x v := hK hs ▸ h.intertwines s hs x v
  sign_eq _ _ _ _ φ φ' r b hr hr' hb := (FarFloer.Signs.sign_congr_path o' hK h.mem' hK' hr'
    ((operator_imageRep h.intertwines r).symm ▸ hb)).trans (h.sign_eq φ φ' r b hr hr' hb)

section Surfaces

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d d' : ℕ}

/-- The signed counts of the hat complexes of `o` and `o'` *match*: they agree between the points of
`G` and the points that the map `h` of the surfaces matches with them. -/
def MatchCounts {a b : Fin d → Set S} {a' b' : Fin d' → Set S'}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d'))} (h : S → S')
    (G : Set ↥(torus a ∩ torus b)) (z : S) (z' : S')
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d'))
    (o : CoherentOrientation 𝒥 (torus a) (torus b))
    (o' : CoherentOrientation 𝒥' (torus a') (torus b')) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, ∀ x' y' : ↥(torus a' ∩ torus b'), Carries h x.1 x'.1 → Carries h y.1 y'.1 →
    o'.signedCount J' x' y' (IsHatClass a' b' z' x' y') = o.signedCount J x y (IsHatClass a b z x y)

variable {a b : Fin d → Circle → S} {a' b' : Fin d' → Circle → S'}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d'))}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d')}

/-- **Biholomorphisms** that carry curves to curves and intertwine two paths carry every system of
orientations on one side to an image on the other side, with the counts. -/
theorem exists_isImageOrientation_of_intertwinesPaths {h : S ≃ₜ S'}
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hh' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm) (hdd : d' = d)
    (ha : Pairwise fun i i' => Disjoint (range (a i)) (range (a i')))
    (hb : Pairwise fun i i' => Disjoint (range (b i)) (range (b i')))
    (ha' : Pairwise fun i i' => Disjoint (range (a' i)) (range (a' i')))
    (hb' : Pairwise fun i i' => Disjoint (range (b' i)) (range (b' i')))
    (haa : range (fun i => range (h ∘ a i)) = range (range ∘ a'))
    (hbb : range (fun i => range (h ∘ b i)) = range (range ∘ b'))
    (hT : HasTransports 𝒥 (torus (range ∘ a)) (torus (range ∘ b)))
    (he : ExtendsToTamed 𝒥 (torus (range ∘ a)) (torus (range ∘ b)))
    (he' : ExtendsToTamed 𝒥' (torus (range ∘ a')) (torus (range ∘ b'))) (hJ : J ∈ 𝒥)
    (hJ' : ∀ K, EqOn K J' (Icc 0 1) → K ∈ 𝒥') (hi : IntertwinesPaths h J J') {z : S} {z' : S'}
    (hz : h z = z') (G : Set ↥(torus (range ∘ a) ∩ torus (range ∘ b))) :
    ∃ Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d' → ℂ)⟯
        SymmetricProductSpace S' d', (∀ x, Carries h x (Φ x)) ∧
      (∀ o : CoherentOrientation 𝒥 (torus (range ∘ a)) (torus (range ∘ b)),
        ∃ o' : CoherentOrientation 𝒥' (torus (range ∘ a')) (torus (range ∘ b')),
          IsImageOrientation Φ J J' o o' ∧ MatchCounts h G z z' J J' o o') ∧
      ∀ o' : CoherentOrientation 𝒥' (torus (range ∘ a')) (torus (range ∘ b')),
        ∃ o : CoherentOrientation 𝒥 (torus (range ∘ a)) (torus (range ∘ b)),
          IsImageOrientation Φ J J' o o' ∧ MatchCounts h G z z' J J' o o' := by
  subst hdd hz
  let σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S' := ⟨h.toEquiv, (Transport.contMDiff_omega hh).of_le le_top,
    (Transport.contMDiff_omega hh').of_le le_top⟩
  obtain ⟨π, hπ⟩ := Transport.exists_perm_of_range_eq σ.injective ha ha' haa
  obtain ⟨ρ, hρ⟩ := Transport.exists_perm_of_range_eq σ.injective hb hb' hbb
  set Φ := realDiffeomorph (symMap (d := d') σ) with hΦ
  have hcar : ∀ x, Carries h x (Φ x) := fun x => by
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    exact ⟨p, Equiv.refl _, rfl, (Transport.symMap_mk (σ := σ) p).symm⟩
  have hE : EqOn (carriedPath Φ J) J' (Icc 0 1) := eqOn_pullbackPath (σ := σ) hi
  have h1 := hJ' _ hE
  have h2 := hJ' J' fun _ _ => rfl
  have hcor := exists_correspond_of_biholomorph he he' hπ hρ hT hJ h1 (intertwines_carriedPath Φ J)
    G z
  have key : ∀ {o : CoherentOrientation 𝒥 (torus (range ∘ a)) (torus (range ∘ b))}
      {o' : CoherentOrientation 𝒥' (torus (range ∘ a')) (torus (range ∘ b'))},
      Correspond (IsHatClass (range ∘ a) (range ∘ b) z) (IsHatClass (range ∘ a') (range ∘ b') (σ z))
        G (carriedPath Φ J) Φ (fun _ => J) o o' →
        IsImageOrientation Φ J J' o o' ∧ MatchCounts h G z (h z) J J' o o' := fun {o o'} ho =>
    ⟨isImageOrientation_congr_path (isImageOrientation_of_carriesSigns ho.1) hE h2,
      fun x hx y hy x' y' hx' hy' => (signedCount_congr_path o' hE h1 h2 _ _ _).trans
        (ho.2 x hx y hy x' y' ((hcar x).unique hx') ((hcar y).unique hy'))⟩
  exact ⟨Φ, hcar, fun o => (hcor.1 o).imp fun o' => key, fun o' => (hcor.2 o').imp fun o => key⟩

end Surfaces

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation}

/-- The nearly symmetric paths of a diagram are tamed, and their systems extend. -/
theorem extendsToTamed (D : AnalyticDiagram X.orientation) :
    ExtendsToTamed
      {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J}
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) := by
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with h0 | hd
  · have hE : Subsingleton (Fin (D.genus + 1 - 1) → ℂ) := by
      rw [h0]
      infer_instance
    have hs : Subsingleton D.StructurePath := ⟨fun J J' => funext fun t => funext fun x =>
      ContinuousLinearMap.ext fun v => Subsingleton.elim (α := Fin (D.genus + 1 - 1) → ℂ) _ _⟩
    have h1 := isNearlySymmetricPathFor_complexStructure D
    have h2 := D.isTamedPath h1
    have h3 : {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J} =
        {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J} :=
      Set.ext fun J => ⟨fun _ => Subsingleton.elim _ J ▸ h2, fun _ => Subsingleton.elim _ J ▸ h1⟩
    exact h3 ▸ extendsToTamed_self
  · exact ⟨fun _ hJ => D.isTamedPath hJ, fun o =>
      (exists_tamedExtension (A := data D hd) o).imp fun _ ho J hJ _ _ φ r b hr hb =>
        ho φ J r b hJ hr hb⟩

/-- The circles of a diagram are pairwise disjoint. -/
theorem disjoint_circles (D : AnalyticDiagram X.orientation) :
    (Pairwise fun i i' => Disjoint (range (D.lower i)) (range (D.lower i'))) ∧
      Pairwise fun i i' => Disjoint (range (D.upper i)) (range (D.upper i')) := by
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with h0 | hd
  · have : IsEmpty (Fin (D.genus + 1 - 1)) := h0 ▸ Fin.isEmpty
    exact ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  · exact ⟨(pointed D hd).lower_disjoint, (pointed D hd).upper_disjoint⟩

/-- **Images of diagrams**: a diffeomorphism carries every system of orientations of a diagram to an
image with the same counts, and conversely. -/
theorem exists_isImageOrientation_of_isTransport {d : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier}
    {h : D.Surface ≃ₜ D'.Surface} {J : D.StructurePath} {J' : D'.StructurePath}
    (ht : IsTransport d D J D' J' h)
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    (hJ' : IsNearlySymmetricPathFor SymmetricProductSpace.mk D'.nearDiagonal D'.metric J')
    (G : Set D.Generator) :
    ∃ Φ : D.SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ), 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ)⟯
        D'.SymProduct, (∀ x, Carries h x (Φ x)) ∧
      (∀ o : D.Orientations, ∃ o' : D'.Orientations,
        IsImageOrientation Φ J J' o o' ∧ MatchCounts h G D.basepoint D'.basepoint J J' o o') ∧
      ∀ o' : D'.Orientations, ∃ o : D.Orientations,
        IsImageOrientation Φ J J' o o' ∧ MatchCounts h G D.basepoint D'.basepoint J J' o o' := by
  obtain ⟨hI, hh, hh', hi⟩ := ht
  have hinj := D'.isDiagram.complexStructure.isEmbedding.injective
  have hcirc : ∀ {n n' : ℕ} {c : Fin n → Circle → D.Surface} {c' : Fin n' → Circle → D'.Surface},
      (range fun i => d '' range (D.inclusion ∘ c i)) =
        (range fun i => range (D'.inclusion ∘ c' i)) →
      range (fun i => range (h ∘ c i)) = range (range ∘ c') := fun {n n' c c'} hc => by
    refine image_injective.2 (image_injective.2 hinj) ?_
    rw [← range_comp, ← range_comp]
    refine (congrArg range (funext fun i => ?_)).trans
      (hc.trans (congrArg range (funext fun i => range_comp _ _)))
    show D'.inclusion '' range (h ∘ c i) = _
    rw [← range_comp, ← range_comp, ← comp_assoc, hI.2.2.2.1, comp_assoc]
  obtain ⟨F, hF⟩ := exists_framedTori_of_analyticDiagram D
  exact exists_isImageOrientation_of_intertwinesPaths hh hh' (by rw [hI.1]) (disjoint_circles D).1
    (disjoint_circles D).2 (disjoint_circles D').1 (disjoint_circles D').2 (hcirc hI.2.2.2.2.1)
    (hcirc hI.2.2.2.2.2.1) (FarFloer.Signs.hasTransports_of_tamed hF (extendsToTamed D).1)
    (extendsToTamed D) (extendsToTamed D') hJ (fun K hK => hJ'.congr hK) hi hI.2.2.2.2.2.2 G

end FurtherProofs.ContactClass

end
