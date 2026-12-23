/-
Systems of orientations with the same signs at corresponding paths.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Reorder
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.PlacedTransport
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.SignedLinks

/-!
# Agreeing systems of orientations

A diffeomorphism carries a system of orientations for some pair of tori to one for the images that
has the same signs at corresponding paths.  Systems that agree in this way correspond, so pairs of
tori whose systems agree are linked: for instance those of the images of curves under a
biholomorphism of surfaces, or one pair of tori with two sets of paths.

## Main definitions

* `FurtherProofs.ContactClass.AgreeAlong Φ 𝒦 o o'`: the diffeomorphism `Φ` carries the signs of
  `o` to those of `o'` at the paths in `𝒦`.
* `FurtherProofs.ContactClass.ExtendsToTamed 𝒥 Tα Tβ`: systems for the tamed paths in `𝒥` extend
  to all tamed paths.

## Main results

* `FurtherProofs.ContactClass.exists_agreeAlong_of_mapsTo`: the carried system.
* `FurtherProofs.ContactClass.signedLink_of_agreeAlong`: the link.
* `FurtherProofs.ContactClass.exists_correspond_of_biholomorph`: biholomorphisms of surfaces.
* `FurtherProofs.ContactClass.signedLink_of_perm`: curves in another order.
-/

open scoped Manifold ContDiff
open Set Function Filter HeegaardFloer HeegaardFloer.ModuliTransport HeegaardFloer.PathCoefficients
  FloerAnalysis FloerAnalysis.Orientation SingularInstanton
open FarFloer.Sutured (pushRep classImage intersectionImage isOver_pushRep operator_pushRep
  pushRep_pushRep_symm pullbackOrientation image_symm_eq)
open FloerAnalysis.Transport (symMap)

noncomputable section

namespace FurtherProofs.ContactClass

section Manifolds

variable {d : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] {Tα Tβ : Set X} {Tα' Tβ' : Set X'}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {𝒥' 𝒦 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X')}
  {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'}

/-- A representative lies over classes between two points only. -/
theorem points_eq_of_isOver [T2Space X] {x y x' y' : X} {φ : WhitneyClass Tα Tβ x y}
    {φ' : WhitneyClass Tα Tβ x' y'} {r : StripRep d X} (hr : r.IsOver φ) (hr' : r.IsOver φ') :
    x = x' ∧ y = y' := by
  obtain ⟨⟨u, hu, -, hru⟩, -⟩ := hr
  obtain ⟨⟨v, hv, -, hrv⟩, -⟩ := hr'
  have hmem : ∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun t =>
    ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩
  have huv : ∀ t : ℝ, stripForm v (0, t) = stripForm u (0, t) := fun t => by
    rw [← diskExtension_stripPoint_eq, ← diskExtension_stripPoint_eq, ← hrv _ (hmem t),
      ← hru _ (hmem t)]
  have hbot : Tendsto (fun t : ℝ => ((0, t) : ℝ × ℝ)) atBot GLUB.stripBot :=
    tendsto_inf.2 ⟨tendsto_comap_iff.2 tendsto_id, tendsto_principal.2 (.of_forall hmem)⟩
  have htop : Tendsto (fun t : ℝ => ((0, t) : ℝ × ℝ)) atTop GLUB.stripTop :=
    tendsto_inf.2 ⟨tendsto_comap_iff.2 tendsto_id, tendsto_principal.2 (.of_forall hmem)⟩
  exact ⟨tendsto_nhds_unique ((GLUB.tendsto_stripForm_atBot hu).comp hbot)
      (((GLUB.tendsto_stripForm_atBot hv).comp hbot).congr huv),
    tendsto_nhds_unique ((GLUB.tendsto_stripForm_atTop hu).comp htop)
      (((GLUB.tendsto_stripForm_atTop hv).comp htop).congr huv)⟩

/-- At the paths in `𝒦` the diffeomorphism `Φ` carries the signs of `o` to those of `o'`. -/
def AgreeAlong (Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X')
    (𝒦 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X')) (o : CoherentOrientation 𝒥 Tα Tβ)
    (o' : CoherentOrientation 𝒥' Tα' Tβ') : Prop :=
  ∀ K ∈ 𝒦, ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄ ⦃x' y' : ↥(Tα' ∩ Tβ')⦄ (φ : WhitneyClass Tα Tβ (x : X) y)
    (φ' : WhitneyClass Tα' Tβ' (x' : X') y') (r : StripRep d X) (b : StripBorder d), r.IsOver φ →
    (pushRep Φ r).IsOver φ' → b.IsFraming (r.operator (carriedPath Φ.symm K)) (stripSections d)
      (stripTargets d) (stripForms d) →
    o'.sign φ' K (pushRep Φ r) b = o.sign φ (carriedPath Φ.symm K) r b

/-- Agreement is symmetric. -/
theorem AgreeAlong.symm {o : CoherentOrientation 𝒥 Tα Tβ} {o' : CoherentOrientation 𝒥' Tα' Tβ'}
    (h : AgreeAlong Φ 𝒦 o o') {𝒦' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    (hP : MapsTo (carriedPath Φ) 𝒦' 𝒦) : AgreeAlong Φ.symm 𝒦' o' o := by
  intro J hJ x' y' x y φ' φ r' b hr' hr hb
  have e : pushRep Φ (pushRep Φ.symm r') = r' := pushRep_pushRep_symm r'
  have hJJ : carriedPath Φ.symm (carriedPath Φ J) = J :=
    carriedPath_eq (intertwines_carriedPath Φ J).symm
  have h1 := h _ (hP hJ) φ φ' (pushRep Φ.symm r') b hr (e.symm ▸ hr')
    (by rw [hJJ, operator_pushRep (intertwines_carriedPath Φ J).symm]; exact hb)
  rw [e, hJJ] at h1
  exact h1.symm

/-- **The carried system.**  Every system of orientations agrees with one for the images of the
tori. -/
theorem exists_agreeAlong_of_mapsTo [T2Space X] (hα : Φ '' Tα = Tα') (hβ : Φ '' Tβ = Tβ')
    (hac : ∀ K ∈ 𝒦, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) K) (hP : MapsTo (carriedPath Φ.symm) 𝒦 𝒥)
    (o : CoherentOrientation 𝒥 Tα Tβ) :
    ∃ o' : CoherentOrientation 𝒦 Tα' Tβ', AgreeAlong Φ 𝒦 o o' := by
  have hα' := image_symm_eq hα
  have hβ' := image_symm_eq hβ
  refine ⟨pullbackOrientation hα' hβ' hP (fun K hK => tendsto_of_intertwines
    (eventually_mem_nhdsWithin.mono hac) (hac K hK)
    (Eventually.of_forall fun _ => (intertwines_carriedPath Φ.symm _).symm)
    (intertwines_carriedPath Φ.symm _).symm (tendsto_id'.2 nhdsWithin_le_nhds))
    (fun K _ => intertwines_carriedPath Φ.symm K) o, fun K hK x y x' y' φ φ' r b hr hr' hb => ?_⟩
  have e : pushRep Φ.symm (pushRep Φ r) = r := pushRep_pushRep_symm (Φ := Φ.symm) r
  have h1 := e ▸ isOver_pushRep hα' hβ' rfl rfl hr'
  obtain ⟨hx, hy⟩ := points_eq_of_isOver h1 hr
  obtain rfl : x = intersectionImage hα' hβ' x' := Subtype.ext hx.symm
  obtain rfl : y = intersectionImage hα' hβ' y' := Subtype.ext hy.symm
  obtain rfl := class_eq_of_map_eq h1 hr fun _ _ => rfl
  show o.sign _ _ (pushRep Φ.symm (pushRep Φ r)) b = _
  rw [e]

/-- The paths in `𝒥` are tamed, and every system of orientations for them extends to all tamed
paths. -/
def ExtendsToTamed (𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) (Tα Tβ : Set X) : Prop :=
  (∀ J ∈ 𝒥, IsTamedPath Tα Tβ J) ∧ ∀ o : CoherentOrientation 𝒥 Tα Tβ,
    ∃ õ : CoherentOrientation {J | IsTamedPath Tα Tβ J} Tα Tβ, ∀ J ∈ 𝒥, ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄
      (φ : WhitneyClass Tα Tβ (x : X) y) (r : StripRep d X) (b : StripBorder d), r.IsOver φ →
      b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
        õ.sign φ J r b = o.sign φ J r b

/-- The tamed paths have no further tamed paths. -/
theorem extendsToTamed_self : ExtendsToTamed (d := d) {J | IsTamedPath Tα Tβ J} Tα Tβ :=
  ⟨fun _ h => h, fun o => ⟨o, fun _ _ _ _ _ _ _ _ _ => rfl⟩⟩

/-- **Systems that extend are carried** to systems that agree where both are given. -/
theorem ExtendsToTamed.exists_agreeAlong [T2Space X] (h : ExtendsToTamed 𝒥 Tα Tβ)
    (h' : ExtendsToTamed 𝒥' Tα' Tβ') (hα : Φ '' Tα = Tα') (hβ : Φ '' Tβ = Tβ')
    (hP : MapsTo (carriedPath Φ.symm) {J | IsTamedPath Tα' Tβ' J} {J | IsTamedPath Tα Tβ J})
    (o : CoherentOrientation 𝒥 Tα Tβ) : ∃ o' : CoherentOrientation 𝒥' Tα' Tβ',
      AgreeAlong Φ {K | K ∈ 𝒥' ∧ carriedPath Φ.symm K ∈ 𝒥} o o' := by
  obtain ⟨õ, hõ⟩ := h.2 o
  obtain ⟨o', ho'⟩ := exists_agreeAlong_of_mapsTo (𝒦 := 𝒥') hα hβ (fun K hK => (h'.1 K hK).1)
    (fun K hK => hP (h'.1 K hK)) õ
  exact ⟨o', fun K hK x y x' y' φ φ' r b hr hr' hb => (ho' K hK.1 φ φ' r b hr hr' hb).trans
    (hõ _ hK.2 φ r b hr hb)⟩

variable {C : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop}
  {C' : ∀ x y : ↥(Tα' ∩ Tβ'), WhitneyClass Tα' Tβ' (x : X') y → Prop} {G : Set ↥(Tα ∩ Tβ)}
  {G' : Set ↥(Tα' ∩ Tβ')} {T : Set X} {H : X ≃ₜ X'}
  {L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'}

/-- **Agreeing systems correspond** if the signed counts at the two ends of the path agree. -/
theorem AgreeAlong.correspond {o : CoherentOrientation 𝒥 Tα Tβ}
    {o' : CoherentOrientation 𝒥' Tα' Tβ'} (ho : AgreeAlong Φ 𝒦 o o') (hα : Φ '' Tα = Tα')
    (hβ : Φ '' Tβ = Tβ') (hT : HasTransports 𝒥 Tα Tβ) (hL : ∀ τ ∈ Icc (0 : ℝ) 1, L τ ∈ 𝒥)
    (hLc : ContinuousOn L (Icc 0 1)) (hi : Intertwines Φ (L 1) J') (hJ' : J' ∈ 𝒥') (hK : J' ∈ 𝒦)
    (hC : ∀ (x y : ↥(Tα ∩ Tβ)) (x' y' : ↥(Tα' ∩ Tβ')) (hx : Φ x = x') (hy : Φ y = y')
      (φ : WhitneyClass Tα Tβ (x : X) y), C' x' y' (classImage hα hβ hx hy φ) ↔ C x y φ)
    (hsum : ∀ x ∈ G, ∀ y ∈ G,
      o.signedCount (L 1) x y (C x y) = o.signedCount (L 0) x y (C x y)) :
    Correspond C C' G J' Φ L o o' := by
  have ho' := ho J' hK
  simp only [show carriedPath Φ.symm J' = L 1 from carriedPath_eq hi.symm] at ho'
  refine ⟨carriesSigns_of_end hα hβ hT hL hLc hJ' hi ho', fun x hx y hy x' y' hx' hy' => ?_⟩
  obtain rfl : x' = intersectionImage hα hβ x := Subtype.ext hx'.symm
  obtain rfl : y' = intersectionImage hα hβ y := Subtype.ext hy'.symm
  exact (signedCount_eq_of_sign_eq hα hβ (hL 1 (right_mem_Icc.2 zero_le_one)) hJ' hi
    (fun φ r b hr hb => ho' φ _ r b hr (isOver_pushRep hα hβ rfl rfl hr) hb)
    fun φ => hC x y _ _ rfl rfl φ).trans (hsum x hx y hy)

/-- **Agreeing systems give a link.**  Let every system on either side agree with one on the other
side at a path, and let this path, carried back and deformed to another one along tamed paths, have
the signed counts of that one. -/
theorem signedLink_of_agreeAlong {𝒬 : ℝ → Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {t t' : ℝ}
    (hα : Φ '' Tα = Tα') (hβ : Φ '' Tβ = Tβ') (hiso : IsIsotopicRel T (H.symm ∘ Φ))
    (hT : HasTransports 𝒥 Tα Tβ) (htame : ∀ J ∈ 𝒥, IsTamedPath Tα Tβ J)
    (hL : ∀ τ ∈ Icc (0 : ℝ) 1, L τ ∈ 𝒥) (hLc : ContinuousOn L (Icc 0 1))
    (hLP : PassesThrough 𝒬 t t' L) (hi : Intertwines Φ (L 1) J') (hJ' : J' ∈ 𝒥') (hK : J' ∈ 𝒦)
    (hG : ∀ (x : ↥(Tα ∩ Tβ)) (x' : ↥(Tα' ∩ Tβ')), Φ x = x' → (x ∈ G ↔ x' ∈ G'))
    (hC : ∀ (x y : ↥(Tα ∩ Tβ)) (x' y' : ↥(Tα' ∩ Tβ')) (hx : Φ x = x') (hy : Φ y = y')
      (φ : WhitneyClass Tα Tβ (x : X) y), C' x' y' (classImage hα hβ hx hy φ) ↔ C x y φ)
    (hsum : ∀ x ∈ G, ∀ y ∈ G, ∀ o : CoherentOrientation 𝒥 Tα Tβ,
      o.signedCount (L 1) x y (C x y) = o.signedCount (L 0) x y (C x y))
    (hfwd : ∀ o : CoherentOrientation 𝒥 Tα Tβ, ∃ o' : CoherentOrientation 𝒥' Tα' Tβ',
      AgreeAlong Φ 𝒦 o o')
    (hbwd : ∀ o' : CoherentOrientation 𝒥' Tα' Tβ', ∃ o : CoherentOrientation 𝒥 Tα Tβ,
      AgreeAlong Φ 𝒦 o o') : SignedLink 𝒥 𝒥' C C' G G' (L 0) J' T H 𝒬 t t' :=
  ⟨Φ, L, hα, hβ, hiso, hLc, fun τ hτ => isFormTamed_of_isTamedPath (htame _ (hL τ hτ)), hLP, rfl,
    hi, hG,
    fun o => (hfwd o).imp fun _ ho => ho.correspond hα hβ hT hL hLc hi hJ' hK hC fun x hx y hy =>
      hsum x hx y hy o,
    fun o' => (hbwd o').imp fun o ho => ho.correspond hα hβ hT hL hLc hi hJ' hK hC fun x hx y hy =>
      hsum x hx y hy o⟩

end Manifolds

/-- The classes of discs between the points of the tori of `a` and `b` that have index one and miss
the point `z`: those that the hat complex counts. -/
abbrev IsHatClass {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} (a b : Fin d → Set S) (z : S) (x y : ↥(torus a ∩ torus b))
    (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) : Prop :=
  AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk a b z φ 0

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {a b : Fin d → Set S} {a' b' : Fin d → Set S'} {π ρ : Equiv.Perm (Fin d)}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- **Biholomorphisms carry systems of orientations**: for two pairs of families of curves that a
biholomorphism of the surfaces carries to each other, every system on one side corresponds to one on
the other side. -/
theorem exists_correspond_of_biholomorph {σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S'}
    {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d))}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
    (h : ExtendsToTamed 𝒥 (torus a) (torus b)) (h' : ExtendsToTamed 𝒥' (torus a') (torus b'))
    (ha : ∀ k, a' k = σ '' a (π k)) (hb : ∀ k, b' k = σ '' b (ρ k))
    (hT : HasTransports 𝒥 (torus a) (torus b)) (hJ : J ∈ 𝒥) (hJ' : J' ∈ 𝒥')
    (hi : ModuliTransport.Intertwines (realDiffeomorph (symMap (d := d) σ)) J J')
    (G : Set ↥(torus a ∩ torus b)) (z : S) :
    (∀ o : CoherentOrientation 𝒥 (torus a) (torus b),
      ∃ o' : CoherentOrientation 𝒥' (torus a') (torus b'),
        Correspond (IsHatClass a b z) (IsHatClass a' b' (σ z)) G J' (realDiffeomorph (symMap σ))
          (fun _ => J) o o') ∧
    ∀ o' : CoherentOrientation 𝒥' (torus a') (torus b'),
      ∃ o : CoherentOrientation 𝒥 (torus a) (torus b),
        Correspond (IsHatClass a b z) (IsHatClass a' b' (σ z)) G J' (realDiffeomorph (symMap σ))
          (fun _ => J) o o' := by
  set Φ := realDiffeomorph (symMap (d := d) σ)
  have hα : Φ '' torus a = torus a' := FarFloer.Sutured.image_torus_symMap ha
  have hβ : Φ '' torus b = torus b' := FarFloer.Sutured.image_torus_symMap hb
  have hP : MapsTo (carriedPath Φ) {J | IsTamedPath (torus a) (torus b) J}
      {J | IsTamedPath (torus a') (torus b') J} := fun K hK => isTamedPath_pullbackPath ha hb hK
  have hP' : MapsTo (carriedPath Φ.symm) {J | IsTamedPath (torus a') (torus b') J}
      {J | IsTamedPath (torus a) (torus b) J} := fun K hK => by
    have h1 := isTamedPath_pullbackPath (Transport.eq_symm_image ha) (Transport.eq_symm_image hb) hK
    rwa [show (realDiffeomorph (symMap (d := d) σ.symm)).symm = Φ.symm.symm from
      Diffeomorph.ext fun x => rfl] at h1
  have hback : carriedPath Φ.symm J' = J := carriedPath_eq hi.symm
  have hcor : ∀ {o : CoherentOrientation 𝒥 (torus a) (torus b)}
      {o' : CoherentOrientation 𝒥' (torus a') (torus b')},
      AgreeAlong Φ {K | K ∈ 𝒥' ∧ carriedPath Φ.symm K ∈ 𝒥} o o' →
        Correspond (IsHatClass a b z) (IsHatClass a' b' (σ z)) G J' Φ (fun _ => J) o o' :=
    fun {o o'} ho => ho.correspond hα hβ hT (fun _ _ => hJ) continuousOn_const hi hJ'
      ⟨hJ', hback.symm ▸ hJ⟩ (fun x y x' y' hx hy φ => by
        obtain rfl : x' = intersectionImage hα hβ x := Subtype.ext hx.symm
        obtain rfl : y' = intersectionImage hα hβ y := Subtype.ext hy.symm
        exact and_congr (forall_congr' fun μ => iff_congr
          (Transport.isMaslovIndex_classMap_iff ha hb φ μ) Iff.rfl) (forall_congr' fun k =>
            iff_congr (Transport.isClassMultiplicity_classMap_iff ha hb z φ k) Iff.rfl))
      fun _ _ _ _ => rfl
  refine ⟨fun o => (h.exists_agreeAlong h' hα hβ hP' o).imp fun o' => hcor, fun o' => ?_⟩
  obtain ⟨o, ho⟩ := h'.exists_agreeAlong (Φ := Φ.symm) h (image_symm_eq hα) (image_symm_eq hβ) hP o'
  refine ⟨o, hcor (ho.symm (Φ := Φ.symm) fun K hK => ⟨hK.2, ?_⟩)⟩
  exact (carriedPath_eq (intertwines_carriedPath Φ.symm K).symm).symm ▸ hK.1

/-- **Curves in another order are linked** to the curves. -/
theorem signedLink_of_perm {a' b' : Fin d → Set S} {G : Set ↥(torus a ∩ torus b)}
    {G' : Set ↥(torus a' ∩ torus b')}
    {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (h : ExtendsToTamed 𝒥 (torus a) (torus b)) (h' : ExtendsToTamed 𝒥' (torus a') (torus b'))
    (ha : ∀ k, a' k = a (π k)) (hb : ∀ k, b' k = b (ρ k))
    (hT : HasTransports 𝒥 (torus a) (torus b)) (hJ : J ∈ 𝒥) (hJ' : J ∈ 𝒥')
    (hG : ∀ (x : ↥(torus a ∩ torus b)) (x' : ↥(torus a' ∩ torus b')),
      (x : SymmetricProductSpace S d) = x' → (x ∈ G ↔ x' ∈ G')) {z z' : S} (hz : z = z')
    (T : Set (SymmetricProductSpace S d))
    {𝒬 : ℝ → Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))} {t : ℝ}
    (hP : J ∈ 𝒬 t) :
    SignedLink 𝒥 𝒥' (IsHatClass a b z) (IsHatClass a' b' z') G G' J J T (Homeomorph.refl _) 𝒬 t
      t := by
  subst hz
  have hid : realDiffeomorph (symMap (d := d) (Diffeomorph.refl 𝓘(ℂ) S ∞)) =
      Diffeomorph.refl _ _ _ := Diffeomorph.ext FloerTheory.BorderedUniqueness.symMap_refl_apply
  have hi : ModuliTransport.Intertwines (Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ)
      (SymmetricProductSpace S d) ∞) J J := fun s x v => by
    simp only [Diffeomorph.coe_refl, mfderiv_id]
    rfl
  have ha' : ∀ k, a' k = Diffeomorph.refl 𝓘(ℂ) S ∞ '' a (π k) := fun k =>
    (ha k).trans (image_id _).symm
  have hb' : ∀ k, b' k = Diffeomorph.refl 𝓘(ℂ) S ∞ '' b (ρ k) := fun k =>
    (hb k).trans (image_id _).symm
  have hcor := exists_correspond_of_biholomorph h h' ha' hb' hT hJ hJ' (hid ▸ hi) G z
  have hα := FarFloer.Sutured.image_torus_symMap ha'
  have hβ := FarFloer.Sutured.image_torus_symMap hb'
  refine ⟨realDiffeomorph (symMap (Diffeomorph.refl 𝓘(ℂ) S ∞)), fun _ => J, hα, hβ, ?_,
    continuousOn_const, fun _ _ => isFormTamed_of_isTamedPath (h.1 J hJ),
    ⟨fun _ => t, contDiff_const, fun _ _ => rfl, fun _ _ => rfl, fun _ => hP⟩, rfl, hid ▸ hi,
    fun x x' hx => hG x x' ?_, hcor⟩
  · rw [hid]
    exact isIsotopicRel_id
  · rwa [hid] at hx

end FurtherProofs.ContactClass

end
