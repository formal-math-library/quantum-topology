/-
The chain maps of stabilisations, read in the complexes of pairs of handlebodies.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BasedDiscs
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.StabilisedReadings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BendMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairReadings
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.OfficialDisc

/-!
# Stabilisations in the complexes of pairs

A stabilised diagram has one more handle on each side.  The complexes of the two diagrams are read
in those of their pairs of handlebodies, over two model surfaces of which the second has a torus in
the place of a disc.  There the chain map of the stabilisation is the bend that adds the handles.

## Main results

* `FurtherProofs.FloerNaturality.exists_isMatched_chart`: an isotopy carries the disc of the
  stabilisation to that of the model.
* `FurtherProofs.FloerNaturality.IsDiagramPair.exists_diffeo_stabilisation`: two readings of a
  stabilised diagram.
* `FurtherProofs.FloerNaturality.IsPairBend.stabilisation_comp_hom`: the chain map.
-/

open CategoryTheory Set Metric Canon HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FloerTheory.NaturalityStabilisation
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- A square of morphisms, read after a monomorphism. -/
theorem comp_eq_comp_of_mono {C : Type*} [Category C] {A B U U' V W : C} {φ : A ⟶ B}
    {w : B ⟶ W} {i' : W ⟶ V} {u : A ⟶ U'} {i : U' ⟶ U} {b : U ⟶ V} {h h₁ : B ⟶ V} {h₀ : A ⟶ U}
    {p : V ⟶ V} [Mono p] (key : φ ≫ w ≫ i' = u ≫ i ≫ b) (e₁ : w ≫ i' = h₁) (e₂ : u ≫ i = h₀)
    (e₃ : h ≫ p = h₁) (e₄ : b ≫ p = b) : φ ≫ h = h₀ ≫ b := by
  rw [← cancel_mono p, Category.assoc, Category.assoc, e₃, e₄, ← e₁, key, ← e₂, Category.assoc]

variable {F F' : BasedSurface} {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {m : Fin E.k} {L₀ L N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {d' : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'}
  {K : Cut F'} {e : K.Dual} {β : Diffeo F K.base} [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour}
  (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d) (hd' : F'.IsReadOn (oldMap c (E.w m)) d')
  (hK : K.curve.range = d' '' (newMap c '' range torusLower))
  (he : e.curve.range = d' '' (newMap c '' range torusUpper))
  (hβ : ∀ x ∉ (c.coord 0).source, β (d x) = K.cap.toFun (d' (oldMap c x)))
  (hL₀ : IsShrunkCoordinate L.coord L₀.coord (1 / 2)) {l : ℝ}
  (hL : IsShrunkCoordinate N.coord L.coord l) {P : BodyPair F} {P' : BodyPair F'}
  (hP : BodyPair.bend K e (BodyPair.move β P) = P')
  {X : BasedThreeManifold} {s : X.SpinClass} {n n' : FloerVertex X f s}
  {Z : StabilisationDatum n.diagram n.path}

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
include hd hL₀ in
/-- **A reading that carries discs to each other**: after an isotopy of the based surface the disc
of a stabilisation is that of a neck. -/
theorem exists_isMatched_chart (hd₀ : 0 < n.diagram.genus + 1 - 1)
    {t : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (ht : F.IsReadOn n.diagram.basepoint t) :
    ∃ (N₂ : NeckPlace (AnalyticBridge.pointed n.diagram hd₀)) (g : Diffeo F F), g.IsTrivial ∧
      (N₂.coord.coord 0).source = Z.chart.symm '' ball 0 1 ∧
      (∀ x ∈ (N₂.coord.coord 0).source, N₂.coord.coord 0 x = 4 * Z.chart x) ∧
      N₂.IsQuiet (AnalyticBridge.data n.diagram hd₀) ∧
      IsMatched L.coord N₂.coord (d.trans (t.trans g.toDiffeomorph).symm) ∧
      g '' (t '' (Z.chart.symm '' closedBall 0 1)) = d '' L₀.closedDisc := by
  obtain ⟨N₂, hs₂, hc₂, hq₂⟩ := exists_place_chart Z hd₀
  have h2 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  let φ := scaledChart (L₀.coord.coord 0) 0 h2
  have hmem : ∀ v ∈ closedBall (0 : ℂ) 1, 2 * v ∈ (L₀.coord.coord 0).target := fun v hv => by
    rw [L₀.target, mem_ball_zero_iff, norm_mul, Complex.norm_ofNat]
    linarith [mem_closedBall_zero_iff.1 hv]
  have hφ : ∀ v ∈ closedBall (0 : ℂ) 1, v ∈ φ.target ∧
      φ.symm v = (L₀.coord.coord 0).symm (2 * v) := fun v hv => by
    have h₁ : φ ((L₀.coord.coord 0).symm (2 * v)) = v := by
      rw [scaledChart_apply, (L₀.coord.coord 0).right_inv (hmem v hv), sub_zero]
      ring
    have h₃ : (L₀.coord.coord 0).symm (2 * v) ∈ φ.source := (mem_scaledChart_source _ _ _ _).2
      ⟨(L₀.coord.coord 0).map_target (hmem v hv), by
        rw [← scaledChart_apply _ _ h2, h₁]
        linarith [mem_closedBall_zero_iff.1 hv]⟩
    exact ⟨h₁ ▸ φ.map_source h₃, (congrArg φ.symm h₁).symm.trans (φ.left_inv h₃)⟩
  have hφi : φ.symm '' closedBall 0 1 = L₀.closedDisc := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨2 * v, mem_closedBall_zero_iff.2 ?_, (hφ v hv).2.symm⟩
      rw [norm_mul, Complex.norm_ofNat]
      linarith [mem_closedBall_zero_iff.1 hv]
    · rintro _ ⟨w, hw, rfl⟩
      have hw' : w / 2 ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by
        rw [norm_div, Complex.norm_ofNat]
        linarith [mem_closedBall_zero_iff.1 hw])
      exact ⟨w / 2, hw', (hφ _ hw').2.trans (by rw [mul_div_cancel₀ w two_ne_zero])⟩
  obtain ⟨g, hg, hgd⟩ := exists_isTrivial_disc hd ht (φ := φ)
    (scaledChart_mem_maximalAtlas (L₀.coord.coord_mem 0) 0 h2) Z.chart_mem (fun v hv => (hφ v hv).1)
    Z.closedBall_subset (fun h => disjoint_left.1 L₀.disjoint (L₀.closedDisc_subset (hφi ▸ h))
      (.inr (mem_range_self m))) fun h => disjoint_left.1 Z.disjoint_disc h (.inr rfl)
  refine ⟨N₂, g, hg, hs₂, fun x _ => hc₂ x, hq₂, ?_, ?_⟩
  · have key : ∀ x ∈ (L.coord.coord 0).source, ∃ v ∈ ball (0 : ℂ) 1, L.coord.coord 0 x = 4 * v ∧
        d.trans (t.trans g.toDiffeomorph).symm x = Z.chart.symm v := fun x hx => by
      obtain ⟨h₁, h₃⟩ := (hL₀.mem_source x).1 hx
      have h₄ : L₀.coord.coord 0 x = 2 * (L.coord.coord 0 x / 4) := by
        rw [hL₀.coord_eq x hx]
        push_cast
        ring
      have hv : L.coord.coord 0 x / 4 ∈ ball (0 : ℂ) 1 := by
        rw [h₄, norm_mul, Complex.norm_ofNat] at h₃
        exact mem_ball_zero_iff.2 (by linarith)
      refine ⟨_, hv, by ring, (t.trans g.toDiffeomorph).toEquiv.symm_apply_eq.2 ?_⟩
      refine Eq.trans ?_ (hgd _ (ball_subset_closedBall hv)).symm
      rw [(hφ _ (ball_subset_closedBall hv)).2, ← h₄, (L₀.coord.coord 0).left_inv h₁]
      rfl
    refine ⟨L.target, N₂.target, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨v, hv, -, e⟩ := key x hx
      exact hs₂ ▸ e ▸ mem_image_of_mem _ hv
    · obtain ⟨v, hv, e₁, e⟩ := key x hx
      rw [hc₂, e, e₁, Z.chart.right_inv (Z.closedBall_subset (ball_subset_closedBall hv))]
  · rw [← hφi, image_image, image_image, image_image]
    exact image_congr hgd

section Second

variable {ε : Ioo (0 : ℝ) (1 / 4)} {J' : n'.diagram.StructurePath}
  {h : Z.ConnectedSum ε ≃ₜ n'.diagram.Surface} (hp : Z.IsPlacedBy ε n'.diagram J' h)
  {t : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {t' : n'.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'}
  {g : Diffeo F F} (ht : IsDiagramPair s n.diagram (t.trans g.toDiffeomorph) P)
  (ht' : IsDiagramPair s n'.diagram t' P')
  (hlower : K.curve.range = t' '' (h '' (Z.newPart ε '' range Z.lowerCircle)))
  (hupper : e.curve.range = t' '' (h '' (Z.newPart ε '' range Z.upperCircle)))
  (hold : ∀ x ∉ Z.chart.symm '' closedBall 0 1,
    β (t x) = K.cap.toFun (t' (h (Z.oldPart ε x))))
  (hne : (n.diagram.spinGenerators s).Nonempty) {hd₀ : 0 < n.diagram.genus + 1 - 1}
  {N₂ : NeckPlace (AnalyticBridge.pointed n.diagram hd₀)}
  (hs₂ : (N₂.coord.coord 0).source = Z.chart.symm '' ball 0 1)
  (hL' : IsMatched L.coord N₂.coord (d.trans (t.trans g.toDiffeomorph).symm))
  (hdisc : g '' (t '' (Z.chart.symm '' closedBall 0 1)) = d '' L₀.closedDisc)
  {ψ' : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface}
  (hψ' : IsOrientationPreservingOn ψ' univ) (hm : ψ' (oldMap c (E.w m)) = n'.diagram.basepoint)
  (hold' : ∀ x ∉ (L.coord.coord 0).source,
    ψ' (oldMap c x) = h (Z.oldPart ε (d.trans (t.trans g.toDiffeomorph).symm x)))
  (hlower' : ψ' '' (newMap c '' range torusLower) = h '' (Z.newPart ε '' range Z.lowerCircle))
  (hupper' : ψ' '' (newMap c '' range torusUpper) = h '' (Z.newPart ε '' range Z.upperCircle))

variable (hc) in
omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
include hc hd hd' hK he hβ hL hP hp ht ht' hlower hupper hold hne hs₂ hL' hdisc hψ' hm hold' hlower'
  hupper' in
/-- **Two readings of a stabilised diagram**: the diffeomorphism between them keeps the pair and the
circles of the handle, and it acts as the isotopy off the disc. -/
theorem IsDiagramPair.exists_diffeo_stabilisation :
    IsDiagramPair s n'.diagram (ψ'.symm.trans d') P' ∧
      ∃ k : Diffeo F' F', (∀ x, k (t' x) = d' (ψ'.symm x)) ∧ BodyPair.move k P' = P' ∧
        K.ActsAs β k g ∧ k '' e.curve.range = e.curve.range := by
  have hpre : ∀ x ∉ Z.chart.symm '' closedBall 0 1, ∃ y ∉ (c.coord 0).source,
      ψ' (oldMap c y) = h (Z.oldPart ε x) ∧ d y = t.trans g.toDiffeomorph x := fun x hx => by
    set ψ := d.trans (t.trans g.toDiffeomorph).symm
    have hx' : ψ (ψ.symm x) = x := ψ.apply_symm_apply x
    have hy : ψ.symm x ∉ (L.coord.coord 0).source := fun h' =>
      hx (image_mono ball_subset_closedBall (hs₂ ▸ hx' ▸ hL'.mem_source _ h'))
    exact ⟨ψ.symm x, fun h' => hy ((hL.mem_source _).1 ((hc.mem_source _).1 h').1).1,
      (hold' _ hy).trans (congrArg (fun z => h (Z.oldPart ε z)) hx'), d.apply_symm_apply _⟩
  have hpt : ∀ x ∉ Z.chart.symm '' closedBall 0 1, β (t.trans g.toDiffeomorph x) =
      K.cap.toFun (ψ'.symm.trans d' (h (Z.oldPart ε x))) := fun x hx => by
    obtain ⟨y, hy, h₁, h₂⟩ := hpre x hx
    rw [← h₂, hβ y hy]
    exact congrArg (fun y => K.cap.toFun (d' y)) (ψ'.toEquiv.eq_symm_apply.2 h₁)
  have ht₁r : F'.IsReadOn n'.diagram.basepoint (ψ'.symm.trans d') := by
    refine BasedSurface.IsReadOn.comp (v := n'.diagram.basepoint) ?_
      (MOV.isOrientationPreservingOn_symm hψ')
    exact (ψ'.toEquiv.symm_apply_eq.2 hm.symm) ▸ hd'
  have hcirc : ∀ {A : Set (ModelSurface c)} {B : Set n'.diagram.Surface}, ψ' '' A = B →
      ψ'.symm.trans d' '' B = d' '' A := by
    rintro A _ rfl
    rw [image_image]
    exact image_congr fun x _ => congrArg d' (ψ'.symm_apply_apply x)
  have hlower₁ := hK.trans (hcirc hlower').symm
  have hupper₁ := he.trans (hcirc hupper').symm
  have ht₁ : IsDiagramPair s n'.diagram (ψ'.symm.trans d') P' :=
    hP ▸ ht.bend hp ht₁r hlower₁ hupper₁ hpt
  obtain ⟨k, hkt⟩ := ht'.isReadOn.exists_diffeo ht₁r
  have hkt' : t'.trans k.toDiffeomorph = ψ'.symm.trans d' := Diffeomorph.ext hkt
  have hne' : (n'.diagram.spinGenerators s).Nonempty := by
    obtain ⟨T, hT⟩ := exists_generatorEquiv hp
    obtain ⟨x, hx⟩ := hne
    exact ⟨T x, (CrossingClass.mem_spinGenerators_iff_of_appendsCrossing hp s
      ((hT x (T x)).2 rfl)).1 hx⟩
  have hkc : ∀ {γ : SimpleClosedCurve (𝓡 2) F'} {B : Set n'.diagram.Surface}, γ.range = t' '' B →
      γ.range = ψ'.symm.trans d' '' B → k '' γ.range = γ.range := by
    intro γ B h₁ h₂
    conv_rhs => rw [h₂]
    rw [h₁, image_image]
    exact image_congr fun x _ => hkt x
  refine ⟨ht₁, k, hkt, (hkt' ▸ ht'.map k).unique ht₁ hne', ?_, hkc hupper hupper₁⟩
  have hD : t '' (Z.chart.symm '' closedBall 0 1) =
      d.trans g.symm.toDiffeomorph '' L₀.closedDisc := by
    refine Eq.trans ?_ (image_comp g.symm d _).symm
    rw [← hdisc]
    exact ((image_image g.symm g _).trans ((image_congr fun x _ =>
      g.toDiffeomorph.symm_apply_apply x).trans (image_id' _))).symm
  refine Cut.actsAs_of_notMem (hkc hlower hlower₁) (D := t '' (Z.chart.symm '' closedBall 0 1)) ?_
    (hD ▸ L₀.exists_loop_notMem (hd.trans g.symm)) ?_
  · rw [hD]
    exact (d.trans g.symm.toDiffeomorph).toHomeomorph.isClosedMap _ L₀.isClosed_closedDisc
  · intro x hx y hy hxy
    obtain ⟨x, rfl⟩ := t.surjective x
    have hx' : x ∉ Z.chart.symm '' closedBall 0 1 := fun h' => hx (mem_image_of_mem t h')
    obtain rfl : y = t' (h (Z.oldPart ε x)) := by
      refine K.cap.leftInvOn.injOn hy (fun h' => ?_) (hxy.symm.trans (hold x hx'))
      obtain ⟨y, hy, h₁, -⟩ := hpre x hx'
      rw [hlower, ← hlower', ← h₁] at h'
      obtain ⟨_, ⟨z, hz, rfl⟩, h'⟩ := h'
      refine oldMap_notMem_newMap_image c ?_ disjoint_torusCoord_source.1 hc.target
        (ψ'.injective (t'.injective h') ▸ hz)
      rw [oldMap_source]
      exact notMem_small_disc c hy
    exact (hpt x hx').trans (congrArg K.cap.toFun (hkt _).symm)

end Second

include hL₀ hL in
/-- **The chain maps of stabilisations** are read as bends. -/
theorem IsPairBend.stabilisation_comp_hom {ε : Ioo (0 : ℝ) (1 / 4)} {J' : n'.diagram.StructurePath}
    {h : Z.ConnectedSum ε ≃ₜ n'.diagram.Surface} (hp : Z.IsPlacedBy ε n'.diagram J' h)
    (hs : n.diagram.IsAdmissibleFor Flavour.minus s) (hlong : IsLongNeck Z ε s J')
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (hφ : IsStabilisationChainMap n n' Z ε J' φ) (h₀ : _)
    {t : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {t' : n'.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'}
    (ht : IsDiagramPair s n.diagram t P) (ht' : IsDiagramPair s n'.diagram t' P')
    (hlower : K.curve.range = t' '' (h '' (Z.newPart ε '' range Z.lowerCircle)))
    (hupper : e.curve.range = t' '' (h '' (Z.newPart ε '' range Z.upperCircle)))
    (hold : ∀ x ∉ Z.chart.symm '' closedBall 0 1,
      β (t x) = K.cap.toFun (t' (h (Z.oldPart ε x))))
    {v : PairVertex d m f P} {v' : PairVertex (E := N.model hc) d' m f P'} {b}
    (hb : IsPairBend L hk hd hd' hK he hβ hP v v' b) :
    VariableComplex.homMk (C := vertexComplex n) (C' := vertexComplex n') φ h₀ ≫
      ht'.hom (E := N.model hc) hk hd' v' = ht.hom hk hd v ≫ b := by
  by_cases hne : (n.diagram.spinGenerators s).Nonempty
  swap
  · exact (isZero_vertexComplex hne).eq_of_src _ _
  have hd₀ : 0 < n.diagram.genus + 1 - 1 := genus_pos_of_diffeomorph (e := d) hk t
  obtain ⟨χ, hχ⟩ := exists_isChernFunction_inclusion n.diagram s
  obtain ⟨N₂, g, hg₀, hs₂, hc₂, hq₂, hL', hdisc⟩ := exists_isMatched_chart (Z := Z) hd hL₀ hd₀
    ht.isReadOn
  -- the first reading, moved by the isotopy
  have hgP : BodyPair.move g P = P := bodyPairs.move_of_isTrivial _ hg₀ P
  have ht₀ : IsDiagramPair s n.diagram (t.trans g.toDiffeomorph) P := by
    have h₁ := ht.map g
    rwa [hgP] at h₁
  have e₀ : ht₀.hom hk hd v = ht.hom hk hd v := by
    rw [← ht.hom_comp_pairMap hk hd hgP ht₀ v v, pairMap_of_isTrivial hk hd hg₀, vertexIso_self]
    exact Category.comp_id _
  have hψ := hd.isOrientationPreservingOn ht₀.isReadOn
  have hm : d.trans (t.trans g.toDiffeomorph).symm (E.w m) = n.diagram.basepoint :=
    (t.trans g.toDiffeomorph).toEquiv.symm_apply_eq.2
      (hd.map_point.trans ht₀.isReadOn.map_point.symm)
  have hE : E.d = n.diagram.genus + 1 - 1 := by
    have h1 := E.isOfType.genus_unique ((FloerTheory.AbsoluteGrading.isOfType_surface
      n.diagram).of_homeomorph (t.trans d.symm).toHomeomorph)
    have h2 := E.d_add_one
    omega
  have hQ := isSidedClass_isPairSetting hk hd (P := P)
  have hC := ht₀.isCarriedSystem (hg := hd₀) hne hχ hk hd
  have hu := isGood_ownVertex hψ hk hm hE hχ hC hQ (n := n) n.isAdmissible hs hL' hq₂
  have huN := hu.shrunk hL
  have hQ' := isSidedClass_isPairSetting (E := N.model hc) (m := m) (P := P') hk hd'
  have hR' := hasReferences_isPairSetting (E := N.model hc) (m := m) (P := P') hk hd'
  obtain ⟨ψ', w, hw, hold', hlower', hupper', key⟩ := exists_stabilisation_comp
    (hB := N.bends_bodyPair hc hk hd hd' hK he hβ hP) (hQ' := hQ') (hR' := hR') hψ hk hm hE hχ hC hQ
    n.isAdmissible hp hlong hφ h₀ ⟨hs₂, hc₂⟩ hL hL' huN (hb _ hu huN)
  -- the second reading
  obtain ⟨ht₁, k, hkt, hkP, hact, hke⟩ := ht₀.exists_diffeo_stabilisation hc hd hd' hK he hβ hL hP
    hp ht' hlower hupper hold hne hs₂ hL' hdisc hw.marking.orientation (hw.marking.basepoint m)
    hold' hlower' hupper'
  have hkt' : t'.trans k.toDiffeomorph = ψ'.symm.trans d' := Diffeomorph.ext hkt
  have e₁ : ∀ {t₂} (_ : t'.trans k.toDiffeomorph = t₂) (h₂ : IsDiagramPair s n'.diagram t₂ P'),
      ht'.hom (E := N.model hc) hk hd' v' ≫
        (pairMap (E := N.model hc) hk hd' hkP v' v').hom = h₂.hom (E := N.model hc) hk hd' v' := by
    rintro _ rfl h₂
    exact ht'.hom_comp_pairMap (E := N.model hc) hk hd' hkP h₂ v' v'
  have e₂ := IsPairBend.comp_pairMap_of_actsAs hk hd hd' hK he hβ hL₀ hL hact hke hgP hkP hb hb
  rw [pairMap_of_isTrivial hk hd hg₀, vertexIso_self] at e₂
  replace e₂ := e₂.trans (Category.id_comp b)
  have hψ' : d'.trans (ψ'.symm.trans d').symm = ψ' :=
    Diffeomorph.ext fun x => congrArg ψ' (d'.symm_apply_apply x)
  have e₃ : hw.hom hk ≫ (vertexIso hQ' hR' w v').hom = ht₁.hom (E := N.model hc) hk hd' v' := by
    have h₁ : ∀ {ψ₁} (_ : ψ₁ = ψ') (hw₁ : IsReadVertex n' ψ₁ w), hw₁.hom hk = hw.hom hk := by
      rintro _ rfl _
      rfl
    have h₂ := ht₁.hom_eq (E := N.model hc) hk hd' (w := w) (hψ'.symm ▸ hw) v'
    exact (congrArg (· ≫ (vertexIso hQ' hR' w v').hom) (h₁ hψ' _)).symm.trans h₂
  have e₄ := ht₀.hom_eq hk hd (isReadVertex_ownVertex hψ hk hm hE hχ hC hQ n.isAdmissible) v
  exact comp_eq_comp_of_mono key e₃ (e₄.trans e₀) (e₁ hkt' ht₁) e₂

end FurtherProofs.FloerNaturality

end
