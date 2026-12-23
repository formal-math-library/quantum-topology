/-
Lemmas only: isotopies keep the signed hat groups of diagrams with one basepoint and one class.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.HatGroups
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.Realisation
import Canon.Lemmas.FloerTheory.HFInvariance.Finger.Proofs.GuardedFinger
import Canon.Lemmas.FloerTheory.HFInvariance.Isotopy.Proofs.IsotopicMatched
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.TamedBridge
import Canon.Lemmas.FloerTheory.Invariance.Theta.Proofs.TopCycle
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlaced
import Canon.Lemmas.FloerAnalysis.Flavours.HatLevel
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.FloerAnalysis.Flavours.WeightedCone
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.AdmissibleWeights
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.FlowSide
import Canon.Lemmas.HeegaardFloer.PolynomialHomology.Additive

/-!
# Isotopies keep signed hat groups

Every diagram with one basepoint is placed in a closed three-manifold, the one that it presents.
So the invariance of Floer homology under isotopies, in the flavour hat and with signs, holds for
the diagram itself: when its generators are in one class, and those of the isotopic diagram too,
every coherent system of the second has one on the first with an isomorphic hat group at generic
paths (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Theorem 7.3).

## Main results

* `FloerTheory.exists_stage_diagram_eq`: the manifold of a diagram.
* `FloerTheory.isAdmissibleFor_hat`: admissible diagrams admit the flavour hat.
* `FloerTheory.hasHatPartners_of_isotopic`: the isotopies.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.MOV
  FloerAnalysis.Degeneration
open FloerAnalysis.AnalyticBridge (pointed)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower)
open FarFloer.Based (HasHatPartners hatGroup hatSigned Systems)
open FarFloer.Signs (toBasedDiagram toBasedData restrictPaths isTamedPath_of_isPath)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerTheory

/-- **A diagram with one basepoint is placed** at a side of some closed three-manifold. -/
theorem exists_stage_diagram_eq (D : PointedDiagram) (hk : D.k = 1) :
    ∃ (M : Canon.ClosedOrientedManifold 3) (_ : ConnectedSpace M.carrier) (A : Stage M),
      IsSide A.side ∧ A.diagram = D := by
  have hg : D.genus = D.d := by have := D.genus_add_k_sub_one; omega
  let m : Fin D.k := ⟨0, hk ▸ one_pos⟩
  have hatt : ∀ {a : Fin D.d → Circle → D.Surface}, IsSystem (range D.w ∪ ∅) a →
      IsAttachingFamily a (D.w m) := fun h => ⟨h.isSmoothEmbedding, h.disjoint,
    h.isPreconnected_compl, fun hm => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact disjoint_left.1 (h.disjoint_avoid i) hi (.inl (mem_range_self m))⟩
  have hcross : IsTransversePair D.lower D.upper := fun i j s t e h0 => by
    rcases lt_or_gt_of_ne (D.crosses i j s t e) with h' | h'
    · rw [crossingSign, sign_neg h'] at h0
      simp at h0
    · rw [crossingSign, sign_pos h'] at h0
      simp at h0
  obtain ⟨Y, _, _, _, _, _, _, o, E, ⟨hE, e, he, hel, heu, -⟩, -⟩ :=
    GradingAgreement.exists_realisation (hg ▸ D.isOfType)
      (hatt (isSystem_lower hk fun _ => disjoint_empty _))
      (hatt (isSystem_upper hk fun _ => disjoint_empty _)) hcross (.inl rfl)
  let M : Canon.ClosedOrientedManifold 3 := { carrier := Y, orientation := o.toOther }
  have hd : 0 < E.genus + 1 - 1 := by have := D.d_pos; omega
  let B : Stage M := Stage.ofDiagram (M := M) (D := pointed E hd) rfl E.isDiagram
  have hbounds : ∀ {T : Set Y} {a : Fin D.d → Circle → D.Surface}
      {b : Fin B.diagram.d → Circle → B.diagram.Surface}, B.BoundsIn T b →
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i)) →
      range (fun i => range (e ∘ a i)) = range (range ∘ b) → ∀ i,
        ∃ F : C(Metric.closedBall (0 : ℂ) 1, Y), range F ⊆ T \ ∅ ∧
          ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u →
            F ζ = B.map (e.symm.symm (a i u)) := fun {T a b} h ha hab i => by
    obtain ⟨j, hj⟩ := hab.subset (mem_range_self i)
    obtain ⟨F, hF, hFT, hFe⟩ := h j (B.map ∘ e ∘ a i) (B.placed.isEmbedding.comp
      (e.toHomeomorph.isEmbedding.comp (ha i).isEmbedding))
      (by rw [range_comp]; exact congrArg _ hj.symm)
    exact ⟨⟨F, hF⟩, range_subset_iff.2 fun z => ⟨hFT z, notMem_empty _⟩, hFe⟩
  exact ⟨M, inferInstanceAs (ConnectedSpace Y), ⟨D, hk, B.side, B.isOpen_side, _,
    B.placed.change e.symm (fun x _ => BP.det_mfderiv_symm_pos e (fun y => by simpa using he y) x)
      (hbounds B.boundsIn_lower D.lower_isSmoothEmbedding hel)
      (hbounds B.boundsIn_upper D.upper_isSmoothEmbedding heu)⟩,
    SpinClass.isSide_interior_of_diagram E.isDiagram, rfl⟩

variable {M : Canon.ClosedOrientedManifold 3}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}

/-- A stage with an admissible diagram admits the flavour hat for every structure. -/
theorem isAdmissibleFor_hat {A : Stage M} (hA : IsSide A.side) (ha : A.diagram.IsAdmissible) :
    A.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) .hat s := by
  refine ⟨hA, fun h => absurd h (show (-1 : ℤ) ≠ 0 by norm_num), fun _ m => ?_⟩
  have hs : Subsingleton (Fin A.diagram.k) := by rw [A.k_eq_one]; infer_instance
  refine SpinAdmissible.isWeaklyAdmissible_of_isAdmissibleDiagram ?_ s
  have key := (Manifold3.isAdmissibleDiagram_image_iff A.placed.isEmbedding (S := univ)
    (b := range A.diagram.w) (α := A.diagram.lower) (β := A.diagram.upper)).2 ha
  rwa [image_univ, A.placed.range_eq, A.isOpen_side.frontier_eq,
    show range A.diagram.w = {A.diagram.w m} from Subset.antisymm
      (range_subset_iff.2 fun m' => congrArg A.diagram.w (hs.elim m' m))
      (singleton_subset_iff.2 (mem_range_self _)), image_singleton] at key

/-- Without generators there is no homology. -/
theorem subsingleton_levelHomology {R G : Type} [CommRing R] [IsEmpty G] (c : G → G → ℤ → R)
    (L : Set ℤ) : Subsingleton (levelHomology c L) := by
  refine ⟨fun v w => ?_⟩
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  exact congrArg _ (Subtype.ext (Subsingleton.elim (α := G × L →₀ R) v w))

open FlavourLevels in
/-- On the level of hat `U` commutes with the differential. -/
private theorem commute_lowerLevel_hat {G : Type} [Finite G] {c : G → G → ℤ → ℤ}
    (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel ℤ G Flavour.hat.levels) (levelDifferential c Flavour.hat.levels) := by
  refine LinearMap.ext fun v => ?_
  change lowerLevel ℤ G Flavour.hat.levels (levelDifferential c Flavour.hat.levels v) =
    levelDifferential c Flavour.hat.levels (lowerLevel ℤ G Flavour.hat.levels v)
  exact lowerLevel_levelMap Flavour.hat (isSummable_hat_plus hneg).1 hneg v

/-- **The hat homology** of coefficients is, as a group, that of their part of multiplicity zero. -/
theorem nonempty_addEquiv_levelHomology_hat {G : Type} [Finite G] {c : G → G → ℤ → ℤ}
    {d : (G →₀ ℤ) →ₗ[ℤ] (G →₀ ℤ)} (hd : ∀ x y, d (Finsupp.single x 1) y = c x y 0) :
    Nonempty ((↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≃+
      levelHomology c Flavour.hat.levels) := by
  let c' : G → G → ℤ → ℤ := fun x y n => if n = 0 then c x y 0 else 0
  have hneg : ∀ x y n, n < 0 → c' x y n = 0 := fun x y n hn => if_neg hn.ne
  let E := FlavourLevels.hatLevelEquiv ℤ (Equiv.refl G)
  have hE : ∀ v, levelDifferential c' Flavour.hat.levels (E v) = E (d v) :=
    FlavourLevels.levelMap_hatLevelEquiv hneg (Equiv.refl G) (Equiv.refl G) (f := d)
      fun x y => (hd x y).trans (if_pos rfl).symm
  obtain ⟨u⟩ := FarFloer.Signs.nonempty_linearEquiv_of_bijective_homology (d := d)
    (d' := levelDifferential c' Flavour.hat.levels) (f := E.toLinearMap)
    (LinearMap.ext fun v => (hE v).symm)
    (fun a _ ⟨w, hw⟩ => ⟨E.symm w, E.injective (by rw [← hE, E.apply_symm_apply]; exact hw)⟩)
    fun b hb => ⟨E.symm b, E.injective (by rw [← hE, E.apply_symm_apply, hb, map_zero]), 0, by simp⟩
  obtain ⟨w⟩ := PolynomialHomology.nonempty_addEquiv (commute_lowerLevel_hat hneg)
  rw [levelHomology, show levelDifferential c Flavour.hat.levels = levelDifferential c' _ from
    FlavourLevels.levelMap_hat_congr fun x y => (if_pos rfl).symm]
  exact ⟨u.toAddEquiv.trans w⟩

/-- The signed hat group of a system is the hat homology of the counts of a system for all tamed
paths with its signs. -/
theorem nonempty_hatGroup_addEquiv {P : PointedDiagram} (hk : P.k = 1) (m : Fin P.k)
    {A : AnalyticData P} (o : Systems (toBasedData A)) {õ : TamedOrientations P}
    (h : ∀ ⦃x y : P.Generator⦄ (φ : Cls P.lower P.upper x y)
      (J : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d))
      (r : StripRep P.d (SymmetricProductSpace P.Surface P.d)) (b : StripBorder P.d),
      A.IsPath J → r.IsOver φ →
      b.IsFraming (r.operator J) (stripSections P.d) (stripTargets P.d) (stripForms P.d) →
        õ.sign φ J r b = CoherentOrientation.sign o φ J r b)
    {J : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d)}
    (hJ : A.IsPath J) (hfin : ∀ x y : P.Generator,
      Finite (DiscLevels.LevelDisc P.lower P.upper (P.w m) J x y 0)) :
    Nonempty (hatGroup o J ≃+
      levelHomology (tamedCount õ m J (univ : Set P.Generator)) Flavour.hat.levels) := by
  have := P.finite_generator
  have : Subsingleton (Fin P.k) := by rw [hk]; infer_instance
  refine nonempty_addEquiv_levelHomology_hat (d := hatSigned o J) fun x y => ?_
  have := hfin x.1 y.1
  rw [FarFloer.Based.hatSigned_single_apply]
  refine (Theta.weightCount_zero_eq_signedCount (A := A) o m x.1 y.1).symm.trans
    (finsum_congr fun t => ?_)
  exact (FarFloer.Signs.diskSign_eq_of_sign_eq (o := õ) (o' := o) (isTamedPath_of_isPath hJ) hJ
    (fun r b hr hb => (h _ _ r b hJ hr hb).symm) _)

/-- At generic paths each multiplicity has finitely many discs between any two generators of an
admissible diagram with one basepoint. -/
theorem holdsForGenericPath_finite_levelDisc {P : PointedDiagram} (hk : P.k = 1)
    (hP : P.IsAdmissible) (m : Fin P.k) (A : AnalyticData P) :
    A.HoldsForGenericPath fun J => A.IsPath J ∧
      ∀ x y : P.Generator, Finite (DiscLevels.LevelDisc P.lower P.upper (P.w m) J x y 0) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  obtain ⟨U, hU, hd, h⟩ := A.holdsForGenericPath_isMinusRegular (p := 3) (by norm_num)
    ENNReal.ofNat_ne_top
  exact ⟨U, hU, hd, fun J hJ => ⟨(h J hJ).1, fun x y => A.finite_levelDisc (by norm_num)
    ENNReal.ofNat_ne_top (h J hJ).1 (h J hJ).2 hk m hw
    (FlavourLevels.hasDomainAntichain_of_isAdmissible hP univ) (mem_univ x) (mem_univ y) 0⟩⟩

variable [ConnectedSpace M.carrier] {A B : Stage M}

/-- **Matched stages with one class of generators each have the same hat groups.** -/
theorem hasHatPartners_of_stageMatched (hA : IsSide A.side) (hB : IsSide B.side)
    (haA : A.diagram.IsAdmissible) (haB : B.diagram.IsAdmissible)
    (h : ∀ s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier, StageMatched .hat s A B)
    {θ : A.diagram.Generator}
    (hθ : ∀ y : A.diagram.Generator, Nonempty (Cls A.diagram.lower A.diagram.upper θ y))
    {η : B.diagram.Generator}
    (hη : ∀ y : B.diagram.Generator, Nonempty (Cls B.diagram.lower B.diagram.upper η y)) :
    HasHatPartners (toBasedDiagram B.diagram) (toBasedDiagram A.diagram) := by
  intro ΔB ΔA oA
  obtain ⟨δA, rfl⟩ : ∃ δ : AnalyticData A.diagram, toBasedData δ = ΔA :=
    ⟨{ ΔA with }, rfl⟩
  obtain ⟨δB, rfl⟩ : ∃ δ : AnalyticData B.diagram, toBasedData δ = ΔB :=
    ⟨{ ΔB with }, rfl⟩
  let mA : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  let mB : Fin B.diagram.k := Fin.cast B.k_eq_one.symm 0
  -- each stage has its generators in one structure
  have hall : ∀ {C : Stage M} (_ : IsSide C.side) {x : C.diagram.Generator}
      (_ : ∀ y, Nonempty (Cls C.diagram.lower C.diagram.upper x y))
      {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}, (C.spinSet s).Nonempty →
      C.spinSet s = univ := fun {C} hC {x} hx {s} ⟨y, hy⟩ => eq_univ_of_forall fun z =>
    (Stage.isClassClosed_spinSet hC s x z (hx z)).1
      ((Stage.isClassClosed_spinSet hC s x y (hx y)).2 hy)
  obtain ⟨s, hs, hsu⟩ := Stage.existsUnique_mem_spinSet hA θ
  obtain ⟨t, ht, -⟩ := Stage.existsUnique_mem_spinSet hB η
  obtain ⟨õ, hõ⟩ := exists_tamedExtension (A := δA) oA
  have hand : ∀ {D : PointedDiagram} {Δ : AnalyticData D} {P Q}, Δ.HoldsForGenericPath P →
      Δ.HoldsForGenericPath Q → Δ.HoldsForGenericPath fun J => P J ∧ Q J := by
    intro D Δ P Q hP hQ
    obtain ⟨U, hU, hd, h⟩ := Δ.toNearlySymmetricData.holdsForGenericPath_forall (ι := Bool)
      (P := fun b => cond b P Q) (Bool.forall_bool.2 ⟨hQ, hP⟩)
    exact ⟨U, hU, hd, fun J hJ => ⟨h J hJ true, h J hJ false⟩⟩
  -- a system of the other stage with the same homology
  obtain ⟨õ', G, G', hG, hG', e⟩ : ∃ (õ' : TamedOrientations B.diagram) (G G' : _),
      δA.HoldsForGenericPath G ∧ δB.HoldsForGenericPath G' ∧ ∀ J J', G J → G' J' →
        Nonempty (levelHomology (tamedCount õ mA J (univ : Set A.diagram.Generator))
          Flavour.hat.levels ≃+
            levelHomology (tamedCount õ' mB J' (univ : Set B.diagram.Generator))
              Flavour.hat.levels) := by
    obtain ⟨⟨μ, -, hμ⟩, -, -⟩ := h s
    obtain ⟨G, G', hG, hG', e⟩ := hμ δA δB
    have hsA := hall hA hθ ⟨θ, hs⟩
    rcases (B.spinSet s).eq_empty_or_nonempty with h0 | hne
    · have hA0 : A.spinSet t = ∅ := by
        by_contra hne
        have ht' := hall hA hθ (nonempty_iff_ne_empty.2 hne)
        obtain rfl := hsu t (ht'.ge (mem_univ θ))
        rw [h0] at ht
        exact ht
      obtain ⟨-, ⟨ν, -, hν⟩, -⟩ := h t
      obtain ⟨K', K, hK', hK, e'⟩ := hν δB δA
      have htB := hall hB hη ⟨η, ht⟩
      refine ⟨μ õ, _, _, hand hG hK, hand hG' hK', fun J J' ⟨hJ, hJK⟩ ⟨hJ', hJK'⟩ => ?_⟩
      obtain ⟨u⟩ : Nonempty (levelHomology (tamedCount õ mA J (A.spinSet s)) _ ≃ₗ[_]
        levelHomology (tamedCount (μ õ) mB J' (B.spinSet s)) _) := e J J' hJ hJ' mA mB õ
      obtain ⟨v⟩ : Nonempty (levelHomology (tamedCount (μ õ) mB J' (B.spinSet t)) _ ≃ₗ[_]
        levelHomology (tamedCount (ν (μ õ)) mA J (A.spinSet t)) _) :=
          e' J' J hJK' hJK mB mA (μ õ)
      have : IsEmpty (B.spinSet s) := isEmpty_coe_sort.2 h0
      have : IsEmpty (A.spinSet t) := isEmpty_coe_sort.2 hA0
      have hu := subsingleton_levelHomology (tamedCount (μ õ) mB J' (B.spinSet s))
        Flavour.hat.levels
      have hv := subsingleton_levelHomology (tamedCount (ν (μ õ)) mA J (A.spinSet t))
        Flavour.hat.levels
      have hu' := u.injective.subsingleton
      have hv' := v.injective.subsingleton
      rw [hsA] at hu'
      rw [htB] at hv'
      exact ⟨{ toFun := 0, invFun := 0, left_inv := fun _ => Subsingleton.elim _ _,
               right_inv := fun _ => Subsingleton.elim _ _, map_add' := fun _ _ => by simp }⟩
    · refine ⟨μ õ, G, G', hG, hG', fun J J' hJ hJ' => ?_⟩
      have u : Nonempty (levelHomology (tamedCount õ mA J (A.spinSet s)) Flavour.hat.levels ≃+
          levelHomology (tamedCount (μ õ) mB J' (B.spinSet s)) Flavour.hat.levels) :=
        ⟨(e J J' hJ hJ' mA mB õ).some.toAddEquiv⟩
      rwa [hsA, hall hB hη hne] at u
  have hT : {J | (toBasedData δB).IsPath J} ⊆ {J | FloerAnalysis.Orientation.IsTamedPath
      (torus (range ∘ B.diagram.lower)) (torus (range ∘ B.diagram.upper)) J} :=
    fun _ hJ => isTamedPath_of_isPath (A := δB) hJ
  refine ⟨restrictPaths õ' hT, ?_⟩
  have hrA := hand hG (holdsForGenericPath_finite_levelDisc A.k_eq_one haA mA δA)
  have hrB := hand hG' (holdsForGenericPath_finite_levelDisc B.k_eq_one haB mB δB)
  obtain ⟨U, hU, hUd, hrA⟩ := hrA
  obtain ⟨V, hV, hVd, hrB⟩ := hrB
  refine ⟨U, hU, hUd, fun J hJ => ⟨V, hV, hVd, fun J' hJ' => ?_⟩⟩
  obtain ⟨hJG, hJp, hJf⟩ := hrA J hJ
  obtain ⟨hJG', hJp', hJf'⟩ := hrB J' hJ'
  obtain ⟨u⟩ := nonempty_hatGroup_addEquiv A.k_eq_one mA (A := δA) oA hõ hJp hJf
  obtain ⟨v⟩ := nonempty_hatGroup_addEquiv B.k_eq_one mB (A := δB) (restrictPaths õ' hT)
    (õ := õ') (fun _ _ _ _ _ _ _ _ _ => rfl) hJp' hJf'
  obtain ⟨w⟩ := e J.1 J'.1 hJG hJG'
  exact ⟨u.trans (w.trans v.symm)⟩

omit [ConnectedSpace M.carrier] in
/-- **Isotopies keep the hat groups** of an admissible diagram with one basepoint and one class of
generators, when the moved diagram is such a diagram too. -/
theorem hasHatPartners_of_isotopic {P : PointedDiagram} (hk : P.k = 1) (hP : P.IsAdmissible)
    {c : Fin P.d → Circle → P.Surface} (hc : IsDiagramFamily P c) (hx : Crosses P.lower c)
    (hQ : (withCircles (isDiagramFamily_lower P) hc hx).IsAdmissible)
    (hi : IsSmoothCircleIsotopy (range P.w) P.upper c)
    (hθ : ∃ θ : P.Generator, ∀ y : P.Generator, Nonempty (Cls P.lower P.upper θ y))
    (hη : ∃ η : (withCircles (isDiagramFamily_lower P) hc hx).Generator,
      ∀ y : (withCircles (isDiagramFamily_lower P) hc hx).Generator,
        Nonempty (Cls P.lower c η y)) :
    HasHatPartners (toBasedDiagram P)
      (toBasedDiagram (withCircles (isDiagramFamily_lower P) hc hx)) := by
  obtain ⟨M, _, A, hA, rfl⟩ := exists_stage_diagram_eq P hk
  obtain ⟨θ, hθ⟩ := hθ
  obtain ⟨η, hη⟩ := hη
  have g := A.isSystemPair_self
  have g' : A.IsSystemPair A.diagram.lower c :=
    { card_eq := rfl
      lower := g.lower
      upper := ⟨hc.isSmoothEmbedding, hc.disjoint, fun i => disjoint_left.2 fun p hp ⟨m, hm⟩ =>
        hc.w_notMem m (mem_iUnion.2 ⟨i, hm ▸ hp⟩), isPreconnected_of_component hk hc.component⟩
      crosses := hx
      lower_bounds := g.lower_bounds
      upper_bounds := g.upper_bounds.of_isotopy (fun x _ => (A.map_mem x).2) hi }
  have hconst : IsSmoothCircleIsotopy (range A.diagram.w) A.diagram.lower A.diagram.lower :=
    ⟨fun i q => A.diagram.lower i q.2, fun i =>
      (A.diagram.lower_isSmoothEmbedding i).contMDiff.comp contMDiff_snd, rfl, rfl, fun _ _ =>
        ⟨fun i => ⟨A.diagram.lower_isSmoothEmbedding i, g.lower.disjoint_avoid i⟩,
          A.diagram.lower_disjoint⟩⟩
  exact hasHatPartners_of_stageMatched (A := g'.stage) (B := g.stage) hA hA hQ hP
    (fun s => (stageMatched_of_isotopic_of_guardedFingers
      (fun _ hC => isGuardedFingerInvariant_stageMatched hC) A _ _ _ _ g g'
      (isAdmissibleFor_hat hA hP) (isAdmissibleFor_hat hA hQ) hconst hi).symm) hη hθ

end FloerTheory

end
