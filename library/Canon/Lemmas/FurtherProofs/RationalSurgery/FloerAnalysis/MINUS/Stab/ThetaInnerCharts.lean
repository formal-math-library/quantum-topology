/-
The two sides of the map to the split model of a long neck at the inner tuples, in parameters.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckPairChart
import Canon.Lemmas.FloerAnalysis.Stab.BlockChart
import Canon.Lemmas.Manifold.RealDerivativeProd
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.InnerChart
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.ThetaOuter

/-!
# The inner tuples in parameters

An inner tuple with a point of the torus near the cross is given by the tuple of the others, a
value `ζ` of the coordinate and that point.  In the model the others stay and the pair `(ζ, e)` is
read by the chart of the pairs as two points inside the unit circle.

## Main results

* `FloerAnalysis.Stab.exists_sumInnerChart`: the side of the disjoint union.
* `FloerAnalysis.Stab.IsShrunkCoordinate.exists_modelInnerChart`: the side of the model.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery
open PairBlend

/-- A sum in the torus only sees the points that are not sent to the centre. -/
theorem torusSum_eq_of_points {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {a b : ℕ}
    {π : S → AngleTorus} {π' : T → AngleTorus} {y : SymmetricProductSpace S a}
    {P : SymmetricProductSpace T b} {R Q : Multiset S} (hy : points y = R + Q)
    (hR : ∀ z ∈ R, π z = torusCenter) (hQ : Q.map π = (points P).map π') :
    torusSum π y = torusSum π' P := by
  have key : ∀ g : AngleTorus → Circle, g torusCenter = 1 →
      ((points y).map fun p => g (π p)).prod = ((points P).map fun p => g (π' p)).prod := by
    intro g hg
    have h2 := congrArg (Multiset.map g) hQ
    rw [Multiset.map_map, Multiset.map_map] at h2
    rw [hy, Multiset.map_add, Multiset.prod_add, Multiset.prod_eq_one fun w hw => ?_, one_mul]
    · exact congrArg Multiset.prod h2
    · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hw
      rw [hR z hz, hg]
  rw [torusSum, torusSum, key (fun e => e.1 / torusCenter.1) (div_self' _),
    key (fun e => e.2 / torusCenter.2) (div_self' _)]

/-- A sum in the torus with one point off the centre is that point. -/
theorem torusSum_eq_self {S : Type*} [TopologicalSpace S] {a : ℕ} {π : S → AngleTorus}
    {y : SymmetricProductSpace S a} {R : Multiset S} {z : S} (hy : points y = z ::ₘ R)
    (hR : ∀ w ∈ R, π w = torusCenter) : torusSum π y = π z := by
  have hp : points (SymmetricProductSpace.mk ![z] : SymmetricProductSpace S 1) = {z} := by
    simp [points_mk, List.ofFn_succ]
  rw [torusSum_eq_of_points (π' := π) (P := SymmetricProductSpace.mk ![z]) (R := R) (Q := {z})
    (by rw [hy, add_comm, Multiset.singleton_add]) hR (by rw [hp]),
    torusSum_eq_of_forall_eq (k := 0) fun j hj => absurd (Subsingleton.elim j 0) hj]
  rfl

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {c₀ : BoundaryCoordinates X 1} {m : ℕ} {O : Set (SymmetricProductSpace X (m + 1))}

/-- The others of the tuples of `O` with a point at the centre. -/
def othersTuples (c₀ : BoundaryCoordinates X 1) (O : Set (SymmetricProductSpace X (m + 1))) :
    Set (SymmetricProductSpace X m) :=
  (fun x => appendPoint (x, c₀.point 0)) ⁻¹' O

omit [RiemannSurface X] [Nonempty X] in
/-- They form an open set. -/
theorem isOpen_othersTuples (hO : IsOpen O) : IsOpen (othersTuples c₀ O) :=
  hO.preimage (continuous_appendPoint.comp (continuous_id.prodMk continuous_const))

variable (hsplit : ∀ x ∈ O, ∃ (b : X) (x₃ : SymmetricProductSpace X m),
  points x = b ::ₘ points x₃ ∧ (b ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 b‖ < 1) ∧
    ∀ a ∈ points x₃, a ∈ farSide c₀)

include hsplit

omit [RiemannSurface X] [Nonempty X] in
/-- They lie on the far side. -/
theorem mem_farSide_of_mem_othersTuples {x : SymmetricProductSpace X m}
    (hx : x ∈ othersTuples c₀ O) : ∀ a ∈ points x, a ∈ farSide c₀ :=
  (far_of_cons_center hsplit hx (points_appendPoint _)).2

/-- **The inner tuples of the disjoint union in parameters.** -/
theorem exists_sumInnerChart (ht : (c₀.coord 0).target = ball 0 4) (hO : IsOpen O) :
    ∃ G : OpenPartialHomeomorph (SymmetricProductSpace X m × (ℂ × AngleTorus))
        (SymmetricProductSpace (X ⊕ AngleTorus) (m + 1 + 1)),
      G.source = othersTuples c₀ O ×ˢ (ball (0 : ℂ) 1 ×ˢ crossNbhd 1) ∧
      (∀ q, G q = sumTuple (appendPoint (q.1, (c₀.coord 0).symm q.2.1)) q.2.2) ∧
      G.target = (fun p : SymmetricProductSpace X (m + 1) × AngleTorus => sumTuple p.1 p.2) ''
        (innerTuples c₀ O ×ˢ crossNbhd 1) ∧
      ContMDiffOn (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) ∞ G G.source ∧
      ContMDiffOn 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) (zoneModel m) ∞ G.symm G.target ∧
      (∀ q ∈ G.source, ∀ v : (Fin m → ℂ) × (ℂ × ℂ),
        mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) G q
            (Complex.I • v : (Fin m → ℂ) × (ℂ × ℂ)) =
          Complex.I • (show Fin (m + 1 + 1) → ℂ from
            mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) G q v)) ∧
      ∀ (J : ℝ → ∀ x : SymmetricProductSpace X (m + 1),
          TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x) (s : ℝ),
        (∀ x, Scaling.scaleToI 1 (Scaling.modelMap (J s x)) = J s x) →
        (∀ x, (∃ a ∈ points x, a ∈ (c₀.coord 0).source) →
          ∀ v : Fin (m + 1) → ℂ, J s x v = Complex.I • v) →
        ∀ y ∈ G.target, ∀ u : Fin (m + 1 + 1) → ℂ, sumPath J s y u = Complex.I • u := by
  obtain ⟨hf, hf'⟩ := contMDiffOn_sumOld X
  obtain ⟨hn, hn'⟩ := contMDiffOn_sumNew X
  set φ := (c₀.coord 0).trans (OpenPartialHomeomorph.ofSet (ball (0 : ℂ) 1) isOpen_ball) with hφ
  have hU : IsOpen (farSide c₀) := isOpen_interior
  have hUφ : Disjoint (OpenPartialHomeomorph.ofSet (farSide c₀) hU).target φ.source :=
    disjoint_left.2 fun a ha ⟨has, har⟩ => by
      have h1 : c₀.coord 0 a ∈ ball (0 : ℂ) 1 := har
      have h2 : 3 < ‖c₀.coord 0 a‖ := norm_coord_of_mem_farSide ha has
      linarith [mem_ball_zero_iff.1 h1]
  have hφt : φ.target = ball (0 : ℂ) 1 := by
    rw [hφ, OpenPartialHomeomorph.trans_target]
    simp [ht, OpenPartialHomeomorph.ofSet_symm, ball_subset_ball (by norm_num : (1 : ℝ) ≤ 4)]
  have hφc : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω φ φ.source ∧ ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω φ.symm φ.target :=
    ⟨(contMDiffOn_of_mem_maximalAtlas (c₀.coord_mem 0)).mono inter_subset_left,
      (contMDiffOn_symm_of_mem_maximalAtlas (c₀.coord_mem 0)).mono fun z hz => hz.2⟩
  set Z := zoneChart (d := m) (sumOld X) (isOpen_range_sumInr X) (disjoint_sumOld X) φ hU hUφ
    (sumNew X) with hZ
  have hΩ : IsOpen (othersTuples c₀ O ×ˢ (ball (0 : ℂ) 1 ×ˢ crossNbhd 1)) :=
    (isOpen_othersTuples hO).prod (isOpen_ball.prod (isOpen_crossNbhd 1))
  set G := Z.restrOpen _ hΩ with hG
  have hsrc : G.source = othersTuples c₀ O ×ˢ (ball (0 : ℂ) 1 ×ˢ crossNbhd 1) := by
    rw [hG, OpenPartialHomeomorph.restrOpen_source, inter_eq_right]
    exact fun q hq => (mem_zoneChart_source _ _ _ _ _ _ _).2
      ⟨fun a ha => ⟨mem_farSide_of_mem_othersTuples hsplit hq.1 a ha, mem_sumOld_source a⟩,
        hφt ▸ hq.2.1, mem_sumOld_source _, (sumNew_spec X).2.1 ▸ mem_univ _, _, rfl⟩
  have hval : ∀ q, G q = sumTuple (appendPoint (q.1, (c₀.coord 0).symm q.2.1)) q.2.2 := fun q => by
    refine SymmetricProductSpace.ext ?_
    show points (Z q) = _
    rw [hZ, points_zoneChart, sumTuple, points_gluePoint, points_appendPoint, Multiset.map_cons]
    rfl
  have himage : G.target = (fun p : SymmetricProductSpace X (m + 1) × AngleTorus =>
      sumTuple p.1 p.2) '' (innerTuples c₀ O ×ˢ crossNbhd 1) := by
    rw [← G.image_source_eq_target, hsrc]
    ext y
    constructor
    · rintro ⟨q, ⟨hq₁, hq₂, hq₃⟩, rfl⟩
      have hqt : q.2.1 ∈ (c₀.coord 0).target :=
        ht ▸ ball_subset_ball (by norm_num) hq₂
      exact ⟨(_, q.2.2), ⟨mem_innerTuples hsplit ⟨(c₀.coord 0).map_target hqt,
        by rw [(c₀.coord 0).right_inv hqt]; exact mem_ball_zero_iff.1 hq₂⟩
        (points_appendPoint _) hq₁ (points_appendPoint _), hq₃⟩, (hval q).symm⟩
    · rintro ⟨⟨x, e⟩, ⟨hx, he⟩, rfl⟩
      obtain ⟨b, x₃, hb, hp, -, hcol⟩ := exists_others hsplit hx
      have h0 : appendPoint (x₃, c₀.point 0) = SymmetricProductSpace.map (collapseDisc c₀ 1) x :=
        SymmetricProductSpace.ext ((points_appendPoint _).trans hcol.symm)
      refine ⟨(x₃, (c₀.coord 0 b, e)), ⟨?_, mem_ball_zero_iff.2 hb.2, he⟩, ?_⟩
      · show appendPoint (x₃, c₀.point 0) ∈ O
        rw [h0]
        exact hx.2
      · rw [hval]
        refine congrArg (fun z => sumTuple z e) (SymmetricProductSpace.ext ?_)
        rw [points_appendPoint, hp, (c₀.coord 0).left_inv hb.1]
  have hmemZ : ∀ q ∈ G.source, q ∈ Z.source := fun q hq => hq.1
  refine ⟨G, hsrc, hval, himage, ?_, ?_, fun q hq v => ?_, fun J s hJ hJI y hy u => ?_⟩
  · exact (contMDiffOn_zoneChart _ _ _ _ _ _ _ hf hf' hφc.2 hn).mono hmemZ
  · exact (contMDiffOn_zoneChart_symm _ _ _ _ _ _ _ hf hf' hφc.1 hn').mono fun y hy => hy.1
  · exact zoneDeriv_smul_I _ _ _ _ _ _ _ hf hf' hφc.2 hn (hmemZ q hq) v
  · rw [himage] at hy
    obtain ⟨⟨x, e⟩, ⟨hx, -⟩, rfl⟩ := hy
    refine splitPath_apply_of_eq (χ := fun _ => (1 : ℝ)) (J := J) (sumOld X)
      (isOpen_range_sumInr X) (disjoint_sumOld X) hf hf' (fun _ => ?_) u
    set Zs := splitChart (d := m + 1) (sumOld X) (isOpen_range_sumInr X) (disjoint_sumOld X)
    have hmem : (x, Sum.inr e) ∈ Zs.source :=
      (mem_splitChart_source _ _ _).2 ⟨fun a _ => mem_sumOld_source a, e, rfl⟩
    rw [show Zs.symm (sumTuple x e) = (x, Sum.inr e) from Zs.left_inv hmem, hJ]
    obtain ⟨b, x₃, hb, hp, -⟩ := exists_others hsplit hx
    exact ContinuousLinearMap.ext fun w =>
      hJI x ⟨b, hp ▸ Multiset.mem_cons_self _ _, hb.1⟩ w

variable {c : BoundaryCoordinates X 1} {B ε M r l : ℝ} {β : ℂ → ℝ}

omit hsplit in
open Classical in
/-- The inner tuples of the model, read by their collapse and their sum in the torus. -/
def innerTargets (c c₀ : BoundaryCoordinates X 1) (l : ℝ) (β : ℂ → ℝ) {d : ℕ}
    (O : Set (SymmetricProductSpace X d)) : Set (SymmetricProductSpace (ModelSurface c) (d + 1)) :=
  {y | (points y).countP (· ∈ innerSide c c₀ 1) = 2 ∧
    SymmetricProductSpace.map (oldRetract c c₀ 1) y ∈
      (fun x => appendPoint (x, c₀.point 0)) '' O ∧
    torusSum (pinchMap c (neckFunction c₀ β l)) y ∈ crossNbhd 1}

/-- **The inner tuples of the model in parameters.** -/
theorem IsShrunkCoordinate.exists_modelInnerChart (hc : IsShrunkCoordinate c c₀ l)
    (h : IsPairScale B ε M (l / 4) r β) (hlr : 4 * l ≤ r) (hl : 8 * l ≤ 1) (hO : IsOpen O) :
    ∃ (e₂ : OpenPartialHomeomorph (SymmetricProductSpace AngleTorus (1 + 1)) (ℂ × AngleTorus))
      (E : OpenPartialHomeomorph AngleTorus (ModelSurface c))
      (H : OpenPartialHomeomorph (SymmetricProductSpace X m × (ℂ × AngleTorus))
        (SymmetricProductSpace (ModelSurface c) (m + 1 + 1))),
      IsPairChart (l / 4) r β (crossNbhd 1) e₂ ∧
      (∀ ζ : ℂ, l < ‖ζ‖ → ‖ζ‖ < 1 →
        E (centredProj (((l / 4 : ℝ) : ℂ) / ζ)) = oldMap c ((c₀.coord 0).symm ζ)) ∧
      (∀ y ∈ E.source, E y ∈ innerSide c c₀ 1) ∧ E.source = {y | l / 4 < ‖centredLift y‖} ∧
      EqOn E (newMap c) (newMap c).source ∧
      H.source = othersTuples c₀ O ×ˢ (ball (0 : ℂ) 1 ×ˢ crossNbhd 1) ∧
      (∀ q, points (H q) =
        (points q.1).map (oldMap c) + (points (e₂.symm q.2)).map E) ∧
      H.target = innerTargets c c₀ l β O ∧
      ContMDiffOn (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) ∞ H H.source ∧
      ContMDiffOn 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) (zoneModel m) ∞ H.symm H.target ∧
      ∀ q ∈ H.source, ¬ HasBandPoint (l / 4) r (e₂.symm q.2) →
        ∀ v : (Fin m → ℂ) × (ℂ × ℂ),
          mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) H q
              (Complex.I • v : (Fin m → ℂ) × (ℂ × ℂ)) =
            Complex.I • (show Fin (m + 1 + 1) → ℂ from
              mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) H q v) := by
  obtain ⟨e₂, he₂⟩ := exists_isPairChart h (isOpen_crossNbhd 1)
    fun y hy => centredLift_mem_offLattice_crossNbhd hy
  obtain ⟨E, hEs, hEt, hE, hE', hEn, hEd⟩ := hc.exists_innerChart hl
  have hU : IsOpen (farSide c₀) := isOpen_interior
  set f := (oldMap c).restrOpen (farSide c₀) hU with hf
  have hfc : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source ∧ ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target :=
    ⟨(contMDiffOn_oldMap c).1.mono inter_subset_left, (contMDiffOn_oldMap c).2.mono
      inter_subset_left⟩
  have hfarS : ∀ a ∈ farSide c₀, a ∈ (oldMap c).source := fun a ha =>
    hc.mem_oldMap_source fun h' => by
      linarith [norm_coord_of_mem_farSide ha h'.1, h'.2, hc.le_one]
  have hfarI : ∀ a ∈ farSide c₀, oldMap c a ∉ innerSide c c₀ 1 := fun a ha hi =>
    (collapseDisc_of_mem_farSide ha).1
      ((hc.oldMap_mem_innerSide_iff (by linarith) (hfarS a ha)).1 hi)
  have hdI : Disjoint f.target (innerSide c c₀ 1) := disjoint_left.2 fun z hz hzi => by
    obtain ⟨a, ha, rfl⟩ : ∃ a ∈ f.source, f a = z := ⟨_, f.map_target hz, f.right_inv hz⟩
    exact hfarI a ha.2 hzi
  set Bl := blockChart (a := m) (b := 1 + 1) f.open_target (isOpen_innerSide c c₀ 1) hdI with hBl
  set K := ((mapPoints m f).prod (mapPoints (1 + 1) E)).trans Bl with hK
  set L := (OpenPartialHomeomorph.refl (SymmetricProductSpace X m)).prod e₂.symm with hL
  have hΩ : IsOpen (othersTuples c₀ O ×ˢ (ball (0 : ℂ) 1 ×ˢ crossNbhd 1)) :=
    (isOpen_othersTuples hO).prod (isOpen_ball.prod (isOpen_crossNbhd 1))
  let H : OpenPartialHomeomorph (SymmetricProductSpace X m × (ℂ × AngleTorus))
      (SymmetricProductSpace (ModelSurface c) (m + 1 + 1)) := (L.trans K).restrOpen _ hΩ
  have hPs : ∀ P ∈ e₂.source, ∀ y ∈ points P, y ∈ E.source := fun P hP y hy => by
    rw [he₂.source_eq] at hP
    rw [hEs]
    exact hP.1 y hy
  have hKmem : ∀ p : SymmetricProductSpace X m × SymmetricProductSpace AngleTorus (1 + 1),
      (∀ a ∈ points p.1, a ∈ farSide c₀) → p.2 ∈ e₂.source → p ∈ K.source := by
    intro p hx hP
    have hx' : p.1 ∈ (mapPoints m f).source := fun a ha => ⟨hfarS a (hx a ha), hx a ha⟩
    refine ⟨⟨hx', hPs p.2 hP⟩, (mem_blockChart_source f.open_target (isOpen_innerSide c c₀ 1) hdI).2
      ⟨(mapPoints m f).map_source hx', fun z hz => ?_⟩⟩
    exact hEt ▸ (mapPoints (1 + 1) E).map_source (hPs p.2 hP) z hz
  have hsrc : H.source = othersTuples c₀ O ×ˢ (ball (0 : ℂ) 1 ×ˢ crossNbhd 1) := by
    show (L.trans K).source ∩ _ = _
    rw [inter_eq_right]
    intro q hq
    have hq2 : q.2 ∈ e₂.target := he₂.target_eq ▸ hq.2
    exact ⟨⟨mem_univ _, hq2⟩, hKmem (q.1, e₂.symm q.2)
      (mem_farSide_of_mem_othersTuples hsplit hq.1) (e₂.map_target hq2)⟩
  have hval : ∀ q, H q = appendTuple (SymmetricProductSpace.map f q.1,
      SymmetricProductSpace.map E (e₂.symm q.2)) := fun _ => rfl
  have hpts : ∀ q, points (H q) =
      (points q.1).map (oldMap c) + (points (e₂.symm q.2)).map E := fun q => by
    rw [hval]
    exact (points_appendTuple _).trans (by rw [points_map, points_map]; rfl)
  have hctr : ∀ a ∈ farSide c₀, pinchMap c (neckFunction c₀ β l) (oldMap c a) = torusCenter :=
    fun a ha => hc.pinchMap_eq_center h.cutoff hlr (hfarS a ha) fun h' => by
      linarith [norm_coord_of_mem_farSide ha h', h.cutoff.le_one]
  have hsum : ∀ (x₃ : SymmetricProductSpace X m) (P : SymmetricProductSpace AngleTorus (1 + 1))
      (y : SymmetricProductSpace (ModelSurface c) (m + 1 + 1)),
      (∀ a ∈ points x₃, a ∈ farSide c₀) → (∀ z ∈ points P, z ∈ E.source) →
      points y = (points x₃).map (oldMap c) + (points P).map E →
      torusSum (pinchMap c (neckFunction c₀ β l)) y = squeezeSum (l / 4) β P := by
    intro x₃ P y hx hP hy
    refine torusSum_eq_of_points hy (fun z hz => ?_) ?_
    · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hz
      exact hctr a (hx a ha)
    · rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun z hz => hc.pinchMap_innerChart h.cutoff hlr hEs hEn hEd
        (hP z hz)
  have hretr : ∀ (x₃ : SymmetricProductSpace X m) (R : Multiset (ModelSurface c)),
      (∀ a ∈ points x₃, a ∈ farSide c₀) → (∀ z ∈ R, z ∈ innerSide c c₀ 1) →
      ((points x₃).map (oldMap c) + R).map (oldRetract c c₀ 1) =
        points x₃ + R.map fun _ => c₀.point 0 := by
    intro x₃ R hx hR
    rw [Multiset.map_add, Multiset.map_map]
    refine congrArg₂ (· + ·) ((Multiset.map_congr rfl fun a ha => ?_).trans (Multiset.map_id _))
      (Multiset.map_congr rfl fun z hz => oldRetract_of_mem_innerSide (hR z hz))
    exact (hc.oldRetract_oldMap (by linarith) (hfarS a (hx a ha))).trans
      (collapseDisc_of_mem_farSide (hx a ha)).2
  have himage : H.target = innerTargets c c₀ l β O := by
    classical
    rw [← H.image_source_eq_target, hsrc]
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hx := mem_farSide_of_mem_othersTuples hsplit hq.1
      have hq2 : q.2 ∈ e₂.target := he₂.target_eq ▸ hq.2
      have hP := e₂.map_target hq2
      have hR : ∀ z ∈ (points (e₂.symm q.2)).map E, z ∈ innerSide c c₀ 1 := fun z hz => by
        obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
        exact hEt ▸ E.map_source (hPs _ hP w hw)
      refine ⟨?_, ⟨appendPoint (q.1, c₀.point 0), hq.1, ?_⟩, ?_⟩
      · rw [hpts, Multiset.countP_add,
          Multiset.countP_eq_zero.2 fun z hz => ?_, Multiset.countP_eq_card.2 hR,
          Multiset.card_map, card_points]
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hz
        exact hfarI a (hx a ha)
      · refine SymmetricProductSpace.ext ?_
        rw [points_map, hpts, hretr q.1 _ hx hR, points_appendPoint, points_appendPoint,
          Multiset.map_const', Multiset.card_map, card_points]
        simp only
        rw [Multiset.replicate_succ, Multiset.replicate_one, add_comm, Multiset.cons_add,
          Multiset.singleton_add]
      · rw [hsum q.1 _ _ hx (hPs _ hP) (hpts q), ← he₂.snd_eq _ hP, e₂.right_inv hq2]
        exact hq.2.2
    · rintro ⟨hcnt, ⟨x, hxO, hxy⟩, hcross⟩
      obtain ⟨b, x₃, hb, hbD, hfar⟩ := hsplit x hxO
      have hxy' : ((points y).map (oldRetract c c₀ 1)) = c₀.point 0 ::ₘ points x := by
        rw [← points_map, ← hxy]
        exact points_appendPoint _
      set Ri := (points y).filter (· ∈ innerSide c c₀ 1) with hRi
      set Ro := (points y).filter (¬ · ∈ innerSide c c₀ 1) with hRo
      have hy : points y = Ro + Ri := by
        exact (Multiset.filter_add_not _ _).symm.trans (add_comm _ _)
      have hRicard : Multiset.card Ri = 2 := by rw [hRi, ← Multiset.countP_eq_card_filter, hcnt]
      obtain ⟨u, w, huw⟩ := Multiset.card_eq_two.1 hRicard
      have hu : u ∈ innerSide c c₀ 1 :=
        (Multiset.mem_filter.1 (huw ▸ Multiset.mem_cons_self u _ : u ∈ Ri)).2
      have hw : w ∈ innerSide c c₀ 1 :=
        (Multiset.mem_filter.1 (huw ▸ Multiset.mem_cons_of_mem (Multiset.mem_singleton_self w) :
          w ∈ Ri)).2
      have hmap : Ro.map (oldRetract c c₀ 1) + {c₀.point 0} = points x := by
        rw [hy, huw, Multiset.map_add, Multiset.insert_eq_cons, Multiset.map_cons,
          Multiset.map_singleton, oldRetract_of_mem_innerSide hu, oldRetract_of_mem_innerSide hw,
          Multiset.add_cons, Multiset.cons_inj_right] at hxy'
        exact hxy'
      rw [add_comm, Multiset.singleton_add] at hmap
      obtain ⟨hcard, hfarR⟩ := far_of_cons_center hsplit hxO hmap.symm
      set x₃' : SymmetricProductSpace X m := ⟨Ro.map (oldRetract c c₀ 1), hcard⟩ with hx₃'
      have hO' : x₃' ∈ othersTuples c₀ O := by
        show appendPoint (x₃', c₀.point 0) ∈ O
        convert hxO
        refine SymmetricProductSpace.ext ?_
        rw [points_appendPoint, ← hmap]
        rfl
      have hRo' : (points x₃').map (oldMap c) = Ro := by
        show (Ro.map (oldRetract c c₀ 1)).map (oldMap c) = Ro
        rw [Multiset.map_map]
        refine (Multiset.map_congr rfl fun z hz => ?_).trans (Multiset.map_id _)
        obtain ⟨a, ha, rfl⟩ := exists_oldMap_of_notMem_innerSide (Multiset.mem_filter.1 hz).2
        show oldMap c (oldRetract c c₀ 1 (oldMap c a)) = oldMap c a
        rw [oldRetract, if_neg (Multiset.mem_filter.1 hz).2, (oldMap c).left_inv ha]
      set P : SymmetricProductSpace AngleTorus (1 + 1) :=
        SymmetricProductSpace.mk ![E.symm u, E.symm w] with hPdef
      have hPE : ∀ z ∈ points P, z ∈ E.source := fun z hz => by
        obtain ⟨i, rfl⟩ := mem_points_mk.1 hz
        rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
        exacts [E.map_target (hEt ▸ hu), E.map_target (hEt ▸ hw)]
      have hPpts : (points P).map E = Ri := by
        rw [huw, hPdef, points_mk]
        simp [List.ofFn_succ, E.right_inv (hEt ▸ hu : u ∈ E.target),
          E.right_inv (hEt ▸ hw : w ∈ E.target)]
        rfl
      have hy' : points y = (points x₃').map (oldMap c) + (points P).map E := by
        rw [hRo', hPpts]; exact hy
      have hPmem : P ∈ e₂.source := by
        rw [he₂.source_eq]
        exact ⟨fun z hz => by simpa [hEs] using hPE z hz, hsum x₃' P y hfarR hPE hy' ▸ hcross⟩
      have hpt : e₂ P ∈ ball (0 : ℂ) 1 ×ˢ crossNbhd 1 := he₂.target_eq ▸ e₂.map_source hPmem
      refine ⟨(x₃', e₂ P), ⟨hO', hpt⟩, SymmetricProductSpace.ext ?_⟩
      rw [hpts, e₂.left_inv hPmem, hy']
  have hKsm : ContMDiffOn ((𝓘(ℂ, Fin m → ℂ)).prod 𝓘(ℂ, Fin (1 + 1) → ℂ))
      𝓘(ℂ, Fin (m + (1 + 1)) → ℂ) ω K K.source :=
    (contMDiffOn_blockChart _ _ _).comp (((contMDiffOn_mapPoints hfc.1 hfc.2).prodMap
      (contMDiffOn_mapPoints hE hE')).mono inter_subset_left) fun p hp => hp.2
  have hKre : ContMDiffOn ((𝓘(ℝ, Fin m → ℂ)).prod 𝓘(ℝ, Fin (1 + 1) → ℂ))
      𝓘(ℝ, Fin (m + (1 + 1)) → ℂ) ∞ K K.source :=
    (contMDiffOn_blockChart_real _ _ _).comp (((contMDiffOn_mapPoints_real hfc.1 hfc.2).prodMap
      (contMDiffOn_mapPoints_real hE hE')).mono inter_subset_left) fun p hp => hp.2
  have hLsm : ContMDiffOn (zoneModel m) ((𝓘(ℝ, Fin m → ℂ)).prod 𝓘(ℝ, Fin (1 + 1) → ℂ)) ∞
    L L.source :=
    contMDiffOn_id.prodMap he₂.contMDiffOn_symm
  refine ⟨e₂, E, H, he₂, hEd, fun y hy => hEt ▸ E.map_source hy, hEs, hEn, hsrc, hpts, himage,
    ?_, ?_, fun q hq hband v => ?_⟩
  · exact hKre.comp (hLsm.mono fun q hq => hq.1.1) fun q hq => hq.1.2
  · have hK' : ContMDiffOn 𝓘(ℝ, Fin (m + (1 + 1)) → ℂ)
        ((𝓘(ℝ, Fin m → ℂ)).prod 𝓘(ℝ, Fin (1 + 1) → ℂ)) ∞ K.symm K.target :=
      ((contMDiffOn_mapPoints_symm_real hfc.1 hfc.2).prodMap
        (contMDiffOn_mapPoints_symm_real hE hE')).comp
        ((contMDiffOn_blockChart_symm_real _ _ _).mono inter_subset_left) fun p hp => hp.2
    exact (contMDiffOn_id.prodMap he₂.contMDiffOn).comp (hK'.mono fun y hy => hy.1.1)
      fun y hy => hy.1.2
  · have hq' : q ∈ (L.trans K).source := hq.1
    have hq2 : q.2 ∈ e₂.target := hq'.1.2
    set D := mfderiv ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (1 + 1) → ℂ) e₂.symm q.2 with hD
    have hmd : e₂.MDifferentiable 𝓘(ℝ, Fin (1 + 1) → ℂ) ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ)) :=
      ⟨he₂.contMDiffOn.mdifferentiableOn (by simp), he₂.contMDiffOn_symm.mdifferentiableOn
        (by simp)⟩
    have hDI : ∀ w : ℂ × ℂ, D (Complex.I • w : ℂ × ℂ) =
        Complex.I • (show Fin (1 + 1) → ℂ from D w) := fun w => by
      have hP := e₂.map_target hq2
      have h1 := he₂.smul_I _ hP hband (D w)
      have h2 : ∀ z, mfderiv 𝓘(ℝ, Fin (1 + 1) → ℂ) ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ)) e₂ (e₂.symm q.2)
          (D z) = z := fun z => ContinuousLinearMap.ext_iff.1 (hmd.comp_symm_deriv hq2) z
      refine (hmd.mfderiv_injective hP) ((h2 _).trans ?_)
      refine Eq.trans ?_ h1.symm
      exact congrArg (Complex.I • ·) (h2 w).symm
    have hLd : HasMFDerivAt (zoneModel m) ((𝓘(ℝ, Fin m → ℂ)).prod 𝓘(ℝ, Fin (1 + 1) → ℂ)) L q
        ((ContinuousLinearMap.id ℝ (Fin m → ℂ)).prodMap
          (show ℂ × ℂ →L[ℝ] Fin (1 + 1) → ℂ from D)) :=
      ((hasMFDerivAt_id (I := 𝓘(ℝ, Fin m → ℂ)) q.1).prodMap
        (((he₂.contMDiffOn_symm.mdifferentiableOn (by simp)).mdifferentiableAt
          (e₂.open_target.mem_nhds hq2)).hasMFDerivAt)).congr_mfderiv
        (by rw [mfderiv_id]; rfl)
    have hKd := ((hKre.mdifferentiableOn (by simp)).mdifferentiableAt
      (K.open_source.mem_nhds hq'.2)).hasMFDerivAt
    have hKI := Manifold.mfderiv_prod_real_smul_I
      ((hKsm.mdifferentiableOn (by simp)).mdifferentiableAt
      (K.open_source.mem_nhds hq'.2))
    have hH := ContinuousLinearMap.ext_iff.1 (HasMFDerivAt.comp q hKd hLd).mfderiv
    refine (hH (Complex.I • v : (Fin m → ℂ) × (ℂ × ℂ))).trans ?_
    refine Eq.trans ?_ (congrArg (Complex.I • ·) (hH v).symm)
    show mfderiv ((𝓘(ℝ, Fin m → ℂ)).prod 𝓘(ℝ, Fin (1 + 1) → ℂ)) 𝓘(ℝ, Fin (m + (1 + 1)) → ℂ) K
        (L q) ((Complex.I • v.1, D (Complex.I • v.2 : ℂ × ℂ)) :
          (Fin m → ℂ) × (Fin (1 + 1) → ℂ)) =
      Complex.I • (show Fin (m + (1 + 1)) → ℂ from
        mfderiv ((𝓘(ℝ, Fin m → ℂ)).prod 𝓘(ℝ, Fin (1 + 1) → ℂ)) 𝓘(ℝ, Fin (m + (1 + 1)) → ℂ) K
          (L q) ((v.1, D v.2) : (Fin m → ℂ) × (Fin (1 + 1) → ℂ)))
    rw [hDI]
    exact hKI (v.1, D v.2)

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
