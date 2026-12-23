import Canon.Bordism.TwoGluing
import Canon.Lemmas.Bordism.FaceCollar
import Canon.Lemmas.Links3.Proofs.Bordism.CornerBordism
import Canon.Other.Proofs.TQFT.CornerBordism.Vertical

/-!
# Vertical composites of bordisms with corners

The vertical composite of two bordisms with corners, constructed in the proofs, satisfies the
recognition principle of the published vertical gluings, for the inclusions of the two pieces.
-/

open scoped Manifold ContDiff Topology
open Set Function
open BordismB (ClosedOrientedManifold TwoBordism)
open Canon.Manifold (absorbMap absorbCollar cylinderCollarTop shrinkCoord)

noncomputable section

namespace Published3.Links.VerticalGluing

section Double

variable {m : ℕ}

/-- The diffeomorphism from one cylinder to two moves only the coordinate of the segment, in the
same way for every manifold and every point. -/
theorem exists_cylinderDouble_eq (u : Icc (0 : ℝ) 1) : ∃ v : Icc (0 : ℝ) 1,
    (∀ (Z : Canon.ClosedOrientedManifold m) (z : Z.carrier),
      Z.cylinderDouble (z, u) = Z.doubleGluing.inl (z, v)) ∨
    ∀ (Z : Canon.ClosedOrientedManifold m) (z : Z.carrier),
      Z.cylinderDouble (z, u) = Z.doubleGluing.inr (z, v) := by
  by_cases hu : ∃ s, Canon.Manifold.intervalFlip (Canon.Manifold.intervalCollar s) = u
  · obtain ⟨s, rfl⟩ := hu
    have key : ∀ (Z : Canon.ClosedOrientedManifold m) (z : Z.carrier),
        Z.cylinderDouble (z, Canon.Manifold.intervalFlip (Canon.Manifold.intervalCollar s)) =
          absorbCollar Z.doubleGluing.seam Z.doubleGluing.inr (z, s) := fun Z z =>
      (Z.doubleGluing.isCylinderGluing_inl rfl).absorbMap_collar (z, s)
    rcases lt_trichotomy (Canon.Manifold.halfLineCoord s) 1 with hs | hs | hs
    · exact ⟨Canon.Manifold.intervalFlip (Canon.Manifold.intervalMk s), .inr fun Z z =>
        (key Z z).trans
          ((Z.doubleGluing.isCylinderGluing_inl rfl).absorbCollar_of_lt_one (p := (z, s)) hs)⟩
    · exact ⟨Canon.Manifold.intervalFlip (Canon.Manifold.intervalCollar
        (Canon.Manifold.halfLineMk (-0))), .inl fun Z z => (key Z z).trans
          ((Canon.Manifold.absorbCollar_of_eq_one (p := (z, s)) hs).trans
            (Z.doubleGluing.seam_of_nonpos le_rfl))⟩
    · exact ⟨Canon.Manifold.intervalFlip (Canon.Manifold.intervalCollar (Canon.Manifold.halfLineMk
        (Canon.Manifold.stretchDiffeomorph.symm (Canon.Manifold.halfLineCoord s)))), .inl fun Z z =>
          (key Z z).trans
            ((Z.doubleGluing.isCylinderGluing_inl rfl).absorbCollar_of_one_lt (p := (z, s)) hs)⟩
  · refine ⟨u, .inl fun Z z => (Z.doubleGluing.isCylinderGluing_inl rfl).absorbMap_eq_left ?_⟩
    rintro ⟨⟨y, s⟩, -, h⟩
    exact hu ⟨s, congrArg Prod.snd h⟩

/-- The place of a point of the first cylinder in the one cylinder. -/
theorem exists_cylinderDouble_eq_inl (X Y : Canon.ClosedOrientedManifold m) (v : Icc (0 : ℝ) 1) :
    ∃ u : Icc (0 : ℝ) 1,
      (∀ x : X.carrier, X.cylinderDouble (x, u) = X.doubleGluing.inl (x, v)) ∧
        ∀ y : Y.carrier, Y.cylinderDouble (y, u) = Y.doubleGluing.inl (y, v) := by
  have key : ∀ (Z : Canon.ClosedOrientedManifold m), Nonempty Z.carrier → ∃ u : Icc (0 : ℝ) 1,
      ∀ (Z' : Canon.ClosedOrientedManifold m) (z : Z'.carrier),
        Z'.cylinderDouble (z, u) = Z'.doubleGluing.inl (z, v) := by
    rintro Z ⟨z⟩
    obtain ⟨⟨z', u⟩, hu⟩ := Z.cylinderDouble.surjective (Z.doubleGluing.inl (z, v))
    refine ⟨u, ?_⟩
    obtain ⟨w, hw | hw⟩ := exists_cylinderDouble_eq (m := m) u
    · obtain rfl : w = v := congrArg Prod.snd
        (Z.doubleGluing.inl_injective ((hw Z z').symm.trans hu))
      exact hw
    · obtain ⟨y, hy, hy'⟩ := Z.doubleGluing.inl_eq_inr_iff.1 (hu.symm.trans (hw Z z'))
      intro Z' x
      rw [hw Z' x]
      refine (Z'.doubleGluing.inl_eq_inr_iff.2 ⟨x, ?_, ?_⟩).symm
      · exact Prod.ext rfl (congrArg Prod.snd hy :)
      · exact Prod.ext rfl (congrArg Prod.snd hy' :)
  by_cases hX : Nonempty X.carrier
  · exact (key X hX).imp fun u hu => ⟨hu X, hu Y⟩
  · by_cases hY : Nonempty Y.carrier
    · exact (key Y hY).imp fun u hu => ⟨hu X, hu Y⟩
    · exact ⟨v, fun x => (hX ⟨x⟩).elim, fun y => (hY ⟨y⟩).elim⟩

/-- The place of a point of the second cylinder in the one cylinder. -/
theorem exists_cylinderDouble_eq_inr (X Y : Canon.ClosedOrientedManifold m) (v : Icc (0 : ℝ) 1) :
    ∃ u : Icc (0 : ℝ) 1,
      (∀ x : X.carrier, X.cylinderDouble (x, u) = X.doubleGluing.inr (x, v)) ∧
        ∀ y : Y.carrier, Y.cylinderDouble (y, u) = Y.doubleGluing.inr (y, v) := by
  have key : ∀ (Z : Canon.ClosedOrientedManifold m), Nonempty Z.carrier → ∃ u : Icc (0 : ℝ) 1,
      ∀ (Z' : Canon.ClosedOrientedManifold m) (z : Z'.carrier),
        Z'.cylinderDouble (z, u) = Z'.doubleGluing.inr (z, v) := by
    rintro Z ⟨z⟩
    obtain ⟨⟨z', u⟩, hu⟩ := Z.cylinderDouble.surjective (Z.doubleGluing.inr (z, v))
    refine ⟨u, ?_⟩
    obtain ⟨w, hw | hw⟩ := exists_cylinderDouble_eq (m := m) u
    · obtain ⟨y, hy, hy'⟩ := Z.doubleGluing.inl_eq_inr_iff.1 ((hw Z z').symm.trans hu)
      intro Z' x
      rw [hw Z' x]
      refine Z'.doubleGluing.inl_eq_inr_iff.2 ⟨x, ?_, ?_⟩
      · exact Prod.ext rfl (congrArg Prod.snd hy :)
      · exact Prod.ext rfl (congrArg Prod.snd hy' :)
    · obtain rfl : w = v := congrArg Prod.snd
        (Z.doubleGluing.inr_injective ((hw Z z').symm.trans hu))
      exact hw
  by_cases hX : Nonempty X.carrier
  · exact (key X hX).imp fun u hu => ⟨hu X, hu Y⟩
  · by_cases hY : Nonempty Y.carrier
    · exact (key Y hY).imp fun u hu => ⟨hu X, hu Y⟩
    · exact ⟨v, fun x => (hX ⟨x⟩).elim, fun y => (hY ⟨y⟩).elim⟩

end Double

section Transport

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type*} [TopologicalSpace HA]
  {IA : ModelWithCorners ℝ EA HA} {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EC : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type*} [TopologicalSpace HC]
  {IC : ModelWithCorners ℝ EC HC} {C : Type*} [TopologicalSpace C] [ChartedSpace HC C]
  {ED : Type*} [NormedAddCommGroup ED] [NormedSpace ℝ ED] {HD : Type*} [TopologicalSpace HD]
  {ID : ModelWithCorners ℝ ED HD} {D : Type*} [TopologicalSpace D] [ChartedSpace HD D]
  [IsManifold IA 1 A] [IsManifold IB 1 B] [IsManifold IC 1 C] [IsManifold ID 1 D]
  {oA : Manifold.Orientation IA A} {oB : Manifold.Orientation IB B}
  {oC : Manifold.Orientation IC C} {oD : Manifold.Orientation ID D}
  {e : A ≃ₘ^∞⟮IA, IB⟯ B} {k : C ≃ₘ^∞⟮IC, ID⟯ D} {c : B → C} {a : A}

/-- A map that is a local diffeomorphism at a point and preserves orientation there does so after
two reversals. -/
theorem transport_at (he : oA.Reverses oB e) (hk : oC.Reverses oD k)
    (hc : IsLocalDiffeomorphAt IB IC ∞ c (e a)) (ho : oB.PreservesAt oC c (e a)) :
    IsLocalDiffeomorphAt IA ID ∞ (k ∘ c ∘ e) a ∧ oA.PreservesAt oD (k ∘ c ∘ e) a :=
  ⟨((e.isLocalDiffeomorph a).comp _ _ hc).comp _ _ (k.isLocalDiffeomorph _),
    (Manifold.Orientation.neg_preserves_iff.2 hk _).comp
      ((Manifold.Orientation.preservesAt_neg_neg_iff.2 ho).comp (he a)
        (hc.mdifferentiableAt (by simp)) (e.mdifferentiable (by simp) a))
      (k.mdifferentiable (by simp) _)
      ((hc.mdifferentiableAt (by simp)).comp a (e.mdifferentiable (by simp) a))⟩

end Transport

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T U : BordismB M N}
  {W W' W'' : Canon.Bordism M.toOther N.toOther}

/-- The inclusion of the first bordism with corners into the vertical composite, read between the
published bordisms with corners. -/
def inclusion₁ (V : Canon.CornerBordism W W') (V' : Canon.CornerBordism W' W'') :
    OverTwo (m := m) V.carrier → OverTwo (m := m) (V.vcomp V').carrier :=
  OverTwo.diffeomorph (m := m) (V.vcomp V').carrier ∘ (V.vgluing V').inl ∘
    (OverTwo.diffeomorph (m := m) V.carrier).symm

/-- The inclusion of the second bordism with corners into the vertical composite, read between the
published bordisms with corners. -/
def inclusion₂ (V : Canon.CornerBordism W W') (V' : Canon.CornerBordism W' W'') :
    OverTwo (m := m) V'.carrier → OverTwo (m := m) (V.vcomp V').carrier :=
  OverTwo.diffeomorph (m := m) (V.vcomp V').carrier ∘ (V.vgluing V').inr ∘
    (OverTwo.diffeomorph (m := m) V'.carrier).symm

/-- **The vertical composite of two bordisms with corners is a published vertical gluing of them**,
for the inclusions of the two pieces. -/
theorem isVerticalGluing_vcomp (h : SameBordism S W) (h' : SameBordism T W')
    (h'' : SameBordism U W'') (V : Canon.CornerBordism W W') (V' : Canon.CornerBordism W' W'') :
    (ofCorner h h' V).IsVerticalGluing (ofCorner h' h'' V') (ofCorner h h'' (V.vcomp V'))
      (inclusion₁ V V') (inclusion₂ V V') := by
  let G := V.vgluing V'
  let D₁ := OverTwo.diffeomorph (m := m) V.carrier
  let D₂ := OverTwo.diffeomorph (m := m) V'.carrier
  let D := OverTwo.diffeomorph (m := m) (V.vcomp V').carrier
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, fun a b => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨1, one_pos, fun p _ => rfl⟩, ⟨1, one_pos, fun p _ => rfl⟩, ?_⟩
  · exact D.continuous.comp (G.continuous_inl.comp D₁.symm.continuous)
  · exact D.continuous.comp (G.continuous_inr.comp D₂.symm.continuous)
  · exact D.injective.comp (G.inl_injective.comp D₁.symm.injective)
  · exact D.injective.comp (G.inr_injective.comp D₂.symm.injective)
  · refine eq_univ_of_forall fun x => ?_
    rcases G.exists_inl_or_inr (D.symm x) with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact .inl ⟨D₁ w, hw⟩
    · exact .inr ⟨D₂ w, hw⟩
  · refine Iff.trans (D.injective.eq_iff.trans G.inl_eq_inr_iff) ?_
    have h0 : Manifold.halfLineMk 0 = (0 : EuclideanHalfSpace 1) := BordismB.halfLineMk_zero
    rw [h0]
    constructor
    · rintro ⟨y, ha, hb⟩
      refine ⟨h'.diffeo.symm y, ?_, ?_⟩
      · refine (D₁.apply_symm_apply a).symm.trans ((congrArg D₁ ha).trans ?_)
        exact congrArg (fun z => D₁ (V.topCollar (z, 0))) (h'.diffeo.apply_symm_apply y).symm
      · refine (D₂.apply_symm_apply b).symm.trans ((congrArg D₂ hb).trans ?_)
        exact congrArg (fun z => D₂ (V'.botCollar (z, 0))) (h'.diffeo.apply_symm_apply y).symm
    · rintro ⟨y, rfl, rfl⟩
      exact ⟨h'.diffeo y, rfl, rfl⟩
  · intro a ha
    have hw : D₁.symm a ∈ G.away₁ := by
      rintro ⟨y, hy⟩
      refine ha ⟨(0, h'.diffeo.symm y), rfl, ?_⟩
      refine Eq.trans ?_ ((congrArg D₁ hy).trans (D₁.apply_symm_apply a))
      exact congrArg (fun z => D₁ (V.topCollar (z, 0))) (h'.diffeo.apply_symm_apply y)
    exact transport_at (reverses_symm (reverses_overTwo V)) (reverses_overTwo (V.vcomp V'))
      (G.isLocalDiffeomorphAt_inl hw)
      ((Manifold.Orientation.preservesAt_iff_other _ _ _ _).2 (G.preservesOrientationAt_inl
        (hc₁ := V.isOrientationPreserving_vgluing₁ V')
        (hc₂ := V.isOrientationReversing_vgluing₂ V') hw))
  · intro b hb
    have hw : D₂.symm b ∈ G.away₂ := by
      rintro ⟨y, hy⟩
      refine hb ⟨(0, h'.diffeo.symm y), rfl, ?_⟩
      refine Eq.trans ?_ ((congrArg D₂ hy).trans (D₂.apply_symm_apply b))
      exact congrArg (fun z => D₂ (V'.botCollar (z, 0))) (h'.diffeo.apply_symm_apply y)
    exact transport_at (reverses_symm (reverses_overTwo V')) (reverses_overTwo (V.vcomp V'))
      (G.isLocalDiffeomorphAt_inr hw)
      ((Manifold.Orientation.preservesAt_iff_other _ _ _ _).2 (G.preservesOrientationAt_inr
        (hc₁ := V.isOrientationPreserving_vgluing₁ V')
        (hc₂ := V.isOrientationReversing_vgluing₂ V') hw))
  · intro y
    let e : (ℝ × T.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1)), (Canon.collarModel m).prod 𝓘(ℝ, ℝ)⟯
        (W'.carrier × ℝ) :=
      (Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡∂ (m + 1)) ℝ T.carrier ∞).trans
        (Manifold.prodCongrDiffeomorph h'.diffeo (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞))
    have hs : BordismB.seamBicollar (ofCorner h h' V).targetCollar
        (ofCorner h' h'' V').sourceCollar (inclusion₁ V V') (inclusion₂ V V') =
          D ∘ G.seam ∘ e := by
      funext p
      have hr : ∀ s : ℝ, Manifold.halfLineMk s = Canon.Manifold.halfLineMk s := fun s =>
        Subtype.ext (by ext i; rw [Fin.fin_one_eq_zero i]; simp [Manifold.halfLineMk,
          Canon.Manifold.halfLineMk])
      unfold BordismB.seamBicollar
      rw [hr, hr]
      refine Eq.trans ?_ (apply_ite D (p.1 ≤ 0) _ _).symm
      rfl
    exact hs ▸ ((e.isLocalDiffeomorph _).comp _ _ (G.isLocalDiffeomorph_seam _)).comp _ _
      (D.isLocalDiffeomorph _)
  · exact BordismB.isFaceCollar_of_compactSpace (ofCorner h h' V).isLocalDiffeomorph_targetCollar
      (ofCorner h h' V).injective_targetCollar
  · exact BordismB.isFaceCollar_of_compactSpace
      (ofCorner h' h'' V').isLocalDiffeomorph_sourceCollar
      (ofCorner h' h'' V').injective_sourceCollar
  · choose κ₁ hM₁ hN₁ using exists_cylinderDouble_eq_inl M.toOther N.toOther
    choose κ₂ hM₂ hN₂ using exists_cylinderDouble_eq_inr M.toOther N.toOther
    let k := BordismB.intervalReparam
    refine ⟨fun u => k.symm (κ₁ (k u)), fun u => k.symm (κ₂ (k u)),
      min ((V.inFace V').width / 8) ((V.outFace V').width / 8),
      lt_min (div_pos (V.inFace V').width_pos (by norm_num))
        (div_pos (V.outFace V').width_pos (by norm_num)),
      fun t u x ht => ⟨?_, ?_⟩, fun t u y ht => ⟨?_, ?_⟩⟩
    · exact congrArg D (((V.inFace V').collar_inl_of_le (a := (x, k u))
        (ht.trans_le (min_le_left _ _)).le).symm.trans
          (congrArg (fun q => (V.inFace V').collar (q, t)) ((hM₁ (k u) x).symm.trans
            (congrArg (fun v => M.toOther.cylinderDouble (x, v)) (k.apply_symm_apply _).symm))))
    · exact congrArg D (((V.inFace V').collar_inr_of_le (b := (x, k u))
        (ht.trans_le (min_le_left _ _)).le).symm.trans
          (congrArg (fun q => (V.inFace V').collar (q, t)) ((hM₂ (k u) x).symm.trans
            (congrArg (fun v => M.toOther.cylinderDouble (x, v)) (k.apply_symm_apply _).symm))))
    · exact congrArg D (((V.outFace V').collar_inl_of_le (a := (y, k u))
        (ht.trans_le (min_le_right _ _)).le).symm.trans
          (congrArg (fun q => (V.outFace V').collar (q, t)) ((hN₁ (k u) y).symm.trans
            (congrArg (fun v => N.toOther.cylinderDouble (y, v)) (k.apply_symm_apply _).symm))))
    · exact congrArg D (((V.outFace V').collar_inr_of_le (b := (y, k u))
        (ht.trans_le (min_le_right _ _)).le).symm.trans
          (congrArg (fun q => (V.outFace V').collar (q, t)) ((hN₂ (k u) y).symm.trans
            (congrArg (fun v => N.toOther.cylinderDouble (y, v)) (k.apply_symm_apply _).symm))))

end Published3.Links.VerticalGluing
