/-
The lasagna algebra over a commutative ring: parted surfaces in the sphere.
-/
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.BesideEnds
import Canon.Lemmas.KhovanovStudies.RingMachine.Proofs.Beside.Value
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Evaluation.SphereCongr

/-!
# Over a commutative ring: parted surfaces in the sphere

The statements of
`Canon.Lemmas.FurtherProofs.LasagnaAlgebra.BesideEnds`
that involve coefficients, for coefficients in a commutative ring.

Route: the proofs given there for a field.

## Main results

* `IsParted.exists_sphereValue_eq`: the value in the sphere of a parted surface of two points.
-/

open Set Metric
open scoped Manifold ContDiff
open Lasagna Lasagna.GlTwo Lasagna.GlTwo.CappedSystem FloerLinks

noncomputable section

open FurtherProofs.LasagnaAlgebra

namespace KhovanovStudies.RingMachine

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {X : ConedSurface P Bool} (hX : IsParted X) {k : Type} [CommRing k] {A : SpaceTheory k}
  (S : SplitProduct A) {Bp : BallProduct A} (B : SphereTheory A)

open CappedSystem.SphereEnds in
/-- **A parted surface whose sides act as the identity multiplies.** -/
theorem IsParted.exists_sphereValue_eq (hP : RefinesSplit Bp S)
    (hone : ∀ (L : SpaceLink) (hL : L.1 = 0), Bp.one L hL = S.one L hL)
    {τ : ℝ} {K : Bool → RoundLink} {R : RoundLink} (E : X.toCapped.SphereEnds τ K R) {p : P}
    (hh : (X.centre false p).2 = (X.centre true p).2) {Y : Bool → ConedSurface P Unit}
    (F : ∀ b, (Y b).toCapped.SphereEnds τ (fun _ => K b) (K b))
    (hag : ∀ b, (hX.side b).toCapped.AgreeAt (Y b).toCapped p p)
    (hcap : ∀ b t, (p, t) ∈ (X.toCapped.sect b).dom →
      (p, t) ∈ ((Y b).toCapped.sect ()).dom)
    (hin : ∀ b t z, (F b).input () (p, t) z = E.input b (p, t) z)
    (hid : ∀ z, E.output p z = z) (hid' : ∀ b z, (F b).output p z = z)
    {r : Bool → ℕ} (hr : r false < r true) {rs : Unit → ℕ} {d : Bool → ℤ} {m : ℤ}
    (e : ∑ b, d b = m) (e' : d false + d true = m) (v : ∀ b, B.space (K b) (d b))
    (hval : ∀ b, CappedSystem.SphereEnds.sphereValue (F b) B Bp p rs
      (Fintype.sum_unique fun _ : Unit => d b) (fun _ => v b) = v b)
    {M₀ M₁ MT : SpaceLink}
    (hr₁ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (Diffeomorph.refl (𝓡 3) S3 ∞))
    (i₀ : RoundLink.IsImage (Diffeomorph.refl (𝓡 3) S3 ∞) (K false) M₀.round)
    (i₁ : RoundLink.IsImage (Diffeomorph.refl (𝓡 3) S3 ∞) (K true) M₁.round)
    (iT : RoundLink.IsImage (Diffeomorph.refl (𝓡 3) S3 ∞) R MT.round) :
    ∃ (hs : IsSeparated M₀ M₁) (C : Knot.LinkCobordism (M₀.join M₁ hs).2 MT.2),
      IsUnionOf (L := M₀) (L' := M₀) (K := M₁) (K' := M₁) C
          (Knot.LinkCobordism.cylinder M₀.2) (Knot.LinkCobordism.cylinder M₁.2) ∧
        B.chart MT m (B.transport _ hr₁ _ _ iT m
            (CappedSystem.SphereEnds.sphereValue E B Bp p r e v)) =
          A.map C m (S.mul hs e' (B.chart M₀ _ (B.transport _ hr₁ _ _ i₀ _ (v false)))
            (B.chart M₁ _ (B.transport _ hr₁ _ _ i₁ _ (v true)))) := by
  classical
  let J : Bool → Finset Unit := fun _ => ∅
  have hJ : ∀ b, J b = sideSet ∅ b := fun b => by simp [J, sideSet]
  have hτ := E.isLevel' p
  have hτs := hX.isLevel_side hJ hτ
  obtain ⟨t, ha, hv⟩ := IsParted.exists_value_eq hX S hP hone hh hτ hτs
  let M : Bool → SpaceLink := fun b => bif b then M₁ else M₀
  have iM : ∀ b, RoundLink.IsImage (Diffeomorph.refl (𝓡 3) S3 ∞) (K b) (M b).round := fun b => by
    cases b
    exacts [i₀, i₁]
  -- the links of the levels
  set N := fun b => (hX.side b).toCapped.link (hτs b)
  have hN := fun b => (hX.side b).toCapped.isLevelLink_link (hτs b)
  have hNY : ∀ b, ((Y b).toCapped.family ∅).IsLevelLink (p, τ) (N b) := fun b =>
    (hag b).isLevelLink (hτs b) ((F b).isLevel' p) (hN b)
  have iN : ∀ b, RoundLink.IsImage ((F b).output p) (N b).round (K b) := fun b =>
    (F b).output_image' p _ (hNY b)
  have hM : ∀ b, ((hX.side b).familyOf ∅).IsLevelLink (p, τ) (M b) := fun b =>
    isLevelLink_of_isImage (hN b)
      (g := (Diffeomorph.refl (𝓡 3) S3 ∞).symm.trans ((F b).output p).symm)
      (fun z => by
        show ((F b).output p).symm z = z
        conv_lhs => rw [← hid' b z]
        exact ((F b).output p).symm_apply_apply z)
      ((iM b).symm.comp (iN b).symm)
  have hMT : (X.toCapped.family ∅).IsLevelLink (p, τ) MT :=
    isLevelLink_of_isImage (X.toCapped.isLevelLink_link hτ)
      (g := (Diffeomorph.refl (𝓡 3) S3 ∞).symm.trans (E.output p).symm)
      (fun z => by
        show (E.output p).symm z = z
        conv_lhs => rw [← hid z]
        exact (E.output p).symm_apply_apply z)
      (iT.symm.comp (E.output_image' p _ (X.toCapped.isLevelLink_link hτ)).symm)
  have hs : IsSeparated M₀ M₁ :=
    ⟨0, fun x hx => neg_pos.1 (by
        simpa [sideCoord] using ((Set.ext_iff.1 (hM false).1 x).1 hx).1.2),
      fun x hx => by simpa [sideCoord] using ((Set.ext_iff.1 (hM true).1 x).1 hx).1.2⟩
  have hj := hX.isLevelLink_join hJ hτ (hM false) (hM true) hs
  obtain ⟨C, hC⟩ := LevelFamily.exists_pathCobordism hτ.isRegular.isTransversal_const hj hMT
  refine ⟨hs, C, (hX.isUnion_sides hJ).isUnionOf (fun _ => hτ.mem)
    (hτs false).isRegular.isTransversal_const (hτs true).isRegular.isTransversal_const
    (LevelFamily.isPathCobordism_cylinder (hτs false).isRegular (hM false))
    (LevelFamily.isPathCobordism_cylinder (hτs true).isRegular (hM true)) hC, ?_⟩
  -- the classes at the sections of the sides
  have hpr : ∀ b, (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (E.input b (p, t)) := fun b => E.input_preserves' b _ (ha b)
  have iS : ∀ b, RoundLink.IsImage (E.input b (p, t))
      ((hX.side b).toCapped.sectLink (i := ()) (ha b)).round (K b) := fun b =>
    E.input_image' b _ (ha b) _ ((hX.agreeOn_sect b).isLevelLink (ha b)
      ((hX.side b).toCapped.sect_regular' () _ (ha b))
      ((hX.side b).toCapped.isLevelLink_sectLink (ha b)))
  set w : ∀ b, A.space ((hX.side b).toCapped.sectLink (i := ()) (ha b)) (d b) := fun b =>
    B.chart _ (d b) ((B.transport _ (hpr b) _ _ (iS b) (d b)).symm (v b))
  have hlift : ∀ b, IsParted.sectLift hX (ha b) (d b) (w b) =
      CappedSystem.SphereEnds.sectClass E B (ha b) (d b) (v b) := fun b => by
    refine (B.chart _ (d b)).symm.injective ((B.transport (E.input b (p, t)) (hpr b) _ _
      (E.input_image' b _ (ha b) _ (X.toCapped.isLevelLink_sectLink (ha b))) (d b)).injective ?_)
    refine (B.transport_relabel_congr (X.toCapped.sect_regular' b _ (ha b)) (hpr b) (hpr b)
      (agreeRound_level (X.toCapped.isLevelLink_sectLink (ha b)) fun _ => rfl) _ _ (iS b) _
      (d b) _).trans ?_
    simp [w, CappedSystem.SphereEnds.sectClass]
  have hb : ∀ b, (p, t) ∈ ((Y b).toCapped.sect ()).dom := fun b => hcap b t (ha b)
  have hmap : ∀ b, CappedSystem.AgreeAt.sectMap (hag b) A (i := ()) (ha b) (hb b) (d b) (w b) =
      CappedSystem.SphereEnds.sectClass (F b) B (hb b) (d b) (v b) := fun b => by
    refine (B.chart _ (d b)).symm.injective ((B.transport ((F b).input () (p, t))
      ((F b).input_preserves' () _ (hb b)) _ _ ((F b).input_image' () _ (hb b) _
        ((Y b).toCapped.isLevelLink_sectLink (hb b))) (d b)).injective ?_)
    refine (B.transport_relabel_congr ((Y b).toCapped.sect_regular' () _ (hb b)) (hpr b) _
      (agreeRound_level ((Y b).toCapped.isLevelLink_sectLink (hb b)) fun z => (hin b t z).symm)
      _ _ (iS b) _ (d b) _).trans ?_
    simp [w, CappedSystem.SphereEnds.sectClass]
  -- the values of the sides
  have hu : ∀ b, A.relabel (hτs b).isRegular (hM b) (hN b) (d b)
      (B.chart (M b) (d b) (B.transport _ hr₁ _ _ (iM b) (d b) (v b))) =
      CappedSystem.value (hX.side b).toCapped Bp (fun _ => ha b) (hτs b) rs
        (Fintype.sum_unique fun _ : Unit => d b) (fun _ => w b) := fun b => by
    set u := CappedSystem.value (hX.side b).toCapped Bp (fun _ => ha b) (hτs b) rs
      (Fintype.sum_unique fun _ : Unit => d b) (fun _ => w b)
    have hr₂ := hr₁.diffeomorph_symm
    have h₁ : B.transport ((F b).output p) ((F b).output_preserves' p) _ _ (iN b) (d b)
        ((B.chart (N b) (d b)).symm u) = v b := by
      refine Eq.trans ?_ (hval b)
      rw [sphereValue_eq (F b) B Bp (Function.injective_of_subsingleton rs) _ (fun _ => hb b)]
      have key : CappedSystem.value (Y b).toCapped Bp (fun _ => hb b)
          ((F b).isLevel' p) rs (Fintype.sum_unique fun _ : Unit => d b)
          (fun _ => CappedSystem.SphereEnds.sectClass (F b) B (hb b) (d b) (v b)) =
            CappedSystem.AgreeAt.linkMap (hag b) A (hτs b) ((F b).isLevel' p) (d b) u :=
        (congrArg _ (funext fun _ => (hmap b).symm)).trans
          (CappedSystem.AgreeAt.value_congr (hag b) Bp (a := fun _ => t)
            (fun _ => ha b) (fun _ => hb b) (hτs b) ((F b).isLevel' p)
            (Function.injective_of_subsingleton rs) (Fintype.sum_unique fun _ : Unit => d b)
            (fun _ => w b))
      rw [key]
      exact (B.transport_relabel_congr ((F b).isLevel' p).isRegular ((F b).output_preserves' p)
        ((F b).output_preserves' p)
        (agreeRound_level ((Y b).toCapped.isLevelLink_link ((F b).isLevel' p)) fun _ => rfl)
        _ _ (iN b) _ (d b) u).symm
    have h₂ := B.transport_relabel_congr (hτs b).isRegular ((F b).output_preserves' p) hr₂
      (agreeRound_level (hN b) fun z => (hid' b z).trans rfl) (hN b) (hM b) (iN b) (iM b).symm
      (d b) u
    rw [h₁] at h₂
    have h₃ : A.relabel (hτs b).isRegular (hN b) (hM b) (d b) u =
        B.chart (M b) (d b) (B.transport _ hr₁ _ _ (iM b) (d b) (v b)) := by
      refine (B.chart (M b) (d b)).symm.injective ((B.transport _ hr₂ _ _ (iM b).symm
        (d b)).injective (h₂.trans ?_))
      rw [LinearEquiv.symm_apply_apply, ← B.transport_trans' _ _ hr₁ hr₂
        (hr₁.diffeomorph_trans hr₂) _ _ _ _ _ ((iM b).comp (iM b).symm)]
      exact (B.transport_refl' (hr₁.diffeomorph_trans hr₂) _ _ (d b) (v b)).symm
    rw [← h₃]
    exact (LinearMap.congr_fun
      (A.relabel_relabel (hτs b).isRegular (hN b) (hM b) (hN b) (d b)) u).trans
      (LinearMap.congr_fun (A.pathMap_const (hτs b).isRegular (hN b) (d b)) u)
  -- the whole
  have hw := hv hr (rs := rs) e e' w
  rw [funext hlift, ← hu false, ← hu true] at hw
  erw [IsParted.sideMul_relabel hX S hJ hτ hτs (hM false) (hM true) hs e'] at hw
  rw [sphereValue_eq E B Bp (fun b b' hb' => by
    cases b <;> cases b'
    all_goals first | rfl | exact absurd hb' hr.ne | exact absurd hb' hr.ne') e ha, hw,
    ← A.pathMap_eq hτ.isRegular.isTransversal_const hj hMT hC m]
  refine Eq.trans ?_ (LinearMap.congr_fun (A.relabel_relabel hτ.isRegular hj
    (X.toCapped.isLevelLink_link hτ) hMT m) _)
  rw [LinearMap.comp_apply]
  set y := A.relabel hτ.isRegular hj (X.toCapped.isLevelLink_link hτ) m
    (S.mul hs e' (B.chart M₀ _ (B.transport _ hr₁ _ _ i₀ _ (v false)))
      (B.chart M₁ _ (B.transport _ hr₁ _ _ i₁ _ (v true))))
  have h₂ := B.transport_relabel_congr hτ.isRegular (E.output_preserves' p)
    hr₁.diffeomorph_symm
    (agreeRound_level (X.toCapped.isLevelLink_link hτ) fun z => (hid z).trans rfl)
    (X.toCapped.isLevelLink_link hτ) hMT (E.output_image' p _ (X.toCapped.isLevelLink_link hτ))
    iT.symm m y
  refine (congrArg (fun z => B.chart MT m (B.transport _ hr₁ _ _ iT m z)) h₂.symm).trans ?_
  rw [← B.transport_trans' _ _ hr₁.diffeomorph_symm hr₁ (hr₁.diffeomorph_symm.diffeomorph_trans
    hr₁) _ _ _ _ _ (iT.symm.comp iT)]
  exact (congrArg (B.chart MT m)
    (B.transport_refl' (hr₁.diffeomorph_symm.diffeomorph_trans hr₁) _ _ m _)).trans
    (LinearEquiv.apply_symm_apply _ _)

end KhovanovStudies.RingMachine

end
