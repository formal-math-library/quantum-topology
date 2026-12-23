/-
The faces and the sides of bordisms with corners, in the proofs and officially.
-/
import Canon.Bridge.Proofs.BHMV.IntervalReparam
import Canon.Lemmas.Links2.Proofs.Bordism.Structure
import Canon.Lemmas.Links2.Proofs.CornerBordism.Model
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Manifold.Orientation.Prod

/-!
# The faces and the sides of bordisms with corners

A collar of a face `W` of a bordism with corners is parametrised by `W × [0, ∞)` in the proofs and
by `[0, ∞) × W` officially, a collar of a side over `X` by `(X × [0, 1]) × [0, ∞)` and by
`[0, ∞) × ([0, 1] × X)`.  The official collars of the ends of `[0, 1]` have another profile, which a
change of the parameter of `[0, 1]` turns into that of the proofs.

## Main definitions

* `Published2.Links.CornerBordism.faceDiffeomorph`, `sideDiffeomorph`: the two changes of
  parametrisation.

## Main results

* `Published2.Links.CornerBordism.preserves_faceDiffeomorph`, `preserves_sideDiffeomorph`: both
  reverse the product orientations, once the sign of the bordism `W` is taken into account.
* `Published2.Links.CornerBordism.sideDiffeomorph_inCollar`, `sideDiffeomorph_outCollar`: the
  collars of the ends of a side correspond near the ends.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Published2.Links.CornerBordism

open BordismB (halfLine)
open BordismB.ClosedOrientedManifold (ofOther)
open Unoriented.BordismB (collarCoords collarCoords_inr_zero)
open Published2.Links.Bordism (signed signed_of_even signed_of_odd official officialDiffeomorph
  officialPoint)

/-! ### Signs -/

section Signed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]

omit [FiniteDimensional ℝ E] in
/-- The signs `(-1) ^ (m + 1)` and `(-1) ^ m` together reverse an orientation. -/
theorem signed_succ_signed (m : ℕ) (o : Manifold.Orientation I M) :
    signed (m + 1) (signed m o) = -o := by
  rcases Nat.even_or_odd m with h | h
  · rw [signed_of_even h, signed_of_odd h.add_one]
  · rw [signed_of_odd h, signed_of_even h.add_one]

/-- A sign of the first factor is a sign of the product. -/
theorem signed_prod (m : ℕ) (o : Manifold.Orientation I M) (o' : Manifold.Orientation J N) :
    (signed m o).prod o' = signed m (o.prod o') := by
  rcases Nat.even_or_odd m with h | h
  · simp only [signed_of_even h]
  · simp only [signed_of_odd h, Manifold.Orientation.neg_prod]

/-- A sign of the second factor is a sign of the product. -/
theorem prod_signed (m : ℕ) (o : Manifold.Orientation I M) (o' : Manifold.Orientation J N) :
    o.prod (signed m o') = signed m (o.prod o') := by
  rcases Nat.even_or_odd m with h | h
  · simp only [signed_of_even h]
  · simp only [signed_of_odd h, Manifold.Orientation.prod_neg]

/-- Exchanging the factors of a product changes the product orientation by the sign
`(-1) ^ (dim M * dim N)`. -/
theorem preserves_swap (o : Manifold.Orientation I M) (o' : Manifold.Orientation J N) {k : ℕ}
    (hk : Module.finrank ℝ E * Module.finrank ℝ F = k) :
    (o.prod o').Preserves (signed k (o'.prod o)) Prod.swap := by
  rcases Nat.even_or_odd k with h | h
  · rw [signed_of_even h]
    exact Manifold.Orientation.preserves_prod_swap_of_even _ _ (hk ▸ h)
  · rw [signed_of_odd h]
    exact Manifold.Orientation.reverses_prod_swap_of_odd _ _ (hk ▸ h)

end Signed

variable {m : ℕ} {X Y : Canon.ClosedOrientedManifold m}

/-! ### Faces -/

/-- The parameters of the collar of a face: officially the half line comes first. -/
def faceDiffeomorph (W : Canon.Bordism X Y) :
    (EuclideanHalfSpace 1 × (official W).carrier) ≃ₘ^∞⟮officialModel m, Canon.cornerModel m⟯
      W.Collar :=
  (Diffeomorph.prodComm (𝓡∂ 1) (𝓡∂ (m + 1)) (EuclideanHalfSpace 1) (official W).carrier ∞).trans
    (Manifold.prodCongrDiffeomorph (officialDiffeomorph W).symm
      (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞))

/-- The parameters of the collar of a face, on points. -/
theorem faceDiffeomorph_apply (W : Canon.Bordism X Y)
    (p : EuclideanHalfSpace 1 × (official W).carrier) :
    faceDiffeomorph W p = ((officialPoint W).symm p.2, p.1) :=
  rfl

/-- The parameters of the collar of a face, for a point of the proofs. -/
theorem faceDiffeomorph_officialPoint (W : Canon.Bordism X Y) (t : EuclideanHalfSpace 1)
    (w : W.carrier) : faceDiffeomorph W (t, officialPoint W w) = (w, t) :=
  rfl

/-- The identity from the official bordism to the bordism of the proofs changes the orientation by
the sign `(-1) ^ m`. -/
theorem preserves_officialPoint_symm (W : Canon.Bordism X Y) :
    (official W).orientation.Preserves (signed m (Manifold.Orientation.ofOther W.orientation))
      (officialPoint W).symm :=
  Manifold.ModelChange.preserves_equiv_symm
    (Manifold.contMDiffOn_euclideanProdHalfSpace (collarCoords m) (collarCoords_inr_zero m) 1 _)
    (Manifold.contMDiffOn_euclideanProdHalfSpace_symm (collarCoords m) (collarCoords_inr_zero m)
      1 _) (signed m (Manifold.Orientation.ofOther W.orientation))

/-- The change of the parameters of a face reverses the product orientations, when the official
bordism carries its official orientation. -/
theorem preserves_faceDiffeomorph (W : Canon.Bordism X Y) :
    (halfLine.prod (official W).orientation).Preserves
      (-(Manifold.Orientation.ofOther W.orientation).prod halfLine) (faceDiffeomorph W) := by
  have h₁ : (halfLine.prod (official W).orientation).Preserves
      (signed (m + 1) ((official W).orientation.prod halfLine)) Prod.swap :=
    preserves_swap _ _ (by simp)
  have h₂ : ((official W).orientation.prod halfLine).Preserves
      ((signed m (Manifold.Orientation.ofOther W.orientation)).prod halfLine)
      (Prod.map (officialPoint W).symm id) :=
    Manifold.Orientation.Preserves.prodMap (preserves_officialPoint_symm W)
      (fun x => Manifold.Orientation.preservesAt_id _ x)
      ((officialDiffeomorph W).symm.mdifferentiable (by simp)) mdifferentiable_id
  have h₃ := (Bordism.preserves_signed_iff (m + 1)).2 h₂
  rw [signed_prod, signed_succ_signed] at h₃
  exact fun x => (h₃ _).comp (h₁ x)
    (((officialDiffeomorph W).symm.mdifferentiable (by simp)).prodMap mdifferentiable_id _)
    ((Diffeomorph.prodComm (𝓡∂ 1) (𝓡∂ (m + 1)) (EuclideanHalfSpace 1) (official W).carrier
      ∞).mdifferentiable (by simp) _)

/-- The points of the zero section correspond. -/
theorem image_faceDiffeomorph (W : Canon.Bordism X Y) :
    faceDiffeomorph W '' {p | p.1.1 0 = 0} = {p | p.2 = 0} := by
  ext ⟨w, t⟩
  constructor
  · rintro ⟨⟨t, w⟩, ht, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact Manifold.halfLine_ext ht
  · intro ht
    obtain rfl : t = 0 := ht
    exact ⟨(0, officialPoint W w), rfl, rfl⟩

/-- The points of the zero section correspond, in the other direction. -/
theorem image_faceDiffeomorph_symm (W : Canon.Bordism X Y) :
    (faceDiffeomorph W).symm '' {p | p.2 = 0} = {p | p.1.1 0 = 0} := by
  rw [← image_faceDiffeomorph, ← image_comp]
  exact (image_congr fun p _ => (faceDiffeomorph W).symm_apply_apply p).trans (image_id _)

/-! ### Sides -/

/-- The parameters of the collar of a side: officially the half line comes first, then `[0, 1]` with
another parameter near its ends. -/
def sideDiffeomorph (X : Canon.ClosedOrientedManifold m) :
    (EuclideanHalfSpace 1 × (BordismB.cylinder (ofOther X)).carrier)
      ≃ₘ^∞⟮officialModel m, Canon.cornerModel m⟯ X.SideCollar :=
  (Diffeomorph.prodComm (𝓡∂ 1) (𝓡∂ (m + 1)) (EuclideanHalfSpace 1)
      (BordismB.cylinder (ofOther X)).carrier ∞).trans
    (Manifold.prodCongrDiffeomorph
      ((BordismB.cylinderDiffeomorph (ofOther X)).trans
        ((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 m) (Icc (0 : ℝ) 1) X.carrier ∞).trans
          (Manifold.prodCongrDiffeomorph (Diffeomorph.refl (𝓡 m) X.carrier ∞)
            BordismB.intervalReparam)))
      (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞))

/-- The parameters of the collar of a side, on points. -/
theorem sideDiffeomorph_apply (X : Canon.ClosedOrientedManifold m)
    (p : EuclideanHalfSpace 1 × (BordismB.cylinder (ofOther X)).carrier) :
    sideDiffeomorph X p = (((BordismB.cylinderDiffeomorph (ofOther X) p.2).2,
      BordismB.intervalReparam (BordismB.cylinderDiffeomorph (ofOther X) p.2).1), p.1) :=
  rfl

/-- The change of parameter of `[0, 1]` preserves the official orientation. -/
theorem preserves_intervalReparam :
    (Manifold.Orientation.icc 0 1).Preserves (Manifold.Orientation.icc 0 1)
      BordismB.intervalReparam := by
  rw [← Manifold.Orientation.preserves_toOther_iff, Manifold.Orientation.toOther_icc]
  exact BordismB.isOrientationPreserving_intervalReparam

/-- The change of the parameters of a side reverses the product orientations. -/
theorem preserves_sideDiffeomorph (X : Canon.ClosedOrientedManifold m) :
    (halfLine.prod (BordismB.cylinder (ofOther X)).orientation).Preserves
      (-((ofOther X).orientation.prod (Manifold.Orientation.icc 0 1)).prod halfLine)
      (sideDiffeomorph X) := by
  let C := BordismB.cylinder (ofOther X)
  let D := BordismB.cylinderDiffeomorph (ofOther X)
  let S := Diffeomorph.prodComm (𝓡∂ 1) (𝓡 m) (Icc (0 : ℝ) 1) X.carrier ∞
  let R := Manifold.prodCongrDiffeomorph (Diffeomorph.refl (𝓡 m) X.carrier ∞)
    BordismB.intervalReparam
  have h₁ : (halfLine.prod C.orientation).Preserves (signed (m + 1) (C.orientation.prod halfLine))
      Prod.swap := preserves_swap _ _ (by simp)
  have h₂ : C.orientation.Preserves
      ((Manifold.Orientation.icc 0 1).prod (ofOther X).orientation) D :=
    BordismB.preserves_cylinderDiffeomorph (ofOther X)
  have h₃ : ((Manifold.Orientation.icc 0 1).prod (ofOther X).orientation).Preserves
      (signed m ((ofOther X).orientation.prod (Manifold.Orientation.icc 0 1))) Prod.swap :=
    preserves_swap _ _ (by simp)
  have h₄ : ((ofOther X).orientation.prod (Manifold.Orientation.icc 0 1)).Preserves
      ((ofOther X).orientation.prod (Manifold.Orientation.icc 0 1)) R :=
    Manifold.Orientation.Preserves.prodMap (fun x => Manifold.Orientation.preservesAt_id _ x)
      preserves_intervalReparam mdifferentiable_id
      (BordismB.intervalReparam.mdifferentiable (by simp))
  have h₅ : C.orientation.Preserves
      (signed m ((ofOther X).orientation.prod (Manifold.Orientation.icc 0 1)))
      (D.trans (S.trans R)) := fun x =>
    (((Bordism.preserves_signed_iff m).2 h₄ _).comp (h₃ (D x)) (R.mdifferentiable (by simp) _)
      (S.mdifferentiable (by simp) _)).comp (h₂ x) ((S.trans R).mdifferentiable (by simp) _)
        (D.mdifferentiable (by simp) _)
  have h₆ := (Bordism.preserves_signed_iff (m + 1)).2
    (Manifold.Orientation.Preserves.prodMap h₅
      (fun x => Manifold.Orientation.preservesAt_id halfLine x)
      ((D.trans (S.trans R)).mdifferentiable (by simp)) mdifferentiable_id)
  rw [signed_prod, signed_succ_signed] at h₆
  exact fun x => (h₆ _).comp (h₁ x)
    (((D.trans (S.trans R)).mdifferentiable (by simp)).prodMap mdifferentiable_id _)
    ((Diffeomorph.prodComm (𝓡∂ 1) (𝓡∂ (m + 1)) (EuclideanHalfSpace 1) C.carrier
      ∞).mdifferentiable (by simp) _)

/-- The points of the zero section correspond. -/
theorem image_sideDiffeomorph (X : Canon.ClosedOrientedManifold m) :
    sideDiffeomorph X '' {p | p.1.1 0 = 0} = {p | p.2 = 0} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact Manifold.halfLine_ext hp
  · intro hq
    refine ⟨(sideDiffeomorph X).symm q, ?_, (sideDiffeomorph X).apply_symm_apply q⟩
    have h : ((sideDiffeomorph X).symm q).1 = q.2 :=
      congrArg Prod.snd ((sideDiffeomorph X).apply_symm_apply q)
    show ((sideDiffeomorph X).symm q).1.1 0 = 0
    rw [h, show q.2 = 0 from hq]
    rfl

/-- The points of the zero section correspond, in the other direction. -/
theorem image_sideDiffeomorph_symm (X : Canon.ClosedOrientedManifold m) :
    (sideDiffeomorph X).symm '' {p | p.2 = 0} = {p | p.1.1 0 = 0} := by
  rw [← image_sideDiffeomorph, ← image_comp]
  exact (image_congr fun p _ => (sideDiffeomorph X).symm_apply_apply p).trans (image_id _)

/-- Near the end `0` of a side the official collar of the end is that of the proofs. -/
theorem sideDiffeomorph_inCollar (X : Canon.ClosedOrientedManifold m) {s : EuclideanHalfSpace 1}
    (hs : Manifold.halfLineCoord s ≤ 1 / 16) (t : EuclideanHalfSpace 1) (x : X.carrier) :
    sideDiffeomorph X (t, (BordismB.cylinder (ofOther X)).inCollar (s, x)) =
      (Canon.Manifold.cylinderCollarBot X.carrier (x, s), t) :=
  congrArg (fun u => ((x, u), t)) (BordismB.exists_intervalReparam.choose_spec.2.1 s hs)

/-- Near the end `1` of a side the official collar of the end is that of the proofs. -/
theorem sideDiffeomorph_outCollar (X : Canon.ClosedOrientedManifold m) {s : EuclideanHalfSpace 1}
    (hs : Manifold.halfLineCoord s ≤ 1 / 16) (t : EuclideanHalfSpace 1) (x : X.carrier) :
    sideDiffeomorph X (t, (BordismB.cylinder (ofOther X)).outCollar (s, x)) =
      (Canon.Manifold.cylinderCollarTop X.carrier (x, s), t) :=
  congrArg (fun u => ((x, u), t)) (BordismB.exists_intervalReparam.choose_spec.2.2 s hs)

/-! ### Corners -/

/-- A property that holds when the two half line coordinates at a corner are small holds near every
point of the corner. -/
theorem eventually_of_square {Z : Type} [TopologicalSpace Z]
    {P : (Z × EuclideanHalfSpace 1) × EuclideanHalfSpace 1 → Prop} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ (s t : EuclideanHalfSpace 1) (z : Z), s.1 0 < ε → t.1 0 < ε → P ((z, t), s)) (z : Z) :
    ∀ᶠ q in 𝓝 ((z, (0 : EuclideanHalfSpace 1)), (0 : EuclideanHalfSpace 1)), P q := by
  have h₁ : ∀ᶠ q : (Z × EuclideanHalfSpace 1) × EuclideanHalfSpace 1 in 𝓝 ((z, 0), 0),
      Manifold.halfLineCoord q.2 < ε :=
    (Manifold.continuous_halfLineCoord.comp continuous_snd).continuousAt.eventually_lt
      continuousAt_const (show (0 : EuclideanHalfSpace 1).1 0 < ε from hε)
  have h₂ : ∀ᶠ q : (Z × EuclideanHalfSpace 1) × EuclideanHalfSpace 1 in 𝓝 ((z, 0), 0),
      Manifold.halfLineCoord q.1.2 < ε :=
    (Manifold.continuous_halfLineCoord.comp
      (continuous_snd.comp continuous_fst)).continuousAt.eventually_lt
        continuousAt_const (show (0 : EuclideanHalfSpace 1).1 0 < ε from hε)
  filter_upwards [h₁, h₂] with q hq hq'
  exact h q.2 q.1.2 q.1.1 hq hq'

/-- A property that holds near every point of a compact corner holds when the two half line
coordinates are small. -/
theorem exists_square_of_eventually {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    {P : (Z × EuclideanHalfSpace 1) × EuclideanHalfSpace 1 → Prop}
    (h : ∀ z : Z, ∀ᶠ q in 𝓝 ((z, (0 : EuclideanHalfSpace 1)), (0 : EuclideanHalfSpace 1)), P q) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (s t : EuclideanHalfSpace 1) (z : Z), s.1 0 < ε → t.1 0 < ε → P ((z, t), s) := by
  have hc : Continuous fun q : (ℝ × ℝ) × Z =>
      ((q.2, Manifold.halfLineMk q.1.2), Manifold.halfLineMk q.1.1) :=
    (continuous_snd.prodMk (Manifold.continuous_halfLineMk.comp
      (continuous_snd.comp continuous_fst))).prodMk
      (Manifold.continuous_halfLineMk.comp (continuous_fst.comp continuous_fst))
  have h₁ : ∀ᶠ a : ℝ × ℝ in 𝓝 (0, 0), ∀ z ∈ (univ : Set Z),
      P ((z, Manifold.halfLineMk a.2), Manifold.halfLineMk a.1) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun z _ => ?_
    refine hc.continuousAt.eventually ?_
    show ∀ᶠ q in 𝓝 ((z, Manifold.halfLineMk 0), Manifold.halfLineMk 0), P q
    rw [BordismB.halfLineMk_zero]
    exact h z
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 h₁
  refine ⟨ε, hε, fun s t z hs ht => ?_⟩
  have h₂ := hε' (y := (Manifold.halfLineCoord s, Manifold.halfLineCoord t)) (by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_0_eq_abs, Real.dist_0_eq_abs,
      abs_of_nonneg (Manifold.halfLineCoord_nonneg s),
      abs_of_nonneg (Manifold.halfLineCoord_nonneg t)]
    exact ⟨hs, ht⟩) z (mem_univ z)
  rwa [Manifold.halfLineMk_coord, Manifold.halfLineMk_coord] at h₂

end Published2.Links.CornerBordism

end
