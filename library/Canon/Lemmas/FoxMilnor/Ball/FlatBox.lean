/-
The product box of a flat chart of a disc.
-/
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Lemmas.TopManifold.SubtypeChart

/-!
# The product box of a flat chart of a disc

Let `D` be a subset of a space `X` with a homeomorphism `h` from the closed unit disc onto `D`,
and let `Φ` be a chart of `X` with values in `ℝ⁴` that carries the part of `D` in its domain onto
the part of the coordinate plane `ℝ² × 0` in its image.  Near an interior point `h q` of the disc
in the domain of `Φ`, and inside any given open subset `T` of the image of `Φ` around `Φ (h q)`,
the chart gives a *product box*: an open set `B` of `X` with `B ∩ D = h (ball q ε)` and a
homeomorphism of `ball q ε × ball 0 r` onto `B` that carries `ball q ε × (ball 0 r ∖ 0)` onto
`B ∖ D`.  The box consists of the points `Φ⁻¹ (Φ (h z) + (0, 0, v))` with `z` in `ball q ε` and
`v` in `ball 0 r`: the disc is reparametrised by `h`, the normal coordinates are those of `Φ`.

## Main results

* `FoxMilnor.exists_box_of_flat_chart`: the product box of a flat chart at an interior point of a
  disc.
-/

open Set Metric TopManifold Topology

namespace FoxMilnor

/-- **The product box of a flat chart of a disc.**  Let `h` be a homeomorphism from the closed
unit disc onto a subset `D` of `X`, and `Φ` a chart of `X` with values in `ℝ⁴` that carries the
part of `D` in its domain onto the part of the plane `ℝ² × 0` in its image.  Let `q` be an
interior point of the disc with `h q` in the domain of `Φ`, and `T` an open subset of the image
of `Φ` that contains `Φ (h q)`.  Then there are radii `ε` and `r` and an open set `B` of `X`
which meets `D` in the image of the disc of radius `ε` around `q`, whose part off `D` lies in
`Φ⁻¹ (T ∖ ℝ² × 0)`, and such that `B` is homeomorphic to `ball q ε × ball 0 r` and `B ∖ D` to
`ball q ε × (ball 0 r ∖ 0)`. -/
theorem exists_box_of_flat_chart {X : Type} [TopologicalSpace X] {D : Set X}
    (h : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ D)
    (Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4)))
    (hΦ : Φ '' (Φ.source ∩ D) = Φ.target ∩ coordPlane 4 2)
    (q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hq : ‖(q : EuclideanSpace ℝ (Fin 2))‖ < 1) (hqΦ : ((h q : D) : X) ∈ Φ.source)
    {T : Set (EuclideanSpace ℝ (Fin 4))} (hT : IsOpen T) (hqT : Φ (h q : D) ∈ T)
    (hTΦ : T ⊆ Φ.target) :
    ∃ (ε r : ℝ) (B : Set X), 0 < ε ∧ ‖(q : EuclideanSpace ℝ (Fin 2))‖ + ε < 1 ∧ 0 < r ∧
      IsOpen B ∧
      B ∩ D = (fun z => ((h z : D) : X)) ''
        {z | ‖(z : EuclideanSpace ℝ (Fin 2)) - q‖ < ε} ∧
      B \ D ⊆ Φ.symm '' (T \ coordPlane 4 2) ∧
      Nonempty (↥(ball (q : EuclideanSpace ℝ (Fin 2)) ε) ×
        ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) r) ≃ₜ ↥B) ∧
      Nonempty (↥(ball (q : EuclideanSpace ℝ (Fin 2)) ε) ×
        ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0}) ≃ₜ ↥(B \ D)) := by
  -- the coordinates `ℝ² × ℝ²` on `ℝ⁴`, in which the plane is the set of the points `(a, 0)`
  obtain ⟨E, hE⟩ : ∃ E : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ≃ₜ
      EuclideanSpace ℝ (Fin 4), ∀ a b, E (a, b) ∈ coordPlane 4 2 ↔ b = 0 :=
    ⟨euclideanAppend 2 2, euclideanAppend_mem_coordPlane⟩
  have hmem : ∀ x ∈ Φ.source, x ∈ D ↔ Φ x ∈ coordPlane 4 2 := fun x hx =>
    mem_iff_of_image_source_inter_eq Φ hΦ hx
  -- the disc, as a map to `X`
  set g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → X := fun z => ((h z : D) : X) with hg
  have hgc : Continuous g := continuous_subtype_val.comp h.continuous
  have hgD : ∀ z, g z ∈ D := fun z => (h z).2
  -- in the coordinates `E`, the image under `Φ` of a point of the disc is `(a, 0)`
  have hκ : ∀ z, g z ∈ Φ.source → E ((E.symm (Φ (g z))).1, 0) = Φ (g z) := by
    intro z hz
    have h1 : E (E.symm (Φ (g z))) ∈ coordPlane 4 2 := by
      rw [E.apply_symm_apply]
      exact (hmem _ hz).1 (hgD z)
    have h2 : (E.symm (Φ (g z))).2 = 0 := (hE _ _).1 h1
    rw [← h2]
    exact E.apply_symm_apply _
  -- a product neighbourhood of `Φ (h q)` inside `T`
  have h0T : ((E.symm (Φ (g q))).1, (0 : EuclideanSpace ℝ (Fin 2))) ∈ E ⁻¹' T := by
    rw [mem_preimage, hκ q hqΦ]
    exact hqT
  obtain ⟨U, V, hU, hV, hqU, h0V, hUV⟩ := isOpen_prod_iff.1 (hT.preimage E.continuous) _ _ h0T
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV 0 h0V
  -- a disc around `q` that `Φ ∘ h` maps into the neighbourhood
  have hWo : IsOpen (g ⁻¹' (Φ.source ∩ Φ ⁻¹' (E.symm ⁻¹' (U ×ˢ univ)))) :=
    (Φ.isOpen_inter_preimage ((hU.prod isOpen_univ).preimage E.symm.continuous)).preimage hgc
  obtain ⟨ε₁, hε₁, hε₁W⟩ := Metric.isOpen_iff.1 hWo q ⟨hqΦ, hqU, mem_univ _⟩
  set ε : ℝ := min ε₁ ((1 - ‖(q : EuclideanSpace ℝ (Fin 2))‖) / 2) with hε
  have hε0 : 0 < ε := lt_min hε₁ (by linarith)
  have hεq : ‖(q : EuclideanSpace ℝ (Fin 2))‖ + ε < 1 := by
    have := min_le_right ε₁ ((1 - ‖(q : EuclideanSpace ℝ (Fin 2))‖) / 2)
    linarith
  set S : Set (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {z | ‖(z : EuclideanSpace ℝ (Fin 2)) - q‖ < ε} with hS
  have hSo : IsOpen S := by
    have : S = ball q ε := by
      ext z
      rw [mem_ball, Subtype.dist_eq, dist_eq_norm]
      rfl
    rw [this]
    exact isOpen_ball
  have hSW : ∀ z ∈ S, g z ∈ Φ.source ∧ (E.symm (Φ (g z))).1 ∈ U := by
    intro z hz
    have hz' : z ∈ ball q ε₁ := by
      rw [mem_ball, Subtype.dist_eq, dist_eq_norm]
      exact lt_of_lt_of_le hz (min_le_left _ _)
    obtain ⟨h1, h2, -⟩ := hε₁W hz'
    exact ⟨h1, h2⟩
  -- the image of the small disc is the part of `D` in an open subset of the domain of `Φ`
  obtain ⟨O, hO, hOS⟩ := isOpen_induced_iff.1 (h.isOpen_image.2 hSo)
  have hOD : ∀ x ∈ D, x ∈ O ↔ ∃ z ∈ S, g z = x := by
    intro x hx
    have : (⟨x, hx⟩ : D) ∈ Subtype.val ⁻¹' O ↔ (⟨x, hx⟩ : D) ∈ h '' S := by rw [hOS]
    rw [mem_preimage] at this
    rw [this]
    constructor
    · rintro ⟨z, hz, hzx⟩
      exact ⟨z, hz, congrArg Subtype.val hzx⟩
    · rintro ⟨z, hz, hzx⟩
      exact ⟨z, hz, Subtype.ext hzx⟩
  have hO₁ : IsOpen (Φ '' (O ∩ Φ.source)) :=
    Φ.isOpen_image_of_subset_source (hO.inter Φ.open_source) inter_subset_right
  have hA : ∀ y ∈ coordPlane 4 2, y ∈ Φ '' (O ∩ Φ.source) ↔ ∃ z ∈ S, Φ (g z) = y := by
    intro y hy
    constructor
    · rintro ⟨x, ⟨hxO, hxs⟩, rfl⟩
      obtain ⟨z, hz, hzx⟩ := (hOD x ((hmem x hxs).2 hy)).1 hxO
      exact ⟨z, hz, by rw [hzx]⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨g z, ⟨(hOD _ (hgD z)).2 ⟨z, hz, rfl⟩, (hSW z hz).1⟩, rfl⟩
  -- the base of the box, an open subset of `ℝ²`
  set A : Set (EuclideanSpace ℝ (Fin 2)) := {a | E (a, 0) ∈ Φ '' (O ∩ Φ.source)} with hAdef
  have hAo : IsOpen A :=
    hO₁.preimage (E.continuous.comp (continuous_id.prodMk continuous_const))
  have hA' : ∀ a, a ∈ A ↔ ∃ z ∈ S, Φ (g z) = E (a, 0) := fun a => hA _ ((hE a 0).2 rfl)
  have hAU : A ⊆ U := by
    intro a ha
    obtain ⟨z, hz, hza⟩ := (hA' a).1 ha
    have := (hSW z hz).2
    rwa [hza, E.symm_apply_apply] at this
  have hκA : ∀ z ∈ S, (E.symm (Φ (g z))).1 ∈ A := fun z hz =>
    (hA' _).2 ⟨z, hz, (hκ z (hSW z hz).1).symm⟩
  -- the box in the coordinates of the chart
  have hBxT : E '' (A ×ˢ ball 0 r) ⊆ T := by
    rintro _ ⟨⟨a, v⟩, ⟨ha, hv⟩, rfl⟩
    exact hUV ⟨hAU ha, hrV hv⟩
  have hBxo : IsOpen (E '' (A ×ˢ ball 0 r)) := E.isOpen_image.2 (hAo.prod isOpen_ball)
  have hBxΦ : E '' (A ×ˢ ball 0 r) ⊆ Φ.target := hBxT.trans hTΦ
  -- a point of the box over the plane comes from the small disc
  have hplane : ∀ a ∈ A, ∃ z ∈ S, Φ.symm (E (a, 0)) = g z := by
    intro a ha
    obtain ⟨z, hz, hza⟩ := (hA' a).1 ha
    exact ⟨z, hz, by rw [← hza, Φ.left_inv (hSW z hz).1]⟩
  -- the points of the box off the plane are the points of the box off `D`
  have hoff : ∀ a ∈ A, ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r,
      (Φ.symm (E (a, v)) ∈ D ↔ v = 0) := by
    intro a ha v hv
    have hy : E (a, v) ∈ Φ.target := hBxΦ ⟨(a, v), ⟨ha, hv⟩, rfl⟩
    rw [hmem _ (Φ.map_target hy), Φ.right_inv hy, hE]
  -- the reparametrisation of the base of the box by the small disc
  have hball : ∀ z ∈ ball (q : EuclideanSpace ℝ (Fin 2)) ε,
      z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro z hz
    rw [mem_closedBall, dist_zero_right]
    rw [mem_ball, dist_eq_norm] at hz
    have := norm_le_insert' z (q : EuclideanSpace ℝ (Fin 2))
    linarith
  set ι : ball (q : EuclideanSpace ℝ (Fin 2)) ε → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun z => ⟨z.1, hball z.1 z.2⟩ with hι
  have hιc : Continuous ι := continuous_subtype_val.subtype_mk _
  have hιS : ∀ z, ι z ∈ S := fun z => by
    have := z.2
    rw [mem_ball, dist_eq_norm] at this
    exact this
  have hD' : ∀ a : A, Φ.symm (E (a.1, 0)) ∈ D := fun a => by
    obtain ⟨z, -, hz⟩ := hplane a.1 a.2
    rw [hz]
    exact hgD z
  have hsymm : ∀ (x : X) (hx : x ∈ D) (z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      x = g z → h.symm ⟨x, hx⟩ = z := by
    intro x hx z hxz
    subst hxz
    exact h.symm_apply_eq.2 (Subtype.ext rfl)
  have hAΦ : ∀ a ∈ A, E (a, 0) ∈ Φ.target := fun a ha =>
    hBxΦ ⟨(a, 0), ⟨ha, mem_ball_self hr⟩, rfl⟩
  have hinv : ∀ a : A, (h.symm ⟨Φ.symm (E (a.1, 0)), hD' a⟩ :
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).1 ∈ ball (q : EuclideanSpace ℝ (Fin 2)) ε := by
    intro a
    obtain ⟨z, hz, hza⟩ := hplane a.1 a.2
    rw [hsymm _ (hD' a) z hza, mem_ball, dist_eq_norm]
    exact hz
  let e₁ : ball (q : EuclideanSpace ℝ (Fin 2)) ε ≃ₜ A :=
    { toFun := fun z => ⟨(E.symm (Φ (g (ι z)))).1, hκA _ (hιS z)⟩
      invFun := fun a => ⟨(h.symm ⟨Φ.symm (E (a.1, 0)), hD' a⟩ :
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).1, hinv a⟩
      left_inv := fun z => by
        refine Subtype.ext ?_
        have h1 : Φ.symm (E ((E.symm (Φ (g (ι z)))).1, 0)) = g (ι z) := by
          rw [hκ _ (hSW _ (hιS z)).1, Φ.left_inv (hSW _ (hιS z)).1]
        change (h.symm ⟨Φ.symm (E ((E.symm (Φ (g (ι z)))).1, 0)), _⟩ :
          closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).1 = z.1
        rw [hsymm _ _ (ι z) h1]
      right_inv := fun a => by
        refine Subtype.ext ?_
        change (E.symm (Φ (g (ι ⟨(h.symm ⟨Φ.symm (E (a.1, 0)), hD' a⟩ :
          closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).1, hinv a⟩)))).1 = a.1
        have h1 : ι ⟨(h.symm ⟨Φ.symm (E (a.1, 0)), hD' a⟩ :
            closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).1, hinv a⟩ =
              h.symm ⟨Φ.symm (E (a.1, 0)), hD' a⟩ := Subtype.ext rfl
        have h2 : g (h.symm ⟨Φ.symm (E (a.1, 0)), hD' a⟩) = Φ.symm (E (a.1, 0)) := by
          change ((h (h.symm ⟨Φ.symm (E (a.1, 0)), hD' a⟩) : D) : X) = _
          rw [h.apply_symm_apply]
        rw [h1, h2, Φ.right_inv (hAΦ a.1 a.2), E.symm_apply_apply]
      continuous_toFun := (continuous_fst.comp (E.symm.continuous.comp
        (Φ.continuousOn.comp_continuous (hgc.comp hιc) fun z => (hSW _ (hιS z)).1))).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp (h.symm.continuous.comp
        ((Φ.continuousOn_symm.comp_continuous
          (E.continuous.comp (continuous_subtype_val.prodMk continuous_const))
          fun a : A => hAΦ a.1 a.2).subtype_mk _))).subtype_mk _ }
  refine ⟨ε, r, Φ.symm '' (E '' (A ×ˢ ball 0 r)), hε0, hεq, hr,
    Φ.isOpen_image_symm_of_subset_target hBxo hBxΦ, ?_, ?_, ?_, ?_⟩
  · -- the box meets `D` in the image of the small disc
    ext x
    constructor
    · rintro ⟨⟨_, ⟨⟨a, v⟩, ⟨ha, hv⟩, rfl⟩, rfl⟩, hxD⟩
      have hv0 : v = 0 := (hoff a ha v hv).1 hxD
      subst hv0
      obtain ⟨z, hz, hzx⟩ := hplane a ha
      exact ⟨z, hz, hzx.symm⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨Φ (g z), ⟨((E.symm (Φ (g z))).1, 0), ⟨hκA z hz, mem_ball_self hr⟩,
        hκ z (hSW z hz).1⟩, Φ.left_inv (hSW z hz).1⟩, hgD z⟩
  · -- off `D` the box lies over the complement of the plane in `T`
    rintro _ ⟨⟨_, ⟨⟨a, v⟩, ⟨ha, hv⟩, rfl⟩, rfl⟩, hxD⟩
    refine ⟨E (a, v), ⟨hBxT ⟨(a, v), ⟨ha, hv⟩, rfl⟩, fun hP => hxD ?_⟩, rfl⟩
    exact (hoff a ha v hv).2 ((hE a v).1 hP)
  · -- the box is a product
    exact ⟨(e₁.prodCongr (Homeomorph.refl _)).trans
      ((Homeomorph.Set.prod A (ball 0 r)).symm.trans
        ((E.image _).trans (Φ.symm.homeomorphOfImageSubsetSource hBxΦ rfl)))⟩
  · -- the part of the box off `D` is the product with the punctured disc
    have hsub : E '' (A ×ˢ (ball 0 r \ {0})) ⊆ E '' (A ×ˢ ball 0 r) :=
      image_mono (prod_mono subset_rfl sdiff_subset)
    have himage : Φ.symm '' (E '' (A ×ˢ (ball 0 r \ {0}))) =
        Φ.symm '' (E '' (A ×ˢ ball 0 r)) \ D := by
      ext x
      constructor
      · rintro ⟨_, ⟨⟨a, v⟩, ⟨ha, hv, hv0⟩, rfl⟩, rfl⟩
        exact ⟨⟨_, ⟨(a, v), ⟨ha, hv⟩, rfl⟩, rfl⟩, fun hD => hv0 ((hoff a ha v hv).1 hD)⟩
      · rintro ⟨⟨_, ⟨⟨a, v⟩, ⟨ha, hv⟩, rfl⟩, rfl⟩, hxD⟩
        exact ⟨_, ⟨(a, v), ⟨ha, hv, fun hv0 => hxD ((hoff a ha v hv).2 hv0)⟩, rfl⟩, rfl⟩
    exact ⟨(e₁.prodCongr (Homeomorph.refl _)).trans
      ((Homeomorph.Set.prod A (ball 0 r \ {0})).symm.trans
        ((E.image _).trans (Φ.symm.homeomorphOfImageSubsetSource (hsub.trans hBxΦ) himage)))⟩

end FoxMilnor
