import Canon.Lemmas.FurtherTheory.Disorientation.DisjointUnion
import Canon.Lemmas.Links2.Proofs.Manifold.InvolutionQuotient
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Published2.SphereGluing

/-!
# Gluings along spheres exist

For every family of closed oriented manifolds of positive dimension with pairs of balls there is a
manifold glued along them.  The complement of the centres of the balls is folded by the involution
that exchanges the two balls of every pair, with their collars, by the inversion in the unit sphere.

## Main results

* `Published2.Links.SphereGluing.exists_isGluedBy`.
-/

noncomputable section

open Set Filter Function Topology Metric EuclideanGeometry BordismB
open scoped Manifold ContDiff

namespace Published2.Links.SphereGluing

open FieldTheoryResults.RTDefect FurtherTheory.Disorientation

attribute [local instance] sigmaChartedSpace

private abbrev V (m : ℕ) := EuclideanSpace ℝ (Fin m)

variable {m : ℕ} {ι : Type} {κ : Type*} [Finite ι] [Finite κ] {M : ι → ClosedOrientedManifold m}
  (D : Published2.SphereGluing M κ)

omit [Finite ι] [Finite κ] in
/-- The inversion in the unit sphere is a local diffeomorphism off the centre. -/
theorem isLocalDiffeomorphAt_inversion {x : V m} (hx : x ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 m) (𝓡 m) ∞ (inversion (0 : V m) 1) x := by
  have hne : MapsTo (inversion (0 : V m) 1) {0}ᶜ {0}ᶜ := fun y hy h =>
    hy ((inversion_eq_center one_ne_zero).1 h)
  have hsm : ContMDiffOn (𝓡 m) (𝓡 m) ∞ (inversion (0 : V m) 1) {0}ᶜ := fun y hy =>
    (contDiffAt_const.inversion contDiffAt_const contDiffAt_id hy).contMDiffAt.contMDiffWithinAt
  exact ⟨{ toFun := inversion 0 1
           invFun := inversion 0 1
           source := {0}ᶜ
           target := {0}ᶜ
           map_source' := hne
           map_target' := hne
           left_inv' := fun x _ => inversion_inversion 0 one_ne_zero x
           right_inv' := fun x _ => inversion_inversion 0 one_ne_zero x
           open_source := isOpen_compl_singleton
           open_target := isOpen_compl_singleton
           contMDiffOn_toFun := hsm
           contMDiffOn_invFun := hsm }, hx, fun _ _ => rfl⟩

omit [Finite ι] in
/-- The members of the family are open in the disjoint union, with their smooth structure. -/
theorem isLocalDiffeomorph_mk (i : ι) : IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞
    fun x : (M i).carrier => (⟨i, x⟩ : Σ i, (M i).carrier) :=
  isLocalDiffeomorph_sigmaMk (fun i => (M i).carrier) (𝓡 m) i

instance : IsManifold (𝓡 m) ∞ (Σ i, (M i).carrier) :=
  isManifold_sigmaChartedSpace (fun i => (M i).carrier) (𝓡 m)

/-- The orientation of the space that a ball preserves. -/
def ballOrientation (m : ℕ) (s : Bool) : Manifold.Orientation (𝓡 m) (EuclideanSpace ℝ (Fin m)) :=
  cond s (.euclidean m) (-.euclidean m)

/-- Every ball is an open embedding into one of the manifolds. -/
theorem exists_piece (k : κ) (s : Bool) : ∃ (i : ι) (b : V m → (M i).carrier),
    D.ball k s = Sigma.mk i ∘ b ∧ IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ b ∧
      (ballOrientation m s).Preserves (M i).orientation b := by
  cases s
  · obtain ⟨i, b, h, hb, hb'⟩ := D.reverses_ball k
    exact ⟨i, b, h, hb, fun u => Manifold.Orientation.preservesAt_neg_left_iff.2 (hb' u)⟩
  · exact D.preserves_ball k

/-- The balls are local diffeomorphisms into the disjoint union. -/
theorem isLocalDiffeomorph_ball (k : κ) (s : Bool) :
    IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ (D.ball k s) := by
  obtain ⟨i, b, h, hb, -⟩ := exists_piece D k s
  rw [h]
  exact fun u => (hb u).comp _ _ (isLocalDiffeomorph_mk i (b u))

variable (M) in
/-- The orientation of the disjoint union. -/
abbrev unionOrientation : Manifold.Orientation (𝓡 m) (Σ i, (M i).carrier) :=
  sigmaOrientation fun i => (M i).orientation

/-- The balls preserve their orientations. -/
theorem preserves_ball (k : κ) (s : Bool) :
    (ballOrientation m s).Preserves (unionOrientation M) (D.ball k s) := by
  obtain ⟨i, b, h, hb, hb'⟩ := exists_piece D k s
  rw [h]
  exact fun u => Manifold.Orientation.PreservesAt.comp
    (preserves_sigmaMk (fun i => (M i).orientation) i (b u)) (hb' u)
    ((isLocalDiffeomorph_mk i _).mdifferentiableAt (by simp)) ((hb u).mdifferentiableAt (by simp))

/-- The inversion exchanges the orientations of the two balls of a pair. -/
theorem preservesAt_inversion (s : Bool) {u : V m} (hu : u ≠ 0) :
    (ballOrientation m s).PreservesAt (ballOrientation m !s) (inversion 0 1) u := by
  have h := Manifold.Orientation.preservesAt_neg_inversion (E := V m)
    (Orientation.reindex ℝ (V m) (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m)).symm)
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.orientation) hu
  cases s
  · exact Manifold.Orientation.preservesAt_neg_left_iff.2 h
  · exact h

/-- The exchange of the two balls of every pair, with their collars, by the inversion in the unit
sphere. -/
def exchange : (Σ i, (M i).carrier) → Σ i, (M i).carrier :=
  extend (fun p : κ × Bool × V m => D.ball p.1 p.2.1 p.2.2)
    (fun p => D.ball p.1 (!p.2.1) (inversion 0 1 p.2.2)) id

/-- The exchange on the balls. -/
theorem exchange_ball (k : κ) (s : Bool) (u : V m) :
    exchange D (D.ball k s u) = D.ball k (!s) (inversion 0 1 u) :=
  D.injective_ball.extend_apply _ _ (k, s, u)

/-- The exchange is an involution. -/
theorem exchange_exchange (x : Σ i, (M i).carrier) : exchange D (exchange D x) = x := by
  by_cases h : ∃ p : κ × Bool × V m, D.ball p.1 p.2.1 p.2.2 = x
  · obtain ⟨⟨k, s, u⟩, rfl⟩ := h
    rw [exchange_ball, exchange_ball, Bool.not_not, inversion_inversion 0 one_ne_zero]
  · have : exchange D x = x := extend_apply' _ _ _ h
    rw [this, this]

/-- Off the centres the exchange is a local diffeomorphism that preserves orientation. -/
theorem isLocalDiffeomorphAt_exchange (k : κ) (s : Bool) {u : V m} (hu : u ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 m) (𝓡 m) ∞ (exchange D) (D.ball k s u) ∧
      (unionOrientation M).PreservesAt (unionOrientation M) (exchange D) (D.ball k s u) := by
  have e : exchange D ∘ D.ball k s = D.ball k (!s) ∘ inversion 0 1 :=
    funext fun v => exchange_ball D k s v
  have hd : IsLocalDiffeomorphAt (𝓡 m) (𝓡 m) ∞ (exchange D) (D.ball k s u) :=
    Manifold.isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorph_ball D k s u)
      (e ▸ (isLocalDiffeomorphAt_inversion hu).comp _ _ (isLocalDiffeomorph_ball D k (!s) _))
  refine ⟨hd, Manifold.Orientation.PreservesAt.of_comp_right (preserves_ball D k s u) (e ▸ ?_)
    (hd.mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_ball D k s u).mdifferentiableAt (by simp))⟩
  exact (preserves_ball D k (!s) _).comp (preservesAt_inversion s hu)
    ((isLocalDiffeomorph_ball D k (!s) _).mdifferentiableAt (by simp))
    ((isLocalDiffeomorphAt_inversion hu).mdifferentiableAt (by simp))

/-- The disjoint union without the centres of the balls. -/
def punctured : TopologicalSpace.Opens (Σ i, (M i).carrier) where
  carrier := {x | ∀ k s, D.ball k s 0 ≠ x}
  is_open' := by
    have : {x | ∀ k s, D.ball k s 0 ≠ x} = (range fun p : κ × Bool => D.ball p.1 p.2 0)ᶜ := by
      ext; simp
    rw [this]
    exact (finite_range _).isClosed.isOpen_compl

/-- The centre is the only point of a ball that is removed. -/
theorem ball_mem_punctured {k : κ} {s : Bool} {u : V m} : D.ball k s u ∈ punctured D ↔ u ≠ 0 := by
  refine ⟨fun h hu => h k s (by rw [hu]), fun hu k' s' e => hu ?_⟩
  exact (congrArg (fun p => p.2.2) (D.injective_ball (a₁ := (k', s', 0)) (a₂ := (k, s, u)) e)).symm

/-- The exchange keeps the complement of the centres. -/
theorem exchange_mem {x : Σ i, (M i).carrier} (hx : x ∈ punctured D) :
    exchange D x ∈ punctured D := fun k s e => hx k (!s) <| by
  rw [← exchange_exchange D x, ← e, exchange_ball, inversion_self]

/-- **Gluings along spheres exist** in positive dimension. -/
theorem exists_isGluedBy [NeZero m] :
    ∃ (P : ClosedOrientedManifold m) (j : (Σ i, (M i).carrier) → P.carrier), D.IsGluedBy P j := by
  classical
  let X := punctured D
  let τ : X → X := fun x => ⟨exchange D x, exchange_mem D x.2⟩
  let W : Set X := {x | ∃ k s u, D.ball k s u = x}
  have hn : ∀ {k s u} {x : X}, D.ball k s u = x → u ≠ 0 := fun {k s u x} h =>
    (ball_mem_punctured D).1 (h ▸ x.2)
  have hτ : ∀ {k s u} {x : X}, D.ball k s u = x → (τ x : Σ i, (M i).carrier) =
      D.ball k (!s) (inversion 0 1 u) := fun h =>
    (congrArg (exchange D) h).symm.trans (exchange_ball D _ _ _)
  have hWo : IsOpen W := by
    have e : W = Subtype.val ⁻¹' ⋃ (k) (s), range (D.ball k s) := by ext; simp [W]
    rw [e]
    exact (isOpen_iUnion fun k => isOpen_iUnion fun s =>
      (isLocalDiffeomorph_ball D k s).isOpen_range).preimage continuous_subtype_val
  have hττ : ∀ x, τ (τ x) = x := fun x => Subtype.ext (exchange_exchange D x)
  have hτW : MapsTo τ W W := fun x ⟨k, s, u, h⟩ => ⟨k, !s, inversion 0 1 u, (hτ h).symm⟩
  have hval := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 m) (n := ∞) X
  have hτd : ∀ x ∈ W, IsLocalDiffeomorphAt (𝓡 m) (𝓡 m) ∞ τ x ∧
      ((unionOrientation M).restrictOpens X).PreservesAt ((unionOrientation M).restrictOpens X)
        τ x := by
    rintro x ⟨k, s, u, h⟩
    obtain ⟨h1, h2⟩ := h ▸ isLocalDiffeomorphAt_exchange D k s (hn h)
    have hd : IsLocalDiffeomorphAt (𝓡 m) (𝓡 m) ∞ τ x :=
      Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective (hval _)
        ((hval x).comp _ _ h1)
    exact ⟨hd, Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
      (Manifold.Orientation.restrictOpens_preserves _ X _)
      (Manifold.Orientation.PreservesAt.comp (f := Subtype.val) h2
        (Manifold.Orientation.restrictOpens_preserves _ X x) (h1.mdifferentiableAt (by simp))
        ((hval x).mdifferentiableAt (by simp)))
      ((hval _).mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))⟩
  -- the graph is closed
  have hnorm : ∀ u : V m, ‖inversion 0 1 u‖ = ‖u‖⁻¹ := fun u => by
    simpa using dist_inversion_center (0 : V m) u 1
  let C : Set X := Subtype.val ⁻¹' ⋃ (k) (s), D.ball k s '' closedBall 0 1
  have hmemC : ∀ {x : X}, x ∈ C ↔ ∃ k s u, ‖u‖ ≤ 1 ∧ D.ball k s u = x := by simp [C]
  have hC : IsClosed C := (isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun s =>
    ((isCompact_closedBall _ _).image
      (isLocalDiffeomorph_ball D k s).contMDiff.continuous).isClosed).preimage
      continuous_subtype_val
  have hCW : C ⊆ W := fun x hx =>
    let ⟨k, s, u, _, h⟩ := hmemC.1 hx
    ⟨k, s, u, h⟩
  have hCτ : ∀ x ∈ W, x ∈ C ∨ τ x ∈ C := by
    rintro x ⟨k, s, u, h⟩
    rcases le_total ‖u‖ 1 with hu | hu
    · exact .inl (hmemC.2 ⟨k, s, u, hu, h⟩)
    · exact .inr (hmemC.2 ⟨k, !s, _, (hnorm u).trans_le (inv_le_one_of_one_le₀ hu), (hτ h).symm⟩)
  have hgraph : IsClosed {p : X × X | p.1 ∈ C ∧ τ p.1 = p.2} := by
    have hc : ContinuousOn (fun p : X × X => (τ p.1, p.2)) (C ×ˢ univ) := fun p hp =>
      (((hτd _ (hCW hp.1)).1.contMDiffAt.continuousAt.comp continuous_fst.continuousAt).prodMk
        continuous_snd.continuousAt).continuousWithinAt
    convert hc.preimage_isClosed_of_isClosed (hC.prod isClosed_univ) isClosed_diagonal using 1
    ext p
    simp [and_comm]
  have hcl : IsClosed {p : X × X | p.1 ∈ W ∧ τ p.1 = p.2} := by
    convert hgraph.union (hgraph.preimage continuous_swap) using 1
    ext ⟨x, y⟩
    constructor
    · rintro ⟨hx, (h : τ x = y)⟩
      subst h
      exact (hCτ x hx).imp (fun h => ⟨h, rfl⟩) fun h => ⟨h, hττ x⟩
    · rintro (⟨hx, (h : τ x = y)⟩ | ⟨hy, (h : τ y = x)⟩) <;> subst h
      exacts [⟨hCW hx, rfl⟩, ⟨hτW (hCW hy), hττ y⟩]
  -- a compact part meets every class
  let K : Set X := Subtype.val ⁻¹' (⋃ (k) (s), D.ball k s '' ball 0 1)ᶜ
  have hmemK : ∀ {x : X}, x ∉ K ↔ ∃ k s u, ‖u‖ < 1 ∧ D.ball k s u = x := by
    simp only [K, mem_preimage, mem_compl_iff, not_not, mem_iUnion, mem_image, mem_ball_zero_iff,
      implies_true]
  have hK : IsCompact K := by
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
    · exact (isOpen_iUnion fun k => isOpen_iUnion fun s =>
        (isLocalDiffeomorph_ball D k s).isOpenMap _ isOpen_ball).isClosed_compl.isCompact
    · intro x hx
      refine ⟨⟨x, fun k s e => hx ?_⟩, rfl⟩
      exact mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨s, 0, mem_ball_self one_pos, e⟩⟩
  have hKW : ∀ x ∉ K, x ∈ W ∧ τ x ∈ K := by
    intro x hx
    obtain ⟨k, s, u, hu, h⟩ := hmemK.1 hx
    refine ⟨⟨k, s, u, h⟩, by_contra fun hc => ?_⟩
    obtain ⟨k', s', u', hu', h'⟩ := hmemK.1 hc
    obtain rfl : u' = inversion 0 1 u := congrArg (fun p => p.2.2)
      (D.injective_ball (a₁ := (k', s', u')) (a₂ := (k, !s, _)) (h'.trans (hτ h)))
    rw [hnorm, inv_lt_one₀ (norm_pos_iff.2 (hn h))] at hu'
    exact hu.not_gt hu'
  obtain ⟨P, f, hf, ho, hs, he⟩ := InvolutionQuotient.exists_quotient _ hWo hτW
    (fun x _ => hττ x) (by
      rintro x ⟨k, s, u, h⟩ e
      have := congrArg (fun p => p.2.1) (D.injective_ball (a₁ := (k, s, u)) (a₂ := (k, !s, _))
        (h.trans ((congrArg Subtype.val e).symm.trans (hτ h))))
      cases s <;> simp at this) hτd hcl hK hKW
  have hX : Nonempty (Σ i, (M i).carrier) → Nonempty X := by
    rintro ⟨x⟩
    by_cases hx : x ∈ X
    · exact ⟨⟨x, hx⟩⟩
    · obtain ⟨k, s, -⟩ : ∃ k s, D.ball k s 0 = x :=
        by_contra fun h => hx fun k s e => h ⟨k, s, e⟩
      obtain ⟨v, hv⟩ := exists_ne (0 : V m)
      exact ⟨⟨D.ball k s v, (ball_mem_punctured D).2 hv⟩⟩
  let j : (Σ i, (M i).carrier) → P.carrier := fun x =>
    if h : x ∈ X then f ⟨x, h⟩ else f (hX ⟨x⟩).some
  have hj : ∀ x : X, j x = f x := fun x => dif_pos x.2
  refine ⟨P, j, fun i x hx => ?_, fun y => ?_, fun p q hp hq => ?_⟩
  · have hd : IsLocalDiffeomorphAt (𝓡 m) (𝓡 m) ∞ j ⟨i, x⟩ :=
      Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j := Subtype.val) (w := ⟨⟨i, x⟩, hx⟩)
        (hval _) (hf _) (.of_forall hj)
    have ho' : (unionOrientation M).PreservesAt P.orientation j ⟨i, x⟩ :=
      Manifold.Orientation.PreservesAt.of_comp_right (j := Subtype.val) (w := ⟨⟨i, x⟩, hx⟩)
        (Manifold.Orientation.restrictOpens_preserves _ X _)
        (by rw [show j ∘ Subtype.val = f from funext hj]; exact ho _)
        (hd.mdifferentiableAt (by simp)) ((hval _).mdifferentiableAt (by simp))
    exact ⟨(isLocalDiffeomorph_mk i x).comp _ _ hd,
      ho'.comp (preserves_sigmaMk (fun i => (M i).orientation) i x)
        (hd.mdifferentiableAt (by simp)) ((isLocalDiffeomorph_mk i x).mdifferentiableAt (by simp))⟩
  · obtain ⟨x, rfl⟩ := hs y
    exact ⟨x, x.2, hj x⟩
  · rw [hj ⟨p, hp⟩, hj ⟨q, hq⟩, he]
    constructor
    · rintro (h | ⟨⟨k, s, u, h⟩, e⟩)
      · exact .inl (congrArg Subtype.val h)
      · exact .inr ⟨k, s, u, h.symm, (congrArg Subtype.val e).symm.trans (hτ h)⟩
    · rintro (rfl | ⟨k, s, u, h, h'⟩)
      · exact .inl rfl
      · exact .inr ⟨⟨k, s, u, h.symm⟩, Subtype.ext ((hτ h.symm).trans h'.symm)⟩

end Published2.Links.SphereGluing
