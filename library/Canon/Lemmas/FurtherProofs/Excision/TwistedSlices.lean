/-
Isomorphisms over the standard cobordism which lift to determinant one off the hypersurfaces.
-/
import Canon.Lemmas.FurtherProofs.Excision.CollarFunctions
import Canon.Lemmas.FurtherProofs.Excision.EndCurves
import Canon.Lemmas.FurtherProofs.Excision.StandardFrame.Sides
import Canon.Lemmas.FurtherProofs.Excision.TwistedTori

/-!
# Isomorphisms twisted by the duals of the hypersurfaces of the standard cobordism

The hypersurfaces of the standard cobordism of an excision are the products of the line with the
push-offs of the two tori.  The parts of the collars on one side of the tori are collars of the
push-offs, and the line times one of them is a collar of a hypersurface.

## Main definition

* `FarTopology.Excision.TorusExcision.StandardCobordism.sliceCollar`: the collars.

## Main result

* `FarTopology.Excision.isTwistedIso_slices_iff`
-/

open scoped Manifold
open Set Topology InstantonWeb

namespace FarTopology.Excision

variable {X X' : TwistedLink} {D : TorusExcision X X'}

namespace TorusExcision.StandardCobordism

variable (S : D.StandardCobordism)

/-- The first piece is open. -/
theorem isOpen_image_body {U : Set (ℝ × X.Y)} (hU : IsOpen U) (h : U ⊆ univ ×ˢ D.toriᶜ) :
    IsOpen (S.body '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  rw [← S.isLocalDiffeomorphOn_body.isLocalHomeomorphOn.map_nhds_eq (h hp)]
  exact Filter.image_mem_map (hU.mem_nhds hp)

/-- The line times a closed set off the tori is closed. -/
theorem isClosed_image_body {C : Set X.Y} (hC : IsClosed C) (h : Disjoint C D.tori) :
    IsClosed (S.body '' (univ ×ˢ C)) := by
  have h1 : ∀ ⦃y⦄, y ∈ C → y ∉ D.tori := disjoint_left.1 h
  have h2 : (S.body '' (univ ×ˢ C))ᶜ = S.body '' (univ ×ˢ (D.toriᶜ ∩ Cᶜ)) ∪
      S.neck '' {q | ∀ k, D.collar k (q.1, (q.2 ^ 2).im) ∉ C} := by
    refine Subset.antisymm (fun w hw => ?_) ?_
    · rcases S.cover.symm ▸ mem_univ w with ⟨p, hp, rfl⟩ | ⟨⟨θ, z⟩, rfl⟩
      · exact .inl ⟨p, ⟨trivial, hp.2, fun h => hw ⟨p, ⟨trivial, h⟩, rfl⟩⟩, rfl⟩
      · by_cases hz : (z ^ 2).im = 0
        · exact .inr ⟨(θ, z), fun k h => h1 h (mem_iUnion.2 ⟨k, θ, by rw [hz]⟩), rfl⟩
        · rw [S.neck_eq θ z hz] at hw ⊢
          exact .inl ⟨(_, _), ⟨trivial, D.isCollarPair.notMem_coreTori _ θ hz,
            fun h => hw ⟨_, ⟨trivial, h⟩, rfl⟩⟩, rfl⟩
    · rintro _ (⟨p, ⟨-, hp, hp'⟩, rfl⟩ | ⟨⟨θ, z⟩, hz, rfl⟩) ⟨⟨t, y⟩, ⟨-, hy⟩, e⟩
      · exact hp' (((body_eq_body_iff S (h1 hy) hp).1 e).2 ▸ hy)
      · have hz' : (z ^ 2).im ≠ 0 := fun h0 => neck_ne_body S h0 (h1 hy) e.symm
        rw [S.neck_eq θ z hz', body_eq_body_iff S (h1 hy)
          (D.isCollarPair.notMem_coreTori _ θ hz')] at e
        exact hz _ (e.2 ▸ hy)
  rw [← isOpen_compl_iff, h2, ofPred_forall]
  exact (S.isOpen_image_body (isOpen_univ.prod ((isClosed_tori D).isOpen_compl.inter
    hC.isOpen_compl)) (prod_mono_right inter_subset_left)).union
    (S.isLocalDiffeomorph_neck.isOpenMap _ (isOpen_iInter_of_finite fun k =>
      hC.isOpen_compl.preimage ((D.isCollarPair.1 k).1.continuous.comp (by fun_prop))))

/-- The collar of the hypersurface over the push-off of the torus `k.1` to the side `k.2`: the line
times the part of the collar of the torus on that side. -/
noncomputable def sliceCollar (k : Fin 2 × ℤˣ) (p : (ℝ × (Circle × Circle)) × ℝ) : S.W :=
  S.body (p.1.1, D.collar k.1 (p.1.2, ((k.2 : ℤ) : ℝ) * Real.exp p.2))

omit S in
/-- The heights on one side of a torus are not zero. -/
theorem side_ne_zero (e : ℤˣ) : ((e : ℤ) : ℝ) ≠ 0 := by
  exact_mod_cast e.ne_zero

omit S in
/-- The collars lie off the tori. -/
theorem collar_side_notMem (k : Fin 2 × ℤˣ) (θ : Circle × Circle) (s : ℝ) :
    D.collar k.1 (θ, ((k.2 : ℤ) : ℝ) * Real.exp s) ∉ D.tori :=
  D.isCollarPair.notMem_coreTori _ _ (mul_ne_zero (side_ne_zero _) (Real.exp_ne_zero s))

/-- The collars are open embeddings. -/
theorem isOpenEmbedding_sliceCollar (k : Fin 2 × ℤˣ) : IsOpenEmbedding (S.sliceCollar k) := by
  have hg : IsOpenEmbedding fun p : (ℝ × (Circle × Circle)) × ℝ =>
      (p.1.1, D.collar k.1 (p.1.2, ((k.2 : ℤ) : ℝ) * Real.exp p.2)) :=
    (IsOpenEmbedding.id.prodMap ((D.isCollarPair.1 k.1).1.comp (IsOpenEmbedding.id.prodMap
      ((Homeomorph.mulLeft₀ _ (side_ne_zero k.2)).isOpenEmbedding.comp
        Real.isOpenEmbedding_exp)))).comp (Homeomorph.prodAssoc _ _ _).isOpenEmbedding
  have hD : ∀ p : (ℝ × (Circle × Circle)) × ℝ,
      (p.1.1, D.collar k.1 (p.1.2, ((k.2 : ℤ) : ℝ) * Real.exp p.2)) ∈ univ ×ˢ D.toriᶜ :=
    fun p => ⟨trivial, collar_side_notMem k _ _⟩
  refine .of_continuous_injective_isOpenMap
    (S.isLocalDiffeomorphOn_body.isLocalHomeomorphOn.continuousOn.comp_continuous hg.continuous hD)
    (fun p q h => hg.injective (S.injOn_body (hD p) (hD q) h)) fun U hU => ?_
  rw [show S.sliceCollar k '' U = S.body '' _ from image_comp S.body _ U]
  exact S.isOpen_image_body (hg.isOpenMap U hU) (image_subset_iff.2 fun p _ => hD p)

/-- The collars of different hypersurfaces are disjoint. -/
theorem disjoint_range_sliceCollar :
    Pairwise fun k l => Disjoint (range (S.sliceCollar k)) (range (S.sliceCollar l)) := by
  rintro ⟨k, e⟩ ⟨l, e'⟩ hkl
  rw [disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, h⟩
  obtain ⟨rfl, h2⟩ := Prod.mk.inj (D.isCollarPair.injective
    (a₁ := (l, (q.1.2, ((e' : ℤ) : ℝ) * Real.exp q.2)))
    (a₂ := (k, (p.1.2, ((e : ℤ) : ℝ) * Real.exp p.2)))
    ((body_eq_body_iff S (collar_side_notMem (l, e') _ _) (collar_side_notMem (k, e) _ _)).1 h).2)
  have h3 : ((e' : ℤ) : ℝ) * Real.exp q.2 = ((e : ℤ) : ℝ) * Real.exp p.2 := congrArg Prod.snd h2
  have h4 := Real.exp_pos p.2
  have h5 := Real.exp_pos q.2
  rcases Int.units_eq_one_or e with rfl | rfl <;> rcases Int.units_eq_one_or e' with rfl | rfl
  · exact hkl rfl
  · push_cast at h3
    linarith
  · push_cast at h3
    linarith
  · exact hkl rfl

/-- The part of a collar over a compact set of heights is closed. -/
theorem isClosed_image_sliceCollar (k : Fin 2 × ℤˣ) {R : Set ℝ} (hR : IsCompact R) :
    IsClosed (S.sliceCollar k '' (univ ×ˢ R)) := by
  have h2 : S.sliceCollar k '' (univ ×ˢ R) = S.body '' (univ ×ˢ (D.collar k.1 '' (univ ×ˢ
      ((fun s => ((k.2 : ℤ) : ℝ) * Real.exp s) '' R)))) := by
    ext w
    constructor
    · rintro ⟨⟨⟨t, θ⟩, s⟩, ⟨-, hs⟩, rfl⟩
      exact ⟨(t, _), ⟨trivial, _, ⟨trivial, s, hs, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨⟨t, _⟩, ⟨-, ⟨θ, _⟩, ⟨-, s, hs, rfl⟩, rfl⟩, rfl⟩
      exact ⟨((t, θ), s), ⟨trivial, hs⟩, rfl⟩
  rw [h2]
  refine S.isClosed_image_body ((isCompact_univ.prod (hR.image
    (by fun_prop))).image (D.isCollarPair.1 k.1).1.continuous).isClosed (disjoint_left.2 ?_)
  rintro _ ⟨⟨θ, _⟩, ⟨-, s, -, rfl⟩, rfl⟩
  exact collar_side_notMem k θ s

/-- The hypersurfaces lie at height zero of the collars. -/
theorem iUnion_range_sliceCollar : ⋃ k, range (fun p => S.sliceCollar k (p, 0)) = S.slices := by
  ext w
  refine mem_iUnion.trans (Iff.trans ?_ mem_iUnion.symm)
  constructor
  · rintro ⟨⟨k, e⟩, p, rfl⟩
    refine ⟨k, (p.1, _), ⟨trivial, (p.2, ((e : ℤ) : ℝ) * Real.exp 0), ⟨trivial, ?_⟩, rfl⟩, rfl⟩
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp
  · rintro ⟨k, ⟨t, _⟩, ⟨-, ⟨θ, _⟩, ⟨-, rfl | rfl⟩, rfl⟩, rfl⟩
    · exact ⟨(k, -1), (t, θ), by simp [sliceCollar]⟩
    · exact ⟨(k, 1), (t, θ), by simp [sliceCollar]⟩

end TorusExcision.StandardCobordism

/-- **Isomorphisms twisted by the duals of the hypersurfaces** of the standard cobordism are those
which lift to determinant one off the hypersurfaces. -/
theorem isTwistedIso_slices_iff (S : D.StandardCobordism) {A : BifoldAtlas 4 (𝓡 4) S.W S.surface}
    {c c' : MarkedConnection A univ S.curve} {τ : FrameZeroForm A} :
    IsTwistedIso (dualClasses S.slices) c c' τ ↔
      c.bundle.IsBundleIso c'.bundle τ ∧ Carries τ c.form c'.form ∧
        c.spin.IsCompatible c'.spin ((univ \ (S.surface ∪ S.curve)) \ S.slices) τ := by
  refine isTwistedIso_iff_of_collars S.isOpenEmbedding_sliceCollar S.disjoint_range_sliceCollar
    (fun k => S.isClosed_image_sliceCollar k isCompact_Icc) (fun k => ?_) S.iUnion_range_sliceCollar
  convert (isPreconnected_univ (α := ℝ)).prod (isPreconnected_compl_feet D.feet) using 1
  ext p
  have h2 : D.collar k.1 (p.2, ((k.2 : ℤ) : ℝ) * Real.exp 0) ∉ D.tori :=
    TorusExcision.StandardCobordism.collar_side_notMem k _ _
  have h3 : S.sliceCollar k (p, 0) ∈ S.surface ∪ S.curve ↔ p.2 ∈ D.feet :=
    ((or_congr (body_mem_surface_iff S h2) (S.body_mem_curve_iff _ h2)).trans
      (or_iff_right (disjoint_left.1 (D.isCollarPair.1 k.1).2.2.2.1 ⟨_, rfl⟩))).trans
      (D.isCollarPair.mem_curve_iff _ _ _)
  simpa using not_congr h3

end FarTopology.Excision
