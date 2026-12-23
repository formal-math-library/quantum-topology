/-
Open fillings of closed 3-manifolds and bounding 4-manifolds.
-/
import Canon.Lemmas.Bordism.Unoriented.TwoFaces
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Interior
import Canon.Lemmas.Manifold.CollarTwist
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.SeamDiffeomorph
import Canon.Manifold.ModelChangeEuclidean

/-!
# Open fillings and bounding manifolds

A filling of a closed oriented 3-manifold `Y` (`BordismPresentation.Signature.Filling Y`) is an open
4-manifold with an end `ℝ × Y`; a bounding manifold of `Y` (`BordismB.Bounding`) is a compact
4-manifold with boundary `Y`, with a collar `[0, ∞) × Y` of the boundary.  The fillings are the
interiors of the bounding manifolds, the point `exp (-t)` of the half line being the point `t` of
the line (`BordismPresentation.Signature.IsInterior`).

## Main results

* `Published3.Links.exists_filling`: the interior of a bounding manifold is a filling.
* `Published3.Links.exists_bounding`: every filling is the interior of a bounding manifold.
* `Published3.Links.exists_diffeomorph_filling`,
  `Published3.Links.exists_diffeomorph_bounding`: the filling and the bounding manifold determine
  each other, up to a diffeomorphism that respects the orientations and the end or collar.
-/

open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace BordismB BordismPresentation.Signature

noncomputable section

namespace Published3.Links

/-- An oriented manifold over `ℝ⁴` is, by an orientation-preserving diffeomorphism, a manifold
without boundary over `[0, ∞) × ℝ³`. -/
theorem exists_over_halfLineProd {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    (o : Manifold.Orientation (𝓡 4) M) :
    ∃ (M' : Type) (_ : TopologicalSpace M')
      (_ : ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 3))) M')
      (_ : IsManifold ((𝓡∂ 1).prod (𝓡 3)) ∞ M')
      (o' : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 3)) M')
      (Φ : M ≃ₘ^∞⟮𝓡 4, (𝓡∂ 1).prod (𝓡 3)⟯ M'),
      o.Preserves o' Φ ∧ ((𝓡∂ 1).prod (𝓡 3)).boundary M' = ∅ := by
  let ψ := (Manifold.halfSpaceProdHomeomorph 3).symm.toOpenPartialHomeomorph
  have h₁ := Manifold.contMDiffOn_halfSpaceProdHomeomorph_symm 3 ∞ ψ.source
  have h₂ := Manifold.contMDiffOn_halfSpaceProdHomeomorph 3 ∞ ψ.target
  have hM : ∀ x : Manifold.OverHalfSpace 4 M,
      chartAt (EuclideanHalfSpace (3 + 1)) x x ∈ ψ.source := fun _ => mem_univ _
  have : IsManifold ((𝓡∂ 1).prod (𝓡 3)) ∞
      (Manifold.ModelChange ψ (Manifold.OverHalfSpace 4 M) hM) :=
    Manifold.ModelChange.isManifold (𝓡∂ (3 + 1)) ((𝓡∂ 1).prod (𝓡 3)) h₁ h₂ _ hM
  let Φ := (Manifold.OverHalfSpace.diffeomorph 4 M ∞).trans
    (Manifold.ModelChange.diffeomorph (𝓡∂ (3 + 1)) ((𝓡∂ 1).prod (𝓡 3)) h₁ h₂ _ hM)
  obtain ⟨o', ho', -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph (by simp) o Φ
  refine ⟨_, inferInstance, inferInstance, this, o', Φ, ho', ?_⟩
  rw [Manifold.ModelChange.boundary_eq h₁ h₂ (by simp) _ hM,
    ModelWithCorners.Boundaryless.boundary_eq_empty, image_empty]

variable {Y : ClosedOrientedManifold 3}

/-- The interior of a bounding manifold of a closed 3-manifold is a filling of it. -/
theorem exists_filling (W : Bounding (𝓡 3) Y.carrier Y.orientation) :
    ∃ (A : Filling Y) (j : A.carrier → W.carrier), IsInterior W univ id A j :=
  exists_isInterior W (e := id) (U := ⊤) (finrank_euclideanSpace_fin (𝕜 := ℝ))
    (Diffeomorph.refl (𝓡 3) Y.carrier ∞).isLocalDiffeomorph injective_id
    (Manifold.Orientation.preserves_diffeomorph_refl Y.orientation) isClosed_univ
    fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => mem_univ _⟩

/-- The coordinates `(s, y) ↦ (-log s, y)` of the line at the points of positive height. -/
theorem isLocalDiffeomorphAt_neg_log {q : EuclideanHalfSpace 1 × Y.carrier}
    (hq : 0 < Manifold.halfLineCoord q.1) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun q : EuclideanHalfSpace 1 × Y.carrier =>
        (-Real.log (Manifold.halfLineCoord q.1), q.2)) q :=
  Manifold.isRealCoord_halfLine.isLocalDiffeomorphAt_prod (I := 𝓡 3) (N := Y.carrier)
    Manifold.isRealCoord_real (U := Ioi 0) (V := univ) isOpen_Ioi isOpen_univ
    (φ := fun t => -Real.log t) (ψ := fun s => Real.exp (-s))
    ((Real.contDiffOn_log.mono fun t ht => (show (0 : ℝ) < t from ht).ne').neg)
    (Real.contDiff_exp.comp contDiff_neg).contDiffOn
    (fun t _ _ => ⟨trivial, trivial⟩) (fun s _ _ => ⟨Real.exp_pos _, (Real.exp_pos _).le⟩)
    (fun t ht _ => by simp [Real.exp_log (show (0 : ℝ) < t from ht)]) (fun s _ _ => by simp)
    (p := q) hq

/-- A filling of the empty manifold is a closed manifold, and so a bounding manifold. -/
theorem exists_bounding_of_isEmpty [IsEmpty Y.carrier] (A : Filling Y) :
    ∃ (W : Bounding (𝓡 3) Y.carrier Y.orientation) (j : A.carrier → W.carrier),
      IsInterior W univ id A j := by
  obtain ⟨M, _, _, _, oM, Φ, hΦ, hM⟩ := exists_over_halfLineProd A.orientation
  have : T2Space M := Φ.symm.toHomeomorph.isEmbedding.t2Space
  have hA : CompactSpace A.carrier := ⟨by
    have h := A.isCompact_compl 0
    rwa [eq_empty_of_isEmpty {p : ℝ × Y.carrier | 0 < p.1}, image_empty, compl_empty] at h⟩
  have : CompactSpace M := Φ.toHomeomorph.compactSpace
  let W : Bounding (𝓡 3) Y.carrier Y.orientation :=
    { carrier := M
      orientation := oM
      collar := fun q => isEmptyElim q.2
      isLocalDiffeomorph_collar := fun q => isEmptyElim q.2
      injective_collar := fun q => isEmptyElim q.2
      reverses_collar := fun q => isEmptyElim q.2
      boundary_eq := by
        rw [hM, eq_empty_of_isEmpty {p : EuclideanHalfSpace 1 × Y.carrier | p.1.1 0 = 0},
          image_empty] }
  refine ⟨W, Φ, Φ.isLocalDiffeomorph, Φ.injective, hΦ, ?_, fun t y => isEmptyElim y⟩
  rw [show ((𝓡∂ 1).prod (𝓡 3)).boundary W.carrier = ∅ from hM, sdiff_empty]
  exact Φ.surjective.range_eq

/-- The parametrisation `(t, y) ↦ (exp (-t), y)` of the part of positive height of the collar. -/
def expNeg (p : ℝ × Y.carrier) : EuclideanHalfSpace 1 × Y.carrier :=
  (Manifold.halfLineMk (Real.exp (-p.1)), p.2)

/-- The parametrisation of the collar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_expNeg :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)) ∞
      (expNeg : ℝ × Y.carrier → EuclideanHalfSpace 1 × Y.carrier) :=
  isLocalDiffeomorph_prod_halfLineMk_exp_neg

/-- The parametrisation of the collar reverses orientation. -/
theorem preserves_expNeg :
    (Manifold.lineOrientation.prod Y.orientation).Preserves (-(halfLine.prod Y.orientation))
      expNeg := by
  rw [← Manifold.Orientation.neg_prod]
  exact Manifold.Orientation.Preserves.prodMap reverses_halfLineMk_exp_neg
    (Manifold.Orientation.preserves_diffeomorph_refl Y.orientation)
    (fun t => MDifferentiableAt.comp (g := Manifold.halfLineMk)
      (f := fun s : ℝ => Real.exp (-s)) t
      (Manifold.hasMFDerivAt_halfLineMk (Real.exp_pos _)).mdifferentiableAt
      (Real.differentiable_exp.comp differentiable_neg).differentiableAt.mdifferentiableAt)
    mdifferentiable_id

/-- **Every filling is the interior of a bounding manifold.** -/
theorem exists_bounding (A : Filling Y) :
    ∃ (W : Bounding (𝓡 3) Y.carrier Y.orientation) (j : A.carrier → W.carrier),
      IsInterior W univ id A j := by
  rcases isEmpty_or_nonempty Y.carrier with hY | hY
  · exact exists_bounding_of_isEmpty A
  obtain ⟨M, _, _, _, oM, Φ, hΦ, hM⟩ := exists_over_halfLineProd A.orientation
  have : T2Space M := Φ.symm.toHomeomorph.isEmbedding.t2Space
  have : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  -- the collar without the boundary is glued to the end
  let U : Opens (EuclideanHalfSpace 1 × Y.carrier) := ⟨{q | 0 < Manifold.halfLineCoord q.1},
    isOpen_lt continuous_const (Manifold.continuous_halfLineCoord.comp continuous_fst)⟩
  let σ : EuclideanHalfSpace 1 × Y.carrier → M := fun q =>
    Φ (A.endMap (-Real.log (Manifold.halfLineCoord q.1), q.2))
  have hcoord : ∀ p : ℝ × Y.carrier, Manifold.halfLineCoord (expNeg p).1 = Real.exp (-p.1) :=
    fun p => Manifold.halfLineCoord_mk_of_nonneg (Real.exp_pos _).le
  have hσmk : ∀ p, σ (expNeg p) = Φ (A.endMap p) := fun p => by
    simp only [σ, hcoord, Real.log_exp, neg_neg]
    rfl
  have hmk : ∀ q ∈ U, ∃ p, expNeg p = q := fun q hq =>
    ⟨(-Real.log (Manifold.halfLineCoord q.1), q.2), by
      rw [expNeg, neg_neg, Real.exp_log hq, Manifold.halfLineMk_coord]⟩
  have hmkU : ∀ p : ℝ × Y.carrier, expNeg p ∈ U := fun p =>
    show 0 < Manifold.halfLineCoord _ from hcoord p ▸ Real.exp_pos _
  have hσi : InjOn σ U := fun q hq q' hq' h => by
    obtain ⟨p, rfl⟩ := hmk q hq
    obtain ⟨p', rfl⟩ := hmk q' hq'
    rw [hσmk, hσmk] at h
    rw [A.injective_endMap (Φ.injective h)]
  have hσd : ∀ q ∈ U,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)) ∞ σ q := fun q hq =>
    ((isLocalDiffeomorphAt_neg_log hq).comp _ _ (A.isLocalDiffeomorph_endMap _)).comp _ _
      (Φ.isLocalDiffeomorph _)
  obtain ⟨D, hDU, hDV, hDσ, hD⟩ :=
    Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt U σ hσi hσd
  have hD₁ : D.IsSmooth ((𝓡∂ 1).prod (𝓡 3)) 1 :=
    ⟨fun x hx => (hD.1 x hx).of_le (by simp), fun x hx => (hD.2 x hx).of_le (by simp)⟩
  have hσo : ∀ q ∈ D.U, (-(halfLine.prod Y.orientation)).PreservesAt oM D.σ q := fun q hq => by
    rw [hDU] at hq
    obtain ⟨p, rfl⟩ := hmk q hq
    rw [hDσ]
    refine Manifold.Orientation.PreservesAt.of_comp_right (preserves_expNeg p) ?_
      ((hσd _ hq).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_expNeg p).mdifferentiableAt (by simp))
    rw [show σ ∘ expNeg = Φ ∘ A.endMap from funext hσmk]
    exact (hΦ _).comp (A.preserves_endMap p) (Φ.mdifferentiable (by simp) _)
      ((A.isLocalDiffeomorph_endMap p).mdifferentiableAt (by simp))
  have : IsManifold ((𝓡∂ 1).prod (𝓡 3)) ∞ D.Space := Manifold.OpenGluing.isManifold hD
  have : IsManifold ((𝓡∂ 1).prod (𝓡 3)) 1 D.Space := .of_le (n := ∞) (by simp)
  obtain ⟨oW, hl, hr⟩ := Manifold.OpenGluing.exists_orientation hD₁
    (-(halfLine.prod Y.orientation)) oM hσo
  have hVmem : ∀ m, m ∈ D.V ↔ ∃ p, Φ (A.endMap p) = m := fun m => by
    rw [← SetLike.mem_coe, hDV]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, rfl⟩ := hmk q hq
      exact ⟨p, (hσmk p).symm⟩
    · rintro ⟨p, rfl⟩
      exact ⟨expNeg p, hmkU p, hσmk p⟩
  have hT : T2Space D.Space := D.t2Space fun q m hq hm => by
    refine ⟨{q | Manifold.halfLineCoord q.1 < 1}, (Φ '' (A.endMap '' {p | 0 ≤ p.1}))ᶜ,
      isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const,
      (Φ.toHomeomorph.isClosedMap _ (A.isClosed_image_ge 0)).isOpen_compl, ?_, ?_, ?_⟩
    · rw [hDU] at hq
      exact (not_lt.1 (show ¬0 < Manifold.halfLineCoord q.1 from hq)).trans_lt one_pos
    · rintro ⟨_, ⟨p, -, rfl⟩, rfl⟩
      exact hm ((hVmem _).2 ⟨p, rfl⟩)
    · intro q' hq' hq'U hn
      rw [hDU] at hq'U
      obtain ⟨p, rfl⟩ := hmk q' hq'U
      rw [hDσ, hσmk] at hn
      refine hn ⟨_, ⟨p, ?_, rfl⟩, rfl⟩
      have h : Real.exp (-p.1) < 1 := hcoord p ▸ hq'
      exact (neg_neg_iff_pos.1 (Real.exp_lt_one_iff.1 h)).le
  have hC : CompactSpace D.Space := by
    refine D.compactSpace ((Manifold.isCompact_halfLineCoord_le 1).prod isCompact_univ)
      ((A.isCompact_compl 0).image Φ.continuous) (fun q => ?_) fun m => ?_
    · rcases le_or_gt (Manifold.halfLineCoord q.1) 1 with h | h
      · exact .inl ⟨h, trivial⟩
      have hq : q ∈ U := one_pos.trans h
      refine .inr ⟨hDU ▸ hq, ?_⟩
      obtain ⟨p, rfl⟩ := hmk q hq
      rw [hDσ, hσmk]
      refine ⟨_, ?_, rfl⟩
      rintro ⟨p', hp', he⟩
      obtain rfl := A.injective_endMap he
      rw [hcoord, Real.one_lt_exp_iff] at h
      exact absurd (show 0 < p'.1 from hp') (by linarith)
    · obtain ⟨a, rfl⟩ := Φ.surjective m
      by_cases ha : a ∈ A.endMap '' {p | 0 < p.1}
      · obtain ⟨p, hp, rfl⟩ := ha
        refine .inr ⟨(hVmem _).2 ⟨p, rfl⟩, ?_⟩
        have h : D.σ (expNeg p) = Φ (A.endMap p) := by rw [hDσ, hσmk]
        have h' : D.τ (Φ (A.endMap p)) = expNeg p := by rw [← h, D.τ_σ _ (hDU ▸ hmkU p)]
        refine (congrArg (· ∈ {p | Manifold.halfLineCoord p ≤ 1} ×ˢ univ) h').mpr ⟨?_, trivial⟩
        show Manifold.halfLineCoord (expNeg p).1 ≤ 1
        rw [hcoord, Real.exp_le_one_iff]
        exact (neg_neg_iff_pos.2 hp).le
      · exact .inl (mem_image_of_mem _ ha)
  have hb : ((𝓡∂ 1).prod (𝓡 3)).boundary D.Space =
      D.inl '' {p : EuclideanHalfSpace 1 × Y.carrier | p.1.1 0 = 0} := by
    rw [Manifold.OpenGluing.boundary_eq hD (by simp), hM, image_empty, union_empty]
    congr 1
    ext p
    rw [Manifold.mem_boundary_halfLine_prod_iff, ModelWithCorners.Boundaryless.boundary_eq_empty]
    simp
  let W : Bounding (𝓡 3) Y.carrier Y.orientation :=
    { carrier := D.Space
      orientation := oW
      collar := D.inl
      isLocalDiffeomorph_collar := Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD
      injective_collar := D.inl_injective
      reverses_collar := fun p => Manifold.Orientation.PreservesAt.of_neg_left (hl p)
      boundary_eq := hb }
  refine ⟨W, D.inr ∘ Φ, fun a => (Φ.isLocalDiffeomorph a).comp _ _
    (Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD _), D.inr_injective.comp Φ.injective,
    fun a => (hr _).comp (hΦ a) ((Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD
      _).mdifferentiableAt (by simp)) (Φ.mdifferentiable (by simp) _), ?_, fun t y => ?_⟩
  · refine (Φ.surjective.range_comp D.inr).trans ?_
    rw [show ((𝓡∂ 1).prod (𝓡 3)).boundary W.carrier = _ from hb]
    refine subset_antisymm ?_ fun z hz => ?_
    · rintro _ ⟨m, rfl⟩
      refine ⟨trivial, ?_⟩
      rintro ⟨q, hq, h⟩
      have hqU := (D.inl_eq_inr_iff.1 h).1
      rw [hDU] at hqU
      exact (show 0 < Manifold.halfLineCoord q.1 from hqU).ne' hq
    · obtain ⟨q | m, rfl⟩ := D.surjective_proj z
      · have hq : q ∈ U := (Manifold.halfLineCoord_nonneg q.1).lt_of_ne fun h =>
          hz.2 ⟨q, h.symm, rfl⟩
        exact ⟨D.σ q, D.inr_σ (hDU ▸ hq)⟩
      · exact ⟨m, rfl⟩
  · have h : D.σ (expNeg (t, y)) = Φ (A.endMap (t, y)) := by rw [hDσ, hσmk]
    show D.inr (Φ (A.endMap (t, y))) = D.inl (expNeg (t, y))
    rw [← h, D.inr_σ (hDU ▸ hmkU (t, y))]

/-! ### Uniqueness -/

variable {W W' : Bounding (𝓡 3) Y.carrier Y.orientation} {A A' : Filling Y}
  {j : A.carrier → W.carrier}

/-- Two fillings that are the interior of the same bounding manifold are diffeomorphic, by a map
that preserves orientation and carries the end to the end. -/
theorem exists_diffeomorph_filling {j' : A'.carrier → W.carrier} (h : IsInterior W univ id A j)
    (h' : IsInterior W univ id A' j') :
    ∃ F : A.carrier ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ A'.carrier, A.orientation.Preserves A'.orientation F ∧
      ∀ p, F (A.endMap p) = A'.endMap p := by
  have hr : range j = range j' := h.range_eq.trans h'.range_eq.symm
  choose F hF using fun a => hr.subset (mem_range_self a)
  have hj : j' ∘ F = j := funext hF
  have hd : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ F := fun a =>
    Manifold.isLocalDiffeomorphAt_of_comp_left h'.injective (h'.isLocalDiffeomorph _)
      (hj ▸ h.isLocalDiffeomorph a)
  have hb : Bijective F := by
    refine ⟨fun a b hab => h.injective ?_, fun a' => ?_⟩
    · rw [← hF, ← hF, hab]
    · obtain ⟨a, ha⟩ := hr.symm.subset (mem_range_self a')
      exact ⟨a, h'.injective ((hF a).trans ha)⟩
  refine ⟨hd.diffeomorphOfBijective hb, fun a => ?_, fun p => h'.injective ?_⟩
  · exact Manifold.Orientation.PreservesAt.of_comp_left (h'.preserves _) (hj ▸ h.preserves a)
      ((h'.isLocalDiffeomorph _).mdifferentiableAt (by simp)) ((hd a).mdifferentiableAt (by simp))
  · exact (hF _).trans ((h.apply_endMap _ _).trans (h'.apply_endMap _ _).symm)

/-- A bounding manifold is covered by its interior and its collar. -/
theorem range_union_range_collar (h : IsInterior W univ id A j) :
    range j ∪ range W.collar = univ := by
  refine eq_univ_of_forall fun w => ?_
  by_cases hw : w ∈ ((𝓡∂ 1).prod (𝓡 3)).boundary W.carrier
  · obtain ⟨q, -, rfl⟩ := W.boundary_eq.subset hw
    exact .inr (mem_range_self q)
  · exact .inl (h.range_eq.symm.subset ⟨trivial, hw⟩)

/-- A point of the interior that lies on the collar is a point of the end, at the same place. -/
theorem exists_eq_endMap (h : IsInterior W univ id A j) {a : A.carrier}
    {q : EuclideanHalfSpace 1 × Y.carrier} (e : j a = W.collar q) :
    ∃ p, a = A.endMap p ∧ q = expNeg p := by
  have hpos : 0 < Manifold.halfLineCoord q.1 :=
    (Manifold.halfLineCoord_nonneg q.1).lt_of_ne fun h0 =>
      (h.range_eq.subset (mem_range_self a)).2 (e ▸ W.boundary_eq.symm.subset ⟨q, h0.symm, rfl⟩)
  have hq : q = expNeg (-Real.log (Manifold.halfLineCoord q.1), q.2) := by
    rw [expNeg, neg_neg, Real.exp_log hpos, Manifold.halfLineMk_coord]
  exact ⟨_, h.injective (e.trans ((congrArg W.collar hq).trans (h.apply_endMap _ _).symm)), hq⟩

/-- Two bounding manifolds with the same interior are diffeomorphic, by a map that preserves
orientation and carries the collar to the collar. -/
theorem exists_diffeomorph_bounding {j' : A.carrier → W'.carrier}
    (h : IsInterior W univ id A j) (h' : IsInterior W' univ id A j') :
    ∃ F : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 3), (𝓡∂ 1).prod (𝓡 3)⟯ W'.carrier,
      W.orientation.Preserves W'.orientation F ∧ (∀ a, F (j a) = j' a) ∧
        ∀ q, F (W.collar q) = W'.collar q := by
  have key : ∀ {V V' : Bounding (𝓡 3) Y.carrier Y.orientation} {i : A.carrier → V.carrier}
      {i' : A.carrier → V'.carrier}, IsInterior V univ id A i → IsInterior V' univ id A i' →
      ∀ a q, i a = V.collar q → i' a = V'.collar q := fun hi hi' a q e => by
    obtain ⟨p, rfl, rfl⟩ := exists_eq_endMap hi e
    exact hi'.apply_endMap _ _
  have hc := range_union_range_collar h
  obtain ⟨F, hF, hF'⟩ := Manifold.exists_map_of_cover h.injective W.injective_collar hc (key h h')
  have hb := Manifold.bijective_of_cover hF hF' hc (range_union_range_collar h') h'.injective
    W'.injective_collar (key h' h)
  have hj : F ∘ j = j' := funext hF
  have hcol : F ∘ W.collar = W'.collar := funext hF'
  have hd : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)) ∞ F := fun w => by
    rcases hc.symm.subset (mem_univ w) with ⟨a, rfl⟩ | ⟨q, rfl⟩
    · exact Manifold.isLocalDiffeomorphAt_of_comp_right (h.isLocalDiffeomorph a)
        (hj ▸ h'.isLocalDiffeomorph a)
    · exact Manifold.isLocalDiffeomorphAt_of_comp_right (W.isLocalDiffeomorph_collar q)
        (hcol ▸ W'.isLocalDiffeomorph_collar q)
  refine ⟨hd.diffeomorphOfBijective hb, fun w => ?_, hF, hF'⟩
  rcases hc.symm.subset (mem_univ w) with ⟨a, rfl⟩ | ⟨q, rfl⟩
  · exact Manifold.Orientation.PreservesAt.of_comp_right (h.preserves a) (hj ▸ h'.preserves a)
      ((hd _).mdifferentiableAt (by simp)) ((h.isLocalDiffeomorph a).mdifferentiableAt (by simp))
  · exact Manifold.Orientation.preservesAt_neg_neg_iff.1
      (Manifold.Orientation.PreservesAt.of_comp_right (W.reverses_collar q)
        (hcol ▸ W'.reverses_collar q) ((hd _).mdifferentiableAt (by simp))
        ((W.isLocalDiffeomorph_collar q).mdifferentiableAt (by simp)))

end Published3.Links
