/-
Determinant lines relative to all outgoing boundaries.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.LineProducts
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.OutgoingCircles
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.RelativeLines

/-!
# Determinant lines relative to all outgoing boundaries

The determinant line of a family of surfaces is the line of its cohomology relative to all outgoing
boundaries, because the orientation of the circles makes the line of the outgoing closed boundaries
trivial.

## Main results

* `FurtherNotions.OpenClosedModuli.exists_endEquiv`: the identification of the lines.
* `FurtherNotions.OpenClosedModuli.IsEndRelative.pull`: it respects pullbacks.
-/

open AlgebraicTopology CategoryTheory ChainFactorization DetCohomology Function Module Set
  StatementNotions.OpenModuli

universe u v

noncomputable section

namespace FurtherNotions.OpenClosedModuli

variable {L K : Type u} [CommRing K] {d : ℤ} {α β : OpenClosedBoundary L} {m n : ℕ}

instance (X : OpenClosedFamily α β n) : Nonempty (Res (relCoboundary (outgoingEnds X))) :=
  nonempty_res_outgoingEnds X

/-- The cohomology of the closed collars has a free resolution. -/
instance : Nonempty (Res (relCoboundary (∅ : Set (Σ k, ClosedCollar β n k)))) :=
  let ⟨D, _, ⟨b⟩⟩ := exists_dualEquiv β n
  ⟨_, isQuis_basisApprox (b.map (relH0Equiv _)) ((b.map D).map (relH1Equiv _))
    fun _ => surjInv_eq (Submodule.mkQ_surjective _) _⟩

/-- The element with the coordinate `1` at dual bases. -/
theorem exists_dualUnit (K : Type u) [CommRing K] (d : ℤ) (β : OpenClosedBoundary L) (n : ℕ) :
    ∃ u : pairLine K d (∅ : Set (Σ k, ClosedCollar β n k)),
      (∃ (m : ℕ) (x : Basis (Fin m) ℤ _) (y : Basis (Fin m) ℤ _), (∀ i, AreDual (x i) (y i)) ∧
        u.1 m m x y = 1) ∧
      ∀ (u' : pairLine K d (∅ : Set (Σ k, ClosedCollar β n k))) (m : ℕ) (x : Basis (Fin m) ℤ _)
        (y : Basis (Fin m) ℤ _), (∀ i, AreDual (x i) (y i)) → u'.1 m m x y = 1 → u' = u := by
  obtain ⟨D, hD, ⟨b⟩⟩ := exists_dualEquiv β n
  obtain ⟨u, hu⟩ := linePower.exists_apply_eq (K := K) (d := d) b (b.map D) 1
  refine ⟨u, ⟨_, b, b.map D, fun i => (hD _ _).2 (b.map_apply D i).symm, hu⟩,
    fun u' m x y h h' => ?_⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨x.indexEquiv b⟩
  obtain rfl : y = x.map D := Basis.eq_of_apply_eq fun i => ((hD _ _).1 (h i)).symm
  refine linePower.ext_apply x (x.map D) (h'.trans ?_)
  rw [u.2 _ _ b x (b.map D) (x.map D), unit_det_map, Int.units_mul_self, one_zpow, one_smul, hu]

variable (K d) in
/-- The determinant line of a family of surfaces is the line of its cohomology relative to the
outgoing boundaries. -/
theorem exists_endEquiv (X : OpenClosedFamily α β n) :
    ∃ e : surfaceLine K d X.outgoingPart ≃ₗ[K] pairLine K d (outgoingEnds X),
      ∀ s t, IsEndRelative X s t ↔ e s = t := by
  obtain ⟨f, hf⟩ := X.exists_relativeEquiv K d
  obtain ⟨u, ⟨m, x, y, hxy, hu⟩, huniq⟩ := exists_dualUnit K d β n
  obtain ⟨g, hg⟩ := (isPairGluing_circleMap X).exists_productEquiv hu
  refine ⟨f.trans g.symm, fun s t => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
  constructor
  · rintro ⟨r, u', m, x, y, hr, h, hu', H⟩
    obtain rfl := huniq u' m x y h hu'
    exact ((hf s r).1 hr).trans ((hg t r).1 H).symm
  · exact fun h => ⟨f s, u, m, x, y, (hf s _).2 rfl, hxy, hu, (hg t _).2 h.symm⟩

section Pull

variable (θ : Fin (m + 1) → Fin (n + 1))

/-- The map of families of collars over a map of simplices. -/
def collarPull (k : Fin β.numClosed) : C(ClosedCollar β m k, ClosedCollar β n k) :=
  ⟨fun q => (ExtendedSimplex.map θ q.1, q.2),
    ((contMDiff_simplexMap θ).continuous.comp continuous_fst).prodMk continuous_snd⟩

variable (β) in
/-- The map of families of closed collars over a map of simplices. -/
def collarsPull : C(Σ k, ClosedCollar β m k, Σ k, ClosedCollar β n k) :=
  ⟨fun q => ⟨q.1, collarPull θ q.1 q.2⟩,
    continuous_sigma fun k => continuous_sigmaMk.comp (collarPull θ k).continuous⟩

variable {θ}

theorem restrictCollar_map {i : ℕ} (k : Fin β.numClosed)
    (x : relativeCohomology ℤ (Σ k, ClosedCollar β n k) ℤ ∅ i) :
    restrictCollar i k (relativeCohomology.map ℤ ℤ i (collarsPull β θ) (mapsTo_empty _ _) x) =
      relativeCohomology.map ℤ ℤ i (collarPull θ k) (mapsTo_empty _ _) (restrictCollar i k x) :=
  (relativeCohomology.map_map ℤ ℤ i (collarsPull β θ) (.sigmaMk k) (mapsTo_empty _ _)
    (mapsTo_empty _ _) x (mapsTo_empty _ _)).trans (relativeCohomology.map_map ℤ ℤ i (.sigmaMk k)
      (collarPull θ k) (mapsTo_empty _ _) (mapsTo_empty _ _) x (mapsTo_empty _ _)).symm

theorem bijective_collarPull (k : Fin β.numClosed) {i : ℕ} (hi : i < 2) : Bijective
    (relativeCohomology.map ℤ ℤ i (collarPull θ k) (mapsTo_empty _ ∅)) := by
  let b : ExtendedSimplex m := Classical.arbitrary _
  refine Bijective.of_comp_left (f := relativeCohomology.map ℤ ℤ i (fibreMap b)
    (mapsTo_empty _ ∅)) ?_ (bijective_map_fibreMap b i hi).injective
  convert bijective_map_fibreMap (S := collar (.inl k : Fin β.numClosed ⊕ Fin β.numOpen))
    (ExtendedSimplex.map θ b) i hi using 1
  exact funext fun x => relativeCohomology.map_map ℤ ℤ i _ _ _ _ x (mapsTo_empty _ _)

theorem bijective_collarsPull : ∀ i < 2, Bijective
    (relativeCohomology.map ℤ ℤ i (collarsPull β θ) (mapsTo_empty _ ∅)) := fun i hi => by
  refine Bijective.of_comp_left (f := fun x k => restrictCollar i k x) ?_
    (bijective_map_sigmaMk i).injective
  convert (Bijective.piMap fun k => bijective_collarPull (θ := θ) k hi).comp
    (bijective_map_sigmaMk (Y := ClosedCollar β n) i) using 1
  exact funext fun x => funext fun k => restrictCollar_map k x

theorem AreDual.map {a : relativeCohomology ℤ (Σ k, ClosedCollar β n k) ℤ ∅ 0}
    {b : relativeCohomology ℤ (Σ k, ClosedCollar β n k) ℤ ∅ 1} (h : AreDual a b) :
    AreDual (relativeCohomology.map ℤ ℤ 0 (collarsPull β θ) (mapsTo_empty _ _) a)
      (relativeCohomology.map ℤ ℤ 1 (collarsPull β θ) (mapsTo_empty _ _) b) := by
  intro k p
  rw [restrictCollar_map, restrictCollar_map, relativeCohomology.evalLoop_map,
    h k (ExtendedSimplex.map θ p), map_smul]
  rfl

variable {X Y : ModuliSimplex α β}

/-- Pullbacks of corresponding elements correspond. -/
theorem IsEndRelative.pull (f : X ⟶ Y) {s : surfaceLine K d Y.2.outgoingPart}
    {t : pairLine K d (outgoingEnds Y.2)} (h : IsEndRelative Y.2 s t) : IsEndRelative X.2
      (surfaceLine.pull _ _ (ModuliSimplex.isLineIso_total f) s)
      (pairLine.pull _ (mapsTo_outgoingEnds f) (bijective_total f) t) := by
  obtain ⟨r, u, k, x, y, hr, hxy, hu, H⟩ := h
  have hb := bijective_collarsPull (β := β) (θ := f.1.1)
  refine ⟨_, pairLine.pull _ _ hb u, k, x.map (.ofBijective _ (hb 0 two_pos)),
    y.map (.ofBijective _ (hb 1 one_lt_two)), hr.pull _ (ModuliSimplex.bijective_total f),
    fun i => ?_, ?_, (isPairGluing_circleMap Y.2).isLineProduct_pull (isPairGluing_circleMap X.2)
      (fun _ => rfl) (fun q => Prod.ext rfl (f.2.outgoing (.inl q.1) q.2.1 q.2.2)) _ _ _ H⟩
  · rw [Basis.map_apply, Basis.map_apply]
    exact (hxy i).map
  · exact (congrArg₂ (u.1 _ _) (map_map_symm _ x) (map_map_symm _ y)).trans hu

end Pull

/-- The degree of the determinant lines is the Euler characteristic relative to the outgoing
boundaries. -/
theorem degree_eq (X : OpenClosedFamily α β n) : X.degree =
    finrank ℤ (relativeCohomology ℤ _ ℤ (outgoingEnds X) 0) -
      finrank ℤ (relativeCohomology ℤ _ ℤ (outgoingEnds X) 1) := by
  obtain ⟨e, he⟩ := exists_endEquiv (ULift.{u} ℤ) 0 X
  obtain ⟨-, -, m, v, w, -, -, -, p, q, r, t, e, x, x', y, y', z, z', -⟩ := (he 0 _).2 rfl
  have h₀ := Fin.equiv_iff_eq.1 ⟨v.indexEquiv y⟩
  have h₁ := Fin.equiv_iff_eq.1 ⟨w.indexEquiv y'⟩
  refine X.eulerChar_eq.symm.trans ?_
  rw [finrank_eq_card_basis x, finrank_eq_card_basis x', finrank_eq_card_basis z,
    finrank_eq_card_basis z']
  simp only [Fintype.card_fin]
  omega

end FurtherNotions.OpenClosedModuli
