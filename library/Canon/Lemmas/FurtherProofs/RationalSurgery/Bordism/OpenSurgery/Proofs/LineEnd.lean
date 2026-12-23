/-
The product of the line with an end.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Laws
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.ProdMap

/-!
# The product of the line with an end

An end `e : ℝ × F → Q` gives the map `(s, (v, y)) ↦ (v, e (-s, y))` of `ℝ × (ℝ¹ × F)` to `ℝ × Q`:
the end of the open piece of a surgery along a hypersurface.  It is a local diffeomorphism, it
preserves the orientations, being the end after a quarter turn of the plane, and it inherits the
closedness and compactness properties of the end.

## Main definitions and results

* `BordismB.euclideanLine`: the line as the Euclidean space of dimension one.
* `BordismB.lineEnd`: the map, with `BordismB.isLocalDiffeomorphAt_lineEnd`,
  `BordismB.preservesAt_lineEnd` and `BordismB.isCompact_lineEnd_piece`.
-/

open scoped Manifold ContDiff Topology
open Set Function Module

noncomputable section

namespace FurtherProofs.RationalSurgery.BordismB

/-- The line as the Euclidean space of dimension one. -/
def euclideanLine : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 1 => ℝ).symm

/-- The norm of a number in the Euclidean line is its absolute value. -/
theorem norm_euclideanLine (t : ℝ) : ‖euclideanLine t‖ = |t| := by
  rw [EuclideanSpace.norm_eq]
  simp [euclideanLine, Real.sqrt_sq_eq_abs]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {F : Type} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {K : ModelWithCorners ℝ E' H'}
  {Q : Type} [TopologicalSpace Q] [ChartedSpace H' Q]

/-- The end of the piece: `(s, (v, y)) ↦ (v, e (-s, y))`. -/
def lineEnd (e : ℝ × F → Q) (r : ℝ × (EuclideanSpace ℝ (Fin 1) × F)) : ℝ × Q :=
  (euclideanLine.symm r.2.1, e (-r.1, r.2.2))

/-- The projection of `ℝ × Q` to the Euclidean line is a submersion. -/
theorem surjective_mfderiv_pi_line [IsManifold K 1 Q] (p : ℝ × Q) :
    Surjective (mfderiv (𝓘(ℝ, ℝ).prod K) (𝓡 1) (fun p : ℝ × Q => euclideanLine p.1) p) :=
  fun u => by
  have h := ((euclideanLine.toContinuousLinearMap.hasFDerivAt (x := p.1)).hasMFDerivAt.comp p
    (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := K) p)).mfderiv
  let t : ℝ := euclideanLine.symm (show EuclideanSpace ℝ (Fin 1) from u)
  refine ⟨((t, (0 : E')) : ℝ × E'), ?_⟩
  exact (congrArg (fun L => L ((t, (0 : E')) : ℝ × E')) h).trans
    (euclideanLine.apply_symm_apply _)

omit [TopologicalSpace F] [TopologicalSpace Q] in
/-- The end of the piece is injective with the end. -/
theorem injective_lineEnd {e : ℝ × F → Q} (he : Injective e) : Injective (lineEnd e) :=
  fun r r' h => by
    have h1 := Prod.mk.inj h
    have h2 := Prod.mk.inj (he h1.2)
    exact Prod.ext (neg_injective h2.1) (Prod.ext (euclideanLine.symm.injective h1.1) h2.2)

omit [TopologicalSpace F] [TopologicalSpace Q] in
/-- The image of a set of times. -/
theorem image_lineEnd (e : ℝ × F → Q) (s : Set ℝ) :
    lineEnd e '' {r | r.1 ∈ s} = univ ×ˢ (e '' {p | -p.1 ∈ s}) := by
  ext p
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨mem_univ _, ⟨(-r.1, r.2.2), by simpa using hr, rfl⟩⟩
  · rintro ⟨-, ⟨q, hq, hqe⟩⟩
    refine ⟨(-q.1, (euclideanLine p.1, q.2)), hq, ?_⟩
    show (euclideanLine.symm (euclideanLine p.1), e (- -q.1, q.2)) = p
    rw [neg_neg, ContinuousLinearEquiv.symm_apply_apply, hqe]

/-- The end of the piece is a local diffeomorphism with the end. -/
theorem isLocalDiffeomorphAt_lineEnd [IsManifold J ∞ F] {e : ℝ × F → Q}
    (he : ∀ p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) K ∞ e p)
    (r : ℝ × (EuclideanSpace ℝ (Fin 1) × F)) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod J)) (𝓘(ℝ, ℝ).prod K) ∞ (lineEnd e) r := by
  have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod J))
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) ∞
      (Prod.map (fun t : ℝ => -t) (Prod.map euclideanLine.symm id)) r :=
    ((ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph.isLocalDiffeomorph r.1).prodMap
      ((euclideanLine.symm.toDiffeomorph.isLocalDiffeomorph r.2.1).prodMap
        ((Diffeomorph.refl J F ∞).isLocalDiffeomorph r.2.2))
  let sw : (ℝ × (ℝ × F)) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J),
      𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)⟯ (ℝ × (ℝ × F)) :=
    Diffeomorph.mk ⟨fun x => (x.2.1, (x.1, x.2.2)), fun x => (x.2.1, (x.1, x.2.2)),
      fun _ => rfl, fun _ => rfl⟩
      ((contMDiff_fst.comp contMDiff_snd).prodMk (contMDiff_fst.prodMk
        (contMDiff_snd.comp contMDiff_snd)))
      ((contMDiff_fst.comp contMDiff_snd).prodMk (contMDiff_fst.prodMk
        (contMDiff_snd.comp contMDiff_snd)))
  exact IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod K) (ℝ × Q)
    (IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) (ℝ × (ℝ × F)) h1
      (sw.isLocalDiffeomorph _))
    (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _).prodMap (he _))

/-- The quarter turn of the plane preserves orientation. -/
theorem preservesAt_quarterTurn (w : ℝ × ℝ) :
    (Manifold.lineOrientation.prod Manifold.lineOrientation).PreservesAt
      (Manifold.lineOrientation.prod Manifold.lineOrientation)
      (fun w : ℝ × ℝ => (w.2, -w.1)) w := by
  have hneg : ∀ t : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) t := fun t =>
    mdifferentiableAt_iff_differentiableAt.2 (by fun_prop)
  have h1 := Manifold.Orientation.reverses_prod_swap_of_odd Manifold.lineOrientation
    Manifold.lineOrientation (by simp) w
  have h2 : (Manifold.lineOrientation.prod Manifold.lineOrientation).PreservesAt
      (-(Manifold.lineOrientation.prod Manifold.lineOrientation))
      (Prod.map id fun t : ℝ => -t) w.swap := by
    rw [← Manifold.Orientation.prod_neg]
    exact (Manifold.Orientation.preservesAt_id _ _).prodMap
      (Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg
        (hasDerivAt_neg w.swap.2) (by norm_num) _)
      mdifferentiableAt_id (hneg _)
  refine Manifold.Orientation.PreservesAt.comp (g := Prod.map id fun t : ℝ => -t)
    (f := Prod.swap) (o' := -(Manifold.lineOrientation.prod Manifold.lineOrientation)) ?_ h1
    (mdifferentiableAt_id.prodMap (hneg _))
    (mdifferentiableAt_snd.prodMk mdifferentiableAt_fst)
  exact Manifold.Orientation.preservesAt_neg_left_iff.2 h2

/-- The end of the piece preserves orientation with the end. -/
theorem preservesAt_lineEnd [IsManifold J ∞ F] [IsManifold J 1 F] [IsManifold K 1 Q]
    {oF : Manifold.Orientation J F} {oQ : Manifold.Orientation K Q}
    {oV : Manifold.Orientation (𝓡 1) (EuclideanSpace ℝ (Fin 1))}
    (hoV : Manifold.lineOrientation.Preserves oV euclideanLine.toDiffeomorph) {e : ℝ × F → Q}
    (hed : ∀ p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) K ∞ e p)
    (heo : ∀ p, (Manifold.lineOrientation.prod oF).PreservesAt oQ e p)
    (r : ℝ × (EuclideanSpace ℝ (Fin 1) × F)) :
    (Manifold.lineOrientation.prod (oV.prod oF)).PreservesAt
      (Manifold.lineOrientation.prod oQ) (lineEnd e) r := by
  let a₁ : ℝ × (EuclideanSpace ℝ (Fin 1) × F) → ℝ × (ℝ × F) :=
    Prod.map id (Prod.map euclideanLine.symm id)
  let asc : ((ℝ × ℝ) × F) ≃ₘ^∞⟮(𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod J,
      𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)⟯ (ℝ × (ℝ × F)) :=
    Diffeomorph.mk (Equiv.prodAssoc ℝ ℝ F)
      ((contMDiff_fst.comp contMDiff_fst).prodMk
        ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd))
      ((contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
        (contMDiff_snd.comp contMDiff_snd))
  let a₃ : (ℝ × ℝ) × F → (ℝ × ℝ) × F := Prod.map (fun w : ℝ × ℝ => (w.2, -w.1)) id
  let a₅ : ℝ × (ℝ × F) → ℝ × Q := Prod.map id e
  have hrotd : ∀ w : ℝ × ℝ, MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (fun w : ℝ × ℝ => (w.2, -w.1)) w := fun w =>
    mdifferentiableAt_snd.prodMk (((show MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) w.1
      from mdifferentiableAt_iff_differentiableAt.2 (by fun_prop))).comp w mdifferentiableAt_fst)
  have he₁d : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) euclideanLine.symm r.2.1 :=
    euclideanLine.symm.toDiffeomorph.mdifferentiable (by simp) _
  have he₁o : oV.PreservesAt Manifold.lineOrientation euclideanLine.symm r.2.1 :=
    hoV.diffeomorph_symm r.2.1
  have hd₁ : MDifferentiableAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod J))
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) a₁ r :=
    mdifferentiableAt_id.prodMap (he₁d.prodMap mdifferentiableAt_id)
  have h₁ : (Manifold.lineOrientation.prod (oV.prod oF)).PreservesAt
      (Manifold.lineOrientation.prod (Manifold.lineOrientation.prod oF)) a₁ r :=
    (Manifold.Orientation.preservesAt_id _ _).prodMap
      (he₁o.prodMap (Manifold.Orientation.preservesAt_id oF _) he₁d mdifferentiableAt_id)
      mdifferentiableAt_id (he₁d.prodMap mdifferentiableAt_id)
  have hasc : ((Manifold.lineOrientation.prod Manifold.lineOrientation).prod oF).Preserves
      (Manifold.lineOrientation.prod (Manifold.lineOrientation.prod oF)) asc :=
    Manifold.Orientation.preserves_prodAssoc _ _ _
  have hd₂ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J))
      ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod J) asc.symm (a₁ r) := asc.symm.mdifferentiable (by simp) _
  have hd₃ : MDifferentiableAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod J)
      ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod J) a₃ (asc.symm (a₁ r)) :=
    (hrotd _).prodMap mdifferentiableAt_id
  have h₃ : ((Manifold.lineOrientation.prod Manifold.lineOrientation).prod oF).PreservesAt
      ((Manifold.lineOrientation.prod Manifold.lineOrientation).prod oF) a₃ (asc.symm (a₁ r)) :=
    (preservesAt_quarterTurn _).prodMap (Manifold.Orientation.preservesAt_id oF _)
      (hrotd _) mdifferentiableAt_id
  have h₅ : (Manifold.lineOrientation.prod (Manifold.lineOrientation.prod oF)).PreservesAt
      (Manifold.lineOrientation.prod oQ) a₅ (asc (a₃ (asc.symm (a₁ r)))) :=
    (Manifold.Orientation.preservesAt_id _ _).prodMap (heo _) mdifferentiableAt_id
      ((hed _).mdifferentiableAt (by simp))
  have hd₅ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J))
      (𝓘(ℝ, ℝ).prod K) a₅ (asc (a₃ (asc.symm (a₁ r)))) :=
    mdifferentiableAt_id.prodMap ((hed _).mdifferentiableAt (by simp))
  have h12 := Manifold.Orientation.PreservesAt.comp (g := asc.symm) (f := a₁)
    (hasc.diffeomorph_symm (a₁ r)) h₁ hd₂ hd₁
  have h123 := Manifold.Orientation.PreservesAt.comp (g := a₃) (f := asc.symm ∘ a₁) h₃ h12 hd₃
    (hd₂.comp r hd₁)
  have h1234 := Manifold.Orientation.PreservesAt.comp (g := asc) (f := a₃ ∘ asc.symm ∘ a₁)
    (hasc _) h123 (asc.mdifferentiable (by simp) _) (hd₃.comp r (hd₂.comp r hd₁))
  exact Manifold.Orientation.PreservesAt.comp (g := a₅) (f := asc ∘ a₃ ∘ asc.symm ∘ a₁) h₅ h1234
    hd₅ ((asc.mdifferentiable (by simp) _).comp r (hd₃.comp r (hd₂.comp r hd₁)))

/-- The images of the closed half lines of times are closed with those of the end. -/
theorem isClosed_lineEnd_image {e : ℝ × F → Q} (hec : ∀ a, IsClosed (e '' {p | a ≤ p.1}))
    (s₀ : ℝ) : IsClosed (lineEnd e '' {r | r.1 ≤ s₀}) := by
  rw [show {r : ℝ × (EuclideanSpace ℝ (Fin 1) × F) | r.1 ≤ s₀} = {r | r.1 ∈ Iic s₀} from rfl,
    image_lineEnd, show {p : ℝ × F | -p.1 ∈ Iic s₀} = {p | -s₀ ≤ p.1} from
      Set.ext fun p => (neg_le : -p.1 ≤ s₀ ↔ -s₀ ≤ p.1)]
  exact isClosed_univ.prod (hec (-s₀))

/-- The part of the piece in a bounded band and off the times before `s₀` is compact. -/
theorem isCompact_lineEnd_piece [CompactSpace F] {e : ℝ × F → Q}
    (he : IsLocalHomeomorph e) (heK : IsCompact (e '' {p | 0 < p.1})ᶜ) (s₀ R : ℝ) :
    IsCompact ({y : ℝ × Q | |y.1| ≤ R} \ lineEnd e '' {x | x.1 < s₀}) := by
  rw [show {x : ℝ × (EuclideanSpace ℝ (Fin 1) × F) | x.1 < s₀} = {x | x.1 ∈ Iio s₀} from rfl,
    image_lineEnd, show {p : ℝ × F | -p.1 ∈ Iio s₀} = {p | -s₀ < p.1} from
      Set.ext fun p => (neg_lt : -p.1 < s₀ ↔ -s₀ < p.1)]
  have hopen : IsOpen (e '' {p : ℝ × F | -s₀ < p.1}) :=
    he.isOpenMap _ (isOpen_lt continuous_const continuous_fst)
  have h1 : IsCompact (e '' {p : ℝ × F | -s₀ < p.1})ᶜ := by
    refine (heK.union (((isCompact_Icc (a := (0 : ℝ)) (b := max 0 (-s₀))).prod
      (isCompact_univ (X := F))).image he.continuous)).of_isClosed_subset hopen.isClosed_compl
      fun q hq => ?_
    by_cases h : q ∈ e '' {p : ℝ × F | 0 < p.1}
    · obtain ⟨p, hp, rfl⟩ := h
      exact Or.inr ⟨p, ⟨⟨le_of_lt hp,
        le_max_of_le_right (not_lt.1 fun h => hq ⟨p, h, rfl⟩)⟩, mem_univ _⟩, rfl⟩
    · exact Or.inl h
  convert (isCompact_Icc (a := -R) (b := R)).prod h1 using 1
  ext ⟨t, q⟩
  simp [abs_le]

end FurtherProofs.RationalSurgery.BordismB
