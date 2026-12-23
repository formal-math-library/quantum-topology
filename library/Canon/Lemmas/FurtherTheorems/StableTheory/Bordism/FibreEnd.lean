/-
The product of a Euclidean space with an end.
-/
import Canon.Lemmas.Bordism.OpenSurgery.LineEnd

/-!
# The product of a Euclidean space with an end

An end `e : ℝ × F → Q` gives the map `(s, (v, y)) ↦ (v, e (-s, y))` of `ℝ × (V × F)` to `V × Q`:
the end of the open piece of a surgery along a submanifold with trivial normal bundle.  It is a
local diffeomorphism, it preserves the orientations for one of the two product orientations, and it
inherits the closedness and compactness properties of the end.

## Main definitions and results

* `FurtherTheorems.StableTheory.fibreEnd`: the map, with
  `FurtherTheorems.StableTheory.isLocalDiffeomorphAt_fibreEnd`,
  `FurtherTheorems.StableTheory.exists_preservesAt_fibreEnd` and
  `FurtherTheorems.StableTheory.isCompact_fibreEnd_piece`.
-/

open scoped Manifold ContDiff Topology
open Set Function Module

noncomputable section

namespace FurtherTheorems.StableTheory

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {F : Type} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {K : ModelWithCorners ℝ E' H'}
  {Q : Type} [TopologicalSpace Q] [ChartedSpace H' Q]

/-- The end of the piece: `(s, (v, y)) ↦ (v, e (-s, y))`. -/
def fibreEnd (V : Type) {F Q : Type} (e : ℝ × F → Q) (r : ℝ × (V × F)) : V × Q :=
  (r.2.1, e (-r.1, r.2.2))

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace F]
  [TopologicalSpace Q] in
/-- The end of the piece is injective with the end. -/
theorem injective_fibreEnd {e : ℝ × F → Q} (he : Injective e) : Injective (fibreEnd V e) :=
  fun r r' h => by
    have h1 := Prod.mk.inj h
    have h2 := Prod.mk.inj (he h1.2)
    exact Prod.ext (neg_injective h2.1) (Prod.ext h1.1 h2.2)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace F]
  [TopologicalSpace Q] in
/-- The image of a set of times. -/
theorem image_fibreEnd (e : ℝ × F → Q) (s : Set ℝ) :
    fibreEnd V e '' {r | r.1 ∈ s} = univ ×ˢ (e '' {p | -p.1 ∈ s}) := by
  ext p
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨mem_univ _, ⟨(-r.1, r.2.2), by simpa using hr, rfl⟩⟩
  · rintro ⟨-, ⟨q, hq, hqe⟩⟩
    refine ⟨(-q.1, (p.1, q.2)), hq, ?_⟩
    show (p.1, e (- -q.1, q.2)) = p
    rw [neg_neg, hqe]

/-- The exchange of the time and the fibre coordinate, with the time reversed. -/
def timeSwap (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (J : ModelWithCorners ℝ E H)
    (F : Type) [TopologicalSpace F] [ChartedSpace H F] :
    (ℝ × (V × F)) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓘(ℝ, V).prod J), 𝓘(ℝ, V).prod (𝓘(ℝ, ℝ).prod J)⟯
      (V × (ℝ × F)) :=
  Diffeomorph.mk ⟨fun x => (x.2.1, (-x.1, x.2.2)), fun x => (-x.2.1, (x.1, x.2.2)),
      fun x => by simp, fun x => by simp⟩
    ((contMDiff_fst.comp contMDiff_snd).prodMk ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk
      (contMDiff_snd.comp contMDiff_snd)))
    ((contDiff_neg.contMDiff.comp (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The end of the piece is a local diffeomorphism with the end. -/
theorem isLocalDiffeomorphAt_fibreEnd [IsManifold J ∞ F] {e : ℝ × F → Q}
    (he : ∀ p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) K ∞ e p) (r : ℝ × (V × F)) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, V).prod J)) (𝓘(ℝ, V).prod K) ∞ (fibreEnd V e) r :=
  IsLocalDiffeomorphAt.comp (𝓘(ℝ, V).prod K) (V × Q) ((timeSwap V J F).isLocalDiffeomorph r)
    (((Diffeomorph.refl 𝓘(ℝ, V) V ∞).isLocalDiffeomorph _).prodMap (he _))

/-- The exchange of the two factors of `ℝ × V`, with the time reversed, preserves the orientation,
for one of the two product orientations. -/
theorem preserves_planeSwap (oV : Manifold.Orientation 𝓘(ℝ, V) V) :
    (Manifold.lineOrientation.prod oV).Preserves (oV.prod Manifold.lineOrientation)
        (fun p : ℝ × V => (p.2, -p.1)) ∨
      (Manifold.lineOrientation.prod oV).Preserves (-(oV.prod Manifold.lineOrientation))
        (fun p : ℝ × V => (p.2, -p.1)) := by
  have hneg : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) fun t : ℝ => -t := fun t =>
    mdifferentiableAt_iff_differentiableAt.2 (by fun_prop)
  have hng : (oV.prod Manifold.lineOrientation).Preserves (-(oV.prod Manifold.lineOrientation))
      (Prod.map id fun t : ℝ => -t) := by
    rw [← Manifold.Orientation.prod_neg]
    exact Manifold.Orientation.Preserves.prodMap (fun v => Manifold.Orientation.preservesAt_id _ v)
      (fun t => Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg
        (hasDerivAt_neg t) (by norm_num) _) (fun _ => mdifferentiableAt_id) hneg
  have hngd : MDifferentiable (𝓘(ℝ, V).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, V).prod 𝓘(ℝ, ℝ))
      (Prod.map (id : V → V) fun t : ℝ => -t) := fun p => mdifferentiableAt_id.prodMap (hneg p.2)
  have hsd : MDifferentiable (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) (𝓘(ℝ, V).prod 𝓘(ℝ, ℝ))
      (Prod.swap : ℝ × V → V × ℝ) := fun p => mdifferentiableAt_snd.prodMk mdifferentiableAt_fst
  rcases Nat.even_or_odd (finrank ℝ ℝ * finrank ℝ V) with h | h
  · exact Or.inr fun p => (hng _).comp
      (Manifold.Orientation.preserves_prod_swap_of_even Manifold.lineOrientation oV h p)
      (hngd _) (hsd _)
  · refine Or.inl fun p => ?_
    have h1 := Manifold.Orientation.reverses_prod_swap_of_odd Manifold.lineOrientation oV h p
    have h2 := (Manifold.Orientation.preservesAt_neg_left_iff.2 (hng p.swap))
    exact h2.comp h1 (hngd _) (hsd _)

/-- The exchange of the time and the fibre coordinate preserves the orientation, for one of the two
product orientations. -/
theorem preserves_timeSwap [IsManifold J ∞ F] [IsManifold J 1 F]
    (oV : Manifold.Orientation 𝓘(ℝ, V) V) (oF : Manifold.Orientation J F) :
    (Manifold.lineOrientation.prod (oV.prod oF)).Preserves
        (oV.prod (Manifold.lineOrientation.prod oF)) (timeSwap V J F) ∨
      (Manifold.lineOrientation.prod (oV.prod oF)).Preserves
        (-(oV.prod (Manifold.lineOrientation.prod oF))) (timeSwap V J F) := by
  have hpd : MDifferentiable (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) (𝓘(ℝ, V).prod 𝓘(ℝ, ℝ))
      (fun p : ℝ × V => (p.2, -p.1)) := fun p => mdifferentiableAt_snd.prodMk
    ((mdifferentiableAt_iff_differentiableAt.2 (by fun_prop)).comp p mdifferentiableAt_fst)
  let asc₁ : ((ℝ × V) × F) ≃ₘ^∞⟮(𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)).prod J,
      𝓘(ℝ, ℝ).prod (𝓘(ℝ, V).prod J)⟯ (ℝ × (V × F)) :=
    Diffeomorph.mk (Equiv.prodAssoc ℝ V F)
      ((contMDiff_fst.comp contMDiff_fst).prodMk
        ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd))
      ((contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
        (contMDiff_snd.comp contMDiff_snd))
  have h₁ : ((Manifold.lineOrientation.prod oV).prod oF).Preserves
      (Manifold.lineOrientation.prod (oV.prod oF)) asc₁ :=
    Manifold.Orientation.preserves_prodAssoc _ _ _
  have h₂ : ((oV.prod Manifold.lineOrientation).prod oF).Preserves
      (oV.prod (Manifold.lineOrientation.prod oF)) (Equiv.prodAssoc V ℝ F) :=
    Manifold.Orientation.preserves_prodAssoc _ _ _
  have hasc₂ : MDifferentiable ((𝓘(ℝ, V).prod 𝓘(ℝ, ℝ)).prod J) (𝓘(ℝ, V).prod (𝓘(ℝ, ℝ).prod J))
      (Equiv.prodAssoc V ℝ F) := fun p => ((contMDiff_fst.comp contMDiff_fst).prodMk
        ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)).mdifferentiableAt (n := 1)
          one_ne_zero
  have key : ∀ (w : Manifold.Orientation (𝓘(ℝ, V).prod 𝓘(ℝ, ℝ)) (V × ℝ))
      (w' : Manifold.Orientation (𝓘(ℝ, V).prod (𝓘(ℝ, ℝ).prod J)) (V × (ℝ × F))),
      (Manifold.lineOrientation.prod oV).Preserves w (fun p : ℝ × V => (p.2, -p.1)) →
      (w.prod oF).Preserves w' (Equiv.prodAssoc V ℝ F) →
      (Manifold.lineOrientation.prod (oV.prod oF)).Preserves w' (timeSwap V J F) := by
    intro w w' hw hw' r
    have h3 := Manifold.Orientation.Preserves.prodMap hw
      (fun x => Manifold.Orientation.preservesAt_id oF x) hpd (fun _ => mdifferentiableAt_id)
    have h3d : MDifferentiable ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)).prod J) ((𝓘(ℝ, V).prod 𝓘(ℝ, ℝ)).prod J)
        (Prod.map (fun p : ℝ × V => (p.2, -p.1)) (id : F → F)) := fun p =>
      (hpd p.1).prodMap mdifferentiableAt_id
    exact (hw' _).comp ((h3 _).comp (h₁.diffeomorph_symm r) (h3d _)
      (asc₁.symm.mdifferentiable (by simp) r)) (hasc₂ _)
      ((h3d _).comp r (asc₁.symm.mdifferentiable (by simp) r))
  refine (preserves_planeSwap oV).imp (fun h => key _ _ h h₂) fun h => key _ _ h ?_
  rw [Manifold.Orientation.neg_prod]
  exact Manifold.Orientation.preserves_neg_neg_iff.2 h₂

/-- The end of the piece preserves orientation with the end, for one of the two product
orientations. -/
theorem exists_preservesAt_fibreEnd [IsManifold J ∞ F] [IsManifold J 1 F] [IsManifold K 1 Q]
    (oV : Manifold.Orientation 𝓘(ℝ, V) V) {oF : Manifold.Orientation J F}
    {oQ : Manifold.Orientation K Q} {e : ℝ × F → Q}
    (hed : ∀ p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) K ∞ e p)
    (heo : ∀ p, (Manifold.lineOrientation.prod oF).PreservesAt oQ e p) :
    ∃ oP : Manifold.Orientation (𝓘(ℝ, V).prod K) (V × Q), ∀ r,
      (Manifold.lineOrientation.prod (oV.prod oF)).PreservesAt oP (fibreEnd V e) r := by
  have hed' : MDifferentiable (𝓘(ℝ, ℝ).prod J) K e := fun p => (hed p).mdifferentiableAt (by simp)
  have h₁ : (oV.prod (Manifold.lineOrientation.prod oF)).Preserves (oV.prod oQ)
      (Prod.map (id : V → V) e) := Manifold.Orientation.Preserves.prodMap
    (fun v => Manifold.Orientation.preservesAt_id _ v) heo (fun _ => mdifferentiableAt_id) hed'
  have hd : MDifferentiable (𝓘(ℝ, V).prod (𝓘(ℝ, ℝ).prod J)) (𝓘(ℝ, V).prod K)
      (Prod.map (id : V → V) e) := fun p => mdifferentiableAt_id.prodMap (hed' p.2)
  rcases preserves_timeSwap (J := J) oV oF with h | h
  · exact ⟨oV.prod oQ, fun r => (h₁ _).comp (h r) (hd _)
      ((timeSwap V J F).mdifferentiable (by simp) r)⟩
  · exact ⟨-(oV.prod oQ), fun r =>
      (Manifold.Orientation.preserves_neg_neg_iff.2 h₁ _).comp (h r) (hd _)
        ((timeSwap V J F).mdifferentiable (by simp) r)⟩

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace F] in
/-- The images of the closed half lines of times are closed with those of the end. -/
theorem isClosed_fibreEnd_image {e : ℝ × F → Q} (hec : ∀ a, IsClosed (e '' {p | a ≤ p.1}))
    (s₀ : ℝ) : IsClosed (fibreEnd V e '' {r | r.1 ≤ s₀}) := by
  rw [show {r : ℝ × (V × F) | r.1 ≤ s₀} = {r | r.1 ∈ Iic s₀} from rfl,
    image_fibreEnd, show {p : ℝ × F | -p.1 ∈ Iic s₀} = {p | -s₀ ≤ p.1} from
      Set.ext fun p => (neg_le : -p.1 ≤ s₀ ↔ -s₀ ≤ p.1)]
  exact isClosed_univ.prod (hec (-s₀))

/-- The part of the piece over a ball and off the times before `s₀` is compact. -/
theorem isCompact_fibreEnd_piece [CompactSpace F] {e : ℝ × F → Q}
    (he : IsLocalHomeomorph e) (heK : IsCompact (e '' {p | 0 < p.1})ᶜ) (s₀ R : ℝ) :
    IsCompact ({y : V × Q | ‖y.1‖ ≤ R} \ fibreEnd V e '' {x | x.1 < s₀}) := by
  rw [show {x : ℝ × (V × F) | x.1 < s₀} = {x | x.1 ∈ Iio s₀} from rfl,
    image_fibreEnd, show {p : ℝ × F | -p.1 ∈ Iio s₀} = {p | -s₀ < p.1} from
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
  convert (isCompact_closedBall (0 : V) R).prod h1 using 1
  ext ⟨t, q⟩
  simp

end FurtherTheorems.StableTheory
