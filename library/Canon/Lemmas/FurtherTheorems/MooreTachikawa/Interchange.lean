/-
Composition and products.
-/
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Composition
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.CotangentProduct

/-!
# The interchange law

A product of reductions is a reduction of the product, and so a product of composites is a composite
of the products.

## Main results

* `FurtherTheorems.MooreTachikawa.Correspondence.IsComposite.prod`: the interchange law.
-/

noncomputable section

open TensorProduct HopfAlgebra WithConv

namespace FurtherTheorems.MooreTachikawa

namespace MomentAlgebra

variable {S R S' R' T Q T' Q' : Type} [Monoid S] [AddCommGroup R] [Module ℂ R] [Monoid S']
  [AddCommGroup R'] [Module ℂ R'] [Monoid T] [AddCommGroup Q] [Module ℂ Q] [Monoid T']
  [AddCommGroup Q'] [Module ℂ Q'] {ad : S →* Module.End ℂ R} {ad' : S' →* Module.End ℂ R'}
  {b : T →* Module.End ℂ Q} {b' : T' →* Module.End ℂ Q'} {M : MomentAlgebra ad}
  {M' : MomentAlgebra ad'} {N : MomentAlgebra b} {N' : MomentAlgebra b'}

/-- Functions fixed by pairs of symmetries are those fixed by the symmetries of both factors. -/
theorem fixed_prod {t : Set S} {t' : Set S'} (h : 1 ∈ t) (h' : 1 ∈ t') :
    (M.tensor M').fixed (t ×ˢ t') =
      (M.tensor M').fixed ((fun s ↦ (s, 1)) '' t ∪ (fun s ↦ (1, s)) '' t') := by
  refine SetLike.ext fun x ↦ ?_
  rw [mem_fixed, mem_fixed]
  refine ⟨?_, fun hx s hs ↦ ?_⟩
  · rintro hx _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    exacts [hx _ ⟨hs, h'⟩, hx _ ⟨h, hs⟩]
  · rw [show s = (s.1, 1) * (1, s.2) by simp, map_mul, AlgHom.mul_apply,
      hx _ (.inr ⟨s.2, hs.2, rfl⟩), hx _ (.inl ⟨s.1, hs.1, rfl⟩)]

/-- The moments of pairs generate the ideal of the moments of both factors. -/
theorem momentIdeal_prod {n : Set R} {n' : Set R'} (h : 0 ∈ n) (h' : 0 ∈ n') :
    (M.tensor M').momentIdeal (n ×ˢ n') =
      (M.tensor M').momentIdeal ((fun r ↦ (r, 0)) '' n ∪ (fun r ↦ (0, r)) '' n') := by
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_mono (Set.image_mono ?_))
  · rintro _ ⟨r, hr, rfl⟩
    rw [show r = (r.1, 0) + (0, r.2) by simp, map_add]
    exact add_mem (Ideal.subset_span ⟨_, .inl ⟨r.1, hr.1, rfl⟩, rfl⟩)
      (Ideal.subset_span ⟨_, .inr ⟨r.2, hr.2, rfl⟩, rfl⟩)
  · rintro _ (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    exacts [⟨hr, h'⟩, ⟨h, hr⟩]

/-- A product of reductions. -/
theorem IsReduction.prod {t : Set S} {n : Set R} {t' : Set S'} {n' : Set R'} {f : T → S}
    {g : Q → R} {f' : T' → S'} {g' : Q' → R'} (h : M.IsReduction t n N f g)
    (h' : M'.IsReduction t' n' N' f' g') [IsReduced M'.carrier] [Algebra.FiniteType ℂ M'.carrier]
    [IsReduced N.carrier] [Algebra.FiniteType ℂ N.carrier] (ht : 1 ∈ t) (ht' : 1 ∈ t')
    (hn : 0 ∈ n) (hn' : 0 ∈ n') (hav : (M.tensor M').HasAverage ((fun s ↦ (s, 1)) '' t))
    (hav' : (M.tensor M').HasAverage ((fun s ↦ (1, s)) '' t'))
    (hst : ∀ s ∈ t, ∀ r ∈ n, ad s r ∈ n) (hf : f 1 = 1) (hg : g 0 = 0)
    (hf' : ∀ s ∈ t', ∀ s', Commute s (f' s')) (hg' : ∀ s ∈ t', ∀ r, ad' s (g' r) = g' r) :
    (M.tensor M').IsReduction (t ×ˢ t') (n ×ˢ n') (N.tensor N') (Prod.map f f')
      (Prod.map g g') := by
  have h₁ : Prod.map f id '' ((fun s ↦ (1, s)) '' t') = (fun s ↦ (1, s)) '' t' := by
    rw [Set.image_image]
    exact Set.image_congr' fun s ↦ by simp [hf]
  have h₂ : Prod.map g id '' ((fun r ↦ (0, r)) '' n') = (fun r ↦ (0, r)) '' n' := by
    rw [Set.image_image]
    exact Set.image_congr' fun s ↦ by simp [hg]
  have := (h.tensor M').trans (h'.tensor_left N) hav (h₁ ▸ hav') ?_ ?_ ?_
  · rw [h₁, h₂] at this
    exact this.transport AlgEquiv.refl (fun x ↦ by rw [fixed_prod ht ht']; rfl)
      (fun x ↦ by rw [momentIdeal_prod hn hn']; rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl) fun _ ↦ rfl
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨r, hr, rfl⟩
    exact ⟨_, hst s hs r hr, by simp⟩
  · rintro _ ⟨s, hs, rfl⟩ s'
    exact .prod (by simp [hf]) (hf' s hs s'.2)
  · rintro _ ⟨s, hs, rfl⟩ r
    exact Prod.ext (by simp [hf]) (hg' s hs r.2)

end MomentAlgebra

namespace Correspondence

variable {G G' H H' K K' : ComplexAlgebraicGroup}

/-- The coordinates of a pair of points of products of groups. -/
def prodPoints (s : WithConv (prodGroup G G').Point × WithConv (prodGroup H H').Point) :
    (WithConv G.Point × WithConv H.Point) × (WithConv G'.Point × WithConv H'.Point) :=
  ((toConv (pointFst s.1.ofConv), toConv (pointFst s.2.ofConv)),
    (toConv (pointSnd s.1.ofConv), toConv (pointSnd s.2.ofConv)))

/-- The coordinates of a pair of elements of Lie algebras of products of groups. -/
def prodLie (r : (prodGroup G G').LieAlg × (prodGroup H H').LieAlg) :
    (G.LieAlg × H.LieAlg) × (G'.LieAlg × H'.LieAlg) :=
  ((PointDerivation.map (fst G G') r.1, PointDerivation.map (fst H H') r.2),
    (PointDerivation.map (snd G G') r.1, PointDerivation.map (snd H H') r.2))

/-- The moment algebra of a product. -/
theorem prod_toMoment (X : Correspondence G H) (Y : Correspondence G' H') :
    (X.toMoment.tensor Y.toMoment).IsRelabelling (X.prod Y).toMoment prodPoints prodLie := by
  refine ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun s a ↦ ?_, fun c a ↦ ?_, fun r ↦ ?_⟩
  · have h₁ := externalAction_act X.source Y.source s.1.ofConv
    have h₂ := externalAction_act X.target Y.target s.2.ofConv
    refine Eq.trans ?_ (congrArg₂ (fun f g : X.carrier ⊗[ℂ] Y.carrier →ₐ[ℂ]
      X.carrier ⊗[ℂ] Y.carrier ↦ f (g a)) h₁ h₂).symm
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
    rfl
  · exact (DFunLike.congr_fun (X.scaling.prod_act Y.scaling c) a).symm
  · have h₁ := externalAction_comoment X.source Y.source r.1
    have h₂ := externalAction_comoment X.target Y.target r.2
    exact ((congrArg₂ (· + ·) (add_tmul _ _ _) (tmul_add _ _ _)).trans
      (add_add_add_comm _ _ _ _)).trans (congrArg₂ (· + ·) h₁ h₂).symm

/-- The points of a product of groups are the pairs of points. -/
theorem surjective_points : Function.Surjective fun h : WithConv (prodGroup H H').Point ↦
    (toConv (pointFst h.ofConv), toConv (pointSnd h.ofConv)) :=
  fun h ↦ ⟨toConv (pointMk h.1.ofConv h.2.ofConv), Prod.ext
    (congrArg toConv (pointFst_pointMk _ _)) (congrArg toConv (pointSnd_pointMk _ _))⟩

/-- The Lie algebra of a product of groups consists of the pairs. -/
theorem surjective_lie : Function.Surjective fun ζ : (prodGroup H H').LieAlg ↦
    (PointDerivation.map (fst H H') ζ, PointDerivation.map (snd H H') ζ) :=
  fun η ↦ ⟨PointDerivation.map (inFst H H') η.1 + PointDerivation.map (inSnd H H') η.2, Prod.ext
    (by simp only [map_add, map_fst_map_inFst, map_fst_map_inSnd, add_zero])
    (by simp only [map_add, map_snd_map_inFst, map_snd_map_inSnd, zero_add])⟩

/-- The interchange law. -/
theorem IsComposite.prod {X : Correspondence G H} {Y : Correspondence H K}
    {Z : Correspondence G K} {X' : Correspondence G' H'} {Y' : Correspondence H' K'}
    {Z' : Correspondence G' K'} (h : X.IsComposite Y Z) (h' : X'.IsComposite Y' Z')
    (hH : IsReductive ℂ H.functions) (hH' : IsReductive ℂ H'.functions) :
    (X.prod X').IsComposite (Y.prod Y') (Z.prod Z') := by
  rw [isComposite_iff] at h h' ⊢
  have : IsReduced (X'.toMoment.tensor Y'.toMoment).carrier := (X'.prod Y').isSymplectic.isReduced
  have : Algebra.FiniteType ℂ (X'.toMoment.tensor Y'.toMoment).carrier :=
    (X'.prod Y').isSymplectic.finiteType
  have h₁ := (h.prod h' ⟨1, rfl⟩ ⟨1, rfl⟩ ⟨0, rfl⟩ ⟨0, rfl⟩
    (((X.isHamiltonian_target.tensor Y.isHamiltonian_source).tensor
      MomentAlgebra.isHamiltonian_one).hasAverage hH (by rw [middlePoints, ← Set.range_comp]; rfl))
    ((MomentAlgebra.isHamiltonian_one.tensor
      (X'.isHamiltonian_target.tensor Y'.isHamiltonian_source)).hasAverage hH'
        (by rw [middlePoints, ← Set.range_comp]; rfl)) ?_ rfl rfl ?_ ?_).relabel
          (prod_toMoment Z Z')
  · refine (((MomentAlgebra.tensor_tensor_comm X.toMoment Y.toMoment X'.toMoment
      Y'.toMoment).trans ((prod_toMoment X X').tensor (prod_toMoment Y Y'))).isReduction_iff).1 ?_
    convert h₁ using 1
    · rw [middlePoints, middlePoints, middlePoints, ← Set.range_prodMap,
        ← surjective_points.range_comp, ← Set.range_comp]
      refine congrArg Set.range (funext fun h ↦ ?_)
      simp [prodPoints]
    · rw [middleLie, middleLie, middleLie, ← Set.range_prodMap,
        ← surjective_lie.range_comp, ← Set.range_comp]
      refine congrArg Set.range (funext fun h ↦ ?_)
      simp [prodLie]
    · funext s
      simp [prodPoints]
    · funext s
      simp [prodLie]
  · rintro _ ⟨h, rfl⟩ _ ⟨η, rfl⟩
    exact ⟨PointDerivation.adjoint h.ofConv η, by simp⟩
  · rintro _ ⟨k, rfl⟩ s
    simp [Commute, SemiconjBy]
  · rintro _ ⟨k, rfl⟩ s
    simp

end Correspondence

end FurtherTheorems.MooreTachikawa
