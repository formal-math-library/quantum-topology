import Canon.Bridge.Proofs.InfinityCat.Sifted.SliceSifted
import Canon.HomologyTheories.Proofs.Descent.SlimCocone
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Sifted.ManifoldCover
import Canon.Lemmas.Links3.Proofs.FactorizationHomology.UnderlyingManifolds
import Canon.Published3.FactorizationHomology.OpenDisks

/-!
# The disks over a manifold of a class

The proofs about factorization homology take the disks over a manifold `M` of a class in the slice
over `M` of the coherent nerve of the manifolds of the class, with their projection to the disks.
`Published3.diskUnionsOver` is a part of the fat slice over `M` of the ∞-category of finitary
manifolds.  We show that the two are equivalent over the ∞-category of disks.

## Main results

* `isEquivalence_of_comp_ofSlim`: base changes of the slice and of the fat slice are equivalent.
* `exists_isEquivalence_diskProj`: the disks over a manifold and their projections.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Limits InfinityCat
open CartesianMonoidalCategory (fst snd whiskerRight_fst)

noncomputable section

namespace Published3.Links.DiskSlices

section Slices

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] {f : C ⟶ D} {x : D _⦋0⦌}
  {R R' : SSet.{u}} {a : R ⟶ C} {b : R ⟶ overVertex x} {a' : R' ⟶ C}
  {b' : R' ⟶ altSliceOver (SSet.yonedaEquiv.symm x)}

/-- After base change along a map the comparison of the slice over a vertex with the fat slice is an
equivalence of ∞-categories. -/
theorem isEquivalence_of_comp_ofSlim (hR : IsPullback a b f (overVertex.forget x))
    (hR' : IsPullback a' b' f (altSliceOver.forget (SSet.yonedaEquiv.symm x))) (φ : R ⟶ R')
    (ha : φ ≫ a' = a) (hb : φ ≫ b' = b ≫ altSliceOver.ofSlim x) : IsEquivalence φ := by
  obtain ⟨ψ, e, hψ, ⟨H₀, h₀₀, h₀₁, hH₀⟩, ⟨H₁, h₁₀, h₁₁, hH₁⟩, ⟨H₂, h₂₀, h₂₁, hH₂⟩⟩ :=
    altSliceOver.exists_inverse_ofSlim x
  rw [Category.assoc (altSliceOver.ofSlim x), hψ, altSliceOver.ofSlim_forget] at hH₀
  rw [Category.assoc ψ, altSliceOver.ofSlim_forget, hψ] at hH₁
  rw [Category.id_comp] at hH₂
  have hp : IsRightFibration_o a := (isRightFibration_overVertex_forget x).of_isPullback hR.flip
  have hp' : IsRightFibration_o a' :=
    (isRightFibration_altSliceOver_forget x).of_isPullback hR'.flip
  have := hp.innerFibration
  have := hp'.innerFibration
  have : Quasicategory R := quasicategory_of_innerFibration a
  have : Quasicategory R' := quasicategory_of_innerFibration a'
  let ψ' : R' ⟶ R := hR.lift a' (b' ≫ ψ) (by rw [Category.assoc, hψ, hR'.w])
  let K₀ : R ⊗ Δ[1] ⟶ R := hR.lift (fst _ _ ≫ a) (b ▷ Δ[1] ≫ H₀) (by
    rw [Category.assoc, Category.assoc, hH₀, ← Category.assoc (b ▷ Δ[1]), whiskerRight_fst,
      Category.assoc, hR.w])
  let K₁ : R' ⊗ Δ[1] ⟶ R' := hR'.lift (fst _ _ ≫ a') (b' ▷ Δ[1] ≫ H₁) (by
    rw [Category.assoc, Category.assoc, hH₁, ← Category.assoc (b' ▷ Δ[1]), whiskerRight_fst,
      Category.assoc, hR'.w])
  let K₂ : R' ⊗ Δ[1] ⟶ R' := hR'.lift (fst _ _ ≫ a') (b' ▷ Δ[1] ≫ H₂) (by
    rw [Category.assoc, Category.assoc, hH₂, ← Category.assoc (b' ▷ Δ[1]), whiskerRight_fst,
      Category.assoc, hR'.w])
  have e₀ : AreNaturallyEquivalent (φ ≫ ψ') (𝟙 _) := by
    refine hp.areNaturallyEquivalent_of_over K₀ (hR.hom_ext ?_ ?_) (hR.hom_ext ?_ ?_) ?_
    · simp [K₀, ψ', ha]
    · simp [K₀, ψ', h₀₀, SSet.ι₀_comp_assoc, reassoc_of% hb]
    · simp [K₀]
    · simp [K₀, h₀₁, SSet.ι₁_comp_assoc]
    · simp [K₀, ψ', ha]
  have e₁ : AreNaturallyEquivalent (ψ' ≫ φ) (ι₁ ≫ K₁) := by
    refine hp'.areNaturallyEquivalent_of_over K₁ (hR'.hom_ext ?_ ?_) rfl ?_
    · simp [K₁, ψ', ha]
    · simp [K₁, ψ', h₁₀, SSet.ι₀_comp_assoc, hb]
    · simp [K₁, ψ', ha]
  have e₂ : AreNaturallyEquivalent (𝟙 R') (ι₁ ≫ K₁) := by
    refine hp'.areNaturallyEquivalent_of_over K₂ (hR'.hom_ext ?_ ?_) (hR'.hom_ext ?_ ?_) ?_
    · simp [K₂]
    · simp [K₂, h₂₀, SSet.ι₀_comp_assoc]
    · simp [K₁, K₂]
    · simp [K₁, K₂, h₁₁, h₂₁, SSet.ι₁_comp_assoc]
    · simp [K₂]
  exact ⟨inferInstance, inferInstance, ψ', e₀.symm, e₁.trans e₂.symm⟩

/-- A map of simplicial sets as one of the slices over corresponding vertices. -/
def sliceTo {X Y : SSet.{u}} (f : X ⟶ Y) {x : X _⦋0⦌} {y : Y _⦋0⦌} (h : f.app _ x = y) :
    overVertex x ⟶ overVertex y where
  app _ := ↾fun σ => ⟨f.app _ σ.1,
    (NatTrans.naturality_apply f _ σ.1).symm.trans ((congrArg (f.app _) σ.2).trans h)⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun σ =>
    Subtype.ext (NatTrans.naturality_apply f _ σ.1)

variable {X Y : SSet.{u}} (f : X ⟶ Y) {x : X _⦋0⦌} {y : Y _⦋0⦌} (h : f.app _ x = y)

/-- The map of slices is over the map of simplicial sets. -/
theorem sliceTo_forget : sliceTo f h ≫ overVertex.forget y = overVertex.forget x ≫ f :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun σ =>
    (NatTrans.naturality_apply f _ σ.1).symm

/-- An injective map gives an injective map of slices. -/
instance mono_sliceTo [Mono f] : Mono (sliceTo f h) := by
  rw [NatTrans.mono_iff_mono_app]
  refine fun d => (mono_iff_injective _).2 fun σ τ e => Subtype.ext ?_
  exact (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app f).1 inferInstance _)
    (congrArg Subtype.val e)

/-- A simplex with last vertex `y` comes from the slice over `x` if it comes from a simplex. -/
theorem mem_range_sliceTo [Mono f] {d : SimplexCategoryᵒᵖ} {σ : (overVertex y).obj d}
    (hσ : σ.1 ∈ Set.range (f.app _)) : σ ∈ Set.range ((sliceTo f h).app d) := by
  obtain ⟨τ, hτ⟩ := hσ
  refine ⟨⟨τ, (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app f).1 inferInstance _) ?_⟩,
    Subtype.ext hτ⟩
  rw [NatTrans.naturality_apply, hτ, h]
  exact σ.2

/-- A property of `y` and of the vertices of the front face of a simplex with last vertex `y` is one
of all its vertices. -/
theorem forall_vertex {Q : Y _⦋0⦌ → Prop} (hy : Q y) {d : SimplexCategoryᵒᵖ}
    {σ : (overVertex y).obj d}
    (hσ : ∀ v : ⦋0⦌ ⟶ d.unop, Q (Y.map v.op ((overVertex.forget y).app d σ)))
    (v : ⦋0⦌ ⟶ ⦋d.unop.len + 1⦌) : Q (Y.map v.op σ.1) := by
  obtain ⟨i, rfl⟩ := SimplexCategory.exists_eq_const_of_zero v
  induction i using Fin.lastCases with
  | last => exact (congrArg Q σ.2).mpr hy
  | cast i =>
    rw [← overVertex.forget_map_const, NatTrans.naturality_apply]
    exact hσ _

variable [Mono f] (D : Y.Subcomplex)

/-- If the simplices with last vertex `y` and front face in a simplicial subset come from `X`, they
are the simplices with last vertex `x` and front face in its preimage. -/
def sliceIso (hD : ∀ {d} {σ : (overVertex y).obj d},
      σ ∈ (D.preimage (overVertex.forget y)).obj d → σ.1 ∈ Set.range (f.app _)) :
    ((D.preimage f).preimage (overVertex.forget x) : SSet.{u}) ≅
      (D.preimage (overVertex.forget y) : SSet.{u}) :=
  Subcomplex.eqToIso (show D.preimage (overVertex.forget x ≫ f) =
    D.preimage (sliceTo f h ≫ overVertex.forget y) by rw [sliceTo_forget]) ≪≫
    FurtherTheory.GluedHomology.preimageIso (sliceTo f h) _ fun hσ => mem_range_sliceTo f h (hD hσ)

end Slices

section Manifolds

open FurtherTheory.GluedHomology UnderlyingManifolds

variable {n : ℕ} {P : ManifoldClass.{u} n}

/-- The full part of the slice over a vertex is the part over a full part. -/
theorem fullSlice_eq {X : SSet.{u}} (x : X _⦋0⦌) (Q : X _⦋0⦌ → Prop) :
    overVertex.fullSlice x Q = (X.fullSubcomplex_o Q).preimage (overVertex.forget x) :=
  Subfunctor.ext (funext fun _ => Set.ext fun _ =>
    ⟨coneSlice.forget_mem_fullSubcomplex, coneSlice.mem_fullSlice_of_forget_mem⟩)

variable {M : TopCat.{u}} (hM : P.Mem M) (hM' : FactorizationHomology.IsFinitaryManifold n M)

/-- A manifold as an object of the ∞-category of all topological manifolds. -/
abbrev vertexOfAll : (allManifoldCat.{u} n) _⦋0⦌ :=
  mfldVertex (P := allManifolds n) ⟨M, allManifolds_of_mem M hM⟩

/-- The inclusion of the coherent nerve of the manifolds of a class in the ∞-category of all
manifolds. -/
abbrev nerveIncl (P : ManifoldClass.{u} n) :
    SimplicialNerve (Mfld.Objs P) ⟶ allManifoldCat.{u} n :=
  nerveToUnderlying P ≫ classIncl P

/-- The coherent nerve has a manifold of the class at its vertex. -/
theorem nerveIncl_nerveVertex :
    (nerveIncl P).app _ (Mfld.nerveVertex ⟨M, hM⟩) = vertexOfAll hM :=
  Subtype.ext (CoherentNerve.vertex_ext rfl)

/-- The ∞-category of finitary manifolds has a finitary manifold at its vertex. -/
theorem finitaryIncl_mfldVertex : (finitaryIncl n).app _
    (FactorizationHomology.IsFactorizationHomology.mfldVertex n ⟨M, hM'⟩) = vertexOfAll hM :=
  Subtype.ext (CoherentNerve.vertex_ext rfl)

/-- All members of a family of manifolds have a property. -/
def AllMembers (Q : ∀ (N : Type u) [TopologicalSpace N], Prop) (v : (allManifoldCat.{u} n) _⦋0⦌) :
    Prop :=
  ∀ i, Q ((OperadicNerve.family (U := Mfld.forget (allManifolds n)) (hC := Mfld.continuous_comp)
    v.1).2 i)

/-- A property of `M` and of the disk unions is one of all vertices of a simplex of disks over
`M`. -/
theorem allMembers_vertex {Q : ∀ (N : Type u) [TopologicalSpace N], Prop} (hQM : Q M)
    (hQ : ∀ (N : Type u) [TopologicalSpace N] (m : ℕ),
      N ≃ₜ Fin m × EuclideanSpace ℝ (Fin n) → Q N)
    {d : SimplexCategoryᵒᵖ} {σ : (overVertex (vertexOfAll hM)).obj d}
    (hσ : σ ∈ ((disksPart (allManifolds n)).preimage (overVertex.forget (vertexOfAll hM))).obj d)
    (v : ⦋0⦌ ⟶ ⦋d.unop.len + 1⦌) : AllMembers Q ((allManifoldCat.{u} n).map v.op σ.1) :=
  forall_vertex (y := vertexOfAll hM) (Q := AllMembers Q) (fun _ => hQM)
    (fun v i => hQ _ _ (hσ v i).choose_spec.some) v

/-- The disks over a manifold of a class come from the coherent nerve. -/
theorem mem_range_nerveIncl {d : SimplexCategoryᵒᵖ} {σ : (overVertex (vertexOfAll hM)).obj d}
    (hσ : σ ∈ ((disksPart (allManifolds n)).preimage (overVertex.forget (vertexOfAll hM))).obj d) :
    σ.1 ∈ Set.range ((nerveIncl P).app _) := by
  obtain ⟨τ, hτ⟩ := mem_range_classIncl (P := P) (τ := σ.1)
    (allMembers_vertex hM hM (fun _ _ _ => P.of_homeomorph_fin_prod) hσ)
  obtain ⟨ρ, hρ⟩ := ((isIso_iff_bijective ((nerveToUnderlying P).app _)).1 inferInstance).2 τ
  exact ⟨ρ, (congrArg ((classIncl P).app _) hρ).trans hτ⟩

include hM' in
/-- The disks over a finitary manifold come from the ∞-category of finitary manifolds. -/
theorem mem_range_finitaryIncl_of_slice {d : SimplexCategoryᵒᵖ}
    {σ : (overVertex (vertexOfAll hM)).obj d}
    (hσ : σ ∈ ((disksPart (allManifolds n)).preimage (overVertex.forget (vertexOfAll hM))).obj d) :
    σ.1 ∈ Set.range ((finitaryIncl n).app _) :=
  mem_range_finitaryIncl (τ := σ.1)
    (allMembers_vertex hM hM' (fun _ _ _ => isFinitaryManifold_of_homeomorph_fin_prod) hσ)

/-- The disks over a manifold of a class, in the coherent nerve, are the disks over it among all
manifolds. -/
def nerveSliceIso :
    (overVertex.fullSlice (Mfld.nerveVertex ⟨M, hM⟩) Mfld.IsNerveDiskVertex : SSet.{u + 1}) ≅
      ((disksPart (allManifolds n)).preimage (overVertex.forget (vertexOfAll hM)) :
        SSet.{u + 1}) :=
  have : Mono (nerveIncl P) := mono_comp _ _
  Subcomplex.eqToIso ((fullSlice_eq _ _).trans (congrArg (fun A : Subcomplex _ =>
      A.preimage (overVertex.forget (Mfld.nerveVertex ⟨M, hM⟩))) (preimage_disksPart P).symm)) ≪≫
    sliceIso (nerveIncl P) (nerveIncl_nerveVertex hM) (disksPart (allManifolds n))
      (mem_range_nerveIncl hM)

/-- The isomorphism does not change the disks. -/
theorem nerveSliceIso_hom_comp :
    (nerveSliceIso hM).hom ≫ Subcomplex.ι _ ≫ overVertex.forget (vertexOfAll hM) =
      Mfld.diskProj ⟨M, hM⟩ ≫ Subcomplex.ι _ ≫ nerveIncl P :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun σ =>
    (NatTrans.naturality_apply (nerveIncl P) _ σ.1.1).symm

/-- The disks over a finitary manifold, in the slice over it, are the disks over it among all
manifolds. -/
def finitarySliceIso :
    ((diskUnions n).preimage (overVertex.forget
      (FactorizationHomology.IsFactorizationHomology.mfldVertex n ⟨M, hM'⟩)) : SSet.{u + 1}) ≅
      ((disksPart (allManifolds n)).preimage (overVertex.forget (vertexOfAll hM)) :
        SSet.{u + 1}) :=
  sliceIso (finitaryIncl n) (finitaryIncl_mfldVertex hM hM') (disksPart (allManifolds n))
    (mem_range_finitaryIncl_of_slice hM hM')

/-- The isomorphism does not change the disks. -/
theorem finitarySliceIso_hom_comp :
    (finitarySliceIso hM hM').hom ≫ Subcomplex.ι _ ≫ overVertex.forget (vertexOfAll hM) =
      (diskUnions n).fromPreimage (overVertex.forget _) ≫ Subcomplex.ι _ ≫ finitaryIncl n :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun σ =>
    (NatTrans.naturality_apply (finitaryIncl n) _ σ.1.1).symm

/-- The ∞-category of disk unions is a quasicategory. -/
instance quasicategory_diskUnions (n : ℕ) : Quasicategory (diskUnions.{u} n : SSet.{u + 1}) :=
  have := HomologyTheories.quasicategory_underlying_proj.{u} n
  inferInstanceAs (Quasicategory (InfinityCat.fullSubcomplex
    (underlying (FactorizationHomology.MfldOp.proj.{u} n) : SSet.{u + 1})
      {v | v.1 ∈ {S | ∀ i, ∃ m : ℕ, Nonempty ((FactorizationHomology.MfldOp.family S).2 i ≃ₜ
        Fin m × EuclideanSpace ℝ (Fin n))}} : SSet.{u + 1}))

/-- **The disks over a manifold.** Let `M` be a finitary manifold which belongs to a class.  The
disks over `M` among the manifolds of the class, a full part of the slice over `M`, are equivalent
to the disks over `M`, a full part of the fat slice, and the two projections to the ∞-category of
disks agree. -/
theorem exists_isEquivalence_diskProj :
    ∃ φ : (overVertex.fullSlice (Mfld.nerveVertex ⟨M, hM⟩) Mfld.IsNerveDiskVertex : SSet.{u + 1}) ⟶
        (diskUnionsOver n ⟨M, hM'⟩ : SSet.{u + 1}),
      IsEquivalence φ ∧
        φ ≫ diskUnionsOver.toDisks ⟨M, hM'⟩ = Mfld.diskProj ⟨M, hM⟩ ≫ (nerveDisksIso P).hom := by
  have := HomologyTheories.quasicategory_underlying_proj.{u} n
  let x := FactorizationHomology.IsFactorizationHomology.mfldVertex n ⟨M, hM'⟩
  let e := nerveSliceIso hM ≪≫ (finitarySliceIso hM hM').symm
  have he : e.hom ≫ (diskUnions n).fromPreimage (overVertex.forget x) =
      Mfld.diskProj ⟨M, hM⟩ ≫ (nerveDisksIso P).hom := by
    rw [← cancel_mono ((diskUnions n).ι ≫ finitaryIncl n), Category.assoc, Category.assoc,
      nerveDisksIso_hom_comp, ← finitarySliceIso_hom_comp hM hM', ← nerveSliceIso_hom_comp hM]
    exact (Category.assoc _ _ _).trans
      (congrArg ((nerveSliceIso hM).hom ≫ ·) (Iso.inv_hom_id_assoc _ _))
  have hR : IsPullback (e.hom ≫ (diskUnions n).fromPreimage (overVertex.forget x))
      (e.hom ≫ ((diskUnions n).preimage (overVertex.forget x)).ι) (diskUnions n).ι
        (overVertex.forget x) :=
    (isPullback_fromPreimage (overVertex.forget x) (diskUnions n)).flip.of_iso e.symm (Iso.refl _)
      (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
  have hR' : IsPullback (diskUnionsOver.toDisks ⟨M, hM'⟩) (diskUnionsOver n ⟨M, hM'⟩).ι
      (diskUnions n).ι (altSliceOver.forget (SSet.yonedaEquiv.symm x)) :=
    (isPullback_fromPreimage (altSliceOver.forget _) (diskUnions n)).flip
  have hφ : (e.hom ≫ altSliceOver.ofSlimOn x (diskUnions n)) ≫ diskUnionsOver.toDisks ⟨M, hM'⟩ =
      e.hom ≫ (diskUnions n).fromPreimage (overVertex.forget x) :=
    (Category.assoc _ _ _).trans (congrArg (e.hom ≫ ·)
      (altSliceOver.mapOn_fromPreimage (diskUnions n) _ (altSliceOver.ofSlim_forget x)))
  refine ⟨e.hom ≫ altSliceOver.ofSlimOn x (diskUnions n), isEquivalence_of_comp_ofSlim hR hR' _
    hφ ?_, hφ.trans he⟩
  exact (Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·)
    (altSliceOver.mapOn_ι (diskUnions n) _ (altSliceOver.ofSlim_forget x))).trans
      (Category.assoc _ _ _).symm)

end Manifolds

end Published3.Links.DiskSlices
