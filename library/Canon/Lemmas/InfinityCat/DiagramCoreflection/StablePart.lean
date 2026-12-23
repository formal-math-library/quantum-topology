import Canon.Lemmas.InfinityCat.DiagramCoreflection.Fibres
import Canon.Lemmas.InfinityCat.Stable.LoopCriterion
import Canon.Lemmas.InfinityCat.Stable.ShiftFunctorValues

/-!
# Stable parts of coreflective subcategories

Let `C` be stable and `R` a coreflector onto the full subcategory on `P`.  Let `S` be a set of
objects of `P` that contains a zero object and the coreflections of the fibres of its arrows.  If an
autoequivalence `τ` of `C` with a transformation to the identity carries the loops of the objects of
`S`, and only these, into `S`, its components there being coreflections, the full subcategory on `S`
is stable: `τ` gives its loop functor.

## Main results

* `InfinityCat.IsCoreflector.isStableCategory`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}} {P S : Set (C _⦋0⦌)}

namespace IsCoreflector

variable {R : C ⟶ (fullSubcomplex C P : SSet.{u})}

/-- **The full subcategory on `S` is stable.** -/
theorem isStableCategory (hR : IsCoreflector R) (hSP : S ⊆ P)
    (hS : ∀ a b (g : Edge a b), IsInvertibleEdge g → b ∈ S → a ∈ S) (hC : IsStableCategory C)
    (h₀ : ∃ v ∈ S, IsZeroVertex C v)
    (hfib : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) →
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 1 0) ∈ S → z.app _ (unitSquareVertex 1 1) ∈ S →
      (R.app _ (z.app _ (unitSquareVertex 0 0))).1 ∈ S)
    (ν : C ⊗ Δ[1] ⟶ C) (hν₁ : ι₁ ≫ ν = 𝟙 C) (hν : IsEquivalence (ι₀ ≫ ν))
    (hloop : ∀ x y, IsSuspension C x y → (y ∈ S ↔ (ι₀ ≫ ν).app _ x ∈ S))
    (hcor : ∀ x y, IsSuspension C x y → y ∈ S →
      IsCoreflectionArrow P (lift (SSet.const x) (𝟙 _) ≫ ν)) :
    IsStableCategory (fullSubcomplex C S : SSet.{u}) := by
  have := hC.quasicategory
  let D : SSet.{u} := (fullSubcomplex C S : SSet.{u})
  have : Quasicategory D := quasicategory_fullSubcomplex S
  have hi := SSet.isFullInclusion_infinityCat_fullSubcomplex (X := C) S
  have hfibre := fun {x y : D _⦋0⦌} (f : Edge x y) =>
    hR.exists_nullPullback hSP hS h₀ hfib hC f
  have hzero : ∃ c, IsZeroVertex D c := by
    obtain ⟨v, hv, hv₀⟩ := h₀
    exact ⟨⟨v, (vertex_mem_fullSubcomplex_iff _).2 hv⟩, hi.isZeroVertex_of_app hv₀⟩
  refine isStableCategory_of_loop hzero hfibre ?_
  let T : SSet.{u} := (suspensionDiagrams C : SSet.{u})
  let E₁ : T ⟶ C := (suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 1 1)
  let E₀ : T ⟶ C := ((suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 0 0)) ≫ ι₀ ≫ ν
  have hT : ∀ t : T _⦋0⦌, IsSuspension C ((homOfVertex t.1).app _ (unitSquareVertex 0 0))
      ((homOfVertex t.1).app _ (unitSquareVertex 1 1)) := fun t => ⟨t.1, t.2, rfl, rfl⟩
  have hE : E₁.app _ ⁻¹' S = E₀.app _ ⁻¹' S := by
    ext t
    have h₁ : E₁.app _ t = (homOfVertex t.1).app _ (unitSquareVertex 1 1) :=
      evalAt_app_eq_homOfVertex_app _ _
    have h₂ : E₀.app _ t = (ι₀ ≫ ν).app _ ((homOfVertex t.1).app _ (unitSquareVertex 0 0)) :=
      congrArg ((ι₀ ≫ ν).app _) (evalAt_app_eq_homOfVertex_app _ _)
    rw [Set.mem_preimage, Set.mem_preimage, h₁, h₂]
    exact hloop _ _ (hT t)
  have he₁ := (isEquivalence_suspensionLastCorner hC).fullMap (P := E₁.app _ ⁻¹' S) rfl hS
  have he₀ := ((isEquivalence_suspensionFirstCorner_of_stable hC).comp hν).fullMap
    (P := E₁.app _ ⁻¹' S) hE hS
  -- the coreflections of the loop squares that end in `S`
  let A := fullSubcomplex T (E₁.app _ ⁻¹' S)
  let z : (A : SSet.{u}) _⦋0⦌ → ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) := fun t => homOfVertex t.1.1
  let G : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ (A : SSet.{u}) ⟶ C :=
    MonoidalClosed.uncurry (A.ι ≫ (suspensionDiagrams C).ι) ≫ R ≫ (fullSubcomplex C P).ι
  have hz : ∀ t, (IsZeroVertex C ((z t).app _ (unitSquareVertex 0 1)) ∧
      IsPullbackSquare ((unitSquareTriangle 0 1).map (z t)) ((unitSquareTriangle 1 0).map (z t))) ∧
        IsZeroVertex C ((z t).app _ (unitSquareVertex 1 0)) := fun t =>
    (mem_loopDiagrams_iff _).1 ((loopDiagrams_eq_suspensionDiagrams hC).symm ▸ t.1.2)
  have hz₁ : ∀ t, (z t).app _ (unitSquareVertex 1 1) ∈ S := fun t =>
    (congrArg (· ∈ S) (evalAt_app_eq_homOfVertex_app t.1.1 (unitSquareVertex 1 1))).mp
      ((vertex_mem_fullSubcomplex_iff (P := E₁.app _ ⁻¹' S) t.1).1 t.2)
  have hGz : ∀ t, lift (𝟙 _) (SSet.const t) ≫ G = z t ≫ R ≫ (fullSubcomplex C P).ι := fun t => by
    simp only [G, z]
    rw [← Category.assoc, ← homVertexEquiv_symm_app_eq_lift_comp_uncurry,
      InfinityFoundations.homVertexEquiv_symm_eq_homOfVertex]
    rfl
  have hG : ∀ x, G.app _ x ∈ S := fun ⟨⟨a, b⟩, t⟩ => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
    have e : G.app _ (unitSquareVertex i j, t) = (R.app _ ((z t).app _ (unitSquareVertex i j))).1 :=
      (congrArg (fun s => G.app (op ⦋0⦌) (unitSquareVertex i j, s))
        (SSet.const_app_vertex t (unitSquareVertex i j)).symm).trans
        (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app (op ⦋0⦌) (unitSquareVertex i j))
          (hGz t))
    refine (congrArg (· ∈ S) e).mpr ?_
    fin_cases i <;> fin_cases j
    exacts [hfib _ (hz t).1.1 (hz t).1.2 (mem_of_isZeroVertex hS h₀ (hz t).2) (hz₁ t),
      hR.app_mem hSP hS (mem_of_isZeroVertex hS h₀ (hz t).1.1),
      hR.app_mem hSP hS (mem_of_isZeroVertex hS h₀ (hz t).2), hR.app_mem hSP hS (hz₁ t)]
  let g : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ (A : SSet.{u}) ⟶ D :=
    Subcomplex.lift G (range_le_fullSubcomplex _ hG)
  have hg : g ≫ (fullSubcomplex C S).ι = G := Subcomplex.lift_ι _ _
  have hgt : ∀ t, homOfVertex ((MonoidalClosed.curry g).app _ t) = lift (𝟙 _) (SSet.const t) ≫ g :=
    fun t => by
      rw [← InfinityFoundations.homVertexEquiv_symm_eq_homOfVertex,
        homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
  have hgz : ∀ t, homOfVertex ((MonoidalClosed.curry g).app _ t) ≫ (fullSubcomplex C S).ι =
      z t ≫ R ≫ (fullSubcomplex C P).ι := fun t => by
    rw [hgt, Category.assoc, hg, hGz]
  have hmem : ∀ t, (MonoidalClosed.curry g).app _ t ∈ (loopDiagrams D).obj (op ⦋0⦌) := fun t => by
    have hzero : ∀ q, IsZeroVertex C ((z t).app _ q) →
        IsZeroVertex D ((homOfVertex ((MonoidalClosed.curry g).app _ t)).app _ q) := fun q hq =>
      hi.isZeroVertex_of_app ((congrArg (IsZeroVertex C) (congrArg
        (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app _ q) (hgz t))).mpr
          (hR.isZeroVertex_app (hSP (mem_of_isZeroVertex hS h₀ hq)) hq))
    exact (mem_loopDiagrams_iff _).2 ⟨⟨hzero _ (hz t).1.1,
      hR.isPullbackSquare hSP _ (hz t).1.2 _ (hgz t)⟩, hzero _ (hz t).2⟩
  let Φ : (A : SSet.{u}) ⟶ (loopDiagrams D : SSet.{u}) :=
    Subcomplex.lift (MonoidalClosed.curry g) (range_le_fullSubcomplex _ fun t =>
      (vertex_mem_fullSubcomplex_iff_pred _ _).1 (hmem t))
  have hΦι : Φ ≫ (loopDiagrams D).ι = MonoidalClosed.curry g := Subcomplex.lift_ι _ _
  have hΦ : ∀ q, (Φ ≫ (loopDiagrams D).ι ≫ evalAt D q) ≫ (fullSubcomplex C S).ι =
      (A.ι ≫ (suspensionDiagrams C).ι ≫ evalAt C q) ≫ R ≫ (fullSubcomplex C P).ι := fun q => by
    rw [← Category.assoc Φ, hΦι, comp_evalAt, MonoidalClosed.uncurry_curry,
      Category.assoc, hg, ← Category.assoc A.ι, comp_evalAt, Category.assoc]
  have h₁ : AreNaturallyEquivalent (fullMap (P := E₁.app _ ⁻¹' S) (Q := S) E₁ fun _ hx => hx)
      (Φ ≫ (loopDiagrams D).ι ≫ evalAt D (unitSquareVertex 1 1)) := by
    refine areNaturallyEquivalent_of_comp_ι ?_
    rw [hΦ]
    exact hR.areNaturallyEquivalent_comp (A.ι ≫ E₁) fun t =>
      hSP ((vertex_mem_fullSubcomplex_iff (P := E₁.app _ ⁻¹' S) t.1).1 t.2)
  have h₂ : AreNaturallyEquivalent
      (fullMap (P := E₁.app _ ⁻¹' S) (Q := S) E₀ fun _ hx => hE.subset hx)
      (Φ ≫ (loopDiagrams D).ι ≫ evalAt D (unitSquareVertex 0 0)) := by
    refine areNaturallyEquivalent_of_comp_ι ?_
    rw [hΦ]
    let b : (A : SSet.{u}) ⟶ C := A.ι ≫ (suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 0 0)
    have hmemP : ∀ t, (A.ι ≫ E₀).app _ t ∈ P := fun t =>
      hSP (hE.subset ((vertex_mem_fullSubcomplex_iff (P := E₁.app _ ⁻¹' S) t.1).1 t.2))
    have h := (hR.areNaturallyEquivalent_of_coreflection
      (Subcomplex.lift (A.ι ≫ E₀) (range_le_fullSubcomplex _ hmemP)) (b ▷ Δ[1] ≫ ν) (by
        rw [ι₀_comp_assoc, Subcomplex.lift_ι]
        simp only [b, E₀, Category.assoc]) fun t => by
        rw [lift_whiskerRight_assoc, const_comp]
        refine (congrArg (fun x => IsCoreflectionArrow P (lift (SSet.const x) (𝟙 Δ[1]) ≫ ν))
          (evalAt_app_eq_homOfVertex_app t.1.1 (unitSquareVertex 0 0))).mpr
            (hcor _ _ (hT t.1) (hz₁ t))).comp_right (fullSubcomplex C P).ι
    rw [Category.assoc (b ▷ Δ[1]) ν R, ι₁_comp_assoc, reassoc_of% hν₁] at h
    rwa [Subcomplex.lift_ι, Category.assoc b] at h
  have hlast : IsEquivalence ((loopDiagrams D).ι ≫ evalAt D (unitSquareVertex 1 1)) := by
    have : Quasicategory (loopDiagrams D : SSet.{u}) := quasicategory_fullSubcomplex
      {F | IsExactTriangle D F ∧ IsZeroVertex D (squareCorner D F 1 0)}
    refine isEquivalence_of_trivialFibration _ (hasLiftingProperty_loopLastCorner fun c => ?_)
    obtain ⟨o, ho⟩ := hzero
    obtain ⟨a⟩ := (isStronglyInitial_of_isHomInitial ho.1).nonempty_edge c
    obtain ⟨w, hw, hw₀, hpb⟩ := hfibre a
    refine ⟨w, (mem_loopDiagrams_iff _).2 ?_, ((unitSquareEdge 1 0 1 1).map w).tgt_eq.symm.trans
      ((congrArg (D.δ 0) hw).trans a.tgt_eq)⟩
    rw [homOfVertex_diagramVertex_eq]
    exact ⟨⟨hw₀, hpb⟩, (congrArg (IsZeroVertex D)
      (((unitSquareEdge 1 0 1 1).map w).src_eq.symm.trans
        ((congrArg (D.δ 1) hw).trans a.src_eq))).mpr ho⟩
  exact IsEquivalence.of_comp_left
    (IsEquivalence.of_comp_right hlast (he₁.of_areNaturallyEquivalent h₁))
    (he₀.of_areNaturallyEquivalent h₂)

end IsCoreflector

end InfinityCat
