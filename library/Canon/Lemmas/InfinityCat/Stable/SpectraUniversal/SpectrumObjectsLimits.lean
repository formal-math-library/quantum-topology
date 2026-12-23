import Canon.Lemmas.InfinityCat.Limits.PullbackDiagrams
import Canon.Lemmas.InfinityCat.Stable.ConeSquare
import Canon.Lemmas.InfinityCat.Stable.RightExactSuspension
import Canon.Lemmas.InfinityCat.ZeroSpectrum

/-!
# Fibres of spectrum objects

Let `X` be a quasicategory with a zero object and pullbacks.  A limit of spectrum objects of `X`
taken vertex by vertex is again a spectrum object, limits commuting with limits, so spectrum
objects have a zero object and fibres.  Pointed objects inherit pullbacks from the quasicategory
that they are formed in.

See more: Lurie, *Higher algebra*, Proposition 1.4.2.16 and Remark 1.4.2.25.

## Main results

* `InfinityCat.exists_isFinalCone_pointedObject`: pointed objects have the limits of a shape that
  the ambient quasicategory has.
* `InfinityFoundations.spectra.objects.exists_fibreSquare`: fibres of spectrum objects.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

attribute [local instance] SSet.opFunctor_isEquivalence SSet.opFunctor_monoidalClosedFunctor

variable {C L : SSet.{u}} [Quasicategory C]

/-- A final object of a pointed quasicategory is a zero object. -/
theorem isZeroVertex_of_isStronglyFinal (h₀ : ∃ z, IsZeroVertex C z) {x : C _⦋0⦌}
    (hx : IsStronglyFinal x) : IsZeroVertex C x := by
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  obtain ⟨z, hz⟩ := h₀
  exact (isZeroVertex_op_iff x).1 (isZeroVertex_of_isStronglyInitial
    ⟨_, (isZeroVertex_op_iff z).2 hz⟩ ((isStronglyFinal_iff_isStronglyInitial_op x).1 hx))

/-- Pointed objects have the limits of every shape of which the ambient quasicategory has
limits. -/
theorem exists_isFinalCone_pointedObject
    (hC : ∀ p : L ⟶ C, ∃ (c : L ⊗ Δ[1] ⟶ C) (y : C _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ IsFinalCone c y)
    (hterm : ∃ t, IsHomTerminal C t) (q : L ⟶ (pointedObjectCategory C : SSet.{u})) :
    ∃ (h : L ⊗ Δ[1] ⟶ (pointedObjectCategory C : SSet.{u}))
      (x : (pointedObjectCategory C : SSet.{u}) _⦋0⦌),
      ι₁ ≫ h = q ∧ ι₀ ≫ h = const x ∧ IsFinalCone h x := by
  let P := pointedObjectCategory C
  obtain ⟨h', x', h'₁, h'₀, -, hk⟩ := exists_isFinalCone_evalAt (q ≫ P.ι) hC
  obtain ⟨t, ht⟩ := hterm
  have hx' : x' ∈ P.obj (op ⦋0⦌) := by
    apply (mem_pointedObjectCategory_iff x').2
    rw [← evalAt_app_eq_homOfVertex_app]
    refine (hk _).isHomTerminal_apex ?_ ht fun l => ?_
    · rw [reassoc_of% h'₀, const_comp]
    · rw [reassoc_of% h'₁]
      exact isHomTerminal_evalAt_zero (q.app _ l)
  obtain ⟨g, rfl⟩ := (SSet.isFullInclusion_fullSubcomplex _).exists_lift h' (i := P.ι) fun y => by
    obtain ⟨l, s⟩ := y
    obtain ⟨j, rfl⟩ := (SSet.stdSimplex.obj₀Equiv (n := 1)).symm.surjective s
    fin_cases j
    · refine ⟨⟨x', hx'⟩, ?_⟩
      exact ((congrArg (fun φ : L ⟶ (ihom Δ[1]).obj C => φ.app _ l) h'₀).trans
        (const_app_vertex x' l)).symm.trans
        (congrArg (h'.app (op ⦋0⦌)) (Prod.ext rfl (const_app_vertex (X := L)
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) l)))
    · refine ⟨q.app _ l, ?_⟩
      exact (congrArg (fun φ : L ⟶ (ihom Δ[1]).obj C => φ.app _ l) h'₁).symm.trans
        (congrArg (h'.app (op ⦋0⦌)) (Prod.ext rfl (const_app_vertex (X := L)
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) l)))
  refine ⟨g, ⟨x', hx'⟩, ?_, ?_, ?_⟩
  · rw [← cancel_mono P.ι, Category.assoc, h'₁]
  · rw [← cancel_mono P.ι, Category.assoc, h'₀]
    exact (const_comp (⟨x', hx'⟩ : (P : SSet.{u}) _⦋0⦌) P.ι).symm
  · exact isFinalCone_pointedObject_of_forget
      ((Category.assoc g P.ι _) ▸ hk (SSet.stdSimplex.obj₀Equiv.symm 1))

end InfinityCat

namespace InfinityFoundations

open InfinityCat (pullbackDiagrams)

namespace spectra.objects

variable {X L : SSet.{u}} [Quasicategory X]

omit [Quasicategory X] in
/-- A spectrum object has zero objects off the diagonal of each square and each square is a
pullback square. -/
theorem mem_iff (x : ((ihom (staircase.{u} : SSet.{u})).obj X) _⦋0⦌) :
    x ∈ (spectra.objects X).obj (op ⦋0⦌) ↔ ∀ n,
      IsZeroVertex X ((staircaseSquare n ≫ homOfVertex x).app _ (unitSquareVertex 0 1)) ∧
      IsZeroVertex X ((staircaseSquare n ≫ homOfVertex x).app _ (unitSquareVertex 1 0)) ∧
      IsPullbackSquare ((unitSquareTriangle 0 1).map (staircaseSquare n ≫ homOfVertex x))
        ((unitSquareTriangle 1 0).map (staircaseSquare n ≫ homOfVertex x)) := by
  rw [spectra.objects, InfinityCat.vertex_mem_fullSubcomplex_iff]
  refine forall_congr' fun n => ?_
  rw [loopDiagrams, vertex_mem_fullSubcomplex_iff_pred, IsExactTriangle, squareCorner,
    squareCorner, homOfVertex_pre_app_vertex]
  exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩

/-- Spectrum objects, by their zero objects and pullback squares. -/
theorem eq_pullbackDiagrams (h₀ : ∃ z, IsZeroVertex X z) :
    spectra.objects X = pullbackDiagrams
      ((Set.range fun n => (staircaseSquare n).app _ (unitSquareVertex 0 1)) ∪
        Set.range fun n => (staircaseSquare n).app _ (unitSquareVertex 1 0))
      (Set.range staircaseSquare) X := by
  have hz (x : X _⦋0⦌) : IsZeroVertex X x ↔ IsHomTerminal X x := ⟨fun h => h.2, fun h =>
    InfinityCat.isZeroVertex_of_isStronglyFinal h₀
      ((InfinityCat.isStronglyFinal_iff_isHomTerminal _).2 h)⟩
  refine congrArg (InfinityCat.fullSubcomplex _) (Set.ext fun F =>
    (InfinityCat.vertex_mem_fullSubcomplex_iff _).symm.trans ((mem_iff F).trans ?_))
  change (∀ n, _ ∧ _ ∧ _) ↔ (∀ t ∈ _, _) ∧ ∀ q ∈ _, _
  simp only [hz, Set.mem_union, or_imp, forall_and, Set.forall_mem_range,
    evalAt_app_eq_homOfVertex_app, and_assoc]
  rfl

/-- **A limit of spectrum objects taken vertex by vertex is a spectrum object.** -/
theorem mem_of_isFinalCone_evalAt
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ (c : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ X) (y : X _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ InfinityCat.IsFinalCone c y)
    (h₀ : ∃ z, IsZeroVertex X z)
    {h : L ⊗ Δ[1] ⟶ (ihom (staircase.{u} : SSet.{u})).obj X}
    {x : ((ihom (staircase.{u} : SSet.{u})).obj X) _⦋0⦌} (hι₀ : ι₀ ≫ h = const x)
    (hh : ∀ b, InfinityCat.IsFinalCone (h ≫ evalAt X b) ((evalAt X b).app _ x))
    (hl : ∀ l : L _⦋0⦌, (ι₁ ≫ h).app _ l ∈ (spectra.objects X).obj (op ⦋0⦌)) :
    x ∈ (spectra.objects X).obj (op ⦋0⦌) := by
  rw [eq_pullbackDiagrams h₀] at hl ⊢
  exact InfinityCat.mem_pullbackDiagrams_of_isFinalCone_evalAt hX (h₀.imp fun _ h => h.2) hι₀ hh hl

/-- **Spectrum objects have the limits that are taken vertex by vertex.** -/
theorem exists_isFinalCone
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ (c : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ X) (y : X _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ InfinityCat.IsFinalCone c y)
    (h₀ : ∃ z, IsZeroVertex X z)
    (hL : ∀ p : L ⟶ X, ∃ (c : L ⊗ Δ[1] ⟶ X) (y : X _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ InfinityCat.IsFinalCone c y)
    (q : L ⟶ (spectra.objects X : SSet.{u})) :
    ∃ (h : L ⊗ Δ[1] ⟶ (spectra.objects X : SSet.{u}))
      (x : (spectra.objects X : SSet.{u}) _⦋0⦌),
      ι₁ ≫ h = q ∧ ι₀ ≫ h = const x ∧ InfinityCat.IsFinalCone h x := by
  revert q
  rw [eq_pullbackDiagrams h₀]
  exact InfinityCat.exists_isFinalCone_pullbackDiagrams hX (h₀.imp fun _ h => h.2) hL

/-- **Spectrum objects have a zero object.** -/
theorem exists_isZeroVertex (h₀ : ∃ z, IsZeroVertex X z) :
    ∃ E, IsZeroVertex (spectra.objects X : SSet.{u}) E := by
  obtain ⟨z, hz⟩ := h₀
  refine ⟨⟨_, const_mem_spectrumObjects hz⟩,
    (SSet.isFullInclusion_infinityCat_fullSubcomplex _).isZeroVertex_of_app
      (InfinityCat.isZeroVertex_of_evalAt fun k => ?_)⟩
  change IsZeroVertex _ ((evalAt _ k).app _ (diagramVertex (SSet.const z)))
  rw [evalAt_app_diagramVertex, SSet.const_app_vertex]
  exact hz

/-- **Spectrum objects have fibres.** -/
theorem exists_fibreSquare
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ (c : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ X) (y : X _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ InfinityCat.IsFinalCone c y)
    (h₀ : ∃ z, IsZeroVertex X z) {E F : (spectra.objects X : SSet.{u}) _⦋0⦌} (f : Edge E F) :
    ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (spectra.objects X : SSet.{u}),
      z.app _ (unitSquareEdge 1 0 1 1).edge = f.edge ∧
        IsZeroVertex (spectra.objects X : SSet.{u}) (z.app _ (unitSquareVertex 0 1)) ∧
        IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  have : Quasicategory (spectra.objects X : SSet.{u}) :=
    InfinityCat.quasicategory_fullSubcomplex _
  obtain ⟨O, hO⟩ := exists_isZeroVertex h₀
  obtain ⟨g⟩ := (InfinityCat.isStronglyInitial_of_isHomInitial hO.1).nonempty_edge F
  obtain ⟨h, x, h₁, hι₀, hh⟩ := exists_isFinalCone hX h₀ hX (hornCospan f g)
  obtain ⟨z, hz, hpb⟩ := InfinityCat.exists_pullbackSquare hι₀ hh
  rw [h₁, InfinityCat.ι₁_cospanCollapse_comp] at hz
  have hf := congrArg (fun φ => SSet.yonedaEquiv (horn₂₂.ι₀₂ ≫ φ)) hz
  have hg := congrArg (fun φ => SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ φ)) hz
  simp only [hornCospan, horn₂₂.isPushout.inl_desc, horn₂₂.isPushout.inr_desc,
    Equiv.apply_symm_apply] at hf hg
  refine ⟨z, hf, ?_, hpb⟩
  have hv : z.app _ (unitSquareVertex 0 1) = O :=
    ((unitSquareEdge 0 1 1 1).map z).src_eq.symm.trans
      ((congrArg ((spectra.objects X : SSet.{u}).δ 1) hg).trans g.src_eq)
  rw [hv]
  exact hO

end spectra.objects

end InfinityFoundations
