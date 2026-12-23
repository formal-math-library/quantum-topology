/-
The annulus with an interval on each boundary circle, for cells and for surfaces.
-/
import Canon.Lemmas.CategoryTheory.Twisted.Transport
import Canon.Lemmas.FurtherNotions.CircleCap.Proofs.ResolutionCap
import Canon.Lemmas.FurtherNotions.CircleCapping.Proofs.ModuliCaps
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.OpenChains
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.Annulus.Cells
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.Annulus.Composite
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.Comparison
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.SingleSurfaces
import Canon.Lemmas.StatementNotions.OpenModuli.Proofs.CellularModel

/-!
# The annulus over the roof

Gluing an annulus from an interval to a circle and an annulus from this circle to an interval gives
an annulus with an interval on each boundary circle.  The cells and the surfaces that arise in this
way come from one morphism of the roof, up to boundaries and a scalar that is not zero.

## Main definitions

* `FurtherNotions.OpenClosedModuli.annulusHom`: the annulus, as a chain of cells.
* `FurtherNotions.OpenClosedModuli.annulusFlags`: its filling systems.

## Main results

* `FurtherNotions.OpenClosedModuli.exists_roof_annulus`: **the annulus over the roof.**
-/

open CategoryTheory ChainFactorization ChainFactorization.DerivedExtension StatementNotions.OpenModuli
open SurfaceFamily (orientationTheory)
open DGSymmetricMonoidalCategory FurtherNotions.CircleCap FurtherNotions.CircleCapping

universe u

noncomputable section

/-- A morphism that is homologous to a multiple of `g` is so to a multiple by a scalar that is not
zero, if `g` is a boundary whenever it is one. -/
theorem StatementNotions.OpenModuli.AreHomologous.exists_smul {K : Type*} [Field K] {C : Type*}
    [Category* C] [Preadditive C] [Linear K C] [ChainDGCategory K C] {X Y : C} {f g : X ⟶ Y} {r : K}
    (h : AreHomologous f (r • g)) (h' : f ∈ LinearMap.range (ChainDGCategory.d X Y) →
      g ∈ LinearMap.range (ChainDGCategory.d X Y)) : ∃ c : K, c ≠ 0 ∧ AreHomologous f (c • g) := by
  obtain rfl | hr := eq_or_ne r 0
  · rw [AreHomologous, zero_smul, sub_zero] at h
    exact ⟨1, one_ne_zero, sub_mem h (Submodule.smul_mem _ _ (h' h))⟩
  · exact ⟨r, hr, h⟩

namespace FurtherNotions.OpenClosedModuli

open OrientedSimplicialSet

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- One interval from `b` to `b`. -/
abbrev capBoundary (b : L) : OpenBoundary L := ⟨capInterval b, rfl⟩

variable (K d) in
/-- The annulus with an interval from `b` to `b` on each boundary circle, as a chain of cells. -/
def annulusHom (b : L) : openObj K d (capBoundary b) ⟶ openObj K d (capBoundary b) :=
  ObjectProperty.homMk (closeInterval K d b ≫ openCircle K d b)

theorem annulusHom_eq (b : L) :
    annulusHom K d b = ObjectProperty.homMk (chainClass K d (annulusRims b)) :=
  congrArg ObjectProperty.homMk (closeInterval_openCircle K d b)

variable (K d) in
/-- The filling systems of this annulus. -/
def annulusFlags (b : L) : ((fillingFlags (orientationTheory L)).hom (capBoundary b)
    (capBoundary b)).Chains K d :=
  (Universal.contraction L K d).discSystem.chainMap (capBoundary b) (capBoundary b)
    (annulusHom K d b)

theorem annulusFlags_mem_reachedChains (b : L) : annulusFlags K d b ∈
    reachedChains K d (orientationTheory L) (capBoundary b) (capBoundary b) (-1) := by
  have h := hasReachedValue_annulusRims (K := K) (d := d) b
  have e := congrArg ((Universal.contraction L K d).discSystem.chainMap (capBoundary b)
    (capBoundary b)) (annulusHom_eq (K := K) (d := d) b)
  exact (congrArg (· ∈ reachedChains K d _ _ _ _) e).mpr h

theorem proj_annulusFlags (b : L) :
    (ModuliPart.fillingClasses (α := capBoundary b) (β := capBoundary b)
      (entriesPart (α := (capBoundary b).1) (capBoundary b).1 Set.univ) (orientationTheory L)).proj
        K d (annulusFlags K d b) = annulusFlags K d b := by
  have hI : entriesProj Set.univ (annulusHom K d b).hom = (annulusHom K d b).hom := by
    rw [show (annulusHom K d b).hom = _ from closeInterval_openCircle K d b]
    exact (isInvariant_hasEntries Set.univ).proj_chainClass (isNodal_openCircles
      (fun _ => ⟨rfl, rfl⟩) (fun k => k.elim0) (isNodal_capCell b)) fun o _ =>
        hasEntries_openCircles (isNodal_capCell b) o ⟨o, rfl⟩
  have h := functor_map_entriesProj Set.univ (annulusHom K d b)
  rw [hI] at h
  exact h.symm

theorem annulusHom_mem (b : L) :
    annulusHom K d b ∈ ChainDGCategory.homDeg (openObj K d (capBoundary b))
      (openObj K d (capBoundary b)) (-d) := by
  have h := ChainDGCategory.comp_mem (closeInterval_mem K d b) (openCircle_mem K d b)
  rw [zero_add] at h
  exact h

theorem d_annulusHom (b : L) : ChainDGCategory.d (openObj K d (capBoundary b))
    (openObj K d (capBoundary b)) (annulusHom K d b) = 0 :=
  ObjectProperty.hom_ext _ ((ChainDGCategory.closed (OpenClosed K d L)).comp_mem _ _
    (d_closeInterval K d b) (d_openCircle K d b))

theorem annulusFlags_mem (b : L) : annulusFlags K d b ∈
    ((fillingFlags (orientationTheory L)).hom (capBoundary b) (capBoundary b)).ofDegree K d (-d) :=
  (Universal.contraction L K d).discSystem.chainMap_mem (annulusHom_mem b)

theorem boundary_annulusFlags (b : L) : boundary K d _ (annulusFlags K d b) = 0 :=
  Supplements.CellularModel.d_chainMap_eq_zero (d_annulusHom b)

/-- **The annulus lifts to surfaces with filling systems**, which are a multiple of any single
annulus up to a boundary. -/
theorem exists_annulus_lift (b : L)
    {x : StatementNotions.OpenModuli.OrientedFamily (capBoundary b) (capBoundary b) 0}
    (hx : (annuliPart (capInterval b) (capInterval b)).mem x.1.toOpen) :
    ∃ (r : K) (y : ((flaggedSurfaces (orientationTheory L)).hom (capBoundary b)
        (capBoundary b)).Chains K d), boundary K d _ y = 0 ∧
      ((flaggedSurfacesToFlags (orientationTheory L)).map (capBoundary b)
        (capBoundary b)).mapChains K d y = annulusFlags K d b ∧
      forgetChains (capBoundary b) (capBoundary b) K d y - r • chain K d x.cls ∈
        LinearMap.range (boundary K d
          ((StatementNotions.OpenModuli.surfaceCategory L).hom (capBoundary b) (capBoundary b))) := by
  have h : (d * -(capBoundary b).1.numOpen : ℤ) = -d := by
    show d * -((1 : ℕ) : ℤ) = -d
    simp
  obtain ⟨y, -, h1, h2, r, h3⟩ := exists_lift_surface (α := capBoundary b) (β := capBoundary b) rfl
    (boundary_annulusFlags (K := K) (d := d) b) (h ▸ annulusFlags_mem b)
    (annulusFlags_mem_reachedChains b) (proj_annulusFlags b) hx
  exact ⟨r, y, h1, h2, h3⟩

/-- The chains on moduli spaces that a morphism of the roof gives. -/
theorem roofChains_map {α β : OpenBoundary L} (e : roofObj K d α ⟶ roofObj K d β) :
    ((roofChains K d L).map e : SurfaceChains (StatementNotions.OpenModuli.det K d α β)) =
      (SurfaceChains.equiv K d α β).symm (forgetChains α β K d (DGPullback.right _ _ e)) := by
  have key (x : (⟨α⟩ : ModuliChains K d L) ⟶ ⟨β⟩) : OpenClosedChains.ofOpenMap x = x := rfl
  dsimp only [roofChains, DGSymmetricMonoidalFunctor.comp, CategoryTheory.Functor.comp,
    DGPullback.sndFunctor, forgetFlags, OpenClosedChains.openInclusion, ModuliChains.ofClasses,
    toSurfaceClasses, OrientedCategory.Hom.chainFunctor]
  refine (key _).trans ?_
  rfl

omit [CharZero K] in
/-- The class of a composite of two surfaces. -/
theorem equiv_comp_single {α : OpenClosedBoundary L} {β γ : OpenBoundary L}
    {w : OpenClosedModuli.OrientedFamily γ.1 α 0} {a : OpenClosedModuli.OrientedFamily α β.1 0}
    {z : OpenClosedModuli.OrientedFamily γ.1 β.1 0} (hz : w.IsComposite a z)
    {x : SurfaceChains (det K d γ.1 α)} {y : SurfaceChains (det K d α β.1)}
    (hx : classEquiv K d γ.1 α x = chain K d w.cls)
    (hy : classEquiv K d α β.1 y = chain K d a.cls) :
    SurfaceChains.equiv K d γ β (comp K d γ.1 α β.1 y x) = chain K d z.toOpen.cls := by
  refine (equiv_open K d _).trans ((congrArg _ ?_).trans ((Hom.mapChains_chain _ _).trans
    (congrArg _ (openMap_cls z))))
  rw [classEquiv_comp, hx, hy, OrientedPairing.cross_vertex_right _ _ _ (𝟙 _), op_id,
    CategoryTheory.Functor.map_id, ← OpenClosedModuli.OrientedFamily.comp_cls hz]
  rfl

/-- The annulus with an interval on each boundary circle over the roof, up to some scalar. -/
theorem exists_roof_smul_annulus (b : L)
    {am : (⟨capInterval b⟩ : OpenClosedChains K d L) ⟶ ⟨circleBoundary L⟩}
    (ham : IsAnnulusChain (γ := ⟨capInterval b, rfl⟩) Set.univ am)
    {km : (⟨circleBoundary L⟩ : OpenClosedChains K d L) ⟶ ⟨capInterval b⟩}
    (hkm : IsCapChain (β := ⟨capInterval b, rfl⟩) Set.univ km) :
    ∃ (c : K) (e : roofObj K d ⟨capInterval b, rfl⟩ ⟶ roofObj K d ⟨capInterval b, rfl⟩),
      ChainDGCategory.d _ _ e = 0 ∧
      AreHomologous ((roofCells K d L).map e) (closeInterval K d b ≫ openCircle K d b) ∧
      AreHomologous ((roofChains K d L).map e) (c • am ≫ km) := by
  obtain ⟨w, e₀, g₀, hw, -, hw'⟩ := ham
  obtain ⟨a, e₁, g₁, ha, -, ha'⟩ := hkm
  obtain ⟨z, hz⟩ := OpenClosedModuli.OrientedFamily.exists_isComposite w a
  obtain ⟨r, y, hy, hy', u, hu⟩ := exists_annulus_lift (K := K) (d := d) b (x := z.toOpen)
    (mem_annuliPart hw ha rfl rfl hz)
  let e : roofObj K d (capBoundary b) ⟶ roofObj K d (capBoundary b) :=
    DGPullback.homMk (annulusHom K d b) y ((Category.comp_id _).trans (hy'.symm.trans
      (Category.id_comp (X := (⟨capBoundary b⟩ : OrientedCategory.ChainCategory _ K d)) _).symm))
  refine ⟨r, e, DGPullback.hom_ext (d_annulusHom b) hy, ?_, ?_⟩
  · refine ⟨0, (map_zero _).trans (sub_self _).symm⟩
  · let E := SurfaceChains.equiv K d (capBoundary b) (capBoundary b)
    let c : SurfaceChains (StatementNotions.OpenModuli.det K d (capBoundary b) (capBoundary b)) :=
      comp K d _ _ _ km am
    have hc : E c = chain K d z.toOpen.cls := equiv_comp_single hz hw' ha'
    have h := map_sub E (E.symm (forgetChains (capBoundary b) (capBoundary b) K d y)) (r • c)
    rw [map_smul, E.apply_symm_apply, hc, ← hu] at h
    have h' : SurfaceChains.boundary (StatementNotions.OpenModuli.det K d (capBoundary b)
        (capBoundary b)) (E.symm u) =
          E.symm (forgetChains (capBoundary b) (capBoundary b) K d y) - r • c :=
      E.injective (((SurfaceChains.equiv_boundary _).trans
        (congrArg (boundary K d _) (E.apply_symm_apply u))).trans h.symm)
    refine ⟨E.symm u, ?_⟩
    rw [roofChains_map]
    exact h'

/-- If the annulus with an interval on each boundary circle is a boundary, so is the identity of the
circle. -/
theorem surfaceId_mem_range {b : L}
    (h : closeInterval K d b ≫ openCircle K d b ∈ LinearMap.range (ChainDGCategory.d _ _)) :
    𝟙 (⟨circleBoundary L⟩ : OpenClosed K d L) ∈ LinearMap.range (ChainDGCategory.d _ _) := by
  have hT := isOpening_annuli (K := K) (d := d) (α := circleBoundary L) (γ := capInterval b) rfl
    (.sumEmpty (Fin 1) (Fin 0)) b (fun _ => ⟨rfl, rfl⟩) (fun k => k.elim0)
  obtain ⟨g, hg, hq⟩ := hT.exists_isHomologyIso rfl (isCaps_capCell b)
  obtain ⟨y, hy⟩ := h
  let Q := endsProjection (α := capInterval b) (β := capInterval b) K d
    (Set.range fun k => Equiv.sumEmpty (Fin 1) (Fin 0) (.inl k)) Set.univ
  let x := surfaceId K d (circleBoundary L)
  have h1 : (g x).1 = closeInterval K d b ≫ openCircle K d b := by
    refine (hg x).trans (congrArg (CellList.glueChain K d _ _ _ · (chainClass K d (capCell b))) ?_)
    exact (glueChain_id _).trans (annuli_capInterval K d b)
  refine hq.2.1 x (ChainDGCategory.d_id (⟨circleBoundary L⟩ : OpenClosed K d L))
    ⟨GComplex.koszul K ((1 : ℕ) * d) • Q.proj.rangeRestrict y, Subtype.ext ?_⟩
  rw [LinearMap.smul_apply, map_smul, smul_smul, GComplex.koszul_self, one_smul]
  exact (Q.d_proj y).trans ((congrArg Q.proj (hy.trans h1.symm)).trans (Q.mem_range.1 (g x).2))

/-- If the identity of an object of the cellular category is a boundary, then the surfaces that end
there have no homology. -/
theorem mem_range_of_id_mem_range [Nonempty L] {X Y : OpenClosedBoundary L}
    (h : 𝟙 (⟨Y⟩ : OpenClosed K d L) ∈ LinearMap.range (ChainDGCategory.d _ _))
    {x : SurfaceChains (det K d X Y)} (hx : SurfaceChains.boundary _ x = 0) :
    x ∈ LinearMap.range (SurfaceChains.boundary (det K d X Y)) := by
  obtain ⟨φ, hφ⟩ := exists_isHomologyIso_hom (K := K) (d := d) (⟨X⟩ : OpenClosed K d L) ⟨Y⟩
  obtain ⟨y, hy, hy'⟩ := hφ.2.2 x hx
  have h' := ChainDGCategory.comp_mem_range_left hy h
  rw [Category.comp_id] at h'
  obtain ⟨z, rfl⟩ := h'
  have h' := add_mem hy' ⟨φ z, (LinearMap.congr_fun hφ.1 z).symm⟩
  rwa [LinearMap.comp_apply, sub_add_cancel] at h'

omit [CharZero K] in
theorem IsAnnulusChain.boundary_eq_zero {α : OpenClosedBoundary L} {γ : OpenBoundary L}
    {I : Set (Fin γ.1.numOpen)} {x : SurfaceChains (det K d γ.1 α)} (h : IsAnnulusChain I x) :
    SurfaceChains.boundary (det K d γ.1 α) x = 0 := by
  obtain ⟨a, e, g, -, -, hx⟩ := h
  refine (classEquiv K d γ.1 α).injective ?_
  rw [classEquiv_boundary, hx, map_zero]
  exact OrientedPairing.boundary_chain_zero _

/-- If the annulus with an interval on each boundary circle is a boundary as a surface, then the
identity of the circle is a boundary in the cellular category. -/
theorem id_circle_mem_range {b : L}
    {e : roofObj K d ⟨capInterval b, rfl⟩ ⟶ roofObj K d ⟨capInterval b, rfl⟩}
    (he : ChainDGCategory.d _ _ e = 0)
    (h : AreHomologous ((roofCells K d L).map e) (closeInterval K d b ≫ openCircle K d b))
    (h' : (roofChains K d L).map e ∈ LinearMap.range (ChainDGCategory.d _ _)) :
    𝟙 (⟨circleBoundary L⟩ : OpenClosed K d L) ∈ LinearMap.range (ChainDGCategory.d _ _) := by
  obtain ⟨x, hx⟩ := (isQuasiFullyFaithful_roofChains K d L _ _).2.1 e he h'
  have h3 : (roofCells K d L).map e ∈ LinearMap.range (ChainDGCategory.d _ _) :=
    ⟨(roofCells K d L).map x, ((roofCells K d L).map_d x).symm.trans
      (congrArg (roofCells K d L).map hx)⟩
  have h4 := sub_mem h3 h
  rw [sub_sub_cancel] at h4
  exact surfaceId_mem_range h4

/-- **The annulus over the roof.** Let `am` be an annulus from an interval to a circle and `km` an
annulus from this circle to an interval.  The annulus glued from them corresponds to that of cells,
up to a scalar. -/
theorem exists_roof_annulus (b : L)
    {am : (⟨capInterval b⟩ : OpenClosedChains K d L) ⟶ ⟨circleBoundary L⟩}
    (ham : IsAnnulusChain (γ := ⟨capInterval b, rfl⟩) Set.univ am)
    {km : (⟨circleBoundary L⟩ : OpenClosedChains K d L) ⟶ ⟨capInterval b⟩}
    (hkm : IsCapChain (β := ⟨capInterval b, rfl⟩) Set.univ km) :
    ∃ (c : K) (e : roofObj K d ⟨capInterval b, rfl⟩ ⟶ roofObj K d ⟨capInterval b, rfl⟩), c ≠ 0 ∧
      ChainDGCategory.d _ _ e = 0 ∧
      AreHomologous ((roofCells K d L).map e) (closeInterval K d b ≫ openCircle K d b) ∧
      AreHomologous ((roofChains K d L).map e) (c • am ≫ km) := by
  obtain ⟨r, e, he, h1, h2⟩ := exists_roof_smul_annulus b ham hkm
  have : Nonempty L := ⟨b⟩
  obtain ⟨c, hc, h3⟩ := h2.exists_smul fun h => ChainDGCategory.comp_mem_range_right
    (mem_range_of_id_mem_range (id_circle_mem_range he h1 h) (IsAnnulusChain.boundary_eq_zero ham))
      hkm.boundary_eq_zero
  exact ⟨c, e, hc, he, h1, h3⟩

end FurtherNotions.OpenClosedModuli
