/-
The Chern–Simons line of a finite group is the metrized line of a cocycle.
-/
import Canon.Lemmas.ChernSimons.SurfaceCycles
import Canon.Lemmas.FiniteGauge.CoveringBridge
import Canon.Lemmas.FiniteGauge.MetrizedLine
import Canon.Lemmas.FurtherTheory.ChernSimons.FiniteGaugeGroup
import Canon.Lemmas.FurtherNotions.ClassicalLine.Isometry
import Canon.FurtherNotions.ClassicalLine

/-!
# The Chern–Simons line of a finite group

A cocycle `α` of degree three of the base of a universal bundle of a finite group `G`, with values
in the circle group, gives a line to every principal `G`-bundle over a closed oriented surface: the
metrized line. It also gives a level and universal data, and these give the Chern–Simons line. The
two lines are isometric, and their elements have the same values.

## Main results

* `FurtherNotions.ClassicalLine.exists_hermitianLine_metrizedLine`: the isometry of the two lines.
* `FurtherNotions.ClassicalLine.exists_isometry_metrizedLine`: every cocycle has such universal data.
-/

open AlgebraicTopology ChernSimons FiniteGauge MulOpposite
open BordismB (FundamentalCycle)
open FurtherTheory.ChernSimons.FiniteGaugeGroup
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.ClassicalLine

section Chains

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- The phase of a pulled back cochain on the singular chain of a smooth chain is its value on the
smooth chain. -/
theorem chainPhase_toSingularChain {Y : Type} [TopologicalSpace Y] {k : ℕ} (γ : C(M, Y))
    (α : singularCochain Y (Additive Circle) k) (c : Manifold.SmoothSimplex I M k →₀ ℤ) :
    chainPhase (singularCochainMap ℤ (Additive Circle) k γ α) (Manifold.toSingularChain k c) =
      (pairing I γ α c).toMul :=
  congrArg Additive.toMul (Finsupp.linearCombination_mapDomain ℤ _ c)

/-- A map that fixes the points of a smooth simplex fixes its singular simplex. -/
theorem singularSimplexMap_toSingular {k : ℕ} (f : C(M, M)) (σ : Manifold.SmoothSimplex I M k)
    (hf : ∀ x, f (σ.1 x) = σ.1 x) : singularSimplexMap k f σ.toSingular = σ.toSingular := by
  apply (TopCat.toSSetObjEquiv (TopCat.of M) _).injective
  refine ContinuousMap.ext fun x => ?_
  rw [Manifold.SmoothSimplex.toSingular_apply, ← hf x]
  exact congrArg f (σ.toSingular_apply x)

/-- The retraction of the line times a space to the cylinder over the space. -/
def retraction (M : Type) [TopologicalSpace M] : C(ℝ × M, unitInterval × M) :=
  ⟨fun p => (Set.projIcc 0 1 zero_le_one p.1, p.2), by fun_prop⟩

/-- The inclusion of the cylinder over a space in the line times the space. -/
def inclusion (M : Type) [TopologicalSpace M] : C(unitInterval × M, ℝ × M) :=
  ⟨fun p => (p.1, p.2), by fun_prop⟩

/-- The product of the unit path with a chain lies in the cylinder. -/
theorem push_retraction_crossOne (y : Manifold.SmoothSimplex I M 2 →₀ ℤ) :
    singularChainPush 3 ((inclusion M).comp (retraction M)) (Manifold.toSingularChain 3
        (Manifold.crossOne 2 (Finsupp.single Manifold.SmoothSimplex.unitPath 1) y)) =
      Manifold.toSingularChain 3
        (Manifold.crossOne 2 (Finsupp.single Manifold.SmoothSimplex.unitPath 1) y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single τ n =>
    simp only [Manifold.crossOne_single, map_smul, map_sum, Manifold.toSingularChain_single]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => congrArg _ ?_)
    rw [singularChainPush_single, singularSimplexMap_toSingular _ _ fun x => ?_]
    have h : (Manifold.SmoothSimplex.unitPath.comap (Manifold.edgeMap j)).1 x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(stdSimplex.map (Manifold.edgeMap j) x).2.1 1,
        stdSimplex.le_one (stdSimplex.map (Manifold.edgeMap j) x) 1⟩
    exact Prod.ext (congrArg Subtype.val (Set.projIcc_of_mem zero_le_one h)) rfl

end Chains

/-- A smooth fundamental cycle of a surface, as a singular one. -/
def toFundamentalCycle {Y : BordismB.ClosedOrientedManifold 2}
    (y : Manifold.SmoothFundamentalCycle Y.orientation 2) : FundamentalCycle Y :=
  ⟨Manifold.toSingularChain 2 y.chain, y.isFundamentalCycle⟩

/-- The cylinder over a smooth fundamental cycle of a surface, as a chain of the cylinder over the
surface. -/
def cylinderChain {Y : BordismB.ClosedOrientedManifold 2}
    (y : Manifold.SmoothFundamentalCycle Y.orientation 2) :
    ChainBetween
      ((toFundamentalCycle y).push ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))
      ((toFundamentalCycle y).push ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier))) where
  chain := singularChainPush 3 (retraction Y.carrier) (Manifold.toSingularChain 3
    (Manifold.crossOne 2 (Finsupp.single Manifold.SmoothSimplex.unitPath 1) y.chain))
  boundary_eq := by
    have h := Manifold.chainBoundary_crossOne_two Manifold.SmoothSimplex.unitPath y.chain
    rw [y.chainBoundary_eq_zero, map_zero, add_zero] at h
    rw [singularChainBoundary_singularChainPush, Manifold.singularChainBoundary_toSingularChain, h,
      map_sub, map_sub, Manifold.toSingularChain_pushChain, Manifold.toSingularChain_pushChain]
    have e : ∀ (t : ℝ) (s : unitInterval), (s : ℝ) = t →
        ∀ h : Continuous fun p : Y.carrier => (t, p),
          (retraction Y.carrier).comp ⟨fun p => (t, p), h⟩ =
            (ContinuousMap.const Y.carrier s).prodMk (ContinuousMap.id Y.carrier) := by
      rintro _ s rfl h
      ext1 p
      exact Prod.ext (Set.projIcc_val zero_le_one s) rfl
    refine congrArg₂ (· - ·) ?_ ?_
    · refine (singularChainPush_comp 2 _ _ _).symm.trans ?_
      rw [e _ 1 Manifold.SmoothSimplex.unitPath_vertex_one.symm]
      rfl
    · refine (singularChainPush_comp 2 _ _ _).symm.trans ?_
      rw [e _ 0 Manifold.SmoothSimplex.unitPath_vertex_zero.symm]
      rfl

section Line

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] {B : Type}
  [TopologicalSpace B] {P : FiniteGauge.PrincipalBundleB G B}

/-- An equivariant map of the total space of a bundle is a classifying map. -/
theorem exists_classifyingMap {Y : Type} [TopologicalSpace Y] {Q : PrincipalBundle.{0} G Y}
    (F : C(Q.E, P.TotalSpace)) (hF : ∀ (g : G) q, F (op g • q) = op g • F q) :
    ∃ f : FiniteGauge.PrincipalBundleB.ClassifyingMap P Q.toCovering, ∀ q, f.toMap q = F q := by
  obtain ⟨h, hh⟩ := Q.toCovering.exists_continuousMap_proj_eq P (T := PUnit.{1})
    (F.comp ⟨Prod.snd, continuous_snd⟩) fun g _ q => hF g.unop q
  exact ⟨⟨(F, h.comp ⟨fun y => (PUnit.unit, y), by fun_prop⟩), fun g q => hF g.unop q,
    fun q => hh PUnit.unit q⟩, fun _ => rfl⟩

variable [ContractibleSpace P.TotalSpace] {α : singularCochain B (Additive Circle) 3}
  {hα : singularCoboundary ℤ B (Additive Circle) 3 α = 0}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam} {γ : C(D.B, B)}
  {Φ : C(D.bundle.E, P.TotalSpace)}

/-- The values of an element of the metrized line at the classifying maps that come from the
universal data are an element of the Chern–Simons line. -/
theorem mem_line (hΦγ : ∀ p, P.proj (Φ p) = γ (D.bundle.proj p))
    (hD : ∀ C, D.cochainPhase C = ((pairing D.IB γ α C).toMul : ℂ)) (S : SurfaceField I G)
    (hΦ : ∀ (g : G) p, Φ (op g • p) = op g • Φ p)
    (f : PrincipalBundle.connectionMaps D.connection S.connection →
      FiniteGauge.PrincipalBundleB.ClassifyingMap P S.bundle.toCovering)
    (hf : ∀ F q, (f F).toMap q = Φ (F.1 q))
    (l : metrizedLine P α hα S.bundle.toCovering) :
    (fun F y => l (f F) (toFundamentalCycle y)) ∈ D.line S.surface.orientation S.connection := by
  have hbase : ∀ (F : PrincipalBundle.connectionMaps D.connection S.connection) q,
      (f F).base (S.bundle.proj q) = γ (D.bundle.proj (F.1 q)) := fun F q =>
    (((f F).proj_toMap q).symm.trans (congrArg P.proj (hf F q))).trans (hΦγ _)
  refine ⟨fun y F₀ F₁ K hK h0 h1 k hk hkK => ?_, fun F y y' w hw b hb hbF => ?_⟩
  · let h : FiniteGauge.PrincipalBundleB.ClassifyingHomotopy (f F₀) (f F₁) :=
      ⟨(⟨fun p => Φ (K (p.1, p.2)), Φ.continuous.comp (hK.1.continuous.comp (by fun_prop))⟩,
        ⟨fun p => γ (k (p.1, p.2)), γ.continuous.comp (hk.continuous.comp (by fun_prop))⟩),
        fun q => (congrArg Φ (h0 q)).trans (hf F₀ q).symm,
        fun q => (congrArg Φ (h1 q)).trans (hf F₁ q).symm,
        fun g t q => (congrArg Φ (hK.2.1 g.unop t q)).trans (hΦ g.unop _),
        fun t q => (hΦγ _).trans (congrArg γ (hkK t q).symm)⟩
    refine (metrizedLine.apply_eq_of_homotopy l h (cylinderChain y)).trans ?_
    have e : h.base = (γ.comp ⟨k, hk.continuous⟩).comp (inclusion S.surface.carrier) := rfl
    show (chainPhase _ (singularChainPush 3 _ _) : ℂ) * _ = _
    rw [chainPhase_singularCochainMap, e, singularChainPush_comp,
      ← singularChainPush_comp _ (inclusion _), push_retraction_crossOne,
      ← chainPhase_singularCochainMap, chainPhase_toSingularChain, ← pairing_pushChain hk, ← hD]
    rfl
  · have e : (f F).base = γ.comp ⟨b, hb.continuous⟩ := by
      ext1 x
      obtain ⟨q, rfl⟩ := S.bundle.toCovering.isQuotientCoveringMap.surjective x
      exact (hbase F q).trans (congrArg γ (hbF q).symm)
    refine (metrizedLine.apply_eq l (f F) (y := toFundamentalCycle y) (y' := toFundamentalCycle y')
      ⟨Manifold.toSingularChain 3 w, ?_⟩).trans ?_
    · rw [Manifold.singularChainBoundary_toSingularChain, hw, map_sub]
      rfl
    · rw [e, chainPhase_toSingularChain, ← pairing_pushChain hb, hD]

/-- **The line of a discrete group.** Let the cochain of the universal data be, modulo the integers,
the pullback of the cocycle `α` along a map `γ` that is covered by an equivariant map `Φ` to the
universal bundle `P`. Then the Hermitian line is isometric to Freed and Quinn's metrized line of
`α`, and corresponding elements have the same values. -/
theorem exists_hermitianLine_metrizedLine (hΦγ : ∀ p, P.proj (Φ p) = γ (D.bundle.proj p))
    (hD : ∀ C, D.cochainPhase C = ((pairing D.IB γ α C).toMul : ℂ)) (S : SurfaceField I G)
    (hΦ : ∀ (g : G) p, Φ (op g • p) = op g • Φ p) :
    ∃ e : metrizedLine P α hα S.bundle.toCovering ≃ₗᵢ[ℂ] hermitianLine D S,
      ∀ (l : metrizedLine P α hα S.bundle.toCovering) F
        (y : Manifold.SmoothFundamentalCycle S.surface.orientation 2)
        (f : FiniteGauge.PrincipalBundleB.ClassifyingMap P S.bundle.toCovering),
        (∀ q, f.toMap q = Φ (F.1 q)) →
          (show D.line S.surface.orientation S.connection from e l).1 F y =
            l f ⟨Manifold.toSingularChain 2 y.chain, y.isFundamentalCycle⟩ := by
  choose f hf using fun F : PrincipalBundle.connectionMaps D.connection S.connection =>
    exists_classifyingMap (P := P) (Q := S.bundle)
      (Φ.comp ⟨F.1, F.2.1.continuous⟩) fun g q => (congrArg Φ (F.2.2.1 g q)).trans (hΦ g _)
  obtain ⟨⟨F₀⟩, ⟨y₀⟩⟩ := exists_classifying_cycle D S
  let L : metrizedLine P α hα S.bundle.toCovering →ₗᵢ[ℂ] hermitianLine D S :=
    { toFun := fun l => (⟨fun F y => l (f F) (toFundamentalCycle y),
        mem_line hΦγ hD S hΦ f hf l⟩ : D.line S.surface.orientation S.connection)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := fun l => by
        rw [norm_hermitianLine D _ F₀ y₀, metrizedLine.norm_eq l (f F₀) (toFundamentalCycle y₀)]
        rfl }
  refine ⟨LinearIsometryEquiv.ofSurjective L fun s => ?_, fun l F y f' hf' => ?_⟩
  · obtain ⟨l, hl⟩ := metrizedLine.exists_apply_eq_of (α := α) (hα := hα) (f F₀)
      (toFundamentalCycle y₀) ((show D.line S.surface.orientation S.connection from s).1 F₀ y₀)
    exact ⟨l, lineOf_ext_apply hl⟩
  · obtain rfl : f' = f F := FiniteGauge.PrincipalBundleB.ClassifyingMap.ext_toMap fun q =>
      (hf' q).trans (hf F q).symm
    rfl

end Line

/-- The left action of the group on the total space, through inverses. -/
local instance inverseAction {G : Type} [Group G] {B : Type} [TopologicalSpace B]
    (P : FiniteGauge.PrincipalBundleB G B) : MulAction G P.TotalSpace :=
  MulAction.compHom P.TotalSpace (MulEquiv.inv' G).toMonoidHom

/-- **The Chern–Simons line of a finite group.** A cocycle of degree three of the base of a
universal bundle of a finite group, with values in the circle group, determines universal data
whose Hermitian lines are the metrized lines of the cocycle: for every bundle over a closed oriented
surface the two lines are isometric, and corresponding elements have the same values. -/
theorem exists_isometry_metrizedLine {G : Type} [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) G] [LieGroup (𝓡 0) ∞ G]
    [IsTopologicalGroup G] {B : Type} [TopologicalSpace B] [T2Space B] [ParacompactSpace B]
    (P : FiniteGauge.PrincipalBundleB G B) [ContractibleSpace P.TotalSpace]
    (α : singularCochain B (Additive Circle) 3)
    (hα : singularCoboundary ℤ B (Additive Circle) 3 α = 0) :
    ∃ (lam : singularCohomologyB ℤ B ℤ 4) (D : UniversalData (𝓡 0) G P.proj lam)
      (Φ : C(D.bundle.E, P.TotalSpace)), (∀ (g : G) p, Φ (op g • p) = op g • Φ p) ∧
        ∀ S : SurfaceField (𝓡 0) G,
          ∃ e : metrizedLine P α hα S.bundle.toCovering ≃ₗᵢ[ℂ] hermitianLine D S,
            ∀ (l : metrizedLine P α hα S.bundle.toCovering) F (y : Manifold.SmoothFundamentalCycle
              S.surface.orientation 2)
              (f : FiniteGauge.PrincipalBundleB.ClassifyingMap P S.bundle.toCovering),
              (∀ q, f.toMap q = Φ (F.1 q)) →
                (show D.line S.surface.orientation S.connection from e l).1 F y =
                  l f ⟨Manifold.toSingularChain 2 y.chain, y.isFundamentalCycle⟩ := by
  have hξ : IsUniversalPrincipalBundle G P.proj :=
    IsPrincipalBundle.isUniversalPrincipalBundle (E := P.TotalSpace)
      (PrincipalBundle.ofCovering P).isPrincipalBundle_inv
  have hα' : ∃ β : singularCocyclesB ℤ B (AddCircle (1 : ℝ)) 3,
      ∀ σ, AddCircle.toCircle_addChar.toAddMonoidHom (β.1 σ) = α σ := by
    let e : AddCircle (1 : ℝ) ≃+ Additive Circle :=
      AddEquiv.ofBijective AddCircle.toCircle_addChar.toAddMonoidHom
        ⟨AddCircle.injective_toCircle one_ne_zero, fun z =>
          ((AddCircle.homeomorphCircle one_ne_zero).surjective z.toMul).imp fun x hx =>
            (AddCircle.homeomorphCircle_apply one_ne_zero x).symm.trans hx⟩
    refine ⟨⟨fun σ => e.symm (α σ), mem_singularCocycles_iff.2 (funext fun τ => ?_)⟩,
      fun σ => e.apply_symm_apply (α σ)⟩
    have h := congrFun hα τ
    rw [singularCoboundary_apply_eq_sum] at h ⊢
    simp only [← map_zsmul, ← map_sum]
    exact (congrArg e.symm h).trans (map_zero _)
  obtain ⟨β, hβ⟩ := hα'
  obtain ⟨lam, D, γ, ⟨-, -, Φ, hΦ, hΦγ⟩, hD⟩ := exists_universalData (𝓡 0) hξ β
  have hΦ' : ∀ (g : G) p, Φ (op g • p) = op g • Φ p := fun g p => by
    have h := hΦ g⁻¹ p
    change Φ (op g⁻¹⁻¹ • p) = op g⁻¹⁻¹ • Φ p at h
    rwa [inv_inv] at h
  refine ⟨lam, D, Φ, hΦ', fun S => exists_hermitianLine_metrizedLine hΦγ (fun C => ?_) S hΦ'⟩
  rw [UniversalData.cochainPhase, hD]
  refine congrArg (fun z : Additive Circle => (z.toMul : ℂ)) ?_
  exact (map_pairing AddCircle.toCircle_addChar.toAddMonoidHom γ β.1 C).trans
    (congrArg (fun a => pairing D.IB γ a C) (funext hβ))

end FurtherNotions.ClassicalLine
