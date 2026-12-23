import Canon.LanglandsStatement.Satake.LoopPoint
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Locality
import Canon.Lemmas.LanglandsSatake.GraphComposition.FactorPoints
import Canon.Lemmas.LanglandsStatement.Satake.AmbientCharts
import Canon.Lemmas.SatakeTheory.PointWindow.LatticeFamilies
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The functor of points of the lattice ambients

The points of a lattice ambient with values in an algebra `R` are the families of direct summands
of the coordinate modules `R ^ (n j × 2N)`, naturally in `R`; the point of a family of matrices is
the family of their row spans.

## Main definitions and results

* `MainEquivalence.LatticeModel.exists_family`: every point comes from a family of equations.
* `MainEquivalence.LatticeModel.summandsEquiv`: points are families of direct summands.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Grassmannian LanglandsStatement SatakeTheory.OneLabel
open scoped Matrix

namespace MainEquivalence.LatticeModel

section Orthogonal

variable {A : Type u} [CommRing A] {ι : Type u} [Fintype ι]

/-- A submodule with projective quotient is the orthogonal of its orthogonal. -/
theorem orth_orth (N : Submodule A (ι → A)) [Module.Projective A ((ι → A) ⧸ N)] :
    orth (orth N) = N := by
  obtain ⟨P, -, hP, hrange⟩ := exists_orth_eq_range N
  refine le_antisymm (fun w hw => ?_) fun v hv w hw => ?_
  · have h : P *ᵥ w = 0 := dotProduct_eq_zero _ fun u => by
      have := hw _ (hrange.ge ⟨u, rfl⟩)
      rwa [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, dotProduct_comm,
        ← Matrix.dotProduct_mulVec, dotProduct_comm] at this
    simpa [h] using hP w
  · rw [dotProduct_comm]
    exact hw v hv

/-- The orthogonal of a submodule with projective quotient has a projective quotient. -/
theorem projective_quotient_orth (N : Submodule A (ι → A)) [Module.Projective A ((ι → A) ⧸ N)] :
    Module.Projective A ((ι → A) ⧸ orth N) := by
  obtain ⟨P, hNP, hP, hrange⟩ := exists_orth_eq_range N
  have hPP : P * P = P := Matrix.ext_iff_mulVec.2 fun v => by
    have := hNP (hP v)
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec] at this
    exact this.symm
  refine Module.Projective.of_split ((orth N).liftQ (LinearMap.id - Pᵀ.mulVecLin) fun w hw => ?_)
    (orth N).mkQ (Submodule.linearMap_qext _ (LinearMap.ext fun w => ?_))
  · obtain ⟨u, rfl⟩ := hrange.le hw
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, Matrix.mulVecLin_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hPP, sub_self]
  · refine (Submodule.Quotient.eq _).2 ?_
    change w - Pᵀ *ᵥ w - w ∈ orth N
    rw [sub_sub_cancel_left]
    exact neg_mem (hrange.ge ⟨w, rfl⟩)

/-- The orthogonal of the kernel of a matrix with an invertible minor is the span of its rows. -/
theorem orth_ker_eq_span {d : ℕ} {M : Matrix (Fin d) ι A} {J : Fin d → ι}
    (h : IsUnit (M.submatrix id J).det) :
    orth (LinearMap.ker M.mulVecLin) = Submodule.span A (Set.range M.row) := by
  obtain ⟨S, hS⟩ := exists_rightInverse h
  refine le_antisymm (fun w hw => ?_) (Submodule.span_le.2 ?_)
  · have hw' : w = (w ᵥ* S) ᵥ* M := dotProduct_eq _ _ fun v => by
      have := hw (v - S *ᵥ (M *ᵥ v)) (by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
          hS, Matrix.one_mulVec, sub_self])
      rwa [dotProduct_sub, sub_eq_zero, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec] at this
    rw [hw', Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩ v hv
    exact congrFun hv i

/-- The quotient by the kernel of a matrix with an invertible minor is projective. -/
theorem projective_quotient_ker {d : ℕ} {M : Matrix (Fin d) ι A} {J : Fin d → ι}
    (h : IsUnit (M.submatrix id J).det) :
    Module.Projective A ((ι → A) ⧸ LinearMap.ker M.mulVecLin) :=
  (LanglandsSatake.isLocallyPresented_ker (exists_rightInverse h).choose_spec).quotient_properties.2.1

end Orthogonal

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ) {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]

/-- Near every prime a point of the ambient over the base is given by matrices. -/
theorem exists_away_isFramedPoint {x : Spec (.of R) ⟶ (ρ.latticeAmbient N K).left}
    (hx : x ≫ (ρ.latticeAmbient N K).hom = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (p : PrimeSpectrum R) :
    ∃ g ∉ p.asIdeal, ∃ V : ∀ j, Submodule (Localization.Away g) (ρ.Slots j N → _),
      IsFramedPoint V
        (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g))) ≫ x) := by
  obtain ⟨d, J, hJ, hmem⟩ := ρ.exists_mem_range_standardChart N K (x p)
  have := ρ.isOpenImmersion_standardChart N K hJ
  let c := ρ.standardChart N K hJ
  obtain ⟨_, ⟨g, rfl⟩, hpg, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens
    |>.exists_subset_of_mem_open (a := p) (ou := (x ⁻¹ᵁ c.opensRange).isOpen) hmem
  let L := Localization.Away g
  let s := Spec.map (CommRingCat.ofHom (algebraMap R L))
  have hrange : Set.range (s ≫ x) ⊆ Set.range c := by
    rintro _ ⟨y, rfl⟩
    exact hsub ((PrimeSpectrum.localization_away_comap_range L g).le ⟨y, rfl⟩)
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift c (s ≫ x) hrange)
  have hfac : Spec.map φ ≫ c = s ≫ x := (congrArg (· ≫ c) hφ).trans (IsOpenImmersion.lift_fac _ _ _)
  have hbase : Spec.map φ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C (R := K))) =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
    rw [← ρ.standardChart_hom N K hJ, ← Category.assoc]
    refine (congrArg (· ≫ (ρ.latticeAmbient N K).hom) hfac).trans ?_
    rw [Category.assoc, hx, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]
  let θ : MvPolynomial (ProductVariables J) K →ₐ[K] L :=
    { toRingHom := φ.hom
      commutes' := fun r => by
        rw [← Spec.map_comp] at hbase
        exact congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of L => f.hom r)
          (Spec.map_injective hbase) }
  refine ⟨g, hpg, fun j => LinearMap.ker ((productNormal J K j).map θ).mulVecLin, d, _, J,
    fun j => ρ.isUnit_det_map_productNormal N K hJ θ j, fun j => rfl, hfac.symm.trans ?_⟩
  exact ρ.map_ambientPoint N _ _ _ θ _

/-- **Every point of the ambient comes from a family of submodules.** -/
theorem exists_family {x : Spec (.of R) ⟶ (ρ.latticeAmbient N K).left}
    (hx : x ≫ (ρ.latticeAmbient N K).hom = Spec.map (CommRingCat.ofHom (algebraMap K R))) :
    ∃ W : ∀ j, Submodule R (ρ.Slots j N → R),
      (∀ j, Module.Projective R ((ρ.Slots j N → R) ⧸ W j)) ∧ IsLatticePoint W x := by
  choose g hg V hV using exists_away_isFramedPoint ρ N hx
  obtain ⟨s, hs, hspan⟩ := (Ideal.span_eq_top_iff_finite _).1
    (span_range_eq_top (A := .of R) hg)
  choose q hq using fun r : s => hs r.2
  let f : s → R := fun r => g (q r)
  have hf : Ideal.span (Set.range f) = ⊤ := by
    rw [show f = Subtype.val from funext hq, Subtype.range_coe]
    exact hspan
  have key : ∀ j, ∃! M : Submodule R (ρ.Slots j N → R),
      Module.Projective R ((ρ.Slots j N → R) ⧸ M) ∧
        ∀ i, extendSubmodule (Localization.Away (f i)) M = V (q i) j := fun j => by
    refine existsUnique_projective_of_locally hf (fun i => V (q i) j) (fun i => ?_) ?_
    · obtain ⟨d, M, J, h, hM, -⟩ := hV (q i)
      rw [hM j]
      exact projective_quotient_ker (h j)
    · intro i i' B _ _ _ _ _ _
      let _ : Algebra K B := ((algebraMap R B).comp (algebraMap K R)).toAlgebra
      have : IsScalarTower K R B := IsScalarTower.of_algebraMap_eq' rfl
      have : IsScalarTower K (Localization.Away (f i)) B := .to₁₃₄ _ R _ _
      have : IsScalarTower K (Localization.Away (f i')) B := .to₁₃₄ _ R _ _
      have e := (hV (q i)).map B
      have e' := (hV (q i')).map B
      rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq] at e e'
      exact congrFun (e.family_unique e') j
  choose W hW using fun j => (key j).exists
  refine ⟨W, fun j => (hW j).1, isLatticePoint_of_forall fun p => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, f i ∉ p.asIdeal := by
    by_contra! h
    refine p.isPrime.ne_top (top_unique (hf.ge.trans (Ideal.span_le.2 ?_)))
    rintro _ ⟨i, rfl⟩
    exact h i
  refine ⟨f i, hi, ?_⟩
  simp only [(hW _).2 i]
  exact hV (q i)

variable (K R) in
/-- The spectrum of an algebra over the base. -/
abbrev algebraPoint : Over (Spec (CommRingCat.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K R)))

variable (K R) in
/-- The map of spectra of an extension of algebras. -/
abbrev algebraPointMap (S : Type u) [CommRing S] [Algebra K S] [Algebra R S]
    [IsScalarTower K R S] : algebraPoint K S ⟶ algebraPoint K R :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R S))) <| by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

/-- **The points of a lattice ambient are the families of direct summands** of the coordinate
modules, a submodule being a direct summand when its quotient is projective. -/
def summandsEquiv : (algebraPoint K R ⟶ ρ.latticeAmbient N K) ≃
    ∀ j, {L : Submodule R (ρ.Slots j N → R) // Module.Projective R ((ρ.Slots j N → R) ⧸ L)} :=
  Equiv.ofBijective
    (fun x j => ⟨orth ((exists_family ρ N (Over.w x)).choose j),
      haveI := (exists_family ρ N (Over.w x)).choose_spec.1 j
      projective_quotient_orth _⟩) <| by
    refine ⟨fun x y h => Over.OverMorphism.ext ?_, fun L => ?_⟩
    · have hx := (exists_family ρ N (Over.w x)).choose_spec
      have hy := (exists_family ρ N (Over.w y)).choose_spec
      have e : (exists_family ρ N (Over.w x)).choose = (exists_family ρ N (Over.w y)).choose :=
        funext fun j => by
          have := hx.1 j
          have := hy.1 j
          have := congrArg orth (congrArg Subtype.val (congrFun h j))
          rwa [orth_orth, orth_orth] at this
      exact hx.2.unique hx.1 (e ▸ hy.2)
    · have hL : ∀ j, Module.Projective R ((ρ.Slots j N → R) ⧸ orth (L j).1) := fun j =>
        haveI := (L j).2
        projective_quotient_orth _
      obtain ⟨x, hx⟩ := exists_isLatticePoint (K := K) hL
      let y : algebraPoint K R ⟶ ρ.latticeAmbient N K := Over.homMk x (hx.hom hL)
      have hy := (exists_family ρ N (Over.w y)).choose_spec
      refine ⟨y, funext fun j => Subtype.ext ?_⟩
      have := (L j).2
      rw [← orth_orth (L j).1]
      exact congrArg orth (congrFun (hy.2.family_unique hy.1 hL hx) j)

variable {ρ N}

/-- A point is that of the equations of its subspaces. -/
theorem isLatticePoint_summandsEquiv (x : algebraPoint K R ⟶ ρ.latticeAmbient N K) :
    IsLatticePoint (fun j => orth (summandsEquiv ρ N x j).1) x.left := by
  have hx := (exists_family ρ N (Over.w x)).choose_spec
  have e : (fun j => orth (summandsEquiv ρ N x j).1) = (exists_family ρ N (Over.w x)).choose :=
    funext fun j => haveI := hx.1 j; orth_orth _
  rw [e]
  exact hx.2

/-- A family of direct summands is that of a point if the point is that of its equations. -/
theorem summandsEquiv_eq {x : algebraPoint K R ⟶ ρ.latticeAmbient N K}
    {W : ∀ j, Submodule R (ρ.Slots j N → R)}
    (hW : ∀ j, Module.Projective R ((ρ.Slots j N → R) ⧸ W j)) (h : IsLatticePoint W x.left)
    (j : Fin ρ.count) : (summandsEquiv ρ N x j).1 = orth (W j) := by
  have hx := (exists_family ρ N (Over.w x)).choose_spec
  exact congrArg orth (congrFun (hx.2.family_unique hx.1 hW h) j)

/-- **The bijection with the families of direct summands is natural.** -/
theorem summandsEquiv_map (x : algebraPoint K R ⟶ ρ.latticeAmbient N K) (S : Type u) [CommRing S]
    [Algebra K S] [Algebra R S] [IsScalarTower K R S] (j : Fin ρ.count) :
    (summandsEquiv ρ N (algebraPointMap K R S ≫ x) j).1 =
      extendSubmodule S (summandsEquiv ρ N x j).1 := by
  have hx (j) : Module.Projective R ((ρ.Slots j N → R) ⧸ orth (summandsEquiv ρ N x j).1) :=
    haveI := (summandsEquiv ρ N x j).2
    projective_quotient_orth _
  have h := summandsEquiv_eq (x := algebraPointMap K R S ≫ x)
    (fun j => haveI := hx j; projective_quotient_extendSubmodule _ S)
    ((isLatticePoint_summandsEquiv x).map S) j
  have := hx j
  have := (summandsEquiv ρ N x j).2
  refine h.trans ?_
  rw [← extendSubmodule_orth, orth_orth]

/-- **The point of a family of matrices is the family of their row spans.** -/
theorem summandsEquiv_ambientPoint {d : ρ.AmbientDim N} (M : ∀ j, Matrix (Fin (d j)) (ρ.Slots j N) R)
    (J : ∀ j, Fin (d j) → ρ.Slots j N) (h : ∀ j, IsUnit ((M j).submatrix id (J j)).det)
    {x : algebraPoint K R ⟶ ρ.latticeAmbient N K}
    (hx : x.left = ρ.ambientPoint (K := K) N M J h) (j : Fin ρ.count) :
    (summandsEquiv ρ N x j).1 = Submodule.span R (Set.range (M j).row) := by
  rw [← orth_ker_eq_span (h j)]
  refine summandsEquiv_eq (fun j => projective_quotient_ker (h j)) ?_ j
  intro S _ _ _ _ y hy
  rw [hx]
  exact (IsFramedPoint.map ⟨d, M, J, h, fun _ => rfl, rfl⟩ S).unique hy

/-- **The point of a loop is the family of its windows.** -/
theorem summandsEquiv_loopPoint {L : Type u} [Field L] [Algebra k L] (g : LoopGroup k H L)
    (j : Fin ρ.count) : (summandsEquiv ρ N (ρ.loopPoint N g) j).1 = ρ.window N g j := by
  have hF (j) := (exists_frame (ρ.window N g j)).choose_spec.choose_spec
  refine (summandsEquiv_ambientPoint (d := fun j => ⟨_, ρ.finrank_window_lt N g j⟩) _ _
    (fun j => (hF j).1) (ρ.ambient_hom_ext N ?_ fun j => ?_) j).trans (hF j).2
  · rw [ρ.ambientPoint_hom]
    exact Over.w (ρ.loopPoint N g)
  · rw [ρ.ambientPoint_factor]
    exact over_pi_lift_left _ j

end MainEquivalence.LatticeModel

end
