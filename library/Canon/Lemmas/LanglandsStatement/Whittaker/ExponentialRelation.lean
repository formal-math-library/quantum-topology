import Canon.Lemmas.LanglandsStatement.Whittaker.DisplacementAlgebra
import Canon.Lemmas.LanglandsStatement.Whittaker.UniversalPoint
import Mathlib.RingTheory.FiniteType

/-!
# The exponential relation between lifts

If a class of degree zero of a frame at the universal lift is moved by the exponential of the
displacement along the maps of resolutions of algebras of finite type, then along any two lifts of
the class of a semifree algebra with a class it is moved by the exponential of their difference:
the polynomials in a lift and a displacement modulo a power of the latter detect this.

## Main results

* `LanglandsStatement.map_nilpotentExp`: exponentials and maps of algebras;
* `LanglandsStatement.classesPush_pointHom_eq`: the relation.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet DerivedGeometry CommDGAlgCat

namespace LanglandsStatement

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Maps of algebras commute with the exponential of nilpotents. -/
theorem map_nilpotentExp {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) {n : R} (hn : IsNilpotent n) :
    φ (nilpotentExp (k := k) n) = nilpotentExp (k := k) (φ n) := by
  let : Module ℚ R := Module.compHom R (algebraMap ℚ k)
  let : Module ℚ S := Module.compHom S (algebraMap ℚ k)
  obtain ⟨m, hm⟩ := hn
  show φ (IsNilpotent.exp n) = IsNilpotent.exp (φ n)
  rw [IsNilpotent.exp_eq_sum hm, IsNilpotent.exp_eq_sum (show φ n ^ m = 0 by rw [← map_pow, hm, map_zero]),
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show φ (algebraMap ℚ k _ • n ^ i) = algebraMap ℚ k _ • φ n ^ i
  rw [map_smul, map_pow]

/-- A nilpotent class has a power of its cycle among the boundaries, and dually. -/
theorem isNilpotent_cycleClass_iff (X : (semifreeAlgebras k).Obj) (x : zeroCycles X.1) (m : ℕ) :
    toZeroHomology X.1 x ^ m = 0 ↔ RanContractible.cycleClass X x ^ m = 0 := by
  refine Iff.trans (Iff.of_eq (congrArg (· = 0) (map_pow (toZeroHomology X.1) x m).symm))
    ((Ideal.Quotient.eq_zero_iff_mem (I := zeroBoundaries X.1)).trans ?_)
  refine Iff.trans (Iff.of_eq (congrArg (x ^ m ∈ ·) (RanContractible.ker_cycleClass X).symm))
    (RingHom.mem_ker.trans (Iff.of_eq (congrArg (· = 0) (map_pow _ x m))))

/-- Cycles with nilpotent difference have one reduced class. -/
theorem toReduction_cycleClass_eq {X : (semifreeAlgebras k).Obj} {a b : zeroCycles X.1}
    (h : IsNilpotent (toZeroHomology X.1 (b - a))) :
    ((CommAlgCat.toReduction k).app _).hom (RanContractible.cycleClass X b) =
      ((CommAlgCat.toReduction k).app _).hom (RanContractible.cycleClass X a) := by
  obtain ⟨m, hm⟩ := h
  refine Ideal.Quotient.eq.2 (mem_nilradical.2 ⟨m, ?_⟩)
  exact (congrArg (· ^ m) (map_sub (RanContractible.cycleClass X) b a).symm).trans
    ((isNilpotent_cycleClass_iff X _ m).1 hm)

variable (k) (m : ℕ)

/-- The polynomials in a variable and a displacement, modulo a power of the displacement. -/
abbrev displacementQuotient : Type u :=
  displacementPolynomials k ⧸ Ideal.span {(MvPolynomial.X 1 : displacementPolynomials k) ^ m}

/-- They form an algebra of finite type. -/
def displacementTarget : RanContractible.Algebras k :=
  ⟨CommAlgCat.of k (displacementQuotient k m),
    inferInstanceAs (Algebra.FiniteType k (displacementQuotient k m))⟩

variable {k m}

/-- The map out of `k[t]` with a given value at the variable. -/
def lineEval (v : (displacementTarget k m).obj) : lineAlgebra k ⟶ displacementTarget k m :=
  ObjectProperty.homMk (CommAlgCat.ofHom (MvPolynomial.aeval fun _ : Fin 1 => v :
    MvPolynomial (Fin 1) k →ₐ[k] (displacementTarget k m).obj))

/-- The class of the image of the cycle over the variable lies over the image of the variable. -/
theorem resolutionPiZeroIso_map_lineCycle {A : RanContractible.Algebras k}
    (f : lineAlgebra k ⟶ A) :
    ((RanContractible.resolutionPiZeroIso k).hom.app A).hom
        (RanContractible.cycleClass ((RanContractible.resolution k).obj A)
          (zeroCyclesMap (underlyingAlgMap ((RanContractible.resolution k).map f)) (lineCycle k))) =
      f.hom.hom (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k) := by
  refine (congrArg _ (RanContractible.semifreePiZero_map_cycleClass
    ((RanContractible.resolution k).map f) (lineCycle k)).symm).trans ?_
  refine (congr($((RanContractible.resolutionPiZeroIso k).hom.naturality f).hom
    (RanContractible.cycleClass ((RanContractible.resolution k).obj (lineAlgebra k)) (lineCycle k)))).trans ?_
  refine congrArg f.hom.hom ?_
  exact (RanContractible.resolutionPiZeroIso_cycleClass (lineAlgebra k) (lineCycle k)).trans
    (resolutionPoint_lineCycle k)

variable {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
  {g : (classesPair e (linePoint k)).module.toDGModule.cycles 0}

/-- A lift pushes to the lift of its image. -/
theorem classesPush_pointHom_comp (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
    {p q : (semifreeClasses k).Elements} (f : p ⟶ q) {a : zeroCycles p.1.1}
    (ha : ((CommAlgCat.toReduction k).app _).hom (RanContractible.cycleClass p.1 a) = p.2)
    {b : zeroCycles q.1.1} (hab : zeroCyclesMap (underlyingAlgMap f.val) a = b)
    (hb : ((CommAlgCat.toReduction k).app _).hom (RanContractible.cycleClass q.1 b) = q.2)
    (c : (classesPair e (linePoint k)).module.toDGModule.homology 0) :
    classesPush e f (classesPush e (pointHom p a ha) c) = classesPush e (pointHom q b hb) c := by
  subst hab
  rw [← classesPush_comp, pointHom_comp]

/-- Maps that agree on the cycle over the variable agree on frames with the map of its image. -/
theorem classesPush_eq_pointHom
    (hg : IsFrame (R := (classesPair e (linePoint k)).alg.1)
      (classesPair e (linePoint k)).module.toDGModule g)
    {q : (semifreeClasses k).Elements} (F : linePoint k ⟶ q) {b : zeroCycles q.1.1}
    (hab : zeroCyclesMap (underlyingAlgMap F.val) (lineCycle k) = b)
    (hb : ((CommAlgCat.toReduction k).app _).hom (RanContractible.cycleClass q.1 b) = q.2) :
    classesPush e F (QuotientAddGroup.mk g) =
      classesPush e (pointHom q b hb) (QuotientAddGroup.mk g) :=
  (congrArg (classesPush e F) (classesPush_lineProjection e hg).symm).trans
    (classesPush_pointHom_comp e F rfl hab hb _)

/-- A map of semifree algebras with the class of a cycle, as a map of semifree algebras with
classes. -/
def classesHom {R : (semifreeAlgebras k).Obj} (a : zeroCycles R.1)
    (q : (semifreeClasses k).Elements) (φ : R.1 ⟶ q.1.1)
    (h : ((CommAlgCat.toReduction k).app _).hom
      (RanContractible.cycleClass q.1 (zeroCyclesMap φ a)) = q.2) :
    Functor.elementsMk (semifreeClasses k) R
      (((CommAlgCat.toReduction k).app _).hom (RanContractible.cycleClass R a)) ⟶ q :=
  CategoryOfElements.homMk _ _ (homOfMap φ) ((congrArg ((CommAlgCat.toReduction k).app _).hom
    (RanContractible.semifreePiZero_map_homOfMap_cycleClass φ a)).trans h)

/-- **Along two lifts of a class the frame is moved by the exponential of their difference.** -/
theorem classesPush_pointHom_eq
    (hg : IsFrame (R := (classesPair e (linePoint k)).alg.1)
      (classesPair e (linePoint k)).module.toDGModule g)
    (hrel : ∀ (A : RanContractible.Algebras k) (f₀ f₁ : lineAlgebra k ⟶ A)
      (x : (semifreeClasses k).obj ((RanContractible.resolution k).obj A))
      (F₀ F₁ : linePoint k ⟶ (⟨(RanContractible.resolution k).obj A, x⟩ :
        (semifreeClasses k).Elements)),
      F₀.val = (RanContractible.resolution k).map f₀ →
      F₁.val = (RanContractible.resolution k).map f₁ →
        classesPush e F₁ (QuotientAddGroup.mk g) = nilpotentExp (k := k) (toZeroHomology _
            (zeroCyclesMap (underlyingAlgMap F₁.val) (lineCycle k) -
              zeroCyclesMap (underlyingAlgMap F₀.val) (lineCycle k))) •
          classesPush e F₀ (QuotientAddGroup.mk g))
    (p : (semifreeClasses k).Elements) (a b : zeroCycles p.1.1)
    (ha : ((CommAlgCat.toReduction k).app _).hom (RanContractible.cycleClass p.1 a) = p.2)
    (hb : ((CommAlgCat.toReduction k).app _).hom (RanContractible.cycleClass p.1 b) = p.2)
    (hn : IsNilpotent (toZeroHomology p.1.1 (b - a))) :
    classesPush e (pointHom p b hb) (QuotientAddGroup.mk g) =
      nilpotentExp (k := k) (toZeroHomology p.1.1 (b - a)) •
        classesPush e (pointHom p a ha) (QuotientAddGroup.mk g) := by
  obtain ⟨m, hm⟩ := hn
  let X₀ : displacementPolynomials k := MvPolynomial.X 0
  let X₁ : displacementPolynomials k := MvPolynomial.X 1
  let T : (semifreeAlgebras k).Obj := ⟨_, isSemifree_displacementAlgebra k m⟩
  let σ₀ : zeroCycles T.1 := displacementCycle k m X₀
  let σ₁ : zeroCycles T.1 := displacementCycle k m (X₀ + X₁)
  have hσ : σ₁ - σ₀ = displacementCycle k m X₁ := by
    rw [← map_sub, add_sub_cancel_left]
  have he : toZeroHomology T.1 (displacementCycle k m X₁) ^ m = 0 := by
    rw [← map_pow, ← map_pow]
    refine (Ideal.Quotient.eq_zero_iff_mem (I := zeroBoundaries _)).2 ?_
    exact ⟨oddGenerator _, oddGenerator_mem _, d_oddGenerator _⟩
  let K : (semifreeClasses k).Elements :=
    ⟨T, ((CommAlgCat.toReduction k).app _).hom (RanContractible.cycleClass T σ₀)⟩
  have hK₁ : ((CommAlgCat.toReduction k).app _).hom (RanContractible.cycleClass T σ₁) = K.2 :=
    toReduction_cycleClass_eq (hσ ▸ ⟨m, he⟩)
  -- the relation at the resolution of the quotient by the power of the displacement
  let A := displacementTarget k m
  let ω : displacementPolynomials k →ₐ[k] A.obj := Ideal.Quotient.mkₐ k _
  let f₀ : lineAlgebra k ⟶ A := lineEval (ω X₀)
  let f₁ : lineAlgebra k ⟶ A := lineEval (ω (X₀ + X₁))
  let Q := (RanContractible.resolution k).obj A
  let τ₀ : zeroCycles Q.1 :=
    zeroCyclesMap (underlyingAlgMap ((RanContractible.resolution k).map f₀)) (lineCycle k)
  let τ₁ : zeroCycles Q.1 :=
    zeroCyclesMap (underlyingAlgMap ((RanContractible.resolution k).map f₁)) (lineCycle k)
  let ρ := ((RanContractible.resolutionPiZeroIso k).hom.app A).hom
  have hρ : Function.Injective ρ := fun x y h =>
    (congr($(((RanContractible.resolutionPiZeroIso k).app A).hom_inv_id).hom x)).symm.trans
      ((congrArg ((RanContractible.resolutionPiZeroIso k).app A).inv.hom h).trans
        congr($(((RanContractible.resolutionPiZeroIso k).app A).hom_inv_id).hom y))
  have hτ₀ : ρ (RanContractible.cycleClass Q τ₀) = ω X₀ :=
    (resolutionPiZeroIso_map_lineCycle f₀).trans (MvPolynomial.aeval_X _ _)
  have hτ₁ : ρ (RanContractible.cycleClass Q τ₁) = ω (X₀ + X₁) :=
    (resolutionPiZeroIso_map_lineCycle f₁).trans (MvPolynomial.aeval_X _ _)
  have hω : ω X₁ ^ m = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have hτ : toZeroHomology Q.1 (τ₁ - τ₀) ^ m = 0 := by
    refine (isNilpotent_cycleClass_iff Q _ m).2 (hρ ?_)
    rw [map_pow, map_sub, map_sub, hτ₀, hτ₁, map_zero, ← map_sub, add_sub_cancel_left, hω]
  let q : (semifreeClasses k).Elements :=
    ⟨Q, ((CommAlgCat.toReduction k).app _).hom (RanContractible.cycleClass Q τ₀)⟩
  have hq₁ : ((CommAlgCat.toReduction k).app _).hom (RanContractible.cycleClass Q τ₁) = q.2 :=
    toReduction_cycleClass_eq ⟨m, hτ⟩
  let F₀ : linePoint k ⟶ q := CategoryOfElements.homMk _ _ ((RanContractible.resolution k).map f₀)
    (congrArg ((CommAlgCat.toReduction k).app _).hom
      (RanContractible.semifreePiZero_map_cycleClass _ (lineCycle k)))
  let F₁ : linePoint k ⟶ q := CategoryOfElements.homMk _ _ ((RanContractible.resolution k).map f₁)
    ((congrArg ((CommAlgCat.toReduction k).app _).hom
      (RanContractible.semifreePiZero_map_cycleClass _ (lineCycle k))).trans hq₁)
  have hq : classesPush e (pointHom q τ₁ hq₁) (QuotientAddGroup.mk g) =
      nilpotentExp (k := k) (toZeroHomology Q.1 (τ₁ - τ₀)) •
        classesPush e (pointHom q τ₀ rfl) (QuotientAddGroup.mk g) := by
    exact (classesPush_eq_pointHom hg F₁ rfl hq₁).symm.trans
      ((hrel A f₀ f₁ q.2 F₀ F₁ rfl rfl).trans
        (congrArg (_ • ·) (classesPush_eq_pointHom hg F₀ rfl rfl)))
  -- the displacement algebra detects it
  obtain ⟨ψ, hψ⟩ := exists_displacementHom τ₀ (τ₁ - τ₀) hτ
  have hψ₀ : zeroCyclesMap ψ σ₀ = τ₀ :=
    (DFunLike.congr_fun hψ X₀).trans (MvPolynomial.aeval_X _ _)
  have hψ₁ : zeroCyclesMap ψ σ₁ = τ₁ := (DFunLike.congr_fun hψ (X₀ + X₁)).trans (by
    rw [map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact add_sub_cancel _ _)
  let Ψ : K ⟶ q := classesHom σ₀ q ψ
    (congrArg (fun z => ((CommAlgCat.toReduction k).app _).hom (RanContractible.cycleClass Q z)) hψ₀)
  have hinj : Function.Injective (zeroHomologyMap ψ) := by
    refine injective_zeroHomologyMap_of_displacement ψ fun P hP => ?_
    have h : ρ (RanContractible.cycleClass Q (zeroCyclesMap ψ (displacementCycle k m P))) = ω P := by
      show ((ρ.comp (RanContractible.cycleClass Q)).comp
        ((zeroCyclesMap ψ).comp (displacementCycle k m))) P = ω P
      refine DFunLike.congr_fun (MvPolynomial.algHom_ext fun i => ?_) P
      fin_cases i
      · exact (congrArg (fun z => ρ (RanContractible.cycleClass Q z)) hψ₀).trans hτ₀
      · show ρ (RanContractible.cycleClass Q (zeroCyclesMap ψ (displacementCycle k m X₁))) = ω X₁
        rw [← hσ, map_sub, hψ₀, hψ₁, map_sub, map_sub, hτ₀, hτ₁, ← map_sub, add_sub_cancel_left]
    refine Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (h.symm.trans ?_))
    have h0 := (isNilpotent_cycleClass_iff Q _ 1).1 ((pow_one _).trans hP)
    rw [pow_one] at h0
    exact (congrArg ρ h0).trans (map_zero ρ)
  have hfr₀ := isFrame_pushCycle_classesEdge e (pointHom K σ₀ rfl) hg
  obtain ⟨c, hc⟩ := hfr₀.bijective_smul_class.2
    (classesPush e (pointHom K σ₁ hK₁) (QuotientAddGroup.mk g))
  replace hc : c • classesPush e (pointHom K σ₀ rfl) (QuotientAddGroup.mk g) =
      classesPush e (pointHom K σ₁ hK₁) (QuotientAddGroup.mk g) :=
    (congrArg (c • ·) (classesPush_mk e _ g)).trans hc
  have hφ : underlyingAlgMap Ψ.val = ψ := underlyingAlgMap_homOfMap _
  have hpush : ∀ c : T.1.zeroHomology, classesPush e Ψ
      (c • classesPush e (pointHom K σ₀ rfl) (QuotientAddGroup.mk g)) =
        zeroHomologyMap ψ c • classesPush e (pointHom q τ₀ rfl) (QuotientAddGroup.mk g) := fun c => by
    refine ((classesPush e Ψ).map_smulₛₗ c _).trans ?_
    exact congrArg₂ (fun φ v => zeroHomologyMap φ c • v) hφ
      (classesPush_pointHom_comp e Ψ rfl (hφ.symm ▸ hψ₀) rfl _)
  have hce : zeroHomologyMap ψ c = nilpotentExp (k := k) (toZeroHomology Q.1 (τ₁ - τ₀)) := by
    refine (isFrame_pushCycle_classesEdge e (pointHom q τ₀ rfl) hg).bijective_smul_class.1 ?_
    show _ • _ = _ • _
    rw [← classesPush_mk, ← hq, ← hpush, hc]
    exact classesPush_pointHom_comp e Ψ hK₁ (hφ.symm ▸ hψ₁) hq₁ _
  have hcexp : c = nilpotentExp (k := k) (toZeroHomology T.1 (displacementCycle k m X₁)) := by
    refine hinj (hce.trans ?_)
    rw [map_nilpotentExp _ ⟨m, he⟩, zeroHomologyMap_toZeroHomology, ← hσ]
    exact congrArg (fun z => nilpotentExp (k := k) (toZeroHomology Q.1 z))
      ((map_sub (zeroCyclesMap ψ) σ₁ σ₀).trans (congrArg₂ (· - ·) hψ₁ hψ₀)).symm
  -- to the given lifts
  obtain ⟨f, hf⟩ := exists_displacementHom a (b - a) hm
  have hfa : zeroCyclesMap f σ₀ = a :=
    (DFunLike.congr_fun hf X₀).trans (MvPolynomial.aeval_X _ _)
  have hfb : zeroCyclesMap f σ₁ = b := (DFunLike.congr_fun hf (X₀ + X₁)).trans (by
    rw [map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact add_sub_cancel _ _)
  let Φ : K ⟶ p := classesHom σ₀ p f (by rw [hfa, ha])
  have hφf : underlyingAlgMap Φ.val = f := underlyingAlgMap_homOfMap _
  rw [← classesPush_pointHom_comp e Φ hK₁ (hφf.symm ▸ hfb) hb, ← hc]
  refine ((classesPush e Φ).map_smulₛₗ c _).trans ?_
  refine congrArg₂ (· • ·) ?_ (classesPush_pointHom_comp e Φ rfl (hφf.symm ▸ hfa) ha _)
  refine (congrArg (fun φ => zeroHomologyMap φ c) hφf).trans ?_
  rw [hcexp, map_nilpotentExp _ ⟨m, he⟩, zeroHomologyMap_toZeroHomology, ← hσ]
  exact congrArg (fun z => nilpotentExp (k := k) (toZeroHomology p.1.1 z))
    ((map_sub (zeroCyclesMap f) σ₁ σ₀).trans (congrArg₂ (· - ·) hfb hfa))

end LanglandsStatement

end
