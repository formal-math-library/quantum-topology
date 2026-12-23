/-
The transgression of the levels of the circle group.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Primitive.PlaneWinding
import Canon.Lemmas.FurtherNotions.Transgression.PrismCup
import Canon.Lemmas.StableMappingClass.Recon.Gysin.CharacterBundle
import Canon.Lemmas.Topology.GSpace.CircleUniversalSphere

/-!
# The transgression of the levels of the circle group

For the circle group `G`, with the infinite sphere as `EG`, the first Chern class `c` of `BG` is the
Euler class of the line bundle of the standard character.  A representative of the Thom class of
that bundle, on the cone over the loop `t ↦ exp (2πit) e`, is the winding number of the inverse
loop in the plane.  So the transgression of `c` is the generator of the first cohomology of the
group on each fibre of `EG ×_G G → BG`.  The transgression is a derivation, which gives the
twisting of the level `c²`.

## Main definitions

* `TopGSpace.CircleUniversalSphere.chern`: the first Chern class.
* `TopGSpace.CircleUniversalSphere.productMap`: the map of `G × BG` to `EG ×_G G`.

## Main results

* `TopGSpace.CircleUniversalSphere.singularCohomologyOneCircle_transgression_chern`: the
  transgression of `c` is the generator on each fibre.
* `TopGSpace.CircleUniversalSphere.zsmul_chern_eq_zero_iff`: `c` has infinite order.
* `TopGSpace.CircleUniversalSphere.slantCircle_transgression_chern_sq`: the twisting of the level
  `c²`, integrated over the group, is `2 c`.
-/

open AlgebraicTopology OpenCochains StableMappingClass.Recon CategoryTheory Simplicial Opposite Set

namespace OpenCochains

variable {W Q : Type} [TopologicalSpace W] [TopologicalSpace Q] {D : Set W}

/-- A relative cocycle on the start of a homotopy with its end in the subset. -/
theorem linearCombination_push_zero (η : relativeCocycles ℤ W ℤ D 2) (h : C(unitInterval × Q, W))
    (hD : ∀ x, h (1, x) ∈ D) (c : singularChain Q 2) :
    Finsupp.linearCombination ℤ η.1 (singularChainPush 2 (homotopySlice h 0) c) =
      -Finsupp.linearCombination ℤ η.1 (prismOperator h 1 (singularChainBoundary Q 2 c)) := by
  have h₁ := congrArg (Finsupp.linearCombination ℤ η.1)
    (singularChainBoundary_prismOperator_succ h 1 c)
  have hη : singularCoboundary ℤ W ℤ 2 η.1 = 0 := η.2.2
  have h₂ : η.1 ∘ singularSimplexMap 2 (homotopySlice h 1) = 0 := funext fun σ =>
    mem_relativeCochains_iff_forall.1 η.2.1 _ fun t => hD _
  rw [← linearCombination_singularCoboundary, hη, map_sub, map_sub,
    linearCombination_singularChainPush 2 (homotopySlice h 1), h₂] at h₁
  have e₁ := Finsupp.linearCombination_zero_apply (M := ℤ) ℤ (prismOperator h (1 + 1) c)
  have e₂ := Finsupp.linearCombination_zero_apply (M := ℤ) ℤ c
  linarith [h₁.symm.trans e₁, e₂]

end OpenCochains

namespace StableMappingClass.Recon.CharacterFrame

variable {G : Type} [Group G] {Q : Type} [TopologicalSpace Q] [MulAction G Q]
  [ContinuousConstSMul G Q] {K : Subgroup G} {χ : K →* ℂˣ} (F : CharacterFrame Q K χ)

/-- The zero section of the line bundle of a character. -/
theorem zeroSection_toOrbitSpace (x : Q) :
    F.lineAtlas.zeroSection (toOrbitSpace K x) = characterLineMk (x, 0) := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (F.cover.symm ▸ mem_univ x : x ∈ ⋃ i, F.domain i)
  refine (F.lineAtlas.zeroSection_apply i ⟨toOrbitSpace K x, F.mem_base_iff.2 hi⟩).trans
    ((F.chartFun_toOrbitSpace (F.mem_base_iff.2 hi) 0).trans ?_)
  rw [zero_mul]

/-- The fibre of the line bundle of a character through a point. -/
noncomputable def fibreAt (x : Q) : C(ℂ, CharacterLine K χ Q) :=
  characterLineMk.comp ⟨fun z => (x, z), by fun_prop⟩

omit [ContinuousConstSMul G Q] in
/-- The fibre respects the points off the zero section. -/
theorem mapsTo_fibreAt (x : Q) :
    MapsTo (fibreAt (K := K) (χ := χ) x) ({0}ᶜ : Set ℂ) (offZero Q K χ) :=
  fun _ hz => mem_offZero_iff.2 hz

/-- The Thom class restricts to the class of the origin on each fibre. -/
theorem map_fibreAt_thomClass (x : Q) :
    relativeCohomology.map ℤ ℤ 2 (fibreAt x) (mapsTo_fibreAt x) (F.lineAtlas.thomClass ℤ) =
      complexClass ℤ := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (F.cover.symm ▸ mem_univ x : x ∈ ⋃ i, F.domain i)
  have hx := F.ne_zero i x hi
  have e : fibreAt x = (F.lineAtlas.fibre i ⟨toOrbitSpace K x, F.mem_base_iff.2 hi⟩).comp
      (scalarMap (F.toFun i x)⁻¹) := ContinuousMap.ext fun z => by
    refine Eq.trans ?_ (F.chartFun_toOrbitSpace (F.mem_base_iff.2 hi) _).symm
    change characterLineMk (x, z) = characterLineMk (x, (F.toFun i x)⁻¹ * z * F.toFun i x)
    rw [mul_right_comm, inv_mul_cancel₀ hx, one_mul]
  have hm := mapsTo_scalarMap (inv_ne_zero hx)
  have hf := F.lineAtlas.mapsTo_fibre i ⟨toOrbitSpace K x, F.mem_base_iff.2 hi⟩
  have hc : MapsTo ((F.lineAtlas.fibre i ⟨toOrbitSpace K x, F.mem_base_iff.2 hi⟩).comp
      (scalarMap (F.toFun i x)⁻¹)) ({0}ᶜ : Set ℂ) (offZero Q K χ) := hf.comp hm
  rw [relativeCohomology.map_congr ℤ ℤ 2 _ hc e,
    ← relativeCohomology.map_map ℤ ℤ 2 _ _ hf hm,
    F.lineAtlas.map_fibre_thomClass, map_mul_complexClass ℤ (inv_ne_zero hx)]

end StableMappingClass.Recon.CharacterFrame

namespace TopGSpace.CircleUniversalSphere

/-- The standard character of the circle. -/
noncomputable def character : (⊤ : Subgroup Circle) →* ℂˣ :=
  Circle.toUnits.comp (Subgroup.subtype ⊤)

/-- The coordinates of a point of the infinite sphere are continuous. -/
theorem continuous_coord (i : ℕ) : Continuous fun z : Point => z.1 i :=
  continuous_of_stage fun _ => (continuous_apply i).comp continuous_subtype_val

/-- A point of the infinite sphere has a coordinate that is not zero. -/
theorem exists_coord_ne_zero (z : Point) : ∃ i, z.1 i ≠ 0 := by
  obtain ⟨z, n, hz⟩ := z
  by_contra! h
  have h₁ : sq n z = 1 := hz.2
  refine zero_ne_one ((Finset.sum_eq_zero fun i _ => ?_).symm.trans h₁)
  rw [show z i = 0 from h i, norm_zero, zero_pow two_ne_zero]

/-- The coordinates are functions of weight one. -/
noncomputable def frame : CharacterFrame Point ⊤ character where
  domain i := {z | z.1 i ≠ 0}
  isOpen i := isOpen_compl_singleton.preimage (continuous_coord i)
  cover := eq_univ_of_forall fun z => mem_iUnion.2 (exists_coord_ne_zero z)
  smul_mem _ k _ hz := mul_ne_zero (Circle.coe_ne_zero k.1) hz
  toFun i z := z.1 i
  continuousOn i := (continuous_coord i).continuousOn
  ne_zero _ _ hz := hz
  smul_eq _ _ _ _ := rfl

/-- The space of orbits of the infinite sphere, in its two forms. -/
noncomputable def orbitMap :
    C(Action.orbitSpace.obj space.obj, OrbitSpace (⊤ : Subgroup Circle) Point) where
  toFun := Quot.lift (fun x : Point => toOrbitSpace ⊤ x) fun (x y : Point) ⟨g, hg⟩ => by
    obtain rfl : g • x = y := hg
    exact toOrbitSpace_eq_iff.2 ⟨⟨g⁻¹, trivial⟩, inv_smul_smul g x⟩
  continuous_toFun := continuous_quot_lift _ (toOrbitSpace (Q := Point) ⊤).continuous

/-- The first Chern class of the classifying space of the circle: the Euler class of the line
bundle of the standard character. -/
noncomputable def chern : singularCohomologyB ℤ (Action.orbitSpace.obj space.obj) ℤ 2 :=
  singularCohomologyB.map ℤ ℤ 2 orbitMap (frame.euler ℤ)

/-- The fibre of the projection of `EG ×_G G` to `BG`, `g ↦ [e, g]`. -/
noncomputable def fibreMap (e : Point) :
    C(Circle, (borelConstruction space).obj (conjugation Circle)) where
  toFun g := Quot.mk _ (e, g)
  continuous_toFun := continuous_quot_mk.comp (continuous_const.prodMk continuous_id)

/-- The path from `1` to itself that runs once clockwise. -/
noncomputable def clockwise : Path (1 : ℂ) 1 where
  toFun t := Complex.exp (-(2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [Complex.exp_neg]

/-- **The transgression of the first Chern class of the circle is the generator** on each fibre. -/
theorem singularCohomologyOneCircle_transgression_chern (e : Point) :
    singularCohomologyOneCircle ℤ ℤ (singularCohomologyB.map ℤ ℤ 1 (fibreMap e)
      (transgression space isUniversalFree 1 chern)) = 1 := by
  obtain ⟨R⟩ := nonempty_pathToTranslate space isUniversalFree
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _ (frame.lineAtlas.thomClass ℤ)
  rw [transgression_eq_prismCohomology isUniversalFree 1 R, chern, CharacterFrame.euler,
    ← frame.lineAtlas.eulerClass_zeroSection η hη]
  refine (singularCohomologyOneCircle_mk _).trans ?_
  let σ := SingularSimplex.ofPath (Circle.loop 0 1)
  let P : C(unitInterval × Circle, Point) := ⟨fun p => R.path (p.1, e, p.2),
    R.path.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))⟩
  let h : C(unitInterval × Point, CharacterLine ⊤ character Point) :=
    characterLineMk.comp ⟨fun p => (p.2, ((p.1 : ℝ) : ℂ) ^ 2), by fun_prop⟩
  let ε : relativeCocycles ℤ ℂ ℤ ({0}ᶜ : Set ℂ) 2 :=
    relativeCocycleMap ℤ ℤ 2 (CharacterFrame.fibreAt e) (CharacterFrame.mapsTo_fibreAt e) η
  have hε : Submodule.Quotient.mk ε = complexClass ℤ := by
    rw [← frame.map_fibreAt_thomClass e, ← hη]
    rfl
  have h₀ : ∀ x, h (0, x) = frame.lineAtlas.zeroSection (toOrbitSpace ⊤ x) := fun x => by
    rw [frame.zeroSection_toOrbitSpace]
    simp [h]
  -- the value on the prism of the loop
  have h₁ : Finsupp.linearCombination ℤ η.1 (singularChainPush 2 (homotopySlice h 0)
      (prismOperator P 1 (Finsupp.single σ 1))) = ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) •
        η.1 (singularSimplexMap 2 frame.lineAtlas.zeroSection (singularSimplexMap 2 orbitMap
          (prismSimplex R.orbitPath (singularSimplexMap 1 (fibreMap e) σ) i))) := by
    rw [prismOperator_single, one_smul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, singularChainPush_single, Finsupp.linearCombination_single, one_smul]
    exact congrArg (fun s => (-1 : ℤ) ^ (i : ℕ) • η.1 s) (SingularSimplex.ext_toMap fun t => h₀ _)
  refine h₁.symm.trans ?_
  rw [linearCombination_push_zero η h fun x => mem_offZero_iff.2 (by simp)]
  -- the boundary of the prism
  have h₂ : singularChainBoundary Circle 1 (Finsupp.single σ 1) = 0 := by
    rw [singularChainBoundary_single_succ, Fin.sum_univ_two, SingularSimplex.δ_zero_ofPath,
      SingularSimplex.δ_one_ofPath]
    simp
  have h₃ : ∀ (f : C(Circle, Point)) (γ : Path (1 : ℂ) 1),
      (∀ (r : unitInterval) t, characterLineMk (f (Circle.loop 0 1 t), ((r : ℝ) : ℂ) ^ 2) =
        characterLineMk (K := ⊤) (χ := character) (e, ((r : ℝ) : ℂ) ^ 2 * γ t)) →
      Finsupp.linearCombination ℤ η.1
          (prismOperator h 1 (Finsupp.single (singularSimplexMap 1 f σ) 1)) =
        Finsupp.linearCombination ℤ ε.1 (prismOperator FloerTheory.NegativeDefinite.coneSq 1
          (Finsupp.single (SingularSimplex.ofPath γ) 1)) := fun f γ hf => by
    rw [prismOperator_single, prismOperator_single, one_smul, one_smul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      one_smul, one_smul]
    refine congrArg (fun s => (-1 : ℤ) ^ (i : ℕ) • η.1 s) (SingularSimplex.ext_toMap fun t => ?_)
    change characterLineMk (f (SingularSimplex.toMap (SingularSimplex.ofPath (Circle.loop 0 1))
        (prismMap i t).1), (((prismMap i t).2 : ℝ) : ℂ) ^ 2) =
      characterLineMk (e, (((prismMap i t).2 : ℝ) : ℂ) ^ 2 *
        SingularSimplex.toMap (SingularSimplex.ofPath γ) (prismMap i t).1)
    rw [SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath]
    exact hf _ _
  have h₄ := singularChainBoundary_prismOperator_succ P 0 (Finsupp.single σ 1)
  rw [h₂, map_zero, sub_zero, singularChainPush_single, singularChainPush_single] at h₄
  have h₅ := h₃ (homotopySlice P 1) clockwise fun r t => by
    refine characterLineMk_eq_iff.2 ⟨⟨Circle.loop 0 1 t, trivial⟩, (R.path_one e _).symm, ?_⟩
    change (Circle.exp (0 + (1 : ℤ) * (t : ℝ) * (2 * Real.pi)) : ℂ) * (((r : ℝ) : ℂ) ^ 2 *
      Complex.exp (-(2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)))) = ((r : ℝ) : ℂ) ^ 2
    rw [mul_left_comm, Circle.coe_exp, ← Complex.exp_add,
      show ((0 + (1 : ℤ) * (t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I +
        -(2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)) = 0 by push_cast; ring,
      Complex.exp_zero, mul_one]
  have h₆ := h₃ (homotopySlice P 0) (Path.refl 1) fun r t => by
    have he : homotopySlice P 0 (Circle.loop 0 1 t) = e := R.path_zero e _
    rw [he, Path.refl_apply, mul_one]
  rw [show singularChainBoundary Point 2 _ = _ from h₄, map_sub, map_sub, h₅, h₆,
    FloerTheory.NegativeDefinite.linearCombination_coneSq_eq_winding hε clockwise
      ⟨fun t => -(2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)), by fun_prop⟩ (fun t => rfl) (-1)
      (by simp), neg_neg]

/-- The phase of a complex number that is not zero. -/
noncomputable def phase : C({z : ℂ // z ≠ 0}, Circle) where
  toFun z := ⟨z.1 / ‖z.1‖, mem_sphere_zero_iff_norm.2 (by simp [z.2])⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_subtype_val.div₀ (by fun_prop) fun z => ?_) _
    exact_mod_cast norm_ne_zero_iff.2 z.2

/-- The phase of a product with an element of the circle. -/
theorem phase_mul (g : Circle) {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : (g : ℂ) * z = w) :
    phase ⟨w, hw⟩ = g * phase ⟨z, hz⟩ := by
  subst h
  refine Circle.ext ?_
  change (g : ℂ) * z / ‖(g : ℂ) * z‖ = g * (z / ‖z‖)
  rw [norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]

/-- The pairs off the zero section, with their classes. -/
noncomputable def offZeroMk :
    C(↥(characterLineMk ⁻¹' offZero Point ⊤ character), ↥(offZero Point ⊤ character)) :=
  ⟨(offZero Point ⊤ character).restrictPreimage characterLineMk,
    characterLineMk.continuous.restrictPreimage⟩

/-- The bundle of the standard character off its zero section goes to the infinite sphere, by
division by the phase of the coordinate. -/
theorem exists_section_offZero : ∃ g : C(↥(offZero Point ⊤ character), Point),
    characterLineProj.comp ((ContinuousMap.id _).restrict (offZero Point ⊤ character)) =
      (toOrbitSpace ⊤).comp g := by
  have hq : Topology.IsQuotientMap offZeroMk :=
    CharacterFrame.isOpenQuotientMap_offZero.isQuotientMap
  let f : C(↥(characterLineMk ⁻¹' offZero Point ⊤ character), Point) :=
    ⟨fun p => (phase ⟨p.1.2, mem_offZero_iff.1 p.2⟩)⁻¹ • p.1.1,
      ((phase.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk
        _)).inv).smul (continuous_fst.comp continuous_subtype_val)⟩
  have hf : Function.FactorsThrough f offZeroMk := fun a b h => by
    obtain ⟨k, h₁, h₂⟩ := characterLineMk_eq_iff.1 (congrArg Subtype.val h)
    change (phase ⟨a.1.2, _⟩)⁻¹ • a.1.1 = (phase ⟨b.1.2, _⟩)⁻¹ • b.1.1
    rw [phase_mul k.1 (mem_offZero_iff.1 b.2) (mem_offZero_iff.1 a.2) h₂, ← h₁, mul_inv_rev,
      mul_smul]
    exact congrArg _ (inv_smul_smul k.1 b.1.1)
  refine ⟨hq.lift f hf, ContinuousMap.ext fun w => ?_⟩
  obtain ⟨p, rfl⟩ := hq.surjective w
  have e : hq.lift f hf (offZeroMk p) = f p := congrArg (fun k => k p) (hq.lift_comp f hf)
  change toOrbitSpace ⊤ p.1.1 = toOrbitSpace ⊤ (hq.lift f hf (offZeroMk p))
  rw [e]
  exact toOrbitSpace_eq_iff.2 ⟨⟨phase ⟨p.1.2, mem_offZero_iff.1 p.2⟩, trivial⟩,
    smul_inv_smul _ _⟩

/-- The first cohomology of the classifying space of the circle is zero. -/
theorem singularCohomology_one_eq_zero
    (a : singularCohomologyB ℤ (OrbitSpace (⊤ : Subgroup Circle) Point) ℤ 1) : a = 0 := by
  obtain ⟨η, hη, -⟩ := frame.lineAtlas.exists_gysinData ℤ
  refine (hasThomIso_of_thomHom hη).injective_pullToComplement frame.lineAtlas.comp_zeroSection
    le_rfl ?_
  obtain ⟨g, hg⟩ := exists_section_offZero
  have : ContractibleSpace Point := isUniversalFree.2
  have hs := subsingleton_singularCohomology_of_contractibleSpace ℤ Point ℤ (n := 1) one_ne_zero
  rw [map_zero, pullToComplement, hg, ← singularCohomologyB.map_map,
    @Subsingleton.elim _ hs (singularCohomologyB.map ℤ ℤ 1 (toOrbitSpace ⊤) a) 0, map_zero]

/-- The first cohomology of the classifying space of the circle is zero, in the other form of the
space of orbits. -/
theorem singularCohomology_one_eq_zero'
    (a : singularCohomologyB ℤ (Action.orbitSpace.obj space.obj) ℤ 1) : a = 0 := by
  let f : C(OrbitSpace (⊤ : Subgroup Circle) Point, Action.orbitSpace.obj space.obj) :=
    ⟨Quotient.lift (fun x : Point => Action.orbitProjection space.obj x) fun x y ⟨g, hg⟩ =>
      (Quot.sound ⟨g.1, hg⟩).symm,
      (Action.orbitProjection space.obj).hom.continuous.quotient_lift _⟩
  have hf : f.comp orbitMap = ContinuousMap.id _ := by
    ext x
    induction x using Quot.ind
    rfl
  have h := singularCohomology_one_eq_zero (singularCohomologyB.map ℤ ℤ 1 f a)
  rw [← LinearMap.id_apply (R := ℤ) a, ← singularCohomologyB.map_id, ← hf,
    ← singularCohomologyB.map_map, h, map_zero]

/-- The product of the circle and its classifying space, as `EG ×_G G`: `(g, [e]) ↦ [e, g]`. -/
noncomputable def productMap : C(Circle × Action.orbitSpace.obj space.obj,
    (borelConstruction space).obj (conjugation Circle)) where
  toFun p := Quot.lift (fun x : Point => Quot.mk _ (x, p.1)) (fun (x y : Point) ⟨g, hg⟩ =>
    Quot.sound ⟨g, Prod.ext hg (by
      change g * p.1 * g⁻¹ = p.1
      rw [mul_comm g, mul_inv_cancel_right])⟩) p.2
  continuous_toFun := by
    refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
    exact continuous_quot_mk.comp (continuous_snd.prodMk continuous_fst)

/-- The integral of the transgression of the first Chern class over the circle is one. -/
theorem prismCohomology_transgression_chern
    (hH : homotopySlice (productMap.comp (circleSweep _)) 1 =
      homotopySlice (productMap.comp (circleSweep _)) 0) :
    prismCohomology (productMap.comp (circleSweep _)) hH 0
        (transgression space isUniversalFree 1 chern) =
      Submodule.Quotient.mk (constantCocycle ℤ (Action.orbitSpace.obj space.obj) (1 : ℤ)) := by
  obtain ⟨ψ, hψ⟩ := singularCohomologyB.exists_mk_eq (transgression space isUniversalFree 1 chern)
  rw [← hψ]
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun s => ?_))
  obtain ⟨x, hx⟩ := Quot.exists_rep (SingularSimplex.toMap s (stdSimplex.vertex 0))
  have h := singularCohomologyOneCircle_transgression_chern x
  rw [← hψ] at h
  refine Eq.trans ?_ ((singularCohomologyOneCircle_mk _).symm.trans h)
  change ∑ i : Fin 1, (-1 : ℤ) ^ (i : ℕ) •
      ψ.1 (prismSimplex (productMap.comp (circleSweep _)) s i) =
    ψ.1 (singularSimplexMap 1 (fibreMap x) (SingularSimplex.ofPath (Circle.loop 0 1)))
  rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
  refine congrArg ψ.1 (SingularSimplex.ext_toMap fun t => ?_)
  change productMap (Circle.exp (2 * Real.pi * ((prismMap (0 : Fin 1) t).2 : ℝ)),
      SingularSimplex.toMap s (prismMap (0 : Fin 1) t).1) =
    fibreMap x (SingularSimplex.toMap (SingularSimplex.ofPath (Circle.loop 0 1)) t)
  rw [Subsingleton.elim (prismMap (0 : Fin 1) t).1 (stdSimplex.vertex 0), ← hx,
    SingularSimplex.toMap_ofPath,
    show ((prismMap (0 : Fin 1) t).2 : ℝ) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin 2 => (0 : Fin 1).castSucc < j), t j from rfl,
    show Finset.univ.filter (fun j : Fin 2 => (0 : Fin 1).castSucc < j) = {1} by decide,
    Finset.sum_singleton]
  refine congrArg (fun g => (Quot.mk _ (x, g) :
    (borelConstruction space).obj (conjugation Circle))) (congrArg Circle.exp ?_)
  simp [mul_comm]

/-- **The twisting of the level `c²` of the circle**, integrated over the circle, is `2 c`. -/
theorem slantCircle_transgression_chern_sq :
    slantCircle (Action.orbitSpace.obj space.obj) 2 (singularCohomologyB.map ℤ ℤ 3 productMap
      (transgression space isUniversalFree 3
        (cupProductB (p := 2) (q := 2) (LinearMap.mul ℤ ℤ) chern chern))) = (2 : ℤ) • chern := by
  obtain ⟨R⟩ := nonempty_pathToTranslate space isUniversalFree
  let H := productMap.comp (circleSweep (Action.orbitSpace.obj space.obj))
  have hH : homotopySlice H 1 = homotopySlice H 0 :=
    congrArg productMap.comp (homotopySlice_circleSweep _)
  let x := singularCohomologyB.map ℤ ℤ 2 R.start chern
  let y := transgression space isUniversalFree 1 chern
  let w := cupProductB (p := 2) (q := 1) (LinearMap.mul ℤ ℤ) x y
  let o := DirectSum.of fun k => singularCohomologyB ℤ (Action.orbitSpace.obj space.obj) ℤ k
  have h : o 2 (prismCohomology H hH 2 w) =
      o 1 (prismCohomology H hH 1 x) * o 1 (singularCohomologyB.map ℤ ℤ 1 (homotopySlice H 0) y) +
        (-1 : ℤ) ^ 2 • (o 2 (singularCohomologyB.map ℤ ℤ 2 (homotopySlice H 0) x) *
          o 0 (prismCohomology H hH 0 y)) :=
    of_prismCohomology_of_mul hH (p := 1) (q := 0) (of_cupProductB (p := 2) (q := 1) x y)
  have hx : singularCohomologyB.map ℤ ℤ 2 (homotopySlice H 0) x = chern := by
    have e : R.start.comp (homotopySlice H 0) = ContinuousMap.id _ := by
      ext b
      induction b using Quot.ind
      exact R.start_mk _ _
    rw [singularCohomologyB.map_map, e, singularCohomologyB.map_id, LinearMap.id_apply]
  have hy : o 0 (prismCohomology H hH 0 y) = 1 :=
    congrArg (o 0) (prismCohomology_transgression_chern hH)
  rw [singularCohomology_one_eq_zero' (prismCohomology H hH 1 x), map_zero, zero_mul, zero_add,
    neg_one_sq, one_smul, hx, hy, mul_one] at h
  rw [transgression_cup_self isUniversalFree R]
  refine (prismCohomology_comp productMap _ hH 2 _).symm.trans ?_
  exact (map_zsmul (prismCohomology H hH 2) (2 : ℤ) w).trans
    (congrArg ((2 : ℤ) • ·) (DirectSum.of_injective _ h))

/-- The first Chern class of the circle has infinite order. -/
theorem zsmul_chern_eq_zero_iff (k : ℤ) : k • chern = 0 ↔ k = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  have e : Point := ⟨fun i => if i = 0 then 1 else 0, 1, by simp [stageSet, sq]; omega⟩
  have h₁ := singularCohomologyOneCircle_transgression_chern e
  have h₂ := congrArg (fun a => singularCohomologyOneCircle ℤ ℤ (singularCohomologyB.map ℤ ℤ 1
    (fibreMap e) (transgression space isUniversalFree 1 a))) h
  simp only [map_zsmul, map_zero, h₁] at h₂
  simpa using h₂

end TopGSpace.CircleUniversalSphere
