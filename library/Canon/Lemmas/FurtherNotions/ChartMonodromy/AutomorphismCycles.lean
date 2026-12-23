/-
Automorphisms of a function along its gradient act on vanishing cycles by their determinant.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.VanishingRegular
import Canon.Lemmas.FurtherTheory.LagrangianFloer.VanishingSign
import Canon.Lemmas.FurtherTheory.LagrangianFloer.VanishingStalk
import Canon.Lemmas.MicrolocalSheaf.Assembly.DerivedStalk
import Canon.Lemmas.FurtherNotions.ChartMonodromy.GradientFamilies
import Canon.Lemmas.FurtherNotions.ChartMonodromy.GradientReflection
import Canon.Lemmas.FurtherNotions.ChartMonodromy.Reflection
import Canon.Lemmas.FurtherNotions.PerverseFamilies.Homotopy

/-!
# The action of automorphisms of a function on vanishing cycles

Automorphisms of a function along its gradient act trivially on the vanishing cycles with their
double covers.
-/

noncomputable section

namespace FurtherNotions.ChartMonodromy

/-!
### Functions without critical points have no vanishing cycles

#### Main results

* `FurtherNotions.ChartMonodromy.isZero_vanishingCycles_of_fderiv_ne_zero`
-/

section RegularCycles

open CategoryTheory Limits TopologicalSpace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

/-- **A function without critical points has no vanishing cycles**, on any space of zeros. -/
theorem isZero_vanishingCycles_of_fderiv_ne_zero (k : Type) [CommRing k] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {V : Opens E} {φ : E → ℂ}
    (hφ : ∀ z ∈ V, AnalyticAt ℂ φ z ∧ fderiv ℂ φ z ≠ 0) {Q : Type} [TopologicalSpace Q] {p : Q → V}
    (hp : IsDoubleCovering p) {P : TopCat.{0}} (i : P ⟶ TopCat.of V) (hi : ∀ x, φ (i x).1 = 0) :
    IsZero (DerivedCategory.Q.obj ((vanishingCycleFunctor k (U := TopCat.of V)
      (fun z : V => φ z) i).obj (localSystem k hp))) := by
  refine (TopCat.Sheaf.Microlocal.isZero_iff_derivedStalk _).2 fun x => ?_
  refine IsZero.of_iso ((DerivedCategory.isZero_Q_obj_iff_exactAt _).2 fun n => ?_)
    ((TopCat.Sheaf.Microlocal.moduleStalk k x).mapDerivedCategoryFactors.app _)
  refine (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 ?_
  have hc : Continuous fun z : V => φ z := continuous_iff_continuousAt.2 fun z =>
    (hφ z z.2).1.continuousAt.comp continuousAt_subtype_val
  let ι (z : V) := V.openPartialHomeomorphSubtypeCoe ⟨z⟩
  refine isZero_homology_stalk_of_contractible hc (fun z => ⟨ι z, trivial⟩) hp i x ?_ n
  obtain ⟨h, h'⟩ := hφ _ (i x).2
  let e := h.hasStrictFDerivAt.implicitToOpenPartialHomeomorph _ _ (LinearMap.range_eq_top.2
    (LinearMap.surjective fun h₀ => h' (ContinuousLinearMap.ext fun v => LinearMap.congr_fun h₀ v)))
  exact exists_contractible_logarithms (e := (ι (i x)).trans e)
    ⟨trivial, h.hasStrictFDerivAt.mem_implicitToOpenPartialHomeomorph_source _⟩ (hi x)
      fun _ _ => rfl

end RegularCycles

/-!
### Vanishing cycles of functions with trivial double covers

A map of spaces has two lifts to the trivial double covers.  A reflection with the lift that
exchanges the sheets acts as the identity on vanishing cycles.

#### Main definitions

* `FurtherNotions.ChartMonodromy.trivialPotential f Z`: a function with the trivial double cover.
* `FurtherNotions.ChartMonodromy.trivialHom G hf hG s`: a map of spaces with one of its two lifts.

#### Main results

* `FurtherNotions.ChartMonodromy.cyclesMap_trivialHom_eq_of_homotopy`: homotopy invariance.
* `FurtherNotions.ChartMonodromy.IsFold.cyclesMap_trivialHom_eq_id`: reflections.
-/

section TrivialPotential

open CategoryTheory Limits Set FurtherTheory.LagrangianFloer FurtherNotions.PerverseFamilies

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']

/-- A function with the trivial double cover and a subset. -/
def trivialPotential (f : X → ℂ) (Z : Set X) : Potential where
  carrier := X
  function := f
  isDoubleCovering := isDoubleCovering_fst X
  zeros := Z

variable {f : X → ℂ} {f' : X' → ℂ} {Z : Set X} {Z' : Set X'}

/-- A map of spaces with its lift to the trivial double covers which exchanges the sheets or not. -/
def trivialHom (G : C(X', X)) (hf : ∀ u, f' u = f (G u)) (hG : MapsTo G Z' Z) (s : Bool) :
    trivialPotential f Z ⟶ trivialPotential f' Z' where
  map := G
  lift := G.prodMap ⟨xor s, continuous_of_discreteTopology⟩
  function_eq := hf
  mapsTo := hG
  projection_lift _ := rfl
  eq_of_lift_eq _ _ h h' := Prod.ext h (Bool.xor_right_inj.1 (Prod.ext_iff.1 h').2)

/-- The composite of two maps of spaces with lifts is their composite with the lift that exchanges
the sheets if exactly one of the two lifts does. -/
theorem trivialHom_comp {X'' : Type} [TopologicalSpace X''] {f'' : X'' → ℂ} {Z'' : Set X''}
    {G : C(X', X)} (hf : ∀ u, f' u = f (G u)) (hG : MapsTo G Z' Z) {G' : C(X'', X')}
    (hf' : ∀ u, f'' u = f' (G' u)) (hG' : MapsTo G' Z'' Z') (s s' : Bool) :
    trivialHom G hf hG s ≫ trivialHom G' hf' hG' s' = trivialHom (G.comp G')
      (fun u => (hf' u).trans (hf _)) (hG.comp hG') (xor s s') :=
  Potential.Hom.ext rfl (ContinuousMap.ext fun _ => Prod.ext rfl (Bool.xor_assoc _ _ _).symm)

variable (k : Type) [CommRing k]

/-- Pull back of vanishing cycles with another presentation of the map of subsets. -/
theorem cyclesMap_eq_mk {A B : Potential} (g : A ⟶ B) {j : TopCat.of B.zeros ⟶ TopCat.of A.zeros}
    (hj : restrictMap g.map g.mapsTo = j)
    (h : j ≫ TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ =
      TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ ≫ TopCat.ofHom g.map) :
    Potential.cyclesMap k g = (⟨j, DerivedCategory.Q.map (vanishingCyclesMap k h
      (exp_coverLog g.function_eq) (localSystemMap k A.isDoubleCovering B.isDoubleCovering g.map
        g.lift g.projection_lift g.eq_of_lift_eq))⟩ :
      SpaceComplex.Hom (A.cyclesObj k) (B.cyclesObj k)) := by
  subst hj
  rfl

/-- **Homotopy invariance** for trivial double covers. -/
theorem cyclesMap_trivialHom_eq_of_homotopy [T2Space X'] [LocallyCompactSpace X']
    [SecondCountableTopology X'] (hf' : Continuous f') {G G' : C(X', X)} {hf : ∀ u, f' u = f (G u)}
    {hG : MapsTo G Z' Z} {hf₁ : ∀ u, f' u = f (G' u)} {hG' : MapsTo G' Z' Z}
    (H : C(unitInterval × X', X)) (h₀ : ∀ u, H (0, u) = G u) (h₁ : ∀ u, H (1, u) = G' u)
    (hH : ∀ t u, f' u = f (H (t, u))) (hZ : ∀ x ∈ Z', ∀ t, H (t, x) = G x) (s : Bool) :
    Potential.cyclesMap k (trivialHom G hf hG s) =
      Potential.cyclesMap k (trivialHom G' hf₁ hG' s) :=
  have : T2Space (trivialPotential f' Z').carrier := ‹T2Space X'›
  have : LocallyCompactSpace (trivialPotential f' Z').carrier := ‹LocallyCompactSpace X'›
  have : SecondCountableTopology (trivialPotential f' Z').carrier := ‹SecondCountableTopology X'›
  Potential.cyclesMap_eq_of_homotopy k (A := trivialPotential f Z) (B := trivialPotential f' Z')
    hf' H ⟨fun y => (H (y.1, y.2.1), xor s y.2.2), by fun_prop⟩ h₀ h₁
    (fun y => Prod.ext (h₀ _) rfl) (fun y => Prod.ext (h₁ _) rfl) hH (fun _ _ => rfl)
    (fun _ _ _ h h' => Prod.ext h (Bool.xor_right_inj.1 (Prod.ext_iff.1 h').2)) hZ

/-- **A reflection which exchanges the sheets acts as the identity** on vanishing cycles, if the
function comes from the quotient and has no vanishing cycles there. -/
theorem IsFold.cyclesMap_trivialHom_eq_id [T2Space X'] {G : C(X', X)} {σ : C(X', X')}
    (h : IsFold G σ) (hG : IsClosedMap G) (hf : ∀ u, f' u = f (G u)) (hσ : ∀ x ∈ Z', σ x = x)
    (hz : IsZero (DerivedCategory.Q.obj ((vanishingCycleFunctor k (U := TopCat.of X) f
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ ≫ TopCat.ofHom G : TopCat.of Z' ⟶ _)).obj
        (localSystem k (isDoubleCovering_fst X)))))
    (hf' : ∀ u, f' u = f' (σ u)) (hZ : MapsTo σ Z' Z') :
    Potential.cyclesMap k (trivialHom σ hf' hZ true) = 𝟙 _ := by
  have h₁ : 𝟙 (TopCat.of Z') ≫ TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ =
      TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ ≫ TopCat.ofHom σ := by
    ext x
    exact (hσ x.1 x.2).symm
  have e := h.Q_map_vanishingCyclesMap (k := k) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    hf hz hG (fun x : Z' => hσ x.1 x.2) h₁ rfl
  let g : trivialPotential f' Z' ⟶ trivialPotential f' Z' := trivialHom σ hf' hZ true
  have e₁ : localSystemMap k (isDoubleCovering_fst X') (isDoubleCovering_fst X') σ g.lift
      g.projection_lift g.eq_of_lift_eq = -IsFold.trivialSystemMap k σ :=
    localSystemMap_eq_neg _ _ σ _ _ _ _ fun y => by
      rw [sheetSwap_fst]
      exact Prod.ext rfl (Bool.true_xor _)
  refine (cyclesMap_eq_mk k g (j := 𝟙 (TopCat.of Z')) ?_ h₁).trans
    ((congrArg (SpaceComplex.Hom.mk _) ?_).trans ((cyclesMap_eq_mk k (𝟙 (trivialPotential f' Z'))
      (j := 𝟙 (TopCat.of Z')) rfl rfl).symm.trans (Potential.cyclesMap_id k _)))
  · exact TopCat.hom_ext (ContinuousMap.ext fun x => Subtype.ext (hσ x.1 x.2))
  · refine (congrArg (fun c => DerivedCategory.Q.map (vanishingCyclesMap k h₁ (exp_coverLog hf') c))
      e₁).trans ((Q_map_vanishingCyclesMap_neg _ _ _).trans ?_)
    exact (congrArg Neg.neg e).trans (neg_neg _)

end TrivialPotential

/-!
### Automorphisms of a function along its gradient act on vanishing cycles

Let `x` be a critical point of a holomorphic function `f`.  An automorphism `q ↦ q + A q ∇f(q)` of
`f` near `x` acts on the vanishing cycles of `f` near `x` by its determinant at `x`, which is `1` or
`-1`: it is joined to the identity or to a reflection by such automorphisms.  So it acts trivially
if it is lifted to a double cover by the map which exchanges the two points over `x` when the
determinant is `-1`.  Hence maps which differ by such an automorphism, together with their lifts,
induce the same map of vanishing cycles near `x`.

#### Main results

* `FurtherNotions.ChartMonodromy.exists_cyclesMap_trivialHom_eq`: the action of the automorphisms.
* `FurtherNotions.ChartMonodromy.exists_cyclesMap_eq`: maps which differ by an automorphism.
-/

section AutomorphismCycles

open CategoryTheory Limits Set Filter Topology Matrix Metric FurtherTheory.LagrangianFloer
  FurtherNotions.PerverseFamilies

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

variable (k : Type) [CommRing k]

section Model

variable {n : ℕ} {f : Coord n → ℂ} {x : Coord n} {A : Coord n → Fin n → Fin n → ℂ}

/-- The function `f` on the subspace `V` with the trivial double cover, and the subset `Z`. -/
abbrev localPotential (f : Coord n → ℂ) (Z V : Set (Coord n)) : Potential :=
  trivialPotential (X := V) (fun q => f q) (Subtype.val ⁻¹' Z)

/-- The restriction to a smaller subspace. -/
def localRestrict (f : Coord n → ℂ) (Z : Set (Coord n)) {V W : Set (Coord n)} (h : W ⊆ V) :
    localPotential f Z V ⟶ localPotential f Z W :=
  trivialHom ⟨inclusion h, continuous_inclusion h⟩ (fun _ => rfl) (fun _ h => h) false

/-- The restriction to a smaller subspace in two steps is the restriction in one step. -/
theorem localRestrict_comp (Z : Set (Coord n)) {V W N : Set (Coord n)} (h : W ⊆ V) (h' : N ⊆ W) :
    localRestrict f Z h ≫ localRestrict f Z h' = localRestrict f Z (h'.trans h) :=
  trivialHom_comp _ _ _ _ _ _

/-- An automorphism acts on vanishing cycles as another one which is joined to it. -/
theorem exists_cyclesMap_eq_of_family (hf : AnalyticAt ℂ f x) (hx : differential f x = 0)
    {B : ℂ × Coord n → Fin n → Fin n → ℂ} (hB : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ B ((t : ℂ), x) ∧
      ∀ᶠ w in 𝓝 ((t : ℂ), x), f (w.2 + of (B w) *ᵥ differential f w.2) = f w.2)
    (hBA : ∀ᶠ q in 𝓝 x, B (1, q) = A q) {V W Z : Set (Coord n)} (hWV : W ⊆ V) (hW : W ∈ 𝓝 x)
    (hZ : ∀ q ∈ W ∩ Z, differential f q = 0) {s : Bool}
    (H : ∀ {ε : ℝ} (hε : ball x ε ⊆ W) (φ : C(ball x ε, W)) (h h'),
      (∀ q : ball x ε, (φ q : Coord n) = q + of (B (0, q)) *ᵥ differential f q) →
        Potential.cyclesMap k (trivialHom (f := fun q : W => f q) (f' := fun q : ball x ε => f q)
          (Z := Subtype.val ⁻¹' Z) (Z' := Subtype.val ⁻¹' Z) φ h h' s) =
            Potential.cyclesMap k (localRestrict f Z hε)) :
    ∃ (ε : ℝ) (_ : 0 < ε) (hε : ball x ε ⊆ V) (φ : C(ball x ε, V)) (_ : ∀ q : ball x ε,
      (φ q : Coord n) = q + of (A q) *ᵥ differential f q) (hfφ : ∀ q : ball x ε, f q = f (φ q))
      (hφ : MapsTo φ (Subtype.val ⁻¹' Z) (Subtype.val ⁻¹' Z)),
      Potential.cyclesMap k (trivialHom (f := fun q : V => f q) (f' := fun q : ball x ε => f q) φ
        hfφ hφ s) = Potential.cyclesMap k (localRestrict f Z hε) := by
  obtain ⟨δ, hδ, h⟩ := eventually_nhds_iff_ball.1
    ((eventually_mem_set.2 hW).and (hBA.and hf.eventually_analyticAt))
  obtain ⟨ε, ⟨Φ, hΦ, hΦf⟩, hε⟩ :=
    ((exists_homotopy hf hx hB hW).and (Ioo_mem_nhdsGT hδ)).exists
  have h' (q : ball x ε) := h q (ball_subset_ball hε.2.le q.2)
  have hεW : ball x ε ⊆ W := fun q hq => (h' ⟨q, hq⟩).1
  have hΦZ (t : unitInterval) (q : ball x ε) (hq : (q : Coord n) ∈ Z) :
      (Φ (t, q) : Coord n) = q := by
    rw [hΦ, hZ q ⟨hεW q.2, hq⟩, mulVec_zero, add_zero]
  let φ (t : unitInterval) : C(ball x ε, W) := ⟨fun q => Φ (t, q), by fun_prop⟩
  have hφZ (t : unitInterval) : MapsTo (φ t) (Subtype.val ⁻¹' Z) (Subtype.val ⁻¹' Z) := fun q hq =>
    show (Φ (t, q) : Coord n) ∈ Z from (hΦZ t q hq).symm ▸ hq
  have : LocallyCompactSpace (ball x ε) := isOpen_ball.locallyCompactSpace
  have e := cyclesMap_trivialHom_eq_of_homotopy k (f := fun q : W => f q)
    (f' := fun q : ball x ε => f q) (Z := Subtype.val ⁻¹' Z) (Z' := Subtype.val ⁻¹' Z)
    (G := φ 0) (G' := φ 1) (hf := fun q => (hΦf 0 q).symm) (hG := hφZ 0)
    (hf₁ := fun q => (hΦf 1 q).symm) (hG' := hφZ 1)
    (continuous_iff_continuousAt.2 fun q => (h' q).2.2.continuousAt.comp continuousAt_subtype_val)
    Φ (fun _ => rfl) (fun _ => rfl) (fun t q => (hΦf t q).symm)
    (fun q hq t => Subtype.ext ((hΦZ t q hq).trans (hΦZ 0 q hq).symm)) s
  refine ⟨ε, hε.1, hεW.trans hWV, (⟨inclusion hWV, continuous_inclusion hWV⟩ : C(W, V)).comp (φ 1),
    fun q => ?_, fun q => (hΦf 1 q).symm, hφZ 1, ?_⟩
  · refine (hΦ 1 q).trans ?_
    simp [(h' q).2.1]
  · have e₁ := trivialHom_comp (f := fun q : V => f q) (f' := fun q : W => f q)
      (f'' := fun q : ball x ε => f q) (Z := Subtype.val ⁻¹' Z) (Z' := Subtype.val ⁻¹' Z)
      (Z'' := Subtype.val ⁻¹' Z) (G := ⟨inclusion hWV, continuous_inclusion hWV⟩) (fun _ => rfl)
      (fun _ h => h) (G' := φ 1) (fun q => (hΦf 1 q).symm) (hφZ 1) false s
    rw [Bool.false_xor] at e₁
    rw [← e₁, ← localRestrict_comp Z hWV hεW, Potential.cyclesMap_comp, Potential.cyclesMap_comp,
      ← e]
    exact congrArg (_ ≫ ·) (H hεW (φ 0) _ _ fun q => (hΦ 0 q).trans (by simp))

variable (hf : AnalyticAt ℂ f x) (hx : differential f x = 0) (hA : AnalyticAt ℂ A x)
  (h : ∀ᶠ q in 𝓝 x, f (q + of (A q) *ᵥ differential f q) = f q) {V Z : Set (Coord n)} (hV : V ∈ 𝓝 x)
  (hZ : ∀ q ∈ V ∩ Z, f q = 0 ∧ differential f q = 0)
include hf hx hA h hV hZ

/-- **Automorphisms along the gradient act trivially on vanishing cycles** near the critical point,
with the lift to the trivial double cover which exchanges the sheets if the determinant is `-1`. -/
theorem exists_cyclesMap_trivialHom_eq {s : Bool}
    (hs : (fderiv ℂ (fun q => q + of (A q) *ᵥ differential f q) x).det = if s then -1 else 1) :
    ∃ (ε : ℝ) (_ : 0 < ε) (hε : ball x ε ⊆ V) (φ : C(ball x ε, V)) (_ : ∀ q : ball x ε,
      (φ q : Coord n) = q + of (A q) *ᵥ differential f q) (hfφ : ∀ q : ball x ε, f q = f (φ q))
      (hφ : MapsTo φ (Subtype.val ⁻¹' Z) (Subtype.val ⁻¹' Z)),
      Potential.cyclesMap k (trivialHom (f := fun q : V => f q) (f' := fun q : ball x ε => f q) φ
        hfφ hφ s) = Potential.cyclesMap k (localRestrict f Z hε) := by
  cases s with
  | false =>
    obtain ⟨B, hB, hB₀, hB₁⟩ := exists_family hf hx (A₀ := 0) analyticAt_const hA
      (Eventually.of_forall fun q => by simp) h
        (Eq.trans (by simp [ContinuousLinearMap.det]) hs.symm)
    refine exists_cyclesMap_eq_of_family k hf hx hB hB₁ (W := V ∩ {q | B (0, q) = 0})
      inter_subset_left (inter_mem hV hB₀) (fun q hq => (hZ q ⟨hq.1.1, hq.2⟩).2)
      fun hε φ h h' hφ => ?_
    obtain rfl : φ = ⟨inclusion hε, continuous_inclusion hε⟩ := ContinuousMap.ext fun q =>
      Subtype.ext ((hφ q).trans (by simp [show B (0, (q : Coord n)) = 0 from (hε q.2).2]))
    rfl
  | true =>
    obtain ⟨u, c, B, hB, hB₀, hB₁⟩ := exists_family_reflection hf hx hA h hs
    obtain ⟨W, V', σ, G, ψ, hxW, hW, hσ, hG, hσc, hfG, hψ⟩ := c.exists_isFold (inter_mem hV hB₀)
    refine exists_cyclesMap_eq_of_family k hf hx hB hB₁ (W := W) (fun q hq => (hW hq).1)
      (W.isOpen.mem_nhds hxW) (fun q hq => (hZ q ⟨(hW hq.1).1, hq.2⟩).2) fun hε φ h h' hφ => ?_
    have hσZ (q : W) (hq : (q : Coord n) ∈ Z) : σ q = q := Subtype.ext (by
      rw [hσc, ← (hW q.2).2, (hZ q ⟨(hW q.2).1, hq⟩).2, mulVec_zero, add_zero])
    have hσZ' : MapsTo σ (Subtype.val ⁻¹' Z) (Subtype.val ⁻¹' Z) := fun q hq =>
      (hσZ q hq).symm ▸ hq
    have hfσ (q : W) : f q = f (σ q) := by rw [hfG, hfG, hσ.map_apply]
    have e := hσ.cyclesMap_trivialHom_eq_id k (f := fun z : V' => ψ z) (f' := fun q : W => f q)
      (Z' := Subtype.val ⁻¹' Z) hG hfG hσZ
      (isZero_vanishingCycles_of_fderiv_ne_zero k hψ _ _ fun q =>
        (hfG _).symm.trans (hZ _ ⟨(hW q.1.2).1, q.2⟩).1) hfσ hσZ'
    have e₁ := trivialHom_comp (f := fun q : W => f q) (f' := fun q : W => f q)
      (f'' := fun q : ball x _ => f q) (Z := Subtype.val ⁻¹' Z) (Z' := Subtype.val ⁻¹' Z)
      (Z'' := Subtype.val ⁻¹' Z) (G := σ) hfσ hσZ' (G' := ⟨inclusion hε, continuous_inclusion hε⟩)
      (fun _ => rfl) (fun _ h => h) true false
    obtain rfl : φ = σ.comp ⟨inclusion hε, continuous_inclusion hε⟩ := ContinuousMap.ext fun q =>
      Subtype.ext ((hφ q).trans ((hW (hε q.2)).2.trans (hσc ⟨q, hε q.2⟩).symm))
    exact (congrArg (Potential.cyclesMap k) e₁.symm).trans ((Potential.cyclesMap_comp k _ _).trans
      ((congrArg (· ≫ _) e).trans (Category.id_comp _)))

end Model

section Section

variable {B : Potential} {X : Type} [TopologicalSpace X] {f : X → ℂ} {Z : Set X}
  (G : C(X, B.carrier)) (σ : C(X, B.cover)) (hσ : ∀ u, B.projection (σ u) = G u)
  (hf : ∀ u, f u = B.function (G u)) (hG : MapsTo G Z B.zeros)

/-- The pull back of a function, with the trivialisation of the double cover by a section. -/
def sectionHom : B ⟶ trivialPotential f Z where
  map := G
  lift := ⟨fun y : X × Bool => cond y.2 (B.isDoubleCovering.sheetSwap (σ y.1)) (σ y.1), by
    refine continuous_prod_of_discrete_right.2 fun c => ?_
    cases c
    · exact σ.continuous
    · exact B.isDoubleCovering.sheetSwap.continuous.comp σ.continuous⟩
  function_eq := hf
  mapsTo := hG
  projection_lift y := by
    obtain ⟨u, _ | _⟩ := y
    · exact hσ u
    · exact (B.isDoubleCovering.apply_otherPoint _).trans (hσ u)
  eq_of_lift_eq y z h h' := by
    obtain ⟨u, c⟩ := y
    obtain ⟨v, c'⟩ := z
    obtain rfl : u = v := h
    cases c <;> cases c'
    · rfl
    · exact (B.isDoubleCovering.otherPoint_ne _ h'.symm).elim
    · exact (B.isDoubleCovering.otherPoint_ne _ h').elim
    · rfl

/-- The map of double covers commutes with the exchange of the sheets. -/
theorem sectionHom_lift_not (u : X) (c : Bool) : (sectionHom G σ hσ hf hG).lift (u, !c) =
    B.isDoubleCovering.sheetSwap ((sectionHom G σ hσ hf hG).lift (u, c)) := by
  cases c
  · rfl
  · exact (B.isDoubleCovering.otherPoint_otherPoint _).symm

end Section

/-- Maps of vanishing cycles which agree on an open subspace agree on the spaces over it. -/
theorem cyclesMap_comp_eq_of_isOpenEmbedding {A B C D : Potential} {g₀ g₁ : A ⟶ B} {r₀ : B ⟶ C}
    (h₀ : IsOpenEmbedding r₀.map) (hC : r₀.map ⁻¹' B.zeros ⊆ C.zeros)
    (e : Potential.cyclesMap k (g₀ ≫ r₀) = Potential.cyclesMap k (g₁ ≫ r₀)) {r : B ⟶ D}
    (hr : ∀ u, r.map u ∈ range r₀.map) :
    Potential.cyclesMap k (g₀ ≫ r) = Potential.cyclesMap k (g₁ ≫ r) := by
  have := Potential.isCartesian_cyclesMap_of_isOpenEmbedding k r₀ h₀
  choose c hc using hr
  have hc' : Continuous c := h₀.isEmbedding.continuous_iff.2
    (r.map.continuous.congr fun u => (hc u).symm)
  obtain ⟨g, -, hg⟩ := SpaceComplex.exists_comp_eq (Potential.cyclesMap k r₀)
    (Potential.cyclesMap k r) (TopCat.ofHom ⟨fun u : D.zeros => ⟨c u, hC (show r₀.map (c u) ∈ _ from
      (hc u).symm ▸ r.mapsTo u.2)⟩, by fun_prop⟩)
    (TopCat.hom_ext (ContinuousMap.ext fun u : D.zeros => Subtype.ext (hc u)))
  rw [Potential.cyclesMap_comp, Potential.cyclesMap_comp] at e ⊢
  rw [← hg, ← Category.assoc, e, Category.assoc]

/-- **Maps which differ by an automorphism along the gradient** induce the same map of vanishing
cycles near a critical point, if their lifts to the double covers differ there by the determinant of
the automorphism. -/
theorem exists_cyclesMap_eq {A B : Potential} {g₀ g₁ : A ⟶ B} {x : B.carrier} (hx : x ∈ B.zeros)
    {n : ℕ} {e : OpenPartialHomeomorph B.carrier (Coord n)} (he : x ∈ e.source) {f : Coord n → ℂ}
    (hf : AnalyticAt ℂ f (e x)) (hfe : ∀ᶠ u in 𝓝 x, B.function u = f (e u))
    (hZ : ∀ᶠ u in 𝓝 x, u ∈ B.zeros → B.function u = 0 ∧ differential f (e u) = 0)
    {M : Coord n → Fin n → Fin n → ℂ} (hM : AnalyticAt ℂ M (e x))
    (hg : ∀ᶠ u in 𝓝 x, g₁.map u = g₀.map (e.symm (e u + of (M (e u)) *ᵥ differential f (e u))))
    (hl : ∀ y, B.projection y = x → g₁.lift y =
      if (fderiv ℂ (fun q => q + of (M q) *ᵥ differential f q) (e x)).det = 1 then g₀.lift y
        else A.isDoubleCovering.sheetSwap (g₀.lift y)) :
    ∃ O ∈ 𝓝 x, ∀ (C : Potential) (r : B ⟶ C), (∀ u, r.map u ∈ O) →
      Potential.cyclesMap k (g₀ ≫ r) = Potential.cyclesMap k (g₁ ≫ r) := by
  obtain ⟨V₁, σ, hxV, hσ⟩ := exists_localSection B.isDoubleCovering x
  have hx' : differential f (e x) = 0 := (hZ.self_of_nhds hx).2
  have he' : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := e.tendsto_symm he
  have hP := he'.eventually (hfe.and (hZ.and (hg.and (V₁.isOpen.eventually_mem hxV))))
  have ht := e.open_target.eventually_mem (e.map_source he)
  have hφ : ∀ᶠ q in 𝓝 (e x), f (q + of (M q) *ᵥ differential f q) = f q := by
    have hc : Tendsto (fun q => q + of (M q) *ᵥ differential f q) (𝓝 (e x)) (𝓝 (e x)) := by
      have := (analyticAt_add_mulVec hf (analyticAt_of hM)).continuousAt.tendsto
      simpa [hx'] using this
    filter_upwards [hP, ht, hc.eventually (ht.and (he'.eventually hfe))] with q h₁ h₂ h₃
    rw [e.right_inv h₃.1] at h₃
    rw [e.right_inv h₂] at h₁
    rw [← h₃.2, ← h₁.1]
    exact (g₀.function_eq _).trans
      ((congrArg A.function h₁.2.2.1.symm).trans (g₁.function_eq _).symm)
  obtain ⟨s, hs⟩ : ∃ s : Bool, (fderiv ℂ (fun q => q + of (M q) *ᵥ differential f q) (e x)).det =
      if s then -1 else 1 :=
    (det_fderiv_eq_one_or_neg_one hf hx' hM hφ).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
  let V : Set (Coord n) := {q | q ∈ e.target ∧ B.function (e.symm q) = f q ∧
    (e.symm q ∈ B.zeros → B.function (e.symm q) = 0 ∧ differential f q = 0) ∧
      g₁.map (e.symm q) = g₀.map (e.symm (q + of (M q) *ᵥ differential f q)) ∧ e.symm q ∈ V₁}
  have hV : V ∈ 𝓝 (e x) := by
    filter_upwards [hP, ht] with q h₁ h₂
    rw [e.right_inv h₂] at h₁
    exact ⟨h₂, h₁⟩
  obtain ⟨ε, hε, hεV, φ, hφq, hfφ, hφZ, E⟩ := exists_cyclesMap_trivialHom_eq k hf hx' hM hφ hV
    (Z := e.symm ⁻¹' B.zeros) (fun q hq => ⟨hq.1.2.1.symm.trans (hq.1.2.2.1 hq.2).1,
      (hq.1.2.2.1 hq.2).2⟩) hs
  let G : C(V, B.carrier) := ⟨fun q => e.symm q,
    e.continuousOn_symm.comp_continuous continuous_subtype_val fun q => q.2.1⟩
  let b : B ⟶ localPotential f (e.symm ⁻¹' B.zeros) V := sectionHom G
    ⟨fun q => (σ ⟨e.symm q, q.2.2.2.2.2⟩).1, continuous_subtype_val.comp (σ.continuous.comp
      (G.continuous.subtype_mk _))⟩ (fun q => congrArg Subtype.val (hσ _)) (fun q => q.2.2.1.symm)
    fun _ h => h
  have key : g₁ ≫ b ≫ localRestrict f _ hεV = g₀ ≫ b ≫ trivialHom φ hfφ hφZ s := by
    have hm (q : ball (e x) ε) : g₁.map (e.symm q) = g₀.map (e.symm (φ q)) :=
      (hεV q.2).2.2.2.1.trans (congrArg (fun z => g₀.map (e.symm z)) (hφq q).symm)
    refine Potential.Hom.ext (ContinuousMap.ext hm) (ContinuousMap.ext fun y => ?_)
    let L₁ : C(ball (e x) ε × Bool, A.cover) := (g₁ ≫ b ≫ localRestrict f _ hεV).lift
    let L₀ : C(ball (e x) ε × Bool, A.cover) := (g₀ ≫ b ≫ trivialHom φ hfφ hφZ s).lift
    have : PreconnectedSpace (ball (e x) ε) :=
      Subtype.preconnectedSpace (convex_ball _ _).isPreconnected
    have hc : Continuous fun q : ball (e x) ε => (q, y.2) := by fun_prop
    refine congrFun (A.isDoubleCovering.1.eq_of_comp_eq (L₁.continuous.comp hc)
      (L₀.continuous.comp hc) (funext fun q => ?_) ⟨e x, mem_ball_self hε⟩ ?_) y.1
    · exact ((g₁ ≫ b ≫ localRestrict f _ hεV).projection_lift (q, y.2)).trans ((hm q).trans
        ((g₀ ≫ b ≫ trivialHom φ hfφ hφZ s).projection_lift (q, y.2)).symm)
    · let z : V := ⟨e x, mem_of_mem_nhds hV⟩
      have hφx : φ ⟨e x, mem_ball_self hε⟩ = z := Subtype.ext ((hφq _).trans (by simp [hx', z]))
      have h₁ : L₁ (⟨e x, mem_ball_self hε⟩, y.2) = g₁.lift (b.lift (z, y.2)) :=
        congrArg (fun c => g₁.lift (b.lift (z, c))) (Bool.false_xor _)
      have h₀ : L₀ (⟨e x, mem_ball_self hε⟩, y.2) = g₀.lift (b.lift (z, xor s y.2)) :=
        congrArg (fun q => g₀.lift (b.lift (q, xor s y.2))) hφx
      refine h₁.trans ((hl _ ((b.projection_lift (z, y.2)).trans (e.left_inv he))).trans
        (Eq.trans ?_ h₀.symm))
      rw [hs]
      cases s with
      | false => rw [if_neg Bool.false_ne_true, if_pos rfl, Bool.false_xor]
      | true =>
        rw [if_pos rfl, if_neg (by norm_num), Bool.true_xor]
        exact (map_sheetSwap g₀.projection_lift g₀.eq_of_lift_eq _).symm.trans
          (congrArg g₀.lift (sectionHom_lift_not _ _ _ _ _ z y.2).symm)
  refine ⟨e.source ∩ e ⁻¹' ball (e x) ε, ?_, fun C r hr => cyclesMap_comp_eq_of_isOpenEmbedding k
    (r₀ := b ≫ localRestrict f _ hεV) ?_ (fun _ h => h) ?_ fun u =>
      ⟨⟨e (r.map u), (hr u).2⟩, e.left_inv (hr u).1⟩⟩
  · exact inter_mem (e.open_source.mem_nhds he)
      ((e.continuousAt he).preimage_mem_nhds (ball_mem_nhds _ hε))
  · exact e.symm.isOpenEmbedding_restrict.comp
      (.inclusion (fun q hq => (hεV hq).1) (isOpen_ball.preimage continuous_subtype_val))
  · rw [key, ← Category.assoc, ← Category.assoc]
    exact (Potential.cyclesMap_comp k (g₀ ≫ b) _).trans ((congrArg (_ ≫ ·) E.symm).trans
      (Potential.cyclesMap_comp k (g₀ ≫ b) _).symm)

end AutomorphismCycles

end FurtherNotions.ChartMonodromy

end
