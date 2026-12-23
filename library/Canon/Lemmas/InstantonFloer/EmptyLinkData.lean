/-
An `SO(3)`-bundle over a space as singular bundle data for the empty link, and the non-integral
condition for it.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Configuration
import Canon.Lemmas.Topology.FiberBundle.PrincipalProd

/-!
# Singular bundle data for the empty link

For the empty link the double cover is empty, the non-Hausdorff double of `Y` is `Y` itself, and
singular bundle data is an `SO(3)`-bundle over `Y` with the empty reduction.

* `NonHausdorffDouble.emptyHomeomorph`: for the empty set with the empty double cover, the
  non-Hausdorff double of a space is the space itself.
* `InstantonFloer.SingularBundleData.ofBundle P`: the bundle `P` over `Y` as singular bundle
  data on `Y` with the empty link.
* `InstantonFloer.SingularBundleData.nonIntegralCondition_ofBundle_iff`: the non-integral
  condition for these data says that some closed bicollared surface has an odd number of
  components over which `P` has no section.
-/

open Set MulOpposite

noncomputable section

namespace NonHausdorffDouble

/-- For the empty set with the empty double cover, the non-Hausdorff double of a space is the
space itself: the point `x` goes to the point `x` off the empty set. -/
def emptyHomeomorph (X : Type) [TopologicalSpace X] :
    X ≃ₜ NonHausdorffDouble (∅ : Set X) (Empty.elim : Empty → (∅ : Set X)) where
  toFun := ofSection fun b => (Set.notMem_empty _ b.2).elim
  invFun := proj
  left_inv x := by simp [ofSection, proj]
  right_inv q := by
    obtain ⟨x | e, h⟩ := q
    · simp [ofSection, proj]
    · exact e.elim
  continuous_toFun := continuous_ofSection isClosed_empty continuous_of_discreteTopology
    fun b => (Set.notMem_empty _ b.2).elim
  continuous_invFun := by
    refine continuous_def.2 fun U hU => ?_
    refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, ∅, hU, isOpen_empty, ?_, ?_⟩
    · ext x
      exact (Set.notMem_empty _ x.2).elim
    · ext q
      obtain ⟨x | e, h⟩ := q
      · rfl
      · exact e.elim

/-- The point of the space under the point `x` of its non-Hausdorff double along the empty
set is `x`. -/
theorem proj_emptyHomeomorph (X : Type) [TopologicalSpace X] (x : X) :
    (emptyHomeomorph X x).proj = x :=
  (emptyHomeomorph X).symm_apply_apply x

end NonHausdorffDouble

namespace InstantonFloer.SingularBundleData

variable {Y : Type} [TopologicalSpace Y]

/-- An `SO(3)`-bundle over `Y` as singular bundle data on `Y` with the empty link: the empty
double cover, the bundle over `Y`, and the empty reduction. -/
def ofBundle (P : SO3Bundle Y) : SingularBundleData Y ∅ where
  E := Empty
  cover := Empty.elim
  isDoubleCover := ⟨fun x => (Set.notMem_empty _ x.2).elim,
    fun x => (Set.notMem_empty _ x.2).elim⟩
  bundle := P.prod Unit ((Homeomorph.punitProd Y).trans (NonHausdorffDouble.emptyHomeomorph Y))
  reduction := ∅
  isOpen_proj_reduction := by simp
  smul_mem_reduction_iff x hx := (Set.notMem_empty _ hx).elim
  locallyTrivial_reduction x hx := (Set.notMem_empty _ hx).elim
  localForm x hx := (Set.notMem_empty _ hx).elim

/-- The point of `Y` under a point `(u, p)` of the bundle of the singular bundle data of `P` is
the point under `p`. -/
theorem proj_proj_ofBundle (P : SO3Bundle Y) (p : Unit × P.E) :
    ((ofBundle P).bundle.proj p).proj = P.proj p.2 :=
  NonHausdorffDouble.proj_emptyHomeomorph Y (P.proj p.2)

/-- Along a map `f` into `Y`, the bundle of the singular bundle data of `P` has a section
exactly when `P` has one. -/
theorem exists_section_ofBundle_iff (P : SO3Bundle Y) {T : Type*} [TopologicalSpace T]
    (f : T → Y) :
    (∃ σ : T → (ofBundle P).bundle.E, Continuous σ ∧
        ∀ x, ((ofBundle P).bundle.proj (σ x)).proj = f x) ↔
      ∃ σ : T → P.E, Continuous σ ∧ ∀ x, P.proj (σ x) = f x := by
  constructor
  · rintro ⟨σ, hσ, hσp⟩
    exact ⟨fun x => (show Unit × P.E from σ x).2, continuous_snd.comp hσ,
      fun x => (proj_proj_ofBundle P _).symm.trans (hσp x)⟩
  · rintro ⟨σ, hσ, hσp⟩
    exact ⟨fun x => (((), σ x) : Unit × P.E), continuous_const.prodMk hσ,
      fun x => (proj_proj_ofBundle P _).trans (hσp x)⟩

/-- A closed bicollared surface is non-integral for the singular bundle data of `P` with the
empty link exactly when it misses the empty link, as every surface does, and `P` has no section
over an odd number of its components. -/
theorem isNonIntegralSurface_ofBundle_iff (P : SO3Bundle Y) (S : Set Y) :
    IsNonIntegralSurface (ofBundle P) S ↔ IsTransverseSurface (∅ : Set Y) S ∅ ∧
      Odd {c : ConnectedComponents S | ¬ ∃ σ : ConnectedComponents.mk ⁻¹' {c} → P.E,
        Continuous σ ∧ ∀ x, P.proj (σ x) = (x.1 : Y)}.ncard := by
  have hset : {c : ConnectedComponents S |
      ¬ ∃ σ : ConnectedComponents.mk ⁻¹' {c} → (ofBundle P).bundle.E, Continuous σ ∧
        ∀ x, ((ofBundle P).bundle.proj (σ x)).proj = (x.1 : Y)} =
      {c : ConnectedComponents S | ¬ ∃ σ : ConnectedComponents.mk ⁻¹' {c} → P.E,
        Continuous σ ∧ ∀ x, P.proj (σ x) = (x.1 : Y)} :=
    Set.ext fun c => not_congr (exists_section_ofBundle_iff P
      fun x : ConnectedComponents.mk ⁻¹' {c} => (x.1 : Y))
  constructor
  · rintro ⟨F, hF, h⟩
    have hF0 : F = ∅ := by
      obtain ⟨-, -, -, c, -, -, hcK⟩ := hF
      exact Finset.eq_empty_of_forall_notMem fun f hf => by
        have : (f, (0 : ℝ)) ∈ c ⁻¹' (∅ : Set Y) := hcK ▸ ⟨hf, trivial⟩
        exact this
    subst hF0
    rcases h with ⟨-, hodd⟩ | hodd
    · exact ⟨hF, hset ▸ hodd⟩
    · simp at hodd
  · rintro ⟨hS, hodd⟩
    exact ⟨∅, hS, Or.inl ⟨rfl, hset.symm ▸ hodd⟩⟩

/-- **The non-integral condition for the empty link.**  The singular bundle data of an
`SO(3)`-bundle `P` over `Y` with the empty link satisfy the non-integral condition exactly when
some closed bicollared surface in `Y` has an odd number of components over which `P` has no
section. -/
theorem nonIntegralCondition_ofBundle_iff (P : SO3Bundle Y) :
    NonIntegralCondition (ofBundle P) ↔ ∃ S, IsTransverseSurface (∅ : Set Y) S ∅ ∧
      Odd {c : ConnectedComponents S | ¬ ∃ σ : ConnectedComponents.mk ⁻¹' {c} → P.E,
        Continuous σ ∧ ∀ x, P.proj (σ x) = (x.1 : Y)}.ncard :=
  exists_congr fun S => isNonIntegralSurface_ofBundle_iff P S

end InstantonFloer.SingularBundleData
