/-
A cube of marked spaces and linear maps has Khovanov homology.
-/
import Canon.Lemmas.Khovanov.MarkedBasis
import Canon.Lemmas.Khovanov.MarkedCube
import Mathlib.LinearAlgebra.DFinsupp

/-!
# A cube of marked spaces and linear maps

Give every state of a diagram a graded space with a basis of labellings on which the variables of
the arcs act as markings, and every pair of states a linear map that is zero away from the edges,
keeps the degrees, commutes with the variables, is non-zero along every edge and squares to zero.
A complex with these terms, height by height in one degree, and this differential has the
Khovanov homology of the bracket.  This is the last step of the comparison of the kernels of
Cautis and Kamnitzer with Khovanov's cube.

## Main results

* `KhovanovB.nonempty_homology_linearEquiv_bracketHomology_of_maps`
-/

open CategoryTheory

namespace KhovanovB

open Diagram Function Finset

/-- A vector of one of the independent submodules has no coordinate at a basis vector of
another. -/
theorem repr_eq_zero_of_iSupIndep {K M ι G : Type*} [Field K] [AddCommGroup M] [Module K M]
    [DecidableEq ι] [Fintype ι] (b : Module.Basis ι K M) (P : G → Submodule K M) (hP : iSupIndep P)
    (deg : ι → G) (hb : ∀ i, b i ∈ P (deg i)) {g : G} {v : M} (hv : v ∈ P g) {i : ι}
    (hi : deg i ≠ g) : b.repr v i = 0 := by
  classical
  have hsum : v = (∑ k ∈ univ.filter (fun k => deg k = g), b.repr v k • b k) +
      ∑ k ∈ univ.filter (fun k => ¬ deg k = g), b.repr v k • b k := by
    rw [Finset.sum_filter_add_sum_filter_not, b.sum_repr]
  have hin : (∑ k ∈ univ.filter (fun k => deg k = g), b.repr v k • b k) ∈ P g :=
    Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (by
      have := hb k
      rwa [(Finset.mem_filter.1 hk).2] at this)
  have hout : (∑ k ∈ univ.filter (fun k => ¬ deg k = g), b.repr v k • b k) ∈
      ⨆ (g' : G) (_ : g' ≠ g), P g' :=
    Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _
      (le_iSup₂ (f := fun g' (_ : g' ≠ g) => P g') (deg k) (Finset.mem_filter.1 hk).2 (hb k))
  have hzero : (∑ k ∈ univ.filter (fun k => ¬ deg k = g), b.repr v k • b k) = 0 :=
    Submodule.disjoint_def.1 (hP g) _ (by
      rw [eq_sub_of_add_eq' hsum.symm]
      exact Submodule.sub_mem _ hv hin) hout
  rw [hzero, add_zero] at hsum
  rw [hsum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero]
  rintro rfl
  exact hi (Finset.mem_filter.1 hk).2

universe u v

variable {K : Type u} [Field K] {D : PD} {V : D.State → Type v} [∀ s, AddCommGroup (V s)]
  [∀ s, Module K (V s)]

/-- The height of a state. -/
def stateHeight (s : D.State) : ℤ := (univ.filter fun c => s c = true).card

/-- The vectors of height `i` and degree `j` of the sum of the spaces at the states. -/
def cubePiece (P : ∀ s, ℤ → Submodule K (V s)) (i j : ℤ) : Submodule K (∀ s, V s) :=
  Submodule.pi Set.univ fun s => if stateHeight s = i then P s j else ⊥

/-- The coordinates of a family of vectors on the enhanced states. -/
noncomputable def stateCoordinates (b : ∀ s, Module.Basis (D.Circle s → Bool) K (V s)) :
    (∀ s, V s) ≃ₗ[K] (EnhancedState D → K) where
  toFun v x := (b x.state).equivFun (v x.state) x.label
  invFun f s := (b s).equivFun.symm fun ℓ => f ⟨s, ℓ⟩
  map_add' v w := funext fun x => by simp
  map_smul' r v := funext fun x => by simp
  left_inv v := funext fun s => (b s).equivFun.symm_apply_apply (v s)
  right_inv f := funext fun x =>
    congrFun ((b x.state).equivFun.apply_symm_apply fun ℓ => f ⟨x.state, ℓ⟩) x.label

/-- The coordinates carry the vectors of a height and degree onto the chains of this height and
degree. -/
theorem map_stateCoordinates_cubePiece (b : ∀ s, Module.Basis (D.Circle s → Bool) K (V s))
    (P : ∀ s, ℤ → Submodule K (V s)) (hP : ∀ s, iSupIndep (P s))
    (hb : ∀ s ℓ, b s ℓ ∈ P s (⟨s, ℓ⟩ : EnhancedState D).qDegree) (i j : ℤ) :
    (cubePiece P i j).map (stateCoordinates b).toLinearMap = bracketPiece K D i j := by
  ext f
  constructor
  · rintro ⟨v, hv, rfl⟩ ⟨s, ℓ⟩ hx
    have hs := Submodule.mem_pi.1 hv s (Set.mem_univ s)
    by_cases hi : stateHeight s = i
    · rw [if_pos hi] at hs
      exact ⟨hi, by_contra fun hq => hx (repr_eq_zero_of_iSupIndep (b s) (P s) (hP s) _ (hb s) hs
        hq)⟩
    · rw [if_neg hi, Submodule.mem_bot] at hs
      exact absurd (show (b s).equivFun (v s) ℓ = 0 by simp [hs]) hx
  · intro hf
    refine ⟨(stateCoordinates b).symm f, Submodule.mem_pi.2 fun s _ => ?_,
      (stateCoordinates b).apply_symm_apply f⟩
    show (b s).equivFun.symm (fun ℓ => f ⟨s, ℓ⟩) ∈ _
    rw [(b s).equivFun_symm_apply]
    refine Submodule.sum_mem _ fun ℓ _ => ?_
    by_cases h : f ⟨s, ℓ⟩ = 0
    · simp [h]
    obtain ⟨hh, hq⟩ := hf ⟨s, ℓ⟩ h
    rw [if_pos (show stateHeight s = i from hh)]
    exact Submodule.smul_mem _ _ (hq ▸ hb s ℓ)

variable [CharZero K]

/-- **A cube of marked spaces and maps is Khovanov's cube**, up to a scalar at every state. -/
theorem exists_vertexScaling_of_maps (y : ∀ s, D.Edge → Module.End K (V s))
    (b : ∀ s, Module.Basis (D.Circle s → Bool) K (V s))
    (hact : ∀ s, CubeCommutes.ActsByMarking (D.circleOf s) (y s) (b s))
    (P : ∀ s, ℤ → Submodule K (V s)) (hP : ∀ s, iSupIndep (P s))
    (hb : ∀ s ℓ, b s ℓ ∈ P s (⟨s, ℓ⟩ : EnhancedState D).qDegree)
    (d : ∀ s t, V s →ₗ[K] V t)
    (hsupp : ∀ s t, d s t ≠ 0 → ∃ c, s c = false ∧ t = update s c true)
    (hdeg : ∀ s t q, ∀ v ∈ P s q, d s t v ∈ P t q)
    (hmark : ∀ s c, s c = false → ∀ e v,
      d s (update s c true) (y s e v) = y (update s c true) e (d s (update s c true) v))
    (hne : ∀ s c, s c = false → d s (update s c true) ≠ 0)
    (hsq : ∀ s u, ∑ t, d t u ∘ₗ d s t = 0) :
    ∃ μ : D.State → Kˣ, ∀ v : ∀ s, V s,
      differential K D (vertexScaling μ (stateCoordinates b v)) =
        vertexScaling μ (stateCoordinates b fun t => ∑ s, d s t (v s)) := by
  let M : EnhancedState D → EnhancedState D → K := fun x z =>
    (b z.state).repr (d x.state z.state (b x.state x.label)) z.label
  have hMd : ∀ x z, M x z ≠ 0 → d x.state z.state ≠ 0 := fun x z h h0 => h (by simp [M, h0])
  obtain ⟨a, ha, hanti, hM⟩ := exists_scalars_of_marked M
    (fun x z h => hsupp _ _ (hMd x z h))
    (fun x z h => by_contra fun hq => h (repr_eq_zero_of_iSupIndep (b z.state) (P z.state)
      (hP _) _ (hb z.state) (hdeg _ _ _ _ (hb x.state x.label)) hq))
    (fun s c hc => CubeCommutes.markCommutes_repr (hact s) (hact _) _ (hmark s c hc))
    (fun s c hc => CubeCommutes.exists_repr_ne_zero_of_ne_zero (b s) (b _) (hne s c hc))
    (fun x z => by
      have h := congrArg (fun T => (b z.state).repr (T (b x.state x.label)) z.label)
        (hsq x.state z.state)
      simp only [LinearMap.sum_apply, map_sum, LinearMap.comp_apply, Finsupp.finsetSum_apply,
        LinearMap.zero_apply, map_zero, Finsupp.zero_apply] at h
      rw [← (EnhancedState.equivSigma D).symm.sum_comp, Fintype.sum_sigma, ← h]
      refine Finset.sum_congr rfl fun t _ => ?_
      conv_rhs => rw [← (b t).sum_repr (d x.state t (b x.state x.label))]
      simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
      rfl)
  obtain ⟨μ, hμ⟩ := exists_vertexScaling_intertwines a ha hanti
  refine ⟨μ, fun v => (hμ _).trans (congrArg (vertexScaling μ) (funext fun z => ?_))⟩
  rw [scaledDifferential, show (Matrix.of fun x y => ∑ c, a x.state c *
    (edgeIncidence mulCoeff comulCoeff D c x y : K)) = Matrix.of M from
      congrArg Matrix.of (funext fun x => funext fun y => (hM x y).symm)]
  show Matrix.vecMul (stateCoordinates b v) (Matrix.of M) z =
    (b z.state).equivFun (∑ s, d s z.state (v s)) z.label
  rw [map_sum, Finset.sum_apply, Matrix.vecMul, dotProduct,
    ← (EnhancedState.equivSigma D).symm.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_rhs => rw [← (b s).sum_equivFun (v s)]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
  rfl

/-- **A complex of marked spaces and maps has Khovanov homology.** -/
theorem nonempty_homology_linearEquiv_bracketHomology_of_maps (j : ℤ)
    (y : ∀ s, D.Edge → Module.End K (V s))
    (b : ∀ s, Module.Basis (D.Circle s → Bool) K (V s))
    (hact : ∀ s, CubeCommutes.ActsByMarking (D.circleOf s) (y s) (b s))
    (P : ∀ s, ℤ → Submodule K (V s)) (hP : ∀ s, iSupIndep (P s))
    (hb : ∀ s ℓ, b s ℓ ∈ P s (⟨s, ℓ⟩ : EnhancedState D).qDegree)
    (d : ∀ s t, V s →ₗ[K] V t)
    (hsupp : ∀ s t, d s t ≠ 0 → ∃ c, s c = false ∧ t = update s c true)
    (hdeg : ∀ s t q, ∀ v ∈ P s q, d s t v ∈ P t q)
    (hmark : ∀ s c, s c = false → ∀ e v,
      d s (update s c true) (y s e v) = y (update s c true) e (d s (update s c true) v))
    (hne : ∀ s c, s c = false → d s (update s c true) ≠ 0)
    (hsq : ∀ s u, ∑ t, d t u ∘ₗ d s t = 0)
    (C : CochainComplex (ModuleCat.{u} K) ℕ) (e : ∀ i : ℕ, C.X i ≃ₗ[K] cubePiece P i j)
    (he : ∀ (i : ℕ) (v : C.X i) t, (e (i + 1) ((C.d i (i + 1)).hom v) : ∀ s, V s) t =
      ∑ s, d s t ((e i v : ∀ s, V s) s))
    (i : ℕ) : Nonempty (C.homology i ≃ₗ[K] bracketHomology K D i j) := by
  obtain ⟨μ, hμ⟩ := exists_vertexScaling_of_maps y b hact P hP hb d hsupp hdeg hmark hne hsq
  have hbot : bracketPiece K D (-1) j = ⊥ := (Submodule.eq_bot_iff _).2 fun f hf =>
    funext fun x => by_contra fun hx => by
      have := (hf x hx).1
      simp [EnhancedState.height] at this
  refine ModuleComplex.nonempty_homology_linearEquiv_subquotient C (differential K D)
    (fun i => bracketPiece K D i j) hbot (fun i => (e i).trans
      ((((stateCoordinates b).trans (vertexScaling μ)).submoduleMap _).trans
        (LinearEquiv.ofEq _ _ ?_))) (fun i v => ?_) i
  · exact (Submodule.map_comp _ _ _).trans ((congrArg (Submodule.map _)
      (map_stateCoordinates_cubePiece b P hP hb i j)).trans (map_vertexScaling_bracketPiece μ i j))
  · refine (congrArg (fun v => vertexScaling μ (stateCoordinates b v)) (funext (he i v))).trans
      (hμ _).symm

end KhovanovB
