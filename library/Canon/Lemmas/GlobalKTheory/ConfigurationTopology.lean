import Canon.Lemmas.GlobalKTheory.Configuration
import Canon.Lemmas.Topology.CompactExhaustion
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UrysohnsLemma

/-!
# The topology of a space of labelled configurations

For a compact Hausdorff space of labels and an inner product space exhausted by finite-dimensional
subspaces, the space of labelled configurations is Hausdorff and is the colimit of compact pieces:
the configurations of at most `j` labelled subspaces inside the `j`-th subspace. Consequently a
map out of a product of two such spaces is continuous as soon as it is continuous on the compact
parameter spaces of the pieces.
-/

open scoped InnerProductSpace
open Topology Set

noncomputable section

namespace GlobalKTheory.Config

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] {K : Type*} {k₀ : K} {n : ℕ}

/-- The configurations inside a finite-dimensional subspace. -/
def Piece (W : Submodule ℂ U) (n : ℕ) : Type _ :=
  {E : OrthogonalConfiguration U (Option (Fin n)) none // ∀ a, E.space a ≤ W}

/-- The topology of a piece is induced by the projections. -/
instance (W : Submodule ℂ U) (n : ℕ) : TopologicalSpace (Piece W n) :=
  TopologicalSpace.induced (fun E a => E.1.projection a)
    (inferInstance : TopologicalSpace (Option (Fin n) → U →L[ℂ] U))

/-- A configuration inside `W`, as a point of the piece. -/
def Piece.mk {W : Submodule ℂ U} (E : OrthogonalConfiguration U (Option (Fin n)) none)
    (h : ∀ a, E.space a ≤ W) : Piece W n :=
  ⟨E, h⟩

/-- A family in a piece is continuous when its projections are. -/
theorem Piece.continuous_mk {X : Type*} [TopologicalSpace X] {W : Submodule ℂ U}
    {F : X → OrthogonalConfiguration U (Option (Fin n)) none} (hW : ∀ x a, (F x).space a ≤ W)
    (hF : ∀ a, Continuous fun x => (F x).projection a) :
    Continuous fun x => Piece.mk (F x) (hW x) :=
  continuous_induced_rng.2 (continuous_pi hF)

/-- The projections are continuous on a piece. -/
theorem Piece.continuous_projection (W : Submodule ℂ U) (a : Option (Fin n)) :
    Continuous fun E : Piece W n => E.1.projection a :=
  (continuous_apply a).comp
    (continuous_induced_dom (f := fun E : Piece W n => fun a => E.1.projection a))

/-- A piece maps continuously into the space of configurations. -/
theorem Piece.continuous_val (W : Submodule ℂ U) [hW : FiniteDimensional ℂ W] :
    Continuous fun E : Piece W n => E.1 :=
  continuous_iSup_rng (i := (⟨W, hW⟩ : {W : Submodule ℂ U // FiniteDimensional ℂ W}))
    continuous_coinduced_rng

/-- A map out of the space of configurations is continuous when it is continuous on each piece. -/
theorem continuous_of_piece {Z : Type*} [TopologicalSpace Z]
    {g : OrthogonalConfiguration U (Option (Fin n)) none → Z}
    (h : ∀ W : Submodule ℂ U, FiniteDimensional ℂ W → Continuous fun E : Piece W n => g E.1) :
    Continuous g :=
  continuous_iSup_dom.2 fun W => continuous_coinduced_dom.2 (h W.1 W.2)

/-- A family of configurations inside one finite-dimensional subspace is continuous when its
projections are. -/
theorem continuous_configuration {X : Type*} [TopologicalSpace X] (W : Submodule ℂ U)
    [FiniteDimensional ℂ W] {F : X → OrthogonalConfiguration U (Option (Fin n)) none}
    (hW : ∀ x a, (F x).space a ≤ W) (hF : ∀ a, Continuous fun x => (F x).projection a) :
    Continuous F :=
  (Piece.continuous_val W).comp (Piece.continuous_mk hW hF)

variable [TopologicalSpace K]

/-- The class map is continuous. -/
theorem continuous_mk' :
    Continuous fun p : (Fin n → K) × OrthogonalConfiguration U (Option (Fin n)) none =>
      LabelledConfiguration.mk' k₀ p.1 p.2 := by
  have h : Continuous fun p : Σ n : ℕ, (Fin n → K) × OrthogonalConfiguration U (Option (Fin n)) none
      => LabelledConfiguration.mk' k₀ p.2.1 p.2.2 := continuous_coinduced_rng
  exact h.comp (continuous_sigmaMk (i := n))

/-- A family of classes with continuous labels and continuous projections is continuous. -/
theorem continuous_mk'_of {X : Type*} [TopologicalSpace X] (W : Submodule ℂ U)
    [FiniteDimensional ℂ W] {k : X → Fin n → K}
    {F : X → OrthogonalConfiguration U (Option (Fin n)) none} (hk : Continuous k)
    (hW : ∀ x a, (F x).space a ≤ W) (hF : ∀ a, Continuous fun x => (F x).projection a) :
    Continuous fun x => LabelledConfiguration.mk' k₀ (k x) (F x) :=
  continuous_mk'.comp (hk.prodMk (continuous_configuration W hW hF))

/-- The class map is continuous on a piece. -/
theorem continuous_mk'_piece (W : Submodule ℂ U) [FiniteDimensional ℂ W] :
    Continuous fun p : (Fin n → K) × Piece W n => LabelledConfiguration.mk' k₀ p.1 p.2.1 :=
  continuous_mk'_of W (k := fun p : (Fin n → K) × Piece W n => p.1) (F := fun p => p.2.1)
    continuous_fst (fun p => p.2.2) fun a => (Piece.continuous_projection W a).comp continuous_snd

/-- A map out of labelled configurations is continuous when its composite with each class map
is. -/
theorem continuous_of_mk' {Z : Type*} [TopologicalSpace Z]
    {f : LabelledConfiguration U K k₀ → Z}
    (h : ∀ n, Continuous fun p : (Fin n → K) × OrthogonalConfiguration U (Option (Fin n)) none =>
      f (LabelledConfiguration.mk' k₀ p.1 p.2)) : Continuous f :=
  continuous_coinduced_dom.2 (continuous_sigma h)

/-- Equal members have equal projections. -/
theorem projection_congr {A B : Type*} {a₀ : A} {b₀ : B} (E : OrthogonalConfiguration U A a₀)
    (F : OrthogonalConfiguration U B b₀) (a : A) (b : B) (h : E.space a = F.space b) :
    E.projection a = F.projection b := by
  ext x
  refine projection_eq E a (h ▸ projection_mem F b x) fun z hz => ?_
  rw [inner_sub_left, inner_projection F b x (h ▸ hz), sub_self]

/-- A zero member has zero projection. -/
theorem projection_of_eq_bot {A : Type*} {a₀ : A} (E : OrthogonalConfiguration U A a₀) (a : A)
    (h : E.space a = ⊥) : E.projection a = 0 := by
  ext x
  refine projection_eq E a (by simp [h]) fun z hz => ?_
  rw [h, Submodule.mem_bot] at hz
  rw [hz, inner_zero_right]

/-- The sum of the values of a label function on the projections. -/
def evalFun (f : K → ℂ) (u : U) (E : LabelledConfiguration U K k₀) : U :=
  ∑ᶠ a, f a • E.projection a u

/-- The sum on a class. -/
theorem evalFun_mk' {f : K → ℂ} (hf : f k₀ = 0) (u : U) (k : Fin n → K)
    (E : OrthogonalConfiguration U (Option (Fin n)) none) :
    evalFun f u (LabelledConfiguration.mk' k₀ k E) = ∑ i, f (k i) • E.projection (some i) u := by
  classical
  have h0 : ∀ b, f b • (LabelledConfiguration.mk' k₀ k E).projection b u =
      ∑ i ∈ Finset.univ.filter (fun i => k i = b), f (k i) • E.projection (some i) u := fun b => by
    by_cases hb : b = k₀
    · subst hb
      rw [hf, zero_smul, Finset.sum_eq_zero]
      intro i hi
      rw [(Finset.mem_filter.1 hi).2, hf, zero_smul]
    · rw [projection_mk' k E hb, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
  rw [evalFun, finsum_congr h0, finsum_eq_sum_of_support_subset _ (s := Finset.univ.image k)]
  · exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem k (Finset.mem_univ i)) _
  · intro b hb
    rw [Function.mem_support] at hb
    obtain ⟨i, hi, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    exact Finset.mem_coe.2 ((Finset.mem_filter.1 hi).2 ▸
      Finset.mem_image_of_mem k (Finset.mem_univ i))

/-- The sum is continuous. -/
theorem continuous_evalFun (f : C(K, ℂ)) (hf : f k₀ = 0) (u : U) :
    Continuous (evalFun (k₀ := k₀) f u) := by
  refine continuous_of_mk' fun n => ?_
  simp only [evalFun_mk' hf]
  refine continuous_finsetSum _ fun i _ =>
    ((f.continuous.comp ((continuous_apply i).comp continuous_fst))).smul
      ((continuous_of_piece (g := fun E => E.projection (some i) u) fun W _ =>
        (ContinuousLinearMap.apply ℂ U u).continuous.comp
          (Piece.continuous_projection W (some i))).comp continuous_snd)

/-- Labelled configurations in a compact Hausdorff space of labels form a Hausdorff space. -/
theorem t2Space [CompactSpace K] [T2Space K] : T2Space (LabelledConfiguration U K k₀) := by
  classical
  refine T2Space.of_injective_continuous
    (f := fun E (p : {f : C(K, ℂ) // f k₀ = 0} × U) => evalFun p.1.1 p.2 E) ?_
    (continuous_pi fun p => continuous_evalFun p.1.1 p.1.2 p.2)
  intro E F h
  refine ext_off_base fun a ha => ?_
  set S : Set K := ({b | E.space b ≠ ⊥} ∪ {b | F.space b ≠ ⊥} ∪ {k₀}) \ {a}
  have hS : IsClosed S := ((((finite_support E).union (finite_support F)).union
    (finite_singleton k₀)).sdiff).isClosed
  obtain ⟨g, hg0, hg1, -⟩ := exists_continuous_zero_one_of_isClosed hS (isClosed_singleton (x := a))
    (disjoint_sdiff_left)
  set f : C(K, ℂ) := ⟨fun b => (g b : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have hf : f k₀ = 0 := by
    show ((g k₀ : ℝ) : ℂ) = 0
    rw [hg0 ⟨Or.inr rfl, Ne.symm ha⟩, Pi.zero_apply, Complex.ofReal_zero]
  have key : ∀ G : LabelledConfiguration U K k₀, ({b | G.space b ≠ ⊥} \ {a} ⊆ S) → ∀ u,
      evalFun f u G = G.projection a u := fun G hG u => by
    rw [evalFun, finsum_eq_single _ a]
    · show ((g a : ℝ) : ℂ) • _ = _
      rw [hg1 rfl, Pi.one_apply, Complex.ofReal_one, one_smul]
    · intro b hb
      by_cases hz : G.space b = ⊥
      · rw [projection_of_eq_bot G b hz]; simp
      · show ((g b : ℝ) : ℂ) • _ = _
        rw [hg0 (hG ⟨hz, hb⟩), Pi.zero_apply, Complex.ofReal_zero, zero_smul]
  have hP : ∀ u, E.projection a u = F.projection a u := fun u => by
    rw [← key E (fun b hb => ⟨Or.inl (Or.inl hb.1), hb.2⟩) u,
      ← key F (fun b hb => ⟨Or.inl (Or.inr hb.1), hb.2⟩) u]
    exact congrFun h (⟨f, hf⟩, u)
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · rw [← projection_self E a hx, hP]; exact projection_mem F a x
  · rw [← projection_self F a hx, ← hP]; exact projection_mem E a x

/-- A tuple of pairwise orthogonal self-adjoint idempotents, zero at the basepoint. -/
def IsProjTuple {W : Submodule ℂ U} (T : Option (Fin n) → W →L[ℂ] W) : Prop :=
  T none = 0 ∧ (∀ a x y, ⟪T a x, y⟫_ℂ = ⟪x, T a y⟫_ℂ) ∧ (∀ a, (T a).comp (T a) = T a) ∧
    ∀ a b, a ≠ b → (T a).comp (T b) = 0

/-- The parameters of the configurations of at most `n` labelled subspaces inside `W`. -/
abbrev Param (W : Submodule ℂ U) (K : Type*) (n : ℕ) : Type _ :=
  (Fin n → K) × {T : Option (Fin n) → W →L[ℂ] W // IsProjTuple T}

/-- The configuration of a tuple of projections. -/
def Param.config {W : Submodule ℂ U} [FiniteDimensional ℂ W] (p : Param W K n) :
    OrthogonalConfiguration U (Option (Fin n)) none where
  space a := (LinearMap.range (p.2.1 a).toLinearMap).map W.subtype
  space_basepoint := by
    rw [p.2.2.1]
    simp
  pairwise_isOrtho a b hab := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    show ⟪((p.2.1 b) y : U), ((p.2.1 a) x : U)⟫_ℂ = 0
    rw [← Submodule.coe_inner, p.2.2.2.1, ← ContinuousLinearMap.comp_apply,
      p.2.2.2.2.2 b a (Ne.symm hab), zero_apply, inner_zero_right]
  finiteDimensional_iSup := Submodule.finiteDimensional_of_le (S₂ := W)
    (iSup_le fun a => Submodule.map_subtype_le W _)

/-- The configuration of a tuple lies in `W`. -/
theorem Param.config_le {W : Submodule ℂ U} [FiniteDimensional ℂ W] (p : Param W K n)
    (a : Option (Fin n)) : p.config.space a ≤ W :=
  Submodule.map_subtype_le W _

/-- The projection of the configuration of a tuple. -/
theorem Param.projection_config {W : Submodule ℂ U} [FiniteDimensional ℂ W] (p : Param W K n)
    (a : Option (Fin n)) :
    p.config.projection a = W.subtypeL.comp ((p.2.1 a).comp W.orthogonalProjectionOnto) := by
  ext x
  refine projection_eq _ a ⟨_, ⟨_, rfl⟩, rfl⟩ fun z hz => ?_
  obtain ⟨_, ⟨y, rfl⟩, rfl⟩ := hz
  show ⟪x - (p.2.1 a (W.orthogonalProjectionOnto x) : U), (p.2.1 a y : U)⟫_ℂ = 0
  rw [inner_sub_left, ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, ← Submodule.coe_inner]
  rw [p.2.2.2.1 a (W.orthogonalProjectionOnto x), ← ContinuousLinearMap.comp_apply,
    p.2.2.2.2.1 a, sub_self]

/-- The projections of the configuration depend continuously on the parameter. -/
theorem Param.continuous_projection {W : Submodule ℂ U} [FiniteDimensional ℂ W]
    (a : Option (Fin n)) : Continuous fun p : Param W K n => p.config.projection a := by
  simp only [Param.projection_config]
  have h : Continuous fun p : Param W K n => p.2.1 a :=
    (continuous_apply a).comp (continuous_subtype_val.comp continuous_snd)
  exact continuous_const.clm_comp (h.clm_comp continuous_const)

/-- The parameter space is compact. -/
theorem Param.compactSpace [CompactSpace K] (W : Submodule ℂ U) [FiniteDimensional ℂ W] (n : ℕ) :
    CompactSpace (Param W K n) := by
  have : ProperSpace (Option (Fin n) → W →L[ℂ] W) := FiniteDimensional.proper ℂ (Option (Fin n) → W →L[ℂ] W)
  have hc : IsCompact {T : Option (Fin n) → W →L[ℂ] W | IsProjTuple T} := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ((Metric.isBounded_closedBall
      (x := (0 : Option (Fin n) → W →L[ℂ] W)) (r := 1)).subset fun T hT => ?_)
    · simp only [IsProjTuple, Set.ofPred_and, Set.ofPred_forall]
      refine (isClosed_eq (continuous_apply _) continuous_const).inter
        ((isClosed_iInter fun a => isClosed_iInter fun x => isClosed_iInter fun y => ?_).inter
          ((isClosed_iInter fun a => ?_).inter
            (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_)))
      · exact isClosed_eq (((continuous_apply a).clm_apply continuous_const).inner continuous_const)
          (continuous_const.inner ((continuous_apply a).clm_apply continuous_const))
      · exact isClosed_eq ((continuous_apply a).clm_comp (continuous_apply a)) (continuous_apply a)
      · exact isClosed_eq ((continuous_apply a).clm_comp (continuous_apply b)) continuous_const
    · rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
      intro a
      show dist (T a) 0 ≤ 1
      refine (le_of_eq (dist_zero_right (T a))).trans ?_
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      rw [one_mul]
      have h1 : ⟪T a x, T a x⟫_ℂ = ⟪x, T a x⟫_ℂ := by
        rw [hT.2.1, ← ContinuousLinearMap.comp_apply, hT.2.2.1]
      have h2 : ‖T a x‖ * ‖T a x‖ ≤ ‖x‖ * ‖T a x‖ := by
        rw [← inner_self_eq_norm_mul_norm (𝕜 := ℂ), h1]
        exact re_inner_le_norm x (T a x)
      rcases eq_or_ne ‖T a x‖ 0 with h | h
      · rw [h]; exact norm_nonneg x
      · exact le_of_mul_le_mul_right h2 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))
  have : CompactSpace {T : Option (Fin n) → W →L[ℂ] W // IsProjTuple T} :=
    isCompact_iff_compactSpace.1 hc
  infer_instance

variable (k₀)

/-- The class of a parameter. -/
def Param.point {W : Submodule ℂ U} [FiniteDimensional ℂ W] (p : Param W K n) :
    LabelledConfiguration U K k₀ :=
  LabelledConfiguration.mk' k₀ p.1 p.config

/-- The classes depend continuously on the parameters. -/
theorem Param.continuous_point (W : Submodule ℂ U) [FiniteDimensional ℂ W] :
    Continuous fun p : Param W K n => p.point k₀ :=
  continuous_mk'_of W continuous_fst Param.config_le fun a => Param.continuous_projection a

variable (W : ℕ → Submodule ℂ U) [∀ j, FiniteDimensional ℂ (W j)]

/-- The `j`-th piece of the exhaustion. -/
def stage (j : ℕ) : Set (LabelledConfiguration U K k₀) :=
  Set.range fun p : Param (W j) K j => p.point k₀

variable {k₀}

/-- A class of at most `j` subspaces inside `W j`, written with exactly `j` of them. -/
def pad {j : ℕ} (hn : n ≤ j) (C : OrthogonalConfiguration U (Option (Fin n)) none) :
    OrthogonalConfiguration U (Option (Fin j)) none where
  space o := o.elim ⊥ fun l => if h : l.1 < n then C.space (some ⟨l.1, h⟩) else ⊥
  space_basepoint := rfl
  pairwise_isOrtho a b hab := by
    rcases a with _ | a
    · exact Submodule.isOrtho_bot_left
    rcases b with _ | b
    · exact Submodule.isOrtho_bot_right
    simp only [Option.elim]
    split_ifs
    · exact C.pairwise_isOrtho fun h => hab (congrArg some (Fin.ext (Fin.mk.inj (Option.some.inj h))))
    all_goals first | exact Submodule.isOrtho_bot_left | exact Submodule.isOrtho_bot_right
  finiteDimensional_iSup := by
    have := C.finiteDimensional_iSup
    refine Submodule.finiteDimensional_of_le (S₂ := ⨆ a, C.space a) (iSup_le fun o => ?_)
    rcases o with _ | l
    · exact bot_le
    simp only [Option.elim]
    split_ifs
    · exact le_iSup C.space _
    · exact bot_le

/-- The labels of a padded class. -/
def padLabel (k₀ : K) {j : ℕ} (k : Fin n → K) (l : Fin j) : K :=
  if h : l.1 < n then k ⟨l.1, h⟩ else k₀

/-- The labels of a padded class depend continuously on the original ones. -/
theorem continuous_padLabel {j : ℕ} :
    Continuous fun k : Fin n → K => (padLabel k₀ k : Fin j → K) := by
  refine continuous_pi fun l => ?_
  unfold padLabel
  by_cases h : l.1 < n
  · simp only [dif_pos h]; exact continuous_apply _
  · simp only [dif_neg h]; exact continuous_const

omit [TopologicalSpace K] in
/-- Padding does not change the class. -/
theorem mk'_pad {j : ℕ} (hn : n ≤ j) (k : Fin n → K)
    (C : OrthogonalConfiguration U (Option (Fin n)) none) :
    LabelledConfiguration.mk' k₀ (padLabel k₀ k : Fin j → K) (pad hn C) =
      LabelledConfiguration.mk' k₀ k C := by
  refine ext_off_base fun b hb => ?_
  rw [space_mk' _ _ hb, space_mk' _ _ hb]
  refine le_antisymm (iSup₂_le fun l hl => ?_) (iSup₂_le fun i hi => ?_)
  · show (if h : l.1 < n then C.space (some ⟨l.1, h⟩) else ⊥) ≤ _
    unfold padLabel at hl
    split_ifs at hl ⊢ with h
    · exact le_iSup₂_of_le (⟨l.1, h⟩ : Fin n) hl le_rfl
    · exact bot_le
  · refine le_iSup₂_of_le (Fin.castLE hn i) ?_ ?_
    · simpa [padLabel] using hi
    · simp [pad]

omit [TopologicalSpace K] in
/-- Padding keeps a configuration inside a subspace. -/
theorem pad_le {W : Submodule ℂ U} {j : ℕ} (hn : n ≤ j)
    {C : OrthogonalConfiguration U (Option (Fin n)) none} (hC : ∀ a, C.space a ≤ W)
    (a : Option (Fin j)) : (pad hn C).space a ≤ W := by
  rcases a with _ | l
  · exact bot_le
  show (if h : l.1 < n then C.space (some ⟨l.1, h⟩) else ⊥) ≤ _
  split_ifs
  · exact hC _
  · exact bot_le

/-- A class of at most `j` subspaces inside `W j` is in the `j`-th piece. -/
theorem mk'_mem_stage {j : ℕ} (hn : n ≤ j) (k : Fin n → K)
    (C : OrthogonalConfiguration U (Option (Fin n)) none) (hC : ∀ a, C.space a ≤ W j) :
    LabelledConfiguration.mk' k₀ k C ∈ stage k₀ W j := by
  set D := pad hn C
  have hD : ∀ a, D.space a ≤ W j := pad_le hn hC
  have hsub : ∀ a (x : W j), D.projection a (x : U) ∈ W j := fun a x => hD a (projection_mem D a _)
  set T : Option (Fin j) → W j →L[ℂ] W j := fun a =>
    ((D.projection a).comp (W j).subtypeL).codRestrict (W j) (hsub a)
  have hT : IsProjTuple T := by
    refine ⟨?_, fun a x y => ?_, fun a => ?_, fun a b hab => ?_⟩
    · ext x
      show D.projection none (x : U) = 0
      rw [projection_of_eq_bot D none D.space_basepoint, zero_apply]
    · show ⟪D.projection a (x : U), (y : U)⟫_ℂ = ⟪(x : U), D.projection a (y : U)⟫_ℂ
      rw [← inner_projection D a (x : U) (projection_mem D a y), ← inner_conj_symm,
        ← inner_projection D a (y : U) (projection_mem D a x), inner_conj_symm]
    · ext x
      exact projection_self D a (projection_mem D a _)
    · ext x
      show D.projection a (D.projection b (x : U)) = 0
      refine projection_eq D a (Submodule.zero_mem _) fun z hz => ?_
      rw [sub_zero]
      exact (D.pairwise_isOrtho (Ne.symm hab)).inner_eq (projection_mem D b _) hz
  refine ⟨(padLabel k₀ k, ⟨T, hT⟩), ?_⟩
  show LabelledConfiguration.mk' k₀ _ _ = _
  rw [← mk'_pad hn k C]
  refine congrArg (LabelledConfiguration.mk' k₀ _) (OrthogonalConfiguration.ext (funext fun a => ?_))
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact projection_mem D a _
  · exact ⟨⟨x, hD a hx⟩, ⟨⟨x, hD a hx⟩, Subtype.ext (projection_self D a hx)⟩, rfl⟩

variable {W}

/-- The trace on a piece of `(Fin n → K) × OrthogonalConfiguration` of a set whose traces on the
stages are open. -/
theorem isOpen_trace (hmono : Monotone W)
    (hcover : ∀ S : Submodule ℂ U, FiniteDimensional ℂ S → ∃ j, S ≤ W j)
    {V : Set (LabelledConfiguration U K k₀)}
    (hV : ∀ i, IsOpen ((Subtype.val : stage k₀ W i → _) ⁻¹' V)) (n : ℕ) (W' : Submodule ℂ U)
    (hW' : FiniteDimensional ℂ W') :
    IsOpen {p : (Fin n → K) × Piece W' n | LabelledConfiguration.mk' k₀ p.1 p.2.1 ∈ V} := by
  obtain ⟨j, hj⟩ := hcover W' hW'
  have hle : W' ≤ W (max n j) := hj.trans (hmono (le_max_right _ _))
  have hc : Continuous fun p : (Fin n → K) × Piece W' n =>
      LabelledConfiguration.mk' k₀ p.1 p.2.1 := continuous_mk'_piece W'
  have hm : ∀ p : (Fin n → K) × Piece W' n,
      LabelledConfiguration.mk' k₀ p.1 p.2.1 ∈ stage k₀ W (max n j) := fun p =>
    mk'_mem_stage W (le_max_left _ _) _ _ fun a => (p.2.2 a).trans hle
  set g : (Fin n → K) × Piece W' n → stage k₀ W (max n j) :=
    fun p => ⟨LabelledConfiguration.mk' k₀ p.1 p.2.1, hm p⟩ with hg
  have hgc : Continuous g := hc.subtype_mk hm
  have := hgc.isOpen_preimage _ (hV (max n j))
  simpa only [Set.preimage_preimage, Set.preimage, hg, Set.mem_ofPred_eq] using this

/-- A set of parameters with open traces on the pieces is open. -/
theorem isOpen_prod_piece [CompactSpace K] [T2Space K]
    (S : Set ((Fin n → K) × OrthogonalConfiguration U (Option (Fin n)) none))
    (hS : ∀ W' : Submodule ℂ U, FiniteDimensional ℂ W' →
      IsOpen {p : (Fin n → K) × Piece W' n | (p.1, p.2.1) ∈ S}) : IsOpen S := by
  refine isOpen_prod_iff.2 fun x E hxE => ?_
  have hfd := E.finiteDimensional_iSup
  set E' : Piece (⨆ a, E.space a) n := Piece.mk E (le_iSup E.space)
  have hslice : IsOpen {y : Fin n → K | (y, E) ∈ S} :=
    (hS _ hfd).preimage (continuous_id.prodMk (continuous_const (y := E')))
  obtain ⟨C, hC, hxC, hCS⟩ := exists_compact_between (isCompact_singleton (x := x)) hslice
    (singleton_subset_iff.2 hxE)
  refine ⟨interior C, {F | ∀ y ∈ C, (y, F) ∈ S}, isOpen_interior, ?_, hxC rfl,
    fun y hy => hCS hy, fun p hp => hp.2 p.1 (interior_subset hp.1)⟩
  refine isOpen_iSup_iff.2 fun W' => isOpen_coinduced.2 ?_
  show IsOpen {F : Piece W'.1 n | ∀ y ∈ C, (y, F.1) ∈ S}
  refine isOpen_iff_mem_nhds.2 fun F hF => ?_
  obtain ⟨u, v, -, hv, hCu, hFv, huv⟩ := generalized_tube_lemma hC (isCompact_singleton (x := F))
    (hS W'.1 W'.2) (by rintro ⟨y, G⟩ ⟨hy, rfl⟩; exact hF y hy)
  exact Filter.mem_of_superset (hv.mem_nhds (hFv rfl)) fun G hG y hy => huv (Set.mk_mem_prod (hCu hy) hG)

variable (W)

/-- Labelled configurations are exhausted by their pieces. -/
theorem isCompactColimit [CompactSpace K] [T2Space K] (hmono : Monotone W)
    (hcover : ∀ S : Submodule ℂ U, FiniteDimensional ℂ S → ∃ j, S ≤ W j) :
    IsCompactColimit (stage (K := K) k₀ W) where
  mono i j hij := by
    rintro _ ⟨p, rfl⟩
    exact mk'_mem_stage W hij _ _ fun a => (p.config_le a).trans (hmono hij)
  isCompact j :=
    haveI := Param.compactSpace (K := K) (W j) j
    isCompact_range (Param.continuous_point k₀ (W j))
  exists_mem E := by
    obtain ⟨n, k, C, rfl, -⟩ := exists_mk'_eq E
    obtain ⟨j, hj⟩ := hcover _ C.finiteDimensional_iSup
    exact ⟨max n j, mk'_mem_stage W (le_max_left _ _) k C fun a =>
      (le_iSup C.space a).trans (hj.trans (hmono (le_max_right _ _)))⟩
  isOpen_of _V hV := isOpen_coinduced.2 (isOpen_sigma_iff.2 fun n =>
    isOpen_prod_piece _ fun W' hW' => isOpen_trace hmono hcover hV n W' hW')

end GlobalKTheory.Config
