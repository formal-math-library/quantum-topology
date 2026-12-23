import Canon.Lemmas.Links2.EmbeddingSpace.LocalSign
import Canon.Lemmas.Links2.LittleDiscs.Category
import Canon.Lemmas.Manifold.Orientation.Opens
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Operations of the little discs that forget no disc

An operation of the little discs operad that forgets no disc gives an embedding of the discs of its
source in those of its target.  This embedding is open, depends continuously on the operation and
preserves orientation when the frames do; the embedding of a composite is the composite of the
embeddings.
-/

namespace Published2.LittleDiscs.Operation

open Topology Metric Operad
open Manifold (Orientation)
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G S T U V : Type*} [Group G]
  (ρ : G →* (E ≃ₗᵢ[ℝ] E))

/-! ### Composition -/

/-- The composite of operations that forget no disc forgets none. -/
theorem isSome_comp {c' : Operation E G T U} (h' : ∀ t, (c'.slot t).isSome) {c : Operation E G S T}
    (h : ∀ s, (c.slot s).isSome) (s : S) : ((c'.comp ρ c).slot s).isSome := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (h s)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h' x.1)
  simp [Operation.comp, hx, hy]

/-! ### The embedding of an operation that forgets no disc -/

/-- The embedding of all discs of the source in those of the target. -/
def whole (c : Operation E G S T) (h : ∀ s, (c.slot s).isSome) (p : S × ball (0 : E) 1) :
    T × ball (0 : E) 1 :=
  c.embedding ρ (⟨p.1, h p.1⟩, p.2)

variable {ρ}

theorem whole_eq {c : Operation E G S T} (h : ∀ s, (c.slot s).isSome) {s : S}
    {y : T × LittleDisk E × G} (hy : c.slot s = some y) (v : ball (0 : E) 1) :
    c.whole ρ h (s, v)
      = (y.1, ⟨y.2.1.radius • ρ y.2.2 v + y.2.1.centre, discMap_mem_ball (ρ y.2.2) y.2.1 v.2⟩) := by
  have h' : (c.slot s).get (h s) = y := Option.get_of_eq_some (h s) hy
  unfold whole Operation.embedding
  simp only [h']

theorem whole_ofEquiv_refl (p : S × ball (0 : E) 1) :
    (Operation.ofEquiv (Equiv.refl S) : Operation E G S S).whole ρ (fun _ => rfl) p = p := by
  refine (whole_eq _ rfl p.2).trans (Prod.ext rfl (Subtype.ext ?_))
  simp

/-- The embedding of a composite is the composite of the embeddings. -/
theorem whole_comp {c' : Operation E G T U} (h' : ∀ t, (c'.slot t).isSome) {c : Operation E G S T}
    (h : ∀ s, (c.slot s).isSome) (p : S × ball (0 : E) 1) :
    (c'.comp ρ c).whole ρ (isSome_comp ρ h' h) p = c'.whole ρ h' (c.whole ρ h p) := by
  obtain ⟨s, v⟩ := p
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (h s)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h' x.1)
  have hs : (c'.comp ρ c).slot s = some (y.1, compDisc ρ y.2 x.2) := by
    simp [Operation.comp, hx, hy]
  rw [whole_eq _ hs, whole_eq _ hx, whole_eq _ hy]
  refine Prod.ext rfl (Subtype.ext ?_)
  simp [compDisc, moveCentre, LittleDisk.comp, smul_smul, add_assoc]

omit [Group G] in
/-- The disc in which a disc is embedded, with the little disc and the frame, depends continuously
on the operation. -/
theorem continuous_slot [TopologicalSpace G] (s : S) :
    Continuous fun c : {c : Operation E G S T // ∀ s, (c.slot s).isSome} =>
      (⟨((c.1.slot s).get (c.2 s)).1, ((c.1.slot s).get (c.2 s)).2⟩ :
        Σ _ : T, LittleDisk E × G) := by
  rw [(IsEmbedding.inr (X := Unit)).continuous_iff]
  refine ((continuous_apply (A := fun _ : S => Unit ⊕ (Σ _ : T, LittleDisk E × G)) s).comp
    (continuous_induced_dom.comp continuous_subtype_val)).congr fun c => ?_
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (c.2 s)
  simp [hx]

omit [Group G] in
/-- A family of operations is continuous when the disc in which each disc is embedded, the little
disc and the frame depend continuously on the parameter. -/
theorem continuous_iff_slot [TopologicalSpace G] {X : Type*} [TopologicalSpace X]
    {c : X → {c : Operation E G S T // ∀ s, (c.slot s).isSome}} :
    Continuous c ↔ ∀ s, Continuous fun x => (⟨(((c x).1.slot s).get ((c x).2 s)).1,
      (((c x).1.slot s).get ((c x).2 s)).2⟩ : Σ _ : T, LittleDisk E × G) := by
  refine ⟨fun h s => (continuous_slot s).comp h, fun h => Continuous.subtype_mk
    (f := fun x => (c x).1) (continuous_induced_rng.2 (continuous_pi fun s =>
      ((IsEmbedding.inr (X := Unit)).continuous.comp (h s)).congr fun x => ?_)) _⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((c x).2 s)
  simp [hy]

/-- The composite of operations depends continuously on both. -/
theorem continuous_comp [TopologicalSpace G] [ContinuousMul G]
    (hρ : Continuous fun p : G × E => ρ p.1 p.2) :
    Continuous fun p : {c : Operation E G T U // ∀ t, (c.slot t).isSome} ×
        {c : Operation E G S T // ∀ s, (c.slot s).isSome} =>
      (⟨p.1.1.comp ρ p.2.1, isSome_comp ρ p.1.2 p.2.2⟩ :
        {c : Operation E G S U // ∀ s, (c.slot s).isSome}) :=
  ((continuous_uncurry_comp hρ).comp ((continuous_subtype_val.comp continuous_snd).prodMk
    (continuous_subtype_val.comp continuous_fst))).subtype_mk _

/-- The embedding depends continuously on the operation and the point together. -/
theorem continuous_whole [TopologicalSpace G] (hρ : Continuous fun p : G × E => ρ p.1 p.2)
    [TopologicalSpace S] [DiscreteTopology S] [TopologicalSpace T] [DiscreteTopology T] :
    Continuous fun q : {c : Operation E G S T // ∀ s, (c.slot s).isSome} × (S × ball (0 : E) 1) =>
      q.1.1.whole ρ q.1.2 q.2 := by
  have h1 : Continuous fun x : Σ _ : T, LittleDisk E × G => x.1 :=
    continuous_sigma_iff.2 fun _ => continuous_const
  have h2 : Continuous fun x : Σ _ : T, LittleDisk E × G => x.2 :=
    continuous_sigma_iff.2 fun _ => continuous_id
  have hd : Continuous fun d : LittleDisk E => (d.radius, d.centre) := continuous_induced_dom
  have key : Continuous fun q : S × ({c : Operation E G S T // ∀ s, (c.slot s).isSome} ×
      ball (0 : E) 1) => q.2.1.1.whole ρ q.2.1.2 (q.1, q.2.2) := by
    refine continuous_prod_of_discrete_left.2 fun s => ?_
    have hs := (continuous_slot (E := E) (G := G) (T := T) s).comp
      (continuous_fst (Y := ball (0 : E) 1))
    refine (h1.comp hs).prodMk (Continuous.subtype_mk ?_ _)
    have hx := h2.comp hs
    exact ((hd.comp hx.fst).fst.smul (hρ.comp (hx.snd.prodMk
      (continuous_subtype_val.comp continuous_snd)))).add (hd.comp hx.fst).snd
  exact key.comp (f := fun q : {c : Operation E G S T // ∀ s, (c.slot s).isSome} ×
    (S × ball (0 : E) 1) => (q.2.1, (q.1, q.2.2))) (by fun_prop)

/-- The disc `v ↦ a (g v) + b` lies in the open ball with centre `b` and radius `a`. -/
theorem smul_add_mem_ball (φ : E ≃ₗᵢ[ℝ] E) (d : LittleDisk E) {v : E} (hv : v ∈ ball (0 : E) 1) :
    d.radius • φ v + d.centre ∈ ball d.centre d.radius := by
  rw [mem_ball_zero_iff] at hv
  rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, φ.norm_map,
    Real.norm_of_nonneg d.radius_pos.le]
  exact mul_lt_of_lt_one_right d.radius_pos hv

theorem whole_injective {c : Operation E G S T} (h : ∀ s, (c.slot s).isSome) :
    Function.Injective (c.whole ρ h) := by
  rintro ⟨s, v⟩ ⟨s', v'⟩ e
  obtain ⟨⟨t, d, g⟩, hy⟩ := Option.isSome_iff_exists.1 (h s)
  obtain ⟨⟨t', d', g'⟩, hy'⟩ := Option.isSome_iff_exists.1 (h s')
  rw [whole_eq h hy, whole_eq h hy', Prod.mk.injEq, Subtype.mk.injEq] at e
  obtain ⟨rfl, e⟩ := e
  by_cases hs : s = s'
  · subst hs
    obtain ⟨rfl, rfl⟩ : d = d' ∧ g = g' := by simpa using hy.symm.trans hy'
    rw [Subtype.ext ((ρ g).injective (smul_right_injective E d.radius_pos.ne'
      (add_right_cancel e)))]
  · exact (Set.disjoint_left.1 (c.apart s s' t _ _ hs hy hy') (smul_add_mem_ball (ρ g) d v.2)
      (by rw [e]; exact smul_add_mem_ball (ρ g') d' v'.2)).elim

/-- The embedding of an operation is open. -/
theorem isOpenEmbedding_whole [TopologicalSpace S] [DiscreteTopology S] [TopologicalSpace T]
    [DiscreteTopology T] {c : Operation E G S T} (h : ∀ s, (c.slot s).isSome) :
    IsOpenEmbedding (c.whole ρ h) := by
  have key (s : S) : ∃ (A : E ≃ₜ E) (t : T), ∀ v, (c.whole ρ h (s, v)).1 = t ∧
      ((c.whole ρ h (s, v)).2 : E) = A v := by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h s)
    refine ⟨((ρ y.2.2).toHomeomorph.trans (Homeomorph.smulOfNeZero _ y.2.1.radius_pos.ne')).trans
      (Homeomorph.addRight y.2.1.centre), y.1, fun v => ?_⟩
    rw [whole_eq h hy]
    exact ⟨rfl, rfl⟩
  refine .of_continuous_injective_isOpenMap (continuous_prod_of_discrete_left.2 fun s => ?_)
    (whole_injective h) (isOpenMap_prod_of_discrete_left.2 fun s => ?_) <;>
    obtain ⟨A, t, hA⟩ := key s
  · exact (continuous_const.congr fun v => (hA v).1.symm).prodMk
      (IsInducing.subtypeVal.continuous_iff.2
        ((A.continuous.comp continuous_subtype_val).congr fun v => (hA v).2.symm))
  · have h2 : IsOpenMap fun v => (c.whole ρ h (s, v)).2 := by
      refine isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap_iff.2 ?_
      rw [show Subtype.val ∘ (fun v => (c.whole ρ h (s, v)).2) = A ∘ Subtype.val from
        funext fun v => (hA v).2]
      exact A.isOpenMap.comp isOpen_ball.isOpenMap_subtype_val
    intro U hU
    rw [show (fun v => c.whole ρ h (s, v)) '' U =
      {t} ×ˢ ((fun v => (c.whole ρ h (s, v)).2) '' U) from ?_]
    · exact (isOpen_discrete _).prod (h2 U hU)
    · ext ⟨a, b⟩
      constructor
      · rintro ⟨v, hv, e⟩
        exact ⟨(congrArg Prod.fst e).symm.trans (hA v).1, v, hv, congrArg Prod.snd e⟩
      · rintro ⟨ha, v, hv, e⟩
        exact ⟨v, hv, Prod.ext ((hA v).1.trans ha.symm) e⟩

/-- The embedding of an operation, as a continuous map. -/
@[simps]
def wholeMap (ρ : G →* (E ≃ₗᵢ[ℝ] E)) [TopologicalSpace S] [DiscreteTopology S] [TopologicalSpace T]
    [DiscreteTopology T] (c : {c : Operation E G S T // ∀ s, (c.slot s).isSome}) :
    C(S × ball (0 : E) 1, T × ball (0 : E) 1) :=
  ⟨c.1.whole ρ c.2, (isOpenEmbedding_whole c.2).continuous⟩

/-- A map on the discs of the target composed with the embedding of an operation depends
continuously on both. -/
theorem continuous_comp_wholeMap [FiniteDimensional ℝ E] [TopologicalSpace G]
    (hρ : Continuous fun p : G × E => ρ p.1 p.2) [TopologicalSpace S] [DiscreteTopology S]
    [TopologicalSpace T] [DiscreteTopology T] {X : Type*} [TopologicalSpace X] :
    Continuous fun p : {c : Operation E G S T // ∀ s, (c.slot s).isSome} ×
      C(T × ball (0 : E) 1, X) => p.2.comp (wholeMap ρ p.1) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : LocallyCompactSpace (ball (0 : E) 1) := isOpen_ball.locallyCompactSpace
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact continuous_eval.comp (continuous_snd.comp continuous_fst |>.prodMk
    ((continuous_whole hρ).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))

end Published2.LittleDiscs.Operation

namespace Published2.LittleDiscs

open Metric
open Manifold (Orientation)
open scoped Manifold

/-- The open unit ball of `ℝⁿ`, as an open subset. -/
abbrev unitBall (n : ℕ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨ball 0 1, isOpen_ball⟩

/-- Embedding a disc in a disc by a dilation, a frame that preserves orientation and a translation
preserves orientation. -/
theorem Operation.hasLocalSign_whole {n : ℕ} {G S T : Type*} [Group G]
    {ρ : G →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
    (hρ : ∀ g, 0 < LinearMap.det (ρ g).toLinearEquiv.toLinearMap)
    {c : Operation (EuclideanSpace ℝ (Fin n)) G S T} (h : ∀ s, (c.slot s).isSome) (s : S)
    {f : EuclideanSpace ℝ (Fin n) → unitBall n} {y : EuclideanSpace ℝ (Fin n)}
    (hf : ContinuousAt f y)
    (hs : ((Orientation.euclidean n).restrictOpens (unitBall n)).HasLocalSign f y 1) :
    ((Orientation.euclidean n).restrictOpens (unitBall n)).HasLocalSign
      (fun z => (c.whole ρ h (s, f z)).2) y 1 := by
  obtain ⟨⟨t, d, g⟩, hy⟩ := Option.isSome_iff_exists.1 (h s)
  simp only [Operation.whole_eq h hy]
  let L := (ρ g).toContinuousLinearEquiv.trans
    (ContinuousLinearEquiv.smulLeft (Units.mk0 d.radius d.radius_pos.ne'))
  have hL : 0 < LinearMap.det L.toLinearEquiv.toLinearMap := by
    rw [show L.toLinearEquiv.toLinearMap = d.radius • (ρ g).toLinearEquiv.toLinearMap from rfl,
      LinearMap.det_smul]
    exact mul_pos (pow_pos d.radius_pos _) (hρ g)
  have h1 := Orientation.HasLocalSign.comp_linear_add (y := (f y : EuclideanSpace ℝ (Fin n))) L
    d.centre (Or.inl ⟨rfl, hL⟩) (EmbeddingSpace.hasLocalSign_id (L (f y) + d.centre))
  exact EmbeddingSpace.hasLocalSign_comp (f := fun z => (f z : EuclideanSpace ℝ (Fin n)))
    (continuous_subtype_val.continuousAt.comp hf) hs h1

end Published2.LittleDiscs
