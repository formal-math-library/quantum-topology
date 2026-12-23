/-
The relations of the skein lasagna module are homogeneous for bidegree and for homology class.
-/
import Canon.Lemmas.Lasagna.Decomposition.FillingDegree
import Canon.Lasagna.SkeinModule
import Canon.Lemmas.Lasagna.Decomposition.FillingEuler
import Canon.Lemmas.Lasagna.Decomposition.HasClass
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Homogeneity of the relations of the skein lasagna module

A quotient of a free module by relations which are homogeneous for a function on the basis is the
direct sum of the parts spanned by the fibres of the function.  The bidegree and the homology
class of a lasagna filling are such functions on the labelled fillings, up to fillings which
vanish in the module.

## Main results

* `Finsupp.iSupIndep_span_mkQ_fiber`: the general statement.
* `Lasagna.filter_mem_relators_of_degree`: the bidegree.
* `Lasagna.filter_mem_relators_of_class`: the homology class.
-/

open scoped Manifold ContDiff DirectSum
open Set Metric Function

noncomputable section

namespace Finsupp

variable {R X ι : Type*} [CommRing R] [DecidableEq ι] (T : Submodule R (X →₀ R)) (f : X → ι)

/-- If the homogeneous parts of every element of `T` lie in `T`, the parts of the quotient by `T`
spanned by the fibres of `f` are independent. -/
theorem iSupIndep_span_mkQ_fiber (hT : ∀ t ∈ T, ∀ i, t.filter (fun x => f x = i) ∈ T) :
    iSupIndep fun i =>
      Submodule.span R ((fun x => T.mkQ (Finsupp.single x 1)) '' {x | f x = i}) := by
  intro i
  let π : (X →₀ R) →ₗ[R] (X →₀ R) :=
    { toFun := fun t => t.filter fun x => f x = i
      map_add' := fun _ _ => Finsupp.filter_add
      map_smul' := fun _ _ => Finsupp.filter_smul }
  let p : ((X →₀ R) ⧸ T) →ₗ[R] ((X →₀ R) ⧸ T) := T.mapQ T π fun t ht => hT t ht i
  have hp : ∀ x, p (T.mkQ (single x 1)) = if f x = i then T.mkQ (single x 1) else 0 := fun x => by
    show T.mkQ (π (single x 1)) = _
    show T.mkQ ((single x 1).filter fun y => f y = i) = _
    split_ifs with h
    · rw [Finsupp.filter_single_of_pos (fun y => f y = i) h]
    · rw [Finsupp.filter_single_of_neg (fun y => f y = i) h, map_zero]
  rw [Submodule.disjoint_def]
  intro y hy hy'
  have h1 : p y = y := by
    clear hy'
    induction hy using Submodule.span_induction with
    | mem z hz => obtain ⟨x, hx, rfl⟩ := hz; rw [hp, if_pos (show f x = i from hx)]
    | zero => rw [map_zero]
    | add a b _ _ ha hb => rw [map_add, ha, hb]
    | smul r a _ ha => rw [map_smul, ha]
  have h2 : p y = 0 := by
    rw [← LinearMap.mem_ker]
    refine (iSup₂_le fun j hj => Submodule.span_le.2 ?_) hy'
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hp, if_neg]
    exact fun h => hj (hx.symm.trans h)
  exact h1.symm.trans h2

/-- The parts of a span are in the span when this holds of the spanning set. -/
theorem filter_mem_span {S : Set (X →₀ R)}
    (hS : ∀ s ∈ S, ∀ i, s.filter (fun x => f x = i) ∈ Submodule.span R S) :
    ∀ t ∈ Submodule.span R S, ∀ i, t.filter (fun x => f x = i) ∈ Submodule.span R S := by
  intro t ht i
  induction ht using Submodule.span_induction with
  | mem s hs => exact hS s hs i
  | zero => rw [Finsupp.filter_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [Finsupp.filter_add]; exact add_mem ha hb
  | smul r a _ ha => rw [Finsupp.filter_smul]; exact Submodule.smul_mem _ r ha

/-- The parts of a difference of two basis vectors lie in a submodule which contains the difference,
if the two have equal values of `f` or both lie in the submodule. -/
theorem filter_single_sub_single_mem {a b : X} {r : R} (h : single a (1 : R) - single b r ∈ T)
    (hab : f a = f b ∨ single a (1 : R) ∈ T ∧ single b r ∈ T) (i : ι) :
    (single a (1 : R) - single b r).filter (fun x => f x = i) ∈ T := by
  rw [Finsupp.filter_sub]
  rcases hab with hab | ⟨ha, hb⟩
  · by_cases hi : f a = i
    · rwa [Finsupp.filter_single_of_pos (fun y => f y = i) hi,
        Finsupp.filter_single_of_pos (fun y => f y = i) (show f b = i from hab ▸ hi)]
    · rw [Finsupp.filter_single_of_neg (fun y => f y = i) hi,
        Finsupp.filter_single_of_neg (fun y => f y = i) (show ¬ f b = i from hab ▸ hi), sub_zero]
      exact zero_mem _
  · refine sub_mem ?_ ?_
    · by_cases hi : f a = i
      · rwa [Finsupp.filter_single_of_pos (fun y => f y = i) hi]
      · rw [Finsupp.filter_single_of_neg (fun y => f y = i) hi]; exact zero_mem _
    · by_cases hi : f b = i
      · rwa [Finsupp.filter_single_of_pos (fun y => f y = i) hi]
      · rw [Finsupp.filter_single_of_neg (fun y => f y = i) hi]; exact zero_mem _

end Finsupp

namespace Lasagna

universe w v

variable {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}
  {bd : OrientedFramedLink I W}

variable (A o) in
/-- The span of the relators of the skein lasagna module with empty boundary link. -/
abbrev relatorSpan : Submodule R (LabelledFilling A o (OrientedFramedLink.empty I W) →₀ R) :=
  skeinRelations A o _

/-- A filling with a zero label lies in the span of the relators. -/
theorem single_mem_relators (F : LabelledFilling A o bd) (i : Fin F.numBalls)
    (h : F.label i = 0) : Finsupp.single F (1 : R) ∈ skeinRelations A o bd := by
  obtain ⟨n, L, Φ, d, v⟩ := F
  change v i = 0 at h
  have hz : Function.update v i ((0 : R) • v i + (0 : R) • v i) = v := by
    rw [zero_smul, add_zero, ← h, Function.update_eq_self]
  have hr : Finsupp.single (⟨n, L, Φ, d, v⟩ : LabelledFilling A o _) (1 : R) ∈
      linearityRelators A o bd :=
    ⟨n, L, Φ, d, v, i, 0, 0, v i, v i, by rw [hz, Function.update_eq_self]; simp⟩
  exact Submodule.subset_span (Or.inl (Or.inl hr))

open Classical in
/-- The parts of the relators of a given bidegree lie in the span of the relators. -/
theorem filter_mem_relators_of_degree :
    ∀ t ∈ skeinRelations A o bd, ∀ p : ℤ × ℤ,
      t.filter (fun F : LabelledFilling A o bd => F.degree = p) ∈ skeinRelations A o bd := by
  refine Finsupp.filter_mem_span (R := R) (fun F : LabelledFilling A o bd => F.degree) ?_
  intro r hr p
  have hmem : r ∈ skeinRelations A o bd := Submodule.subset_span hr
  rcases hr with (⟨n, L, F, d, v, i, a, b, x, y, rfl⟩ |
      ⟨F, F', ψ, e, g, -, -, -, hG, hlab, rfl⟩) |
    ⟨n₁, n₂, L₁, L₂, K, D, F₂, F, d₁, d₂, v₁, v₂, hins, rfl⟩
  · by_cases hp : F.surface.degree N d = p
    · rw [Finsupp.filter_eq_self_iff _ _ |>.2]
      · exact hmem
      intro G hG
      by_contra hne
      refine hG ?_
      rw [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne, Finsupp.single_eq_of_ne,
        Finsupp.single_eq_of_ne, add_zero, sub_zero] <;>
        exact fun h => hne (h ▸ hp)
    · rw [Finsupp.filter_eq_zero_iff _ _ |>.2]
      · exact zero_mem _
      intro G hG
      rw [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne, Finsupp.single_eq_of_ne,
        Finsupp.single_eq_of_ne, add_zero, sub_zero] <;>
        exact fun h => hp (h ▸ hG :)
  · rw [Finsupp.smul_single] at hmem ⊢
    refine Finsupp.filter_single_sub_single_mem _ _ hmem ?_ p
    by_cases hd : ∀ i, F'.labelDegree (e i) = F.labelDegree i
    · left
      have hcar := hG.1
      have hχ : AlgebraicTopology.eulerCharacteristic F'.filling.surface.carrier =
          AlgebraicTopology.eulerCharacteristic F.filling.surface.carrier :=
        (AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
          (((ψ 1).toHomeomorph.image F.filling.surface.carrier).trans
            (Homeomorph.setCongr hcar))).symm
      simp only [LabelledFilling.degree, Surface.degree, hχ]
      rw [← e.sum_comp fun i => F'.labelDegree i, Finset.sum_congr rfl fun i _ => hd i]
    · right
      push Not at hd
      obtain ⟨i, hi⟩ := hd
      have h := hlab i
      have h' : F'.label (e i) = 0 := by
        have := congrArg (fun x => x (F'.labelDegree (e i))) h
        rwa [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hi] at this
      have h'' : F.label i = 0 := by
        have := congrArg (fun x => x (F.labelDegree i)) h
        rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hi)] at this
        exact (LinearEquiv.map_eq_zero_iff _).1 this.symm
      refine ⟨single_mem_relators F i h'', ?_⟩
      rw [← Finsupp.smul_single]
      exact zsmul_mem (single_mem_relators F' (e i) h') _
  · let := sumOrder (Fin n₁) (Fin n₂)
    let := optionOrder (Fin n₂)
    refine Finsupp.filter_single_sub_single_mem _ _ hmem (Or.inl ?_) p
    have hbd : IsClosed bd.carrier := by
      obtain ⟨n, ⟨e⟩⟩ := bd.exists_homeomorph_carrier
      exact (isCompact_iff_compactSpace.2 e.compactSpace).isClosed
    have hdis : Disjoint bd.carrier (F₂.ball none).image := Set.disjoint_left.2 fun x hx hx' => by
      obtain ⟨U, -, hU, -, -, -, hint⟩ := (F₂.ball none).exists_open'
      obtain ⟨p, hp, rfl⟩ := hx'
      exact I.disjoint_interior_boundary.le_bot ⟨hint p (hU hp), (F₂.inter_boundary'.ge hx).2⟩
    show (LabelledFilling.ofFilling F _ _).degree = (LabelledFilling.ofFilling F₂ _ _).degree
    rw [degree_ofFilling, degree_ofFilling, Surface.degree, Surface.degree, Surface.degree,
      Fintype.sum_sum_type, Fintype.sum_option, eulerCharacteristic_of_isInsertion D F₂ F hbd hins
        hdis]
    simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some]
    ext <;> simp
    ring

open Classical in
/-- For a function on labelled fillings giving the class which each represents, the parts of the
relators lie in their span. -/
theorem filter_mem_relators_of_class [FiniteDimensional ℝ E]
    (cls : LabelledFilling A o (OrientedFramedLink.empty I W) →
      (AlgebraicTopology.singularHomologyB ℤ 2).obj (TopCat.of W))
    (hcls : ∀ F : LabelledFilling A o (OrientedFramedLink.empty I W),
      F.filling.HasClass (cls F)) :
    ∀ t ∈ relatorSpan A o, ∀ α,
      t.filter (fun F : LabelledFilling A o (OrientedFramedLink.empty I W) =>
        cls F = α) ∈ relatorSpan A o := by
  refine Finsupp.filter_mem_span cls ?_
  intro r hr α
  have hmem : r ∈ relatorSpan A o := Submodule.subset_span hr
  rcases hr with (⟨n, L, F, d, v, i, a, b, x, y, rfl⟩ |
      ⟨F, F', ψ, e, g, hψ, hψ0, -, hG, -, rfl⟩) |
    ⟨n₁, n₂, L₁, L₂, K, D, F₂, F, d₁, d₂, v₁, v₂, hins, rfl⟩
  · have heq : ∀ u u' : ∀ i, A.space (L i) (d i),
        cls ⟨n, L, F, d, u⟩ = cls ⟨n, L, F, d, u'⟩ := fun u u' =>
      (hcls _).unique (hcls ⟨n, L, F, d, u'⟩)
    by_cases hp : cls ⟨n, L, F, d, v⟩ = α
    · rw [Finsupp.filter_eq_self_iff _ _ |>.2]
      · exact hmem
      intro G hG
      by_contra hne
      refine hG ?_
      rw [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne, Finsupp.single_eq_of_ne,
        Finsupp.single_eq_of_ne, add_zero, sub_zero] <;>
        exact fun h => hne (h ▸ ((heq _ v).trans hp))
    · rw [Finsupp.filter_eq_zero_iff _ _ |>.2]
      · exact zero_mem _
      intro G hG
      rw [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne, Finsupp.single_eq_of_ne,
        Finsupp.single_eq_of_ne, add_zero, sub_zero] <;>
        exact fun h => hp ((heq v _).trans (h ▸ hG :))
  · rw [Finsupp.smul_single] at hmem ⊢
    refine Finsupp.filter_single_sub_single_mem _ _ hmem (Or.inl ?_) α
    let Φ : C(unitInterval × W, W) :=
      ⟨fun q => ψ q.1 q.2, hψ.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
    exact ((hcls F).of_isCarriedTo (ψ 1).contMDiff (ψ 1).injective Φ hψ0 (fun _ => rfl) hG).unique
      (hcls F')
  · let := sumOrder (Fin n₁) (Fin n₂)
    let := optionOrder (Fin n₂)
    refine Finsupp.filter_single_sub_single_mem _ _ hmem (Or.inl ?_) α
    have key : ∀ {κ : Type} [Fintype κ] [LinearOrder κ] {L : κ → SphereLink}
        (G : Filling o (OrientedFramedLink.empty I W) L) (d : κ → ℤ × ℤ)
        (v : ∀ i, A.space (L i) (d i)), G.HasClass (cls (LabelledFilling.ofFilling G d v)) :=
      fun G d v => (Filling.hasClass_reindex_iff (F := G) _ _).1
        (hcls (LabelledFilling.ofFilling G d v))
    exact ((Filling.hasClass_iff_of_isInsertion D F₂ F hins _).1 (key F _ _)).unique (key F₂ _ _)

end Lasagna

end
